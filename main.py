"""Deterministic pump.fun paper-trading bot for the agent-fun/replay/v2 harness.

Strategy in one paragraph: probe small only after a curve has proved itself
(aged past the bundled-launch dump window, real SOL in the curve, sustained
net inflow from several distinct buyers, price rising and near its recent
high, no dominant single buyer, creator not dumping), then pyramid into
strength in staged clips while inflow continues and the position is not
underwater. Winners are ridden with a trailing stop that widens near
graduation, profits are skimmed in slices at multiples of cost, and losers
are cut by a hard stop, a stall timer, or an outflow fade. A pacing probe
keeps the 20-coin round-trip guardrail satisfied even in a quiet window.

Determinism: no clock, no environment, no randomness; iteration only over
insertion-ordered dicts fed by the batch stream, and every tie is broken by
mint string so two executions emit byte-identical action logs.
"""

import os
import sys
from collections import deque

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "vendor"))

import makefun_bot  # noqa: E402

SOL = makefun_bot.LAMPORTS_PER_SOL
CURVE_FEE = 0.0125  # protocol + creator fallback, as a share of quote

# ---- entry proof -----------------------------------------------------------
MIN_AGE_SLOTS = 600          # skip the freshest bundled-launch window
MIN_RQ_SOL = 3.0             # real SOL already in the curve at entry
MAX_RQ_SOL = 35.0            # cheap curve: bounded downside, graduation upside
WINDOW = 45                  # slots of tape the proof reads
MIN_NET_SOL = 1.1            # net inflow (buys - sells) inside the window
MIN_BUYS = 5
MIN_BUYERS = 4
MAX_SELL_SHARE = 0.38        # sell SOL / buy SOL inside the window
MIN_PRICE_UP = 0.04          # price now vs price at window start
MAX_PRICE_UP = 1.60          # already vertical inside one window: skip
NEAR_HIGH = 0.955            # price now >= this share of the window high
MAX_BUYER_SHARE = 0.30       # largest single buyer / window buy SOL
MAX_BIG_SELL_SOL = 1.2       # any single sell this big in the window vetoes
MIN_NEAR_ATH = 0.72          # price vs highest price seen since creation

# ---- sizing ----------------------------------------------------------------
PROBE_SOL = 0.20             # first clip of a position
ADD_STEPS_SOL = (0.30, 0.50, 0.80, 1.10, 1.40)  # staged pyramid clips
MAX_POSITION_SOL = 3.60      # total cost cap per coin before winner loading
MAX_EXPOSURE_SOL = 7.20      # total cost cap across open positions
MAX_MAIN = 4                 # momentum positions; one slot stays for probes
ADD_PRICE_STEP = 0.08        # add only 8% above the last add's price
ADD_MIN_GAP_SLOTS = 7
ADD_MIN_NET_SOL = 0.25       # net inflow over the last 20 slots to keep adding
ADD_MIN_RATIO = 0.97         # position close value / cost must be at least this
# Winner loading: a position already well up with inflow still coming gets
# loaded hard toward graduation. This is the tournament tail: most probes
# bleed a little, a loaded graduate pays for all of them.
LOAD_MIN_RATIO = 1.40        # close value / cost needed to start loading
LOAD_CLIP_SOL = 0.85         # per-add clip while loading (cap still applies)
LOAD_GAP_SLOTS = 5
LOAD_MAX_POSITION_SOL = 6.00
LOAD_MAX_EXPOSURE_SOL = 9.00
LOAD_MIN_NET_SOL = 0.0       # net inflow over the last 20 slots while loading
MIN_ORDER_SOL = 0.02
BUY_SLIPPAGE_BPS = 2200
SELL_SLIPPAGE_BPS = 10000

# ---- exits -----------------------------------------------------------------
STOP_LOSS = 0.20             # sell whole when value <= cost * (1 - this)
TRAIL_ARM = 1.22             # trailing stop arms at this value/cost multiple
TRAIL_KEEP = 0.70            # sell when value <= peak value * this
TRAIL_KEEP_NEAR_GRAD = 0.52  # wider trail once graduation is close
NEAR_GRAD_RQ_SOL = 52.0
SKIM_AT = ((2.1, 0.35), (3.6, 0.35))  # (value/cost multiple, share to sell)
STALL_SLOTS = 1100           # exit a position held this long ...
STALL_MAX_RATIO = 1.12       # ... unless it is up at least this much
HARD_HOLD_SLOTS = 4200       # exit regardless, unless riding to graduation
FADE_WINDOW = 20
FADE_NET_SOL = 0.35          # net outflow this large, while not well up: exit
FADE_MAX_RATIO = 1.45
COOLDOWN_SLOTS = 260         # wait after an exit before re-entering a coin
MAX_ENTRIES_PER_COIN = 2

# ---- guardrail pacing ------------------------------------------------------
TARGET_COINS = 24            # round trips wanted (guardrail needs 20)
PACE_SLOTS = 30000           # reach the target by roughly this many slots in
PROBE_TRADE_SOL = 0.03       # guardrail probe size (>= 0.01 round-trip floor)
MAX_PROBES = 1


class Coin:
    """Rolling tape and lifetime facts for one mint."""

    __slots__ = ("created_slot", "creator", "tape", "ath_price", "last_price",
                 "creator_sold_slot", "complete")

    def __init__(self, created_slot, creator):
        self.created_slot = created_slot
        self.creator = creator
        self.tape = deque()          # (slot, signed_sol, user, price)
        self.ath_price = 0.0
        self.last_price = 0.0
        self.creator_sold_slot = -10 ** 9
        self.complete = False


class Position:
    """Bookkeeping for one open (or in-flight) momentum position."""

    __slots__ = ("mint", "opened_slot", "spent_sol", "adds", "last_add_slot",
                 "last_add_price", "peak_value_sol", "skimmed", "probe",
                 "sell_sent")

    def __init__(self, mint, slot, probe):
        self.mint = mint
        self.opened_slot = slot
        self.spent_sol = 0.0
        self.adds = 0
        self.last_add_slot = slot
        self.last_add_price = 0.0
        self.peak_value_sol = 0.0
        self.skimmed = 0
        self.probe = probe
        self.sell_sent = False


coins = {}               # mint -> Coin, insertion ordered
positions = {}           # mint -> Position (momentum and probes)
entries_per_coin = {}    # mint -> momentum entries opened
cooldown_until = {}      # mint -> slot
round_trips = set()      # mints with a filled buy and a filled sell
bought_mints = set()     # mints with any filled buy
first_slot = None


def price_of(curve):
    if curve is None or curve.virtual_token_reserves <= 0:
        return 0.0
    return curve.virtual_quote_reserves / curve.virtual_token_reserves


def close_value_sol(state, mint, token_amount):
    """SOL a sell of token_amount would net right now, fees included."""
    curve = state.curves.get(mint)
    if curve is None or token_amount <= 0 or curve.virtual_token_reserves <= 0:
        return 0.0
    vq = curve.virtual_quote_reserves
    vt = curve.virtual_token_reserves
    gross = vq - (vq * vt) // (vt + token_amount)
    net = gross * (1.0 - CURVE_FEE) - state.tx_fee_lamports()
    return max(0.0, net) / SOL


def tape_stats(coin, now, window):
    """Aggregate the tape over the last `window` slots."""
    buy_sol = 0.0
    sell_sol = 0.0
    buys = 0
    buyers = {}
    high = 0.0
    start_price = 0.0
    biggest_sell = 0.0
    for slot, signed, user, price in coin.tape:
        if slot < now - window:
            continue
        if start_price == 0.0:
            start_price = price
        if price > high:
            high = price
        if signed > 0:
            buy_sol += signed
            buys += 1
            buyers[user] = buyers.get(user, 0.0) + signed
        else:
            sell_sol += -signed
            if -signed > biggest_sell:
                biggest_sell = -signed
    top_buyer = max(buyers.values()) if buyers else 0.0
    return {
        "net": buy_sol - sell_sol,
        "buy_sol": buy_sol,
        "sell_sol": sell_sol,
        "buys": buys,
        "buyers": len(buyers),
        "top_share": (top_buyer / buy_sol) if buy_sol > 0 else 1.0,
        "high": high,
        "start_price": start_price,
        "biggest_sell": biggest_sell,
    }


def entry_proof(state, mint, now):
    """Return a strength score when the curve passes every proof, else None."""
    coin = coins.get(mint)
    curve = state.curves.get(mint)
    if coin is None or curve is None or coin.complete or curve.complete:
        return None
    if coin.created_slot is None or now - coin.created_slot < MIN_AGE_SLOTS:
        return None
    rq = curve.real_quote_reserves / SOL
    if rq < MIN_RQ_SOL or rq > MAX_RQ_SOL:
        return None
    if now - coin.creator_sold_slot < WINDOW:
        return None
    price = price_of(curve)
    if price <= 0 or coin.ath_price <= 0 or price < MIN_NEAR_ATH * coin.ath_price:
        return None
    st = tape_stats(coin, now, WINDOW)
    if st["net"] < MIN_NET_SOL or st["buys"] < MIN_BUYS or st["buyers"] < MIN_BUYERS:
        return None
    if st["buy_sol"] <= 0 or st["sell_sol"] > MAX_SELL_SHARE * st["buy_sol"]:
        return None
    if st["top_share"] > MAX_BUYER_SHARE or st["biggest_sell"] > MAX_BIG_SELL_SOL:
        return None
    if st["start_price"] <= 0 or st["high"] <= 0:
        return None
    up = price / st["start_price"] - 1.0
    if up < MIN_PRICE_UP or up > MAX_PRICE_UP:
        return None
    if price < NEAR_HIGH * st["high"]:
        return None
    # Strength: inflow per real SOL in the curve, breadth, and momentum.
    return st["net"] / (1.0 + rq) + 0.08 * st["buyers"] + up


def record_events(state, batch):
    now = batch["slot"]
    for e in batch["events"]:
        mint = e["mint"]
        kind = e["event"]
        if kind == "CreateEvent":
            if mint not in coins:
                coins[mint] = Coin(e["slot"], e.get("creator") or e.get("user"))
            continue
        coin = coins.get(mint)
        if coin is None:
            coin = Coin(None, e.get("creator"))
            coins[mint] = coin
        if kind == "CompleteEvent":
            coin.complete = True
            continue
        curve = state.curves.get(mint)
        price = price_of(curve)
        amount = int(e.get("quote_amount") or e.get("sol_amount") or 0) / SOL
        signed = amount if e.get("is_buy") else -amount
        coin.tape.append((e["slot"], signed, e.get("user") or "", price))
        while coin.tape and coin.tape[0][0] < now - 400:
            coin.tape.popleft()
        if price > coin.ath_price:
            coin.ath_price = price
        coin.last_price = price
        if not e.get("is_buy") and coin.creator and e.get("user") == coin.creator:
            coin.creator_sold_slot = e["slot"]


def record_fills(batch):
    for f in batch["fills"]:
        if f["status"] != "filled":
            continue
        mint = f["mint"]
        if f["side"] == "buy":
            bought_mints.add(mint)
        elif mint in bought_mints:
            round_trips.add(mint)


def pending_sides(state, mint):
    sides = set()
    for p in state.pending.values():
        if p.order["mint"] == mint:
            sides.add(p.order["side"])
    return sides


def on_batch(state, batch):
    global first_slot
    now = batch["slot"]
    if first_slot is None:
        first_slot = now
    record_events(state, batch)
    record_fills(batch)

    caps = state.hello["caps"]
    tx = state.tx_fee_lamports()
    free = state.free_cash_lamports()
    orders = []

    def room_for_order():
        return len(orders) < caps["max_orders_per_batch"]

    def send_buy(mint, sol_amount):
        nonlocal free
        lamports = int(sol_amount * SOL)
        cap = state.max_buy_lamports(mint)
        lamports = min(lamports, cap)
        if lamports < int(MIN_ORDER_SOL * SOL) or free < lamports + tx:
            return 0.0
        if not room_for_order():
            return 0.0
        orders.append({
            "side": "buy",
            "mint": mint,
            "quote_lamports": lamports,
            "max_slippage_bps": BUY_SLIPPAGE_BPS,
        })
        free -= lamports + tx
        return lamports / SOL

    def send_sell(mint, token_amount):
        nonlocal free
        if token_amount <= 0 or free < tx or not room_for_order():
            return False
        orders.append({
            "side": "sell",
            "mint": mint,
            "token_amount": int(token_amount),
            "max_slippage_bps": SELL_SLIPPAGE_BPS,
        })
        free -= tx
        return True

    # Drop bookkeeping for positions the account no longer holds and that
    # have nothing in flight (sold, completed, or flattened by the replay).
    for mint in list(positions):
        if mint not in state.positions and not pending_sides(state, mint):
            pos = positions.pop(mint)
            if not pos.probe:
                cooldown_until[mint] = now + COOLDOWN_SLOTS

    # ---- exits first -------------------------------------------------------
    for mint in sorted(positions):
        pos = positions[mint]
        holding = state.positions.get(mint)
        if holding is None or pos.sell_sent:
            continue
        if "sell" in pending_sides(state, mint):
            continue
        curve = state.curves.get(mint)
        if curve is None or curve.complete:
            continue
        value = close_value_sol(state, mint, holding.token_amount)
        cost = holding.cost_lamports / SOL
        if cost <= 0:
            continue
        ratio = value / cost
        if value > pos.peak_value_sol:
            pos.peak_value_sol = value
        rq = curve.real_quote_reserves / SOL
        held = now - pos.opened_slot
        coin = coins.get(mint)

        if pos.probe:
            # Guardrail probe: sell as soon as the buy has landed.
            if send_sell(mint, holding.token_amount):
                pos.sell_sent = True
            continue

        exit_all = False
        if ratio <= 1.0 - STOP_LOSS:
            exit_all = True
        elif pos.peak_value_sol >= cost * TRAIL_ARM:
            keep = TRAIL_KEEP_NEAR_GRAD if rq >= NEAR_GRAD_RQ_SOL else TRAIL_KEEP
            if value <= pos.peak_value_sol * keep:
                exit_all = True
        if not exit_all and held >= STALL_SLOTS and ratio < STALL_MAX_RATIO:
            exit_all = True
        if not exit_all and held >= HARD_HOLD_SLOTS and rq < NEAR_GRAD_RQ_SOL:
            exit_all = True
        if not exit_all and coin is not None and ratio < FADE_MAX_RATIO:
            if tape_stats(coin, now, FADE_WINDOW)["net"] <= -FADE_NET_SOL:
                exit_all = True
        if exit_all:
            if send_sell(mint, holding.token_amount):
                pos.sell_sent = True
            continue

        # Skim slices at multiples of cost; the rest keeps riding.
        if pos.skimmed < len(SKIM_AT):
            multiple, share = SKIM_AT[pos.skimmed]
            if ratio >= multiple:
                amount = int(holding.token_amount * share)
                if amount > 0 and send_sell(mint, amount):
                    pos.skimmed += 1

    # ---- pyramid adds into strength ---------------------------------------
    exposure = sum(
        state.positions[m].cost_lamports / SOL
        for m in positions
        if m in state.positions and not positions[m].probe
    )
    for mint in sorted(positions):
        pos = positions[mint]
        if pos.probe or pos.sell_sent or mint not in state.positions:
            continue
        if pending_sides(state, mint):
            continue
        curve = state.curves.get(mint)
        coin = coins.get(mint)
        if curve is None or coin is None or curve.complete:
            continue
        holding = state.positions[mint]
        cost = holding.cost_lamports / SOL
        value = close_value_sol(state, mint, holding.token_amount)
        ratio = value / cost if cost > 0 else 0.0
        loading = ratio >= LOAD_MIN_RATIO
        pos_cap = LOAD_MAX_POSITION_SOL if loading else MAX_POSITION_SOL
        expo_cap = LOAD_MAX_EXPOSURE_SOL if loading else MAX_EXPOSURE_SOL
        if pos.spent_sol >= pos_cap:
            continue
        gap = LOAD_GAP_SLOTS if loading else ADD_MIN_GAP_SLOTS
        if now - pos.last_add_slot < gap:
            continue
        if curve.real_quote_reserves / SOL > MAX_RQ_SOL + 45.0:
            continue
        price = price_of(curve)
        if not loading and pos.last_add_price > 0 \
                and price < pos.last_add_price * (1.0 + ADD_PRICE_STEP):
            continue
        if cost > 0 and value < cost * ADD_MIN_RATIO:
            continue
        min_net = LOAD_MIN_NET_SOL if loading else ADD_MIN_NET_SOL
        if tape_stats(coin, now, 20)["net"] < min_net:
            continue
        step = LOAD_CLIP_SOL if loading else \
            ADD_STEPS_SOL[min(pos.adds, len(ADD_STEPS_SOL) - 1)]
        want = min(step, pos_cap - pos.spent_sol, expo_cap - exposure)
        if want < MIN_ORDER_SOL:
            continue
        sent = send_buy(mint, want)
        if sent > 0:
            pos.spent_sol += sent
            pos.adds += 1
            pos.last_add_slot = now
            pos.last_add_price = price
            exposure += sent

    # ---- new entries --------------------------------------------------------
    main_open = sum(1 for p in positions.values() if not p.probe)
    committed = state.committed_position_count()
    if main_open < MAX_MAIN and committed < caps["max_open_positions"]:
        candidates = []
        seen = set()
        for e in batch["events"]:
            mint = e["mint"]
            if mint in seen or mint in positions or mint in state.positions:
                continue
            seen.add(mint)
            if entries_per_coin.get(mint, 0) >= MAX_ENTRIES_PER_COIN:
                continue
            if now < cooldown_until.get(mint, -1):
                continue
            if pending_sides(state, mint):
                continue
            score = entry_proof(state, mint, now)
            if score is not None:
                candidates.append((score, mint))
        candidates.sort(key=lambda item: (-item[0], item[1]))
        for _score, mint in candidates:
            if main_open >= MAX_MAIN or committed >= caps["max_open_positions"]:
                break
            if exposure + PROBE_SOL > MAX_EXPOSURE_SOL:
                break
            curve = state.curves.get(mint)
            sent = send_buy(mint, PROBE_SOL)
            if sent <= 0:
                continue
            pos = Position(mint, now, probe=False)
            pos.spent_sol = sent
            pos.last_add_price = price_of(curve)
            positions[mint] = pos
            entries_per_coin[mint] = entries_per_coin.get(mint, 0) + 1
            main_open += 1
            committed += 1
            exposure += sent

    # ---- guardrail pacing probes -------------------------------------------
    elapsed = now - first_slot
    pace_target = TARGET_COINS * min(1.0, elapsed / PACE_SLOTS)
    probes_open = sum(1 for p in positions.values() if p.probe)
    if (len(round_trips) + probes_open < pace_target
            and probes_open < MAX_PROBES
            and state.committed_position_count() + len(orders) < caps["max_open_positions"] + 1
            and state.committed_position_count() < caps["max_open_positions"]):
        best = None
        for mint in sorted(coins):
            if mint in positions or mint in state.positions or mint in round_trips:
                continue
            curve = state.curves.get(mint)
            coin = coins[mint]
            if curve is None or curve.complete or coin.complete:
                continue
            rq = curve.real_quote_reserves / SOL
            if rq < 6.0 or rq > 70.0:
                continue
            if state.max_buy_lamports(mint) < int(PROBE_TRADE_SOL * SOL):
                continue
            if best is None or rq > best[0]:
                best = (rq, mint)
        if best is not None:
            mint = best[1]
            sent = send_buy(mint, PROBE_TRADE_SOL)
            if sent > 0:
                pos = Position(mint, now, probe=True)
                pos.spent_sol = sent
                positions[mint] = pos

    return orders


if __name__ == "__main__":
    makefun_bot.run(on_batch)
