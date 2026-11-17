"""Generate the animations and the chart used in the plain-language section of README.md.

Every trajectory drawn here is computed by `python/swap_dynamics.py` (helping swaps,
top trading cycles, the triangle test), so the pictures show what the theorems say and
nothing is drawn by hand.

Requirements: Python >= 3.8, matplotlib, Pillow.
Usage (from the repository root):
    python docs/make_figures.py          # writes docs/img/*.gif and docs/img/*.png
    python docs/make_figures.py --n6     # also recounts the 6-person bar (about 5 minutes)
"""
import itertools
import math
import os
import sys
from collections import Counter

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Circle
from PIL import Image

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "python"))
from swap_dynamics import (successors, normal_forms, has_obstruction, ttc, ttc_cycles,  # noqa: E402
                           rank_from_order, obstruction_free_profiles)

OUT = os.path.join(HERE, "img")
os.makedirs(OUT, exist_ok=True)

# Colors: reference categorical palette (light mode) and neutral inks.
SURFACE = "#fcfcfb"
INK = "#0b0b0b"
INK2 = "#52514e"
MUTED = "#a6a49c"
SERIES = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300"]
GOOD = "#008300"
BAD = "#e34948"
ORD = {0: "1st", 1: "2nd", 2: "3rd", 3: "4th", 4: "5th"}

plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10})

FPS = 12
MOVE = 12      # frames per swap animation
PAUSE = 8      # frames between swaps
HOLD = 36      # frames on the final picture


# --------------------------------------------------------------------------- helpers
def trajectory(pr, omega, choose):
    """Follow helping swaps from omega; `choose(state, options)` picks the next swap."""
    a, steps = tuple(omega), []
    while True:
        opts = []
        n = len(a)
        for i in range(n):
            for j in range(i + 1, n):
                if pr[i][a[j]] < pr[i][a[i]] and pr[j][a[i]] < pr[j][a[j]]:
                    opts.append((i, j))
        if not opts:
            return steps, a
        i, j = choose(a, opts)
        steps.append((i, j))
        b = list(a)
        b[i], b[j] = b[j], b[i]
        a = tuple(b)


def ring(n, r=1.0, start=90):
    return [(r * math.cos(math.radians(start - 360 * k / n)),
             r * math.sin(math.radians(start - 360 * k / n))) for k in range(n)]


def token(ax, x, y, label, color, w=0.42, h=0.24, fs=9):
    ax.add_patch(FancyBboxPatch((x - w / 2, y - h / 2), w, h,
                                boxstyle="round,pad=0.0,rounding_size=0.06",
                                fc=color, ec=SURFACE, lw=2, zorder=5))
    ax.text(x, y, label, ha="center", va="center", color="white", fontsize=fs,
            fontweight="bold", zorder=6)


def render_frames(draw, plan, size):
    """plan: list of (step_index, t) pairs; draw(ax_list, step_index, t) paints a frame."""
    frames = []
    for s, t in plan:
        fig = plt.figure(figsize=size, dpi=100, facecolor=SURFACE)
        draw(fig, s, t)
        fig.canvas.draw()
        img = Image.frombuffer("RGBA", fig.canvas.get_width_height(),
                               fig.canvas.buffer_rgba()).convert("RGB")
        frames.append(img)
        plt.close(fig)
    return frames


def save_gif(frames, name):
    pal = frames[0].quantize(colors=255, method=Image.Quantize.MEDIANCUT)
    q = [f.quantize(palette=pal, dither=Image.Dither.NONE) for f in frames]
    path = os.path.join(OUT, name)
    q[0].save(path, save_all=True, append_images=q[1:], duration=int(1000 / FPS), loop=0,
              optimize=True)
    print("wrote", path, len(frames), "frames")


def timeline(nsteps):
    plan = [(0, 0.0)] * PAUSE * 2
    for s in range(nsteps):
        plan += [(s, (k + 1) / MOVE) for k in range(MOVE)]
        plan += [(s + 1, 0.0)] * PAUSE
    plan += [(nsteps, 0.0)] * HOLD
    return plan


def positions_at(states, steps, s, t, pos, n):
    """Token positions (keyed by object) at step s, fraction t of the s-th swap."""
    a = states[min(s, len(states) - 1)]
    out = {a[i]: pos[i] for i in range(n)}
    if t > 0 and s < len(steps):
        i, j = steps[s]
        e = 0.5 - 0.5 * math.cos(math.pi * t)
        (xi, yi), (xj, yj) = pos[i], pos[j]
        out[a[i]] = (xi + (xj - xi) * e, yi + (yj - yi) * e)
        out[a[j]] = (xj + (xi - xj) * e, yj + (yi - yj) * e)
    return out


def states_of(omega, steps):
    st = [tuple(omega)]
    for i, j in steps:
        b = list(st[-1])
        b[i], b[j] = b[j], b[i]
        st.append(tuple(b))
    return st


# --------------------------------------------------------------- 1. order matters
def gif_order_matters():
    names = ["Ana", "Bia", "Caio"]
    objs = ["Bike", "Guitar", "Camera"]
    orders = [(1, 2, 0), (0, 2, 1), (0, 1, 2)]   # Section 3.2 profile
    pr = [rank_from_order(o) for o in orders]
    omega = (0, 1, 2)
    assert has_obstruction(pr) and len(normal_forms(pr, omega)) == 3

    pref_txt = [" > ".join(objs[o] for o in order) for order in orders]
    runs = []
    for first, title in [((0, 1), "Order A: Ana and Bia trade first"),
                         ((0, 2), "Order B: Ana and Caio trade first")]:
        steps, final = trajectory(pr, omega,
                                  lambda a, opts, f=first: f if a == omega else opts[0])
        runs.append((title, steps, states_of(omega, steps)))
    n_max = max(len(r[1]) for r in runs)
    pos = [(0, 0.95), (-1.05, -0.65), (1.05, -0.65)]

    def draw(fig, s, t):
        fig.suptitle("Same people, same items, same tastes. Only the order of trades differs.",
                     color=INK, fontsize=12, y=0.97)
        for p, (title, steps, states) in enumerate(runs):
            ax = fig.add_axes([0.02 + 0.5 * p, 0.04, 0.46, 0.84])
            ax.set_xlim(-2.1, 2.1); ax.set_ylim(-1.75, 1.75); ax.axis("off"); ax.set_aspect("equal")
            ax.set_title(title, color=INK, fontsize=11)
            loc_s = min(s, len(steps))
            if t > 0 and s < len(steps):
                i, j = steps[s]
                ax.plot([pos[i][0], pos[j][0]], [pos[i][1], pos[j][1]], color=MUTED, lw=2,
                        ls="--", zorder=1)
            for i in range(3):
                x, y = pos[i]
                ax.add_patch(Circle((x, y), 0.2, fc="#e9e8e4", ec=INK2, lw=1, zorder=2))
                ax.text(x, y, names[i], ha="center", va="center", fontsize=9, color=INK, zorder=3)
                ax.text(x, y - 0.36 if y < 0 else y + 0.36, pref_txt[i], ha="center",
                        va="center", fontsize=7.5, color=INK2)
            tp = positions_at(states, steps, s if s < len(steps) else len(steps), t, pos, 3)
            for o, (x, y) in tp.items():
                token(ax, x + 0.42, y + 0.05, objs[o], SERIES[o], w=0.56, fs=8)
            done = s >= len(steps)
            a = states[loc_s]
            if done:
                lines = [f"{names[i]}: {ORD[pr[i][a[i]]]} choice" for i in range(3)]
                worst = max(pr[i][a[i]] for i in range(3))
                ax.text(0, -1.38, "   ".join(lines), ha="center", fontsize=8.5, color=INK)
                msg = ("Caio is stuck with his last choice." if worst == 2
                       else "Nobody gets less than a 2nd choice.")
                ax.text(0, -1.62, f"No helpful trade left after {len(steps)} trade(s). {msg}",
                        ha="center", fontsize=8.5, color=BAD if worst == 2 else GOOD)
            else:
                ax.text(0, -1.5, f"trades so far: {loc_s}", ha="center", fontsize=9, color=INK2)

    save_gif(render_frames(draw, timeline(n_max), (10, 5)), "order_matters.gif")


# ------------------------------------------------------------ 2. order irrelevant
def gif_order_irrelevant():
    names = ["Ana", "Bia", "Caio", "Duda", "Edu"]
    objs = ["Room 1", "Room 2", "Room 3", "Room 4", "Room 5"]
    orders = ["abcde", "bacde", "cabde", "dabce", "eabcd"]
    pr = [rank_from_order(["abcde".index(c) for c in o]) for o in orders]
    omega = (4, 0, 1, 2, 3)
    assert not has_obstruction(pr)
    target = ttc(pr, omega)
    assert normal_forms(pr, omega) == {target}
    k = len(pr) - ttc_cycles(pr, omega)

    # four different orders: pick a different first swap each time, then vary the rule
    firsts = successors(pr, omega)
    rules = [lambda a, o: o[0], lambda a, o: o[-1], lambda a, o: o[len(o) // 2],
             lambda a, o: o[(len(o) + 1) // 2 % len(o)]]
    runs = []
    starts = []
    for i in range(len(pr)):
        for j in range(i + 1, len(pr)):
            b = list(omega); b[i], b[j] = b[j], b[i]
            if tuple(b) in firsts:
                starts.append((i, j))
    for r, f in zip(rules, (starts * 4)[:4]):
        steps, final = trajectory(pr, omega,
                                  lambda a, o, f=f, r=r: f if a == omega and f in o else r(a, o))
        assert final == target and len(steps) == k
        runs.append((steps, states_of(omega, steps)))
    pos = ring(5, 1.0)

    def draw(fig, s, t):
        fig.suptitle("No triangle pattern: four different orders of trade, one outcome",
                     color=INK, fontsize=12, y=0.975)
        for p, (steps, states) in enumerate(runs):
            ax = fig.add_axes([0.01 + 0.25 * p, 0.10, 0.23, 0.76])
            ax.set_xlim(-1.75, 1.75); ax.set_ylim(-1.85, 1.6); ax.axis("off")
            ax.set_aspect("equal")
            order = " , ".join(f"{names[i][0]}-{names[j][0]}" for i, j in steps)
            ax.set_title(f"order {p + 1}:  {order}", color=INK, fontsize=8.5)
            if t > 0 and s < len(steps):
                i, j = steps[s]
                ax.plot([pos[i][0], pos[j][0]], [pos[i][1], pos[j][1]], color=MUTED, lw=2,
                        ls="--", zorder=1)
            for i in range(5):
                x, y = pos[i]
                ax.add_patch(Circle((x, y), 0.26, fc="#e9e8e4", ec=INK2, lw=1, zorder=2))
                ax.text(x, y, names[i], ha="center", va="center", fontsize=8, color=INK, zorder=3)
            tp = positions_at(states, steps, s, t, pos, 5)
            for o, (x, y) in tp.items():
                token(ax, x * 1.48, y * 1.48, objs[o].replace("Room ", "R"), SERIES[o],
                      w=0.36, h=0.26, fs=8)
            loc = min(s, len(steps))
            a = states[loc]
            happy = sum(pr[i][a[i]] == 0 for i in range(5))
            ax.text(0, -1.78, f"trades: {loc}   first choices: {happy}/5", ha="center",
                    fontsize=8.5, color=GOOD if loc == len(steps) else INK2)
        if s >= k:
            fig.text(0.5, 0.03, f"Every order ends at the same allocation (the top trading cycles "
                     f"outcome) after exactly {k} trades.", ha="center", fontsize=10, color=GOOD)
        else:
            fig.text(0.5, 0.03, "Each person wants the room held by the next person around "
                     "the circle; only two-person trades are allowed.", ha="center",
                     fontsize=10, color=INK2)

    save_gif(render_frames(draw, timeline(k), (12, 3.9)), "order_irrelevant.gif")


# ------------------------------------------------------- 3. dichotomous / shifts
def gif_shift_swaps():
    names = ["Ana", "Bia", "Caio", "Duda"]
    shifts = ["Mon", "Tue", "Wed", "Thu"]
    # approval sets: path graph Ana-Bia-Caio-Duda of mutually acceptable swaps
    approve = [{1}, {0, 2}, {1, 3}, {2}]
    omega = (0, 1, 2, 3)
    pr = [tuple(0 if o in approve[i] else 1 for o in range(4)) for i in range(4)]
    # helping swaps are exactly edges of the path; outcomes = maximal matchings
    nfs = normal_forms(pr, omega)
    assert len(nfs) == 2
    runs = [("Bia and Caio swap first", [(1, 2)]),
            ("Ana and Bia swap first", [(0, 1), (2, 3)])]
    for title, steps in runs:
        assert states_of(omega, steps)[-1] in nfs
    runs = [(t, st, states_of(omega, st)) for t, st in runs]
    pos = [(-1.5, 0), (-0.5, 0), (0.5, 0), (1.5, 0)]
    nmax = 2

    def draw(fig, s, t):
        fig.suptitle("Shift swaps where a shift is either fine or not: the order can cost half",
                     color=INK, fontsize=12, y=0.97)
        for p, (title, steps, states) in enumerate(runs):
            ax = fig.add_axes([0.02, 0.50 - 0.43 * p, 0.96, 0.38])
            ax.set_xlim(-2.4, 2.4); ax.set_ylim(-0.75, 0.7); ax.axis("off"); ax.set_aspect("equal")
            ax.text(-2.35, 0.55, title, fontsize=10.5, color=INK)
            for i in range(3):
                ax.plot([pos[i][0], pos[i + 1][0]], [0, 0], color=MUTED, lw=1.5, ls=":",
                        zorder=1)
            if t > 0 and s < len(steps):
                i, j = steps[s]
                ax.plot([pos[i][0], pos[j][0]], [0, 0], color=INK2, lw=2.5, ls="--", zorder=1)
            loc = min(s, len(steps))
            a = states[loc]
            for i in range(4):
                x, y = pos[i]
                ax.add_patch(Circle((x, y), 0.17, fc="#e9e8e4", ec=INK2, lw=1, zorder=2))
                ax.text(x, y, names[i], ha="center", va="center", fontsize=8.5, color=INK, zorder=3)
                ok = a[i] in approve[i]
                ax.text(x, -0.62, "can work it" if ok else "cannot work it", ha="center",
                        fontsize=8.5, color=GOOD if ok else BAD)
            tp = positions_at(states, steps, s, t, pos, 4)
            for o, (x, y) in tp.items():
                token(ax, x, y - 0.36, shifts[o], SERIES[o], w=0.38, h=0.18, fs=8)
            if s >= len(steps):
                ok = sum(a[i] in approve[i] for i in range(4))
                ax.text(2.35, 0.55, f"{ok} of 4 nurses covered, no helpful swap left",
                        ha="right", fontsize=10, color=GOOD if ok == 4 else BAD)
        fig.text(0.5, 0.015, "Dotted lines: pairs who would both gain from swapping. "
                 "Ana accepts only Tuesday, Duda only Wednesday.", ha="center", fontsize=9,
                 color=INK2)

    save_gif(render_frames(draw, timeline(nmax), (9, 4.6)), "shift_swaps.gif")


# ------------------------------------------------------------- 4. how rare
# Exact numbers of triangle-free strict profiles (n = 3, 4 are in the paper, Remark 10).
KNOWN = {3: 108, 4: 4008, 5: 292320, 6: 49145040}


def count_triangle_free(n):
    """Exact count: expand the profiles up to relabeling (agent 0 fixed, others a multiset)."""
    tot = 0
    for p in obstruction_free_profiles(n):
        m = math.factorial(n - 1)
        for v in Counter(p[1:]).values():
            m //= math.factorial(v)
        tot += m
    return tot * math.factorial(n)


def chart_share(recount_n6=False):
    rows = []
    for n in (3, 4, 5, 6):
        if n <= 5 or recount_n6:
            assert count_triangle_free(n) == KNOWN[n], n
        rows.append((n, KNOWN[n], math.factorial(n) ** n))
    fig, ax = plt.subplots(figsize=(7.2, 3.8), dpi=110, facecolor=SURFACE)
    ax.set_facecolor(SURFACE)
    xs = [f"{n} people" for n, _, _ in rows]
    ys = [a / b for _, a, b in rows]
    ax.bar(xs, ys, color=SERIES[0], width=0.55, edgecolor=SURFACE, linewidth=2)
    ax.set_yscale("log")
    ax.set_ylim(1e-10, 4)
    for x, y in zip(xs, ys):
        k = round(1 / y)
        if k < 1000:
            lab = f"1 in {k}"
        elif k < 10 ** 6:
            lab = f"1 in {k:,}"
        else:
            lab = f"1 in {k / 1e9:.1f} billion"
        ax.text(x, y * 2.2, lab, ha="center", fontsize=9.5, color=INK)
    ticks = [1, 1e-2, 1e-4, 1e-6, 1e-8, 1e-10]
    ax.set_yticks(ticks)
    ax.set_yticklabels(["all", "1 in 100", "1 in 10 thousand", "1 in a million",
                        "1 in 100 million", "1 in 10 billion"])
    ax.minorticks_off()
    ax.set_title("How often a randomly drawn market has no triangle pattern",
                 color=INK, fontsize=11, loc="left")
    for sp in ("top", "right"):
        ax.spines[sp].set_visible(False)
    for sp in ("left", "bottom"):
        ax.spines[sp].set_color(MUTED)
    ax.tick_params(colors=INK2)
    ax.grid(axis="y", color="#e9e8e4", lw=0.8)
    ax.set_axisbelow(True)
    fig.tight_layout()
    path = os.path.join(OUT, "share_no_triangle.png")
    fig.savefig(path, facecolor=SURFACE)
    plt.close(fig)
    print("wrote", path)


if __name__ == "__main__":
    gif_order_matters()
    gif_order_irrelevant()
    gif_shift_swaps()
    chart_share(recount_n6="--n6" in sys.argv)
