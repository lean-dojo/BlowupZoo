"""Zooming in on the blowup time: every zoom toward T* uncovers one more stage, taller and far shorter.

Data: the smallest staircase that `BoussinesqBlowup.Tower.Schedule.GapLaw` allows, every inequality
taken with equality as in ch04_scale_ladder.py and ch09_staircase.py: frakA 0 = 1e5,
rho 1 = 2.8e23 (frakA 0 / 1e5)^2, rho (n + 1) = e^67 frakA n ^ (2.5 + 3.17 (n - 1)) and
frakA n = frakA (n - 1) rho n. The heights are A k = frakA k / kappa at kappa = 1e5, the steps of the
staircase that `BoussinesqBlowup.SolutionConstruction.readout_grad` reads: at every time of stage k some point has a
temperature gradient of at least A k / 2. Every stage is drawn as long as the tower allows, as in
ch09_staircase.py: the first manoeuvre ends within the bound of the field
`BoussinesqBlowup.Tower.TowerData.StateCore.dur1`, 3.8 / (psi0 1 sqrt(frakA 0)), and stage k >= 1 lasts
e^0.0022 varsigma k, the bound of the field `BoussinesqBlowup.Tower.TowerData.StateCore.lengths`, with
`BoussinesqBlowup.Tower.TowerData.varsigma` (the formula of `BoussinesqBlowup.Tower.Schedule.varsigmaR`),
the steering `BoussinesqBlowup.Tower.Schedule.steerR` and the tilt `BoussinesqBlowup.Tower.Schedule.psi0R`.
`BoussinesqBlowup.Tower.Schedule.tail_time_le` bounds the sum of the stages from the second on by 0.06,
so T* = `BoussinesqBlowup.Tower.TowerData.Tstar` is finite; here T* - t k is the sum of the stage lengths
from stage k to stage 7, the later ones being below 10^(-56997). Time is measured from the start of
the first manoeuvre. Arithmetic in mpmath at 60 digits, since the heights overflow a double from the
third stage on and the stage times differ in the 15th digit. No integrator.
Each zoom level k = 0, ..., 4 shows the last w of the time before T*, with w running from T* - t k to
T* - t (k + 1), so that the start of stage k + 1 enters at the right edge and moves to the left edge.
Writes ch04-toward-tstar.gif and a still ch04-toward-tstar.png of the last frame.
"""

import io
import sys
from pathlib import Path

import mpmath as mp
import numpy as np
from PIL import Image

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

mp.mp.dps = 60
K = 8                       # stages 0 .. K - 1 are summed; frakA up to K + 1
LEVELS = 5                  # zoom levels, each uncovering the start of stage k + 1
KAPPA = mp.mpf("1e5")

frakA = {0: mp.mpf("1e5")}
rho = {1: mp.mpf("2.8e23") * (frakA[0] / mp.mpf("1e5")) ** 2}
frakA[1] = frakA[0] * rho[1]
for n in range(1, K + 1):
    rho[n + 1] = mp.e ** 67 * frakA[n] ** (mp.mpf("2.5") + mp.mpf("3.17") * (n - 1))
    frakA[n + 1] = frakA[n] * rho[n + 1]


def steer(m):
    if m <= 2:
        return mp.mpf("0.45") / mp.sqrt(2)
    return mp.mpf("55.2") * frakA[m - 1] ** (mp.mpf(1) / 3) * rho[m - 1] ** (-mp.mpf(1) / 2)


def psi0(m):
    return steer(m) * frakA[m - 1] ** (-mp.mpf(1) / 3)


def varsigma(k):
    return (mp.mpf("1.09") * frakA[k - 1] ** (-mp.mpf(1) / 2)
            + mp.mpf("3.8") / steer(k + 1) * frakA[k] ** (-mp.mpf(1) / 6))


length = {0: mp.mpf("3.8") / (psi0(1) * mp.sqrt(frakA[0]))}
for k in range(1, K):
    length[k] = mp.e ** mp.mpf("0.0022") * varsigma(k)
tau = {k: mp.fsum(length[j] for j in range(k, K)) for k in range(K)}     # T* - t k
assert mp.fsum(length[k] for k in range(2, K)) <= mp.mpf("0.06")
digits = {k: float(mp.log10(frakA[k] / KAPPA)) for k in range(K)}           # log10 A k
y_of = {k: digits[k] + 1 for k in range(K)}                                 # digits of A k
Y_TOP = 3e7


def exp10(x):
    """A power of ten in mathtext, rounded the way the labels need."""
    return f"10^{{{x:.1f}}}" if abs(x) < 100 else f"10^{{{x:.0f}}}"


def main():
    fs.setup()
    print("kappa", mp.nstr(KAPPA, 3), " frakA 0", mp.nstr(frakA[0], 3))
    print("log10 of the heights A k:", [round(digits[k], 3) for k in range(K)])
    print("digits drawn:", [round(y_of[k], 1) for k in range(K)])
    print("log10 of the stage lengths:", [round(float(mp.log10(length[k])), 3) for k in range(K)])
    print("log10 of T* - t k:", [round(float(mp.log10(tau[k])), 3) for k in range(K)])
    print("T* after the first manoeuvre starts:", mp.nstr(tau[0], 17), " t 1:", mp.nstr(length[0], 8))

    # Each level moves the start of stage k + 1 across the window: x = 1 - tau (k + 1) / w.
    xs = [0.995, 0.97, 0.9, 0.78, 0.6, 0.42, 0.25, 0.1, 0.0]
    frames_w = [(0, tau[0])]
    for k in range(LEVELS):
        for x in xs:
            if x < 1 - tau[k + 1] / tau[k]:
                frames_w.append((k, tau[k + 1] / (1 - x)))

    def draw(fig, k, w):
        ax = fig.add_axes([0.08, 0.14, 0.565, 0.70])
        def pos(j):
            """Position of the start t j of stage j in the window, as a float in [0, 1]."""
            return float(1 - tau[j] / w) if j < K else 1.0

        visible = [j for j in range(K) if pos(j + 1) > 0 and pos(j) < 1]
        for j in visible:
            x0, x1 = max(pos(j), 0.0), min(pos(j + 1), 1.0)
            if x1 - x0 < 1e-9:
                continue
            ax.plot([x0, x1], [y_of[j], y_of[j]], color=fs.VERMILION, lw=2.4, solid_capstyle="butt")
            if j + 1 < K and x1 < 1.0:
                ax.plot([x1, x1], [y_of[j], y_of[j + 1]], color=fs.VERMILION, lw=1.2)
            if x1 - x0 > 0.3:
                name = "A₀ = 1" if j == 0 else rf"$A_{j} = {exp10(digits[j])}$"
                last = (rf"lasts ${exp10(float(mp.log10(length[j])))}$" if j >= 1 else
                        f"its manoeuvre lasts {float(length[0]):.3f}")
                xm = (x0 + x1) / 2
                ax.text(xm, y_of[j] * 1.6, f"stage {j}", ha="center", va="bottom", fontsize=10.5)
                ax.text(xm, y_of[j] * 0.62, name + "\n" + last, ha="center", va="top", fontsize=9.5,
                        linespacing=1.4)
        # Every later stage starts within 10^(-50) of the right edge: a wall of steps up to infinity.
        first_hidden = next(j for j in range(K) if pos(j) >= 1 - 1e-6)
        ax.plot([1, 1], [y_of[first_hidden - 1], Y_TOP], color=fs.VERMILION, lw=2.4)
        ax.annotate(f"stages {first_hidden}, {first_hidden + 1}, {first_hidden + 2}, ...\n"
                    "all start in here", xy=(0.994, 2.2e6), xytext=(0.9, 2.2e6),
                    fontsize=9.5, ha="right", va="center",
                    arrowprops=dict(arrowstyle="-|>", color=fs.MUTED, lw=0.9))
        ax.set_yscale("log")
        ax.set_ylim(0.15, Y_TOP)
        ax.set_xlim(-0.01, 1.012)
        ax.set_yticks([1, 10, 100, 1e3, 1e4, 1e5, 1e6, 1e7])
        ax.set_yticklabels(["1", "10", "100", "1000", "10⁴", "10⁵", "10⁶", "10⁷"])
        ax.set_ylabel("digits of the height A", fontsize=10)
        ax.set_xticks([0, 1])
        lw = float(mp.log10(w))
        whole = w == tau[0]
        size = f"{float(w):.3f}" if lw > -3 else rf"${exp10(lw)}$"
        ax.set_xticklabels(["0" if whole else rf"$T^*$ $-$ {size}", r"$T^*$"], fontsize=10)
        ax.tick_params(labelsize=9.5)
        ax.grid(axis="x", visible=False)
        ax.set_title(f"zoom {k + 1}: " + (f"from the start of the first manoeuvre to T*, {size}"
                                          if whole else f"the last {size} of the time before T*"),
                     fontsize=11, loc="left")

        # Right: where the window is on the whole staircase.
        ov = fig.add_axes([0.745, 0.14, 0.235, 0.70])
        zs = [float(-mp.log10(tau[j])) for j in range(1, K)]
        ys = [y_of[j] for j in range(1, K)]
        ov.step(zs, ys, where="post", color=fs.VERMILION, lw=1.6)
        ov.plot(zs, ys, "o", color=fs.VERMILION, ms=4)
        for j, (z, y) in enumerate(zip(zs[:5], ys[:5]), start=1):
            ov.text(z * 0.8, y * 1.9, f"$t_{j}$", fontsize=9.5, ha="right")
        ov.axvline(max(-lw, 0.35), color=fs.BLUE, lw=1.6)
        ov.set_xscale("log")
        ov.set_yscale("log")
        ov.set_xlim(0.35, 2e5)
        ov.set_ylim(0.5, Y_TOP)
        ov.set_xticks([1, 10, 100, 1e3, 1e4, 1e5])
        ov.set_xticklabels(["1", "10", "100", "1000", "10⁴", "10⁵"])
        ov.set_yticks([1, 100, 1e4, 1e6])
        ov.set_yticklabels(["1", "100", "10⁴", "10⁶"])
        ov.tick_params(labelsize=9)
        ov.set_xlabel(r"$-\log_{10}(T^* - t)$", fontsize=9.5)
        ov.set_title("the window (blue)", fontsize=10.5, loc="left")

    frames = []
    for k, w in frames_w:
        fig = fs.plt.figure(figsize=(fs.WIDTH, 3.9))
        draw(fig, k, w)
        fs.check_no_dashes(fig)
        buf = io.BytesIO()
        fig.savefig(buf, format="png", dpi=80, facecolor="white")
        fs.plt.close(fig)
        buf.seek(0)
        frames.append(Image.open(buf).convert("RGB").quantize(colors=48, method=Image.MEDIANCUT))
    durations = [100] * len(frames)
    for i, (k, w) in enumerate(frames_w):
        if any(w == tau[j] for j in range(1, LEVELS + 1)):
            durations[i] = 700                # a pause each time a stage fills the window
    durations[-1] = 1800
    out = fs.ASSETS / "ch04-toward-tstar.gif"
    frames[0].save(out, save_all=True, append_images=frames[1:], duration=durations, loop=0,
                   optimize=True)
    print("frames", len(frames), "gif bytes", out.stat().st_size)
    fig = fs.plt.figure(figsize=(fs.WIDTH, 3.9))
    draw(fig, *frames_w[-1])
    fs.save(fig, "ch04-toward-tstar.png")


if __name__ == "__main__":
    main()
