"""A temperature stripe tilted by the stirrer, growing, then parked: one stage of the reduced ODE.

Data sources, all transcribed from Lean definitions into floating point:

* BoussinesqBlowup.Reduced: `rsField` (C' = Phi, Phi' = sin(psi0 p)/psi0, Theta' = V/feedDen,
  V' = torque * Theta), `rsInit` (C = psi0 c0, Phi = 0, Theta = Theta0, V = psi0 w Theta0),
  `torque`, `overTilt`, `feedDen`, `flatZ`, `flatStep`, `flatControl`, `holdControl`, `coastSigma`
  and `bProfile`.
* BoussinesqBlowup.ReducedSystem.Dressed.Manoeuvre: `u0 = 1/5`, `flatHump`, `flatBeta`, `flatOverTiltControl`,
  `flatOverTiltField` with the trivial dressing (all epsilons and eta zero) and
  `flatRealizedControl`, which runs flatControl up to the crossing, the over tilt control for a
  window of length D, and the hold control after it.
* BoussinesqBlowup.Frame.Pinned: `childXi k c psi = k e1r psi + c e2r psi`, so the wave vector of the
  stripe makes the angle psi + atan(c/k) with the horizontal, and c/k = C/psi0.

The box point is psi0 = 0.005, c0 = 1/2, w = 1 (inside `InBox`). The landing length D is the root
of V at the end of the over tilt window, found by brentq on [1.47, 1.6], the landing interval of
the Lean windows. The state is integrated as (C, Phi, r = V/Theta, log Theta), with
r' = torque - r^2/feedDen and (log Theta)' = r/feedDen, because Theta grows by about 44 digits.
"""

import io
import math
import sys
from pathlib import Path

import numpy as np
from PIL import Image
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

PSI0, C0, W = 0.005, 0.5, 1.0
U0 = 0.2
RTOL, ATOL = 1e-11, 1e-13

# flatStep by a cumulative trapezoid table of the bump exp(-1/(y(1-y))).
_Y = np.linspace(0.0, 1.0, 200001)
_B = np.zeros_like(_Y)
_B[1:-1] = np.exp(-1.0 / (_Y[1:-1] * (1 - _Y[1:-1])))
_CUM = np.concatenate([[0.0], np.cumsum((_B[1:] + _B[:-1]) / 2 * np.diff(_Y))])
FLATZ = _CUM[-1]


def flat_step(x):
    return np.interp(np.clip(x, 0.0, 1.0), _Y, _CUM) / FLATZ


def torque(p, C):
    return math.cos(PSI0 * p) - C * math.sin(PSI0 * p) / PSI0


def over_tilt(p, C):
    return C * math.tan(PSI0 * p) / PSI0


def feed_den(C):
    return PSI0 ** 2 + C ** 2


def flat_beta(sig, D, u, C):
    h = flat_step(u / U0)
    hump = sig * u * (1 - u / D) ** 2 * (1 - flat_step((u - D + U0) / U0))
    return (C * math.tan(PSI0) / PSI0) * (1 - h) + (1 + hump) * h


def pre_rhs(s, y):
    C, Phi, r, _ = y
    p = flat_step(s)
    m = feed_den(C)
    return [Phi, math.sin(PSI0 * p) / PSI0, torque(p, C) - r * r / m, r / m]


def ot_rhs_factory(sig, D):
    def rhs(u, y):
        C, Phi, r, _ = y
        beta = flat_beta(sig, D, u, C)
        den = math.sqrt(C * C + PSI0 ** 2 * beta ** 2)
        m = feed_den(C)
        return [Phi, beta / den, C * (1 - beta) / den - r * r / m, r / m]
    return rhs


def hold_rhs(s, y):
    C, Phi, r, _ = y
    m = feed_den(C)
    return [Phi, 1.0 / math.sqrt(C * C + PSI0 ** 2), -r * r / m, r / m]


def run_stage(hold_length=0.6):
    def crossing(s, y):
        return over_tilt(flat_step(s), y[0]) - 1.0
    crossing.terminal, crossing.direction = True, 1
    y0 = [PSI0 * C0, 0.0, PSI0 * W, 0.0]
    pre = solve_ivp(pre_rhs, (0, 5), y0, method="DOP853", rtol=RTOL, atol=ATOL,
                    events=crossing, dense_output=True)
    sv, xv = float(pre.t_events[0][0]), pre.y_events[0][0]
    sig = xv[1] * math.tan(PSI0) / PSI0                       # coastSigma

    def slope(D):
        sol = solve_ivp(ot_rhs_factory(sig, D), (0, D), xv, method="DOP853", rtol=RTOL, atol=ATOL)
        return sol.y[2, -1]
    D = brentq(slope, 1.47, 1.6, xtol=1e-12)
    ot = solve_ivp(ot_rhs_factory(sig, D), (0, D), xv, method="DOP853", rtol=RTOL, atol=ATOL,
                   dense_output=True)
    xl = ot.y[:, -1].copy()
    xl[2] = 0.0
    hold = solve_ivp(hold_rhs, (0, hold_length), xl, method="DOP853", rtol=RTOL, atol=ATOL,
                     dense_output=True)
    return dict(pre=pre, ot=ot, hold=hold, sv=sv, D=D, sig=sig, xv=xv, xl=xl, T=sv + D + hold_length)


def state_and_control(st, s):
    """(C, Phi, r, log Theta) and the control p at slow time s, following flatRealizedControl."""
    sv, D = st["sv"], st["D"]
    if s <= sv:
        y = st["pre"].sol(s)
        p = float(flat_step(s))
    elif s <= sv + D:
        y = st["ot"].sol(s - sv)
        p = math.atan(PSI0 * flat_beta(st["sig"], D, s - sv, y[0]) / y[0]) / PSI0
    else:
        y = st["hold"].sol(s - sv - D)
        p = math.atan(PSI0 / y[0]) / PSI0
    return y, p


def angle_deg(C, p):
    """Angle of the wave vector childXi with the horizontal: psi + atan(c/k), c/k = C/psi0."""
    return math.degrees(PSI0 * p + math.atan(C / PSI0))


def phase_name(st, s):
    if s < 1:
        return "ramp: the stirrer tilts the parent"
    if s < st["sv"]:
        return "coast: the tilt is held"
    if s < st["sv"] + st["D"]:
        return "over tilt: pushed a hair past level"
    return "hold: the stripe is parked"


if __name__ == "__main__":
    st = run_stage()
    sv, D = st["sv"], st["D"]
    print("sv", sv, "coastSigma", st["sig"], "D", D, "log Theta at crossing", st["xv"][3],
          "log Theta at landing", st["xl"][3], "C at landing", st["xl"][0])
    grid = np.linspace(0, st["T"], 1500)
    L = np.array([state_and_control(st, s)[0][3] for s in grid])
    ang = np.array([angle_deg(*[state_and_control(st, s)[0][0], state_and_control(st, s)[1]])
                    for s in grid])
    xi_ratio = math.sqrt(1 + (st["xl"][0] / PSI0) ** 2) / math.sqrt(1 + C0 ** 2)
    print("stripe spacing shrinks by", xi_ratio, "digits of Theta", st["xl"][3] / math.log(10))
    # Frames: dense where the stripe turns, sparser later.
    frame_s = np.concatenate([np.linspace(0, 0.6, 46), np.linspace(0.62, sv, 22),
                              np.linspace(sv + 0.04, sv + D, 24), np.linspace(sv + D + 0.03, st["T"], 12)])
    fs.setup()
    xs = np.linspace(-1, 1, 260)
    X, Y = np.meshgrid(xs, xs)
    disk = X ** 2 + Y ** 2 <= 1
    frames = []
    for s in frame_s:
        y, p = state_and_control(st, s)
        phi = math.radians(angle_deg(y[0], p))
        fig = __import__("matplotlib.pyplot", fromlist=["figure"]).figure(figsize=(9, 3.9))
        ax = fig.add_axes([0.02, 0.08, 0.36, 0.82])
        field = np.sin(9.0 * (X * math.cos(phi) + Y * math.sin(phi)))
        field = np.where(disk, field, np.nan)
        ax.imshow(field, extent=(-1, 1, -1, 1), origin="lower", cmap="RdBu_r", vmin=-1.2, vmax=1.2)
        ax.add_patch(__import__("matplotlib.patches", fromlist=["Circle"]).Circle(
            (0, 0), 1, fill=False, color=fs.INK, lw=1))
        ax.annotate("", xy=(0.55 * math.cos(phi), 0.55 * math.sin(phi)), xytext=(0, 0),
                    arrowprops=dict(arrowstyle="-|>", color=fs.INK, lw=1.6))
        ax.set_xlim(-1.05, 1.05)
        ax.set_ylim(-1.05, 1.05)
        ax.set_aspect("equal")
        ax.axis("off")
        ax.set_title(phase_name(st, s), fontsize=10, loc="left")
        bx = fig.add_axes([0.47, 0.57, 0.5, 0.33])
        bx.plot(grid, L / math.log(10), color=fs.BLUE)
        bx.plot([s], [y[3] / math.log(10)], "o", color=fs.VERMILION)
        bx.set_ylabel("digits of\ntemperature\namplitude", fontsize=9)
        bx.set_xticklabels([])
        cx = fig.add_axes([0.47, 0.12, 0.5, 0.33])
        cx.plot(grid, ang, color=fs.GREEN)
        cx.plot([s], [math.degrees(phi)], "o", color=fs.VERMILION)
        cx.axhline(90, color=fs.MUTED, lw=0.8, ls="--")
        cx.set_ylabel("wave vector\nangle (degrees)", fontsize=9)
        cx.set_xlabel("slow time s")
        for a in (bx, cx):
            a.axvspan(sv, sv + D, color=fs.PAPER_2, zorder=0)
            for edge in (1.0, sv, sv + D):
                a.axvline(edge, color=fs.LINE, lw=0.8)
            a.set_xlim(0, st["T"])
        top = bx.get_ylim()[1]
        for x0, x1, name in ((0, 1, "ramp"), (1, sv, "coast"), (sv, sv + D, "over tilt"),
                             (sv + D, st["T"], "hold")):
            bx.text((x0 + x1) / 2, top * 1.02, name, ha="center", va="bottom", fontsize=8.5,
                    color=fs.MUTED)
        fs.check_no_dashes(fig)
        buf = io.BytesIO()
        fig.savefig(buf, dpi=80, facecolor="white")
        buf.seek(0)
        frames.append(Image.open(buf).convert("RGB"))
        if s == frame_s[-1]:
            fs.save(fig, "ch00-tilting-stripe.png")
        else:
            __import__("matplotlib.pyplot", fromlist=["close"]).close(fig)
    pal = [f.quantize(colors=64, method=Image.Quantize.MEDIANCUT) for f in frames]
    durations = [70] * (len(pal) - 1) + [1800]
    pal[0].save(fs.ASSETS / "ch00-tilting-stripe.gif", save_all=True, append_images=pal[1:],
                duration=durations, loop=0, optimize=True)
    print("gif bytes", (fs.ASSETS / "ch00-tilting-stripe.gif").stat().st_size)
