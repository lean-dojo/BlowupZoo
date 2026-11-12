"""One stage on a timeline: start of the manoeuvre, ramp, coast, crossing, over tilt, landing and hold.

Data sources, all transcribed from Lean definitions into floating point (the integrator is the
one of ch00_tilting_stripe.py, copied here so that each figure script stands alone):

* BoussinesqBlowup.Reduced: `rsField` (C' = Phi, Phi' = sin(psi0 p)/psi0, Theta' = V/feedDen,
  V' = torque * Theta), `rsInit`, `torque`, `overTilt`, `feedDen`, `flatStep`, `flatControl`,
  `holdControl`, `coastSigma` and `bProfile`.
* BoussinesqBlowup.ReducedSystem.Dressed.Manoeuvre: `u0 = 1/5`, `flatHump`, `flatBeta`, `flatOverTiltControl`,
  `flatOverTiltField` with the trivial dressing, and `flatRealizedControl`.
* BoussinesqBlowup.Frame.Pinned: `childXi k c psi = k e1r psi + c e2r psi`, with k constant along a
  stage. The gradient of Theta sin(xi . x) at the origin is Theta xi, so the
  gradient of the layer at the origin is proportional to Theta sqrt(1 + (C/psi0)^2), using
  c/k = C/psi0. The top panel draws the base 10 logarithm of that quantity divided by its value at
  the start of the manoeuvre. The child was seeded earlier and has already grown during the wait.

The box point is psi0 = 0.005, c0 = 1/2, w = 1, with landing length D found by brentq on
[1.47, 1.6]. The state is integrated as (C, Phi, r = V/Theta, log Theta).
"""

import math
import sys
from pathlib import Path

import numpy as np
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
        return "ramp: the stirrer turns on"
    if s < st["sv"]:
        return "coast: the stirrer holds its speed"
    if s < st["sv"] + st["D"]:
        return "over tilt: pushed a hair past level"
    return "hold: the stripe is parked"


if __name__ == "__main__":
    st = run_stage()
    sv, D, T = st["sv"], st["D"], st["T"]
    grid = np.linspace(0, T, 2000)
    states = [state_and_control(st, s) for s in grid]
    C = np.array([y[0] for y, _ in states])
    logTh = np.array([y[3] for y, _ in states])
    ctrl = np.array([p for _, p in states])
    grad = (logTh + 0.5 * np.log(1 + (C / PSI0) ** 2) - 0.5 * math.log(1 + C0 ** 2)) / math.log(10)
    k1 = np.searchsorted(grid, 1.0)
    kv = np.searchsorted(grid, sv)
    kl = np.searchsorted(grid, sv + D)
    print("gradient digits at s = 1:", grad[k1], " at crossing:", grad[kv], " at landing:", grad[kl],
          " at end:", grad[-1])
    print("sv", sv, "D", D, "control at landing", ctrl[kl])

    fs.setup()
    fig = fs.plt.figure(figsize=(fs.WIDTH, 5.0))
    ax = fig.add_axes([0.09, 0.47, 0.88, 0.45])
    ax.plot(grid, grad, color=fs.VERMILION, lw=1.8)
    ax.set_ylabel("digits gained by the\nlayer gradient at 0", fontsize=9)
    ax.tick_params(labelbottom=False)
    bx = fig.add_axes([0.09, 0.22, 0.88, 0.2])
    bx.plot(grid, ctrl, color=fs.BLUE, lw=1.5)
    bx.set_ylabel("stirrer angle\nψ / ψ₀", fontsize=9)
    bx.set_ylim(-0.1, 1.25)
    bx.tick_params(labelbottom=False)
    cx = fig.add_axes([0.09, 0.08, 0.88, 0.1])
    phases = [(0, 1, "ramp", fs.SKY), (1, sv, "coast", fs.GREEN), (sv, sv + D, "over tilt", fs.ORANGE),
              (sv + D, T, "hold", fs.PURPLE)]
    for x0, x1, name, colour in phases:
        cx.add_patch(fs.plt.Rectangle((x0, 0), x1 - x0, 1, color=colour, alpha=0.35, lw=0))
        cx.text((x0 + x1) / 2, 0.5, name, ha="center", va="center", fontsize=9)
    cx.set_ylim(0, 1)
    cx.set_yticks([])
    cx.set_xlabel("slow time s")
    for a in (ax, bx, cx):
        a.set_xlim(0, T)
        for edge in (1.0, sv, sv + D):
            a.axvline(edge, color=fs.LINE, lw=0.8, zorder=0)
    for a in (ax, bx):
        a.axvspan(sv, sv + D, color=fs.PAPER_2, zorder=0)
    ymax = grad.max()
    for x0, label, dx, dy in ((0.0, "start", 0.14, 0.0), (sv, "crossing", 0.05, 0.12 * ymax),
                              (sv + D, "landing", 0.05, 0.12 * ymax)):
        y0 = np.interp(x0, grid, grad)
        ax.annotate(label, xy=(x0, y0), xytext=(x0 + dx, y0 + dy), fontsize=9, va="center" if dy == 0 else "bottom",
                    arrowprops=dict(arrowstyle="-", color=fs.MUTED, lw=0.8))
    ax.set_ylim(-0.05 * ymax, 1.25 * ymax)
    fs.save(fig, "ch04-one-stage.png")
