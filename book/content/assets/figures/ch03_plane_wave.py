"""A plane wave of temperature carried by a strain flow over a fixed background gradient.

Data: the layer equations
  xi' = -D^T xi,  Theta' = -S Omega,  Omega' = kappa xi_0 Theta,
with S = <J xi, G> / |xi|^2 = -pCoef 1 xi G (BoussinesqBlowup.Layer.pCoef) and J xi = (-xi_1, xi_0)
(Frame.rotJ; coordinates are numbered from 0 as in the Lean source, with index 1 vertical). The
amplitude equations are the ones of BoussinesqBlowup.TowerEstimates.TowerData.reduced_amplitude_exact and the
wave-vector equation that of Layer.hasDerivWithinAt_xiN. The layer is theta = Theta sin(xi . x). The run uses
kappa = 1, the hyperbolic strain D = diag(0.3, -0.3), the fixed gradient G = (0, -1) (warm below),
xi(0) = (2, 0.4), Theta(0) = 1, Omega(0) = 0, integrated with scipy's DOP853. The frozen growth rate
is sqrt(-S kappa xi_0) = sqrt(kappa |G|) |xi_0| / |xi| for this G.
Writes ch03-plane-wave.gif and a still ch03-plane-wave.png of the last frame.
"""

import io
import sys
from pathlib import Path

import numpy as np
from PIL import Image
from scipy.integrate import solve_ivp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

KAPPA, LAM = 1.0, 0.3
D = np.array([[LAM, 0.0], [0.0, -LAM]])
G = np.array([0.0, -1.0])
T_END = 8.0


def rhs(t, y):
    xi, Th, Om = y[:2], y[2], y[3]
    Jxi = np.array([-xi[1], xi[0]])
    S = Jxi @ G / (xi @ xi)
    return np.concatenate([-D.T @ xi, [-S * Om, KAPPA * xi[0] * Th]])


sol = solve_ivp(rhs, (0, T_END), [2.0, 0.4, 1.0, 0.0], method="DOP853", rtol=1e-11, atol=1e-13,
                dense_output=True)
ts = np.linspace(0, T_END, 801)
Y = sol.sol(ts)
xi = Y[:2]
Th = Y[2]
rate = np.sqrt(KAPPA * np.linalg.norm(G)) * np.abs(xi[0]) / np.linalg.norm(xi, axis=0)
angle = np.degrees(np.arctan2(xi[1], xi[0]))
print("Theta(T) =", Th[-1], " max rate =", rate.max(), " final angle =", angle[-1])
print("xi(T) =", xi[:, -1])

R = 6.0
grid = np.linspace(-R, R, 241)
X1, X2 = np.meshgrid(grid, grid)
mask = X1**2 + X2**2 <= R**2
cmap = fs.plt.get_cmap("RdBu_r")
theta_max = Th.max()


def draw(fig, t):
    y = sol.sol(t)
    x, th = y[:2], y[2]
    ax = fig.add_axes([0.03, 0.08, 0.42, 0.8])
    field = np.where(mask, (th / theta_max) * np.sin(x[0] * X1 + x[1] * X2), np.nan)
    ax.imshow(field, extent=(-R, R, -R, R), origin="lower", cmap=cmap, vmin=-1, vmax=1)
    ss = np.linspace(-R, R, 13)
    S1, S2 = np.meshgrid(ss, ss)
    inside = S1**2 + S2**2 <= (0.93 * R) ** 2
    ax.quiver(S1[inside], S2[inside], LAM * S1[inside], -LAM * S2[inside], color=fs.MUTED,
              scale=14, width=0.004, alpha=0.8)
    v = 1.6 * x / np.linalg.norm(x)
    ax.annotate("", xy=(v[0], v[1]), xytext=(0, 0),
                arrowprops=dict(arrowstyle="-|>", color=fs.INK, lw=2))
    ax.text(v[0] * 1.15 + 0.2, v[1] * 1.15, "ξ", fontsize=12, color=fs.INK)
    ax.set_xlim(-R, R)
    ax.set_ylim(-R, R)
    ax.axis("off")
    ax.set_title(f"t = {t:4.2f}, stripes Θ sin(ξ·x) in a strain flow (grey)", fontsize=9.5)

    ax2 = fig.add_axes([0.56, 0.56, 0.4, 0.32])
    ax2.semilogy(ts, Th, color=fs.VERMILION, lw=1.5)
    ax2.plot([t], [np.interp(t, ts, Th)], "o", color=fs.VERMILION)
    ax2.set_ylabel("amplitude Θ", fontsize=9)
    ax2.set_xlim(0, T_END)
    ax2.tick_params(labelbottom=False)
    ax3 = fig.add_axes([0.56, 0.12, 0.4, 0.36])
    ax3.plot(ts, rate, color=fs.BLUE, lw=1.5, label="frozen growth rate")
    ax3.axhline(np.sqrt(KAPPA * np.linalg.norm(G)), color=fs.MUTED, lw=0.9, ls=(0, (4, 3)))
    ax3.text(T_END - 0.1, 1.03, "√(κ|G|)", ha="right", va="bottom", fontsize=8.5, color=fs.MUTED)
    ax3.plot([t], [np.interp(t, ts, rate)], "o", color=fs.BLUE)
    ax3.set_ylim(0, 1.2)
    ax3.set_xlim(0, T_END)
    ax3.set_xlabel("time t", fontsize=9)
    ax3.set_ylabel("rate √(−Sκξ₀)", fontsize=9)


fs.setup()
frames = []
for t in np.linspace(0, T_END, 48):
    fig = fs.plt.figure(figsize=(fs.WIDTH, 4.2))
    draw(fig, t)
    fs.check_no_dashes(fig)
    buf = io.BytesIO()
    fig.savefig(buf, format="png", dpi=80, facecolor="white")
    fs.plt.close(fig)
    buf.seek(0)
    frames.append(Image.open(buf).convert("RGB").quantize(colors=48, method=Image.MEDIANCUT))
durations = [100] * (len(frames) - 1) + [1800]
out = fs.ASSETS / "ch03-plane-wave.gif"
frames[0].save(out, save_all=True, append_images=frames[1:], duration=durations, loop=0, optimize=True)
print("gif bytes", out.stat().st_size)
fig = fs.plt.figure(figsize=(fs.WIDTH, 4.2))
draw(fig, T_END)
fs.save(fig, "ch03-plane-wave.png")
