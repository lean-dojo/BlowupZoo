"""An odd temperature field and the spin that buoyancy gives the fluid at the origin.

Data: the analytic odd field theta(x) = x0 exp(-|x|^2), which is odd under x -> -x as InClassP
asks, with kappa = 1. Buoyancy is kappa theta e1 (the right side of the momentum equation in
BoussinesqBlowup.ClassicalBoussinesq). Coordinates are numbered from 0 as in the Lean source,
with x1 vertical. Taking the curl gives the source kappa d0 theta of the
vorticity equation (the term subtracted in BoussinesqBlowup.SolutionConstruction.Designed.fOmega), and at the
origin, where an odd velocity vanishes (Layer.U_apply_zero), this is the torque law. The right
panel shows kappa d0 theta and the velocity it produces from rest in unit time, u = grad-perp of
the inverse Laplacian of kappa d0 theta, computed by FFT on a periodic box of side 24.
"""

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

KAPPA = 1.0
L, n = 24.0, 512
g = (np.arange(n) - n // 2) * (L / n)
X1, X2 = np.meshgrid(g, g)
theta = X1 * np.exp(-(X1**2 + X2**2))
source = KAPPA * (1 - 2 * X1**2) * np.exp(-(X1**2 + X2**2))   # kappa d0 theta (X1 is the book x0)

# u = perp grad psi with Laplacian psi = source (so curl u = source)
k = 2 * np.pi * np.fft.fftfreq(n, d=L / n)
K1, K2 = np.meshgrid(k, k)
K2sum = K1**2 + K2**2
K2sum[0, 0] = 1.0
psi_hat = -np.fft.fft2(np.fft.ifftshift(source)) / K2sum
psi_hat[0, 0] = 0.0
u1 = np.fft.fftshift(np.real(np.fft.ifft2(-1j * K2 * psi_hat)))
u2 = np.fft.fftshift(np.real(np.fft.ifft2(1j * K1 * psi_hat)))
i0 = n // 2
print("torque at origin kappa d0 theta(0) =", source[i0, i0], " |u(0)| =", abs(u1[i0, i0]) + abs(u2[i0, i0]))

fs.setup()
fig = fs.plt.figure(figsize=(fs.WIDTH, 4.3))
view = (np.abs(g) <= 2.2)
sl = np.ix_(view, view)
ext = (-2.2, 2.2, -2.2, 2.2)
cmap = fs.plt.get_cmap("RdBu_r")

ax = fig.add_axes([0.05, 0.1, 0.4, 0.78])
ax.imshow(theta[sl], extent=ext, origin="lower", cmap=cmap, vmin=-0.45, vmax=0.45)
q = np.linspace(-1.8, 1.8, 9)
Q1, Q2 = np.meshgrid(q, q)
bq = KAPPA * Q1 * np.exp(-(Q1**2 + Q2**2))
ax.quiver(Q1, Q2, 0 * bq, bq, color=fs.INK, scale=3.0, width=0.005)
ax.plot(0, 0, "o", color=fs.INK, ms=4)
ax.set_title("temperature θ, odd under x ↦ −x,\nand the buoyancy κθ pushing up or down", fontsize=9.5)
ax.set_xlabel("x₀")
ax.set_ylabel("x₁")
ax.grid(False)

ax = fig.add_axes([0.55, 0.1, 0.4, 0.78])
vmax = np.abs(source[sl]).max()
ax.imshow(source[sl], extent=ext, origin="lower", cmap=cmap, vmin=-vmax, vmax=vmax)
ax.streamplot(g[view], g[view], u1[sl], u2[sl], color=fs.INK, density=0.9, linewidth=0.7, arrowsize=0.8)
ax.plot(0, 0, "o", color=fs.INK, ms=4)
ax.set_title("vorticity made per unit time, κ ∂₀θ,\nand the flow it starts from rest", fontsize=9.5)
ax.set_xlabel("x₀")
ax.set_xlim(-2.2, 2.2)
ax.set_ylim(-2.2, 2.2)
ax.grid(False)
fs.save(fig, "ch03-torque.png")
