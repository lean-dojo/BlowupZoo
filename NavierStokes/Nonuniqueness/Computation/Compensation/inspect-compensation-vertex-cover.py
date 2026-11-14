#!/usr/bin/env python3
"""Float64 study of the vertex cover of the compensation maximum (Hou, Wang and Yang, (4.46)).

Reads the 270,000 stored coefficient words of the compensation matrix, evaluates the six
entries at the vertices (rho, theta) = (i / Nr, (pi / 2) (j / Nt)) of a uniform cover, and
reports the largest eigenvalue over the vertices together with the bilinear cell remainder
M2 (pi / (2 Nr))^2 / 8 + A0 (pi / (2 Nt))^2 / 8 of each entry, where M2 and A0 are the absolute
second moments of the coefficients, and the Frobenius norm of the remainder matrix. The Lean
certificate uses Nr = 512, Nt = 1024: vertex threshold 287/64, entry rounding 1/80000, cell
budget 1247/80000. These floats choose the cover; they are not proof evidence.

Usage, from the repository root (about a minute with two BLAS threads):
  OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 nice -n 19 python3 -B \\
      NavierStokes/Nonuniqueness/Computation/Compensation/inspect-compensation-vertex-cover.py
"""

import argparse
import struct
from pathlib import Path

import numpy as np

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "lakefile.lean").is_file())
DATA = ROOT / "NavierStokes/Nonuniqueness/Profile/Data/Compensation"
NAMES = ("A11", "A12", "A13", "A22", "A23", "A33")
RADIAL_SINE = (0, 0, 1, 0, 1, 1)
ANGULAR_SINE = (0, 1, 1, 0, 1, 0)


def coefficients():
    out = []
    for name in NAMES:
        text = (DATA / f"{name}.hex").read_text().strip()
        words = [int(text[16 * k:16 * k + 16], 16) for k in range(len(text) // 16)]
        values = [struct.unpack(">d", struct.pack(">Q", w))[0] for w in words]
        out.append(np.array(values).reshape(300, 150))
    return out


def frequencies(slot):
    m, l = np.arange(300), np.arange(150)
    radial = 2 * m + 1 + RADIAL_SINE[slot]
    angular = [2 * l, 2 * l + 2, 2 * l + 1, 2 * l, 2 * l + 2, 2 * l][slot]
    return radial, angular


def basis(x, f, sine):
    return np.sin(np.outer(x, f)) if sine else np.cos(np.outer(x, f))


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--radial", type=int, default=512)
    parser.add_argument("--angular", type=int, default=1024)
    args = parser.parse_args()
    nr, nt = args.radial, args.angular
    c = coefficients()
    t = np.pi / 2 * np.arange(nr + 1) / nr
    theta = np.pi / 2 * np.arange(nt + 1) / nt
    entries, errors = [], []
    for slot in range(6):
        fr, fa = frequencies(slot)
        a = np.abs(c[slot])
        m2 = (a * fr[:, None] ** 2).sum()
        a0 = (a * fa[None, :] ** 2).sum()
        errors.append(m2 * (np.pi / (2 * nr)) ** 2 / 8 + a0 * (np.pi / (2 * nt)) ** 2 / 8)
        entries.append(basis(t, fr, RADIAL_SINE[slot]) @ c[slot] @
                       basis(theta, fa, ANGULAR_SINE[slot]).T)
        print(f"{NAMES[slot]}: budget {a.sum():.6f}, M2 {m2:.3f}, A0 {a0:.3f}, "
              f"cell remainder {errors[-1]:.4e}")
    e = entries
    q = np.stack([np.stack([e[0], e[1], e[2]], -1), np.stack([e[1], e[3], e[4]], -1),
                  np.stack([e[2], e[4], e[5]], -1)], -2)
    top = np.linalg.eigvalsh(q)[..., -1]
    i, j = np.unravel_index(np.argmax(top), top.shape)
    frob = np.sqrt(errors[0] ** 2 + errors[3] ** 2 + errors[5] ** 2 +
                   2 * (errors[1] ** 2 + errors[2] ** 2 + errors[4] ** 2))
    print(f"cover {nr} x {nt}: {(nr + 1) * (nt + 1)} vertices")
    print(f"largest vertex eigenvalue {top[i, j]:.6f} at rho = {i / nr:.6f}, "
          f"theta = {theta[j]:.6f}")
    print(f"Frobenius norm of the cell remainder {frob:.6f} (budget {1247 / 80000:.6f})")
    print(f"vertex margin to 287/64: {287 / 64 - top[i, j]:.6f}")


if __name__ == "__main__":
    main()
