"""Figure 12.2: the energy of the difference of two solutions under the Grönwall bound.

The uniqueness proof in BoussinesqBlowup.Uniqueness.LipschitzSolutions writes
y(t) for the squared L2 norm of the difference of two solutions (velocity part plus temperature
part). The energy identity (uniqueness_lipschitz_auxIncr) and the energy inequality
(uniqueness_lipschitz_auxEnergy) give y(s) - y(0) <= K * integral_0^s y with K = 8 M + |kappa|,
where M is a common Lipschitz and gradient bound of the four fields and kappa the buoyancy
coefficient. For a start y(0) > 0 this only bounds y by y(0) exp(K t), which is the classical
Grönwall curve, drawn for three starting values in units of K t. For the start y(0) = 0 of
uniqueness_lipschitz_auxConclude the bound is y(0) exp(K t) = 0, which is what uniq_gronwall proves:
y(s) <= K * integral_0^s y forces y <= 0. The starting values 1, 1/2 and 1/10 are illustrative; the
curves are exact arithmetic. The increments argument that gives the energy identity is drawn by
ch12_short_steps.py, which imports check_source from here.

Data sources: the modules under BoussinesqBlowup/Uniqueness/ (uniq_gronwall,
uniq_eq_integral_of_sq_increments, uniqueness_lipschitz_auxIncr, uniqueness_lipschitz_auxEnergy,
uniqueness_lipschitz_auxConclude and the constant 8 * Mx + |kappa| in uniqueness_lipschitz).
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()

SOURCE = fs.REPO / "BoussinesqBlowup" / "Uniqueness"  # the uniqueness proof


def check_source() -> None:
    """Fail loudly if the statements this figure depicts are no longer in the source."""
    text = "\n".join(f.read_text() for f in sorted(SOURCE.rglob("*.lean")))
    for needle in ("theorem uniq_gronwall", "theorem uniq_eq_integral_of_sq_increments",
                   "|D| ≤ C * s ^ 2 / N", "8 * (Mx : ℝ) + |κ|", "3 * G ^ 2"):
        if needle not in text:
            raise SystemExit(f"not found in {SOURCE.name}: {needle!r}")


def main() -> None:
    check_source()
    fig, left = fs.figure(3.6)

    kt = np.linspace(0.0, 3.0, 301)
    starts = [(1.0, fs.VERMILION, "-"), (0.5, fs.ORANGE, "--"), (0.1, fs.PURPLE, "-.")]
    for y0, colour, style in starts:
        left.plot(kt, y0 * np.exp(kt), color=colour, linestyle=style,
                  label=f"y(0) = {y0:g}:  y(0) exp(Kt)")
    left.plot(kt, 0.0 * kt, color=fs.BLUE, linewidth=3.0, label="y(0) = 0:  y stays 0")
    left.set_xlabel("K t,  with K = 8M + |κ|")
    left.set_ylabel("energy of the difference y(t)")
    left.set_title("Grönwall bound")
    left.set_xlim(0, 3)
    left.set_ylim(-0.6, 21)
    left.legend(loc="upper left")

    fs.save(fig, "ch12-energy.png")


if __name__ == "__main__":
    main()
