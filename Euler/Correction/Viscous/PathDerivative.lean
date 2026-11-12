/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Viscosity.Defect
public import Euler.Correction.Viscosity.Cauchy

/-!
# Pointwise viscous derivatives as a path

A pointwise time derivative of the viscous correction, given at each time by the
right-hand side of (3.51), is packaged here as the derivative of the continuous path. This
lets the limit arguments of §3.6 work with continuous paths.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.ViscousPathDerivative

open Set Euler.CylinderSobolevSpace Euler.SobolevHeatGenerator Euler.ViscosityDefect
  Euler.ViscosityCauchy Euler.VolterraConvolution

variable (period : ℝ) [Fact (0 < period)]

/-- The pointwise viscous derivative equals evaluation of its continuous source path. -/
theorem hasDerivAt_path {s q : ℕ} (hs : 2 ≤ s) (ν T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period s))
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (r : ℝ) (hr : r ∈ Ioo 0 T)
    (hd : HasDerivAt (fun x ↦ value period (extendPath T hT u x))
      (ν • laplacianEvaluation period s hs (u ⟨r, hr.1.le, hr.2.le⟩) +
        value period (f ⟨r, hr.1.le, hr.2.le⟩)) r) :
    HasDerivAt (extendPath T hT (valuePath period T u))
      (extendPath T hT (viscousDefect period hs ν T u + valuePath period T f) r) r := by
  apply hd.congr_deriv
  change _ = (viscousDefect period hs ν T u + valuePath period T f) (projIcc 0 T hT r)
  rw [projIcc_of_mem hT ⟨hr.1.le, hr.2.le⟩]
  rfl

end Euler.ViscousPathDerivative
