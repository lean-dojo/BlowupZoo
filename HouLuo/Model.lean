/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PDE.Analysis.Fourier.HilbertTransform.Periodic.LogSinePotential
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The Hou–Luo model on the circle

The model is the system `ω_t + u ω_x = θ_x`, `θ_t + u θ_x = 0`, (1.7a) and (1.7b) of Choi, Hou,
Kiselev, Luo, Šverák and Yao, for a vorticity `ω` and a temperature `θ` of period `L` in `x`.
The velocity is given by the vorticity through (4.1) of the paper,

`u (x) = (1 / π) ∫₀ᴸ ω (y) log |sin (π (x - y) / L)| dy`,

which is LeanPDE's periodic log-sine potential `PDE.Analysis.logSinePotential` of `ω`. Its
derivative is the periodic Hilbert transform of `ω`, the Biot–Savart law (1.1): for `ω` of class
`C¹`, LeanPDE's `PDE.Analysis.hasDerivAt_logSinePotential` and
`PDE.Analysis.fourierCoeffOn_logSinePotential_deriv` prove this as an identity of Fourier
coefficients.

`HouLuo.IsSolution L T ω θ` says that `ω` and `θ` solve the model on the time interval `[0, T]`.
Fields take the spatial variable before time, as in LeanPDE's De Gregorio model.

## The class of solutions

A solution has `ω` of class `C¹` and `θ` of class `C²` on the closed slab `ℝ × [0, T]`, in the
sense of `ContDiffOn`: at the times `0` and `T` the derivatives are one-sided. Both are periodic
in `x`, and the two equations hold for `0 < t < T`. The paper asks for a smooth solution. A smooth
solution on `[0, T]` is in this class, so a theorem that excludes solutions of this class excludes
smooth ones. The vorticity and the derivative `θ_x`, which forces it, have the same regularity, as
in the well-posedness class `(θ₀ₓ, ω₀) ∈ Hˢ × Hˢ` of Section 2.1 of the paper. For `T < 0` the
slab is empty and every pair of fields is a solution.

## References

* K. Choi, T. Y. Hou, A. Kiselev, G. Luo, V. Šverák, and Y. Yao, "On the finite-time blowup of a
  one-dimensional model for the three-dimensional axisymmetric Euler equations", *Comm. Pure
  Appl. Math.* 70 (2017), no. 11, 2218-2243; numbering of arXiv:1407.4776v2, (1.1), (1.7) and
  (4.1). <https://doi.org/10.1002/cpa.21697> <https://arxiv.org/abs/1407.4776v2>
-/

@[expose] public noncomputable section

open Set Real
open PDE.Analysis (logSinePotential)

namespace HouLuo

/-- The fields `ω` and `θ`, of period `L` in space, solve the Hou–Luo model
`ω_t + u ω_x = θ_x`, `θ_t + u θ_x = 0` on the time interval `[0, T]`, where `u` is the velocity
`(1 / π) ∫₀ᴸ ω (y) log |sin (π (x - y) / L)| dy` of `ω`, (4.1) of Choi, Hou, Kiselev, Luo, Šverák
and Yao: LeanPDE's `logSinePotential L` of `ω`. The vorticity `ω` is `C¹` and the temperature `θ`
is `C²` on the closed slab `ℝ × [0, T]`, and the equations hold for `0 < t < T`. -/
structure IsSolution (L T : ℝ) (ω θ : ℝ → ℝ → ℝ) : Prop where
  /-- The vorticity is `C¹` on the closed slab. -/
  contDiffOn_vorticity : ContDiffOn ℝ 1 (Function.uncurry ω) (univ ×ˢ Icc 0 T)
  /-- The temperature is `C²` on the closed slab. -/
  contDiffOn_temperature : ContDiffOn ℝ 2 (Function.uncurry θ) (univ ×ˢ Icc 0 T)
  /-- The vorticity has period `L`. -/
  periodic_vorticity : ∀ t ∈ Icc 0 T, Function.Periodic (ω · t) L
  /-- The temperature has period `L`. -/
  periodic_temperature : ∀ t ∈ Icc 0 T, Function.Periodic (θ · t) L
  /-- The vorticity equation `ω_t + u ω_x = θ_x`, (1.7a). -/
  vorticity_eq : ∀ x, ∀ t ∈ Ioo 0 T,
    deriv (ω x) t + logSinePotential L (ω · t) x * deriv (ω · t) x = deriv (θ · t) x
  /-- The temperature equation `θ_t + u θ_x = 0`, (1.7b). -/
  temperature_eq : ∀ x, ∀ t ∈ Ioo 0 T,
    deriv (θ x) t + logSinePotential L (ω · t) x * deriv (θ · t) x = 0

/-- The fields `ω = 0`, `θ = c` solve the model on every time interval, so the class of solutions
is not empty. -/
theorem isSolution_const (L T c : ℝ) : IsSolution L T (fun _ _ ↦ 0) (fun _ _ ↦ c) where
  contDiffOn_vorticity := contDiffOn_const
  contDiffOn_temperature := contDiffOn_const
  periodic_vorticity := fun _ _ _ ↦ rfl
  periodic_temperature := fun _ _ _ ↦ rfl
  vorticity_eq := fun x t _ ↦ by simp [logSinePotential]
  temperature_eq := fun x t _ ↦ by simp [logSinePotential]

end HouLuo
