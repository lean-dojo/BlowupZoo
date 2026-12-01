/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.NodeFormulas

/-!
# Values of the residual tables of an odd field

At a point with `sin β ≠ 0` the weighted residual table of an odd field at a profile `A` (with
spectral parameter `0`) is the sum of the drift, the two transports, the radial Laplacian and the
pressure gradient, whose values are explicit in the velocity and pressure tables
(`CompactifiedTrig.eval_drift` and its neighbours), minus the angular Laplacian
`s⁻² cos β · N_k / sin β`, where the numerator `N_k` is explicit in the quotients
`X₁ = ∂_θ U_0 / sin θ`, `X₂ = U_1 / sin θ`, `X₃ = U_2 / sin θ` and their θ-derivatives
(`eval_angularLaplacianNumerator_zero` and its neighbours). The quotients and their derivatives are
given by the velocity tables through `eval_eq_div_of_eval_mul_sin_θ`,
`eval_dθ_eq_div_of_eval_mul_sin_θ` and `eval_dθ_dθ_eq_div_of_eval_mul_sin_θ` off the axis and by
`eval_zero_of_eval_mul_sin_θ` and `eval_dθ_zero_of_eval_mul_sin_θ` on it. These are the formulas
from which node values of the residual tables are computed.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2

variable {Mβ Mθ Nβ Nθ : ℕ} (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (β θ : ℝ)

/-- The radial angular-Laplacian numerator evaluates through the sine-divided radial derivative and
polar velocity, without θ divisions. -/
theorem eval_angularLaplacianNumerator_zero :
    (angularLaplacianNumerator U 0).eval β θ =
      2 * Real.cos θ * (radialDθDivSinθ U).eval β θ +
        Real.sin θ * (radialDθDivSinθ U).dθ.eval β θ -
        4 * Real.cos θ * (polarDivSinθ U).eval β θ -
        2 * Real.sin θ * (polarDivSinθ U).dθ.eval β θ - 2 * (U 0).eval β θ := by
  simp (disch := omega) only [angularLaplacianNumerator, Matrix.cons_val_zero, eval_smul,
    eval_add, eval_sub, eval_resize, eval_mul, eval_sinθ, eval_cosθ, Algebra.algebraMap_self,
    RingHom.id_apply]
  ring

/-- The polar angular-Laplacian numerator evaluates through the sine-divided polar velocity and its
first two θ derivatives, plus twice the radial θ derivative. -/
theorem eval_angularLaplacianNumerator_one :
    (angularLaplacianNumerator U 1).eval β θ =
      -2 * Real.sin θ * (polarDivSinθ U).eval β θ +
        3 * Real.cos θ * (polarDivSinθ U).dθ.eval β θ +
        Real.sin θ * (polarDivSinθ U).dθ.dθ.eval β θ + 2 * (U 0).dθ.eval β θ := by
  simp (disch := omega) only [angularLaplacianNumerator, Matrix.cons_val_one,
    Matrix.cons_val_zero, eval_smul, eval_add, eval_resize, eval_mul, eval_sinθ, eval_cosθ,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- The swirl angular-Laplacian numerator evaluates through the sine-divided swirl velocity and its
first two θ derivatives. -/
theorem eval_angularLaplacianNumerator_two :
    (angularLaplacianNumerator U 2).eval β θ =
      -2 * Real.sin θ * (swirlDivSinθ U).eval β θ +
        3 * Real.cos θ * (swirlDivSinθ U).dθ.eval β θ +
        Real.sin θ * (swirlDivSinθ U).dθ.dθ.eval β θ := by
  simp (disch := omega) only [angularLaplacianNumerator, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, eval_smul, eval_add, eval_resize, eval_mul, eval_sinθ, eval_cosθ,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- Off `sin β = 0` the angular Laplacian is `s⁻² cos β N_k / sin β`. -/
theorem eval_originAngularLaplacian_of_sin_ne_zero {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ}
    (hU : OriginSupported U) (s : ℝ) {β : ℝ} (hβ : Real.sin β ≠ 0) (θ : ℝ)
    (h₁ : Mβ ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) (k : Fin 3) :
    (originAngularLaplacian s U k : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      1 / s ^ 2 * (Real.cos β * (angularLaplacianNumerator U k).eval β θ / Real.sin β) := by
  have hq := hU.eval_divSinβOfCos_angularLaplacianNumerator k β θ
  have h1 := hU.one_le
  rw [originAngularLaplacian, eval_smul, eval_resize (by omega) (by omega), eval_mul, eval_cosβ,
    ← hq]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  field_simp

end NavierStokes.SpectralProfile.CompactifiedTrig

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 Set
open NavierStokes.SpectralProfile.CompactifiedTrig (drift convection radialLaplacian
  originAngularLaplacian pressureGradient)

namespace OddCoefficients

variable {M L N K Nβ Nθ : ℕ} (B : OddCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K) (μ : ℝ)

variable (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ)
include h₁ h₂

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
