/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.TrigOperators

/-!
# Weighted tables of the velocity and of its derivative

The compactified change of variables `x = s tan β · ω` carries the volume element
`s³ tan² β / cos² β dβ dω`, so the integrands of the energy pairings are the products of the
weighted frame components `(sin β / cos² β) ⟪e_k, φ⟫` and
`(sin β / cos² β) ⟪e_i, Dφ e_j⟫`. For an odd finite-rank field both are trigonometric tables:
the velocity tables are divisible by `cos β`, so the weighted components are the values of
`weightedVelocityTrig k = sin β · (U_k / cos β)`, and every entry of the derivative table
`originGradient` carries the factor `cos² β`, so the weighted entries are the values of
`weightedGradientTrig i j`, the same expressions with `cos² β` replaced by `sin β`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2

variable {Mβ Mθ Nβ Nθ : ℕ} {R : Type} [Field R]

/-- The weighted frame matrix `(sin β / cos² β) ⟪e_i, (Du) e_j⟫` of the velocity derivative:
`originGradient` with the factor `cos² β` of each entry replaced by `sin β`. -/
def weightedOriginGradient (s : R) (U : Fin 3 → TrigPoly2 Mβ Mθ R) :
    Fin 3 → Fin 3 → TrigPoly2 Nβ Nθ R :=
  ![![(1 / s) • (sinβ.mul (cosβ.mul (U 0).dβ - sinβ.mul (U 0))).resize,
      (1 / s) • (sinβ.mul (divSinβOfCos ((U 0).dθ - U 1))).resize,
      -(1 / s) • (sinβ.mul (divSinβOfCos (U 2))).resize],
    ![(1 / s) • (sinβ.mul (cosβ.mul (U 1).dβ - sinβ.mul (U 1))).resize,
      (1 / s) • (sinβ.mul (divSinβOfCos ((U 1).dθ + U 0))).resize,
      -(1 / s) • (sinβ.mul (cosθ.mul (TrigPoly2.divSinθ (divSinβOfCos (U 2))))).resize],
    ![(1 / s) • (sinβ.mul (cosβ.mul (U 2).dβ - sinβ.mul (U 2))).resize,
      (1 / s) • (sinβ.mul (divSinβOfCos (U 2).dθ)).resize,
      (1 / s) • (sinβ.mul (TrigPoly2.divSinθ (divSinβOfCos (polarFluxNumerator U)))).resize]]

/-- The weighted derivative table is `sin β / cos² β` times `originGradient`. -/
theorem eval_weightedOriginGradient (s : ℝ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) {β : ℝ}
    (hc : Real.cos β ≠ 0) (θ : ℝ) (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) (i j : Fin 3) :
    (weightedOriginGradient s U i j : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      Real.sin β / Real.cos β ^ 2 * (originGradient s U i j : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  fin_cases i <;> fin_cases j <;>
    simp only [weightedOriginGradient, originGradient, gradient, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp (disch := omega) only [eval_smul, eval_sub, eval_resize, eval_mul,
      eval_sinβ, eval_cosβ, eval_cosθ, Algebra.algebraMap_self, RingHom.id_apply] <;>
    field_simp

end NavierStokes.SpectralProfile.CompactifiedTrig

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical Set
open NavierStokes.SpectralProfile.CompactifiedTrig (originGradient weightedOriginGradient
  eval_weightedOriginGradient)
open scoped RealInnerProductSpace

namespace OddCoefficients

variable {M L : ℕ} (B : OddCoefficients M L)

/-- The weighted velocity tables `sin β · (U_k / cos β)`. -/
def weightedVelocityTrig (k : Fin 3) : TrigPoly2 (2 * M + 3) (2 * L) ℝ :=
  (sinβ.mul (divCosβ (B.velocityTrig k))).resize

/-- The weighted derivative tables. -/
def weightedGradientTrig (i j : Fin 3) : TrigPoly2 (2 * M + 3 + 3) (2 * L + 1) ℝ :=
  weightedOriginGradient B.scale B.velocityTrig i j

variable {β θ : ℝ}

/-- The weighted frame components of the field are the values of the weighted velocity
tables. -/
theorem inner_frame_cartesianVelocity_weighted (hs : 0 < B.scale)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (θ φ : ℝ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 *
        ⟪frame θ φ k, B.cartesianVelocity (point (B.scale * Real.tan β) θ φ)⟫ =
      (B.weightedVelocityTrig k).eval β θ := by
  have hr := mul_tan_pos hs hβ
  have hc : Real.cos β ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩).ne'
  have hq := eval_divCosβ_mul_cos _ (B.velocityTrig_coeff_of_even k) β θ
  rw [B.cartesianVelocity_point_eq_frameVector hr, inner_frame_frameVector,
    compactifiedProfile_mul_tan _ hs.ne'
      ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩,
    weightedVelocityTrig, eval_resize (by omega) (by omega), eval_mul, eval_sinβ]
  simp only [SpectralProfile.CompactifiedTrig.profile]
  rw [← hq]
  field_simp

/-- The weighted frame matrix of the derivative of the field is the weighted derivative
table. -/
theorem inner_frame_fderiv_weighted (hs : 0 < B.scale) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (i j : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ i,
      fderiv ℝ B.cartesianVelocity (point (B.scale * Real.tan β) θ φ) (frame θ φ j)⟫ =
        (B.weightedGradientTrig i j).eval β θ := by
  have hc : Real.cos β ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩).ne'
  rw [B.inner_frame_fderiv (Nβ := 2 * M + 3 + 3) (Nθ := 2 * L + 1) hs hβ hθ φ le_rfl le_rfl i j,
    weightedGradientTrig, eval_weightedOriginGradient _ _ hc θ le_rfl le_rfl]

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
