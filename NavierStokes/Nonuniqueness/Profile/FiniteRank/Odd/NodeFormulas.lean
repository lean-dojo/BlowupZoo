/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.WeightedParity

/-!
# Values of the weighted tables from the velocity tables

The quotients inside the weighted velocity and derivative tables of an odd field cancel against
their weights, so every weighted table is, at each point, an explicit expression in the values
of the velocity tables `U_k` and of their derivatives `∂_β U_k`, `∂_θ U_k`, with a division by
`cos β` or `sin θ` only away from the zeros of these functions. At `β = π/2` and at `θ = 0` the
quotients take the values of derivatives. These are the formulas by which node values of the
weighted tables are computed from node values of the velocity tables:

* `weightedVelocityTrig k = tan β · U_k`, and `-∂_β U_k` at `β = π/2`;
* the derivative tables `W_{i0} = s⁻¹ sin β (cos β ∂_β U_i - sin β U_i)`,
  `W_{01} = s⁻¹ (∂_θ U_0 - U_1)`, `W_{02} = -s⁻¹ U_2`, `W_{11} = s⁻¹ (∂_θ U_1 + U_0)`,
  `W_{21} = s⁻¹ ∂_θ U_2` everywhere, and `W_{12} = -s⁻¹ cos θ U_2 / sin θ`,
  `W_{22} = s⁻¹ (U_0 + cos θ U_1 / sin θ)` for `sin θ ≠ 0`, with the values
  `-s⁻¹ ∂_θ U_2` and `s⁻¹ (U_0 + ∂_θ U_1)` at `θ = 0`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 Set
open NavierStokes.SpectralProfile.CompactifiedTrig (weightedOriginGradient polarFluxNumerator
  OriginSupported)

namespace OddCoefficients

variable {M L : ℕ} (B : OddCoefficients M L)

/-- The weighted velocity tables are `tan β` times the velocity tables. -/
theorem eval_weightedVelocityTrig {β : ℝ} (hc : Real.cos β ≠ 0) (θ : ℝ) (k : Fin 3) :
    (B.weightedVelocityTrig k).eval β θ =
      Real.sin β / Real.cos β * (B.velocityTrig k).eval β θ := by
  have hq := eval_divCosβ_mul_cos _ (B.velocityTrig_coeff_of_even k) β θ
  rw [weightedVelocityTrig, eval_resize (by omega) (by omega), eval_mul, eval_sinβ, ← hq]
  field_simp

variable (β θ : ℝ)

/-- The radial derivative column equals `sin β / scale` times the β derivative of the
cosine-weighted velocity. -/
theorem eval_weightedGradientTrig_col_zero (i : Fin 3) :
    (B.weightedGradientTrig i 0).eval β θ = 1 / B.scale * (Real.sin β *
      (Real.cos β * (B.velocityTrig i).dβ.eval β θ -
        Real.sin β * (B.velocityTrig i).eval β θ)) := by
  fin_cases i <;>
    simp only [weightedGradientTrig, weightedOriginGradient, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp (disch := omega) only [eval_smul, eval_sub, eval_resize, eval_mul, eval_sinβ, eval_cosβ,
      Algebra.algebraMap_self, RingHom.id_apply]

/-- The radial/polar angular derivative entry is the θ derivative of radial velocity minus polar
velocity, divided by spatial scale. -/
theorem eval_weightedGradientTrig_zero_one :
    (B.weightedGradientTrig 0 1).eval β θ =
      1 / B.scale * ((B.velocityTrig 0).dθ.eval β θ - (B.velocityTrig 1).eval β θ) := by
  have hq := B.velocityTrig_originSupported.eval_divSinβOfCos_radialDθ_sub β θ
  have hW : B.weightedGradientTrig 0 1 = (1 / B.scale) •
      ((sinβ : TrigPoly2 1 0 ℝ).mul
        (divSinβOfCos ((B.velocityTrig 0).dθ - B.velocityTrig 1))).resize := rfl
  rw [hW, eval_smul, eval_resize (by omega) (by omega), eval_mul, eval_sinβ, mul_comm (Real.sin β),
    hq, eval_sub]
  rfl

/-- The radial/swirl angular derivative entry is minus the swirl velocity divided by spatial
scale. -/
theorem eval_weightedGradientTrig_zero_two :
    (B.weightedGradientTrig 0 2).eval β θ = -(1 / B.scale) * (B.velocityTrig 2).eval β θ := by
  have hq := B.velocityTrig_originSupported.eval_divSinβOfCos_swirl β θ
  have hW : B.weightedGradientTrig 0 2 = -(1 / B.scale) •
      ((sinβ : TrigPoly2 1 0 ℝ).mul (divSinβOfCos (B.velocityTrig 2))).resize := rfl
  rw [hW, eval_smul, eval_resize (by omega) (by omega), eval_mul, eval_sinβ, mul_comm (Real.sin β),
    hq]
  rfl

/-- The polar diagonal derivative entry is the θ derivative of polar velocity plus radial velocity,
divided by spatial scale. -/
theorem eval_weightedGradientTrig_one_one :
    (B.weightedGradientTrig 1 1).eval β θ =
      1 / B.scale * ((B.velocityTrig 1).dθ.eval β θ + (B.velocityTrig 0).eval β θ) := by
  have hq := B.velocityTrig_originSupported.eval_divSinβOfCos_polarDθ_add β θ
  have hW : B.weightedGradientTrig 1 1 = (1 / B.scale) •
      ((sinβ : TrigPoly2 1 0 ℝ).mul
        (divSinβOfCos ((B.velocityTrig 1).dθ + B.velocityTrig 0))).resize := rfl
  rw [hW, eval_smul, eval_resize (by omega) (by omega), eval_mul, eval_sinβ, mul_comm (Real.sin β),
    hq, eval_add]
  rfl

/-- The swirl/polar derivative entry is the θ derivative of swirl velocity divided by spatial
scale. -/
theorem eval_weightedGradientTrig_two_one :
    (B.weightedGradientTrig 2 1).eval β θ = 1 / B.scale * (B.velocityTrig 2).dθ.eval β θ := by
  have hq := B.velocityTrig_originSupported.eval_divSinβOfCos_swirlDθ β θ
  have hW : B.weightedGradientTrig 2 1 = (1 / B.scale) •
      ((sinβ : TrigPoly2 1 0 ℝ).mul (divSinβOfCos (B.velocityTrig 2).dθ)).resize := rfl
  rw [hW, eval_smul, eval_resize (by omega) (by omega), eval_mul, eval_sinβ, mul_comm (Real.sin β),
    hq]
  rfl

private theorem weightedGradientTrig_one_two_eq : B.weightedGradientTrig 1 2 = -(1 / B.scale) •
    ((sinβ : TrigPoly2 1 0 ℝ).mul ((cosθ : TrigPoly2 0 1 ℝ).mul
      (TrigPoly2.divSinθ (divSinβOfCos (B.velocityTrig 2))))).resize := rfl

/-- Off the axis, `W_12 = -s⁻¹ cos θ U_2 / sin θ`. -/
theorem eval_weightedGradientTrig_one_two (hθ : Real.sin θ ≠ 0) :
    (B.weightedGradientTrig 1 2).eval β θ =
      -(1 / B.scale) * (Real.cos θ * (B.velocityTrig 2).eval β θ / Real.sin θ) := by
  have hU := B.velocityTrig_originSupported
  have hq := hU.eval_divSinβOfCos_swirl β θ
  have hd := eval_divSinθ_mul_sin _ (OriginSupported.coeff_cos_θ_divSinβOfCos hU.swirl_coeff_cos_θ)
    β θ
  rw [weightedGradientTrig_one_two_eq, eval_smul, eval_resize (by omega) (by omega), eval_mul,
    eval_mul, eval_sinβ, eval_cosθ, ← hq, ← hd]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  field_simp

private theorem weightedGradientTrig_two_two_eq : B.weightedGradientTrig 2 2 = (1 / B.scale) •
    ((sinβ : TrigPoly2 1 0 ℝ).mul
      (TrigPoly2.divSinθ (divSinβOfCos (polarFluxNumerator B.velocityTrig)))).resize := rfl

/-- The polar flux numerator evaluates to `sin θ` times radial velocity plus `cos θ` times polar
velocity. -/
theorem eval_polarFluxNumerator_velocityTrig :
    (polarFluxNumerator B.velocityTrig).eval β θ =
      Real.sin θ * (B.velocityTrig 0).eval β θ + Real.cos θ * (B.velocityTrig 1).eval β θ := by
  simp (disch := omega) only [polarFluxNumerator, eval_add, eval_resize, eval_mul, eval_sinθ,
    eval_cosθ]

/-- Off the axis, `W_22 = s⁻¹ (U_0 + cos θ U_1 / sin θ)`. -/
theorem eval_weightedGradientTrig_two_two (hθ : Real.sin θ ≠ 0) :
    (B.weightedGradientTrig 2 2).eval β θ =
      1 / B.scale * ((B.velocityTrig 0).eval β θ +
        Real.cos θ * (B.velocityTrig 1).eval β θ / Real.sin θ) := by
  have hU := B.velocityTrig_originSupported
  have hq := hU.eval_divSinβOfCos_polarFluxNumerator β θ
  have hd := eval_divSinθ_mul_sin _
    (OriginSupported.coeff_cos_θ_divSinβOfCos hU.coeff_cos_θ_polarFluxNumerator) β θ
  rw [weightedGradientTrig_two_two_eq, eval_smul, eval_resize (by omega) (by omega), eval_mul,
    eval_sinβ]
  have h2 : Real.sin β *
      (TrigPoly2.divSinθ (divSinβOfCos (polarFluxNumerator B.velocityTrig))).eval β θ =
      (polarFluxNumerator B.velocityTrig).eval β θ / Real.sin θ := by
    rw [← hq, ← hd]
    field_simp
  rw [h2, B.eval_polarFluxNumerator_velocityTrig]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  field_simp

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
