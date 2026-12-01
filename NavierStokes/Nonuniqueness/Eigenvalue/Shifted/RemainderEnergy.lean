/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.RemainderBound
public import NavierStokes.Nonuniqueness.Determinant.ResidualExactEval

/-!
# The energy of the remainder field of a shifted table

The remainder field `T_Q - T_P / 4 + μ F` of the stored field `F` of a shifted family
(`remainderField`) has the weighted frame components of the odd-sine table of the remainder
coefficients `Q - P / 4 + μ W` when the top radial row of the field vanishes, so the Parseval
bound of the odd-sine tables gives `∫ ‖T_Q - T_P / 4 + μ F‖² ≤ π³ 22³ / 4 · ∑ r²`
(**`integral_norm_remainderField_sq_le`**), at most `π³ 22³ / 4 · 3 · 301 · 150 η²` when every
coefficient is at most `η` (`integral_norm_remainderField_sq_le_of_abs_le`). The top radial row
vanishes when the stored row is the zero row (`fieldN_radial_top_eq_zero`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted

open MeasureTheory Set Real Finset PDE.Analysis PDE.Analysis.TrigPoly2
  PDE.CoordinateSystems.Spherical CAS.Numerics FiniteRank
open NavierStokes.Nonuniqueness.Determinant (oddTableField oddPTable storedP residualKernel)
open scoped RealInnerProductSpace

set_option linter.missingDocs true

variable {𝒟 : TableFamily} {a : ℕ}

/-- The top radial row of a stored field vanishes when its stored row is the zero row. -/
theorem fieldN_radial_top_eq_zero (ha : a < 25)
    (h : (𝒟.tablesN a).radial.getNat 299 = biasRow 40 150) (m : Fin 300) (l : Fin 150)
    (hm : (m : ℕ) + 1 = 300) : (𝒟.fieldN a).radial m l = 0 := by
  have hm' : m = ⟨299, by norm_num⟩ := Fin.ext (by simp only; omega)
  rw [𝒟.fieldN_eq ha, TableFamily.field_radial, hm', StoredTables.radialNumerator,
    ← Binary64WordTree.getNat_eq_get, ← 𝒟.tablesN_eq ha, h, signedSlot, biasRow_eq_packSlots,
    slot_packed_eq (fun _ _ ↦ slotBias_lt 40), ite_eq_left l.isLt]
  simp

/-- The remainder field `T_Q - T_P / 4 + μ F` of the field `a`. -/
def remainderField (𝒟 : TableFamily) (Q : ℕ → ℕ → ℕ) (μ : ℝ) (a : ℕ) : ℝ^3 → ℝ^3 :=
  oddTableField 22 (qTable Q a) -
      (1 / 4 : ℝ) • oddTableField 22 (fun k ↦ storedP residualKernel a k) +
    μ • (𝒟.fieldN a).cartesianVelocity

/-- The tables `Q` have the parities of the odd velocity residual. -/
theorem oddVelocityParity_qTable (Q : ℕ → ℕ → ℕ) (a : ℕ) :
    Determinant.OddVelocityParity (qTable Q a) :=
  Determinant.oddVelocityParity_oddPTable (qCoeff Q a) (by norm_num) (by norm_num)

/-- The remainder fields are square integrable. -/
theorem memLp_remainderField (Q : ℕ → ℕ → ℕ) (μ : ℝ) (a : ℕ) :
    MemLp (remainderField 𝒟 Q μ a) 2 volume := by
  have hs : (0 : ℝ) < 22 := by norm_num
  have hq : MemLp (oddTableField 22 (qTable Q a)) 2 volume :=
    Determinant.memLp_two_oddTableField hs (oddVelocityParity_qTable Q a)
  have hp : MemLp (oddTableField 22 (fun k ↦ storedP residualKernel a k)) 2 volume :=
    Determinant.memLp_two_oddTableField hs (Determinant.oddVelocityParity_storedP residualKernel a)
  have hv : MemLp (𝒟.fieldN a).cartesianVelocity 2 volume :=
    (𝒟.fieldN a).memLp_two_cartesianVelocity
      (lt_of_lt_of_eq (by norm_num) (𝒟.field_scale _).symm)
  exact (hq.sub (hp.const_smul _)).add (hv.const_smul _)

/-- **The energy of the remainder field.** When the top radial row of the field vanishes,
`∫ ‖T_Q - T_P / 4 + μ F‖² ≤ π³ 22³ / 4 · ∑ r²`. -/
theorem integral_norm_remainderField_sq_le (Q : ℕ → ℕ → ℕ) (μ : ℝ)
    (htop : ∀ (m : Fin 300) (l : Fin 150), (m : ℕ) + 1 = 300 → (𝒟.fieldN a).radial m l = 0) :
    ∫ x, ‖remainderField 𝒟 Q μ a x‖ ^ 2 ≤
      π ^ 3 * 22 ^ 3 / 4 * ∑ k, ∑ m, ∑ l, remainderCoeff 𝒟 Q μ a k m l ^ 2 := by
  have hs : (0 : ℝ) < 22 := by norm_num
  have hB : 0 < (𝒟.fieldN a).scale := lt_of_lt_of_eq (by norm_num) (𝒟.field_scale _).symm
  have hpq := oddVelocityParity_qTable Q a
  have hpp := Determinant.oddVelocityParity_storedP residualKernel a
  have hT : ∀ (p : Fin 3 → TrigPoly2 (2 * 1200 + 1 + (2 * 300 + 3) + 3)
      (2 * 150 + 2 * 150 + 1) ℝ) k, Continuous (Function.uncurry fun β θ ↦ (p k).eval β θ) :=
    fun p k ↦ (p k).continuous_eval
  have hf := memLp_remainderField (𝒟 := 𝒟) Q μ a
  have hcq : ∀ x, x ≠ 0 → ContinuousAt (oddTableField 22 (qTable Q a)) x := fun x hx ↦
    continuousAt_compactifiedFrameField hs (hT (qTable Q a)) (fun k hk β ↦ hpq.axis k hk β) hx
  have hcp : ∀ x, x ≠ 0 → ContinuousAt (oddTableField 22 (fun k ↦ storedP residualKernel a k)) x :=
    fun x hx ↦ continuousAt_compactifiedFrameField hs (hT fun k ↦ storedP residualKernel a k)
      (fun k hk β ↦ hpp.axis k hk β) hx
  have hcv : Continuous (𝒟.fieldN a).cartesianVelocity := (𝒟.fieldN a).continuous_cartesianVelocity
  have hc : ∀ x, x ≠ 0 → ContinuousAt (remainderField 𝒟 Q μ a) x := fun x hx ↦
    ((hcq x hx).sub ((hcp x hx).const_smul _)).add (hcv.continuousAt.const_smul _)
  refine Determinant.integral_norm_sq_le_of_frame hs hf hc (remainderCoeff 𝒟 Q μ a)
    fun β hβ θ hθ φ k ↦ ?_
  have hcos : cos β ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩).ne'
  have hv := (𝒟.fieldN a).inner_frame_cartesianVelocity_weighted hB hβ θ φ k
  rw [show (𝒟.fieldN a).scale = 22 from 𝒟.field_scale _] at hv
  simp only [remainderField, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, inner_add_right,
    inner_sub_right, inner_smul_right, mul_add, mul_sub, mul_left_comm _ μ,
    mul_left_comm _ (1 / 4 : ℝ), hv,
    inner_frame_compactifiedFrameField hs hβ hθ φ k, qTable, storedP,
    eval_resize (show 2 * 300 + 1 ≤ 2 * 1200 + 1 + (2 * 300 + 3) + 3 by norm_num)
      (show 2 * 150 ≤ 2 * 150 + 2 * 150 + 1 by norm_num),
    (𝒟.fieldN a).eval_weightedVelocityTrig_eq_oddPTable hcos,
    ← (𝒟.fieldN a).eval_oddPTable_weightedCoeffTrunc htop,
    Determinant.eval_oddPTable, remainderCoeff]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  ring

/-- The energy of the remainder field when every remainder coefficient is at most `η`. -/
theorem integral_norm_remainderField_sq_le_of_abs_le (Q : ℕ → ℕ → ℕ) (μ : ℝ)
    (htop : ∀ (m : Fin 300) (l : Fin 150), (m : ℕ) + 1 = 300 → (𝒟.fieldN a).radial m l = 0)
    {η : ℝ} (hη : ∀ k m l, |remainderCoeff 𝒟 Q μ a k m l| ≤ η) :
    ∫ x, ‖remainderField 𝒟 Q μ a x‖ ^ 2 ≤ π ^ 3 * 22 ^ 3 / 4 * (3 * 301 * 150 * η ^ 2) := by
  refine (integral_norm_remainderField_sq_le Q μ htop).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h : ∀ k m l, remainderCoeff 𝒟 Q μ a k m l ^ 2 ≤ η ^ 2 := fun k m l ↦
    sq_le_sq' (abs_le.mp (hη k m l)).1 (abs_le.mp (hη k m l)).2
  calc ∑ k, ∑ m, ∑ l, remainderCoeff 𝒟 Q μ a k m l ^ 2 ≤ ∑ _k : Fin 3, ∑ _m : Fin 301,
        ∑ _l : Fin 150, η ^ 2 :=
        sum_le_sum fun k _ ↦ sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ h k m l
    _ = 3 * 301 * 150 * η ^ 2 := by simp; ring

end NavierStokes.Nonuniqueness.Shifted
