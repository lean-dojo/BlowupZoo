/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeTheta
public import NavierStokes.Nonuniqueness.Determinant.ResidualRowBounds
public import NavierStokes.Nonuniqueness.Determinant.ResidualProductBounds

/-!
# The profile combinations of a checked node

At a node whose check passes (for any first-stage vectors of the fields), the coefficients of the
node program pass their check (`nodeCheck_coefs`) and every profile series passes its guard
(`nodeCheck_prof`), so the profile series and the padded profile combinations read through the
program have their stated slots (`nodeProf_facts`, `comboAt_eq`, `nodeCombo_facts`) and the rounded
combinations `nodeGv` are at most `2^63` in absolute value (`abs_nodeGv_le`). The products and
field-only terms of the residual rows read field series `p < 16` and combinations `g < 14`
(`prodTerms_lt`, `onlyTerms_lt`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset ResidualRows

/-- The rounded profile combinations at the node `j`. -/
def nodeGv (j : ℕ) : ℕ → ℕ → ℤ := fun g t ↦
  residualRows.comboVal (residualRows.profSAt (pstAt j) j) g t

/-- Rounding by `2^k`, `k ≥ 1`, turns the bound `|X| ≤ 2^k B` into
`|roundShift k X| ≤ B`. -/
theorem abs_roundShift_le {k : ℕ} (hk : 1 ≤ k) {X : ℤ} {B : ℤ} (hX : |X| ≤ 2 ^ k * B) :
    |roundShift k X| ≤ B := by
  unfold roundShift
  push_cast
  have hp : (0 : ℤ) < 2 ^ k := by positivity
  set q := (X + 2 ^ (k - 1)) / 2 ^ k
  have h1 : q * 2 ^ k ≤ X + 2 ^ (k - 1) := Int.ediv_mul_le _ hp.ne'
  have h2 : X + 2 ^ (k - 1) < (q + 1) * 2 ^ k := Int.lt_ediv_add_one_mul_self _ hp
  have hh : (2 : ℤ) ^ (k - 1) < 2 ^ k := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hh0 : (0 : ℤ) < 2 ^ (k - 1) := by positivity
  have hX' := abs_le.mp hX
  have hu : q * 2 ^ k < (B + 1) * 2 ^ k := by linarith
  have hl : (-B) * 2 ^ k < (q + 1) * 2 ^ k := by linarith
  have hu' := lt_of_mul_lt_mul_right hu hp.le
  have hl' := lt_of_mul_lt_mul_right hl hp.le
  rw [abs_le]
  constructor <;> omega

/-- The cast of a sum of `natAbs` over a list is the sum of the absolute values. -/
theorem cast_sum_natAbs {β : Type*} (L : List β) (f : β → ℤ) :
    (((L.map fun x ↦ (f x).natAbs).sum : ℕ) : ℤ) = (L.map fun x ↦ |f x|).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih, Int.natCast_natAbs]

section Node

variable {st : ℕ → ℕ} {j lit : ℕ} (hc : residualRows.nodeCheck st (pstAt j) j lit = true)
include hc

/-- A passing node check passes the check `coefsOK` of the coefficients of the node. -/
theorem nodeCheck_coefs : residualKernel.coefsOK j = true := by
  unfold ResidualRows.nodeCheck at hc
  simp only [Bool.and_eq_true] at hc
  exact hc.1.1.1

/-- A passing node check passes the guard of every profile series `p < 11`. -/
theorem nodeCheck_prof {p : ℕ} (hp : p < 11) :
    signedGuardCheck residualRows.K.W 106 (pLen p + 1)
      (residualKernel.profSeriesOf (pstAt j) j p) = true := by
  unfold ResidualRows.nodeCheck at hc
  simp only [Bool.and_eq_true] at hc
  exact List.all_eq_true.mp hc.1.1.2 p (List.mem_range.mpr hp)

/-- The profile series read through `profSAt`, with their bounds. -/
theorem nodeProf_facts {p : ℕ} (hp : p < 11) :
    residualRows.profSAt (pstAt j) j p < 2 ^ (residualRows.Wp * pLen p) ∧
      ∀ t < pLen p, |residualRows.pv (residualRows.profSAt (pstAt j) j) p t| ≤ 2 ^ 105 := by
  have hG : residualKernel.PPassSpec (pstAt j) (residualKernel.profProgram j p) profStageMax :=
    residualKernel_pPassSpec (nodeCheck_coefs hc) hp
  have hg := nodeCheck_prof hc hp
  have hx := lt_of_signedGuardCheck hg
  have hpl : pLen p = 300 ∨ pLen p = 301 := by
    unfold pLen; cases (Nat.beq p 3 || Nat.beq p 9 || Nat.beq p 10) <;> simp
  refine ⟨profSAt_lt residualRows residualRows_rParamSpec (pstAt j) j hp (by omega) hx,
    fun t ht ↦ ?_⟩
  rw [pv_profSAt hG hp ht]
  have h := natAbs_signedSlot_le_of_signedGuardCheck (by decide) hg (k := t + 1) (by omega)
  rw [show slotBias 106 = 2 ^ 105 from slotBias_succ 105] at h
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

omit hc in
/-- The padded profile combination `g` is `comboPOf` of the profile series read through
`profSAt`. -/
theorem comboAt_eq {g : ℕ} (hg : g < 14) :
    residualRows.comboAt (pstAt j) j g =
      residualRows.comboPOf (residualRows.profSAt (pstAt j) j) g := by
  interval_cases g <;>
    simp only [ResidualRows.comboAt, ResidualRows.comboP, Nat.beq_refl, cond_eq_ite, Nat.beq_eq,
      ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat,
      one_ne_zero, zero_ne_one, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, Nat.succ_ne_self]

/-- The padded profile combinations: slots `comboVal + cg`. -/
theorem nodeCombo_facts {g : ℕ} (hg : g < 14) :
    residualRows.comboAt (pstAt j) j g < 2 ^ (residualRows.Wp * 302) ∧
      ∀ t < 302, (slot residualRows.Wp t (residualRows.comboAt (pstAt j) j g) : ℤ) =
        nodeGv j g t + residualRows.cg := by
  have hps : ∀ p < 11, residualRows.profSAt (pstAt j) j p < 2 ^ (residualRows.Wp * pLen p) :=
    fun p hp ↦ (nodeProf_facts hc hp).1
  have hpv : ∀ p < 11, ∀ t < pLen p, |residualRows.pv (residualRows.profSAt (pstAt j) j) p t| ≤
      2 ^ 105 := fun p hp ↦ (nodeProf_facts hc hp).2
  obtain ⟨hlt, hs⟩ := slot_comboOf residualRows residualRows_rParamSpec residualRows_gParamSpec
      hps hpv hg
  have hW : 0 < residualRows.Wp := by decide
  have hgl : gLen g = 301 ∨ gLen g = 302 := by
    unfold gLen
    cases (Nat.beq g 3 || Nat.beq g 9 || Nat.beq g 10 || Nat.beq g 11 || Nat.beq g 13) <;> simp
  rw [comboAt_eq hg]
  unfold ResidualRows.comboPOf
  rcases hgl with h | h
  · rw [h] at hlt hs
    rw [h, show Nat.beq 301 302 = false from rfl, Bool.cond_false]
    have hcg : residualRows.cg < 2 ^ residualRows.Wp := by decide
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [Nat.add_eq, Nat.mul_eq, show residualRows.Wp * 302 = residualRows.Wp * 301 +
        residualRows.Wp * 1 by ring]
      exact lt_two_pow_add_mul hlt (by rwa [Nat.mul_one])
    · rw [Nat.add_eq, Nat.mul_eq, slot_add_mul_pow hlt]
      by_cases ht' : t < 301
      · rw [ite_eq_left ht', hs t ht']; rfl
      · rw [ite_eq_right ht', show t - 301 = 0 by omega, slot_of_lt hcg]
        -- the combination vanishes above its coefficients
        have hz : nodeGv j g t = 0 := by
          unfold nodeGv
          rw [comboVal_eq]
          have h0 : ((comboTerms g).map fun x ↦ x.1 * residualRows.pvShift
              (residualRows.profSAt (pstAt j) j) x.2.1 x.2.2 t).sum = 0 := by
            refine List.sum_eq_zero fun y hy ↦ ?_
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            have := (comboTerms_shape g hg x hx).2
            unfold ResidualRows.pvShift
            rw [ite_eq_right (by omega), mul_zero]
          rw [h0]
          unfold roundShift
          norm_num
        rw [hz]; simp
  · rw [h] at hlt hs
    rw [h, show Nat.beq 302 302 = true from rfl, Bool.cond_true]
    exact ⟨hlt, fun t ht ↦ hs t ht⟩

/-- The rounded profile combinations of a checked node are at most `cg = 2^63` in
absolute value. -/
theorem abs_nodeGv_le {g : ℕ} (hg : g < 14) (t : ℕ) : |nodeGv j g t| ≤ residualRows.cg := by
  have hpv : ∀ p < 11, ∀ t < pLen p, |residualRows.pv (residualRows.profSAt (pstAt j) j) p t| ≤
      2 ^ 105 := fun p hp ↦ (nodeProf_facts hc hp).2
  unfold nodeGv
  rw [comboVal_eq, show residualRows.cg = 2 ^ 63 from rfl]
  have hb : |((comboTerms g).map fun x ↦ x.1 * residualRows.pvShift
      (residualRows.profSAt (pstAt j) j) x.2.1 x.2.2 t).sum| ≤ 2 ^ 45 * (6 * 2 ^ 60) := by
    have hco := comboTerms_coef g hg
    have h1 : ∀ x ∈ comboTerms g, |x.1 * residualRows.pvShift
        (residualRows.profSAt (pstAt j) j) x.2.1 x.2.2 t| ≤ |x.1| * 2 ^ 105 := by
      intro x hx
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      unfold ResidualRows.pvShift
      split_ifs with h
      · exact hpv _ (comboTerms_shape g hg x hx).1 _ (by omega)
      · simp
    have hco' : ((comboTerms g).map fun x ↦ |x.1|).sum ≤ 6 := by
      rw [← cast_sum_natAbs (comboTerms g) (fun x ↦ x.1)]
      exact_mod_cast hco
    calc _ ≤ ((comboTerms g).map fun x ↦ |x.1| * 2 ^ 105).sum :=
          abs_list_sum_le_int _ _ _ (fun x hx ↦ h1 x hx)
      _ = ((comboTerms g).map fun x ↦ |x.1|).sum * 2 ^ 105 := List.sum_map_mul_right _ _ _
      _ ≤ 6 * 2 ^ 105 := by gcongr
      _ = 2 ^ 45 * (6 * 2 ^ 60) := by norm_num
  have := abs_roundShift_le (k := 45) (by norm_num) hb
  calc _ ≤ 6 * 2 ^ 60 := this
    _ ≤ 2 ^ 63 := by norm_num

omit hc in
/-- The products of the residual row `k` read field series `p < 16` and combinations
`g < 14`. -/
theorem prodTerms_lt (k : ℕ) : ∀ t ∈ prodTerms k, t.1 < 16 ∧ t.2 < 14 := by
  unfold prodTerms
  cases Nat.beq k 0 <;> cases Nat.beq k 1 <;> decide

omit hc in
/-- The field-only terms of the residual row `k` read field series `p < 16`. -/
theorem onlyTerms_lt (k : ℕ) : ∀ p ∈ onlyTerms k, p < 16 := by
  unfold onlyTerms
  cases Nat.beq k 0 <;> cases Nat.beq k 1 <;> decide

end Node

end NavierStokes.Nonuniqueness.Determinant
