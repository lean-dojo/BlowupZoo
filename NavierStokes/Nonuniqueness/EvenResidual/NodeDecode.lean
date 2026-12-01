/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.InstanceSpec
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.MomentChecks
public import Mathlib.Data.List.GetD

/-!
# The pairings of the even kernel decoded

A pairing value of the even kernel is `evGramN` of a rounded row (slots `c + ξ`, spread to slots
of `192` bits) with the applied row of a rounded row (slots `c' + η` applied by the stored moment
kernel at `2^56`): it is the compact pairing `evCompactPair q ξ η` plus the offset `2^190`
(`cast_evGramN_applied`), whenever the coefficients are below `2^56`. At a node passing its check,
the rounded residual rows (`evNodeXi`) and reduced pressure rows (`evNodeY`, widened `evNodeYw`)
of every field are below `2^56`, and the stored value holds the velocity, pressure and mixed
pairings of every field with itself as signed combinations of compact pairings
(`evNodeCheck_decode`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant

/-- The compact pairing of the even kernel: a row `ξ` against the applied row of `η` read
backwards. -/
def evCompactPair (q : ℕ) (ξ η : ℕ → ℤ) : ℤ :=
  ∑ t ∈ range q, ξ t * (2 ^ 56 * η (q - 1 - t) -
    ∑ u ∈ range q, (evMomentEntry q ((q - 1 - t) + (q - 1) - u) : ℤ) * η u)

private theorem abs_applied_le {q : ℕ} (hsum : ∑ s ∈ range (2 * q - 1), evMomentEntry q s < 2 ^ 56)
    {η : ℕ → ℤ} (hηb : ∀ t < q, |η t| < 2 ^ 56) {v : ℕ} (hv : v < q) :
    |(2 : ℤ) ^ 56 * η v - ∑ w ∈ range q, (evMomentEntry q (v + (q - 1) - w) : ℤ) * η w| ≤
      2 ^ 113 := by
  have h1 : |(2 : ℤ) ^ 56 * η v| ≤ 2 ^ 112 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have := hηb v hv
    nlinarith
  have hwin : (∑ w ∈ range q, (evMomentEntry q (v + (q - 1) - w) : ℤ)) < 2 ^ 56 := by
    have := (ResidualRows.window_sum_le q (evMomentEntry q) hv).trans_lt hsum
    exact_mod_cast this
  have h2 : |∑ w ∈ range q, (evMomentEntry q (v + (q - 1) - w) : ℤ) * η w| ≤ 2 ^ 112 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ w ∈ range q, |(evMomentEntry q (v + (q - 1) - w) : ℤ) * η w|
        ≤ ∑ w ∈ range q, (evMomentEntry q (v + (q - 1) - w) : ℤ) * 2 ^ 56 := by
          refine sum_le_sum fun w hw ↦ ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hηb w (mem_range.mp hw)).le (by positivity)
      _ = (∑ w ∈ range q, (evMomentEntry q (v + (q - 1) - w) : ℤ)) * 2 ^ 56 := by rw [sum_mul]
      _ ≤ 2 ^ 56 * 2 ^ 56 := by nlinarith
      _ = 2 ^ 112 := by norm_num
  calc _ ≤ |(2 : ℤ) ^ 56 * η v| + |∑ w ∈ range q, (evMomentEntry q (v + (q - 1) - w) : ℤ) * η w| :=
        abs_sub _ _
    _ ≤ 2 ^ 113 := by linarith

/-- For at most 1024 coefficients of magnitude below `2^56`, and a moment-row sum below `2^56`, the
reversed compact moment pairing has magnitude at most `2^179`. -/
theorem abs_evCompactPair_le {q : ℕ} (hq10 : q ≤ 1024)
    (hsum : ∑ s ∈ range (2 * q - 1), evMomentEntry q s < 2 ^ 56) {ξ η : ℕ → ℤ}
    (hξb : ∀ t < q, |ξ t| < 2 ^ 56) (hηb : ∀ t < q, |η t| < 2 ^ 56) :
    |evCompactPair q ξ η| ≤ 2 ^ 179 := by
  unfold evCompactPair
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ range q, |ξ t * ((2 : ℤ) ^ 56 * η (q - 1 - t) -
        ∑ u ∈ range q, (evMomentEntry q ((q - 1 - t) + (q - 1) - u) : ℤ) * η u)|
      ≤ ∑ _t ∈ range q, (2 : ℤ) ^ 56 * 2 ^ 113 := by
        refine sum_le_sum fun t ht ↦ ?_
        have ht' := mem_range.mp ht
        rw [abs_mul]
        exact mul_le_mul (hξb t ht').le (abs_applied_le hsum hηb (by omega)) (abs_nonneg _)
          (by positivity)
    _ = q * (2 ^ 56 * 2 ^ 113) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ 1024 * (2 ^ 56 * 2 ^ 113) := by gcongr; exact_mod_cast hq10
    _ = 2 ^ 179 := by norm_num

/-- **A kernel pairing of a row with an applied row** is the compact pairing plus `2^190`. -/
theorem cast_evGramN_applied {q c c' : ℕ} (hq' : 2 * q - 1 ≤ 1203)
    (hc : c ≤ 2 ^ 55) (hc' : c' ≤ 2 ^ 55)
    (hsum : ∑ s ∈ range (2 * q - 1), evMomentEntry q s < 2 ^ 56)
    {X Y : ℕ} {ξ η : ℕ → ℤ} (hX : X < 2 ^ (evenRows.Wo * q)) (hY : Y < 2 ^ (evenRows.Wo * q))
    (hξs : ∀ t < q, (slot 192 t X : ℤ) = ξ t + c) (hηs : ∀ t < q, (slot 192 t Y : ℤ) = η t + c')
    (hξb : ∀ t < q, |ξ t| < 2 ^ 56) (hηb : ∀ t < q, |η t| < 2 ^ 56) :
    (evGramN evenRows q c (2 ^ 114) X (laurentApply 192 q (2 ^ 56) (evMomentRow 192 q)
        (momentCst 192 q (2 ^ 56) (evMomentRow 192 q) c' (2 ^ 114)) Y) : ℤ) =
      evCompactPair q ξ η + 2 ^ 190 := by
  have hq10 : q ≤ 1024 := by omega
  obtain ⟨hU, hUs⟩ := slot_laurentApply_evMoment (W := 192) (q := q) (c := c') (Y := Y) (y := η)
    rfl hq' hc' hsum (by exact hY) hηs hηb
  set u : ℕ → ℤ := fun v ↦ 2 ^ 56 * η v -
    ∑ w ∈ range q, (evMomentEntry q (v + (q - 1) - w) : ℤ) * η w with hu
  have hub : ∀ v < q, |u v| ≤ 2 ^ 113 := fun v hv ↦ abs_applied_le hsum hηb hv
  have hUs' : ∀ v < q, (slot 192 v (laurentApply 192 q (2 ^ 56) (evMomentRow 192 q)
      (momentCst 192 q (2 ^ 56) (evMomentRow 192 q) c' (2 ^ 114)) Y) : ℤ) = 2 ^ 114 + u v := by
    intro v hv
    rw [hUs v hv]
    simp only [hu]
    ring
  have hA : ∀ t < q, slot 192 t X ≤ 2 ^ 57 := by
    intro t ht
    have h1 := hξs t ht
    have h2 := abs_lt.mp (hξb t ht)
    have : (slot 192 t X : ℤ) ≤ 2 ^ 57 := by
      have : (c : ℤ) ≤ 2 ^ 55 := by exact_mod_cast hc
      linarith
    exact_mod_cast this
  have hB : ∀ v < q, slot 192 v (laurentApply 192 q (2 ^ 56) (evMomentRow 192 q)
      (momentCst 192 q (2 ^ 56) (evMomentRow 192 q) c' (2 ^ 114)) Y) ≤ 2 ^ 115 := by
    intro v hv
    have h1 := hUs' v hv
    have h2 := abs_le.mp (hub v hv)
    have : (slot 192 v (laurentApply 192 q (2 ^ 56) (evMomentRow 192 q)
        (momentCst 192 q (2 ^ 56) (evMomentRow 192 q) c' (2 ^ 114)) Y) : ℤ) ≤ 2 ^ 115 := by
      linarith
    exact_mod_cast this
  have hW : q * 2 ^ 57 * 2 ^ 115 < 2 ^ evenRows.Wo := by
    change q * 2 ^ 57 * 2 ^ 115 < 2 ^ 192
    calc q * 2 ^ 57 * 2 ^ 115 ≤ 1024 * 2 ^ 57 * 2 ^ 115 := by gcongr
      _ < 2 ^ 192 := by norm_num
  have hWA : q * 2 ^ 57 * 1 < 2 ^ evenRows.Wo := by
    change q * 2 ^ 57 * 1 < 2 ^ 192
    calc q * 2 ^ 57 * 1 ≤ 1024 * 2 ^ 57 * 1 := by gcongr
      _ < 2 ^ 192 := by norm_num
  have hWB : q * 2 ^ 115 * 1 < 2 ^ evenRows.Wo := by
    change q * 2 ^ 115 * 1 < 2 ^ 192
    calc q * 2 ^ 115 * 1 ≤ 1024 * 2 ^ 115 * 1 := by gcongr
      _ < 2 ^ 192 := by norm_num
  have hs : |∑ t ∈ range q, ξ t * u (q - 1 - t)| ≤ 2 ^ (evenRows.Wo - 2) := by
    change _ ≤ (2 : ℤ) ^ (192 - 2)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ range q, |ξ t * u (q - 1 - t)| ≤ ∑ _t ∈ range q, (2 : ℤ) ^ 56 * 2 ^ 113 := by
          refine sum_le_sum fun t ht ↦ ?_
          have ht' := mem_range.mp ht
          rw [abs_mul]
          exact mul_le_mul (hξb t ht').le (hub _ (by omega)) (abs_nonneg _) (by positivity)
      _ = q * (2 ^ 56 * 2 ^ 113) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ 1024 * (2 ^ 56 * 2 ^ 113) := by gcongr; exact_mod_cast hq10
      _ ≤ 2 ^ (192 - 2) := by norm_num
  have hX' : X < 2 ^ (evenRows.Wo * q) := hX
  have hU' : laurentApply 192 q (2 ^ 56) (evMomentRow 192 q)
      (momentCst 192 q (2 ^ 56) (evMomentRow 192 q) c' (2 ^ 114)) Y < 2 ^ (evenRows.Wo * q) := hU
  have h := cast_evGramN (R := evenRows) (q := q) (c := c) (d := 2 ^ 114) (ξ := ξ) (u := u)
    hX' hU' (fun t ht ↦ by change (slot 192 t X : ℤ) = _; rw [hξs t ht]; ring)
    (fun v hv ↦ hUs' v hv) hA hB hW hWA hWB hs
  rw [h]
  unfold evCompactPair
  change ∑ t ∈ range q, ξ t * u (q - 1 - t) + 2 ^ (192 - 2) = _
  rfl

private theorem abs_rev_le {q : ℕ} (hq10 : q ≤ 1024) {ξ : ℕ → ℤ}
    (hξb : ∀ t < q, |ξ t| < 2 ^ 56) : |∑ t ∈ range q, ξ t * ξ (q - 1 - t)| ≤ 2 ^ 187 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ range q, |ξ t * ξ (q - 1 - t)| ≤ ∑ _t ∈ range q, (2 : ℤ) ^ 56 * 2 ^ 56 := by
        refine sum_le_sum fun t ht ↦ ?_
        have ht' := mem_range.mp ht
        rw [abs_mul]
        exact mul_le_mul (hξb t ht').le (hξb _ (by omega)).le (abs_nonneg _) (by positivity)
    _ = q * (2 ^ 56 * 2 ^ 56) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ 1024 * (2 ^ 56 * 2 ^ 56) := by gcongr; exact_mod_cast hq10
    _ ≤ 2 ^ 187 := by norm_num

/-- A kernel pairing of a plain row with itself is its reversed pairing plus `2^190`. -/
theorem cast_evGramN_plain {q c : ℕ} (hc : c ≤ 2 ^ 55) {X : ℕ} {ξ : ℕ → ℤ}
    (hX : X < 2 ^ (evenRows.Wo * q)) (hξs : ∀ t < q, (slot 192 t X : ℤ) = ξ t + c)
    (hξb : ∀ t < q, |ξ t| < 2 ^ 56) (hq10 : q ≤ 1024) :
    (evGramN evenRows q c c X X : ℤ) = ∑ t ∈ range q, ξ t * ξ (q - 1 - t) + 2 ^ 190 := by
  have hA : ∀ t < q, slot 192 t X ≤ 2 ^ 57 := by
    intro t ht
    have h1 := hξs t ht
    have h2 := abs_lt.mp (hξb t ht)
    have : (slot 192 t X : ℤ) ≤ 2 ^ 57 := by
      have : (c : ℤ) ≤ 2 ^ 55 := by exact_mod_cast hc
      linarith
    exact_mod_cast this
  have hW : q * 2 ^ 57 * 2 ^ 57 < 2 ^ evenRows.Wo := by
    change q * 2 ^ 57 * 2 ^ 57 < 2 ^ 192
    calc q * 2 ^ 57 * 2 ^ 57 ≤ 1024 * 2 ^ 57 * 2 ^ 57 := by gcongr
      _ < 2 ^ 192 := by norm_num
  have hWA : q * 2 ^ 57 * 1 < 2 ^ evenRows.Wo := by
    change q * 2 ^ 57 * 1 < 2 ^ 192
    calc q * 2 ^ 57 * 1 ≤ 1024 * 2 ^ 57 * 1 := by gcongr
      _ < 2 ^ 192 := by norm_num
  have hs : |∑ t ∈ range q, ξ t * ξ (q - 1 - t)| ≤ 2 ^ (evenRows.Wo - 2) := by
    change _ ≤ (2 : ℤ) ^ (192 - 2)
    exact (abs_rev_le hq10 hξb).trans (by norm_num)
  have hX' : X < 2 ^ (evenRows.Wo * q) := hX
  have h := cast_evGramN (R := evenRows) (q := q) (c := c) (d := c) (ξ := ξ) (u := ξ)
    hX' hX' (fun t ht ↦ by change (slot 192 t X : ℤ) = _; rw [hξs t ht]; ring)
    (fun t ht ↦ by change (slot 192 t X : ℤ) = _; rw [hξs t ht]; ring) hA hA hW hWA hWA hs
  rw [h]
  rfl

/-! ### The rows at a node -/

section Node

variable (st pst : ℕ → ℕ) (j : ℕ)

/-- The coefficient `t` of the rounded residual row `k` of the field `a`. -/
def evNodeXi (a k t : ℕ) : ℤ := (slot 168 t (evResXi evenRows st pst a j k) : ℤ) - 2 ^ 54

/-- Each even residual compact row has positive length at most 602: 601 for the even-frequency
radial/polar rows and 602 for the odd-frequency swirl row. -/
theorem evRLen_le (k : ℕ) : evRLen k ≤ 602 ∧ 0 < evRLen k := by
  rcases evRLen_cases k with h | h <;> rw [h.2] <;> omega

/-- For either residual row length, the sum of the nonnegative stored moment-kernel coefficients is
strictly below `2^56`, permitting carry-free application. -/
theorem evMoment_sum_lt (k : ℕ) :
    ∑ s ∈ range (2 * evRLen k - 1), evMomentEntry (evRLen k) s < 2 ^ 56 := by
  obtain ⟨h1, h2, -⟩ := evMomentEntry_sums
  rcases evRLen_cases k with h | h <;> rw [h.2]
  · exact h1
  · exact h2

/-- Passing field guards ensures that spreading a residual row from 168-bit to 192-bit slots
preserves its decoded coefficients with bias `2^54`, and every coefficient has magnitude below
`2^56`. -/
theorem evXi_facts {a k : ℕ} (hg : evFieldGuards evenRows st pst a j = true) (hk : k < 3) :
    evResXiQ evenRows st pst a j k < 2 ^ (evenRows.Wo * evRLen k) ∧
      ∀ t < evRLen k,
        (slot 192 t (evResXiQ evenRows st pst a j k) : ℤ) = evNodeXi st pst j a k t + 2 ^ 54 ∧
          |evNodeXi st pst j a k t| < 2 ^ 56 := by
  unfold evFieldGuards at hg
  rw [Bool.and_eq_true] at hg
  have hk' := List.all_eq_true.mp hg.2 k (List.mem_range.mpr hk)
  rw [Bool.and_eq_true] at hk'
  have hsb := hk'.2
  unfold ResidualRows.slotsBelow at hsb
  have hsb' : Nat.land (evResXi evenRows st pst a j k) (guardMask 168 56 (evRLen k)) = 0 :=
    beq_iff_eq.mp hsb
  have hlt : ∀ t < evRLen k, slot 168 t (evResXi evenRows st pst a j k) < 2 ^ 56 :=
    fun t ht ↦ allSlots_lt_of_guardMask hsb' ht
  have hxi : evResXi evenRows st pst a j k < 2 ^ (evenRows.Wp * evRLen k) := by
    unfold evResXi evResXiOf
    exact Nat.mod_lt _ (by positivity)
  obtain ⟨hq, hqs⟩ := slot_evSpreadQ evenRows_rParamSpec evenRows_pParamSpec
    (n := evRLen k) (by have := (evRLen_le k).1; omega) hxi
  refine ⟨hq, fun t ht ↦ ⟨?_, ?_⟩⟩
  · change (slot evenRows.Wo t (evSpreadQ evenRows (evResXi evenRows st pst a j k)) : ℤ) = _
    rw [hqs t ht]
    unfold evNodeXi
    change (slot 168 t _ : ℤ) = _
    ring
  · unfold evNodeXi
    have h1 := hlt t ht
    have h0 : (0 : ℤ) ≤ slot 168 t (evResXi evenRows st pst a j k) := by positivity
    have h1' : (slot 168 t (evResXi evenRows st pst a j k) : ℤ) < 2 ^ 56 := by exact_mod_cast h1
    rw [abs_lt]
    constructor <;> linarith

/-- The applied residual row is exactly the 192-bit Laurent moment application with moment scale
`2^56`, residual bias `2^54` and output bias `2^114`, selecting the appropriate 601- or 602-slot
kernel. -/
theorem evResU_eq (b k : ℕ) :
    evResUOf evenRows (evResXiQ evenRows st pst b j k) k =
      laurentApply 192 (evRLen k) (2 ^ 56) (evMomentRow 192 (evRLen k))
        (momentCst 192 (evRLen k) (2 ^ 56) (evMomentRow 192 (evRLen k)) (2 ^ 54) (2 ^ 114))
        (evResXiQ evenRows st pst b j k) := by
  have eWo : evenRows.Wo = 192 := rfl
  have ec0 : evenRows.c0 = 2 ^ 56 := rfl
  have eE : evenRows.nuE = evMomentRow 192 601 := evMomentRowE_eq
  have eR : evenRows.nuR = evMomentRow 192 602 := evMomentRowR_eq
  have cE : evenRows.cstE =
      momentCst 192 601 (2 ^ 56) (evMomentRow 192 601) (2 ^ 54) (2 ^ 114) := by
    rw [← evMomentRowE_eq]; simp only [evenRows]
  have cR : evenRows.cstR =
      momentCst 192 602 (2 ^ 56) (evMomentRow 192 602) (2 ^ 54) (2 ^ 114) := by
    rw [← evMomentRowR_eq]; simp only [evenRows]
  unfold evResUOf
  rw [eWo, ec0, eE, eR, cE, cR]
  rcases evRLen_cases k with h | h
  · rw [h.2, show Nat.beq k 2 = true from by rw [h.1]; rfl, Bool.cond_true]
  · have hb2 : Nat.beq k 2 = false := by
      cases hk2 : Nat.beq k 2
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hk2) h.1
    rw [h.2, hb2, Bool.cond_false]

/-- **The velocity pairing at a node**: the cosine component minus the sine ones, each a
compact pairing of the decoded rows, plus `2^190`. -/
theorem cast_evVelPair {a : ℕ} (hga : evFieldGuards evenRows st pst a j = true) :
    (evVelPair evenRows st pst j a : ℤ) =
      evCompactPair (evRLen 0) (evNodeXi st pst j a 0) (evNodeXi st pst j a 0) -
        evCompactPair (evRLen 1) (evNodeXi st pst j a 1) (evNodeXi st pst j a 1) -
        evCompactPair (evRLen 2) (evNodeXi st pst j a 2) (evNodeXi st pst j a 2) + 2 ^ 190 := by
  have hG : ∀ k < 3, (evGramN evenRows (evRLen k) evenRows.cr evenRows.dR
      (evResXiQ evenRows st pst a j k)
      (evResUOf evenRows (evResXiQ evenRows st pst a j k) k) : ℤ) =
      evCompactPair (evRLen k) (evNodeXi st pst j a k) (evNodeXi st pst j a k) +
        2 ^ (evenRows.Wo - 2) := by
    intro k hk
    obtain ⟨hXa, hsa⟩ := evXi_facts st pst j hga hk
    obtain ⟨hl, -⟩ := evRLen_le k
    rw [evResU_eq, show evenRows.cr = 2 ^ 54 from rfl, show evenRows.dR = 2 ^ 114 from rfl]
    exact cast_evGramN_applied (by omega) (by norm_num) (by norm_num) (evMoment_sum_lt k)
      hXa hXa (fun t ht ↦ (hsa t ht).1) (fun t ht ↦ (hsa t ht).1) (fun t ht ↦ (hsa t ht).2)
      (fun t ht ↦ (hsa t ht).2)
  have hb : ∀ k < 3,
      |evCompactPair (evRLen k) (evNodeXi st pst j a k) (evNodeXi st pst j a k)| ≤ 2 ^ 187 := by
    intro k hk
    obtain ⟨-, hsa⟩ := evXi_facts st pst j hga hk
    exact (abs_evCompactPair_le (by have := (evRLen_le k).1; omega) (evMoment_sum_lt k)
      (fun t ht ↦ (hsa t ht).2) (fun t ht ↦ (hsa t ht).2)).trans (by norm_num)
  have h := cast_evVelPairOf evenRows_pParamSpec
    (xi := fun k ↦ evResXiQ evenRows st pst a j k)
    (u := fun k ↦ evResUOf evenRows (evResXiQ evenRows st pst a j k) k)
    (G := fun k ↦ evCompactPair (evRLen k) (evNodeXi st pst j a k) (evNodeXi st pst j a k)) hG hb
  unfold evVelPair
  rw [h]
  rfl

/-- The coefficient `t` of the reduced pressure row `k` of the field `a`. -/
def evNodeY (a k t : ℕ) : ℤ := (slot 168 t (evPressY evenRows st a j k) : ℤ) - 2 ^ 55

/-- The reduced pressure row `k` of the field `a` in the even residual layout: `evNodeY` in the
slots `150` to `450`, zero elsewhere. -/
def evNodeYw (a k t : ℕ) : ℤ := if 150 ≤ t ∧ t < 451 then evNodeY st j a k (t - 150) else 0

omit st j in
/-- A centered integer of magnitude at most `2^122`, rounded by adding `2^67` and dividing by
`2^68`, has magnitude strictly below `2^56`. -/
theorem abs_ediv_two_pow_68_le {x : ℤ} (hx : |x| ≤ 2 ^ 122) :
    |(x + 2 ^ 67) / 2 ^ 68| < 2 ^ 56 := by
  have h := abs_le.mp hx
  have h1 := Int.ediv_mul_le (x + 2 ^ 67) (by norm_num : (2 : ℤ) ^ 68 ≠ 0)
  have h2 := Int.lt_ediv_add_one_mul_self (x + 2 ^ 67) (by norm_num : (0 : ℤ) < 2 ^ 68)
  rw [abs_lt]
  constructor <;> nlinarith

/-- For `k < 2`, under the guards of a field, the spread series `14 + k` (the input of the reduced
pressure row `k`) is below `2^(Wp * 302)` and each of its `302` slots is within `2^122` of the
bias: the hypotheses of `slot_evPressYOf`. -/
theorem evPressSeries_facts {a k : ℕ} (hg : evFieldGuards evenRows st pst a j = true)
    (hk : k < 2) :
    evFieldSAt evenRows st a j (14 + k) < 2 ^ (evenRows.Wp * 302) ∧
      ∀ l < 302, |(slot evenRows.Wp l (evFieldSAt evenRows st a j (14 + k)) : ℤ) -
        slotBias evenRows.K.W| ≤ 2 ^ 122 := by
  unfold evFieldGuards at hg
  rw [Bool.and_eq_true, Bool.and_eq_true] at hg
  have hp := List.all_eq_true.mp hg.1.2 (14 + k) (List.mem_range.mpr (by omega))
  have hbits : evSeriesBits (14 + k) = 123 := by interval_cases k <;> rfl
  have hlen : evFLen (14 + k) = 301 := by interval_cases k <;> rfl
  rw [hbits, hlen] at hp
  set x := evFieldSeriesOf evenRows.K st a j (14 + k)
  have hW : evenRows.K.W = 160 := rfl
  have hx : x < 2 ^ (evenRows.K.W * 302) := lt_of_signedGuardCheck hp
  have hfs : evFieldSAt evenRows st a j (14 + k) < 2 ^ (evenRows.Wp * 302) := by
    rw [evFieldSAt_eq st a j (by omega)]
    exact ResidualRows.spreadS_lt evenRows evenRows_rParamSpec (by norm_num) hx
  have hslot : ∀ l < 302, |(slot evenRows.Wp l (evFieldSAt evenRows st a j (14 + k)) : ℤ) -
      slotBias evenRows.K.W| ≤ 2 ^ 122 := by
    intro l hl
    rw [evFieldSAt_eq st a j (by omega),
      ResidualRows.slot_spreadS evenRows evenRows_rParamSpec (by norm_num) hx hl]
    have h := natAbs_signedSlot_le_of_signedGuardCheck (by rw [hW]; norm_num) hp hl
    rw [show slotBias 123 = 2 ^ 122 by rw [slotBias_succ 122]] at h
    have h' : |signedSlot evenRows.K.W l x| ≤ 2 ^ 122 := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast h
    exact h'
  exact ⟨hfs, hslot⟩

/-- Under the field guards, each of the two reduced pressure rows has 301 valid 168-bit slots;
subtracting bias `2^55` yields coefficients of magnitude below `2^56`. -/
theorem evY_facts {a k : ℕ} (hg : evFieldGuards evenRows st pst a j = true) (hk : k < 2) :
    evPressY evenRows st a j k < 2 ^ (evenRows.Wp * 301) ∧
      ∀ t < 301, (slot 168 t (evPressY evenRows st a j k) : ℤ) = evNodeY st j a k t + 2 ^ 55 ∧
        |evNodeY st j a k t| < 2 ^ 56 := by
  obtain ⟨hfs, hslot⟩ := evPressSeries_facts st pst j hg hk
  obtain ⟨hlt, hs⟩ := slot_evPressYOf evenRows_rParamSpec evenRows_pParamSpec hfs hslot
  refine ⟨hlt, fun t ht ↦ ⟨by unfold evNodeY; ring, ?_⟩⟩
  have e : evNodeY st j a k t = evYVal evenRows (evFieldSAt evenRows st a j (14 + k)) t := by
    unfold evNodeY
    change (slot 168 t (evPressYOf evenRows (evFieldSAt evenRows st a j (14 + k))) : ℤ) -
      2 ^ 55 = _
    rw [show (168 : ℕ) = evenRows.Wp from rfl, hs t ht]
    change _ + (2 : ℤ) ^ 55 - 2 ^ 55 = _
    ring
  rw [e]
  unfold evYVal
  exact abs_ediv_two_pow_68_le (hslot (t + 1) (by omega))

/-- Spreading a guarded pressure row to 192-bit slots preserves its 301 decoded coefficients and
bias `2^55`, with coefficient magnitudes below `2^56`. -/
theorem evYQ_facts {a k : ℕ} (hg : evFieldGuards evenRows st pst a j = true) (hk : k < 2) :
    evPressYQ evenRows st a j k < 2 ^ (evenRows.Wo * 301) ∧
      ∀ t < 301, (slot 192 t (evPressYQ evenRows st a j k) : ℤ) = evNodeY st j a k t + 2 ^ 55 ∧
        |evNodeY st j a k t| < 2 ^ 56 := by
  obtain ⟨hlt, hs⟩ := evY_facts st pst j hg hk
  obtain ⟨hq, hqs⟩ := slot_evSpreadQ evenRows_rParamSpec evenRows_pParamSpec (n := 301)
    (by norm_num) hlt
  refine ⟨hq, fun t ht ↦ ?_⟩
  change (slot evenRows.Wo t (evSpreadQ evenRows (evPressY evenRows st a j k)) : ℤ) = _ ∧ _
  rw [hqs t ht]
  exact hs t ht

/-- The widened guarded pressure row occupies 601 slots: its 301 coefficients lie at indices 150
through 450, with zero coefficients elsewhere and the same bias `2^55`. -/
theorem evYw_facts {a k : ℕ} (hg : evFieldGuards evenRows st pst a j = true) (hk : k < 2) :
    evPressYwOf evenRows (evPressYQ evenRows st a j k) < 2 ^ (evenRows.Wo * 601) ∧
      ∀ t < 601, (slot 192 t (evPressYwOf evenRows (evPressYQ evenRows st a j k)) : ℤ) =
        evNodeYw st j a k t + 2 ^ 55 ∧ |evNodeYw st j a k t| < 2 ^ 56 := by
  obtain ⟨hlt, hs⟩ := evYQ_facts st pst j hg hk
  obtain ⟨hw, hws⟩ := slot_evPressYwOf evenRows_pParamSpec hlt
  refine ⟨hw, fun t ht ↦ ?_⟩
  have e := hws t ht
  change slot 192 t (evPressYwOf evenRows (evPressYQ evenRows st a j k)) = _ at e
  unfold evNodeYw
  rw [e]
  by_cases h : 150 ≤ t ∧ t < 451
  · rw [ite_eq_left h, ite_eq_left h]
    exact hs (t - 150) (by omega)
  · rw [ite_eq_right h, ite_eq_right h]
    exact ⟨by change ((2 ^ 55 : ℕ) : ℤ) = 0 + 2 ^ 55; norm_num, by norm_num⟩

/-- **The pressure pairing at a node**: the two components, each a compact pairing of the
decoded rows, plus `2^190`. -/
theorem cast_evPressPair {a : ℕ} (hga : evFieldGuards evenRows st pst a j = true) :
    (evPressPair evenRows st j a : ℤ) =
      evCompactPair 301 (evNodeY st j a 0) (evNodeY st j a 0) -
        evCompactPair 301 (evNodeY st j a 1) (evNodeY st j a 1) + 2 ^ 190 := by
  have hsum := evMomentEntry_sums.2.2
  have eP : evenRows.nuP = evMomentRow 192 301 := evMomentRowP_eq
  have cP : evenRows.cstP =
      momentCst 192 301 (2 ^ 56) (evMomentRow 192 301) (2 ^ 55) (2 ^ 114) := by
    rw [← evMomentRowP_eq]; simp only [evenRows]
  have hG : ∀ k < 2, (evGramN evenRows 301 evenRows.cp evenRows.dP
      (evPressYQ evenRows st a j k) (evPressVOf evenRows (evPressYQ evenRows st a j k)) : ℤ) =
      evCompactPair 301 (evNodeY st j a k) (evNodeY st j a k) + 2 ^ (evenRows.Wo - 2) := by
    intro k hk
    obtain ⟨hXa, hsa⟩ := evYQ_facts st pst j hga hk
    unfold evPressVOf
    rw [eP, cP, show evenRows.cp = 2 ^ 55 from rfl, show evenRows.dP = 2 ^ 114 from rfl,
      show evenRows.Wo = 192 from rfl, show evenRows.c0 = 2 ^ 56 from rfl]
    exact cast_evGramN_applied (by norm_num) (by norm_num) (by norm_num) hsum hXa
      hXa (fun t ht ↦ (hsa t ht).1) (fun t ht ↦ (hsa t ht).1) (fun t ht ↦ (hsa t ht).2)
      (fun t ht ↦ (hsa t ht).2)
  have hb : ∀ k < 2, |evCompactPair 301 (evNodeY st j a k) (evNodeY st j a k)| ≤ 2 ^ 187 := by
    intro k hk
    obtain ⟨-, hsa⟩ := evYQ_facts st pst j hga hk
    exact (abs_evCompactPair_le (by norm_num) hsum (fun t ht ↦ (hsa t ht).2)
      (fun t ht ↦ (hsa t ht).2)).trans (by norm_num)
  have h := cast_evPressPairOf evenRows_pParamSpec
    (y := fun k ↦ evPressYQ evenRows st a j k)
    (v := fun k ↦ evPressVOf evenRows (evPressYQ evenRows st a j k))
    (G := fun k ↦ evCompactPair 301 (evNodeY st j a k) (evNodeY st j a k)) hG hb
  unfold evPressPair
  rw [h]
  rfl

/-- **The mixed pairing at a node**: the two even components of the residual rows against the
widened pressure rows, each a compact pairing, plus `2^190`. -/
theorem cast_evMixPair {a : ℕ} (hga : evFieldGuards evenRows st pst a j = true) :
    (evMixPair evenRows st pst j a : ℤ) =
      evCompactPair 601 (evNodeXi st pst j a 0) (evNodeYw st j a 0) -
        evCompactPair 601 (evNodeXi st pst j a 1) (evNodeYw st j a 1) + 2 ^ 190 := by
  have hsum := evMomentEntry_sums.2.1
  have eE : evenRows.nuE = evMomentRow 192 601 := evMomentRowE_eq
  have cM : evenRows.cstM =
      momentCst 192 601 (2 ^ 56) (evMomentRow 192 601) (2 ^ 55) (2 ^ 114) := by
    rw [← evMomentRowE_eq]; simp only [evenRows]
  have hr : ∀ k < 2, evRLen k = 601 := fun k hk ↦ by interval_cases k <;> rfl
  have hG : ∀ k < 2, (evGramN evenRows 601 evenRows.cr evenRows.dM
      (evResXiQ evenRows st pst a j k)
      (evPressVwOf evenRows (evPressYwOf evenRows (evPressYQ evenRows st a j k))) : ℤ) =
      evCompactPair 601 (evNodeXi st pst j a k) (evNodeYw st j a k) + 2 ^ (evenRows.Wo - 2) := by
    intro k hk
    obtain ⟨hXa, hsa⟩ := evXi_facts st pst j hga (by omega : k < 3)
    obtain ⟨hXb, hsb⟩ := evYw_facts st pst j hga hk
    rw [hr k hk] at hXa hsa
    unfold evPressVwOf
    rw [eE, cM, show evenRows.cr = 2 ^ 54 from rfl, show evenRows.dM = 2 ^ 114 from rfl,
      show evenRows.Wo = 192 from rfl, show evenRows.c0 = 2 ^ 56 from rfl]
    exact cast_evGramN_applied (by norm_num) (by norm_num) (by norm_num) hsum hXa
      hXb (fun t ht ↦ (hsa t ht).1) (fun t ht ↦ (hsb t ht).1) (fun t ht ↦ (hsa t ht).2)
      (fun t ht ↦ (hsb t ht).2)
  have hb : ∀ k < 2,
      |evCompactPair 601 (evNodeXi st pst j a k) (evNodeYw st j a k)| ≤ 2 ^ 187 := by
    intro k hk
    obtain ⟨-, hsa⟩ := evXi_facts st pst j hga (by omega : k < 3)
    obtain ⟨-, hsb⟩ := evYw_facts st pst j hga hk
    rw [hr k hk] at hsa
    exact (abs_evCompactPair_le (by norm_num) hsum (fun t ht ↦ (hsa t ht).2)
      (fun t ht ↦ (hsb t ht).2)).trans (by norm_num)
  have h := cast_evMixPairOf evenRows_pParamSpec
    (xi := fun k ↦ evResXiQ evenRows st pst a j k)
    (vw := fun k ↦ evPressVwOf evenRows (evPressYwOf evenRows (evPressYQ evenRows st a j k)))
    (G := fun k ↦ evCompactPair 601 (evNodeXi st pst j a k) (evNodeYw st j a k)) hG hb
  unfold evMixPair
  rw [h]
  rfl

/-! ### The stored values of a node -/

omit st pst j in
/-- The first three blocks of the node-value list store the velocity, pressure and mixed values at
offsets `0`, `F` and `2*F` for every field index below `F`. -/
theorem getD_evNodeValsOf (F : ℕ) (vel press mix vn pn : ℕ → ℕ) {a : ℕ} (ha : a < F) :
    (evNodeValsOf F vel press mix vn pn).getD a 0 = vel a ∧
      (evNodeValsOf F vel press mix vn pn).getD (F + a) 0 = press a ∧
      (evNodeValsOf F vel press mix vn pn).getD (2 * F + a) 0 = mix a := by
  unfold evNodeValsOf
  have hl : ∀ g : ℕ → ℕ, ((List.range F).map g).length = F := fun g ↦ by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
      List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
      List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp),
      List.length_map, List.length_range, Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_append, List.length_map, List.length_range]
    rw [show 2 * F + a - (F + F) = a by omega, List.getD_eq_getElem _ _ (by simp; omega)]
    simp

/-- The number of stored even fields. -/
theorem evenRows_F : evenRows.K.F = 19 := rfl

omit st pst j in
/-- Three signed contributions each bounded by `2^187` fit in one unsigned 192-bit slot after
combining them with signs `+,-,-` and bias `2^190`. -/
theorem abs_three_le {x y z : ℤ} (hx : |x| ≤ 2 ^ 187) (hy : |y| ≤ 2 ^ 187) (hz : |z| ≤ 2 ^ 187) :
    0 ≤ x - y - z + 2 ^ 190 ∧ x - y - z + 2 ^ 190 < 2 ^ 192 := by
  have := abs_le.mp hx; have := abs_le.mp hy; have := abs_le.mp hz
  constructor <;> linarith

variable {st pst j} in
/-- **A passing node check decodes**: the guards of every field hold, and the slots `a`, `19 + a`,
`38 + a` of the stored value are the velocity, pressure and mixed pairings of the field `a`. -/
theorem evNodeCheck_decode {lit : ℕ} (h : evNodeCheck evenRows st pst j lit = true) :
    (∀ a < 19, evFieldGuards evenRows st pst a j = true) ∧
      ∀ a < 19, slot 192 a lit = evVelPair evenRows st pst j a ∧
        slot 192 (19 + a) lit = evPressPair evenRows st j a ∧
        slot 192 (38 + a) lit = evMixPair evenRows st pst j a := by
  unfold evNodeCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨-, -⟩, hf⟩, hp⟩ := h
  have hg : ∀ a < 19, evFieldGuards evenRows st pst a j = true := fun a ha ↦
    List.all_eq_true.mp hf a (List.mem_range.mpr (by rw [evenRows_F]; exact ha))
  have hvel : ∀ a < 19, evVelPair evenRows st pst j a < 2 ^ 192 := by
    intro a ha
    have e := cast_evVelPair st pst j (hg a ha)
    have hb' : ∀ k < 3,
        |evCompactPair (evRLen k) (evNodeXi st pst j a k) (evNodeXi st pst j a k)| ≤ 2 ^ 187 := by
      intro k hk
      obtain ⟨-, hsa⟩ := evXi_facts st pst j (hg a ha) hk
      exact (abs_evCompactPair_le (by have := (evRLen_le k).1; omega) (evMoment_sum_lt k)
        (fun t ht ↦ (hsa t ht).2) (fun t ht ↦ (hsa t ht).2)).trans (by norm_num)
    have := (abs_three_le (hb' 0 (by norm_num)) (hb' 1 (by norm_num)) (hb' 2 (by norm_num))).2
    rw [← e] at this
    exact_mod_cast this
  have hpress : ∀ a < 19, evPressPair evenRows st j a < 2 ^ 192 := by
    intro a ha
    have e := cast_evPressPair st pst j (hg a ha)
    have hb' : ∀ k < 2, |evCompactPair 301 (evNodeY st j a k) (evNodeY st j a k)| ≤ 2 ^ 187 := by
      intro k hk
      obtain ⟨-, hsa⟩ := evYQ_facts st pst j (hg a ha) hk
      exact (abs_evCompactPair_le (by norm_num) evMomentEntry_sums.2.2 (fun t ht ↦ (hsa t ht).2)
        (fun t ht ↦ (hsa t ht).2)).trans (by norm_num)
    have := (abs_three_le (hb' 0 (by norm_num)) (hb' 1 (by norm_num)) (z := 0) (by norm_num)).2
    rw [sub_zero, ← e] at this
    exact_mod_cast this
  have hmix : ∀ a < 19, evMixPair evenRows st pst j a < 2 ^ 192 := by
    intro a ha
    have e := cast_evMixPair st pst j (hg a ha)
    have hb' : ∀ k < 2,
        |evCompactPair 601 (evNodeXi st pst j a k) (evNodeYw st j a k)| ≤ 2 ^ 187 := by
      intro k hk
      obtain ⟨-, hsa⟩ := evXi_facts st pst j (hg a ha) (by omega : k < 3)
      obtain ⟨-, hsb⟩ := evYw_facts st pst j (hg a ha) hk
      rw [show evRLen k = 601 by interval_cases k <;> rfl] at hsa
      exact (abs_evCompactPair_le (by norm_num) evMomentEntry_sums.2.1 (fun t ht ↦ (hsa t ht).2)
        (fun t ht ↦ (hsb t ht).2)).trans (by norm_num)
    have := (abs_three_le (hb' 0 (by norm_num)) (hb' 1 (by norm_num)) (z := 0) (by norm_num)).2
    rw [sub_zero, ← e] at this
    exact_mod_cast this
  have hvn : ∀ a < 19, evVelNorm evenRows st pst j a < 2 ^ 192 := by
    intro a ha
    have hG : ∀ k < 3, (evGramN evenRows (evRLen k) evenRows.cr evenRows.cr
        (evResXiQ evenRows st pst a j k) (evResXiQ evenRows st pst a j k) : ℤ) =
        (∑ t ∈ range (evRLen k), evNodeXi st pst j a k t *
          evNodeXi st pst j a k (evRLen k - 1 - t)) + 2 ^ (evenRows.Wo - 2) := by
      intro k hk
      obtain ⟨hXa, hsa⟩ := evXi_facts st pst j (hg a ha) hk
      obtain ⟨hl, -⟩ := evRLen_le k
      rw [show evenRows.cr = 2 ^ 54 from rfl]
      exact cast_evGramN_plain (by norm_num) hXa (fun t ht ↦ (hsa t ht).1)
        (fun t ht ↦ (hsa t ht).2) (by omega)
    have hb : ∀ k < 3, |∑ t ∈ range (evRLen k), evNodeXi st pst j a k t *
        evNodeXi st pst j a k (evRLen k - 1 - t)| ≤ 2 ^ 187 := by
      intro k hk
      obtain ⟨-, hsa⟩ := evXi_facts st pst j (hg a ha) hk
      exact abs_rev_le (by have := (evRLen_le k).1; omega) fun t ht ↦ (hsa t ht).2
    have e := cast_evVelNormOf evenRows_pParamSpec (xi := fun k ↦ evResXiQ evenRows st pst a j k)
      hG hb
    have := (abs_three_le (hb 0 (by norm_num)) (hb 1 (by norm_num)) (hb 2 (by norm_num))).2
    rw [show evenRows.Wo - 2 = 190 from rfl] at e
    rw [← e] at this
    exact_mod_cast this
  have hpn : ∀ a < 19, evPressNorm evenRows st j a < 2 ^ 192 := by
    intro a ha
    have hG : ∀ k < 2, (evGramN evenRows 301 evenRows.cp evenRows.cp
        (evPressYQ evenRows st a j k) (evPressYQ evenRows st a j k) : ℤ) =
        (∑ t ∈ range 301, evNodeY st j a k t * evNodeY st j a k (301 - 1 - t)) +
          2 ^ (evenRows.Wo - 2) := by
      intro k hk
      obtain ⟨hXa, hsa⟩ := evYQ_facts st pst j (hg a ha) hk
      rw [show evenRows.cp = 2 ^ 55 from rfl]
      exact cast_evGramN_plain (by norm_num) hXa (fun t ht ↦ (hsa t ht).1)
        (fun t ht ↦ (hsa t ht).2) (by norm_num)
    have hb : ∀ k < 2, |∑ t ∈ range 301, evNodeY st j a k t * evNodeY st j a k (301 - 1 - t)| ≤
        2 ^ 187 := by
      intro k hk
      obtain ⟨-, hsa⟩ := evYQ_facts st pst j (hg a ha) hk
      exact abs_rev_le (by norm_num) fun t ht ↦ (hsa t ht).2
    have e := cast_evPressNormOf evenRows_pParamSpec (y := fun k ↦ evPressYQ evenRows st a j k)
      hG hb
    have := (abs_three_le (hb 0 (by norm_num)) (hb 1 (by norm_num)) (z := 0) (by norm_num)).2
    rw [show evenRows.Wo - 2 = 190 from rfl] at e
    rw [sub_zero, ← e] at this
    exact_mod_cast this
  have hv : evNodeVals evenRows st pst j = evNodeValsOf 19 (evVelPair evenRows st pst j)
      (evPressPair evenRows st j) (evMixPair evenRows st pst j) (evVelNorm evenRows st pst j)
      (evPressNorm evenRows st j) := rfl
  have hall : ∀ x ∈ evNodeVals evenRows st pst j, x < 2 ^ 192 := by
    intro x hx
    rw [hv] at hx
    unfold evNodeValsOf at hx
    simp only [List.mem_append, List.mem_map, List.mem_range] at hx
    rcases hx with (((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · exact hvel a ha
    · exact hpress a ha
    · exact hmix a ha
    · exact hvn a ha
    · exact hpn a ha
  have hlit : lit = ResidualRows.packNats 192 (evNodeVals evenRows st pst j) := by
    rw [← hp]; rfl
  refine ⟨hg, fun a ha ↦ ?_⟩
  obtain ⟨g1, g2, g3⟩ := getD_evNodeValsOf 19 (evVelPair evenRows st pst j)
    (evPressPair evenRows st j) (evMixPair evenRows st pst j) (evVelNorm evenRows st pst j)
    (evPressNorm evenRows st j) ha
  rw [hlit, ResidualRows.slot_packNats hall, ResidualRows.slot_packNats hall,
    ResidualRows.slot_packNats hall, hv]
  exact ⟨g1, g2, g3⟩

end Node

end NavierStokes.Nonuniqueness.EvenResidual
