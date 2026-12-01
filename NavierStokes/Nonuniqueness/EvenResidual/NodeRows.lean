/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.RowBounds
public import NavierStokes.Nonuniqueness.EvenResidual.ProductBounds
public import NavierStokes.Nonuniqueness.EvenResidual.NodeTheta
public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeRowErrors

/-!
# The even residual rows of a checked node

The even program forms the profile combinations of the odd one (`evenRows_comboAt`). At a node
whose even check and odd check pass, the residual row of the component `k` of an even field is
the integer row `evResTarget` of its rounded padded field rows `evNodeXv`, the profile
combinations `nodeGv` of the odd program and its field-only values `evNodeFv` (`evResRow_node`),
and the decoded row `evNodeXi` is its rounding to the pairing grid (`evNodeXi_eq_xiVal`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant
open NavierStokes.Nonuniqueness.Determinant.ResidualRows (prodTerms onlyTerms xiVal)
open NavierStokes.Nonuniqueness.Determinant.ResidualRows (prodTerms_length_le)

/-- Two row programs with the same profile parameters form the same profile combinations. -/
theorem comboAt_congr {R R' : ResidualRows} (hWp : R.Wp = R'.Wp) (hlgP : R.lgP = R'.lgP)
    (hW : R.K.W = R'.K.W) (hkg : R.kg = R'.kg) (hβg : R.βg = R'.βg) (hcg : R.cg = R'.cg)
    (hP : ∀ pst j p, R.K.profSeriesOf pst j p = R'.K.profSeriesOf pst j p) (pst : ℕ → ℕ)
    (j g : ℕ) : R.comboAt pst j g = R'.comboAt pst j g := by
  simp only [ResidualRows.comboAt, ResidualRows.comboP, ResidualRows.comboPOf,
    ResidualRows.comboOf, ResidualRows.profSAt, ResidualRows.spreadS, ResidualRows.profXOf,
    ResidualRows.cst, hWp, hlgP, hW, hkg, hβg, hcg, hP]

/-- Even and odd residual rows use the same product-slot width, so their shared profile combinations
can be identified slotwise. -/
theorem evenRows_Wp : evenRows.Wp = residualRows.Wp := rfl

/-- Even and odd profile-row spreading uses the same capacity parameter. -/
theorem evenRows_lgP : evenRows.lgP = residualRows.lgP := rfl

/-- Both kernels use the same angular-family coefficient width, preserving the signed-slot
interpretation of shared profile series. -/
theorem evenRows_KW : evenRows.K.W = residualRows.K.W := rfl

/-- Even and odd profile combinations use the same rounding shift. -/
theorem evenRows_kg : evenRows.kg = residualRows.kg := rfl

/-- Even and odd profile combinations use the same initial rounding offset. -/
theorem evenRows_βg : evenRows.βg = residualRows.βg := rfl

/-- Even and odd profile combinations have the same final coefficient bias. -/
theorem evenRows_cg : evenRows.cg = residualRows.cg := rfl

/-- Given the same profile-stage vectors, the two kernel records compute exactly the same profile
series at every node and series selector. -/
theorem evenRows_profSeriesOf (pst : ℕ → ℕ) (j p : ℕ) :
    evenRows.K.profSeriesOf pst j p = residualRows.K.profSeriesOf pst j p := rfl

/-- The even and odd programs read identical profile first-stage vectors at each radial node. -/
theorem evPstAt_eq_pstAt (j : ℕ) : evPstAt j = pstAt j := funext fun _ ↦ rfl

/-- **The even program forms the profile combinations of the odd one.** -/
theorem evenRows_comboAt (j g : ℕ) :
    evenRows.comboAt (evPstAt j) j g = residualRows.comboAt (pstAt j) j g := by
  rw [evPstAt_eq_pstAt]
  exact comboAt_congr (R := evenRows) (R' := residualRows) evenRows_Wp evenRows_lgP evenRows_KW
    evenRows_kg evenRows_βg evenRows_cg evenRows_profSeriesOf _ j g

/-- The rounded padded even field rows of the field `a` at the node `j` for the component `k`. -/
def evNodeXv (j a k : ℕ) : ℕ → ℕ → ℤ := fun p i ↦
  evXpVal evenRows (evFieldXAt evenRows (evStAt j) a j p) p (!Nat.beq k 2) i

/-- The field-only values of the even field `a` at the node `j`. -/
def evNodeFv (j a : ℕ) : ℕ → ℕ → ℤ := fun p i ↦
  signedSlot 160 (i + 1) (evFieldSeriesOf evenKernel (evStAt j) a j p)

/-- The kernel's integer even residual row of the component `k` at the node. -/
abbrev evNodeT (j a k : ℕ) : ℕ → ℤ :=
  evResTarget evenRows (evNodeXv j a k) (nodeGv j) (evNodeFv j a) k

section Node

variable {st : ℕ → ℕ} {j lit lit' : ℕ}
  (hc : evNodeCheck evenRows (evStAt j) (evPstAt j) j lit = true)
  (hres : residualRows.nodeCheck st (pstAt j) j lit' = true)

include hc in
/-- A passing even node check includes the coefficient-sum guards for all even field programs at
that node. -/
theorem evNodeCheck_coefs : evCoefsOK evenKernel j = true := by
  unfold evNodeCheck at hc
  simp only [Bool.and_eq_true] at hc
  exact hc.1.1.1

include hc in
/-- A passing even node check includes the scalar, series and residual guards for every stored
field. -/
theorem evNodeCheck_field {a : ℕ} (ha : a < 19) :
    evFieldGuards evenRows (evStAt j) (evPstAt j) a j = true :=
  (evNodeCheck_decode hc).1 a ha

include hc in
/-- The node coefficient and field guards establish the valid-group and compatible-family
specification for each of the sixteen even field series. -/
theorem evNodeCheck_seriesSpec {a p : ℕ} (ha : a < 19) (hp : p < 16) :
    EvSeriesSpec evenKernel (evStAt j) a j p :=
  evenKernel_seriesSpec (evNodeCheck_coefs hc) (evNodeCheck_field hc ha) hp

include hres in
/-- The padded profile combinations of the even program: slots `nodeGv + cg`. -/
theorem evNodeCombo_facts {g : ℕ} (hg : g < 14) :
    evenRows.comboAt (evPstAt j) j g < 2 ^ (evenRows.Wp * 302) ∧
      ∀ t < 302, (slot evenRows.Wp t (evenRows.comboAt (evPstAt j) j g) : ℤ) =
        nodeGv j g t + evenRows.cg := by
  rw [evenRows_comboAt, evenRows_Wp, evenRows_cg]
  exact nodeCombo_facts hres hg

include hres in
/-- The passing odd node check bounds every shared profile-combination coefficient by the even
kernel bias `cg`. -/
theorem abs_nodeGv_le_even {g : ℕ} (hg : g < 14) (t : ℕ) : |nodeGv j g t| ≤ evenRows.cg :=
  abs_nodeGv_le hres hg t

variable {a : ℕ} (ha : a < 19)

include hc ha in
/-- For a checked even field, its padded rounded field row fits in 301 product slots and contains
exactly the decoded product coefficients plus bias `cf`. -/
theorem evNodeX_facts (k : ℕ) {p : ℕ} (hp : p < 16) :
    evFieldXp evenRows (evStAt j) a j p (!Nat.beq k 2) < 2 ^ (evenRows.Wp * 301) ∧
      ∀ i < 301, (slot evenRows.Wp i (evFieldXp evenRows (evStAt j) a j p (!Nat.beq k 2)) :
        ℤ) = evNodeXv j a k p i + evenRows.cf := by
  have hS := evNodeCheck_seriesSpec hc ha hp
  have hg := evSeriesGuard_of_evFieldGuards (evNodeCheck_field hc ha) hp
  exact slot_evPadX evenRows_rParamSpec evenRows_fParamSpec (!Nat.beq k 2)
    (slot_evFieldXAt hS hp hg).1

include hc ha in
/-- For a checked field, each padded field coefficient has magnitude at most `cf = 2^66`;
zero-padding preserves the rounded-series bound. -/
theorem abs_evNodeXv_le (k : ℕ) {p : ℕ} (hp : p < 16) {i : ℕ} (hi : i < 301) :
    |evNodeXv j a k p i| ≤ evenRows.cf := by
  have hS := evNodeCheck_seriesSpec hc ha hp
  have hg := evSeriesGuard_of_evFieldGuards (evNodeCheck_field hc ha) hp
  have hx : ∀ l < evFLen p + 1,
      |evXVal evenRows (evFieldSAt evenRows (evStAt j) a j p) l| ≤ 2 ^ 66 := by
    intro l hl
    rw [evXVal_eq hS hp hl]
    exact abs_roundShift_le (by norm_num) (by
      have := abs_signedSlot_evFieldSeries_le hg hl
      rw [show (2 : ℤ) ^ 60 * 2 ^ 66 = 2 ^ 126 by norm_num]; exact this)
  have hc66 : evenRows.cf = 2 ^ 66 := rfl
  unfold evNodeXv
  rw [evXpVal_eq hS hp hg _ hi, hc66]
  have hcases := evFLen_cases p
  split_ifs <;> first | exact hx _ (by omega) | simp

include hc ha in
/-- For a checked field, every field-only coefficient has magnitude at most `2^126`, as supplied by
its series guard. -/
theorem abs_evNodeFv_le {p : ℕ} (hp : p < 16) {i : ℕ} (hi : i < evFLen p) :
    |evNodeFv j a p i| ≤ 2 ^ 126 :=
  abs_signedSlot_evFieldSeries_le (evSeriesGuard_of_evFieldGuards (evNodeCheck_field hc ha) hp)
    (by omega)

include hc hres ha in
/-- **The even residual rows of a checked node.** -/
theorem evResRow_node (k : ℕ) :
    evResRow evenRows (evStAt j) (evPstAt j) a j k < 2 ^ (evenRows.Wp * 603) ∧
      ∀ q < 603, (slot evenRows.Wp q (evResRow evenRows (evStAt j) (evPstAt j) a j k) : ℤ) =
        evNodeT j a k q :=
  evResRowOf_spec evenRows_rParamSpec evenRows_fParamSpec evenRows_gParamSpec
    (fun t ht ↦ evNodeX_facts hc ha k (prodTerms_lt k t ht).1)
    (fun t ht ↦ evNodeCombo_facts hres (prodTerms_lt k t ht).2)
    (fun p hp ↦ evFieldSAt_facts (evNodeCheck_seriesSpec hc ha (onlyTerms_lt k p hp))
      (onlyTerms_lt k p hp))
    (fun t ht i hi ↦ abs_evNodeXv_le hc ha k (prodTerms_lt k t ht).1 hi)
    (fun t ht j' _ ↦ abs_nodeGv_le_even hres (prodTerms_lt k t ht).2 j')
    (fun p hp i hi ↦ (abs_evNodeFv_le hc ha (onlyTerms_lt k p hp) hi).trans (by
      rw [show evenRows.cF = 2 ^ 127 from rfl]; norm_num))

omit ha in
/-- The top auxiliary coefficient of the 603-slot target is zero: all 301-by-302 convolutions and
shifted field-only rows have already ended, and the bias stops before this slot. -/
theorem evNodeT_602 (k : ℕ) : evNodeT j a k 602 = 0 := by
  unfold evNodeT evResTarget
  rw [ite_eq_right (by norm_num), add_zero]
  have h1 : ((prodTerms k).map fun t ↦ zConv 301 302 (evNodeXv j a k t.1) (nodeGv j t.2) 602).sum =
      0 := List.sum_eq_zero fun y hy ↦ by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy
    exact zconv_eq_zero_of_le (by norm_num)
  have h2 : ((onlyTerms k).map fun p ↦ if evOnlyOff k ≤ 602 ∧ 602 - evOnlyOff k < evFLen p then
      evNodeFv j a p (602 - evOnlyOff k) else 0).sum = 0 := List.sum_eq_zero fun y hy ↦ by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
    have h1 : evOnlyOff k = 150 ∨ evOnlyOff k = 151 := by
      unfold evOnlyOff; cases Nat.beq k 2 <;> simp
    have h2 := evFLen_cases p
    rw [ite_eq_right (by omega)]
  rw [h1, h2]; ring

include hc hres ha in
/-- With both node checks passing, every target coefficient below 602 lies within `2^142` of bias
`2^143`; the bounded products and at most two field-only terms fit inside that margin. -/
theorem abs_evNodeT_sub_le (k : ℕ) {q : ℕ} (hq : q < 602) :
    |evNodeT j a k q - 2 ^ 143| ≤ 2 ^ 142 := by
  unfold evNodeT evResTarget
  rw [ite_eq_left hq, show evenRows.wR - 1 = 143 from rfl, show evenRows.sF = 0 from rfl,
    pow_zero, one_mul, add_sub_cancel_right]
  have hz : ∀ t ∈ prodTerms k, |zConv 301 302 (evNodeXv j a k t.1) (nodeGv j t.2) q| ≤
      301 * (2 ^ 66 * 2 ^ 63) := fun t ht ↦
    abs_zconv_le (fun i hi ↦ abs_evNodeXv_le hc ha k (prodTerms_lt k t ht).1 hi)
      (fun j' _ ↦ abs_nodeGv_le_even hres (prodTerms_lt k t ht).2 j') (by norm_num)
      (by norm_num) q
  have h1 : |((prodTerms k).map fun t ↦
      zConv 301 302 (evNodeXv j a k t.1) (nodeGv j t.2) q).sum| ≤
      6 * (301 * (2 ^ 66 * 2 ^ 63)) := by
    refine (abs_list_sum_le_int _ _ (fun _ ↦ 301 * (2 ^ 66 * 2 ^ 63)) hz).trans ?_
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    gcongr
    exact_mod_cast prodTerms_length_le
  have hf : ∀ p ∈ onlyTerms k, |(if evOnlyOff k ≤ q ∧ q - evOnlyOff k < evFLen p then
      evNodeFv j a p (q - evOnlyOff k) else 0)| ≤ 2 ^ 126 := by
    intro p hp
    split_ifs with h
    · exact abs_evNodeFv_le hc ha (onlyTerms_lt k p hp) h.2
    · simp
  have h2 : |((onlyTerms k).map fun p ↦ if evOnlyOff k ≤ q ∧ q - evOnlyOff k < evFLen p then
      evNodeFv j a p (q - evOnlyOff k) else 0).sum| ≤ 2 * 2 ^ 126 := by
    refine (abs_list_sum_le_int _ _ (fun _ ↦ 2 ^ 126) hf).trans ?_
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    gcongr
    exact_mod_cast evOnlyTerms_spec.1
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 6 * (301 * (2 ^ 66 * 2 ^ 63)) + 2 * 2 ^ 126 := add_le_add h1 h2
    _ ≤ 2 ^ 142 := by norm_num

/-- In the radial and polar rows every product has a field row of `300` coefficients or a
combination of `301`, so that its top slot vanishes. -/
theorem evProdTerms_top (k : ℕ) (hk : k < 2) : ∀ t ∈ prodTerms k,
    evFLen t.1 = 300 ∨ (ResidualRows.gLen t.2 = 301 ∧ t.2 < 14) := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> decide

omit ha in
/-- The top coefficient of the radial and polar rows is the offset only. -/
theorem evNodeT_601 {k : ℕ} (hk : k < 2) : evNodeT j a k 601 = 2 ^ 143 := by
  unfold evNodeT evResTarget
  rw [ite_eq_left (by norm_num), show evenRows.wR - 1 = 143 from rfl]
  have hz : ∀ (x y : ℕ → ℤ), zConv 301 302 x y 601 = x 300 * y 301 := by
    intro x y
    unfold zConv
    rw [sum_eq_single 300 (fun i hi hne ↦ sum_eq_zero fun j' hj ↦ by
        have := mem_range.mp hi; have := mem_range.mp hj
        rw [ite_eq_right (by omega)]) (by simp),
      sum_eq_single 301 (fun j' hj hne ↦ by rw [ite_eq_right (by omega)]) (by simp),
      ite_eq_left (by norm_num)]
  have hb : (!Nat.beq k 2) = true := by
    cases h : Nat.beq k 2
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
  have hx0 : ∀ p, evFLen p = 300 → evNodeXv j a k p 300 = 0 := by
    intro p hp
    unfold evNodeXv evXpVal
    rw [hp, ite_eq_right (by norm_num), hb, ite_eq_left rfl, ite_eq_right (lt_irrefl 300)]
  have hg0 : ∀ g < 14, ResidualRows.gLen g = 301 → nodeGv j g 301 = 0 := fun g hg hl ↦
    nodeGv_eq_zero_of_le hg (by omega)
  have hp : ((prodTerms k).map fun t ↦
      zConv 301 302 (evNodeXv j a k t.1) (nodeGv j t.2) 601).sum = 0 := by
    refine List.sum_eq_zero fun y hy ↦ ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    rw [hz]
    rcases evProdTerms_top k hk t ht with h | ⟨h, hg⟩
    · rw [hx0 _ h, zero_mul]
    · rw [hg0 _ hg h, mul_zero]
  have ho : ((onlyTerms k).map fun p ↦ if evOnlyOff k ≤ 601 ∧ 601 - evOnlyOff k < evFLen p then
      evNodeFv j a p (601 - evOnlyOff k) else 0).sum = 0 := List.sum_eq_zero fun y hy ↦ by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
    have h1 : evOnlyOff k = 150 ∨ evOnlyOff k = 151 := by
      unfold evOnlyOff; cases Nat.beq k 2 <;> simp
    have h2 := evFLen_cases p
    rw [ite_eq_right (by omega)]
  rw [hp, ho]; ring

include hc hres ha in
/-- **The decoded row of a checked node is the rounding of the integer even residual row.** -/
theorem evNodeXi_eq_xiVal {k : ℕ} (hk : k < 3) {t : ℕ} (ht : t < evRLen k) :
    evNodeXi (evStAt j) (evPstAt j) j a k t = xiVal (evNodeT j a k) t := by
  obtain ⟨hr, hs⟩ := evResRow_node hc hres ha k
  have hg := evNodeCheck_field hc ha
  unfold evFieldGuards at hg
  rw [Bool.and_eq_true] at hg
  have hk' := List.all_eq_true.mp hg.2 k (List.mem_range.mpr hk)
  have h := evResXiOf_spec evenRows_rParamSpec evenRows_fParamSpec
    evenRows_xParamSpec hr hs (evNodeT_602 k) (fun q hq ↦ abs_evNodeT_sub_le hc hres ha k hq)
    (fun h2 ↦ evNodeT_601 (by omega)) hk'
  have e := (h.2 t ht).1
  unfold evNodeXi
  change (slot 168 t (evResXiOf evenRows (evResRow evenRows (evStAt j) (evPstAt j) a j k) k) :
    ℤ) - 2 ^ 54 = _
  rw [show (168 : ℕ) = evenRows.Wp from rfl, e, show evenRows.cr = 2 ^ 54 from rfl]
  push_cast
  ring

end Node

end NavierStokes.Nonuniqueness.EvenResidual
