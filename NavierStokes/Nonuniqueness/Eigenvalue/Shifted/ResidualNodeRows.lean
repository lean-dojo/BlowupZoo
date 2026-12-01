/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeRows
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualNodeTheta
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualInstanceSpec

/-!
# The residual rows of a family at a checked node

For the data rows `R : ResidualData 𝒟` of a family, as in
`NavierStokes.Nonuniqueness.Determinant.ResidualNodeRows`: at a node whose check passes, the
residual row of the component `k` of the field `a` is the integer row `resTarget xv gv Fv k` of its
rounded field rows (`nodeXv R`), its profile combinations (`nodeGv`, those of the route) and its
field-only values (`nodeFv R`) (`resRow_node`), and the decoded row `nodeXi` is its rounding to the
pairing grid (`nodeXi_eq_xiVal`). The coefficient and profile facts of a checked node do not depend
on the field data and are those of the route (`Determinant.nodeCheck_coefs`,
`Determinant.nodeCombo_facts`, `Determinant.abs_nodeGv_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open CAS.Numerics Finset ResidualRows

variable {𝒟 : TableFamily} (ℛ : ResidualData 𝒟)

/-- The rounded padded field rows of the field `a` at the node `j` for the component `k`. -/
def nodeXv (j a k : ℕ) : ℕ → ℕ → ℤ := fun p i ↦
  residualRows.xpVal (residualRows.fieldXAt (stAt ℛ j) a j p) p (Nat.beq k 2) i

/-- The field-only values of the field `a` at the node `j`. -/
def nodeFv (j a : ℕ) : ℕ → ℕ → ℤ := fun p i ↦
  signedSlot 160 (i + 1) (residualKernel.fieldSeriesOf (stAt ℛ j) a j p)

section Node

variable {j lit : ℕ} (hc : residualRows.nodeCheck (stAt ℛ j) (pstAt j) j lit = true)
include hc

/-- A passing node check passes the guards of every field. -/
theorem nodeCheck_field {a : ℕ} (ha : a < 25) :
    residualRows.fieldGuards (stAt ℛ j) (pstAt j) a j = true :=
  (nodeCheck_decode hc).1 a ha

/-- At a checked node every field series meets `SeriesSpec`. -/
theorem nodeCheck_seriesSpec {a p : ℕ} (ha : a < 25) (hp : p < 16) :
    residualKernel.SeriesSpec (stAt ℛ j) a j p :=
  seriesSpec ℛ (nodeCheck_coefs hc) ha hp

variable {a : ℕ} (ha : a < 25)
include ha

/-- The padded field rows of a checked node fit their slots and hold the rounded rows plus `cf`. -/
theorem nodeX_facts (k : ℕ) {p : ℕ} (hp : p < 16) :
    residualRows.fieldXp (stAt ℛ j) a j p (Nat.beq k 2) < 2 ^ (residualRows.Wp * 301) ∧
      ∀ i < 301, (slot residualRows.Wp i (residualRows.fieldXp (stAt ℛ j) a j p (Nat.beq k 2)) :
        ℤ) = nodeXv ℛ j a k p i + residualRows.cf := by
  have hS := nodeCheck_seriesSpec ℛ hc ha hp
  have hg := seriesGuard_of_fieldGuards (nodeCheck_field ℛ hc ha) hp
  exact slot_padX residualRows residualRows_rParamSpec residualRows_fParamSpec (Nat.beq k 2)
      (slot_fieldXAt hS hp hg).1

/-- The rounded padded field rows of a checked node are at most `cf`. -/
theorem abs_nodeXv_le (k : ℕ) {p : ℕ} (hp : p < 16) {i : ℕ} (hi : i < 301) :
    |nodeXv ℛ j a k p i| ≤ residualRows.cf := by
  have hS := nodeCheck_seriesSpec ℛ hc ha hp
  have hg := seriesGuard_of_fieldGuards (nodeCheck_field ℛ hc ha) hp
  have hx : ∀ l < fLen p + 1, |residualRows.xVal (residualRows.fieldSAt (stAt ℛ j) a j p) l| ≤
      2 ^ 66 := by
    intro l hl
    rw [xVal_eq hS hp hl]
    exact abs_roundShift_le (by norm_num) (by
      have := abs_signedSlot_fieldSeries_le hg hl
      rw [show (2 : ℤ) ^ 44 * 2 ^ 66 = 2 ^ 110 by norm_num]; exact this)
  have hc66 : residualRows.cf = 2 ^ 66 := rfl
  unfold nodeXv
  rw [xpVal_eq hS hp hg _ hi, hc66]
  have hcases := fLen_cases p
  split_ifs <;> first | exact hx _ (by omega) | simp

/-- The field-only values of a checked node are at most `cF`. -/
theorem abs_nodeFv_le {p : ℕ} (hp : p < 16) {i : ℕ} (hi : i < fLen p) :
    |nodeFv ℛ j a p i| ≤ residualRows.cF :=
  abs_signedSlot_fieldSeries_le (seriesGuard_of_fieldGuards (nodeCheck_field ℛ hc ha) hp)
    (by omega)

/-- **The residual rows of a checked node.** -/
theorem resRow_node (k : ℕ) :
    residualRows.resRow (stAt ℛ j) (pstAt j) a j k < 2 ^ (residualRows.Wp * 603) ∧
      ∀ q < 603, (slot residualRows.Wp q (residualRows.resRow (stAt ℛ j) (pstAt j) a j k) : ℤ) =
        residualRows.resTarget (nodeXv ℛ j a k) (nodeGv j) (nodeFv ℛ j a) k q := by
  have hO : residualRows.OParamSpec := ⟨rfl, rfl, rfl⟩
  exact resRowOf_spec residualRows residualRows_rParamSpec residualRows_fParamSpec
      residualRows_gParamSpec hO
    (fun t ht ↦ nodeX_facts ℛ hc ha k (prodTerms_lt k t ht).1)
    (fun t ht ↦ nodeCombo_facts hc (prodTerms_lt k t ht).2)
    (fun p hp ↦ fieldSAt_facts (nodeCheck_seriesSpec ℛ hc ha (onlyTerms_lt k p hp))
      (onlyTerms_lt k p hp))
    (fun t ht i hi ↦ abs_nodeXv_le ℛ hc ha k (prodTerms_lt k t ht).1 hi)
    (fun t ht j' _ ↦ abs_nodeGv_le hc (prodTerms_lt k t ht).2 j')
    (fun p hp i hi ↦ abs_nodeFv_le ℛ hc ha (onlyTerms_lt k p hp) hi)

/-- The kernel's integer residual row of the component `k` at the node. -/
abbrev nodeT (j a k : ℕ) : ℕ → ℤ :=
    residualRows.resTarget (nodeXv ℛ j a k) (nodeGv j) (nodeFv ℛ j a) k

omit hc ha in
/-- The integer residual row of a checked node vanishes at the slot `602`. -/
theorem nodeT_602 (k : ℕ) : nodeT ℛ j a k 602 = 0 := by
  unfold nodeT ResidualRows.resTarget
  rw [ite_eq_right (by norm_num), add_zero]
  have h1 : ((prodTerms k).map fun t ↦ zConv 301 302 (nodeXv ℛ j a k t.1) (nodeGv j t.2) 602).sum =
      0 := List.sum_eq_zero fun y hy ↦ by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy
    exact zconv_eq_zero_of_le (by norm_num)
  have h2 : ((onlyTerms k).map fun p ↦ if onlyOff k ≤ 602 ∧ 602 - onlyOff k < fLen p then
      nodeFv ℛ j a p (602 - onlyOff k) else 0).sum = 0 := List.sum_eq_zero fun y hy ↦ by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
    have h1 : onlyOff k = 150 ∨ onlyOff k = 151 := by unfold onlyOff; cases Nat.beq k 2 <;> simp
    have h2 := fLen_cases p
    rw [ite_eq_right (by omega)]
  rw [h1, h2]; ring

/-- The integer residual row of a checked node is within `2^142` of `2^143`. -/
theorem abs_nodeT_sub_le (k : ℕ) {q : ℕ} (hq : q < 602) :
    |nodeT ℛ j a k q - 2 ^ 143| ≤ 2 ^ 142 := by
  unfold nodeT ResidualRows.resTarget
  rw [ite_eq_left hq, show residualRows.wR - 1 = 143 from rfl, show residualRows.sF = 16 from rfl,
    add_sub_cancel_right]
  have hz : ∀ t ∈ prodTerms k, |zConv 301 302 (nodeXv ℛ j a k t.1) (nodeGv j t.2) q| ≤
      301 * (2 ^ 66 * 2 ^ 63) := fun t ht ↦
    abs_zconv_le (fun i hi ↦ abs_nodeXv_le ℛ hc ha k (prodTerms_lt k t ht).1 hi)
      (fun j' _ ↦ abs_nodeGv_le hc (prodTerms_lt k t ht).2 j') (by norm_num) (by norm_num) q
  have h1 : |((prodTerms k).map fun t ↦ zConv 301 302 (nodeXv ℛ j a k t.1) (nodeGv j t.2) q).sum| ≤
      6 * (301 * (2 ^ 66 * 2 ^ 63)) := by
    refine (abs_list_sum_le_int _ _ (fun _ ↦ 301 * (2 ^ 66 * 2 ^ 63)) hz).trans ?_
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    gcongr
    exact_mod_cast prodTerms_length_le
  have hf : ∀ p ∈ onlyTerms k, |(if onlyOff k ≤ q ∧ q - onlyOff k < fLen p then
      nodeFv ℛ j a p (q - onlyOff k) else 0)| ≤ 2 ^ 110 := by
    intro p hp
    split_ifs with h
    · exact abs_nodeFv_le ℛ hc ha (onlyTerms_lt k p hp) h.2
    · simp
  have h2 : |((onlyTerms k).map fun p ↦ if onlyOff k ≤ q ∧ q - onlyOff k < fLen p then
      nodeFv ℛ j a p (q - onlyOff k) else 0).sum| ≤ 2 * 2 ^ 110 := by
    refine (abs_list_sum_le_int _ _ (fun _ ↦ 2 ^ 110) hf).trans ?_
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    gcongr
    exact_mod_cast onlyTerms_spec.1
  have h3 := abs_add_le ((prodTerms k).map fun t ↦ zConv 301 302 (nodeXv ℛ j a k t.1)
    (nodeGv j t.2) q).sum (2 ^ 16 * ((onlyTerms k).map fun p ↦ if onlyOff k ≤ q ∧
      q - onlyOff k < fLen p then nodeFv ℛ j a p (q - onlyOff k) else 0).sum)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2 ^ 16)] at h3
  have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℤ) ≤ 2 ^ 16)
  calc _ ≤ _ := h3
    _ ≤ 6 * (301 * (2 ^ 66 * 2 ^ 63)) + 2 ^ 16 * (2 * 2 ^ 110) := by linarith
    _ ≤ 2 ^ 142 := by norm_num

omit hc ha in
/-- The top coefficient of the azimuthal row is the offset only. -/
theorem nodeT_601 : nodeT ℛ j a 2 601 = 2 ^ 143 := by
  unfold nodeT ResidualRows.resTarget
  rw [ite_eq_left (by norm_num), show residualRows.wR - 1 = 143 from rfl]
  have hz : ∀ (x y : ℕ → ℤ), zConv 301 302 x y 601 = x 300 * y 301 := by
    intro x y
    unfold zConv
    rw [sum_eq_single 300 (fun i hi hne ↦ sum_eq_zero fun j' hj ↦ by
        have := mem_range.mp hi; have := mem_range.mp hj
        rw [ite_eq_right (by omega)]) (by simp),
      sum_eq_single 301 (fun j' hj hne ↦ by rw [ite_eq_right (by omega)]) (by simp),
      ite_eq_left (by norm_num)]
  have hx0 : ∀ p, fLen p = 300 → nodeXv ℛ j a 2 p 300 = 0 := by
    intro p hp
    unfold nodeXv ResidualRows.xpVal
    rw [hp, ite_eq_right (by norm_num), ite_eq_left (show Nat.beq 2 2 = true from rfl),
      ite_eq_right (lt_irrefl 300)]
  have hg0 : ∀ g < 14, gLen g = 301 → nodeGv j g 301 = 0 := by
    intro g hg hl
    unfold nodeGv
    rw [comboVal_eq]
    have h0 : ((comboTerms g).map fun x ↦ x.1 * residualRows.pvShift
        (residualRows.profSAt (pstAt j) j) x.2.1 x.2.2 301).sum = 0 := by
      refine List.sum_eq_zero fun y hy ↦ ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have := (comboTerms_shape g hg x hx).2
      unfold ResidualRows.pvShift
      rw [ite_eq_right (by omega), mul_zero]
    rw [h0]
    unfold roundShift
    norm_num
  have hp : ((prodTerms 2).map fun t ↦ zConv 301 302 (nodeXv ℛ j a 2 t.1) (nodeGv j t.2) 601).sum =
      0 := by
    have e2 : prodTerms 2 = [(11, 0), (12, 5), (1, 10), (4, 11), (10, 12), (13, 13)] := rfl
    rw [e2, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, List.sum_cons, List.sum_nil, hz, hz, hz, hz, hz, hz]
    rw [hg0 0 (by norm_num) rfl, hg0 5 (by norm_num) rfl, hx0 1 rfl, hx0 4 rfl,
      hg0 12 (by norm_num) rfl, hx0 13 rfl]
    simp only [mul_zero, zero_mul, add_zero]
  have ho : ((onlyTerms 2).map fun p ↦ if onlyOff 2 ≤ 601 ∧ 601 - onlyOff 2 < fLen p then
      nodeFv ℛ j a p (601 - onlyOff 2) else 0).sum = 0 := by
    simp only [show onlyTerms 2 = [8, 9] from rfl, show onlyOff 2 = 150 from rfl,
      show fLen 8 = 301 from rfl, show fLen 9 = 301 from rfl, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    norm_num
  rw [hp, ho]; ring

/-- **The decoded row of a checked node is the rounding of the integer residual row.** -/
theorem nodeXi_eq_xiVal {k : ℕ} (hk : k < 3) {t : ℕ} (ht : t < rLen k) :
    nodeXi (stAt ℛ j) (pstAt j) j a k t = xiVal (nodeT ℛ j a k) t := by
  have hO : residualRows.OParamSpec := ⟨rfl, rfl, rfl⟩
  have hX : residualRows.XParamSpec := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hr, hs⟩ := resRow_node ℛ hc ha k
  have hg := nodeCheck_field ℛ hc ha
  unfold ResidualRows.fieldGuards at hg
  rw [Bool.and_eq_true] at hg
  have hk' := List.all_eq_true.mp hg.2 k (List.mem_range.mpr hk)
  have h := resXiOf_spec residualRows residualRows_rParamSpec hO hX hr hs (nodeT_602 ℛ k)
    (fun q hq ↦ abs_nodeT_sub_le ℛ hc ha k hq)
    (fun h2 ↦ by subst h2; exact nodeT_601 ℛ) hk'
  have e := (h.2 t ht).1
  unfold nodeXi
  change
      (slot 168 t (residualRows.resXiOf (residualRows.resRow (stAt ℛ j) (pstAt j) a j k) k) : ℤ) -
    2 ^ 54 = _
  rw [show (168 : ℕ) = residualRows.Wp from rfl, e, show residualRows.cr = 2 ^ 54 from rfl]
  push_cast
  ring

end Node

end NavierStokes.Nonuniqueness.Shifted
