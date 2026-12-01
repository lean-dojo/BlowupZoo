/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.EnergyFrozen
public import NavierStokes.Nonuniqueness.Eigenvalue.Amplification
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyKernel

/-!
# The energy enclosure of the frozen fields of a family

For a `Shifted.TableFamily 𝒟` and data rows `T` of the family, the argument of
`NavierStokes.Nonuniqueness.Determinant.EnergyStoredEnclosure` for the energy kernel
`energyKernel T`: the row distances of the fields are at most `storedXiErr` (`xiErr_fieldN_le`, from
the bound `2^44` of the data), so a passing check at every node `j < 305` puts the energy node sums
of two fields within `storedNodeErr R (shardTol scale)` of the value of the totals of the stored
sums (`nodeSum_close`), and entries that pass `energyEntryOk` enclose the energy Gram values of the
frozen fields with any weights `σ` between the bounds of the check
(**`frozenEnergy_enclosure_of`**).

The fields of the two shifted families are stored at a quarter of their size, so their weights are
`4 κ_j`, four times the dual weights `κ_j = μ_j^(-1/2)`, within `[1 / weightHi j, 1 / weightLo j]`
(`weight_mem`). With the budgets of the route (square sums at most `2^344`, rounding scales summing
to at most `2^372`), the energy Gram values of the frozen fields with these weights are within
`7264` of the stored centers (**`frozenEnergy_enclosure_of_totals`**), the totals of the stored sums
read from one packed number (`gradTotal_eq_of`, `massTotal_eq_of`).
-/

@[expose] public section

open CAS.Continuum.RationalInterval (piLower piUpper)

namespace NavierStokes.Nonuniqueness.Shifted

open PDE.Analysis CAS.Numerics Finset FiniteRank
open Determinant

set_option linter.missingDocs true

variable {𝒟 : TableFamily} {T : ℕ → ℕ → ℕ}

/-! ### The row distances of the fields -/

/-- The coefficients of every source of the fields are at most `2^7` in absolute value. -/
theorem abs_srcCoeff_fieldN_le (hT : IsDataTable 𝒟 T) {a : ℕ} (ha : a < 25) {src : ℕ}
    (hs : src < 3) (l : Fin 150) {m : ℕ} (hm : m < srcRows 300 src) :
    |srcCoeff (𝒟.fieldN a) src l m| ≤ 2 ^ 7 := by
  have h := (hT.signedSlot_eq hs hm (k := 150 * a + l) (by have := l.isLt; omega)).2
  rw [show (150 * a + l) / 150 = a by omega, show (150 * a + l) % 150 = l by omega] at h
  have h' : |(dataInt 𝒟 a src l m : ℝ)| ≤ 2 ^ 44 := by
    have : ((dataInt 𝒟 a src l m).natAbs : ℝ) ≤ 2 ^ 44 := by exact_mod_cast h
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  rw [dataInt_eq 𝒟 ha hs l m, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 37)] at h'
  have hp : (0 : ℝ) < 2 ^ 37 := by positivity
  nlinarith

/-- `∑_{m<n} (2m + 2) = n (n + 1)`. -/
private theorem sum_two_mul_add_two (n : ℕ) :
    ∑ m ∈ range n, (2 * (m : ℝ) + 2) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The stage bounds of the fields. -/
theorem stageBound_fieldN_le (hT : IsDataTable 𝒟 T) {a : ℕ} (ha : a < 25) {v : ℕ} (hv : v < 9)
    (l : Fin 150) : stageBound (𝒟.fieldN a) v l ≤ 2 ^ 7 * (302 * 303) := by
  unfold stageBound
  have hn : srcRows 300 (v / 3) ≤ 302 := by unfold srcRows; split_ifs <;> omega
  calc ∑ m ∈ range (srcRows 300 (v / 3)), |srcCoeff (𝒟.fieldN a) (v / 3) l m| * (2 * m + 2)
      ≤ ∑ m ∈ range (srcRows 300 (v / 3)), 2 ^ 7 * (2 * (m : ℝ) + 2) :=
        sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right
          (abs_srcCoeff_fieldN_le hT ha (by omega) l (mem_range.mp hm)) (by positivity)
    _ = 2 ^ 7 * (srcRows 300 (v / 3) * (srcRows 300 (v / 3) + 1)) := by
        rw [← mul_sum, sum_two_mul_add_two]
    _ ≤ 2 ^ 7 * (302 * 303) := by
        have : (srcRows 300 (v / 3) : ℝ) ≤ 302 := by exact_mod_cast hn
        have h0 : (0 : ℝ) ≤ srcRows 300 (v / 3) := Nat.cast_nonneg _
        gcongr
        linarith

/-- The row distances of the fields are at most `storedXiErr`. -/
theorem xiErr_fieldN_le (hT : IsDataTable 𝒟 T) {a : ℕ} (ha : a < 25) {comp : ℕ} (hc : comp < 12) :
    xiErr (𝒟.fieldN a) comp storedEnergyKernel.q 64 ≤ storedXiErr := by
  have hq : storedEnergyKernel.q = 4 * 150 + 1 := rfl
  set w : ℝ := (302 + 601 / 2 ^ 64) / 2 ^ 62 + 601 / 2 ^ 64
  have hw : 0 ≤ w := by positivity
  have hterm : ∀ x ∈ energyTerms comp, ∑ l : Fin 150, stageBound (𝒟.fieldN a) x.1 l *
      ((famNorm 150 storedEnergyKernel.q x.2 l + storedEnergyKernel.q / 2 ^ 64) / 2 ^ 62 +
        storedEnergyKernel.q / 2 ^ 64) ≤ 150 * (2 ^ 7 * (302 * 303) * w) := fun x hx ↦ by
    have hx' := energyTerms_lt comp x hx
    calc _ ≤ ∑ _l : Fin 150, 2 ^ 7 * (302 * 303) * w := sum_le_sum fun l _ ↦ by
          have h1 := stageBound_fieldN_le hT ha hx'.1 l
          have h2 := famNorm_energyRows_le hx'.2 l
          rw [hq] at *
          have h0 := EnergyKernel.stageBound_nonneg (𝒟.fieldN a) x.1 l
          have hf : (famNorm 150 (4 * 150 + 1) x.2 l + ((4 * 150 + 1 : ℕ) : ℝ) / 2 ^ 64) / 2 ^ 62 +
              ((4 * 150 + 1 : ℕ) : ℝ) / 2 ^ 64 ≤ w := by
            simp only [w]; push_cast; gcongr
          have hf0 : 0 ≤ (famNorm 150 (4 * 150 + 1) x.2 l + ((4 * 150 + 1 : ℕ) : ℝ) / 2 ^ 64) /
              2 ^ 62 + ((4 * 150 + 1 : ℕ) : ℝ) / 2 ^ 64 := by
            have : 0 ≤ famNorm 150 (4 * 150 + 1) x.2 l := sum_nonneg fun _ _ ↦ abs_nonneg _
            positivity
          exact mul_le_mul h1 hf hf0 (by positivity)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hlen : (energyTerms comp).length ≤ 2 := by
    interval_cases comp <;> simp [energyTerms]
  unfold xiErr
  have hX : 0 ≤ 150 * (2 ^ 7 * (302 * 303) * w) := by positivity
  calc ((energyTerms comp).map _).sum
      ≤ ((energyTerms comp).map _).length • (150 * (2 ^ 7 * (302 * 303) * w)) :=
        List.sum_le_length_nsmul _ _ fun y hy ↦ by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact hterm x hx
    _ ≤ 2 • (150 * (2 ^ 7 * (302 * 303) * w)) := by
        rw [List.length_map]
        exact nsmul_le_nsmul_left hX hlen
    _ = storedXiErr := by simp only [storedXiErr, w, nsmul_eq_mul]; push_cast; ring

/-! ### The frozen fields -/

/-- The energy node sums of the frozen fields, `-(4π)^(-1/2)` times the fields. -/
theorem frozen_energyNodeSums (𝒟 : TableFamily) (a b : Fin 25) :
    4 * Real.pi * frozenCandidate.scale ^ 3 *
      ((𝒟.frozenField a).gradientNodeSum (𝒟.frozenField b) 304 301 +
        (Frozen.energyWeight : ℝ) * (𝒟.frozenField a).massNodeSum (𝒟.frozenField b) 304 301) =
    22 ^ 3 * ((𝒟.fieldN a).gradientNodeSum (𝒟.fieldN b) 304 301 +
        (Frozen.energyWeight : ℝ) * (𝒟.fieldN a).massNodeSum (𝒟.fieldN b) 304 301) := by
  have hss : (𝒟.field b).scale = (𝒟.field a).scale := by rw [𝒟.field_scale, 𝒟.field_scale]
  unfold TableFamily.frozenField
  rw [OddCoefficients.gradientNodeSum_smul _ _ _ _ hss (by norm_num) (by norm_num),
    OddCoefficients.massNodeSum_smul _ _ _ _ (by norm_num) (by norm_num), frozenCandidate_scale,
    𝒟.fieldN_eq a.isLt, 𝒟.fieldN_eq b.isLt, Fin.eta, Fin.eta]
  have he : (-Ball.eigenvectorNormalization) * -Ball.eigenvectorNormalization =
      1 / (4 * Real.pi) := by
    rw [neg_mul_neg, ← sq, Ball.eigenvectorNormalization_sq, one_div]
  rw [he]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-! ### The node sums from checked nodes -/

section Shards

variable {rad scale lit : ℕ → ℕ} (hcheck : ∀ j < 305, ∀ g < 4,
  (energyKernel T).groupCheck (energyGroup g) j (rad j) (scale j)
    (energyStoredGroup (lit j) g) = true)
include hcheck

/-- The kernel value of one group at a checked node is within `2^(scale j)` of the stored value. -/
private theorem groupRow_close {g : ℕ} (hg : g < 4) {a b : ℕ} (hab : a ≤ b) (hb : b < 25)
    {j : ℕ} (hj : j < 305) :
    |((energyKernel T).groupRow (energyGroup g) a b j : ℝ) -
      (signedSlot 48 (4 * pairIndex a b + g) (lit j) * ((2 ^ scale j : ℕ) : ℤ) : ℤ)| ≤
      ((2 ^ scale j : ℕ) : ℝ) := by
  have h := EnergyKernel.groupRow_close_of_check (hcheck j hj g hg) hab hb
  rw [show (energyKernel T).pairs = storedEnergyKernel.pairs from rfl,
    getD_energyStoredGroup _ _ hab hb] at h
  push_cast
  exact h

/-- The kernel sums over the nodes of a pair are within `shardTol scale` of the totals of the
stored values. -/
theorem kernelSums_close {a b : ℕ} (hab : a ≤ b) (hb : b < 25) :
    |((∑ j ∈ range 305, ((energyKernel T).nodeWeight j * (energyKernel T).gradRow a b j : ℤ) :
        ℤ) : ℝ) - gradTotal scale lit a b| ≤ shardTol scale ∧
      |((∑ j ∈ range 305, ((energyKernel T).nodeWeight j * (energyKernel T).massRow a b j : ℤ) :
        ℤ) : ℝ) - massTotal scale lit a b| ≤ shardTol scale := by
  have hT : (shardTol scale : ℝ) = ∑ j ∈ range 305, 3 * (2 : ℝ) ^ scale j := by
    rw [shardTol, scaleSum, list_sum_range]; push_cast; rw [mul_sum]
  have hS : (scaleSum scale : ℝ) = ∑ j ∈ range 305, (2 : ℝ) ^ scale j := by
    rw [scaleSum, list_sum_range]; push_cast; rfl
  simp only [EnergyKernel.nodeWeight_mul_gradRow, EnergyKernel.nodeWeight_mul_massRow]
  unfold gradTotal massTotal groupTotal
  simp only [list_sum_range]
  push_cast
  constructor
  · rw [hT, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
    have hj' := mem_range.mp hj
    have h1 := groupRow_close hcheck (g := 1) (by norm_num) hab hb hj'
    have h2 := groupRow_close hcheck (g := 2) (by norm_num) hab hb hj'
    have h3 := groupRow_close hcheck (g := 3) (by norm_num) hab hb hj'
    push_cast at h1 h2 h3
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · have hm : (scaleSum scale : ℝ) ≤ shardTol scale := by
      rw [shardTol]; push_cast; have := (scaleSum scale).cast_nonneg (α := ℝ); linarith
    refine le_trans ?_ hm
    rw [hS, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
    have h0 := groupRow_close hcheck (g := 0) (by norm_num) hab hb (mem_range.mp hj)
    push_cast at h0
    exact h0

set_option exponentiation.threshold 1000 in
/-- **The energy node sums of the fields** are within `storedNodeErr R (shardTol scale)` of the
value of the totals of the stored sums. -/
theorem nodeSum_close (hT : IsDataTable 𝒟 T) {R : ℝ} (hrad : ∀ j < 305, (rad j : ℝ) ≤ R)
    {a b : ℕ} (hab : a ≤ b) (hb : b < 25) :
    |(𝒟.fieldN a).gradientNodeSum (𝒟.fieldN b) 304 301 +
        (Frozen.energyWeight : ℝ) * (𝒟.fieldN a).massNodeSum (𝒟.fieldN b) 304 301 -
      storedNodeValue (gradTotal scale lit a b) (massTotal scale lit a b)| ≤
      storedNodeErr R (shardTol scale) := by
  have hs : (𝒟.fieldN a).scale = 22 := 𝒟.field_scale _
  have hss : (𝒟.fieldN b).scale = (𝒟.fieldN a).scale := by rw [hs]; exact 𝒟.field_scale _
  have hc : (0 : ℝ) ≤ Frozen.energyWeight := by norm_num [Frozen.energyWeight]
  have hR : ∀ j ≤ (energyKernel T).N, ∀ a' < (energyKernel T).F, ∀ comp < 12,
      (energySign comp * (energyKernel T).selfGram a' comp j : ℝ) ≤ R :=
    fun j hj a' ha' comp hcomp ↦ by
      have hj' : j < 305 := by change j ≤ 304 at hj; omega
      obtain ⟨g, hg, hmem⟩ := EnergyKernel.exists_energyGroup hcomp
      have := EnergyKernel.selfGram_le_of_groupCheck (hcheck j hj' g hg) ha' hmem
      have h' : (energySign comp * (energyKernel T).selfGram a' comp j : ℝ) ≤ (rad j : ℝ) := by
        exact_mod_cast this
      exact h'.trans (hrad j hj')
  have hXE : ∀ a' < (energyKernel T).F, ∀ comp < 12,
      xiErr (𝒟.fieldN a') comp (energyKernel T).q 64 ≤ storedXiErr :=
    fun a' ha' comp hcomp ↦ xiErr_fieldN_le hT ha' hcomp
  have key := EnergyKernel.abs_energyNodeSum_sub_le (energyKernel_sound hT)
    (show a < 25 by omega) hb hss (by rw [hs]; norm_num) (P' := 301) (by norm_num) (by norm_num)
    hc hR hXE
  rw [hs, show (energyKernel T).N = 304 from rfl,
    show (energyKernel T).q = 601 from rfl] at key
  obtain ⟨hG, hM⟩ := kernelSums_close hcheck hab hb
  push_cast at key hG hM
  set KG : ℝ := ∑ j ∈ range 305, ((energyKernel T).nodeWeight j : ℝ) *
    ((energyKernel T).gradRow a b j : ℝ)
  set KM : ℝ := ∑ j ∈ range 305, ((energyKernel T).nodeWeight j : ℝ) *
    ((energyKernel T).massRow a b j : ℝ)
  set S : ℝ := (shardTol scale : ℝ)
  have h2 : |storedNodeValue KG KM - storedNodeValue (gradTotal scale lit a b)
      (massTotal scale lit a b)| ≤ Real.pi / (4 * 304) * (1 / (4 * 22 ^ 2) +
        (Frozen.energyWeight : ℝ)) * S / 2 ^ 390 := by
    unfold storedNodeValue
    rw [show ∀ x y z w : ℝ, Real.pi / (4 * 304) * (x / (4 * 22 ^ 2 * 2 ^ 390) +
        (Frozen.energyWeight : ℝ) * y / 2 ^ 390) - Real.pi / (4 * 304) *
        (z / (4 * 22 ^ 2 * 2 ^ 390) + (Frozen.energyWeight : ℝ) * w / 2 ^ 390) =
        Real.pi / (4 * 304) / 2 ^ 390 * ((x - z) / (4 * 22 ^ 2) +
          (Frozen.energyWeight : ℝ) * (y - w)) from fun x y z w ↦ by ring,
      abs_mul, abs_of_pos (by positivity)]
    have h3 : |(KG - gradTotal scale lit a b) / (4 * 22 ^ 2) +
        (Frozen.energyWeight : ℝ) * (KM - massTotal scale lit a b)| ≤
        S / (4 * 22 ^ 2) + (Frozen.energyWeight : ℝ) * S := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4 * 22 ^ 2)]
        exact div_le_div_of_nonneg_right hG (by norm_num)
      · rw [abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left hM hc
    calc Real.pi / (4 * 304) / 2 ^ 390 * |_| ≤ Real.pi / (4 * 304) / 2 ^ 390 *
          (S / (4 * 22 ^ 2) + (Frozen.energyWeight : ℝ) * S) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  calc _ ≤ |(𝒟.fieldN a).gradientNodeSum (𝒟.fieldN b) 304 301 +
        (Frozen.energyWeight : ℝ) * (𝒟.fieldN a).massNodeSum (𝒟.fieldN b) 304 301 -
          storedNodeValue KG KM| +
        |storedNodeValue KG KM - storedNodeValue (gradTotal scale lit a b)
          (massTotal scale lit a b)| := abs_sub_le _ _ _
    _ ≤ _ := by unfold storedNodeErr storedNodeValue at *; linarith

end Shards

/-! ### The energy enclosure of the frozen fields -/

/-- `storedNodeErr` is monotone in the rounding tolerance. -/
private theorem storedNodeErr_mono {R t S : ℝ} (h : t ≤ S) :
    storedNodeErr R t ≤ storedNodeErr R S := by
  unfold storedNodeErr
  have : 0 ≤ Real.pi / (4 * 304) * (1 / (4 * 22 ^ 2) + (Frozen.energyWeight : ℝ)) := by
    norm_num [Frozen.energyWeight]; positivity
  gcongr

/-- **The energy enclosure.** From checked nodes, weights `σ` between `1 / sHi` and `1 / sLo` and
entries `E a b` that pass the entry check, the energy Gram values of the frozen fields with the
weights `σ` are within `ε + σmax² 22³ storedNodeErr R TOL` of `E a b`. -/
theorem frozenEnergy_enclosure_of (hT : IsDataTable 𝒟 T) {rad scale lit : ℕ → ℕ}
    (hcheck : ∀ j < 305, ∀ g < 4, (energyKernel T).groupCheck (energyGroup g) j (rad j)
      (scale j) (energyStoredGroup (lit j) g) = true) {R : ℝ} (hrad : ∀ j < 305, (rad j : ℝ) ≤ R)
    {σ : Fin 25 → ℝ} {sLo sHi : ℕ → ℚ} (hpos : ∀ a < 25, 0 < sLo a ∧ 0 < sHi a)
    (hσ : ∀ a : Fin 25, 1 / (sHi a : ℝ) ≤ σ a ∧ σ a ≤ 1 / (sLo a : ℝ))
    {ε σmax : ℚ} {TOL : ℝ} (hσmax : ∀ a < 25, 1 / sLo a ≤ σmax)
    (htol : (shardTol scale : ℝ) ≤ TOL) {E : ℕ → ℕ → ℚ} (hsymm : ∀ a b, E a b = E b a)
    (hE : ∀ a < 25, ∀ b < 25, a ≤ b → energyEntryOk sLo sHi ε
      (energyKernelValue (gradTotal scale lit a b) (massTotal scale lit a b)) (E a b) a b)
    (a b : Fin 25) :
    |σ a * σ b * (4 * Real.pi * frozenCandidate.scale ^ 3 *
          ((𝒟.frozenField a).gradientNodeSum (𝒟.frozenField b) 304 301 +
            (Frozen.energyWeight : ℝ) * (𝒟.frozenField a).massNodeSum (𝒟.frozenField b) 304 301)) -
        (E a b : ℝ)| ≤ ε + σmax ^ 2 * 22 ^ 3 * storedNodeErr R TOL := by
  wlog hab : (a : ℕ) ≤ b generalizing a b
  · have h := this b a (by omega)
    have hcomm : (𝒟.frozenField b).gradientNodeSum (𝒟.frozenField a) 304 301 +
        (Frozen.energyWeight : ℝ) * (𝒟.frozenField b).massNodeSum (𝒟.frozenField a) 304 301 =
        (𝒟.frozenField a).gradientNodeSum (𝒟.frozenField b) 304 301 +
        (Frozen.energyWeight : ℝ) * (𝒟.frozenField a).massNodeSum (𝒟.frozenField b) 304 301 := by
      rw [OddCoefficients.gradientNodeSum_comm _ _ (by rw [𝒟.frozenField_scale,
        𝒟.frozenField_scale]) (by norm_num) (by norm_num),
        OddCoefficients.massNodeSum_comm _ _ (by norm_num) (by norm_num)]
    rwa [hcomm, mul_comm (σ b), hsymm] at h
  rw [frozen_energyNodeSums]
  obtain ⟨hl, hh⟩ := hE a a.isLt b b.isLt hab
  have hS := nodeSum_close hcheck hT hrad hab b.isLt
  set S := (𝒟.fieldN a).gradientNodeSum (𝒟.fieldN b) 304 301 +
    (Frozen.energyWeight : ℝ) * (𝒟.fieldN a).massNodeSum (𝒟.fieldN b) 304 301
  set K := energyKernelValue (gradTotal scale lit a b) (massTotal scale lit a b)
  have hV := storedNodeValue_eq (gradTotal scale lit a b) (massTotal scale lit a b)
  set V := storedNodeValue (gradTotal scale lit a b) (massTotal scale lit a b)
  obtain ⟨ha1, ha2⟩ := hσ a
  obtain ⟨hb1, hb2⟩ := hσ b
  have hsa : (0 : ℝ) < sLo a := by exact_mod_cast (hpos a a.isLt).1
  have hsb : (0 : ℝ) < sLo b := by exact_mod_cast (hpos b b.isLt).1
  have hha : (0 : ℝ) < sHi a := by exact_mod_cast (hpos a a.isLt).2
  have hhb : (0 : ℝ) < sHi b := by exact_mod_cast (hpos b b.isLt).2
  set σa := σ a
  set σb := σ b
  have hσa0 : 0 ≤ σa := le_trans (by positivity) ha1
  have hσb0 : 0 ≤ σb := le_trans (by positivity) hb1
  have hpl : ((piLower : ℚ) : ℝ) < Real.pi := by
    have := Real.pi_gt_d20; simp only [piLower]; push_cast; norm_num at this ⊢; linarith
  have hph : Real.pi < ((piUpper : ℚ) : ℝ) := by
    have := Real.pi_lt_d20; simp only [piUpper]; push_cast; norm_num at this ⊢; linarith
  have hpl0 : (0 : ℝ) ≤ ((piLower : ℚ) : ℝ) := by simp only [piLower]; norm_num
  have hx1 : (((piLower / (sHi a * sHi b) : ℚ)) : ℝ) ≤ σa * σb * Real.pi := by
    have h1 : (1 / (sHi a : ℝ)) * (1 / sHi b) ≤ σa * σb := mul_le_mul ha1 hb1 (by positivity) hσa0
    have h2 := mul_le_mul h1 hpl.le hpl0 (mul_nonneg hσa0 hσb0)
    push_cast
    calc _ = 1 / (sHi a : ℝ) * (1 / sHi b) * ((piLower : ℚ) : ℝ) := by field_simp
      _ ≤ _ := h2
  have hx2 : σa * σb * Real.pi ≤ (((piUpper / (sLo a * sLo b) : ℚ)) : ℝ) := by
    have h1 : σa * σb ≤ (1 / (sLo a : ℝ)) * (1 / sLo b) := mul_le_mul ha2 hb2 hσb0 (by positivity)
    have h2 := mul_le_mul h1 hph.le Real.pi_pos.le (by positivity)
    push_cast
    calc _ ≤ 1 / (sLo a : ℝ) * (1 / sLo b) * ((piUpper : ℚ) : ℝ) := h2
      _ = _ := by field_simp
  have hl' : |(((piLower / (sHi a * sHi b) : ℚ)) : ℝ) * (K : ℝ) - (E a b : ℝ)| ≤ (ε : ℝ) := by
    exact_mod_cast hl
  have hh' : |(((piUpper / (sLo a * sLo b) : ℚ)) : ℝ) * (K : ℝ) - (E a b : ℝ)| ≤ (ε : ℝ) := by
    exact_mod_cast hh
  have hK := (Eigenvalue.abs_mul_sub_le_max hx1 hx2).trans (max_le hl' hh')
  have hσ2 : σa * σb ≤ (σmax : ℝ) ^ 2 := by
    have h1 : σa ≤ σmax := ha2.trans (by exact_mod_cast hσmax a a.isLt)
    have h2 : σb ≤ σmax := hb2.trans (by exact_mod_cast hσmax b b.isLt)
    rw [sq]; exact mul_le_mul h1 h2 hσb0 (hσa0.trans h1)
  have herr : 0 ≤ storedNodeErr R (shardTol scale) := (abs_nonneg _).trans hS
  have hsplit : σa * σb * (22 ^ 3 * S) - (E a b : ℝ) =
      σa * σb * 22 ^ 3 * (S - V) + (σa * σb * Real.pi * K - E a b) := by
    have : σa * σb * (22 ^ 3 * V) = σa * σb * (Real.pi * K) := by rw [hV]
    linear_combination this
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have h1 : |σa * σb * 22 ^ 3 * (S - V)| ≤ (σmax : ℝ) ^ 2 * 22 ^ 3 * storedNodeErr R TOL := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc σa * σb * 22 ^ 3 * |S - V|
        ≤ (σmax : ℝ) ^ 2 * 22 ^ 3 * storedNodeErr R (shardTol scale) := by
          gcongr
      _ ≤ _ := by gcongr; exact storedNodeErr_mono htol
  linarith

/-! ### The weights of the quarter-size fields -/

/-- A lower bound `ampSLo a / 2^42` of `1 / (4 κ_a)`. -/
def weightLo (a : ℕ) : ℚ := (Eigenvalue.ampSLoRow.getD a 0 : ℚ) / 2 ^ 42

/-- An upper bound `ampSHi a / 2^42` of `1 / (4 κ_a)`. -/
def weightHi (a : ℕ) : ℚ := (Eigenvalue.ampSHiRow.getD a 0 : ℚ) / 2 ^ 42

/-- The bounds are positive and `4 κ_a ≤ 1 / weightLo a ≤ 5.7828`. -/
theorem weight_pos : ∀ a < 25, (0 < weightLo a ∧ 0 < weightHi a) ∧
    1 / weightLo a ≤ 57828 / 10000 := by
  decide +kernel

/-- The weights `4 κ_a` of the fields stored at a quarter of their size lie between the bounds. -/
theorem weight_mem (a : Fin 25) :
    1 / (weightHi a : ℝ) ≤ 4 * Eigenvalue.oddDualWeight a ∧
      4 * Eigenvalue.oddDualWeight a ≤ 1 / (weightLo a : ℝ) := by
  obtain ⟨h1, h2⟩ := Eigenvalue.oddDualWeight_mem a
  have e1 : 1 / (weightHi a : ℝ) = 4 * ((2 : ℝ) ^ 40 / Eigenvalue.ampSHi a) := by
    simp only [weightHi, Eigenvalue.ampSHi]; push_cast; ring
  have e2 : 1 / (weightLo a : ℝ) = 4 * ((2 : ℝ) ^ 40 / Eigenvalue.ampSLo a) := by
    simp only [weightLo, Eigenvalue.ampSLo]; push_cast; ring
  rw [e1, e2]
  constructor <;> linarith

/-! ### The totals from one packed number -/

/-- The total of group `g` of the pair `(a, b)` read from the packed totals `total` of the stored
values and the sum `scaleLit` of their rounding scales. -/
def groupTotalOf (total scaleLit g a b : ℕ) : ℤ :=
  (slot 424 (4 * pairIndex a b + g) total : ℤ) - ((2 ^ 47 * scaleLit : ℕ) : ℤ)

/-- `gradTotal` read from the packed totals. -/
def gradTotalOf (total scaleLit a b : ℕ) : ℤ :=
  groupTotalOf total scaleLit 1 a b + groupTotalOf total scaleLit 2 a b +
    groupTotalOf total scaleLit 3 a b

/-- `massTotal` read from the packed totals. -/
def massTotalOf (total scaleLit a b : ℕ) : ℤ := groupTotalOf total scaleLit 0 a b

section Totals

variable {scale lit : ℕ → ℕ} (hlit : ∀ j < 305, lit j < 2 ^ (48 * 2 ^ 11))
  (hscale : scaleSum scale ≤ 2 ^ 372) {total scaleLit : ℕ} (htotal : total = totalPack scale lit)
  (hscaleLit : scaleLit = scaleSum scale)
include hlit hscale htotal hscaleLit

/-- The group totals from the packed totals. -/
private theorem groupTotal_eq_of {g : ℕ} (hg : g < 4) {a b : ℕ} (hb : b < 25) :
    groupTotal scale lit g a b = groupTotalOf total scaleLit g a b := by
  rw [groupTotal_eq_totalPack hlit hscale hg hb, groupTotalOf, htotal, hscaleLit]
  push_cast
  rfl

/-- The gradient total from the packed totals. -/
theorem gradTotal_eq_of {a b : ℕ} (hb : b < 25) :
    gradTotal scale lit a b = gradTotalOf total scaleLit a b := by
  rw [gradTotal, gradTotalOf, groupTotal_eq_of hlit hscale htotal hscaleLit (by norm_num) hb,
    groupTotal_eq_of hlit hscale htotal hscaleLit (by norm_num) hb,
    groupTotal_eq_of hlit hscale htotal hscaleLit (by norm_num) hb]

/-- The mass total from the packed totals. -/
theorem massTotal_eq_of {a b : ℕ} (hb : b < 25) :
    massTotal scale lit a b = massTotalOf total scaleLit a b := by
  rw [massTotal, massTotalOf, groupTotal_eq_of hlit hscale htotal hscaleLit (by norm_num) hb]

end Totals

/-- The stored center of the pair `(a, b)` at `2^-30`: the signed slot of `56` bits of the pair
`(min a b, max a b)`. -/
def centerNum (center a b : ℕ) : ℤ := signedSlot 56 (pairIndex (min a b) (max a b)) center

/-- The stored center of the pair `(a, b)`. -/
def centerVal (center a b : ℕ) : ℚ := (centerNum center a b : ℚ) / ((2 ^ 30 : ℕ) : ℚ)

/-- The stored centers are symmetric. -/
theorem centerNum_symm (center a b : ℕ) : centerNum center a b = centerNum center b a := by
  unfold centerNum
  rw [min_comm, max_comm]

/-- **The energy enclosure of the frozen fields of a family.** From checked nodes with square sums
at most `2^344` and rounding scales summing to at most `2^372`, the packed totals of their stored
values and stored centers that pass the entry check, the energy Gram values of the frozen fields
with the weights `4 κ_j` are within `7264` of the centers. -/
theorem frozenEnergy_enclosure_of_totals (hT : IsDataTable 𝒟 T) {rad scale lit : ℕ → ℕ}
    (hcheck : ∀ j < 305, ∀ g < 4, (energyKernel T).groupCheck (energyGroup g) j (rad j)
      (scale j) (energyStoredGroup (lit j) g) = true) (hrad : ∀ j < 305, rad j ≤ 2 ^ 344)
    (hscale : scaleSum scale ≤ 2 ^ 372) (hlit : ∀ j < 305, lit j < 2 ^ (48 * 2 ^ 11))
    {total scaleLit center : ℕ} (htotal : total = totalPack scale lit)
    (hscaleLit : scaleLit = scaleSum scale)
    (hE : ∀ a : Fin 25, ∀ b < 25, (a : ℕ) ≤ b → energyEntryOk weightLo weightHi (1 / 1000000)
      (energyKernelValue (gradTotalOf total scaleLit a b) (massTotalOf total scaleLit a b))
      (centerVal center a b) a b)
    (a b : Fin 25) :
    |4 * Eigenvalue.oddDualWeight a * (4 * Eigenvalue.oddDualWeight b) *
        (4 * Real.pi * frozenCandidate.scale ^ 3 *
          ((𝒟.frozenField a).gradientNodeSum (𝒟.frozenField b) 304 301 +
            (Frozen.energyWeight : ℝ) * (𝒟.frozenField a).massNodeSum (𝒟.frozenField b) 304 301)) -
        (centerVal center a b : ℝ)| ≤ 7264 := by
  have htol : shardTol scale ≤ 2 ^ 374 :=
    calc shardTol scale ≤ 3 * 2 ^ 372 := Nat.mul_le_mul_left 3 hscale
      _ ≤ 2 ^ 2 * 2 ^ 372 := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ 374 := by rw [← pow_add]
  have h := frozenEnergy_enclosure_of hT hcheck (R := 2 ^ 344)
    (fun j hj ↦ by exact_mod_cast hrad j hj) (σ := fun j ↦ 4 * Eigenvalue.oddDualWeight j)
    (fun a ha ↦ (weight_pos a ha).1) weight_mem (fun a ha ↦ (weight_pos a ha).2)
    (TOL := 2 ^ 374) (by exact_mod_cast htol) (E := centerVal center)
    (fun a b ↦ by unfold centerVal; rw [centerNum_symm])
    (fun a ha b hb hab ↦ by
      rw [gradTotal_eq_of hlit hscale htotal hscaleLit hb,
        massTotal_eq_of hlit hscale htotal hscaleLit hb]
      exact hE ⟨a, ha⟩ b hb hab) a b
  refine h.trans ?_
  have := storedNodeErr_le
  push_cast
  nlinarith

end NavierStokes.Nonuniqueness.Shifted
