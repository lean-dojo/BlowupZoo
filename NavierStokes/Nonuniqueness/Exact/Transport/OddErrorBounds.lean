/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.NovemberOddBridge
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionTables
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The two sizes in the error of the bridge of the odd class

## Motivation

The error `oddPartError` of the bridge of the odd class (`Exact/Transport/OddBridge.lean`) has
two sizes that the bridge leaves open: the bounds `Tang` of the seven angular parts, and the
weighted sum `dataCoeffSum` of the stored data. From which finite facts do they follow?

## The idea

An angular part of the column `l` is a sum of the conversion coefficients of `l` against
cosines or sines with weights up to `2L`, or one mode of the swirl. So the seven parts are
bounded by `S`, `2L S`, `2L S`, `(2L)² S`, `1`, `2L`, `2L`, where `S` bounds the sum of the
absolute conversion coefficients of a column (`oddTang`). The weighted sum of the data is the
sum that level 8's `coeffSumCheck` tests on the stored rows, over the grid.

## Main results

* `oddTang`, `abs_oddAngularPart_le` (all `L`, all columns, every `θ`): the bounds of the seven
  angular parts from a bound of the sum of the absolute conversion coefficients.
* `sum_abs_mul_betaWeight_le` (all arrays and rows): a weighted sum of an array whose entries are
  bounded by signed slots over a scale is at most `rowsWeightedSum` over the scale.
* `November.eigenKernel_dataCoeffSum_le` (one example, the November program): the weighted sums
  of the data of `eigenKernel` from a passed `coeffSumCheck` on the stored rows.

## Relations

`oddAngularPart`, `LaurentKernel.dataCoeffSum`, `oddPartError` (`Exact/Transport/OddBridge.lean`),
`eigenKernel_dataArray`, `EigenRowsFit` (`Exact/Transport/NovemberOddBridge.lean`),
`rowsWeightedSum`, `coeffSumCheck` (`Profile/FiniteRank/InteractionTables.lean`), SymLean's
`slotAbs`, `cast_slotAbs`, PDEAtlas' `abs_trigMode_le_one` and `divSinModes_oddSwirl_eq`
(`ExactCert/EigenResidual/OddForms.lean`) are used as they are. `sum_abs_mul_betaWeight_le` is
the general form of the private lemma behind level 8's `fieldCoeffSum_le_of_check`, with the
bound of an entry as a hypothesis.

## What stays open

No bound `S` of the sums of the conversion coefficients of 150 odd modes is proved here (level 8
has the sum `1` for degrees below 50 only), and this module does not run `coeffSumCheck` on the
stored rows of the eigenfunction. `ExactCert/ForcingGram/` has both
(`November.sum_abs_angularConversion_le_one`, `EigenParts.lean`; `November.eigen_coeffSumCheck`,
`EigenSizes.lean`), and with them `oddPartError` is at most `10⁻⁹`
(`November.oddPartError_forcing_le`, `EigenParts.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open NavierStokes.SpectralProfile.Eigenpair (angularConversion)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (divSinModes_oddSwirl_eq)

/-! ### The angular parts -/

/-- The bounds of the seven angular parts of an odd field with `L` columns, from a bound `S` of
the sum of the absolute conversion coefficients of a column. -/
def oddTang (L : ℕ) (S : ℝ) (κ : ℕ) : ℝ :=
  match κ with
  | 0 => S
  | 1 => 2 * L * S
  | 2 => 2 * L * S
  | 3 => (2 * L) ^ 2 * S
  | 4 => 1
  | _ => 2 * L

/-- **The angular parts of the odd class are bounded** at every `θ`: if the absolute conversion
coefficients of the column `l` sum to at most `S`, the angular part of kind `κ < 7` of `l` is at
most `oddTang L S κ` in absolute value. -/
theorem abs_oddAngularPart_le {L : ℕ} (l : Fin L) (θ : ℝ) {S : ℝ}
    (hS : ∑ j : Fin L, |(angularConversion L l j : ℝ)| ≤ S) {κ : ℕ} (hκ : κ < 7) :
    |oddAngularPart L κ (trigModes θ) l| ≤ oddTang L S κ := by
  have key : ∀ (g : Fin L → ℝ) (G : ℝ), 0 ≤ G → (∀ j, |g j| ≤ G) →
      |∑ j : Fin L, (angularConversion L l j : ℝ) * g j| ≤ G * S := by
    intro g G hG hg
    calc |∑ j : Fin L, (angularConversion L l j : ℝ) * g j|
        ≤ ∑ j : Fin L, |(angularConversion L l j : ℝ) * g j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin L, |(angularConversion L l j : ℝ)| * G := by
          refine sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hg j) (abs_nonneg _)
      _ = (∑ j : Fin L, |(angularConversion L l j : ℝ)|) * G := (sum_mul _ _ _).symm
      _ ≤ S * G := mul_le_mul_of_nonneg_right hS hG
      _ = G * S := mul_comm _ _
  have hodd : ∀ j : Fin L, (((2 * (j : ℕ) + 1 : ℕ) : ℝ)) ≤ 2 * L := by
    intro j
    have := j.isLt
    exact_mod_cast (by omega : 2 * (j : ℕ) + 1 ≤ 2 * L)
  have hodd' : ∀ j : Fin L, 2 * (j : ℝ) + 1 ≤ 2 * L := by
    intro j
    have := j.isLt
    exact_mod_cast (by omega : 2 * (j : ℕ) + 1 ≤ 2 * L)
  have hL : (0 : ℝ) ≤ 2 * L := by positivity
  interval_cases κ
  · have h := key (fun j ↦ trigModes θ 0 (2 * j + 1)) 1 zero_le_one
      (fun j ↦ abs_trigMode_le_one 0 _)
    rw [one_mul] at h
    exact h
  · refine key (fun j ↦ derivModes (trigModes θ) 0 (2 * j + 1)) (2 * L) hL fun j ↦ ?_
    change |derivModes (trigModes θ) 0 (2 * (j : ℕ) + 1)| ≤ 2 * (L : ℝ)
    rw [derivModes_zero, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    calc _ ≤ (2 * (L : ℝ)) * 1 :=
          mul_le_mul (hodd j) (abs_trigMode_le_one 1 _) (abs_nonneg _) hL
      _ = 2 * L := mul_one _
  · refine key (fun j ↦ (2 * (j : ℝ) + 1) * trigModes θ 1 (2 * j + 1)) (2 * L) hL fun j ↦ ?_
    change |(2 * (j : ℝ) + 1) * trigModes θ 1 (2 * (j : ℕ) + 1)| ≤ 2 * (L : ℝ)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (j : ℝ) + 1)]
    calc _ ≤ (2 * (L : ℝ)) * 1 :=
          mul_le_mul (hodd' j) (abs_trigMode_le_one 1 _) (abs_nonneg _) hL
      _ = 2 * L := mul_one _
  · refine key (fun j ↦ (2 * (j : ℝ) + 1) * derivModes (trigModes θ) 1 (2 * j + 1))
      ((2 * L) ^ 2) (by positivity) fun j ↦ ?_
    change |(2 * (j : ℝ) + 1) * derivModes (trigModes θ) 1 (2 * (j : ℕ) + 1)| ≤
      (2 * (L : ℝ)) ^ 2
    rw [derivModes_one, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (j : ℝ) + 1),
      abs_of_nonneg (Nat.cast_nonneg _)]
    calc _ ≤ (2 * (L : ℝ)) * ((2 * L) * 1) :=
          mul_le_mul (hodd' j)
            (mul_le_mul (hodd j) (abs_trigMode_le_one 0 _) (abs_nonneg _) hL)
            (by positivity) hL
      _ = (2 * (L : ℝ)) ^ 2 := by ring
  · exact abs_trigMode_le_one 1 _
  · change |derivModes (trigModes θ) 1 (2 * (l : ℕ) + 2)| ≤ 2 * (L : ℝ)
    rw [derivModes_one, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 : (((2 * (l : ℕ) + 2 : ℕ) : ℝ)) ≤ 2 * L := by
      have := l.isLt
      exact_mod_cast (by omega : 2 * (l : ℕ) + 2 ≤ 2 * L)
    calc _ ≤ (2 * (L : ℝ)) * 1 :=
          mul_le_mul h1 (abs_trigMode_le_one 0 _) (abs_nonneg _) hL
      _ = 2 * L := mul_one _
  · change |divSinModes (trigModes θ) 1 (2 * (l : ℕ) + 2)| ≤ 2 * (L : ℝ)
    rw [divSinModes_oddSwirl_eq l]
    calc |∑ t ∈ range L, (if t ≤ (l : ℕ) then (2 : ℝ) else 0) * trigModes θ 0 (2 * t + 1)|
        ≤ ∑ t ∈ range L,
          |(if t ≤ (l : ℕ) then (2 : ℝ) else 0) * trigModes θ 0 (2 * t + 1)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ range L, (2 : ℝ) := by
          refine sum_le_sum fun t _ ↦ ?_
          rw [abs_mul]
          have h1 : |(if t ≤ (l : ℕ) then (2 : ℝ) else 0)| ≤ 2 := by
            split_ifs <;> norm_num
          calc _ ≤ (2 : ℝ) * 1 :=
                mul_le_mul h1 (abs_trigMode_le_one 0 _) (abs_nonneg _) (by norm_num)
            _ = 2 := mul_one _
      _ = 2 * L := by
          rw [sum_const, card_range, nsmul_eq_mul]
          ring

end NavierStokes.Nonuniqueness.FiniteRank.Laurent

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics Finset

/-! ### Weighted sums of an array against stored rows -/

/-- **A weighted sum of an array from the weighted sum of stored rows.** If every entry of an
array is bounded by the absolute value of a signed slot of the rows over a positive scale `s`,
the sum of the absolute entries with the weights of the `β` kind is at most `rowsWeightedSum`
over `s`. For all arrays and rows; level 8's `fieldCoeffSum_le_of_check` has it for the three
arrays of an even field. -/
theorem sum_abs_mul_betaWeight_le {n L w₁ : ℕ} (c : Fin n → Fin L → ℝ) (rows : ℕ → ℕ) {s : ℝ}
    (hs : 0 < s) (hc : ∀ m l, |c m l| ≤ |(signedSlot w₁ l (rows m) : ℝ)| / s) (βk : Bool) :
    ∑ l : Fin L, ∑ m : Fin n, |c m l| * betaWeight βk m ≤
      (rowsWeightedSum n L w₁ rows : ℝ) / s := by
  rw [rowsWeightedSum, natSum_eq_sum, ← Fin.sum_univ_eq_sum_range, sum_comm]
  push_cast
  rw [sum_div]
  refine sum_le_sum fun m _ ↦ ?_
  rw [natSum_eq_sum, ← Fin.sum_univ_eq_sum_range, Nat.mul_eq]
  push_cast
  rw [mul_sum, sum_div]
  refine sum_le_sum fun l _ ↦ ?_
  have hw : betaWeight βk m ≤ 2 * (m : ℝ) + 2 := by
    cases βk
    · simp only [betaWeight, Bool.cond_false]
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · simp [betaWeight]
  have habs : |c m l| ≤ (slotAbs w₁ l (rows m) : ℝ) / s := by
    have h1 : ((slotAbs w₁ l (rows m) : ℕ) : ℝ) = |(signedSlot w₁ l (rows m) : ℝ)| := by
      have := cast_slotAbs w₁ l (rows m)
      rw [← Int.cast_abs, ← this]
      rfl
    rw [h1]
    exact hc m l
  calc |c m l| * betaWeight βk m ≤ (slotAbs w₁ l (rows m) : ℝ) / s * (2 * (m : ℝ) + 2) :=
        mul_le_mul habs hw (by
          cases βk
          · simp only [betaWeight, Bool.cond_false, zero_le_one]
          · simp only [betaWeight, Bool.cond_true]
            positivity) (by positivity)
    _ = (2 * (m : ℝ) + 2) * (slotAbs w₁ l (rows m) : ℝ) / s := by ring

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.Nonuniqueness.Exact.November

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.FiniteRank.Laurent
open NavierStokes.Nonuniqueness.FiniteRank.Laurent.LaurentKernel
open NavierStokes.Nonuniqueness.Exact.EigenResidual

variable (lamLit : ℕ → ℕ) (momentLit : ℕ)

local notation "Kv" => eigenKernel lamLit momentLit

/-- **The weighted sums of the data of `eigenKernel`** on the grid `2⁻¹⁵⁰` are at most
`C / 2¹²⁰`, when the stored rows `eigenRad`, `eigenPol`, `eigenSw` pass level 8's
`coeffSumCheck` with the bound `C` and their numerators are at most `2¹¹²`. -/
theorem eigenKernel_dataCoeffSum_le (h : EigenRowsFit 112) {C : ℕ}
    (hC : coeffSumCheck 300 150 224 C eigenRad eigenPol eigenSw = true) {arr : ℕ}
    (harr : arr < 3) (βk : Bool) :
    (Kv).dataCoeffSum 0 150 arr βk ≤ (C : ℝ) / 2 ^ 120 := by
  simp only [coeffSumCheck, Bool.and_eq_true, Nat.ble_eq] at hC
  have h120 : (0 : ℝ) < 2 ^ 120 := by positivity
  have hdiv : ∀ x : ℕ, x ≤ C → (x : ℝ) / 2 ^ 120 ≤ (C : ℝ) / 2 ^ 120 := fun x hx ↦
    div_le_div_of_nonneg_right (by exact_mod_cast hx) h120.le
  have hent : ∀ {A : ℕ} (_ : A < 3) {n : ℕ} (m : Fin n) (_ : (m : ℕ) < 301) (l : Fin 150),
      |(Kv).dataArray 0 150 A n m l| ≤
        |(signedSlot 224 l (eigenRow A m) : ℝ)| / 2 ^ 120 := by
    intro A hA n m hm l
    rw [eigenKernel_dataArray lamLit momentLit h hA m hm l, abs_div]
    exact le_of_eq (by rw [abs_of_pos h120])
  have hM : (Kv).M < 301 := by
    change 300 < 301
    norm_num
  interval_cases arr
  · change ∑ l : Fin (Kv).L, ∑ m : Fin (Kv).M,
      |(Kv).dataArray 0 150 0 (Kv).M m l| * betaWeight βk m ≤ (C : ℝ) / 2 ^ 120
    have hc : ∀ (m : Fin (Kv).M) (l : Fin (Kv).L), |(Kv).dataArray 0 150 0 (Kv).M m l| ≤
        |(signedSlot 224 l (eigenRad m) : ℝ)| / 2 ^ 120 := by
      intro m l
      have h0 := hent (A := 0) (by norm_num) m (lt_trans m.isLt hM) l
      rw [eigenRow_zero] at h0
      exact h0
    exact (sum_abs_mul_betaWeight_le ((Kv).dataArray 0 150 0 (Kv).M) eigenRad h120 hc
      βk).trans (hdiv _ hC.1.1)
  · change ∑ l : Fin (Kv).L, ∑ m : Fin ((Kv).M + 1),
      |(Kv).dataArray 0 150 1 ((Kv).M + 1) m l| * betaWeight βk m ≤ (C : ℝ) / 2 ^ 120
    have hc : ∀ (m : Fin ((Kv).M + 1)) (l : Fin (Kv).L),
        |(Kv).dataArray 0 150 1 ((Kv).M + 1) m l| ≤
          |(signedSlot 224 l (eigenPol m) : ℝ)| / 2 ^ 120 := by
      intro m l
      have h0 := hent (A := 1) (by norm_num) m m.isLt l
      rw [eigenRow_one] at h0
      exact h0
    exact (sum_abs_mul_betaWeight_le ((Kv).dataArray 0 150 1 ((Kv).M + 1)) eigenPol h120 hc
      βk).trans (hdiv _ hC.1.2)
  · change ∑ l : Fin (Kv).L, ∑ m : Fin (Kv).M,
      |(Kv).dataArray 0 150 2 (Kv).M m l| * betaWeight βk m ≤ (C : ℝ) / 2 ^ 120
    have hc : ∀ (m : Fin (Kv).M) (l : Fin (Kv).L), |(Kv).dataArray 0 150 2 (Kv).M m l| ≤
        |(signedSlot 224 l (eigenSw m) : ℝ)| / 2 ^ 120 := by
      intro m l
      have h0 := hent (A := 2) (by norm_num) m (lt_trans m.isLt hM) l
      rw [eigenRow_two] at h0
      exact h0
    exact (sum_abs_mul_betaWeight_le ((Kv).dataArray 0 150 2 (Kv).M) eigenSw h120 hc
      βk).trans (hdiv _ hC.2)

end NavierStokes.Nonuniqueness.Exact.November
