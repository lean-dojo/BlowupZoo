/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.ResidualSplitNodes
public import NavierStokes.Nonuniqueness.Determinant.ResidualSplitBound
public import NavierStokes.Nonuniqueness.Determinant.BetaSinWeights
public import NavierStokes.Nonuniqueness.Determinant.EnergyStoredEnclosure

/-!
# The integer node terms of the residual kernel sums

The stored pairings of a node `i ≤ 1806` are read as signed integers at the scale `2^136`
(`pairWord`). With the trapezoid factors `h_i` (`nodeH`, `nodeHInv`), the stored cosine words
(`nodeCosWord`) and the bounds `Ŝ_n ± g_n` of the sine weights (`sinMid`, `sinGap`), the integer
terms of the Gram and defect sums of a family of fields (`Shifted.nodeV` to `Shifted.nodeEQ`) are
summed by `nodeSum` (`nodeSum_eq_sum`). The split weights are
`τ_i = π h_i / (4 · 1806)`, `C_i = τ_i cos² β_i` and `M_i = -S_{1806-i}` (`splitTau_eq`,
`splitPress_eq`, `splitMix_eq`), the words are close to their values
(`abs_nodeCosWord_sub_le`, `abs_quarterSinWeight_sub_sinMid_le`, and for the squared cosine words
`abs_cos_sq_sub_le`), and rational bounds of the ratios `d_i / τ_i` and `S_{1806-i} / τ_i`
(`defRatioHi`, `defRatioLo`, `sinTauHi`) bound the defects and the mixed weights
(`abs_splitDefect_le_of_ratio`, `abs_splitMix_le_of_ratio`).
-/

@[expose] public section

open CAS.Continuum.RationalInterval (piLower piUpper)

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics PDE.Analysis NavierStokes.SpectralProfile
open CAS.Analysis

/-! ### The stored pairings -/

/-- The pairing stored in slot `s` of the node literal `x`, less the offset `2^166`. -/
def pairWord (s x : ℕ) : ℤ := (slot 168 s x : ℤ) - ((2 ^ 166 : ℕ) : ℤ)

/-! ### Integer node terms -/

/-- Twice the trapezoid factor of the node `i`: `1` at the ends, `2` inside. -/
def nodeH (i : ℕ) : ℤ := trapezoidDouble 1806 i

/-- The stored cosine word of `β_i = iπ/3612`, within `1` of `2^62 cos β_i`. -/
def nodeCosWord (i : ℕ) : ℤ := signedSlot 64 (2 * i) trigTableLiteral1806

/-- The sum of the two stored bounds of the sine weight `S_n`, over `2 · 1806 · 2^100`. -/
def sinMid (n : ℕ) : ℤ := (betaWeightLower n : ℤ) + betaWeightUpper n

/-- The difference of the two stored bounds of the sine weight `S_n`. -/
def sinGap (n : ℕ) : ℤ := (betaWeightUpper n : ℤ) - betaWeightLower n

/-- `2 / h_i`: `2` at the ends, `1` inside. -/
def nodeHInv (i : ℕ) : ℤ := 2 / nodeH i

/-- A sum of integers `f 0 + ⋯ + f (n - 1)` by a natural-number recursion. -/
def nodeSum (n : ℕ) (f : ℕ → ℤ) : ℤ := Nat.rec (motive := fun _ ↦ ℤ) 0 (fun j s ↦ s + f j) n

/-- `nodeSum n f` is the sum of `f` over `range n`. -/
theorem nodeSum_eq_sum (n : ℕ) (f : ℕ → ℤ) : nodeSum n f = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change nodeSum n f + f n = _
    rw [ih, Finset.sum_range_succ]

/-! ### Rational bounds of the defect ratios -/

/-- An upper bound of `cos² β_i`. -/
def cosSqHi (i : ℕ) : ℚ := (((|nodeCosWord i| + 1) ^ 2 : ℤ) : ℚ) / ((2 ^ 124 : ℕ) : ℚ)

/-- A lower bound of `cos² β_i`. -/
def cosSqLo (i : ℕ) : ℚ := (((max (|nodeCosWord i| - 1) 0) ^ 2 : ℤ) : ℚ) / ((2 ^ 124 : ℕ) : ℚ)

/-- A lower bound of `S_{1806-i} / τ_i`. -/
def sinTauLo (i : ℕ) : ℚ :=
  4 * (betaWeightLower (1806 - i) : ℚ) / (((2 ^ 100 : ℕ) : ℚ) * piUpper * (nodeH i : ℚ))

/-- An upper bound of `S_{1806-i} / τ_i`. -/
def sinTauHi (i : ℕ) : ℚ :=
  4 * (betaWeightUpper (1806 - i) : ℚ) / (((2 ^ 100 : ℕ) : ℚ) * piLower * (nodeH i : ℚ))

/-- An upper bound of `d_i / τ_i = cos² β_i - (S_{1806-i} / τ_i)²`. -/
def defRatioHi (i : ℕ) : ℚ := cosSqHi i - sinTauLo i ^ 2

/-- A lower bound of `d_i / τ_i`. -/
def defRatioLo (i : ℕ) : ℚ := cosSqLo i - sinTauHi i ^ 2

/-- `2^70` times the larger absolute value of the two ratio bounds, rounded up. -/
def defRatioCeil (i : ℕ) : ℕ :=
  (⌈max |defRatioHi i| |defRatioLo i| * ((2 ^ 70 : ℕ) : ℚ)⌉).toNat

/-! ### The weights at the nodes -/

/-- `piLower` is below `π`. -/
theorem piLo_lt_pi : ((piLower : ℚ) : ℝ) < Real.pi := by
  have := Real.pi_gt_d20; simp only [piLower]; push_cast; norm_num at this ⊢; linarith

/-- `piUpper` is above `π`. -/
theorem pi_lt_piHi : Real.pi < ((piUpper : ℚ) : ℝ) := by
  have := Real.pi_lt_d20; simp only [piUpper]; push_cast; norm_num at this ⊢; linarith

/-- `piLower` is positive. -/
theorem piLo_pos : (0 : ℝ) < ((piLower : ℚ) : ℝ) := by simp only [piLower]; norm_num

/-- `h_i` is twice the trapezoid factor of the node `i`. -/
theorem nodeH_cast (i : ℕ) : (nodeH i : ℝ) = 2 * trapezoidFactor 1806 i := by
  rw [nodeH, Int.cast_natCast, trapezoidDouble_eq]

/-- `h_i` is positive. -/
theorem nodeH_pos (i : ℕ) : 0 < nodeH i := by
  unfold nodeH trapezoidDouble
  cases Nat.beq i 0 || Nat.beq i 1806 <;> decide

/-- `h_i · (2 / h_i) = 2`. -/
theorem nodeH_mul_nodeHInv (i : ℕ) : (nodeH i : ℝ) * (nodeHInv i : ℝ) = 2 := by
  unfold nodeHInv nodeH trapezoidDouble
  cases Nat.beq i 0 || Nat.beq i 1806 <;> norm_num

/-- `2 / h_i` is nonnegative. -/
theorem nodeHInv_nonneg (i : ℕ) : 0 ≤ nodeHInv i := by
  unfold nodeHInv nodeH trapezoidDouble
  cases Nat.beq i 0 || Nat.beq i 1806 <;> decide

/-- The trapezoid weight is `τ_i = π h_i / (4 · 1806)`. -/
theorem splitTau_eq (i : Fin 1807) : splitTau 1806 i = Real.pi / (4 * 1806) * nodeH i := by
  rw [splitTau, quarterTrapezoidWeight, nodeH_cast]
  push_cast
  ring

/-- The pressure weight at `μ = -1` is `C_i = τ_i cos² β_i`. -/
theorem splitPress_eq (i : Fin 1807) :
    splitPress (-1) 1806 i = Real.pi / (4 * 1806) * nodeH i * Real.cos (betaNode 1806 i) ^ 2 := by
  rw [splitPress, ← splitTau, splitTau_eq]
  ring

/-- The mixed weight at `μ = -1` is `M_i = -S_{1806-i}`. -/
theorem splitMix_eq (i : Fin 1807) :
    splitMix (-1) 1806 i = -quarterSinWeight 1806 (1806 - i) := by
  rw [splitMix]
  ring

/-- The cosine word of the node `i` is within `1` of `2^62 cos β_i`. -/
theorem abs_nodeCosWord_sub_le (i : Fin 1807) :
    |(nodeCosWord i : ℝ) - 2 ^ 62 * Real.cos (betaNode 1806 i)| ≤ 1 := by
  have h := (trigTableWords1806_sound ⟨i, by omega⟩).1
  rw [pairedWordEntry_trigTableWords1806] at h
  simpa only [nodeCosWord, betaNode, Nat.cast_ofNat] using h

/-- The sine weight `S_n` is within `g_n / D` of `Ŝ_n / D`, `D = 2 · 1806 · 2^100`. -/
theorem abs_quarterSinWeight_sub_sinMid_le {n : ℕ} (hn : n ≤ 1806) :
    |quarterSinWeight 1806 n - (sinMid n : ℝ) / (2 * 1806 * 2 ^ 100)| ≤
      (sinGap n : ℝ) / (2 * 1806 * 2 ^ 100) := by
  have hl := betaWeightLower_le_quarterSinWeight ⟨n, by omega⟩
  have hu := quarterSinWeight_le_betaWeightUpper ⟨n, by omega⟩
  simp only at hl hu
  have e1 : (sinMid n : ℝ) / (2 * 1806 * 2 ^ 100) =
      ((betaWeightLower n : ℝ) / (1806 * 2 ^ 100) + (betaWeightUpper n : ℝ) / (1806 * 2 ^ 100)) /
        2 := by
    rw [sinMid]
    push_cast
    ring
  have e2 : (sinGap n : ℝ) / (2 * 1806 * 2 ^ 100) =
      ((betaWeightUpper n : ℝ) / (1806 * 2 ^ 100) - (betaWeightLower n : ℝ) / (1806 * 2 ^ 100)) /
        2 := by
    rw [sinGap]
    push_cast
    ring
  rw [e1, e2, abs_le]
  constructor <;> linarith

/-- `Ŝ_n` is nonnegative. -/
theorem sinMid_nonneg (n : ℕ) : 0 ≤ sinMid n := by
  unfold sinMid
  positivity

/-- `g_n` is nonnegative. -/
theorem sinGap_nonneg {n : ℕ} (hn : n ≤ 1806) : 0 ≤ sinGap n := by
  have hl := betaWeightLower_le_quarterSinWeight ⟨n, by omega⟩
  have hu := quarterSinWeight_le_betaWeightUpper ⟨n, by omega⟩
  have h : (betaWeightLower n : ℝ) / (1806 * 2 ^ 100) ≤
      (betaWeightUpper n : ℝ) / (1806 * 2 ^ 100) := hl.trans hu
  rw [div_le_div_iff_of_pos_right (by positivity)] at h
  have h' : betaWeightLower n ≤ betaWeightUpper n := by exact_mod_cast h
  unfold sinGap
  omega

/-! ### The defect ratios -/

/-- From rational bounds of `d_i / τ_i` inside `[-ρ, ρ]`, `|d_i| ≤ ρ τ_i`. -/
theorem abs_splitDefect_le_of_ratio (i : Fin 1807) {ρ : ℝ} (hhi : (defRatioHi i : ℝ) ≤ ρ)
    (hlo : -ρ ≤ (defRatioLo i : ℝ)) :
    |splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i| ≤
      ρ * splitTau 1806 i := by
  have hc := abs_nodeCosWord_sub_le i
  have hl := betaWeightLower_le_quarterSinWeight ⟨1806 - i, by omega⟩
  have hu := quarterSinWeight_le_betaWeightUpper ⟨1806 - i, by omega⟩
  simp only at hl hu
  have hpl := piLo_lt_pi
  have hph := pi_lt_piHi
  have hpl0 := piLo_pos
  have hτ := splitTau_eq i
  have hτ0 : 0 < splitTau 1806 i := quarterTrapezoidWeight_pos (by norm_num) _
  -- the defect is `τ (c² - (S / τ)²)`
  have hd : splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i =
      splitTau 1806 i * (Real.cos (betaNode 1806 i) ^ 2 -
        (quarterSinWeight 1806 (1806 - i) / splitTau 1806 i) ^ 2) := by
    have hτ1 : splitPress (-1) 1806 i = splitTau 1806 i * Real.cos (betaNode 1806 i) ^ 2 := by
      rw [splitPress_eq, splitTau_eq]
    rw [splitDefect, hτ1, splitMix_eq]
    field_simp
  set c := Real.cos (betaNode 1806 i)
  set S := quarterSinWeight 1806 (1806 - i)
  set ĉ := (nodeCosWord i : ℝ)
  set τ := splitTau 1806 i
  have hh : (0 : ℝ) < nodeH i := by exact_mod_cast nodeH_pos i
  -- bounds of `c²`
  have hc2hi : c ^ 2 ≤ (cosSqHi i : ℝ) := by
    have h1 : |2 ^ 62 * c| ≤ |ĉ| + 1 := by
      calc |2 ^ 62 * c| = |ĉ - (ĉ - 2 ^ 62 * c)| := by ring_nf
        _ ≤ |ĉ| + |ĉ - 2 ^ 62 * c| := abs_sub _ _
        _ ≤ |ĉ| + 1 := by gcongr
    have h2 : (2 ^ 62 * c) ^ 2 ≤ (|ĉ| + 1) ^ 2 := by
      rw [← sq_abs (2 ^ 62 * c)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [cosSqHi]
    push_cast
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hc2lo : (cosSqLo i : ℝ) ≤ c ^ 2 := by
    have h1 : |ĉ| - 1 ≤ |2 ^ 62 * c| := by
      calc |ĉ| - 1 ≤ |ĉ| - |ĉ - 2 ^ 62 * c| := by gcongr
        _ ≤ |ĉ - (ĉ - 2 ^ 62 * c)| := abs_sub_abs_le_abs_sub _ _
        _ = |2 ^ 62 * c| := by ring_nf
    have h2 : max (|ĉ| - 1) 0 ^ 2 ≤ (2 ^ 62 * c) ^ 2 := by
      rw [← sq_abs (2 ^ 62 * c)]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le h1 (abs_nonneg _)) 2
    rw [cosSqLo]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- bounds of `S / τ`
  have hSτ : S / τ = 4 * 1806 * S / (Real.pi * nodeH i) := by
    rw [hτ]
    field_simp
  have hlo0 : (0 : ℝ) ≤ (sinTauLo i : ℝ) := by
    rw [sinTauLo]
    push_cast
    have : (0 : ℝ) < ((piUpper : ℚ) : ℝ) := hpl0.trans (hpl.trans hph)
    positivity
  have hSlo : (sinTauLo i : ℝ) ≤ S / τ := by
    have e : (sinTauLo i : ℝ) =
        4 * (betaWeightLower (1806 - i) : ℝ) / (2 ^ 100 * ((piUpper : ℚ) : ℝ) * nodeH i) := by
      rw [sinTauLo]
      push_cast
      ring
    rw [hSτ, e]
    have hL : (0 : ℝ) ≤ betaWeightLower (1806 - i) := Nat.cast_nonneg _
    calc 4 * (betaWeightLower (1806 - i) : ℝ) / (2 ^ 100 * ((piUpper : ℚ) : ℝ) * nodeH i)
        ≤ 4 * (betaWeightLower (1806 - i) : ℝ) / (2 ^ 100 * Real.pi * nodeH i) := by
          gcongr
      _ = 4 * 1806 * ((betaWeightLower (1806 - i) : ℝ) / (1806 * 2 ^ 100)) /
            (Real.pi * nodeH i) := by field_simp
      _ ≤ 4 * 1806 * S / (Real.pi * nodeH i) := by gcongr
  have hShi : S / τ ≤ (sinTauHi i : ℝ) := by
    have e : (sinTauHi i : ℝ) =
        4 * (betaWeightUpper (1806 - i) : ℝ) / (2 ^ 100 * ((piLower : ℚ) : ℝ) * nodeH i) := by
      rw [sinTauHi]
      push_cast
      ring
    rw [hSτ, e]
    calc 4 * 1806 * S / (Real.pi * nodeH i)
        ≤ 4 * 1806 * ((betaWeightUpper (1806 - i) : ℝ) / (1806 * 2 ^ 100)) /
            (Real.pi * nodeH i) := by gcongr
      _ = 4 * (betaWeightUpper (1806 - i) : ℝ) / (2 ^ 100 * Real.pi * nodeH i) := by
          field_simp
      _ ≤ 4 * (betaWeightUpper (1806 - i) : ℝ) / (2 ^ 100 * ((piLower : ℚ) : ℝ) * nodeH i) := by
          gcongr
  have hsq1 : (sinTauLo i : ℝ) ^ 2 ≤ (S / τ) ^ 2 := pow_le_pow_left₀ hlo0 hSlo 2
  have hsq2 : (S / τ) ^ 2 ≤ (sinTauHi i : ℝ) ^ 2 :=
    pow_le_pow_left₀ (hlo0.trans hSlo) hShi 2
  have hr1 : c ^ 2 - (S / τ) ^ 2 ≤ ρ := by
    have : (defRatioHi i : ℝ) = (cosSqHi i : ℝ) - (sinTauLo i : ℝ) ^ 2 := by
      rw [defRatioHi]; push_cast; ring
    linarith
  have hr2 : -ρ ≤ c ^ 2 - (S / τ) ^ 2 := by
    have : (defRatioLo i : ℝ) = (cosSqLo i : ℝ) - (sinTauHi i : ℝ) ^ 2 := by
      rw [defRatioLo]; push_cast; ring
    linarith
  rw [hd, abs_mul, abs_of_pos hτ0, mul_comm ρ]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hr2, hr1⟩) hτ0.le

/-- From a rational bound `S_{1806-i} / τ_i ≤ ε`, the mixed weight is at most `ε τ_i`. -/
theorem abs_splitMix_le_of_ratio (i : Fin 1807) {ε : ℝ} (h : (sinTauHi i : ℝ) ≤ ε) :
    |splitMix (-1) 1806 i| ≤ ε * splitTau 1806 i := by
  have hu := quarterSinWeight_le_betaWeightUpper ⟨1806 - i, by omega⟩
  simp only at hu
  have hpl := piLo_lt_pi
  have hpl0 := piLo_pos
  have hh : (0 : ℝ) < nodeH i := by exact_mod_cast nodeH_pos i
  have hτ0 : 0 < splitTau 1806 i := quarterTrapezoidWeight_pos (by norm_num) _
  have hS0 : 0 ≤ quarterSinWeight 1806 (1806 - i) := (quarterSinWeight_pos (by norm_num) _).le
  rw [splitMix_eq, abs_neg, abs_of_nonneg hS0]
  have hle : quarterSinWeight 1806 (1806 - i) / splitTau 1806 i ≤ (sinTauHi i : ℝ) := by
    have e : (sinTauHi i : ℝ) =
        4 * (betaWeightUpper (1806 - i) : ℝ) / (2 ^ 100 * ((piLower : ℚ) : ℝ) * nodeH i) := by
      rw [sinTauHi]
      push_cast
      ring
    rw [splitTau_eq, e]
    calc quarterSinWeight 1806 (1806 - i) / (Real.pi / (4 * 1806) * nodeH i)
        = 4 * 1806 * quarterSinWeight 1806 (1806 - i) / (Real.pi * nodeH i) := by field_simp
      _ ≤ 4 * 1806 * ((betaWeightUpper (1806 - i) : ℝ) / (1806 * 2 ^ 100)) /
            (Real.pi * nodeH i) := by gcongr
      _ = 4 * (betaWeightUpper (1806 - i) : ℝ) / (2 ^ 100 * Real.pi * nodeH i) := by
          field_simp
      _ ≤ 4 * (betaWeightUpper (1806 - i) : ℝ) / (2 ^ 100 * ((piLower : ℚ) : ℝ) * nodeH i) := by
          gcongr
  rw [div_le_iff₀ hτ0] at hle
  nlinarith

/-- The square of a stored cosine word over `2^124` is within `(2^63 + 1) / 2^124` of the squared
cosine. -/
theorem abs_cos_sq_sub_le {c ĉ : ℝ} (hc : |c| ≤ 1) (hĉ : |ĉ - 2 ^ 62 * c| ≤ 1) :
    |c ^ 2 - ĉ ^ 2 / 2 ^ 124| ≤ (2 ^ 63 + 1) / 2 ^ 124 := by
  have e : c ^ 2 - ĉ ^ 2 / 2 ^ 124 =
      -((ĉ - 2 ^ 62 * c) * (ĉ - 2 ^ 62 * c + 2 ^ 63 * c)) / 2 ^ 124 := by ring
  have h1 : |ĉ - 2 ^ 62 * c + 2 ^ 63 * c| ≤ 2 ^ 63 + 1 := by
    calc |ĉ - 2 ^ 62 * c + 2 ^ 63 * c| ≤ |ĉ - 2 ^ 62 * c| + |2 ^ 63 * c| := abs_add_le _ _
      _ ≤ 1 + 2 ^ 63 * 1 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 63)]
        gcongr
      _ = 2 ^ 63 + 1 := by ring
  rw [e, abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 124)]
  gcongr
  calc |ĉ - 2 ^ 62 * c| * |ĉ - 2 ^ 62 * c + 2 ^ 63 * c| ≤ 1 * (2 ^ 63 + 1) :=
        mul_le_mul hĉ h1 (abs_nonneg _) zero_le_one
    _ = 2 ^ 63 + 1 := one_mul _

end NavierStokes.Nonuniqueness.Determinant
