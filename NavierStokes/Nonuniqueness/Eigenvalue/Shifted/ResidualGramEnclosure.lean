/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualGramEnclosure
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramBlocks
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualRowBudgetNumbers

/-!
# Certified enclosures of the residual kernel Gram sums of a family

`ResidualGrams 𝒟` adds to the row budgets of a family the block literals of its node sums
(`gramLit`, with `GramBlocksSpec`), the centers of its Gram sums (`gramCenterLit`) and of its
defect sums with the absolute defect bounds (`defCenterLit`), each enclosure checked as a rational
inequality (`gramEntryOk`, `defEntryOk`, `defAbsOk`) with `π ∈ [piLower, piUpper]`. As in
`NavierStokes.Nonuniqueness.Determinant.ResidualGramEnclosure`, every sum is then enclosed to
`2^-49`: `|kernelGram ℛ a b - gramCenter ℛ a b / 2^80| ≤ gramRad / 2^80` (`abs_kernelGram_sub_le`),
`|kernelDefectSum ℛ a - defCenter ℛ a / 2^80| ≤ defRad / 2^80` (`abs_kernelDefectSum_sub_le`) and
`kernelDefectAbs ℛ a ≤ defAbsHi ℛ a / 2^80` (`kernelDefectAbs_le`). The split weights, their defects
and the radii are those of the route.
-/

@[expose] public section

open CAS.Continuum.RationalInterval (piLower piUpper)

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open CAS.Numerics PDE.Analysis Finset

/-- The checked pairings of a family with the stored block sums of its nodes, the centers of its
Gram sums and of its defect sums and the absolute defect bounds, each checked as a rational
inequality. -/
structure ResidualGrams (𝒟 : TableFamily) extends ResidualNodes 𝒟 where
  /-- The block literals of the node sums, `50` nodes from `50 k`. -/
  gramLit : ℕ → ℕ
  /-- The block literals store the node sums. -/
  gramLit_spec : GramBlocksSpec toResidualNodes gramLit
  /-- The Gram centers of the pairs `a ≤ b < 25`, in signed slots of `128` bits. -/
  gramCenterLit : ℕ
  /-- The defect centers and the absolute defect bounds, in signed slots of `128` bits. -/
  defCenterLit : ℕ
  /-- The check of the Gram enclosures. -/
  gramEntries_check : ∀ p : Fin 625, (p : ℕ) % 25 ≤ p / 25 →
    gramEntryOk (gramTotal gramLit fun l ↦ gramBlockV l (p % 25) (p / 25))
      (gramTotal gramLit fun l ↦ gramBlockP l (p % 25) (p / 25))
      (gramTotal gramLit fun l ↦ gramBlockX l (p % 25) (p / 25))
      (gramTotal gramLit fun l ↦ gramBlockEP l (p % 25) (p / 25))
      (gramTotal gramLit fun l ↦ gramBlockEX l (p % 25) (p / 25))
      (signedSlot 128 (pairSlot (p % 25) (p / 25)) gramCenterLit) gramRad = true
  /-- The check of the defect enclosures and of the absolute defect bounds. -/
  defEntries_check : ∀ a : Fin 25,
    defEntryOk (gramTotal gramLit fun l ↦ gramBlockP l a a)
      (gramTotal gramLit fun l ↦ gramBlockQ l a)
      (gramTotal gramLit fun l ↦ gramBlockEP l a a)
      (gramTotal gramLit fun l ↦ gramBlockEQ l a) (signedSlot 128 a defCenterLit) defRad = true ∧
    defAbsOk (gramTotal gramLit fun l ↦ gramBlockRP l a) (signedSlot 128 (25 + a) defCenterLit) =
      true

variable {𝒟 : TableFamily} (ℛ : ResidualGrams 𝒟)

/-! ### The stored centers -/

/-- The center of the kernel Gram sum of `a ≤ b`, at the scale `2^80`. -/
def gramCenter (a b : ℕ) : ℤ := signedSlot 128 (pairSlot a b) ℛ.gramCenterLit

/-- The center of the signed defect sum of `a`, at the scale `2^80`. -/
def defCenter (a : ℕ) : ℤ := signedSlot 128 a ℛ.defCenterLit

/-- The upper bound of the absolute defect sum of `a`, at the scale `2^80`. -/
def defAbsHi (a : ℕ) : ℤ := signedSlot 128 (25 + a) ℛ.defCenterLit

/-! ### The kernel sums as node sums -/

/-- The kernel Gram sum against its integer approximation `π A - B`, with an error `π E₁ + E₂` of
node sums. -/
theorem abs_kernelGram_sub_approx {𝒟 : TableFamily} (ℛ : ResidualNodes 𝒟) (a b : ℕ) :
    |2 ^ 136 * kernelGram ℛ a b - (Real.pi / (4 * 1806) *
        (((∑ i : Fin 1807, nodeV ℛ i a b : ℤ) : ℝ) + ((∑ i : Fin 1807, nodeP ℛ i a b : ℤ) : ℝ) /
          2 ^ 124) - ((∑ i : Fin 1807, nodeX ℛ i a b : ℤ) : ℝ) / (2 * 1806 * 2 ^ 100))| ≤
      Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * ((∑ i : Fin 1807, nodeEP ℛ i a b : ℤ) : ℝ)) +
        ((∑ i : Fin 1807, nodeEX ℛ i a b : ℤ) : ℝ) / (2 * 1806 * 2 ^ 100) := by
  have h1 : 2 ^ 136 * kernelGram ℛ a b = ∑ i : Fin 1807,
      (splitTau 1806 i * litVel ℛ i a b + splitPress (-1) 1806 i * litPress ℛ i a b +
        splitMix (-1) 1806 i * (litMix ℛ i a b + litMix ℛ i b a)) := by
    rw [kernelGram, mul_sum]
    exact sum_congr rfl fun i _ ↦ by field_simp
  have h2 : Real.pi / (4 * 1806) * (((∑ i : Fin 1807, nodeV ℛ i a b : ℤ) : ℝ) +
      ((∑ i : Fin 1807, nodeP ℛ i a b : ℤ) : ℝ) / 2 ^ 124) -
      ((∑ i : Fin 1807, nodeX ℛ i a b : ℤ) : ℝ) / (2 * 1806 * 2 ^ 100) =
      ∑ i : Fin 1807, (Real.pi / (4 * 1806) * (nodeV ℛ i a b + nodeP ℛ i a b / 2 ^ 124) -
        nodeX ℛ i a b / (2 * 1806 * 2 ^ 100)) := by
    push_cast
    simp only [mul_add, mul_sum, sum_div, sum_add_distrib, sum_sub_distrib]
  have h3 : Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 *
      ((∑ i : Fin 1807, nodeEP ℛ i a b : ℤ) : ℝ)) +
      ((∑ i : Fin 1807, nodeEX ℛ i a b : ℤ) : ℝ) / (2 * 1806 * 2 ^ 100) =
      ∑ i : Fin 1807, (Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * nodeEP ℛ i a b) +
        nodeEX ℛ i a b / (2 * 1806 * 2 ^ 100)) := by
    push_cast
    simp only [mul_sum, sum_div, sum_add_distrib]
  rw [h1, h2, h3, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ abs_gramTerm_sub_le ℛ i a b)

/-- The kernel defect sum against its integer approximation, with an error of node sums. -/
theorem abs_kernelDefectSum_sub_approx {𝒟 : TableFamily} (ℛ : ResidualNodes 𝒟) (a : ℕ) :
    |2 ^ 136 * kernelDefectSum ℛ a - (Real.pi / (4 * 1806) *
        (((∑ i : Fin 1807, nodeP ℛ i a a : ℤ) : ℝ) / 2 ^ 124) - 4 * 1806 / Real.pi *
          (((∑ i : Fin 1807, nodeQ ℛ i a : ℤ) : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)))| ≤
      Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * ((∑ i : Fin 1807, nodeEP ℛ i a a : ℤ) : ℝ)) +
        4 * 1806 / Real.pi *
          (((∑ i : Fin 1807, nodeEQ ℛ i a : ℤ) : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)) := by
  have h1 : 2 ^ 136 * kernelDefectSum ℛ a = ∑ i : Fin 1807,
      splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i *
        litPress ℛ i a a := by
    rw [kernelDefectSum, mul_sum]
    exact sum_congr rfl fun i _ ↦ by field_simp
  have h2 : Real.pi / (4 * 1806) * (((∑ i : Fin 1807, nodeP ℛ i a a : ℤ) : ℝ) / 2 ^ 124) -
      4 * 1806 / Real.pi *
        (((∑ i : Fin 1807, nodeQ ℛ i a : ℤ) : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)) =
      ∑ i : Fin 1807, (Real.pi / (4 * 1806) * (nodeP ℛ i a a / 2 ^ 124) -
        4 * 1806 / Real.pi * (nodeQ ℛ i a / (2 * (2 * 1806 * 2 ^ 100) ^ 2))) := by
    push_cast
    simp only [mul_sum, sum_div, sum_sub_distrib]
  have h3 : Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 *
      ((∑ i : Fin 1807, nodeEP ℛ i a a : ℤ) : ℝ)) + 4 * 1806 / Real.pi *
        (((∑ i : Fin 1807, nodeEQ ℛ i a : ℤ) : ℝ) / (2 * (2 * 1806 * 2 ^ 100) ^ 2)) =
      ∑ i : Fin 1807, (Real.pi / (4 * 1806) * ((2 ^ 63 + 1) / 2 ^ 124 * nodeEP ℛ i a a) +
        4 * 1806 / Real.pi * (nodeEQ ℛ i a / (2 * (2 * 1806 * 2 ^ 100) ^ 2))) := by
    push_cast
    simp only [mul_sum, sum_div, sum_add_distrib]
  rw [h1, h2, h3, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ abs_defectTerm_sub_le ℛ i a)

/-- The pressure error terms are nonnegative. -/
private theorem nodeEP_nonneg {𝒟 : TableFamily} (ℛ : ResidualNodes 𝒟)
    (i a b : ℕ) : 0 ≤ nodeEP ℛ i a b :=
  mul_nonneg (nodeH_pos i).le (abs_nonneg _)

/-- The defect error terms are nonnegative. -/
private theorem nodeEQ_nonneg {𝒟 : TableFamily} (ℛ : ResidualNodes 𝒟) (i : Fin 1807)
    (a : ℕ) : 0 ≤ nodeEQ ℛ i a := by
  have h1 := nodeHInv_nonneg i
  have h2 := sinGap_nonneg (n := 1806 - i) (by omega)
  have h3 := sinMid_nonneg (1806 - i)
  unfold nodeEQ
  positivity

/-! ### The enclosures -/

/-- **The kernel Gram sums.** For `a ≤ b < 25`, `kernelGram a b` lies within `gramRad / 2^80`
(`2^-49`) of the stored center `gramCenter a b / 2^80`. -/
theorem abs_kernelGram_sub_le {a b : ℕ} (hab : a ≤ b) (hb : b < 25) :
    |kernelGram ℛ.toResidualNodes a b - (gramCenter ℛ a b : ℝ) / 2 ^ 80| ≤ (gramRad : ℝ) / 2 ^ 80 :=
        by
  have h := ℛ.gramEntries_check ⟨25 * b + a, by omega⟩
  simp only [show (25 * b + a) % 25 = a by omega, show (25 * b + a) / 25 = b by omega] at h
  have hG := abs_kernelGram_sub_approx ℛ.toResidualNodes a b
  rw [sum_nodeV_eq ℛ.toResidualNodes ℛ.gramLit_spec hab hb, sum_nodeP_eq ℛ.toResidualNodes
      ℛ.gramLit_spec hab hb,
    sum_nodeX_eq ℛ.toResidualNodes ℛ.gramLit_spec hab hb, sum_nodeEP_eq ℛ.toResidualNodes
        ℛ.gramLit_spec hab hb,
    sum_nodeEX_eq ℛ.toResidualNodes ℛ.gramLit_spec hab hb] at hG
  have hEP : 0 ≤ gramTotal ℛ.gramLit fun l ↦ gramBlockEP l a b := by
    rw [← sum_nodeEP_eq ℛ.toResidualNodes ℛ.gramLit_spec hab hb]
    exact sum_nonneg fun i _ ↦ nodeEP_nonneg ℛ.toResidualNodes i a b
  have := abs_sub_le_of_gramEntryOk hEP hG (h hab)
  rwa [Int.cast_natCast] at this

/-- **The signed defect sums.** For `a < 25`, `kernelDefectSum a` lies within `defRad / 2^80`
(`2^-49`) of the stored center `defCenter a / 2^80`. -/
theorem abs_kernelDefectSum_sub_le {a : ℕ} (ha : a < 25) :
    |kernelDefectSum ℛ.toResidualNodes a - (defCenter ℛ a : ℝ) / 2 ^ 80| ≤ (defRad : ℝ) / 2 ^ 80 :=
        by
  have h := (ℛ.defEntries_check ⟨a, ha⟩).1
  have hG := abs_kernelDefectSum_sub_approx ℛ.toResidualNodes a
  rw [sum_nodeP_eq ℛ.toResidualNodes ℛ.gramLit_spec le_rfl ha, sum_nodeQ_eq ℛ.toResidualNodes
      ℛ.gramLit_spec ha,
    sum_nodeEP_eq ℛ.toResidualNodes ℛ.gramLit_spec le_rfl ha, sum_nodeEQ_eq ℛ.toResidualNodes
        ℛ.gramLit_spec ha] at hG
  have hEP : 0 ≤ gramTotal ℛ.gramLit fun l ↦ gramBlockEP l a a := by
    rw [← sum_nodeEP_eq ℛ.toResidualNodes ℛ.gramLit_spec le_rfl ha]
    exact sum_nonneg fun i _ ↦ nodeEP_nonneg ℛ.toResidualNodes i a a
  have hEQ : 0 ≤ gramTotal ℛ.gramLit fun l ↦ gramBlockEQ l a := by
    rw [← sum_nodeEQ_eq ℛ.toResidualNodes ℛ.gramLit_spec ha]
    exact sum_nonneg fun i _ ↦ nodeEQ_nonneg ℛ.toResidualNodes i a
  have := abs_sub_le_of_defEntryOk hEP hEQ hG h
  rwa [Int.cast_natCast] at this

/-- **The absolute defect sums.** For `a < 25`, `kernelDefectAbs a ≤ defAbsHi a / 2^80`. -/
theorem kernelDefectAbs_le {a : ℕ} (ha : a < 25) :
    kernelDefectAbs ℛ.toResidualNodes a ≤ (defAbsHi ℛ a : ℝ) / 2 ^ 80 := by
  have h := of_decide_eq_true (ℛ.defEntries_check ⟨a, ha⟩).2
  have hR := (Rat.cast_le (K := ℝ)).mpr h
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast, Nat.cast_pow,
    Nat.cast_ofNat] at hR
  rw [← sum_nodeRP_eq ℛ.toResidualNodes ℛ.gramLit_spec ha] at hR
  push_cast at hR
  have hπh := pi_lt_piHi
  have hterm : ∀ i : Fin 1807,
      |splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i| *
        |(litPress ℛ.toResidualNodes i a a : ℝ)| / 2 ^ 136 ≤ Real.pi /
            (4 * 1806 * 2 ^ 206) * nodeRP ℛ.toResidualNodes i a := by
    intro i
    have hd := abs_splitDefect_le i
    rw [splitTau_eq] at hd
    have e : Real.pi / (4 * 1806 * 2 ^ 206) * (nodeRP ℛ.toResidualNodes i a : ℝ) =
        (defRatio i : ℝ) / 2 ^ 70 *
            (Real.pi / (4 * 1806) * nodeH i) * |(litPress ℛ.toResidualNodes i a a : ℝ)| /
          2 ^ 136 := by
      rw [nodeRP, ← litPress_eq ℛ.toResidualNodes]
      push_cast
      ring
    rw [e]
    gcongr
  calc kernelDefectAbs ℛ.toResidualNodes a
      ≤ ∑ i : Fin 1807, Real.pi / (4 * 1806 * 2 ^ 206) * nodeRP ℛ.toResidualNodes i a :=
        sum_le_sum fun i _ ↦ hterm i
    _ = Real.pi / (4 * 1806 * 2 ^ 206) * ∑ i : Fin 1807, (nodeRP ℛ.toResidualNodes i a : ℝ) :=
        by rw [mul_sum]
    _ ≤ ((piUpper : ℚ) : ℝ) / (4 * 1806 * 2 ^ 206) * ∑ i : Fin 1807,
        (nodeRP ℛ.toResidualNodes i a : ℝ) := by
        have : 0 ≤ ∑ i : Fin 1807, (nodeRP ℛ.toResidualNodes i a : ℝ) := sum_nonneg fun i _ ↦ by
          have : (0 : ℤ) ≤ nodeRP ℛ.toResidualNodes i a :=
            mul_nonneg (mul_nonneg (by positivity) (nodeH_pos i).le) (abs_nonneg _)
          exact_mod_cast this
        gcongr
    _ ≤ defAbsHi ℛ a / 2 ^ 80 := by
        convert hR using 1
        · ring
        · rfl

end NavierStokes.Nonuniqueness.Shifted
