/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualGramAssembly
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramEnclosure
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.RemainderBound

/-!
# The residual Gram entries of a family less a table, from the kernel

For a family with the checked pairings of every node (`ℛ : ResidualNodes 𝒟`), as in
`NavierStokes.Nonuniqueness.Determinant.ResidualGramAssembly`: the kernel Gram sum
`kernelGram ℛ a b` is the split form of the decoded node values less that of their other parity
(`kernelGram_eq_splitForm`), so with pointwise errors `e_x`, `e_y` of the decoded values against the
node values of the fields `𝒟.fieldN a` less their tables, the residual Gram entry is within
`4π s³ residualGramErr` of `4π s³ kernelGram ℛ a b` (**`abs_residualGram_sub_le`**). The split forms
and the bound `residualGramErr` are those of the route.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open CAS.Analysis
open NavierStokes.Nonuniqueness.FiniteRank
open scoped RealInnerProductSpace

variable {𝒟 : TableFamily} (ℛ : ResidualNodes 𝒟)

/-- The node values of the field `a` less its table. -/
def exactX (𝒟 : TableFamily) (p : ℕ → Fin 3 → ResTab) (a : ℕ) : Fin 613 → Fin 1807 → Fin 3 → ℝ :=
  velNodeVal SpectralProfile.refinedCandidate (𝒟.fieldN a) (p a) 1806 612

/-- The reduced pressure gradient values of the field `a` at the nodes. -/
def exactY (𝒟 : TableFamily) (a : ℕ) : Fin 613 → Fin 1807 → Fin 3 → ℝ :=
    pressNodeVal (𝒟.fieldN a) 1806 612

/-- The kernel Gram sum is the split form of the decoded node values less that of the other
parity. -/
theorem kernelGram_eq_splitForm {a b : ℕ} (hab : a ≤ b) (hb : b < 25) :
    kernelGram ℛ a b =
      splitForm (fun n : Fin 613 ↦ resThetaWeight n) (splitTau 1806) (splitPress (-1) 1806)
          (splitMix (-1) 1806) (kernelXA ℛ.toResidualData a) (kernelYA ℛ.toResidualData a)
              (kernelXA ℛ.toResidualData b) (kernelYA ℛ.toResidualData b) -
        splitForm (fun n : Fin 613 ↦ resThetaWeight n) (splitTau 1806) (splitPress (-1) 1806)
          (splitMix (-1) 1806) (kernelZA ℛ.toResidualData a) (kernelZyA ℛ.toResidualData a)
              (kernelZA ℛ.toResidualData b) (kernelZyA ℛ.toResidualData b) := by
  rw [← storedGram_eq_splitForm ℛ _ _ _ hab hb]
  rfl

/-- The pressure values of a node square-sum to the stored pressure pairing. -/
theorem sum_kernelY_sq_sub {a : ℕ} (ha : a < 25) (i : Fin 1807) :
    ∑ n : Fin 613, resThetaWeight n * ∑ k : Fin 3,
        (kernelYA ℛ.toResidualData a n i k * kernelYA ℛ.toResidualData a n i k - kernelZyA
            ℛ.toResidualData a n i k * kernelZyA ℛ.toResidualData a n i k) =
      (litPress ℛ i a a : ℝ) / 2 ^ 136 := by
  have hc : residualRows.nodeCheck (stAt ℛ.toResidualData i) (pstAt i) i (ℛ.nodeLit i) = true :=
    ℛ.nodeLit_check i.isLt
  obtain ⟨hg, hs⟩ := nodeCheck_decode hc
  obtain ⟨-, hp, -⟩ := hs a a ha ha
  have e := pressPair_div_eq ℛ.toResidualData (i := i) (hg a ha) (hg a ha)
  unfold litPress
  rw [hp le_rfl]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  rw [e]
  rfl

/-- The kernel defect sum is the defect form of the pressure values less that of their other
parity. -/
theorem kernelDefectSum_eq {a : ℕ} (ha : a < 25) :
    kernelDefectSum ℛ a =
      defectForm (fun n : Fin 613 ↦ resThetaWeight n) (splitTau 1806) (splitPress (-1) 1806)
          (splitMix (-1) 1806) (kernelYA ℛ.toResidualData a) (kernelYA ℛ.toResidualData a) -
        defectForm (fun n : Fin 613 ↦ resThetaWeight n) (splitTau 1806) (splitPress (-1) 1806)
          (splitMix (-1) 1806) (kernelZyA ℛ.toResidualData a) (kernelZyA ℛ.toResidualData a) := by
  unfold kernelDefectSum defectForm
  rw [← sum_sub_distrib]
  have e : ∀ n : Fin 613, resThetaWeight n * ∑ i : Fin 1807, ∑ k : Fin 3,
      splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i *
        (kernelYA ℛ.toResidualData a n i k * kernelYA ℛ.toResidualData a n i k) -
      resThetaWeight n * ∑ i : Fin 1807, ∑ k : Fin 3,
      splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i *
        (kernelZyA ℛ.toResidualData a n i k * kernelZyA ℛ.toResidualData a n i k) =
      ∑ i : Fin 1807, splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i *
        (resThetaWeight n * ∑ k : Fin 3,
          (kernelYA ℛ.toResidualData a n i k * kernelYA ℛ.toResidualData a n i k - kernelZyA
              ℛ.toResidualData a n i k * kernelZyA ℛ.toResidualData a n i k)) := by
    intro n
    rw [← mul_sub, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  rw [sum_congr rfl fun n _ ↦ e n, sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sum, sum_kernelY_sq_sub ℛ ha i]
  ring

/-- **A residual Gram entry from the kernel and the node errors** (kernel units: the entry is
`4π s³` times them). -/
theorem abs_residualGram_sub_le (p : ℕ → Fin 3 → ResTab) (hp : ∀ a, OddVelocityParity (p a))
    {a b : ℕ} (hab : a ≤ b) (hb : b < 25) {ex ey t t' : ℝ} (ht : 0 < t) (ht' : 0 < t')
    (hx : ∀ c ∈ ({a, b} : Set ℕ), ∀ n i k, |exactX 𝒟 p c n i k - kernelXA ℛ.toResidualData c n i k|
        ≤ ex)
    (hz : ∀ c ∈ ({a, b} : Set ℕ), ∀ n i k, |kernelZA ℛ.toResidualData c n i k| ≤ ex)
    (hy : ∀ c ∈ ({a, b} : Set ℕ), ∀ n i k, |exactY 𝒟 c n i k - kernelYA ℛ.toResidualData c n i k| ≤
        ey)
    (hzy : ∀ c ∈ ({a, b} : Set ℕ), ∀ n i k, |kernelZyA ℛ.toResidualData c n i k| ≤ ey) :
    |(∫ x, ⟪(𝒟.fieldN a).linearizedPressureResidual SpectralProfile.refinedCandidate 0 (-1) x -
          oddTableField (𝒟.fieldN a).scale (p a) x,
        (𝒟.fieldN b).linearizedPressureResidual SpectralProfile.refinedCandidate 0 (-1) x -
          oddTableField (𝒟.fieldN b).scale (p b) x⟫) -
        4 * Real.pi * 22 ^ 3 * kernelGram ℛ a b| ≤
      4 * Real.pi * 22 ^ 3 * residualGramErr
        (splitForm (fun n : Fin 613 ↦ quarterSinWeight 612 n) (splitTau 1806) (splitPress (-1) 1806)
          (splitMix (-1) 1806) (exactX 𝒟 p a) (exactY 𝒟 a) (exactX 𝒟 p a) (exactY 𝒟 a))
        (splitForm (fun n : Fin 613 ↦ quarterSinWeight 612 n) (splitTau 1806) (splitPress (-1) 1806)
          (splitMix (-1) 1806) (exactX 𝒟 p b) (exactY 𝒟 b) (exactX 𝒟 p b) (exactY 𝒟 b))
        (kernelGram ℛ a a) (kernelGram ℛ b b) (kernelDefectSum ℛ a) (kernelDefectSum ℛ b)
        (kernelDefectAbs ℛ a) (kernelDefectAbs ℛ b) ex ey t t' := by
  have ha : a < 25 := by omega
  have hs : 0 < (𝒟.fieldN a).scale := by rw [TableFamily.fieldN_scale]; norm_num
  have hss : (𝒟.fieldN b).scale = (𝒟.fieldN a).scale := by
    rw [TableFamily.fieldN_scale, TableFamily.fieldN_scale]
  have hA : SpectralProfile.refinedCandidate.scale = (𝒟.fieldN a).scale := by
    rw [TableFamily.fieldN_scale]; rfl
  have hint := integral_inner_residual_sub_eq_splitForm SpectralProfile.refinedCandidate
    (𝒟.fieldN a) (𝒟.fieldN b) (hp a) (hp b) hs hss hA (-1) (Nn := 1806) (P := 612)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hss, hint, TableFamily.fieldN_scale, kernelGram_eq_splitForm ℛ hab hb, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi * 22 ^ 3)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hτ : ∀ i : Fin 1807, splitTau 1806 i ≠ 0 := fun i ↦ (splitTau_pos i).ne'
  have hma : a ∈ ({a, b} : Set ℕ) := Or.inl rfl
  have hmb : b ∈ ({a, b} : Set ℕ) := Or.inr rfl
  set S : ℝ := Real.pi / 2 * (ex + 101 / 100 * ey) ^ 2
  set SY : ℝ := Real.pi / 2 * ey ^ 2
  have hQZ : ∀ c ∈ ({a, b} : Set ℕ), qPlus (fun n : Fin 613 ↦ resThetaWeight n) (splitTau 1806)
      (splitMix (-1) 1806) (kernelZA ℛ.toResidualData c) (kernelZyA ℛ.toResidualData c) ≤ 3 * S :=
          by
    intro c hc
    have h := qPlus_le_of_abs (fun n : Fin 613 ↦ resThetaWeight n) (splitTau 1806)
      (splitMix (-1) 1806) (fun n ↦ resThetaWeight_nonneg n) splitTau_pos abs_splitMix_le
      (ex := fun _ ↦ ex) (ey := fun _ ↦ ey) (hz c hc) (hzy c hc)
    rw [sum_resThetaWeight, sum_splitTau_mul_const] at h
    simpa using h
  have hQ : ∀ c ∈ ({a, b} : Set ℕ), c < 25 → qPlus (fun n : Fin 613 ↦ resThetaWeight n)
      (splitTau 1806) (splitMix (-1) 1806) (kernelXA ℛ.toResidualData c)
          (kernelYA ℛ.toResidualData c) ≤
        kernelGram ℛ c c - kernelDefectSum ℛ c + 3 * S := by
    intro c hc hc25
    rw [qPlus_eq_kernel _ _ (splitPress (-1) 1806) _ hτ (kernelXA ℛ.toResidualData c) (kernelYA
        ℛ.toResidualData c) (kernelZA ℛ.toResidualData c)
      (kernelZyA ℛ.toResidualData c), ← kernelGram_eq_splitForm ℛ le_rfl hc25, ← kernelDefectSum_eq
          ℛ hc25]
    linarith [hQZ c hc]
  have hP : ∀ c ∈ ({a, b} : Set ℕ), c < 25 →
      ∑ n : Fin 613, resThetaWeight n * ∑ i : Fin 1807, ∑ k : Fin 3,
        |splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i| *
          kernelYA ℛ.toResidualData c n i k ^ 2 ≤ kernelDefectAbs ℛ c + 4 / 10 ^ 8 * 3 * SY := by
    intro c hc hc25
    have hz2 := sum_defect_sq_le (fun n : Fin 613 ↦ resThetaWeight n) (splitTau 1806)
      (splitPress (-1) 1806) (splitMix (-1) 1806) (fun n ↦ resThetaWeight_nonneg n)
      abs_splitDefect_le_global (ey := fun _ ↦ ey) (hzy c hc)
    rw [sum_resThetaWeight, one_mul, ← sum_mul, sum_splitTau] at hz2
    have e : ∀ n : Fin 613, resThetaWeight n * ∑ i : Fin 1807, ∑ k : Fin 3,
        |splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i| *
          kernelYA ℛ.toResidualData c n i k ^ 2 =
        ∑ i : Fin 1807,
          |splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i| *
          (resThetaWeight n * ∑ k : Fin 3, (kernelYA ℛ.toResidualData c n i k * kernelYA
              ℛ.toResidualData c n i k -
            kernelZyA ℛ.toResidualData c n i k * kernelZyA ℛ.toResidualData c n i k)) +
        resThetaWeight n * ∑ i : Fin 1807, ∑ k : Fin 3,
          |splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i| *
            kernelZyA ℛ.toResidualData c n i k ^ 2 := by
      intro n
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
      ring
    rw [sum_congr rfl fun n _ ↦ e n, sum_add_distrib, sum_comm]
    have h1 : ∑ i : Fin 1807, ∑ n : Fin 613,
        |splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i| *
          (resThetaWeight n * ∑ k : Fin 3, (kernelYA ℛ.toResidualData c n i k * kernelYA
              ℛ.toResidualData c n i k -
            kernelZyA ℛ.toResidualData c n i k * kernelZyA ℛ.toResidualData c n i k)) ≤
                kernelDefectAbs ℛ c := by
      unfold kernelDefectAbs
      refine sum_le_sum fun i _ ↦ ?_
      rw [← mul_sum, sum_kernelY_sq_sub ℛ hc25 i, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    have hz3 : ∑ n : Fin 613, resThetaWeight n * ∑ i : Fin 1807, ∑ k : Fin 3,
        |splitDefect (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806) i| *
          kernelZyA ℛ.toResidualData c n i k ^ 2 ≤ 4 / 10 ^ 8 * 3 * SY := by
      refine hz2.trans (le_of_eq ?_)
      simp only [Fintype.card_fin, SY]
      ring
    linarith
  have hF := fun n : Fin 613 ↦ two_mul_abs_splitInner_le SpectralProfile.refinedCandidate
    (𝒟.fieldN a) (𝒟.fieldN b) (hp a) (hp b) (-1) (Nn := 1806) (P := 612) (by norm_num)
    (by norm_num) (by norm_num) n
  have h := abs_splitForm_sub_kernel_le (fun n : Fin 613 ↦ quarterSinWeight 612 n)
    (splitTau 1806) (splitPress (-1) 1806) (splitMix (-1) 1806)
    (fun n : Fin 613 ↦ resThetaWeight n) (exactX 𝒟 p) (exactY 𝒟) (kernelXA ℛ.toResidualData)
        (kernelYA ℛ.toResidualData) (kernelZA ℛ.toResidualData) (kernelZyA ℛ.toResidualData)
    (η := thetaEta) (A := 101 / 100) (dR := 4 / 10 ^ 8) (ex := fun _ ↦ ex) (ey := fun _ ↦ ey)
    (fun n ↦ resThetaWeight_nonneg n) (fun n ↦ abs_resThetaWeight_sub_le n) sum_resThetaWeight
    splitTau_pos abs_splitMix_le abs_splitDefect_le_global ht ht' a b hF hx hy hz hzy
    (hQ a hma ha) (hQ b hmb hb) (hP a hma ha) (hP b hmb hb)
  have e1 : ∑ i : Fin 1807, splitTau 1806 i * (ex + 101 / 100 * ey) ^ 2 = S :=
    sum_splitTau_mul_const _
  have e2 : ∑ i : Fin 1807, splitTau 1806 i * ey ^ 2 = SY := sum_splitTau_mul_const _
  refine h.trans (le_of_eq ?_)
  rw [e1, e2, Fintype.card_fin]
  unfold residualGramErr
  push_cast
  ring

end NavierStokes.Nonuniqueness.Shifted
