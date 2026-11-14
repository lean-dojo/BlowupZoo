/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.StageMagnitudes
public import NavierStokes.Nonuniqueness.EvenResidual.NodeRowErrors
public import NavierStokes.Nonuniqueness.Determinant.ResidualRowBudget

/-!
# Node-independent bounds of the row error budget of the even kernel

The `ℓ¹` error of a decoded even residual row (`sum_abs_evNodeXi_sub_evResEx_le`) is `evRowL1`
of the `ℓ¹` errors `evSeriesErrL1` and sizes `evSeriesAbs` of the even field series and of the
`ℓ¹` errors and sizes of the profile combinations, which are those of the odd kernel. At the nodes
`j ≤ 1806`, with the real first-stage values at the scale `2^16` (`evH`), the real node constants
and their errors, the two series quantities are at most natural numbers over powers of two
computed from the checked magnitudes `evStageAbsNum`, `evStageErrNum`, `evFamAbsNum` and the dyadic
bounds `evKN`, `evEN` of the node constants: `evSL1Nat a p / 2^115` (`evSeriesErrL1_le_nat`) and
`evXANat a p / 2^106` (`evSeriesAbs_le_nat`). The coefficients of the even programs are bounded
term by term by the programs `evFieldProgB` (`evFieldProgramR_dom`). `evRowL1` is monotone
(`evRowL1_mono`) and a natural number over `2^551` on these dyadic inputs (`evRowL1_nat`).
-/

@[expose] public section

set_option exponentiation.threshold 2000

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant ResidualRows

/-! ### Dyadic bounds of the node constants -/

/-- Upper bounds at `2^20` of the even node constants: those of the residual kernel and
`1/484` for `cos β / 484`. -/
def evKN (n : ℕ) : ℕ := cond (Nat.beq n 13) 2167 (resKN n)

/-- The error bounds `evNcErr` of the node constants at `2^20`. -/
def evEN (n : ℕ) : ℕ := cond (Nat.beq n 13) 524289 (resEN n)

/-- At nodes `j ≤ 1806`, all fourteen even node constants are bounded by the stored dyadic majorants
at scale `2^20`, including the extra `1/484` angular-Laplacian factor. -/
theorem evNodeConstReal_le_evKN {j : ℕ} (hj : j ≤ 1806) :
    ∀ n < 14, |evNodeConstReal n (evBeta j)| ≤ (evKN n : ℝ) / 2 ^ 20 := by
  intro n hn
  by_cases h13 : n = 13
  · subst h13
    simp only [evNodeConstReal, ↓reduceIte, evKN, Nat.beq_refl, Bool.cond_true, abs_neg, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 484)]
    have := Real.abs_cos_le_one (evBeta j)
    push_cast
    calc |Real.cos (evBeta j)| / 484 ≤ 1 / 484 := by gcongr
      _ ≤ 2167 / 2 ^ 20 := by norm_num
  · have hb : Nat.beq n 13 = false := by
      rw [Bool.eq_false_iff]; intro h; exact h13 (Nat.eq_of_beq_eq_true h)
    simp only [evNodeConstReal, h13, ↓reduceIte, evKN, hb, Bool.cond_false]
    rw [evBeta_eq_resBeta]
    exact (abs_resNodeConst_le n (by omega) j hj).trans (resNodeConstMax_le_resKN (by omega))

/-- The fourteen node-constant error allowances are bounded by their natural numerators over `2^20`,
with the special constant 13 including rounding and cosine-word errors. -/
theorem evNcErr_le_evEN : ∀ n < 14, evNcErr n ≤ (evEN n : ℝ) / 2 ^ 20 := by
  intro n hn
  by_cases h13 : n = 13
  · subst h13; norm_num [evNcErr, evEN]
  · have hb : Nat.beq n 13 = false := by
      rw [Bool.eq_false_iff]; intro h; exact h13 (Nat.eq_of_beq_eq_true h)
    simp only [evNcErr, h13, ↓reduceIte, evEN, hb, Bool.cond_false]
    exact (ncErr_eq_resEN (by omega)).le

/-! ### Dominating programs -/

/-- The bound program of the even field series `p`: the groups of `evFieldProgramEx` with the
absolute coefficients bounded by `evKN` and the errors by `evEN`. -/
def evFieldProgB (p : ℕ) : List BGroup :=
  cond (Nat.beq p 0) [([((evKN 4, evEN 4), 0), ((evKN 5, evEN 5), 1),
      ((2 ^ 12 * evKN 6, 2 ^ 12 * evEN 6), 2), ((2 * evKN 13, 2 * evEN 13), 3),
      ((evKN 13, evEN 13), 7)], 0), ([((evKN 13, evEN 13), 3)], 9), ([((2 ^ 20, 0), 14)], 7)] <|
  cond (Nat.beq p 1) [([((2 ^ 20, 0), 0)], 0)] <|
  cond (Nat.beq p 2) [([((evKN 1, evEN 1), 1), ((evKN 0, evEN 0), 0)], 0)] <|
  cond (Nat.beq p 3) [([((evKN 4, evEN 4), 4), ((evKN 5, evEN 5), 5),
      ((2 ^ 12 * evKN 6, 2 ^ 12 * evEN 6), 6)], 1),
      ([((evKN 13, evEN 13), 7), ((4 * evKN 13, 4 * evEN 13), 3)], 10),
      ([((2 ^ 20, 0), 15)], 11)] <|
  cond (Nat.beq p 4) [([((2 ^ 20, 0), 4)], 1)] <|
  cond (Nat.beq p 5) [([((evKN 1, evEN 1), 5), ((evKN 0, evEN 0), 4)], 1)] <|
  cond (Nat.beq p 6) [([((2 ^ 21, 0), 0)], 10)] <|
  cond (Nat.beq p 7) [([((2 ^ 20, 0), 4)], 2)] <|
  cond (Nat.beq p 8) [([((evKN 4, evEN 4), 8), ((evKN 5, evEN 5), 9),
      ((2 ^ 12 * evKN 6, 2 ^ 12 * evEN 6), 10), ((2 ^ 20, 0), 16)], 3)] <|
  cond (Nat.beq p 9) [([((evKN 13, evEN 13), 11)], 4)] <|
  cond (Nat.beq p 10) [([((2 ^ 20, 0), 8)], 3)] <|
  cond (Nat.beq p 11) [([((evKN 1, evEN 1), 9), ((evKN 0, evEN 0), 8)], 3)] <|
  cond (Nat.beq p 12) [([((2 ^ 20, 0), 8)], 5)] <|
  cond (Nat.beq p 13) [([((2 ^ 20, 0), 8)], 6)] <|
  cond (Nat.beq p 14) [([((evKN 10, evEN 10), 12), ((evKN 11, evEN 11), 13)], 7)] <|
  [([((evKN 12, evEN 12), 13)], 8)]

/-- The vectors, families and family lengths of the bound programs. -/
theorem evFieldProgB_shape : ∀ p < 16, ∀ g ∈ evFieldProgB p,
    g.2 < 12 ∧ evenKernel.famLen g.2 = evFLen p ∧ ∀ t ∈ g.1, t.2 < 17 := by
  decide +kernel

private theorem kb {κ : ℕ → ℝ} (hK : ∀ n < 14, |κ n| ≤ (evKN n : ℝ) / 2 ^ 20) {n : ℕ}
    (hn : n < 14) : -((evKN n : ℝ) / 2 ^ 20) ≤ κ n ∧ κ n ≤ (evKN n : ℝ) / 2 ^ 20 :=
  abs_le.mp (hK n hn)

/-- **The even field programs are dominated by their bound programs.** -/
theorem evFieldProgramR_dom {κ ε : ℕ → ℝ} (hK : ∀ n < 14, |κ n| ≤ (evKN n : ℝ) / 2 ^ 20)
    (hE : ∀ n < 14, ε n ≤ (evEN n : ℝ) / 2 ^ 20) {p : ℕ} (hp : p < 16) :
    ProgDom (evFieldProgramR κ ε p) (evFieldProgB p) := by
  interval_cases p <;>
    simp only [ProgDom, TermsDom, evFieldProgramR, zipProg, evFieldProgramEx, evFieldProgramErr,
      evFieldProgB, Nat.beq_refl, cond_eq_ite, Nat.beq_eq, ↓reduceIte, OfNat.zero_ne_ofNat,
      zero_ne_one, Nat.reduceEqDiff, List.zipWith_cons_cons, List.zipWith_nil_right,
      List.forall₂_cons, List.forall₂_nil_right_iff, and_true, true_and] <;>
    push_cast <;> (try and_intros) <;>
    first
    | exact hK _ (by norm_num)
    | exact hE _ (by norm_num)
    | (rw [abs_neg]; exact hK _ (by norm_num))
    | (norm_num; done)
    | linarith [hE 6 (by norm_num), hE 13 (by norm_num)]
    | (rw [abs_le]; constructor <;> linarith [kb hK (n := 6) (by norm_num),
        kb hK (n := 13) (by norm_num)])

/-! ### The `ℓ¹` bounds of a group -/

/-- The bound of the `ℓ¹` error of a group of an even series of `n` coefficients. -/
noncomputable def evGroupL1B (n : ℕ) (HB DB : ℕ → ℕ → ℝ) (g : BGroup) : ℝ :=
  ∑ l ∈ range 150, (scalErrB 83 HB DB g.1 l * evFamAbsNum g.2 l + 2 ^ 47 * scalExB HB g.1 l * n)

/-- The bound of the `ℓ¹` size of a group of an even series of `n` coefficients. -/
noncomputable def evGroupXB (n : ℕ) (HB : ℕ → ℕ → ℝ) (g : BGroup) : ℝ :=
  ∑ l ∈ range 150, scalExB HB g.1 l * (((2 * evFamAbsNum g.2 l + n : ℕ) : ℝ) / 2 ^ 53)

/-- A dominating group program bounds the total coefficient error over a compatible family by its
checked absolute family sums, stage-error bounds and family-rounding allowance. -/
theorem evGroupL1_le {n : ℕ} {H δ HB DB : ℕ → ℕ → ℝ} {rg : RGroup} {b : BGroup}
    (hfam : rg.2 = b.2) (hd : TermsDom rg.1 b.1) (hF : b.2 < 12)
    (hn : evenKernel.famLen b.2 = n)
    (hb : ∀ l < 150, ∀ t ∈ b.1, |H t.2 l| ≤ HB t.2 l ∧ 0 ≤ δ t.2 l ∧ δ t.2 l ≤ DB t.2 l) :
    ∑ u ∈ range n, ∑ l ∈ range 150,
        (scalErr 83 H δ rg.1 l * |(evFamRowInt rg.2 l (2 * u + evFamPar rg.2) : ℝ)| +
          2 ^ 47 * |scalEx H rg.1 l| * 1) ≤ evGroupL1B n HB DB b := by
  rw [sum_comm]
  unfold evGroupL1B
  refine sum_le_sum fun l hl ↦ ?_
  have hl' := mem_range.mp hl
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_range, hfam, ← hn,
    sum_abs_evFamRowInt_eq_num hF hl', hn]
  have h1 := scalErr_le_scalErrB hd 83 (hb l hl')
  have h2 := abs_scalEx_le_scalExB hd (fun t ht ↦ (hb l hl' t ht).1)
  have hB0 : 0 ≤ scalErrB 83 HB DB b.1 l := scalErrB_nonneg fun t ht ↦
    ⟨(abs_nonneg _).trans (hb l hl' t ht).1, (hb l hl' t ht).2.1.trans (hb l hl' t ht).2.2⟩
  rw [nsmul_eq_mul, mul_one]
  refine add_le_add (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) ?_
  have : 2 ^ 47 * |scalEx H rg.1 l| ≤ 2 ^ 47 * scalExB HB b.1 l := by gcongr
  calc (n : ℝ) * (2 ^ 47 * |scalEx H rg.1 l|) ≤ n * (2 ^ 47 * scalExB HB b.1 l) := by gcongr
    _ = _ := by ring

/-- A dominating group program bounds the exact family-series ℓ¹ size using its scalar majorant and
the rounded-family absolute sum enlarged by one half per coefficient. -/
theorem evGroupX_le {n : ℕ} {H HB : ℕ → ℕ → ℝ} {rg : RGroup} {b : BGroup}
    (hfam : rg.2 = b.2) (hd : TermsDom rg.1 b.1) (hF : b.2 < 12)
    (hn : evenKernel.famLen b.2 = n) (hb : ∀ l < 150, ∀ t ∈ b.1, |H t.2 l| ≤ HB t.2 l) :
    ∑ u ∈ range n, ∑ l ∈ range 150,
        |scalEx H rg.1 l| * |evFamExactAt rg.2 l (2 * u + evFamPar rg.2)| ≤
      evGroupXB n HB b := by
  rw [sum_comm]
  unfold evGroupXB
  refine sum_le_sum fun l hl ↦ ?_
  have hl' := mem_range.mp hl
  rw [← mul_sum, hfam]
  have hX0 : 0 ≤ scalExB HB b.1 l :=
    scalExB_nonneg fun t ht ↦ (abs_nonneg _).trans (hb l hl' t ht)
  refine mul_le_mul (abs_scalEx_le_scalExB hd (hb l hl')) ?_ (sum_nonneg fun _ _ ↦ abs_nonneg _)
    hX0
  have hu : ∀ u, |evFamExactAt b.2 l (2 * u + evFamPar b.2)| ≤
      (|(evFamRowInt b.2 l (2 * u + evFamPar b.2) : ℝ)| + 1 / 2) / 2 ^ 52 := by
    intro u
    have h := abs_evFamRowInt_sub_le hF hl' (2 * u + evFamPar b.2)
    rw [le_div_iff₀ (by positivity)]
    have h3 := abs_sub_abs_le_abs_sub (2 ^ 52 * evFamExactAt b.2 l (2 * u + evFamPar b.2))
      (evFamRowInt b.2 l (2 * u + evFamPar b.2) : ℝ)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52), abs_sub_comm] at h3
    have h4 := h3.trans h
    rw [mul_comm]
    linarith
  calc ∑ u ∈ range n, |evFamExactAt b.2 l (2 * u + evFamPar b.2)|
      ≤ ∑ u ∈ range n, (|(evFamRowInt b.2 l (2 * u + evFamPar b.2) : ℝ)| + 1 / 2) / 2 ^ 52 :=
        sum_le_sum fun u _ ↦ hu u
    _ = _ := by
        rw [← sum_div, sum_add_distrib, ← hn, sum_abs_evFamRowInt_eq_num hF hl', sum_const,
          card_range, hn, nsmul_eq_mul]
        push_cast
        ring

/-! ### The two series quantities from the bound programs -/

/-- For each of the sixteen series, termwise program domination and bounds on the referenced stage
values and errors give a sum of group majorants for its ℓ¹ error. -/
theorem evSeriesErrL1_le_B {H δ HB DB : ℕ → ℕ → ℝ} {κ ε : ℕ → ℝ} {p : ℕ}
    (hp : p < 16) (hdom : ProgDom (evFieldProgramR κ ε p) (evFieldProgB p))
    (hb : ∀ g ∈ evFieldProgB p, ∀ l < 150, ∀ t ∈ g.1,
      |H t.2 l| ≤ HB t.2 l ∧ 0 ≤ δ t.2 l ∧ δ t.2 l ≤ DB t.2 l) :
    evSeriesErrL1 H δ κ ε p ≤ ((evFieldProgB p).map (evGroupL1B (evFLen p) HB DB)).sum := by
  unfold evSeriesErrL1 evSeriesErr
  rw [sum_list_map_comm]
  exact forall₂_sum_le hdom fun rg b hr hmem ↦
    let hs := evFieldProgB_shape p hp b hmem
    evGroupL1_le hr.1 hr.2 hs.1 hs.2.1 (hb b hmem)

/-- For each of the sixteen series, a dominating program and stage magnitude bounds give a sum of
group majorants for the exact series ℓ¹ size. -/
theorem evSeriesAbs_le_B {H HB : ℕ → ℕ → ℝ} {κ ε : ℕ → ℝ} {p : ℕ}
    (hp : p < 16) (hdom : ProgDom (evFieldProgramR κ ε p) (evFieldProgB p))
    (hb : ∀ g ∈ evFieldProgB p, ∀ l < 150, ∀ t ∈ g.1, |H t.2 l| ≤ HB t.2 l) :
    evSeriesAbs H κ p ≤ ((evFieldProgB p).map (evGroupXB (evFLen p) HB)).sum := by
  calc evSeriesAbs H κ p
      ≤ ∑ u ∈ range (evFLen p), ((evFieldProgramR κ ε p).map fun g ↦ ∑ l ∈ range 150,
          |scalEx H g.1 l| * |evFamExactAt g.2 l (2 * u + evFamPar g.2)|).sum := by
        refine sum_le_sum fun u _ ↦ ?_
        rw [evSeriesEx_eq H κ ε hp u]
        refine abs_list_sum_le _ _ _ fun g _ ↦ ?_
        exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun l _ ↦ abs_mul _ _))
    _ = ((evFieldProgramR κ ε p).map fun g ↦ ∑ u ∈ range (evFLen p), ∑ l ∈ range 150,
          |scalEx H g.1 l| * |evFamExactAt g.2 l (2 * u + evFamPar g.2)|).sum :=
        sum_list_map_comm _ _ _
    _ ≤ _ := forall₂_sum_le hdom fun rg b hr hmem ↦
        let hs := evFieldProgB_shape p hp b hmem
        evGroupX_le hr.1 hr.2 hs.1 hs.2.1 (hb b hmem)

/-! ### Natural numbers of the bounds -/

/-- With even-stage magnitude and error numerators over `2^33` and `2^12`, the scalar error majorant
has denominator `2^115`, including its half-unit rounding term. -/
theorem scalErrB_even (HN DN : ℕ → ℕ → ℕ) (bs : List ((ℕ × ℕ) × ℕ)) (l : ℕ) :
    scalErrB 83 (fun v l ↦ (HN v l : ℝ) / 2 ^ 33) (fun v l ↦ (DN v l : ℝ) / 2 ^ 12) bs l =
      ((2 ^ 114 + resScalErrNat (fun v ↦ HN v l) (fun v ↦ DN v l) bs : ℕ) : ℝ) / 2 ^ 115 := by
  unfold scalErrB
  beta_reduce
  rw [scalErr_inner 83 (fun v ↦ HN v l) (fun v ↦ DN v l) (fun v ↦ (HN v l : ℝ) / 2 ^ 33)
    (fun v ↦ (DN v l : ℝ) / 2 ^ 12) (1 / 2 ^ 32)
    (fun v ↦ by ring) (fun v ↦ by ring)]
  push_cast
  ring

/-- With stage magnitude numerators over `2^33` and coefficient majorants over `2^20`, the exact
scalar majorant has denominator `2^53`. -/
theorem scalExB_even (HN : ℕ → ℕ → ℕ) (bs : List ((ℕ × ℕ) × ℕ)) (l : ℕ) :
    scalExB (fun v l ↦ (HN v l : ℝ) / 2 ^ 33) bs l =
      (resScalExNat (fun v ↦ HN v l) bs : ℝ) / 2 ^ 53 := by
  unfold scalExB
  beta_reduce
  rw [scalEx_inner (fun v ↦ HN v l) (fun v ↦ (HN v l : ℝ) / 2 ^ 33) (1 / 2 ^ 53) (fun v ↦ by ring)]
  ring

/-- The numerator over `2^115` of the bound of an even field group at the column `l`. -/
def evFieldL1Term (HN DN : ℕ → ℕ → ℕ) (n : ℕ) (g : BGroup) (l : ℕ) : ℕ :=
  (2 ^ 114 + resScalErrNat (fun v ↦ HN v l) (fun v ↦ DN v l) g.1) * evFamAbsNum g.2 l +
    2 ^ 109 * n * resScalExNat (fun v ↦ HN v l) g.1

/-- The numerator over `2^106` of the size bound of an even field group at the column `l`. -/
def evFieldXTerm (HN : ℕ → ℕ → ℕ) (n : ℕ) (g : BGroup) (l : ℕ) : ℕ :=
  resScalExNat (fun v ↦ HN v l) g.1 * (2 * evFamAbsNum g.2 l + n)

/-- The even group ℓ¹ error majorant is exactly the natural sum of its 150 column numerators divided
by `2^115`. -/
theorem evGroupL1B_nat (HN DN : ℕ → ℕ → ℕ) (n : ℕ) (g : BGroup) :
    evGroupL1B n (fun v l ↦ (HN v l : ℝ) / 2 ^ 33) (fun v l ↦ (DN v l : ℝ) / 2 ^ 12) g =
      (natSum 150 (evFieldL1Term HN DN n g) : ℝ) / 2 ^ 115 := by
  unfold evGroupL1B
  rw [natSum_eq_sum, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [scalErrB_even, scalExB_even, evFieldL1Term]
  push_cast
  ring

/-- The even group ℓ¹ size majorant is exactly the natural sum of its 150 column numerators divided
by `2^106`. -/
theorem evGroupXB_nat (HN : ℕ → ℕ → ℕ) (n : ℕ) (g : BGroup) :
    evGroupXB n (fun v l ↦ (HN v l : ℝ) / 2 ^ 33) g =
      (natSum 150 (evFieldXTerm HN n g) : ℝ) / 2 ^ 106 := by
  unfold evGroupXB
  rw [natSum_eq_sum, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [scalExB_even, evFieldXTerm]
  push_cast
  ring

/-- The numerator over `2^115` of the bound of `evSeriesErrL1` of the series `p` of the field
`a`. -/
def evSL1Nat (a p : ℕ) : ℕ :=
  ((evFieldProgB p).map fun g ↦
    natSum 150 (evFieldL1Term (evStageAbsNum a) (evStageErrNum a) (evFLen p) g)).sum

/-- The numerator over `2^106` of the bound of `evSeriesAbs` of the series `p` of the field
`a`. -/
def evXANat (a p : ℕ) : ℕ :=
  ((evFieldProgB p).map fun g ↦ natSum 150 (evFieldXTerm (evStageAbsNum a) (evFLen p) g)).sum

/-! ### The bounds at the nodes -/

/-- The exact first stage of the field `a` at the node `j`, at the scale `2^16`. -/
noncomputable abbrev evH (a j : ℕ) : ℕ → ℕ → ℝ := fun v l ↦ evStageReal a v l (evBeta j) / 2 ^ 21

/-- Its error bound. -/
noncomputable abbrev evδ (a : ℕ) : ℕ → ℕ → ℝ := fun v l ↦ evStageErr a v l

/-- The exact even node constants at the node `j`. -/
noncomputable abbrev evκ (j : ℕ) : ℕ → ℝ := fun n ↦ evNodeConstReal n (evBeta j)

/-- For stored fields, all seventeen rescaled first-stage values in 150 columns are bounded by
`evStageAbsNum / 2^33` at every node. -/
theorem abs_evH_le {a : ℕ} (ha : a < 19) (j : ℕ) {v l : ℕ} (hv : v < 17) (hl : l < 150) :
    |evH a j v l| ≤ (evStageAbsNum a v l : ℝ) / 2 ^ 33 := by
  have h := abs_evStageReal_le_num ha hv hl (evBeta j)
  simp only [evH, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 21)]
  calc |evStageReal a v l (evBeta j)| / 2 ^ 21
      ≤ (evStageAbsNum a v l : ℝ) / 2 ^ 12 / 2 ^ 21 := by gcongr
    _ = _ := by ring

section Node

variable {j : ℕ} (hj : j ≤ 1806)
include hj

/-- **The `ℓ¹` errors of the even field series.** -/
theorem evSeriesErrL1_le_nat {a : ℕ} (ha : a < 19) {p : ℕ} (hp : p < 16) :
    evSeriesErrL1 (evH a j) (evδ a) (evκ j) evNcErr p ≤ (evSL1Nat a p : ℝ) / 2 ^ 115 := by
  refine (evSeriesErrL1_le_B hp
    (HB := fun v l ↦ (evStageAbsNum a v l : ℝ) / 2 ^ 33)
    (DB := fun v l ↦ (evStageErrNum a v l : ℝ) / 2 ^ 12)
    (evFieldProgramR_dom (evNodeConstReal_le_evKN hj) evNcErr_le_evEN hp)
    fun g hg l hl t ht ↦ ⟨abs_evH_le ha j ((evFieldProgB_shape p hp g hg).2.2 t ht) hl,
      evStageErr_nonneg _ _ _,
      evStageErr_le_num ha ((evFieldProgB_shape p hp g hg).2.2 t ht) hl⟩).trans (le_of_eq ?_)
  rw [evSL1Nat]
  exact list_sum_map_div_cast _ _ _ _ fun g ↦ evGroupL1B_nat _ _ _ g

/-- **The `ℓ¹` sizes of the even field series.** -/
theorem evSeriesAbs_le_nat {a : ℕ} (ha : a < 19) {p : ℕ} (hp : p < 16) :
    evSeriesAbs (evH a j) (evκ j) p ≤ (evXANat a p : ℝ) / 2 ^ 106 := by
  refine (evSeriesAbs_le_B (ε := evNcErr) hp
    (HB := fun v l ↦ (evStageAbsNum a v l : ℝ) / 2 ^ 33)
    (evFieldProgramR_dom (evNodeConstReal_le_evKN hj) evNcErr_le_evEN hp)
    fun g hg l hl t ht ↦ abs_evH_le ha j ((evFieldProgB_shape p hp g hg).2.2 t ht) hl).trans
    (le_of_eq ?_)
  rw [evXANat]
  exact list_sum_map_div_cast _ _ _ _ fun g ↦ evGroupXB_nat _ _ g

end Node

/-! ### The row bound -/

/-- **`evRowL1` is monotone** in its four arguments on the series and combinations it reads. -/
theorem evRowL1_mono {k : ℕ} {s s' x x' c c' A A' : ℕ → ℝ}
    (hs : ∀ p < 16, s p ≤ s' p) (hx : ∀ p < 16, x p ≤ x' p) (hc : ∀ g < 14, c g ≤ c' g)
    (hA : ∀ g < 14, A g ≤ A' g) (hs' : ∀ p < 16, 0 ≤ s' p) (hx' : ∀ p < 16, 0 ≤ x' p)
    (hc0 : ∀ g < 14, 0 ≤ c g) (hA0 : ∀ g < 14, 0 ≤ A g) :
    evRowL1 k s x c A ≤ evRowL1 k s' x' c' A' := by
  unfold evRowL1
  refine add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add (List.sum_le_sum fun t ht ↦ ?_)
    (List.sum_le_sum fun p hp ↦ hs p (onlyTerms_lt k p hp))) (by positivity))
  obtain ⟨hp, hg⟩ := prodTerms_lt k t ht
  have h1 := hs' _ hp
  have h2 := hx' _ hp
  have h3 := hc0 _ hg
  have h4 := hA0 _ hg
  refine add_le_add (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    (mul_le_mul ?_ (hc _ hg) h3 (by positivity))
  · exact add_le_add le_rfl (div_le_div_of_nonneg_right (hs _ hp) (by positivity))
  · exact add_le_add (mul_le_mul_of_nonneg_left (hA _ hg) (by positivity)) (hc _ hg)
  · exact mul_le_mul_of_nonneg_left (hx _ hp) (by positivity)

/-- The numerator over `2^551` of `evRowL1` at numerators over `2^115`, `2^106`, `2^260` and
`2^205`. -/
def evRowL1Nat (k : ℕ) (sN xN cN aN : ℕ → ℕ) : ℕ :=
  2 ^ 502 * evRLen k + ((prodTerms k).map fun t ↦ (2 ^ 174 * evFLen t.1 + sN t.1) *
      (2 ^ 110 * aN t.2 + cN t.2) + 2 ^ 109 * xN t.1 * cN t.2).sum +
    2 ^ 320 * ((onlyTerms k).map sN).sum

/-- Substituting the four dyadic series/combination bounds into the residual-row budget produces
exactly its natural numerator over `2^551`, including final coefficient rounding. -/
theorem evRowL1_nat (k : ℕ) (sN xN cN aN : ℕ → ℕ) :
    evRowL1 k (fun p ↦ (sN p : ℝ) / 2 ^ 115) (fun p ↦ (xN p : ℝ) / 2 ^ 106)
      (fun g ↦ (cN g : ℝ) / 2 ^ 260) (fun g ↦ (aN g : ℝ) / 2 ^ 205) =
      (evRowL1Nat k sN xN cN aN : ℝ) / 2 ^ 551 := by
  unfold evRowL1 evRowL1Nat
  rw [list_sum_map_div_cast (prodTerms k) _ (fun t ↦ (2 ^ 174 * evFLen t.1 + sN t.1) *
      (2 ^ 110 * aN t.2 + cN t.2) + 2 ^ 109 * xN t.1 * cN t.2) (2 ^ 435) ?_,
    list_sum_map_div_cast (onlyTerms k) _ sN (2 ^ 115) fun p ↦ rfl]
  · push_cast
    ring
  · intro t
    push_cast
    ring

end NavierStokes.Nonuniqueness.EvenResidual
