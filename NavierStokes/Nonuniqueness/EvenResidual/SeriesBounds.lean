/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.FamilyValues
public import NavierStokes.Nonuniqueness.EvenResidual.NodeConstBounds
public import NavierStokes.Nonuniqueness.EvenResidual.StageBounds

/-!
# The field series of the even kernel against exact series

At a node whose coefficient sums and field guards pass, every even field series meets its
specification (`evenKernel_seriesSpec`), so slot `u + 1` of the series `p` is, exactly, the sum over
its groups of the scalars rounded from `2^83` times the stored family rows
(`signedSlot_evFieldSeriesOf_eq`). Given real data `H` with `|stageVal - 2^83 H| ≤ δ` and node
constants within `ε n` of `2^48 κ n`, the series is within `evSeriesErr` of `2^100` times the
exact series `evSeriesEx` (the same program on `H`, the exact coefficients `evFieldProgramEx κ` and
the exact family rows) (`abs_evFieldSeries_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant

/-! ### The series meet their specification at a node -/

/-- The vectors and the family of every group of the even field series `p` at the node `j`. -/
def evFieldShape (j p : ℕ) : List (List ℕ × ℕ) :=
  (evFieldProgram evenKernel j p).map fun g ↦ (g.1.map Prod.snd, g.2)

private theorem evFieldShape_const (j : ℕ) {p : ℕ} (hp : p < 16) :
    evFieldShape j p = evFieldShape 0 p := by
  interval_cases p <;> simp [evFieldShape, evFieldProgram]

private theorem evFieldShape_check : ∀ p < 16, (evFieldShape 0 p).length ≤ 3 ∧
    ∀ s ∈ evFieldShape 0 p, s.2 < 12 ∧ (∀ v ∈ s.1, v < 17) ∧
      evenKernel.famLen s.2 = evenKernel.famLen ((evFieldShape 0 p).headD ([], 0)).2 := by
  decide +kernel

/-- Every even field program has at most three groups, valid vector and family indices, and
a common family length. This includes the fallback program for indices above `14`. -/
theorem evFieldProgram_shape (j : ℕ) {p : ℕ} :
    (evFieldProgram evenKernel j p).length ≤ 3 ∧
      ∀ g ∈ evFieldProgram evenKernel j p, g.2 < 12 ∧ (∀ c ∈ g.1, c.2 < 17) ∧
        evenKernel.famLen g.2 = evenKernel.famLen (evSeriesFam evenKernel j p) := by
  by_cases hp : p < 16
  · obtain ⟨hlen, hs⟩ := evFieldShape_check p hp
    rw [← evFieldShape_const j hp] at hlen hs
    have hhead : ((evFieldShape j p).headD ([], 0)).2 = evSeriesFam evenKernel j p := by
      unfold evFieldShape evSeriesFam
      cases evFieldProgram evenKernel j p <;> rfl
    rw [hhead] at hs
    refine ⟨by simpa [evFieldShape] using hlen, fun g hg ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hs _ (List.mem_map_of_mem (f := fun g ↦ (g.1.map Prod.snd, g.2)) hg)
    exact ⟨h1, fun c hc ↦ h2 _ (List.mem_map_of_mem hc), h3⟩
  · have hbeq : ∀ q < 15, Nat.beq p q = false := fun q hq ↦
      beq_false_of_ne (show p ≠ q from by omega)
    simp [evFieldProgram, evSeriesFam, hbeq]

/-- A successful coefficient guard bounds the absolute integer coefficient sum of
each group in the sixteen even-field programs by `2^54`. -/
theorem evCoefAbsSum_le_of_evCoefsOK {j : ℕ} (h : evCoefsOK evenKernel j = true) {p : ℕ}
    (hp : p < 16) {g : ResidualKernel.PassGroup} (hg : g ∈ evFieldProgram evenKernel j p) :
    ResidualKernel.coefAbsSum g.1 ≤ 2 ^ 54 := by
  simp only [evCoefsOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact Nat.le_of_ble_eq_true ((h.1 p hp).1 g hg)

/-- **The even field series** at a node `j` whose coefficient sums and field guards pass. -/
theorem evenKernel_seriesSpec {pst : ℕ → ℕ} {j : ℕ} (hok : evCoefsOK evenKernel j = true)
    {a p : ℕ} (hg : evFieldGuards evenRows (fun v ↦ evStage1 evenKernel v j) pst a j = true)
    (hp : p < 16) :
    EvSeriesSpec evenKernel (fun v ↦ evStage1 evenKernel v j) a j p := by
  obtain ⟨hlen, hsh⟩ := evFieldProgram_shape (p := p) j
  unfold evFieldGuards at hg
  rw [Bool.and_eq_true, Bool.and_eq_true] at hg
  have hscal := List.all_eq_true.mp hg.1.1 p (List.mem_range.mpr hp)
  refine ⟨hlen, fun g hgm ↦ (hsh g hgm).2.2, fun g hgm ↦ evenKernel_famSpec (hsh g hgm).1,
    fun g hgm ↦ ⟨(hsh g hgm).2.1, evCoefAbsSum_le_of_evCoefsOK hok hp hgm, fun l hl ↦ ?_⟩⟩
  have hgs := List.all_eq_true.mp hscal g hgm
  have hS : evGroupScalars evenKernel (fun v ↦ evStage1 evenKernel v j) a g.1 <
      2 ^ (evenKernel.Ws * evenKernel.L) :=
    ResidualKernel.packedRoundComb_lt _ _ _ _ _ _ (by norm_num [evenKernel])
  have h := abs_slot_sub_of_evScalarGuard hS hgs hl
  rw [← evGroupScal_eq evenKernel_paramSpec (hsh g hgm).2.1
    (evCoefAbsSum_le_of_evCoefsOK hok hp hgm) hl]
  exact h

/-! ### The series as integers -/

/-- For the sixteen specified even-field programs, the family selected by the head
group has the prescribed program length `evFLen`. -/
theorem evSeriesFam_famLen (j : ℕ) {p : ℕ} (hp : p < 16) :
    evenKernel.famLen (evSeriesFam evenKernel j p) = evFLen p := by
  interval_cases p <;> rfl

/-- The scalar of an even-field group is the common integer rounding of its weighted
stage-value sum by 83 bits. -/
theorem evGroupScal_eq_roundShift (st : ℕ → ℕ) (a : ℕ) (cs : List (ℤ × ℕ)) (l : ℕ) :
    evGroupScal evenKernel st a cs l =
      roundShift 83 ((cs.map fun c ↦ c.1 * evStageVal evenKernel st a c.2 l).sum) := by
  unfold evGroupScal roundShift
  push_cast
  rfl

/-- **The even field series as integers.** Slot `u + 1` of the field series `p` is the sum over
its groups of the rounded scalars times the stored rows. -/
theorem signedSlot_evFieldSeriesOf_eq {st : ℕ → ℕ} {a j p : ℕ}
    (hS : EvSeriesSpec evenKernel st a j p) (hp : p < 16) {u : ℕ} (hu : u < evFLen p) :
    signedSlot 160 (u + 1) (evFieldSeriesOf evenKernel st a j p) =
      ((evFieldProgram evenKernel j p).map fun g ↦ ∑ l ∈ range 150,
        roundShift 83 ((g.1.map fun c ↦ c.1 * evStageVal evenKernel st a c.2 l).sum) *
          evFamRowInt g.2 l (2 * u + evFamPar g.2)).sum := by
  have hfl := evSeriesFam_famLen j hp
  rw [show (160 : ℕ) = evenKernel.W from rfl,
    signedSlot_evFieldSeriesOf evenKernel_paramSpec hS (by omega)]
  unfold evGroupSum
  refine congrArg List.sum (List.map_congr_left fun g hg ↦ ?_)
  obtain ⟨hg12, -, hgl⟩ := (evFieldProgram_shape (p := p) j).2 g hg
  refine sum_congr rfl fun l hl ↦ ?_
  rw [show evenKernel.W = 160 from rfl,
    evenKernel_famSlot hg12 (show l < 150 from mem_range.mp hl) (by rw [hgl, hfl]; exact hu),
    evGroupScal_eq_roundShift]

/-! ### The even field program on exact coefficients -/

/-- The field program of `evFieldProgram j p` on the exact node constants `κ`: the same groups,
vectors and families, every coefficient `c` replaced by its exact value `c'` with `c ≈ 2^48 c'`. -/
def evFieldProgramEx (κ : ℕ → ℝ) (p : ℕ) : List (List (ℝ × ℕ) × ℕ) :=
  cond (Nat.beq p 0) ([([(κ 4, 0), (κ 5, 1), (2 ^ 12 * κ 6, 2), (-2 * κ 13, 3), (κ 13, 7)], 0),
      ([(-κ 13, 3)], 9), ([(-1, 14)], 7)]) <|
  cond (Nat.beq p 1) ([([(1, 0)], 0)]) <|
  cond (Nat.beq p 2) ([([(κ 1, 1), (-κ 0, 0)], 0)]) <|
  cond (Nat.beq p 3) ([([(κ 4, 4), (κ 5, 5), (2 ^ 12 * κ 6, 6)], 1),
      ([(-κ 13, 7), (4 * κ 13, 3)], 10), ([(-1, 15)], 11)]) <|
  cond (Nat.beq p 4) ([([(1, 4)], 1)]) <|
  cond (Nat.beq p 5) ([([(κ 1, 5), (-κ 0, 4)], 1)]) <|
  cond (Nat.beq p 6) ([([(2, 0)], 10)]) <|
  cond (Nat.beq p 7) ([([(1, 4)], 2)]) <|
  cond (Nat.beq p 8) ([([(κ 4, 8), (κ 5, 9), (2 ^ 12 * κ 6, 10), (-1, 16)], 3)]) <|
  cond (Nat.beq p 9) ([([(κ 13, 11)], 4)]) <|
  cond (Nat.beq p 10) ([([(1, 8)], 3)]) <|
  cond (Nat.beq p 11) ([([(κ 1, 9), (-κ 0, 8)], 3)]) <|
  cond (Nat.beq p 12) ([([(1, 8)], 5)]) <|
  cond (Nat.beq p 13) ([([(1, 8)], 6)]) <|
  cond (Nat.beq p 14) ([([(κ 10, 12), (-κ 11, 13)], 7)]) <|
  [([(κ 12, 13)], 8)]

/-- The error bounds of the coefficients of `evFieldProgram j p` against `2^48` times those of
`evFieldProgramEx κ p`, group by group. -/
def evFieldProgramErr (ε : ℕ → ℝ) (p : ℕ) : List (List ℝ) :=
  cond (Nat.beq p 0) ([[ε 4, ε 5, 2 ^ 12 * ε 6, 2 * ε 13, ε 13], [ε 13], [0]]) <|
  cond (Nat.beq p 1) ([[0]]) <|
  cond (Nat.beq p 2) ([[ε 1, ε 0]]) <|
  cond (Nat.beq p 3) ([[ε 4, ε 5, 2 ^ 12 * ε 6], [ε 13, 4 * ε 13], [0]]) <|
  cond (Nat.beq p 4) ([[0]]) <|
  cond (Nat.beq p 5) ([[ε 1, ε 0]]) <|
  cond (Nat.beq p 6) ([[0]]) <|
  cond (Nat.beq p 7) ([[0]]) <|
  cond (Nat.beq p 8) ([[ε 4, ε 5, 2 ^ 12 * ε 6, 0]]) <|
  cond (Nat.beq p 9) ([[ε 13]]) <|
  cond (Nat.beq p 10) ([[0]]) <|
  cond (Nat.beq p 11) ([[ε 1, ε 0]]) <|
  cond (Nat.beq p 12) ([[0]]) <|
  cond (Nat.beq p 13) ([[0]]) <|
  cond (Nat.beq p 14) ([[ε 10, ε 11]]) <|
  [[ε 12]]

/-- The even field program `p` on exact coefficients with their error bounds. -/
def evFieldProgramR (κ ε : ℕ → ℝ) (p : ℕ) : List RGroup :=
  zipProg (evFieldProgramEx κ p) (evFieldProgramErr ε p)

/-- Discarding the error radii from the real coefficient programs recovers exactly
the corresponding sixteen exact even-field programs. -/
theorem evFieldProgramR_proj (κ ε : ℕ → ℝ) {p : ℕ} (hp : p < 16) :
    (evFieldProgramR κ ε p).map (fun g ↦ (g.1.map fun t ↦ (t.1.1, t.2), g.2)) =
      evFieldProgramEx κ p := by
  interval_cases p <;> rfl

/-- **The coefficients of the even field program.** -/
theorem evFieldProgram_approx {j : ℕ} {κ ε : ℕ → ℝ}
    (hκ : ∀ n < 14, |(evNodeConst evenKernel j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n) {p : ℕ}
    (hp : p < 16) : ProgApprox (evFieldProgram evenKernel j p) (evFieldProgramR κ ε p) := by
  have h : ∀ n < 14, (evNodeConst evenKernel j n : ℝ) - 2 ^ 48 * κ n ≤ ε n ∧
      -ε n ≤ (evNodeConst evenKernel j n : ℝ) - 2 ^ 48 * κ n := fun n hn ↦ by
    have := abs_le.mp (hκ n hn); exact ⟨this.2, this.1⟩
  obtain ⟨h0, h0'⟩ := h 0 (by norm_num)
  obtain ⟨h1, h1'⟩ := h 1 (by norm_num)
  obtain ⟨h4, h4'⟩ := h 4 (by norm_num)
  obtain ⟨h5, h5'⟩ := h 5 (by norm_num)
  obtain ⟨h6, h6'⟩ := h 6 (by norm_num)
  obtain ⟨h10, h10'⟩ := h 10 (by norm_num)
  obtain ⟨h11, h11'⟩ := h 11 (by norm_num)
  obtain ⟨h12, h12'⟩ := h 12 (by norm_num)
  obtain ⟨h13, h13'⟩ := h 13 (by norm_num)
  interval_cases p <;>
    simp only [ProgApprox, TermsApprox, evFieldProgram, Nat.beq_refl, Nat.reducePow,
      Nat.cast_ofNat, Int.reduceNeg, Int.reduceMul, cond_eq_ite, Nat.beq_eq, OfNat.zero_ne_ofNat,
      ↓reduceIte, zero_ne_one, evFieldProgramR, zipProg, evFieldProgramEx, evFieldProgramErr,
      List.zipWith_cons_cons, List.zipWith_nil_right, List.forall₂_cons, Int.cast_mul,
      Int.cast_ofNat, true_and, List.forall₂_nil_right_iff, and_true, Int.cast_neg, mul_neg,
      sub_neg_eq_add, mul_one, abs_nonpos_iff, OfNat.one_ne_ofNat, one_ne_zero,
      OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero,
      Nat.succ_ne_self, ge_iff_le] <;>
    (try and_intros) <;>
    first
    | (rw [abs_le]; constructor <;> linarith)
    | linarith

/-! ### The even field series -/

/-- The exact even field series `p` at the coefficient `u`: the program `evFieldProgramEx κ p` on
the real first-stage data `H` and the exact family rows. -/
def evSeriesEx (H : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (p u : ℕ) : ℝ :=
  ((evFieldProgramEx κ p).map fun g ↦ ∑ l ∈ range 150,
    (g.1.map fun c ↦ c.1 * H c.2 l).sum * evFamExactAt g.2 l (2 * u + evFamPar g.2)).sum

/-- The error bound of the even field series `p` at the coefficient `u` (scale `2^100`). -/
def evSeriesErr (H δ : ℕ → ℕ → ℝ) (κ ε : ℕ → ℝ) (p u : ℕ) : ℝ :=
  ((evFieldProgramR κ ε p).map fun g ↦ ∑ l ∈ range 150,
    (scalErr 83 H δ g.1 l * |(evFamRowInt g.2 l (2 * u + evFamPar g.2) : ℝ)| +
      2 ^ 47 * |scalEx H g.1 l| * 1)).sum

/-- Each exact even-field series is the sum over its real program groups and 150
angular modes, with the family coefficient at the required parity and frequency. -/
theorem evSeriesEx_eq (H : ℕ → ℕ → ℝ) (κ ε : ℕ → ℝ) {p : ℕ} (hp : p < 16) (u : ℕ) :
    evSeriesEx H κ p u = ((evFieldProgramR κ ε p).map fun g ↦ ∑ l ∈ range 150,
      scalEx H g.1 l * evFamExactAt g.2 l (2 * u + evFamPar g.2)).sum := by
  rw [evSeriesEx, ← evFieldProgramR_proj κ ε hp, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun g _ ↦ ?_)
  simp only [Function.comp_apply, scalEx, List.map_map]
  rfl

/-- The groups of the exact even field program: vectors below `17`, families below `12`. -/
theorem evFieldProgramR_shape {j : ℕ} {κ ε : ℕ → ℝ}
    (hκ : ∀ n < 14, |(evNodeConst evenKernel j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n) {p : ℕ}
    (hp : p < 16) {rg : RGroup} (hrg : rg ∈ evFieldProgramR κ ε p) :
    (∀ r ∈ rg.1, r.2 < 17 ∧ 0 ≤ r.1.2) ∧ rg.2 < 12 := by
  obtain ⟨g, hg, hf, ht⟩ := (evFieldProgram_approx hκ hp).mem hrg
  obtain ⟨hg12, hgv, -⟩ := (evFieldProgram_shape (p := p) j).2 g hg
  refine ⟨fun r hr ↦ ?_, hf ▸ hg12⟩
  obtain ⟨⟨c, hc, hcr⟩, he⟩ := ht.mem hr
  exact ⟨hcr ▸ hgv c hc, he⟩

/-- **The even field series against the exact series.** Slot `u + 1` of the field series `p` is
within `evSeriesErr` of `2^100 · evSeriesEx`. -/
theorem abs_evFieldSeries_sub_le {st : ℕ → ℕ} {a j p : ℕ}
    (hS : EvSeriesSpec evenKernel st a j p) (hp : p < 16) {H δ : ℕ → ℕ → ℝ}
    (hH : ∀ v < 17, ∀ l < 150,
      |(evStageVal evenKernel st a v l : ℝ) - 2 ^ 83 * H v l| ≤ δ v l)
    {κ ε : ℕ → ℝ} (hκ : ∀ n < 14, |(evNodeConst evenKernel j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n)
    {u : ℕ} (hu : u < evFLen p) :
    |(signedSlot 160 (u + 1) (evFieldSeriesOf evenKernel st a j p) : ℝ) -
        2 ^ 100 * evSeriesEx H κ p u| ≤ evSeriesErr H δ κ ε p u := by
  rw [signedSlot_evFieldSeriesOf_eq hS hp hu, evSeriesEx_eq H κ ε hp]
  exact abs_progSum_sub_le (evFieldProgram_approx hκ hp) (by norm_num) 150
    (fun v l ↦ evStageVal evenKernel st a v l) H δ
    (fun f l ↦ evFamRowInt f l (2 * u + evFamPar f))
    (fun f l ↦ evFamExactAt f l (2 * u + evFamPar f))
    (fun _ _ ↦ 1)
    (fun rg hrg l hl r hr ↦ hH _ ((evFieldProgramR_shape hκ hp hrg).1 r hr).1 l hl)
    (fun rg hrg l hl ↦ by
      have := abs_evFamRowInt_sub_le (evFieldProgramR_shape hκ hp hrg).2 hl
        (2 * u + evFamPar rg.2)
      linarith)

end NavierStokes.Nonuniqueness.EvenResidual
