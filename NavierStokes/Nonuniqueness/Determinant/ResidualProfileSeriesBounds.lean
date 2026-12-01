/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualSeriesBounds

/-!
# The profile series of the residual kernel against exact series

A profile series is one pass: the coefficients (node constants at `2^48`) on the profile
first-stage values `pstageVal`, rounded from `2^194` to scalars at `2^48`, combined with the rows
of a profile family (`resRowInt (11 + f)`, at `2^52`). With real data `HA v l` within `δA` of
`pstageVal / 2^194` and the node constants within `ε` of `2^48 κ`, slot `u + 1` of the profile
series `p` is within `profSeriesErr` of `2^100 · profSeriesEx` (`abs_profSeries_sub_le`), and in
`ℓ¹` within `profSeriesErrL1` (`sum_abs_profSeries_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset

/-- The profile program of `profProgram j p` on the exact node constants `κ`. -/
def profProgramEx (κ : ℕ → ℝ) (p : ℕ) : List (ℝ × ℕ) × ℕ :=
  cond (Nat.beq p 0) (([(κ 2, 0)], 0)) <|
  cond (Nat.beq p 1) (([(κ 3, 2)], 2)) <|
  cond (Nat.beq p 2) (([(-κ 3, 0)], 1)) <|
  cond (Nat.beq p 3) (([(κ 3, 4)], 4)) <|
  cond (Nat.beq p 4) (([(κ 8, 1), (-κ 9, 0)], 0)) <|
  cond (Nat.beq p 5) (([(κ 8, 3), (-κ 9, 2)], 2)) <|
  cond (Nat.beq p 6) (([(κ 3, 2)], 3)) <|
  cond (Nat.beq p 7) (([(κ 3, 0)], 0)) <|
  cond (Nat.beq p 8) (([(κ 3, 4)], 6)) <|
  cond (Nat.beq p 9) (([(κ 8, 5), (-κ 9, 4)], 4)) <|
  ([(κ 3, 4)], 5)

/-- The error bounds of the coefficients of `profProgram j p` against `2^48` times those of
`profProgramEx κ p`. -/
def profProgramErr (ε : ℕ → ℝ) (p : ℕ) : List ℝ :=
  cond (Nat.beq p 0) [ε 2] <|
  cond (Nat.beq p 4 || Nat.beq p 5 || Nat.beq p 9) [ε 8, ε 9] <|
  [ε 3]

/-- The profile program `p` on exact coefficients with their error bounds. -/
def profProgramR (κ ε : ℕ → ℝ) (p : ℕ) : RGroup :=
  (List.zipWith (fun t s ↦ ((t.1, s), t.2)) (profProgramEx κ p).1 (profProgramErr ε p),
    (profProgramEx κ p).2)

/-- For the eleven profile series, removing error annotations preserves every exact coefficient and
vector index in the profile program. -/
theorem profProgramR_proj (κ ε : ℕ → ℝ) {p : ℕ} (hp : p < 11) :
    ((profProgramR κ ε p).1.map fun t ↦ (t.1.1, t.2)) = (profProgramEx κ p).1 := by
  interval_cases p <;> rfl

/-- Annotating profile coefficients with error allowances leaves the selected angular family
unchanged, for every series selector. -/
theorem profProgramR_fam (κ ε : ℕ → ℝ) (p : ℕ) : (profProgramR κ ε p).2 = (profProgramEx κ p).2 :=
  rfl

/-- Each of the eleven profile programs selects one of seven valid profile families of the compact
length required by its series. -/
theorem profProgramEx_fam (κ : ℕ → ℝ) {p : ℕ} (hp : p < 11) :
    (profProgramEx κ p).2 < 7 ∧ resFamLen (11 + (profProgramEx κ p).2) = ResidualRows.pLen p := by
  interval_cases p <;> exact ⟨by simp [profProgramEx], rfl⟩

/-- **The coefficients of the profile program.** -/
theorem profProgram_approx {j : ℕ} {κ ε : ℕ → ℝ}
    (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n) {p : ℕ}
    (hp : p < 11) : (residualKernel.profProgram j p).2 = (profProgramR κ ε p).2 ∧
      TermsApprox (residualKernel.profProgram j p).1 (profProgramR κ ε p).1 := by
  have h : ∀ n < 13, (residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n ≤ ε n ∧
      -ε n ≤ (residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n := fun n hn ↦ by
    have := abs_le.mp (hκ n hn); exact ⟨this.2, this.1⟩
  obtain ⟨h2, h2'⟩ := h 2 (by norm_num)
  obtain ⟨h3, h3'⟩ := h 3 (by norm_num)
  obtain ⟨h8, h8'⟩ := h 8 (by norm_num)
  obtain ⟨h9, h9'⟩ := h 9 (by norm_num)
  interval_cases p <;>
    simp only [TermsApprox, ResidualKernel.profProgram, profProgramR, profProgramEx,
      profProgramErr, Nat.beq_refl, cond_eq_ite, Nat.beq_eq, Bool.or_eq_true, ↓reduceIte,
      OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat,
      one_ne_zero, zero_ne_one, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, Nat.succ_ne_self,
      or_self, or_false, or_true, List.zipWith_cons_cons, List.zipWith_nil_right,
      List.forall₂_cons, List.forall₂_nil_right_iff, Int.cast_neg, mul_neg, sub_neg_eq_add,
      true_and, and_true] <;>
    (try and_intros) <;>
    (rw [abs_le]; constructor <;> linarith)

/-- The singleton integer profile program approximates its exact annotated program groupwise
whenever the thirteen node constants satisfy their scale-`2^48` error bounds. -/
theorem profProgram_progApprox {j : ℕ} {κ ε : ℕ → ℝ}
    (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n) {p : ℕ}
    (hp : p < 11) : ProgApprox [residualKernel.profProgram j p] [profProgramR κ ε p] :=
  List.Forall₂.cons (profProgram_approx hκ hp) List.Forall₂.nil

/-- Every referenced term of a valid profile program uses one of the six stage vectors and has a
nonnegative coefficient-error allowance. -/
theorem profProgramR_terms {j : ℕ} {κ ε : ℕ → ℝ}
    (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n) {p : ℕ}
    (hp : p < 11) : ∀ r ∈ (profProgramR κ ε p).1, r.2 < 6 ∧ 0 ≤ r.1.2 := by
  intro r hr
  obtain ⟨⟨c, hc, hcr⟩, he⟩ := (profProgram_approx hκ hp).2.mem hr
  exact ⟨hcr ▸ (profProgram_shape j hp).2 c hc, he⟩

/-- **The profile series as integers.** -/
theorem signedSlot_profSeriesOf_eq {pst : ℕ → ℕ} {j p B : ℕ}
    (hG : residualKernel.PPassSpec pst (residualKernel.profProgram j p) B) (hp : p < 11) {u : ℕ}
    (hu : u < ResidualRows.pLen p) :
    signedSlot 160 (u + 1) (residualKernel.profSeriesOf pst j p) =
      ∑ l ∈ range 150, roundShift 194 (((residualKernel.profProgram j p).1.map fun c ↦
          c.1 * residualKernel.pstageVal pst c.2 l).sum) *
        resRowInt (11 + (residualKernel.profProgram j p).2) l
          (2 * u + resPar (11 + (residualKernel.profProgram j p).2)) := by
  obtain ⟨hf7, -⟩ := profProgram_shape j hp
  have hlen : residualKernel.pfamLen (residualKernel.profProgram j p).2 = ResidualRows.pLen p := by
    interval_cases p <;> rfl
  rw [show (160 : ℕ) = residualKernel.W from rfl,
    residualKernel.signedSlot_profSeriesOf residualKernel_pparamSpec (residualKernel_pfamSpec hf7)
      hG (by omega)]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [show residualKernel.W = 160 from rfl,
    residualKernel_pfamSlot hf7 (mem_range.mp hl) (by rw [hlen]; exact hu)]
  congr 1

/-- The exact profile series `p` at the coefficient `u`: the program `profProgramEx κ p` on the
real profile first-stage data `HA` (`pstageVal ≈ 2^194 HA`) and the exact family rows. -/
def profSeriesEx (HA : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (p u : ℕ) : ℝ :=
  ∑ l ∈ range 150, ((profProgramEx κ p).1.map fun c ↦ c.1 * HA c.2 l).sum *
    resFamExact (11 + (profProgramEx κ p).2) l (2 * u + resPar (11 + (profProgramEx κ p).2))

/-- The error bound of the profile series `p` at the coefficient `u` (scale `2^100`). -/
def profSeriesErr (HA δA : ℕ → ℕ → ℝ) (κ ε : ℕ → ℝ) (p u : ℕ) : ℝ :=
  ∑ l ∈ range 150,
    (scalErr 194 HA δA (profProgramR κ ε p).1 l *
        |(resRowInt (11 + (profProgramR κ ε p).2) l
          (2 * u + resPar (11 + (profProgramR κ ε p).2)) : ℝ)| +
      2 ^ 47 * |scalEx HA (profProgramR κ ε p).1 l| *
        nzInd (11 + (profProgramR κ ε p).2) l (2 * u + resPar (11 + (profProgramR κ ε p).2)))

/-- The `ℓ¹` error bound of the profile series `p` over its coefficients (scale `2^100`). -/
def profSeriesErrL1 (HA δA : ℕ → ℕ → ℝ) (κ ε : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ l ∈ range 150,
    (scalErr 194 HA δA (profProgramR κ ε p).1 l *
        (2 ^ 52 * famL1 (11 + (profProgramR κ ε p).2) l +
          famNnz (11 + (profProgramR κ ε p).2) l / 2) +
      2 ^ 47 * |scalEx HA (profProgramR κ ε p).1 l| * famNnz (11 + (profProgramR κ ε p).2) l)

/-- For a valid profile series, its exact value is unchanged by adding error annotations, giving the
scalar-times-family form used in the error analysis. -/
theorem profSeriesEx_eq (HA : ℕ → ℕ → ℝ) (κ ε : ℕ → ℝ) {p : ℕ} (hp : p < 11) (u : ℕ) :
    profSeriesEx HA κ p u = ∑ l ∈ range 150, scalEx HA (profProgramR κ ε p).1 l *
      resFamExact (11 + (profProgramR κ ε p).2) l
        (2 * u + resPar (11 + (profProgramR κ ε p).2)) := by
  rw [profSeriesEx, profProgramR_fam, ← profProgramR_proj κ ε hp]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [scalEx, List.map_map]
  rfl

/-- **The profile series against the exact series.** Slot `u + 1` of the profile series `p` is
within `profSeriesErr` of `2^100 · profSeriesEx`. -/
theorem abs_profSeries_sub_le {pst : ℕ → ℕ} {j p B : ℕ}
    (hG : residualKernel.PPassSpec pst (residualKernel.profProgram j p) B) (hp : p < 11)
    {HA δA : ℕ → ℕ → ℝ}
    (hHA : ∀ v < 6, ∀ l < 150, |(residualKernel.pstageVal pst v l : ℝ) - 2 ^ 194 * HA v l| ≤ δA v l)
    {κ ε : ℕ → ℝ} (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n)
    {u : ℕ} (hu : u < ResidualRows.pLen p) :
    |(signedSlot 160 (u + 1) (residualKernel.profSeriesOf pst j p) : ℝ) -
        2 ^ 100 * profSeriesEx HA κ p u| ≤ profSeriesErr HA δA κ ε p u := by
  have h := abs_progSum_sub_le (profProgram_progApprox hκ hp) (by norm_num : 1 ≤ 194) 150
    (fun v l ↦ residualKernel.pstageVal pst v l) HA δA
    (fun f l ↦ resRowInt (11 + f) l (2 * u + resPar (11 + f)))
    (fun f l ↦ resFamExact (11 + f) l (2 * u + resPar (11 + f)))
    (fun f l ↦ nzInd (11 + f) l (2 * u + resPar (11 + f)))
    (fun rg hrg l hl r hr ↦ by
      rw [List.mem_singleton.mp hrg] at hr
      exact hHA _ (profProgramR_terms hκ hp r hr).1 l hl)
    (fun rg hrg l hl ↦ by
      rw [List.mem_singleton.mp hrg, profProgramR_fam]
      exact abs_resRowInt_sub_le_nz (by have := (profProgramEx_fam κ hp).1; omega) hl _)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [signedSlot_profSeriesOf_eq hG hp hu, profSeriesEx_eq HA κ ε hp]
  exact h

/-- The per-coefficient bounds of a profile series add up to `profSeriesErrL1`. -/
theorem sum_profSeriesErr_le {j : ℕ} {HA δA : ℕ → ℕ → ℝ} (hδ : ∀ v < 6, ∀ l < 150, 0 ≤ δA v l)
    {κ ε : ℕ → ℝ} (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n)
    {p : ℕ} (hp : p < 11) :
    ∑ u ∈ range (ResidualRows.pLen p), profSeriesErr HA δA κ ε p u ≤
      profSeriesErrL1 HA δA κ ε p := by
  unfold profSeriesErr profSeriesErrL1
  have hlen := (profProgramEx_fam κ hp).2
  rw [← profProgramR_fam κ ε] at hlen
  rw [← hlen, sum_comm]
  refine sum_le_sum fun l hl ↦ ?_
  have hl' := mem_range.mp hl
  have hA : 0 ≤ scalErr 194 HA δA (profProgramR κ ε p).1 l :=
    scalErr_nonneg (fun r hr ↦ (profProgramR_terms hκ hp r hr).2)
      (fun r hr ↦ hδ _ (profProgramR_terms hκ hp r hr).1 l hl')
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_nzInd]
  exact add_le_add (mul_le_mul_of_nonneg_left (sum_abs_resRowInt_le
    (by have := (profProgramEx_fam κ hp).1; rw [profProgramR_fam]; omega) hl') hA) le_rfl

/-- **The profile series in `ℓ¹`.** -/
theorem sum_abs_profSeries_sub_le {pst : ℕ → ℕ} {j p B : ℕ}
    (hG : residualKernel.PPassSpec pst (residualKernel.profProgram j p) B) (hp : p < 11)
    {HA δA : ℕ → ℕ → ℝ}
    (hHA : ∀ v < 6, ∀ l < 150, |(residualKernel.pstageVal pst v l : ℝ) - 2 ^ 194 * HA v l| ≤ δA v l)
    {κ ε : ℕ → ℝ} (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n) :
    ∑ u ∈ range (ResidualRows.pLen p),
        |(signedSlot 160 (u + 1) (residualKernel.profSeriesOf pst j p) : ℝ) -
          2 ^ 100 * profSeriesEx HA κ p u| ≤ profSeriesErrL1 HA δA κ ε p :=
  (sum_le_sum fun _ hu ↦ abs_profSeries_sub_le hG hp hHA hκ (mem_range.mp hu)).trans
    (sum_profSeriesErr_le (fun v hv l hl ↦ (abs_nonneg _).trans (hHA v hv l hl)) hκ hp)

end NavierStokes.Nonuniqueness.Determinant
