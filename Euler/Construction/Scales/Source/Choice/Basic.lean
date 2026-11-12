/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Scales.Recurrence

import Euler.Construction.Scales.Stage.ScaleChoice
import Euler.Construction.Scales.ScaleSums
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Euler.Construction.Scales.Source.Bounds.Basic

/-!
# Common choice of the scale constants

The outer construction of §5 imposes finitely many smallness conditions on the scale sequence
`x_j = j^2 x_{j-1}` of (5.3): coefficient errors, extra time, the widths (5.7), the parent
shear ratio and the good-stage reduction. Each is a monomial cost
`C jᵖ x^q exp(-b x/jᵃ + c x/(j-d)ᴮ)` described by a `CostSpec`. As in the choice of `J` and
`x0` in §5.2, one first fixes the stage `J` and then the base scale `x0`, and the same choice
serves every cost in a finite list. `UniformBounds` records the resulting small series.

## Main definitions

* `Euler.PacketSourceScaleChoice.CostSpec`: the parameters of one monomial cost.
* `Euler.PacketSourceScaleChoice.SourceCost`, `Euler.PacketSourceScaleChoice.sourceCostSpec`: the
  seven cost families of the source packet and their parameters.
* `Euler.PacketSourceScaleChoice.SmallSeries`: a nonnegative summable series with small total.
* `Euler.PacketSourceScaleChoice.UniformBounds`: uniform smallness of all source costs.
* `Euler.PacketSourceScaleChoice.scaleSequence`: the scale sequence `x_j = j^2 x_{j-1}`.

## Main results

* `Euler.PacketFiniteScaleChoice.exists_stage_scale_small_tsum`: one choice of `J` and
  then `x0` makes finitely many monomial series small.
* `Euler.PacketSourceScaleChoice.exists_stage_scale_small_cost`: the same for a finite family of
  `CostSpec`s, with summability and termwise bounds.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15 to 17.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace Euler.PacketFiniteScaleChoice

open Real Euler.PacketUniformScaleChoice Euler.PacketUniformScaleSums

/-- For finitely many exponential costs there is one stage `J ≥ 3` and, for each `δ > 0`, one base
scale `X₀ ≥ 1` such that every sequence with `x 0 ≥ X₀` and `x (n + 1) = (J + n)² x n` makes each
cost series at most `δ`. The coefficient, neighbor, time and pressure costs of the source are
imposed together this way. -/
private theorem exists_stage_scale_small_tsum
    {ι : Type*} [Finite ι] (d B N : ι → ℕ) (a b c C p q : ι → ℝ)
    (haB : ∀ i, a i < B i) (haN : ∀ i, a i ≤ N i) (hb : ∀ i, 0 < b i) :
    ∃ J : ℕ, 3 ≤ J ∧ ∀ δ : ℝ, 0 < δ → ∃ X₀ : ℝ, 1 ≤ X₀ ∧
      ∀ x : ℕ → ℝ, X₀ ≤ x 0 →
        (∀ n, x (n + 1) = ((J + n : ℕ) : ℝ) ^ 2 * x n) → ∀ i,
        (∑' n, exp (-(b i) * (x n / ((J + n : ℕ) : ℝ) ^ (a i)) +
          c i * (x n / ((J - d i + n : ℕ) : ℝ) ^ (B i)) +
          C i + p i * log ((J + n : ℕ) : ℝ) + q i * log (x n))) ≤ δ := by
  classical
  have := Fintype.ofFinite ι
  choose Ji _ hJid hJiN hJiC using fun i ↦
    exists_uniform_stage_choice (d i) (B i) (N i) (a i) (c i) (b i) (haB i) (hb i)
  let J := max 3 (Finset.univ.sup Ji)
  have hJ3 : 3 ≤ J := le_max_left _ _
  have hJ1 : 1 ≤ J := by omega
  have hJiLe (i : ι) : Ji i ≤ J :=
    (Finset.le_sup (f := Ji) (Finset.mem_univ i)).trans (le_max_right _ _)
  have hdJ (i : ι) : d i < J := lt_of_lt_of_le (hJid i) (hJiLe i)
  have hJN (i : ι) : (2 : ℝ) ^ (2 * N i + 3) ≤ (J : ℝ) ^ 2 := by
    exact (hJiN i).trans (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast hJiLe i) 2)
  have hcoeff (i : ι) (n : ℕ) :
      c i * (((J + n : ℕ) : ℝ) ^ (a i) / ((J - d i + n : ℕ) : ℝ) ^ (B i)) ≤ b i / 4 := by
    have hh := hJiC i (J - Ji i + n)
    have hj : Ji i + (J - Ji i + n) = J + n := by have hi := hJiLe i; omega
    have hp : Ji i - d i + (J - Ji i + n) = J - d i + n := by grind
    simpa only [hj, hp] using hh
  refine ⟨J, hJ3, ?_⟩
  intro δ hδ
  have hboth : ∀ᶠ X : ℝ in atTop, ∀ i : ι,
      (4 * (|C i| + |p i| + 2 * |q i|) / b i) ^ 2 * (J : ℝ) ^ (2 * N i + 2) ≤ X ∧
      exp (-(b i / 2) * (X / (J : ℝ) ^ N i)) /
        (1 - exp (-(b i / 2) * (X / (J : ℝ) ^ N i))) ≤ δ := by
    apply eventually_all.2
    intro i
    have hi := source_exponential_bound_tendsto_zero J (N i) hJ1 (b i / 2)
      (div_pos (hb i) (by norm_num))
    exact (eventually_ge_atTop _).and (hi.eventually_le_const hδ)
  obtain ⟨X, hX⟩ := eventually_atTop.1 hboth
  refine ⟨max 1 X, le_max_left _ _, ?_⟩
  intro x hx0 hx i
  have hx1 : 1 ≤ x 0 := (le_max_left 1 X).trans hx0
  have hall := hX (x 0) ((le_max_right 1 X).trans hx0) i
  exact (source_cost_tsum_bound J (d i) (B i) (N i) (hdJ i) (hJN i)
    x hx1 hx (a i) (b i) (c i) (C i) (p i) (q i) (haN i) (hb i) (hcoeff i) hall.1).trans hall.2

end Euler.PacketFiniteScaleChoice

namespace Euler.PacketSourceScaleChoice

open Real Filter Euler.Scale Euler.PacketSourceScales Euler.PacketSourceTime
  Euler.PacketFiniteScaleChoice Euler.PacketSourceScaleBounds

open scoped Topology

/-- The parameters of one monomial cost `C jᵖ x^q exp(-b x/jᵃ + c x/(j-d)ᴮ)`, with the side
conditions under which a single choice of `J` and `x0` makes its series small. -/
structure CostSpec where
  /-- The shift in the stage index `j - d` of the growth exponential. -/
  d : ℕ
  /-- The power of the stage index in the growth exponential. -/
  B : ℕ
  /-- A natural number bounding the decay power `a`. -/
  N : ℕ
  /-- The power of the stage index in the decay exponential. -/
  a : ℝ
  /-- The decay rate. -/
  b : ℝ
  /-- The growth rate. -/
  c : ℝ
  /-- The leading coefficient. -/
  C : ℝ
  /-- The power of the stage index. -/
  p : ℕ
  /-- The power of the scale. -/
  q : ℕ
  /-- The shift is at most two. -/
  d_le_two : d ≤ 2
  /-- Decay wins: the decay power is below the growth power. -/
  a_lt_B : a < B
  /-- The decay power is at most `N`. -/
  a_le_N : a ≤ N
  /-- The decay rate is positive. -/
  b_pos : 0 < b
  /-- The coefficient is positive. -/
  C_pos : 0 < C

/-- The monomial cost described by a `CostSpec` along the scale sequence `x`. -/
@[expose] def CostSpec.cost (s : CostSpec) (J : ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  monomialCost J s.d s.B s.a s.b s.c s.C s.p s.q x

/-- A finite list of explicit exponential costs has summable, uniformly small terms and a small
total, using one fixed stage and then one base scale. -/
theorem exists_stage_scale_small_cost {ι : Type*} [Finite ι] (s : ι → CostSpec) :
    ∃ J : ℕ, 3 ≤ J ∧ ∀ δ : ℝ, 0 < δ → ∃ X₀ : ℝ, 8 ≤ X₀ ∧
      ∀ x : ℕ → ℝ, X₀ ≤ x 0 →
        (∀ n, x (n+1) = ((J+n : ℕ) : ℝ)^2*x n) →
        ∀ i, Summable ((s i).cost J x) ∧
          (∑' n, (s i).cost J x n) ≤ δ ∧ ∀ n, (s i).cost J x n ≤ δ := by
  obtain ⟨J, hJ, hchoice⟩ := exists_stage_scale_small_tsum
    (fun i ↦ (s i).d) (fun i ↦ (s i).B) (fun i ↦ (s i).N)
    (fun i ↦ (s i).a) (fun i ↦ (s i).b) (fun i ↦ (s i).c)
    (fun i ↦ log (s i).C) (fun i ↦ ((s i).p : ℝ)) (fun i ↦ ((s i).q : ℝ))
    (fun i ↦ (s i).a_lt_B) (fun i ↦ (s i).a_le_N) (fun i ↦ (s i).b_pos)
  refine ⟨J, hJ, ?_⟩
  intro δ hδ
  obtain ⟨X₀, hX₀, hX⟩ := hchoice δ hδ
  refine ⟨max 8 X₀, le_max_left _ _, ?_⟩
  intro x hx0 hx i
  have hstart : X₀ ≤ x 0 := (le_max_right _ _).trans hx0
  have hxp := quadratic_growth_pos J (by omega) x (lt_of_lt_of_le zero_lt_one (hX₀.trans hstart)) hx
  have hdJ : (s i).d < J := lt_of_le_of_lt (s i).d_le_two (by omega)
  have hsum : Summable ((s i).cost J x) :=
    polynomial_source_scale_summable J (s i).d (s i).B hdJ x (hxp 0) hx
      (s i).a (s i).b (s i).c (s i).C (s i).p (s i).q
      (s i).a_lt_B (s i).b_pos (s i).C_pos
  have hbound : (∑' n, (s i).cost J x n) ≤ δ := by
    convert! hX x hstart hx i using 1
    apply tsum_congr
    intro n
    exact monomialCost_eq_exp J (s i).d (s i).B (s i).a (s i).b (s i).c (s i).C
      (s i).p (s i).q x n (by omega) (s i).C_pos (hxp n)
  refine ⟨hsum, hbound, ?_⟩
  intro n
  apply le_trans (hsum.le_tsum n ?_) hbound
  intro m _
  exact monomialCost_nonneg J (s i).d (s i).B (s i).a (s i).b (s i).c (s i).C
    (s i).p (s i).q x m (s i).C_pos.le (hxp m).le

/-- The seven cost families of the source packet: shear, prior frequency, neighbor, extra time,
width, parent ratio and good-stage cost. -/
inductive SourceCost
  | shear | prior | neighbor | extra | width | parent | good
  deriving DecidableEq

/-- Decoding a constructor index recovers the original source cost family. -/
add_decl_doc Euler.PacketSourceScaleChoice.SourceCost.ofNat_ctorIdx

/-- The seven source cost families form a finite type. -/
instance : Fintype SourceCost where
  elems := {.shear, .prior, .neighbor, .extra, .width, .parent, .good}
  complete c := by cases c <;> simp

/-- The monomial parameters of each source cost family, for constants `C ≥ 1`, `c` and the `Θ` power
`A`. -/
@[expose] def sourceCostSpec (C c : ℝ) (hC : 1 ≤ C) (A : ℕ) : SourceCost → CostSpec
  | .shear => {
      d := 2, B := 9, N := 7, a := 7, b := 1/2, c := 2,
      C := 128*(2*C)^(A+1), p := 2*(A+1), q := 2*(A+1),
      d_le_two := by norm_num, a_lt_B := by norm_num,
      a_le_N := by norm_num, b_pos := by norm_num, C_pos := by positivity }
  | .prior => {
      d := 0, B := 5, N := 4, a := 4, b := 1/4, c := 0,
      C := 16*(2*C)^A, p := 2*A, q := 2*A,
      d_le_two := by norm_num, a_lt_B := by norm_num,
      a_le_N := by norm_num, b_pos := by norm_num, C_pos := by positivity }
  | .neighbor => {
      d := 1, B := 4, N := 4, a := 7/2, b := 1, c := 2*c,
      C := 16*(2*C)^A, p := 2*A, q := 2*A,
      d_le_two := by norm_num, a_lt_B := by norm_num,
      a_le_N := by norm_num, b_pos := by norm_num, C_pos := by positivity }
  | .extra => {
      d := 1, B := 7, N := 5, a := 5, b := 1/2, c := 1/2,
      C := 48*(2*C)^A, p := 6+2*A, q := 2+2*A,
      d_le_two := by norm_num, a_lt_B := by norm_num,
      a_le_N := by norm_num, b_pos := by norm_num, C_pos := by positivity }
  | .width => {
      d := 1, B := 7, N := 5, a := 5, b := 1/2, c := 1/2,
      C := 4, p := 4, q := 0,
      d_le_two := by norm_num, a_lt_B := by norm_num,
      a_le_N := by norm_num, b_pos := by norm_num, C_pos := by norm_num }
  | .parent => {
      d := 1, B := 7, N := 5, a := 5, b := 1, c := 2,
      C := 1, p := 0, q := 0,
      d_le_two := by norm_num, a_lt_B := by norm_num,
      a_le_N := by norm_num, b_pos := by norm_num, C_pos := by norm_num }
  | .good => {
      d := 1, B := 5, N := 3, a := 3, b := 1, c := 2,
      C := 1, p := 0, q := 0,
      d_le_two := by norm_num, a_lt_B := by norm_num,
      a_le_N := by norm_num, b_pos := by norm_num, C_pos := by norm_num }

/-- A nonnegative summable series with total at most `δ`. -/
structure SmallSeries (f : ℕ → ℝ) (δ : ℝ) : Prop where
  /-- The terms are nonnegative. -/
  nonneg : ∀ n, 0 ≤ f n
  /-- The series is summable. -/
  summable : Summable f
  /-- The sum is at most `δ`. -/
  total_le : (∑' n, f n) ≤ δ

/-- Each term of a small series is at most its bound. -/
theorem SmallSeries.term_le {f : ℕ → ℝ} {δ : ℝ} (h : SmallSeries f δ) (n : ℕ) : f n ≤ δ :=
  (h.summable.le_tsum n (fun m _ ↦ h.nonneg m)).trans h.total_le

/-- Every partial sum of a small series is at most its bound. -/
theorem SmallSeries.sum_range_le {f : ℕ → ℝ} {δ : ℝ} (h : SmallSeries f δ) (N : ℕ) :
    ∑ n ∈ Finset.range N, f n ≤ δ :=
  (h.summable.sum_le_tsum (Finset.range N) (fun n _ ↦ h.nonneg n)).trans h.total_le

/-- A small series stays small under a larger bound. -/
theorem SmallSeries.weaken {f : ℕ → ℝ} {δ η : ℝ} (h : SmallSeries f δ) (hle : δ ≤ η) :
    SmallSeries f η := ⟨h.nonneg, h.summable, h.total_le.trans hle⟩

/-- A nonnegative series dominated termwise by a small series is small. -/
theorem SmallSeries.mono {f g : ℕ → ℝ} {δ : ℝ} (h : SmallSeries f δ)
    (hg : ∀ n, 0 ≤ g n) (hle : ∀ n, g n ≤ f n) : SmallSeries g δ := by
  have hs := h.summable.of_nonneg_of_le hg hle
  exact ⟨hg, hs, (hs.tsum_le_tsum hle h.summable).trans h.total_le⟩

/-- The coefficient error at stage `n` weighted by `Θ^A`. -/
@[expose] def coefficientCost (J : ℕ) (C c : ℝ) (A : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  sourceCoefficientError J C c x n * sourceTheta J C x n^A

/-- The extra time cost at stage `n`, the square root term of (5.8) times the next width (5.7),
weighted by `Θ^A`. -/
@[expose] def extraTimeCost (J : ℕ) (C : ℝ) (A : ℕ) (x a : ℕ → ℝ) (n : ℕ) : ℝ :=
  2*sqrt (a n*exp (x n/((J-1+n : ℕ) : ℝ)^7))*sourceNextTimeWidth J x n*
    sourceTheta J C x n^A

/-- The normal form of the parent square ratio `h_{j-1}²/h_j` at stage `n`. -/
@[expose] def parentSquareRatio (J : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  exp (2*x n/((J-1+n : ℕ) : ℝ)^7)/exp (x n/((J+n : ℕ) : ℝ)^5)

/-- The normal form of the good-stage cost `δ_j h_j h_{j-1}` at stage `n`: the spike reduction
`exp (-x/j^3)` against the two shear factors. -/
@[expose] def goodCost (J : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  exp (-x n/((J+n : ℕ) : ℝ)^3)*exp (x n/((J+n : ℕ) : ℝ)^5)*
    exp (x n/((J-1+n : ℕ) : ℝ)^7)

/-- Uniform smallness of all source costs along the scale sequence `x`, with total bound `δ`. -/
structure UniformBounds (J : ℕ) (C c : ℝ) (A : ℕ) (x : ℕ → ℝ) (δ : ℝ) : Prop where
  /-- The weighted coefficient errors are small. -/
  coefficient : SmallSeries (coefficientCost J C c A x) δ
  /-- For every amplitude sequence in `[0, 2]`, the extra time costs are small. -/
  extraTime : ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → (∀ n, a n ≤ 2) →
    SmallSeries (extraTimeCost J C A x a) δ
  /-- The time width ratios are small. -/
  width : SmallSeries (sourceTimeRatio J x) δ
  /-- The parent shear ratios are small. -/
  parent : SmallSeries (parentSquareRatio J x) δ
  /-- The good-stage costs are small. -/
  good : SmallSeries (goodCost J x) δ

/-- The geometric scale sequence `x_{J-1} = x0` and `x_j = j^2 x_{j-1}` of (5.3). -/
@[expose] def scaleSequence (J : ℕ) (X : ℝ) : ℕ → ℝ
  | 0 => X
  | n+1 => ((J+n : ℕ) : ℝ)^2*scaleSequence J X n

/-- The scale sequence starts at `X`. -/
@[simp] theorem scaleSequence_zero (J : ℕ) (X : ℝ) : scaleSequence J X 0 = X := by rfl

/-- The recursion step of the scale sequence. -/
theorem scaleSequence_succ (J : ℕ) (X : ℝ) (n : ℕ) :
    scaleSequence J X (n+1) = ((J+n : ℕ) : ℝ)^2*scaleSequence J X n := by rfl

/-- For `X ≥ 0` every term of the scale sequence is at least `X`. -/
theorem le_scaleSequence (J : ℕ) (hJ : 1 ≤ J) (X : ℝ) (hX : 0 ≤ X) (n : ℕ) :
    X ≤ scaleSequence J X n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hj : (1 : ℝ) ≤ (J+n : ℕ) := by exact_mod_cast (show 1 ≤ J+n by omega)
    rw [scaleSequence_succ]
    exact ih.trans (le_mul_of_one_le_left (hX.trans ih) (one_le_pow₀ hj))

end Euler.PacketSourceScaleChoice

end
