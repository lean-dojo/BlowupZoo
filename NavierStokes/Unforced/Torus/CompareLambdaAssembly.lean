/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.CompareStatements
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# The source parts of the two linearized problems are close: a window and a tail

The source parts `R (1 - S)⁻¹ Λ` of the two linearized problems are lower triangular in the steps,
so their difference splits into a window near the diagonal and a geometric tail. By
`Breakdown.Periodic.lambdaComparison`, if `WindowBound`, `TailBound` and four further statements
hold, the two source parts differ by at most `δ` in operator norm for `0 < T < T₀` with `T ≤ 1`.
`NavierStokes.Unforced.Torus.CompareFinal` uses it as the first half of
`Breakdown.Periodic.comparisonSmall_of_parts`.

## Motivation

Is `torusRestrict (1 - torusShift)⁻¹ torusLambda A` close in operator norm to
`r3Restrict (1 - r3Shift)⁻¹ r3Lambda A` when `T` is small? This module proves it, the
proposition `Breakdown.Periodic.LambdaComparison`, from the comparison of finitely many
entries and a geometric bound for the rest. It serves the comparison step of the torus chain
(question `unforced`).

## The idea

By the Neumann series both operators are lower triangular: the value at step `n` is the sum
over `m ≤ n` of the entries from `m` to `n`. On both sides the entry from `m` to `m + j` is
bounded by `K qʲ ‖ζ‖` with `q = λ^(1/4)/θ < 1` (`TailBound`). Put `r = √q` and choose `N` and
`c > 0` with `2 K r^(N+1) ≤ c` and `c/(1 - r) = δ/2`. For `j > N` the difference of the two
entries is at most `2 K qʲ ‖ζ‖ ≤ c rʲ ‖ζ‖`. For `j ≤ N` the window bound with `η = c r^N`
gives the same bound once `T` is small (`WindowBound`). The sum over `m` is a geometric
series, so the difference of the two operators has norm at most `δ`.

## Main results

* **all** `Breakdown.Periodic.lambdaComparison`: for every framework on `Freq.X` with the
  bilinear term, heat semigroup and dilation of the whole-space realization, `P > 0`, `k > 0`
  with step length at most `1/2`, `e^(-P/(4k)) < θ < 1`, `b > 0`, every approximant `A` and
  every `δ > 0` there is `T₀ > 0` such that for `0 < T < T₀`, `T ≤ 1`, the two operators
  above differ by at most `δ` in norm. Hypotheses: `InvSeriesEntry`, `SeqOpSpec`,
  `PieceCompSpec`, `OperatorNormBounds`, `WindowBound`, `TailBound`.
* **all** `Breakdown.Periodic.CompareLambdaAssembly.Internal.torus_apply`,
  `Breakdown.Periodic.CompareLambdaAssembly.Internal.r3_apply`: each operator applied to `ζ`,
  at step `n` and time `s`, is the sum over `m ≤ n` of the entries `torusEntry`, respectively
  `r3Entry`.
* **general lemma** `Breakdown.Periodic.CompareLambdaAssembly.Internal.opNorm_le_of_entries`: an
  operator on shell sequences whose value at step `n` is `∑_{m ≤ n} e(m, n)` with
  `‖e(m, m + j)‖ ≤ c rʲ ‖ζ‖`, `0 < r < 1` and `c/(1 - r) = δ/2` has norm at most `δ`.
* **general lemma** `Breakdown.Periodic.CompareLambdaAssembly.Internal.tail_term`,
  `Breakdown.Periodic.CompareLambdaAssembly.Internal.window_term`: the two cases `j > N` and
  `j ≤ N`.
* and 4 further lemmas.

## Relations

The hypotheses are proved by `Breakdown.Periodic.invSeriesEntry`,
`Breakdown.Periodic.windowBound` and `Breakdown.Periodic.tailBound`; the entries and the
proposition are defined in `NavierStokes.Unforced.Torus.CompareStatements`.
`NavierStokes.Unforced.Torus.CompareFinal` uses the result as the first half of
`Breakdown.Periodic.comparisonSmall_of_parts`. The fractional analogue
`NavierStokes.Unforced.Frac.TorusCompareLambdaAssembly` reuses the internal lemmas.

The module uses the shared lemmas `PDE.Analysis.exists_pow_eq_mul_self_and_le` of
`PDE.Analysis.Scalar.Powers.Basic`.

## What stays open

Nothing inside the module: the theorem holds for every approximant, from propositions proved
in other modules.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace CompareLambdaAssembly.Internal

theorem torus_apply (hN : InvSeriesEntry) (hS : SeqOpSpec) (hC : PieceCompSpec)
    (hO : OperatorNormBounds) (hK : KernelSharpBound) (T lam θ : ℝ) (hT : 0 < T) (hT1 : T ≤ 1)
    (hl : 0 < lam) (hl1 : lam ≤ 1) (b : ℝ) (A : Approximant (1 - lam) b) (hθ : 0 < θ)
    (hq : lam ^ (1 / 4 : ℝ) / θ < 1) (hL : 0 ≤ 1 - lam) (ζ : ShellSeq (1 - lam)) (n : ℕ)
    (s : Icc (0 : ℝ) (1 - lam)) :
    ((torusRestrict (1 - lam) b T lam).comp
      ((Ring.inverse (1 - torusShift hK T lam θ hT hT1 hl hl1)).comp (torusLambda A T lam)) ζ) n s =
      ∑ m ∈ Finset.range (n + 1), torusEntry hK T lam θ hT hT1 hl hl1 b A ζ m n s := by
  obtain ⟨C, hC0, -, -, -, -, -, h6⟩ := hO
  have hq0 : 0 ≤ lam ^ (1 / 4 : ℝ) / θ := div_nonneg (Real.rpow_nonneg hl.le _) hθ.le
  have hB : ∀ n, ‖torusStep hK T lam θ hT hT1 hl hl1 n‖ ≤ lam ^ (1 / 4 : ℝ) / θ := fun n =>
    norm_torusShift_entry _ _ _ hq0
  have hshift := ((hS (Piece V (1 - lam)) (Piece V (1 - lam)) (fun _ => 0) (lam ^ (1 / 4 : ℝ) / θ)
    (fun _ => by simpa using hq0) hq0).2.2.1 _ hB).1
  have hnorm : ‖seqShift (torusStep hK T lam θ hT hT1 hl hl1)‖ < 1 :=
    (h6 hK T lam θ hT hT1 hl hl1 hθ).trans_lt hq
  have hinv := hN (Piece V (1 - lam)) (torusStep hK T lam θ hT hT1 hl hl1) hnorm hshift
  have hR0 := restrictTorusFun_bound.choose_spec.1
  have hR : ∀ μ, ‖pieceComp (1 - lam) (restrictTorus μ b)‖ ≤ restrictTorusFun_bound.choose :=
    fun μ => (hC _ _ (1 - lam) (restrictTorus μ b) hL).2.trans (LinearMap.mkContinuous_norm_le _ hR0 _)
  have hRf := (hS (Piece V (1 - lam)) (Piece ShellData (1 - lam))
    (fun n => pieceComp (1 - lam) (restrictTorus (stepScale T lam n) b)) _ (fun n => hR _) hR0).1
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  unfold torusRestrict
  rw [hRf, (hC _ _ _ _ hL).1]
  change restrictTorus _ b
    ((Ring.inverse (1 - seqShift (torusStep hK T lam θ hT hT1 hl hl1)) (torusLambda A T lam ζ)) n s) = _
  rw [hinv, ContinuousMap.coe_sum, Finset.sum_apply, map_sum]
  rfl

theorem r3_apply (hN : InvSeriesEntry) (hS : SeqOpSpec) (hC : PieceCompSpec)
    (hO : OperatorNormBounds) (F : MildFramework Freq.X) (P : ℝ) (k : ℕ) (θ b : ℝ)
    (A : Approximant (MildFramework.stepLength P k) b) (hP : 0 < P) (hk : 0 < k) (hθ : 0 < θ)
    (hq : Real.exp (-(P / k)) ^ (1 / 4 : ℝ) / θ < 1) (hL : 0 ≤ MildFramework.stepLength P k)
    (ζ : ShellSeq (MildFramework.stepLength P k)) (n : ℕ)
    (s : Icc (0 : ℝ) (MildFramework.stepLength P k)) :
    ((r3Restrict _ b).comp ((Ring.inverse (1 - r3Shift F P k θ)).comp (r3Lambda A)) ζ) n s =
      ∑ m ∈ Finset.range (n + 1), r3Entry F P k θ b A ζ m n s := by
  obtain ⟨C, hC0, -, -, -, -, h5, -⟩ := hO
  have hq0 : 0 ≤ ‖r3Step F P k θ 0‖ := norm_nonneg _
  have hB : ∀ n, ‖r3Step F P k θ n‖ ≤ ‖r3Step F P k θ 0‖ := fun _ => le_rfl
  have hshift := ((hS (Piece Freq.X (MildFramework.stepLength P k))
    (Piece Freq.X (MildFramework.stepLength P k)) (fun _ => 0) _
    (fun _ => by simp) hq0).2.2.1 _ hB).1
  have hnorm : ‖seqShift (r3Step F P k θ)‖ < 1 := (h5 F P k θ hP hk hθ).trans_lt hq
  have hinv := hN (Piece Freq.X (MildFramework.stepLength P k)) (r3Step F P k θ) hnorm hshift
  have hR : ∀ _n : ℕ, ‖pieceComp (MildFramework.stepLength P k) (restrictR3 b)‖ ≤ ‖restrictR3 b‖ :=
    fun _ => (hC _ _ _ (restrictR3 b) hL).2
  have hRf := (hS (Piece Freq.X (MildFramework.stepLength P k))
    (Piece ShellData (MildFramework.stepLength P k))
    (fun _ => pieceComp (MildFramework.stepLength P k) (restrictR3 b)) _ hR (norm_nonneg _)).1
  have e1 : ∀ g : R3Seq (MildFramework.stepLength P k), (r3Restrict _ b g) n s = restrictR3 b (g n s) :=
    fun g => by unfold r3Restrict; rw [hRf, (hC _ _ _ _ hL).1]
  refine (e1 ((Ring.inverse (1 - seqShift (r3Step F P k θ))) (r3Lambda A ζ))).trans ?_
  rw [hinv]
  refine (congrArg (restrictR3 b) (ContinuousMap.sum_apply _ _ s)).trans ?_
  refine (map_sum (restrictR3 b) _ _).trans ?_
  exact Finset.sum_congr rfl fun m _ => rfl


theorem sub_entry {L : ℝ} (f g : ShellSeq L →L[ℝ] ShellSeq L) (ζ : ShellSeq L) (n : ℕ)
    (s : Icc (0 : ℝ) L) : ((f - g) ζ) n s = (f ζ) n s - (g ζ) n s := rfl

/-- An operator `D` on shell sequences has norm at most `δ` if `(D ζ) n s` is the sum over `m ≤ n`
of `e ζ m n s` and `‖e ζ m (m + j) s‖ ≤ c r^j ‖ζ‖`. Here `0 < r < 1`, `c > 0`, `δ > 0` and
`c/(1 - r) = δ/2`. -/
theorem opNorm_le_of_entries {L : ℝ} (D : ShellSeq L →L[ℝ] ShellSeq L)
    (e : ShellSeq L → ℕ → ℕ → Icc (0 : ℝ) L → ShellData) (r c δ : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hc : 0 < c) (hδ : 0 < δ) (hcr : c * (1 / (1 - r)) = δ / 2)
    (hD : ∀ ζ n s, (D ζ) n s = ∑ m ∈ Finset.range (n + 1), e ζ m n s)
    (he : ∀ ζ m j s, ‖e ζ m (m + j) s‖ ≤ c * r ^ j * ‖ζ‖) : ‖D‖ ≤ δ := by
  have hr1' : 0 < 1 - r := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun ζ => ?_
  refine lp.norm_le_of_forall_le (by positivity) fun n => ?_
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
  rw [hD]
  have hgeo : ∑ j ∈ Finset.range (n + 1), r ^ j ≤ 1 / (1 - r) := by
    rw [Finset.range_eq_Ico]
    simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := n + 1) hr0.le hr1
  calc _ ≤ ∑ m ∈ Finset.range (n + 1), c * r ^ (n - m) * ‖ζ‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
        have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
        have := he ζ m (n - m) s
        rwa [Nat.add_sub_cancel' hmn] at this
    _ = c * ‖ζ‖ * ∑ j ∈ Finset.range (n + 1), r ^ j := by
        rw [Finset.mul_sum, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))]
        ring
    _ ≤ c * ‖ζ‖ * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ = δ / 2 * ‖ζ‖ := by rw [mul_right_comm, hcr]
    _ ≤ δ * ‖ζ‖ := by nlinarith [norm_nonneg ζ]

theorem tail_term (a b : ShellData) (K q r c z : ℝ) (j N : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hK0 : 0 ≤ K) (hz : 0 ≤ z) (hq : q ^ j = r ^ j * r ^ j)
    (hKr : 2 * K * r ^ (N + 1) ≤ c) (hj : N < j) (ha : ‖a‖ ≤ K * q ^ j * z)
    (hb : ‖b‖ ≤ K * q ^ j * z) : ‖a - b‖ ≤ c * r ^ j * z := by
  have h3 : 2 * K * r ^ j ≤ c :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 hj) (mul_nonneg zero_le_two hK0)) hKr
  calc ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
    _ ≤ K * q ^ j * z + K * q ^ j * z := add_le_add ha hb
    _ = 2 * K * r ^ j * r ^ j * z := by rw [hq]; ring
    _ ≤ c * r ^ j * z := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h3 (pow_nonneg hr0 _)) hz

theorem window_term (a b : ShellData) (r c z : ℝ) (j N : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc : 0 ≤ c) (hz : 0 ≤ z) (hj : j ≤ N)
    (ha : ‖a - b‖ ≤ c * r ^ N * z) : ‖a - b‖ ≤ c * r ^ j * z :=
  ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 hj) hc) hz)

end CompareLambdaAssembly.Internal


open CompareLambdaAssembly.Internal in
/-- Six propositions imply `LambdaComparison`: for small `T` the source parts of the two linearized
problems differ by at most `δ` in operator norm. Given `KernelSharpBound`, for every framework on
`Freq.X` with the bilinear term, heat semigroup and dilation of the whole-space realization,
`P > 0`, `k > 0` with step length at most `1/2`, `e^(-P/(4k)) < θ < 1`, `b > 0`, every approximant
`A` and every `δ > 0` there is `T₀ > 0` such that for `0 < T < T₀`, `T ≤ 1`, the operators
`torusRestrict (1 - torusShift)⁻¹ torusLambda A` and `r3Restrict (1 - r3Shift)⁻¹ r3Lambda A` differ
by at most `δ` in norm. The six hypotheses are `InvSeriesEntry`, `SeqOpSpec`, `PieceCompSpec`,
`OperatorNormBounds`, `WindowBound` and `TailBound`. -/
theorem lambdaComparison (hN : InvSeriesEntry) (hS : SeqOpSpec) (hC : PieceCompSpec)
    (hO : OperatorNormBounds) (hW : WindowBound) (hT : TailBound) : LambdaComparison := by
  intro hK F hFK hFG hFD P k θ b A hl hl1 hP hk hLk hθl hθ1 hb δ hδ
  have hl4 : 0 < Real.exp (-(P / k)) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hl _
  have hθ0 : 0 < θ := hl4.trans hθl
  have hq0 : 0 < Real.exp (-(P / k)) ^ (1 / 4 : ℝ) / θ := div_pos hl4 hθ0
  have hq1 : Real.exp (-(P / k)) ^ (1 / 4 : ℝ) / θ < 1 := (div_lt_one hθ0).2 hθl
  have hL : (0 : ℝ) ≤ 1 - Real.exp (-(P / k)) := by linarith
  have hTB := hT hK F hFK hFG hFD P k θ b A hl hl1 hP hk hLk hθl hθ1 hb
  have hK0 := hTB.choose_spec.1
  have hKb := hTB.choose_spec.2
  have hG := exists_pow_eq_mul_self_and_le _ δ _ hq0 hq1 hδ hK0
  have hr0 := hG.choose_spec.choose_spec.choose_spec.1
  have hr1 := hG.choose_spec.choose_spec.choose_spec.2.1
  have hc := hG.choose_spec.choose_spec.choose_spec.2.2.1
  have hrq := hG.choose_spec.choose_spec.choose_spec.2.2.2.1
  have hKr := hG.choose_spec.choose_spec.choose_spec.2.2.2.2.1
  have hcr := hG.choose_spec.choose_spec.choose_spec.2.2.2.2.2
  have hWB := hW hK F hFK hFG hFD P k θ b A hl hl1 hP hk hLk hθl hθ1 hb hG.choose_spec.choose_spec.choose
    (hG.choose_spec.choose * hG.choose ^ hG.choose_spec.choose_spec.choose) (mul_pos hc (pow_pos hr0 _))
  have hT₁0 := hWB.choose_spec.1
  have hT₁ := hWB.choose_spec.2
  have hb2 : 0 < 64 * b ^ 2 := by positivity
  refine ⟨min hWB.choose (1 / (64 * b ^ 2)), lt_min hT₁0 (by positivity), fun T hT0 hT1 hTT => ?_⟩
  have hTa : T < hWB.choose := hTT.trans_le (min_le_left _ _)
  have hTb : T < 1 / (64 * b ^ 2) := hTT.trans_le (min_le_right _ _)
  have hsb : Real.sqrt T * b ≤ 1 / 8 := by
    have hs := Real.sq_sqrt hT0.le
    have hs0 := Real.sqrt_nonneg T
    have hTb' := (lt_div_iff₀ hb2).1 hTb
    nlinarith [mul_nonneg hs0 hb.le]
  refine opNorm_le_of_entries (L := MildFramework.stepLength P k) _
    (fun ζ m n s => torusEntry hK T (Real.exp (-(P / k))) θ hT0 hT1 hl hl1 b A ζ m n s -
      r3Entry F P k θ b A ζ m n s) _ _ δ hr0 hr1 hc hδ hcr (fun ζ n s => ?_) (fun ζ m j s => ?_)
  · refine (sub_entry _ _ ζ n s).trans ?_
    refine (congrArg₂ (· - ·)
      (torus_apply hN hS hC hO hK T (Real.exp (-(P / k))) θ hT0 hT1 hl hl1 b A hθ0 hq1 hL ζ n s)
      (r3_apply hN hS hC hO F P k θ b A hP hk hθ0 hq1 hL ζ n s)).trans ?_
    rw [Finset.sum_sub_distrib]
  · refine (le_or_gt j hG.choose_spec.choose_spec.choose).elim (fun hj => ?_) (fun hj => ?_)
    · exact window_term _ _ _ _ _ j _ hr0.le hr1.le hc.le (norm_nonneg ζ) hj (hT₁ T hT0 hT1 hTa ζ m j hj s)
    · exact tail_term _ _ _ _ _ _ _ j _ hr0.le hr1.le hK0 (norm_nonneg ζ) (hrq j) hKr hj
        (hKb T hT0 hT1 hsb ζ m j s).1 (hKb T hT0 hT1 hsb ζ m j s).2

end Breakdown.Periodic
