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

/-!
# The entries of the two Neumann series decay geometrically

An entry of either Neumann series from step `m` to step `m + j` passes through `j` shift steps, each
of norm at most `q = λ^(1/4)/θ`. The main result is `Breakdown.Periodic.tailBound`: if
`ShiftChainNorm`, `OperatorNormBounds` and `RestrictR3Bound` hold, there is `K ≥ 0` such that both
entries are at most `K qʲ ‖ζ‖` whenever `0 < T ≤ 1` and `√T b ≤ 1/8`.
`NavierStokes.Unforced.Torus.CompareFinal` passes it to `Breakdown.Periodic.lambdaComparison`.

## Motivation

The comparison of the linearized problems in the torus chain (question `unforced`) compares
finitely many entries of the Neumann series one by one. What controls all the others? This
module proves that the entries decay geometrically in the number of shift steps, uniformly in
`T`, the proposition `Breakdown.Periodic.TailBound`.

## The idea

An entry from step `m` to step `m + j` is a restriction to shell data, applied to the product
of `j` shift steps, applied to the source of step `m`. Each shift step has norm at most
`q = λ^(1/4)/θ`: the free evolution and the evaluation at the end of a step have norm at most
one, and the change of scale contributes `λ^(1/4)`. The restrictions and the source operators
are bounded uniformly in `T` (`RestrictR3Bound`, `OperatorNormBounds`); the bound of the
source uses the size of the approximant. So both entries are at most `K qʲ ‖ζ‖` with one
constant `K`.

## Main results

* **all** `Breakdown.Periodic.tailBound`: for every framework on `Freq.X` with the bilinear
  term, heat semigroup and dilation of the whole-space realization, `P > 0`, `k > 0` with step
  length at most `1/2`, `e^(-P/(4k)) < θ < 1`, `b > 0` and every approximant there is `K ≥ 0`
  such that for `0 < T ≤ 1` with `√T b ≤ 1/8` the torus entry and the whole-space entry from
  `m` to `m + j` are at most `K (λ^(1/4)/θ)ʲ ‖ζ‖`, with `λ = e^(-P/k)`. Hypotheses:
  `ShiftChainNorm`, `OperatorNormBounds`, `RestrictR3Bound`.
* **general lemma** `Breakdown.Periodic.CompareTail.Internal.norm_chain_apply_le`: for steps of norm
  at most `c` and a bounded map `R` of norm at most `C_R`,
  `‖R (shiftChain B m (m + j) y s)‖ ≤ C_R cʲ ‖y‖`.
* **all** `Breakdown.Periodic.CompareTail.Internal.norm_r3Piece_le`: a bound for the pieces of
  an approximant by the number of its terms and the bound of its fields and weights.
* **all** `Breakdown.Periodic.CompareTail.Internal.norm_restrictTorus_le`: the norm of
  `restrictTorus μ b` is bounded by one constant for all `μ` and `b`.
* and 3 further lemmas.

## Relations

The hypotheses are proved by `Breakdown.Periodic.shiftChainNorm`,
`Breakdown.Periodic.operatorNormBounds` and `Breakdown.Periodic.restrictR3Bound`.
`NavierStokes.Unforced.Torus.CompareFinal` passes the result to
`Breakdown.Periodic.lambdaComparison`. The fractional analogue
`NavierStokes.Unforced.Frac.TorusCompareTail` reuses the internal lemmas.

The module uses the shared lemmas `Breakdown.Freq.norm_r3Shift_entry` of
`NavierStokes.Unforced.Torus.ShellDefs`, and `Breakdown.norm_torusShift_entry` of
`NavierStokes.Unforced.Torus.StatementsSteps`.

## What stays open

Nothing inside the module: the bound holds for every approximant, from propositions proved in
other modules.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace CompareTail.Internal

/-- A bound for the pieces of an approximant by the number of its terms and the bound of its fields
and weights. If `‖Freq.embedX (A.field n l)‖ ≤ C` and `‖A.weight n l‖ ≤ C` for all `n` and `l`, then
`‖A.r3Piece n‖ ≤ A.terms (max C 0)²` for every `n`. -/
theorem norm_r3Piece_le {L b : ℝ} (A : Approximant L b) (C : ℝ)
    (hC : ∀ n l, ‖Freq.embedX (A.field n l)‖ ≤ C ∧ ‖A.weight n l‖ ≤ C) (n : ℕ) :
    ‖A.r3Piece n‖ ≤ (A.terms : ℝ) * (max C 0 * max C 0) := by
  have h0 : 0 ≤ (A.terms : ℝ) * (max C 0 * max C 0) := by positivity
  refine (ContinuousMap.norm_le _ h0).2 fun s => ?_
  show ‖∑ l, A.weight n l s • Freq.embedX (A.field n l)‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  have hl : ∀ l ∈ (Finset.univ : Finset (Fin A.terms)),
      ‖A.weight n l s • Freq.embedX (A.field n l)‖ ≤ max C 0 * max C 0 := by
    intro l _
    rw [norm_smul]
    exact mul_le_mul (((A.weight n l).norm_coe_le_norm s).trans ((hC n l).2.trans (le_max_left _ _)))
      ((hC n l).1.trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  refine (Finset.sum_le_sum hl).trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The norm of `restrictTorus μ b` is bounded by one constant for all `μ` and `b`. -/
theorem norm_restrictTorus_le (μ b : ℝ) : ‖restrictTorus μ b‖ ≤ restrictTorusFun_bound.choose :=
  LinearMap.mkContinuous_norm_le _ restrictTorusFun_bound.choose_spec.1 _

/-- If `ShiftChainNorm` holds, then `‖R (shiftChain B m (m + j) y s)‖ ≤ CR cʲ ‖y‖`. Here the steps
`B n` are bounded linear maps of `Piece X L` with `‖B n‖ ≤ c`, `c ≥ 0`, and `R` is a bounded linear
map with `‖R‖ ≤ CR`. -/
theorem norm_chain_apply_le (hN : ShiftChainNorm) {L : ℝ} {X Y : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : ℕ → Piece X L →L[ℝ] Piece X L) (c : ℝ) (hc : 0 ≤ c) (hB : ∀ n, ‖B n‖ ≤ c)
    (R : X →L[ℝ] Y) (CR : ℝ) (hR : ‖R‖ ≤ CR) (y : Piece X L) (m j : ℕ) (s : Icc (0 : ℝ) L) :
    ‖R (shiftChain B m (m + j) y s)‖ ≤ CR * c ^ j * ‖y‖ := by
  have h1 := hN (Piece X L) B c hc hB m (m + j) (Nat.le_add_right m j)
  rw [Nat.add_sub_cancel_left] at h1
  calc ‖R (shiftChain B m (m + j) y s)‖ ≤ ‖R‖ * ‖shiftChain B m (m + j) y s‖ := R.le_opNorm _
    _ ≤ CR * (c ^ j * ‖y‖) := by
      refine mul_le_mul hR ?_ (norm_nonneg _) ((norm_nonneg _).trans hR)
      exact (ContinuousMap.norm_coe_le_norm _ s).trans ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
    _ = CR * c ^ j * ‖y‖ := by ring

end CompareTail.Internal

open CompareTail.Internal in
/-- If `ShiftChainNorm`, `OperatorNormBounds` and `RestrictR3Bound` hold, the entries of the torus
and whole-space chains decay geometrically (`TailBound`). Take a proof `hK` of `KernelSharpBound`, a
framework `F` on `Freq.X` with `F.K = Freq.bilinX`, `F.G = Freq.heatX` and `F.D = Freq.dilX`,
`P > 0`, `k > 0` with step length at most `1/2`, `e^(-P/(4k)) < θ < 1`, `b > 0` and an approximant
`A`. Then there is `K ≥ 0` such that for `0 < T ≤ 1` with `√T b ≤ 1/8` the norms of `torusEntry` and
`r3Entry` from `m` to `m + j` are at most `K (λ^(1/4)/θ)ʲ ‖ζ‖`, with `λ = e^(-P/k)`. -/
theorem tailBound (hN : ShiftChainNorm) (hO : OperatorNormBounds) (hRR : RestrictR3Bound) :
    TailBound := by
  intro hK F _ _ _ P k θ b A hl hl1 hP hk _ hθ _ hb
  obtain ⟨C, hC0, hR3L, hTL, -, -, -, -⟩ := hO
  obtain ⟨C3, hC3, hR3⟩ := hRR
  obtain ⟨CA, hCA⟩ := A.bound
  have hMn := norm_r3Piece_le A CA hCA
  have hM0 : 0 ≤ (A.terms : ℝ) * (max CA 0 * max CA 0) := by positivity
  have hC4 : 0 ≤ restrictTorusFun_bound.choose := restrictTorusFun_bound.choose_spec.1
  have hlt : Real.exp (-(P / k)) < 1 :=
    Real.exp_lt_one_iff.2 (neg_neg_of_pos (div_pos hP (Nat.cast_pos.2 hk)))
  have hθ0 : 0 < θ := (Real.rpow_nonneg hl.le _).trans_lt hθ
  have hc : 0 ≤ Real.exp (-(P / k)) ^ (1 / 4 : ℝ) / θ := div_nonneg (Real.rpow_nonneg hl.le _) hθ0.le
  have hL0 : 0 < MildFramework.stepLength P k := sub_pos.2 hlt
  have hL1 : MildFramework.stepLength P k ≤ 1 := sub_le_self _ hl.le
  have hK0 : 0 ≤ max restrictTorusFun_bound.choose C3 := le_max_of_le_right hC3
  refine ⟨max restrictTorusFun_bound.choose C3 * (C * ((A.terms : ℝ) * (max CA 0 * max CA 0))),
    mul_nonneg hK0 (mul_nonneg hC0 hM0), ?_⟩
  intro T hT hT1 hsb ζ m j s
  constructor
  · have h1 := norm_chain_apply_le hN (torusStep hK T (Real.exp (-(P / k))) θ hT hT1 hl hl1) _ hc
      (fun n => by unfold torusStep; exact norm_torusShift_entry _ _ _ hc)
      (restrictTorus (stepScale T (Real.exp (-(P / k))) (m + j)) b) (max restrictTorusFun_bound.choose C3)
      ((norm_restrictTorus_le _ _).trans (le_max_left _ _))
      (torusLambda A T (Real.exp (-(P / k))) ζ m) m j s
    have hy : ‖torusLambda A T (Real.exp (-(P / k))) ζ m‖ ≤
        C * ((A.terms : ℝ) * (max CA 0 * max CA 0)) * ‖ζ‖ :=
      (lp.norm_apply_le_norm ENNReal.top_ne_zero _ m).trans ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hTL b T _ _ A hT hT1 hl hlt hb hsb hMn) (norm_nonneg _)))
    calc _ ≤ _ := h1
      _ ≤ max restrictTorusFun_bound.choose C3 * (Real.exp (-(P / k)) ^ (1 / 4 : ℝ) / θ) ^ j *
          (C * ((A.terms : ℝ) * (max CA 0 * max CA 0)) * ‖ζ‖) :=
        mul_le_mul_of_nonneg_left hy (mul_nonneg hK0 (pow_nonneg hc _))
      _ = _ := by ring
  · have h1 := norm_chain_apply_le hN (r3Step F P k θ) _ hc
      (fun n => by unfold r3Step; exact Freq.norm_r3Shift_entry F P k hθ0)
      (restrictR3 b) (max restrictTorusFun_bound.choose C3) ((hR3 b).trans (le_max_right _ _)) (r3Lambda A ζ m) m j s
    have hy : ‖r3Lambda A ζ m‖ ≤ C * ((A.terms : ℝ) * (max CA 0 * max CA 0)) * ‖ζ‖ :=
      (lp.norm_apply_le_norm ENNReal.top_ne_zero _ m).trans ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hR3L _ b _ A hL0 hL1 hMn) (norm_nonneg _)))
    calc _ ≤ _ := h1
      _ ≤ max restrictTorusFun_bound.choose C3 * (Real.exp (-(P / k)) ^ (1 / 4 : ℝ) / θ) ^ j *
          (C * ((A.terms : ℝ) * (max CA 0 * max CA 0)) * ‖ζ‖) :=
        mul_le_mul_of_nonneg_left hy (mul_nonneg hK0 (pow_nonneg hc _))
      _ = _ := by ring

end Breakdown.Periodic
