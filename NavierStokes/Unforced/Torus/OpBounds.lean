/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Torus.StatementsInverse
public import NavierStokes.Unforced.Transfer.StatementsLocal
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.LinearAlgebra.LinearMap

/-!
# Norm bounds for the operators of the linearized problems

The linearized operators have two kinds of bounds that do not depend on the final time `T`: they
change little when the pieces change little, and their source, restriction and shift parts are
bounded. `Breakdown.Periodic.opDiffBounds` proves the first: if `‖fₙ - gₙ‖ ≤ M` for all `n`, the
operators at `f` and at `g` differ by at most `8 C_K L^(1/4) M`, for a step length `L ≤ 1`.
`Breakdown.Periodic.operatorNormBounds` proves the second, `OperatorNormBounds`, and both take
statements of other modules as hypotheses. `NavierStokes.Unforced.Torus.Main` passes both to
`Breakdown.Periodic.torusBlowup_of_parts`.

## Motivation

The transfer of the right inverse in the torus chain (question `unforced`) needs two kinds of
bounds that are uniform in the time `T` of the construction: the linearized operator changes
little when the pieces change little, and the shift, source and restriction operators are
bounded. This module proves them, the propositions `Breakdown.Periodic.OpDiffBounds` and
`Breakdown.Periodic.OperatorNormBounds`.

## The idea

The linearized operators at two sequences of pieces `f` and `g` differ only in the diagonal
part, by `2 B(fₙ - gₙ, ·)`. The bilinear piece operator on a step of length `L ≤ 1` has norm
at most `4 C_K L^(1/4)`, so the difference is at most `8 C_K L^(1/4) sup ‖fₙ - gₙ‖`. For the
source operator of an approximant, the sum `∑ₗ wₗ(σ) lambdaR3 φₗ` over the terms is `lambdaR3`
of the single test field `∑ₗ wₗ(σ) φₗ`, whose embedding is the value of the piece at `σ`. So
the bound `C τ^(-3/4) ‖embedX φ‖` gives a bound in terms of the norm `M` of the pieces and not
of the number of terms, and the integration in time gives `4 C M`. The same holds on the
torus. The restrictions are bounded by the constants of `restrictR3` and `restrictTorus`, and
a shift step by `λ^(1/4)/θ`.

## Main results

* **all** `Breakdown.Periodic.opDiffBounds`: for a step length `L` in `(0, 1]` and pieces
  with `‖fₙ - gₙ‖ ≤ M` for all `n`, `‖r3Op … f - r3Op … g‖ ≤ 8 C_K L^(1/4) M`; for
  `0 < T ≤ 1` and `0 < λ < 1` the same for `torusOp` with the constant of the kernel bound and
  `L = 1 - λ`. Hypotheses: `SeqOpSpec`, `PieceOperatorStatement`.
* **all** `Breakdown.Periodic.operatorNormBounds`: there is one constant `C ≥ 0` such that
  `‖r3Lambda A‖ ≤ C M` and `‖torusLambda A T λ‖ ≤ C M` when the pieces `A.r3Piece n` have
  norm at most `M`, `‖r3Restrict‖ ≤ C`, `‖torusRestrict‖ ≤ C`,
  `‖r3Shift‖ ≤ e^(-P/(4k))/θ` and `‖torusShift‖ ≤ λ^(1/4)/θ`; the torus bounds for
  `0 < T ≤ 1`, `0 < λ < 1` and `√T b ≤ 1/8`. Hypotheses: `SeqOpSpec`, `PieceCompSpec`,
  `PieceConvSpec`, `R3LambdaBound`, `TorusLambdaBound`, `RestrictR3Bound`, `Freq.EmbedLinear`,
  and continuity in `τ` of `heatDivFree τ A` and of `sourceOp μ τ A`.
* **general lemma** `Breakdown.Periodic.OpBounds.Internal.norm_sum_pieceConv_le`: a finite sum of
  convolution operators whose combined kernel is bounded by `B τ^(-3/4)` has norm at most
  `4B`, on a step of length at most one.
* **all** `Breakdown.Periodic.OpBounds.Internal.lambdaR3_sum`,
  `Breakdown.Periodic.OpBounds.Internal.lambdaTorus_sum`: a linear combination of source
  operators of test fields is the source operator of the combination of the test fields.
* **all** `Breakdown.Periodic.OpBounds.Internal.embedX_sum`,
  `Breakdown.Periodic.OpBounds.Internal.isTestField_sum`: a finite combination of test fields
  is a test field, and its embedding is the combination of the embeddings.
* **general lemma** `Breakdown.Periodic.OpBounds.Internal.norm_seqOp_sub_le`: two diagonal sequence
  operators whose entries differ by at most `C` differ by at most `C`.
* **all** `Breakdown.Periodic.OpBounds.Internal.norm_bil_sub_le`: the bound for the
  difference of `2 B(g, ·)` and `2 B(f, ·)` on one step.
* and 28 further lemmas and 2 auxiliary definitions.

## Relations

The two propositions are defined in `NavierStokes.Unforced.Torus.StatementsInverse`. The
hypotheses are proved by `Breakdown.Periodic.seqOpSpec`, `Breakdown.Periodic.pieceCompSpec`,
`Breakdown.Periodic.pieceConvSpec`, `Breakdown.pieceOperator`,
`Breakdown.Periodic.r3LambdaBound`, `Breakdown.Periodic.torusLambdaBound` and
`Breakdown.Periodic.restrictR3Bound`. The results are the hypotheses `hDiff` and `hNorm` of
`Breakdown.Periodic.torusBlowup_of_parts`, and `Breakdown.Periodic.comparisonSmall` uses the
second. The fractional analogues `NavierStokes.Unforced.Frac.TorusOpDiff` and
`NavierStokes.Unforced.Frac.TorusOpNorm` reuse the internal lemmas.

## What stays open

Nothing inside the module: the bounds hold for all pieces and approximants as stated, from
propositions proved in other modules.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace OpBounds.Internal

section Seq

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem seqOp_eq_zero (A : ℕ → E →L[ℝ] X) (h : ¬∃ C, ∀ n, ‖A n‖ ≤ C) : seqOp A = 0 := by
  unfold seqOp
  rw [dite_eq_right]
  rintro ⟨T, hT⟩
  exact h ⟨‖T‖, opNorm_le_opNorm_of_lp_apply_eq A T hT⟩

/-- If `SeqOpSpec` holds, `C ≥ 0` and `‖A n - B n‖ ≤ C` for all `n`, then `‖seqOp A - seqOp B‖ ≤ C`.
Here `seqOp A` is the diagonal sequence operator with the entries `A n`. -/
theorem norm_seqOp_sub_le (hS : SeqOpSpec) (A B : ℕ → E →L[ℝ] X) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ n, ‖A n - B n‖ ≤ C) : ‖seqOp A - seqOp B‖ ≤ C := by
  by_cases hA : ∃ D, ∀ n, ‖A n‖ ≤ D
  · obtain ⟨D, hD⟩ := hA
    have hD0 : 0 ≤ |D| + C := by positivity
    have hAb : ∀ n, ‖A n‖ ≤ |D| + C := fun n => (hD n).trans (by linarith [le_abs_self D])
    have hBb : ∀ n, ‖B n‖ ≤ |D| + C := fun n => by
      calc ‖B n‖ = ‖A n - (A n - B n)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖A n‖ + ‖A n - B n‖ := norm_sub_le _ _
        _ ≤ |D| + C := by linarith [hD n, h n, le_abs_self D]
    have sA := (hS E X A (|D| + C) hAb hD0).1
    have sB := (hS E X B (|D| + C) hBb hD0).1
    have sAB := hS E X (fun n => A n - B n) C h hC
    have e : seqOp A - seqOp B = seqOp (fun n => A n - B n) := by
      refine ContinuousLinearMap.ext fun g => lp.ext (funext fun n => ?_)
      rw [_root_.sub_apply, lp.coeFn_sub, Pi.sub_apply, sA, sB, sAB.1,
        _root_.sub_apply]
    rw [e]
    exact sAB.2.1
  · have hB : ¬∃ D, ∀ n, ‖B n‖ ≤ D := by
      rintro ⟨D, hD⟩
      refine hA ⟨D + C, fun n => ?_⟩
      calc ‖A n‖ = ‖(A n - B n) + B n‖ := by rw [sub_add_cancel]
        _ ≤ ‖A n - B n‖ + ‖B n‖ := norm_add_le _ _
        _ ≤ D + C := by linarith [h n, hD n]
    rw [seqOp_eq_zero A hA, seqOp_eq_zero B hB, sub_self, norm_zero]
    exact hC

end Seq

section Heat

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- If `PieceOperatorStatement` holds, `0 < L ≤ 1` and `‖f - g‖ ≤ M`, then `‖2 • H.pieceBil L g - 2
• H.pieceBil L f‖ ≤ 8 * H.CK * L ^ (1 / 4) * M`. Here `f` and `g` are pieces on `[0, L]` and
`H.pieceBil L` is the bilinear piece operator of the frame `H`. -/
theorem norm_bil_sub_le (hP : PieceOperatorStatement) (H : HeatBilinear Y) (L M : ℝ) (hL : 0 < L)
    (hL1 : L ≤ 1) (f g : Piece Y L) (h : ‖f - g‖ ≤ M) :
    ‖(2 : ℝ) • H.pieceBil L g - (2 : ℝ) • H.pieceBil L f‖ ≤ 8 * H.CK * L ^ (1 / 4 : ℝ) * M := by
  have hb := (hP Y H L hL).2.1 hL1
  rw [← smul_sub, ← map_sub, norm_smul, Real.norm_two]
  have e : ‖g - f‖ ≤ M := by rwa [norm_sub_rev]
  calc 2 * ‖H.pieceBil L (g - f)‖ ≤ 2 * (‖H.pieceBil L‖ * ‖g - f‖) := by
        gcongr
        exact (H.pieceBil L).le_opNorm _
    _ ≤ 2 * (4 * H.CK * L ^ (1 / 4 : ℝ) * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hb e (norm_nonneg _) ((norm_nonneg _).trans hb))
          (by norm_num)
    _ = 8 * H.CK * L ^ (1 / 4 : ℝ) * M := by ring

theorem norm_seqBil_sub_le (hS : SeqOpSpec) (hP : PieceOperatorStatement) (H : ℕ → HeatBilinear Y)
    (CK L M : ℝ) (hCK : ∀ n, (H n).CK = CK) (hL : 0 < L) (hL1 : L ≤ 1) (f g : ℕ → Piece Y L)
    (h : ∀ n, ‖f n - g n‖ ≤ M) :
    ‖seqOp (fun n => (2 : ℝ) • (H n).pieceBil L (g n)) -
        seqOp (fun n => (2 : ℝ) • (H n).pieceBil L (f n))‖ ≤ 8 * CK * L ^ (1 / 4 : ℝ) * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0)
  have hCK0 : 0 ≤ CK := hCK 0 ▸ ck_nonneg (H 0)
  refine norm_seqOp_sub_le hS _ _ _ (by positivity) fun n => ?_
  have := norm_bil_sub_le hP (H n) L M hL hL1 (f n) (g n) (h n)
  rwa [hCK n] at this

end Heat

theorem r3Op_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : MildFramework Freq.X)
    (P : ℝ) (k : ℕ) (θ : ℝ) (J : E →L[ℝ] Freq.X)
    (f g : ℕ → Piece Freq.X (MildFramework.stepLength P k)) :
    r3Op F P k θ J f - r3Op F P k θ J g =
      (seqOp (fun n => (2 : ℝ) • F.toHeatBilinear.pieceBil (MildFramework.stepLength P k) (g n)) -
        seqOp (fun n => (2 : ℝ) • F.toHeatBilinear.pieceBil (MildFramework.stepLength P k) (f n))).comp
        (ContinuousLinearMap.snd ℝ _ _) := by
  simp only [r3Op, ContinuousLinearMap.sub_comp]
  abel

theorem norm_chain_sub_le {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (hS : SeqOpSpec)
    (hP : PieceOperatorStatement) (H : ℕ → HeatBilinear Y) (CK L M : ℝ) (hCK : ∀ n, (H n).CK = CK)
    (hL : 0 < L) (hL1 : L ≤ 1) (S : (lp (fun _ : ℕ => Piece Y L) ∞) →L[ℝ] (lp (fun _ : ℕ => Piece Y L) ∞))
    (G : E →L[ℝ] (lp (fun _ : ℕ => Piece Y L) ∞)) (f g : ℕ → Piece Y L) (h : ∀ n, ‖f n - g n‖ ≤ M) :
    ‖((ContinuousLinearMap.snd ℝ E (lp (fun _ : ℕ => Piece Y L) ∞)) - S.comp (ContinuousLinearMap.snd ℝ E (lp (fun _ : ℕ => Piece Y L) ∞)) -
        G.comp (ContinuousLinearMap.fst ℝ E (lp (fun _ : ℕ => Piece Y L) ∞)) -
        (seqOp fun n => (2 : ℝ) • (H n).pieceBil L (f n)).comp (ContinuousLinearMap.snd ℝ E (lp (fun _ : ℕ => Piece Y L) ∞))) -
      ((ContinuousLinearMap.snd ℝ E (lp (fun _ : ℕ => Piece Y L) ∞)) - S.comp (ContinuousLinearMap.snd ℝ E (lp (fun _ : ℕ => Piece Y L) ∞)) -
        G.comp (ContinuousLinearMap.fst ℝ E (lp (fun _ : ℕ => Piece Y L) ∞)) -
        (seqOp fun n => (2 : ℝ) • (H n).pieceBil L (g n)).comp (ContinuousLinearMap.snd ℝ E (lp (fun _ : ℕ => Piece Y L) ∞)))‖ ≤
      8 * CK * L ^ (1 / 4 : ℝ) * M := by
  have e : ((ContinuousLinearMap.snd ℝ E (lp (fun _ : ℕ => Piece Y L) ∞)) - S.comp (ContinuousLinearMap.snd ℝ E (lp (fun _ : ℕ => Piece Y L) ∞)) -
        G.comp (ContinuousLinearMap.fst ℝ E (lp (fun _ : ℕ => Piece Y L) ∞)) -
        (seqOp fun n => (2 : ℝ) • (H n).pieceBil L (f n)).comp (ContinuousLinearMap.snd ℝ E (lp (fun _ : ℕ => Piece Y L) ∞))) -
      ((ContinuousLinearMap.snd ℝ E (lp (fun _ : ℕ => Piece Y L) ∞)) - S.comp (ContinuousLinearMap.snd ℝ E (lp (fun _ : ℕ => Piece Y L) ∞)) -
        G.comp (ContinuousLinearMap.fst ℝ E (lp (fun _ : ℕ => Piece Y L) ∞)) -
        (seqOp fun n => (2 : ℝ) • (H n).pieceBil L (g n)).comp (ContinuousLinearMap.snd ℝ E (lp (fun _ : ℕ => Piece Y L) ∞))) =
      (seqOp (fun n => (2 : ℝ) • (H n).pieceBil L (g n)) -
        seqOp (fun n => (2 : ℝ) • (H n).pieceBil L (f n))).comp (ContinuousLinearMap.snd ℝ E (lp (fun _ : ℕ => Piece Y L) ∞)) := by
    rw [ContinuousLinearMap.sub_comp]
    abel
  rw [e]
  exact (norm_comp_snd_le _).trans (norm_seqBil_sub_le hS hP H CK L M hCK hL hL1 f g h)

end OpBounds.Internal

set_option maxHeartbeats 2000000 in
open OpBounds.Internal in
/-- If `SeqOpSpec` and `PieceOperatorStatement` hold, the linearized operators `r3Op` and `torusOp`
change little when the pieces change little (`OpDiffBounds`). For a step length
`L = MildFramework.stepLength P k` in `(0, 1]` and pieces with `‖f n - g n‖ ≤ M` for all `n`, `‖r3Op
F P k θ J f - r3Op F P k θ J g‖ ≤ 8 * F.CK * L ^ (1 / 4) * M`. For `0 < T ≤ 1` and `0 < lam < 1` the
same bound holds for `torusOp`, with the constant of `KernelSharpBound` in place of `F.CK` and
`L = 1 - lam`. -/
theorem opDiffBounds (hS : SeqOpSpec) (hP : PieceOperatorStatement) : OpDiffBounds := by
  constructor
  · intro F P k θ M E _ _ J f g hL hL1 h
    rw [r3Op_sub]
    refine (norm_comp_snd_le _).trans ?_
    exact norm_seqBil_sub_le (Y := Freq.X) hS hP (fun _ => F.toHeatBilinear) F.CK
      (MildFramework.stepLength P k) M (fun _ => rfl) hL hL1 f g h
  · intro hK T lam θ M hT hT1 hl hl1 E _ _ Jt f g hlam h
    have hck : ∀ n, (stepFrame hK (stepScale T lam n) (stepScale_pos hT hl n)
        (stepScale_le_one hT1 hl hl1 n)).CK = hK.choose := fun _ => rfl
    have hL : 0 < 1 - lam := by linarith
    have hL1 : 1 - lam ≤ 1 := by linarith
    unfold torusOp
    exact norm_chain_sub_le hS hP _ hK.choose (1 - lam) M hck hL hL1 _ _ f g h


namespace OpBounds.Internal

section Conv

variable {Z Y : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def combKernel {m : ℕ} (Λ : Fin m → ℝ → Z →L[ℝ] Y) (τ : ℝ) : (Fin m → Z) →L[ℝ] Y :=
  ∑ l, (Λ l τ).comp (ContinuousLinearMap.proj l)

theorem combKernel_apply {m : ℕ} (Λ : Fin m → ℝ → Z →L[ℝ] Y) (τ : ℝ) (y : Fin m → Z) :
    combKernel Λ τ y = ∑ l, Λ l τ (y l) := by
  simp [combKernel]

theorem norm_combKernel_le {m : ℕ} (Λ : Fin m → ℝ → Z →L[ℝ] Y) (τ : ℝ) :
    ‖combKernel Λ τ‖ ≤ ∑ l, ‖Λ l τ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun l _ => norm_nonneg _)
    fun y => ?_
  rw [combKernel_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  exact ((Λ l τ).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm y l) (norm_nonneg _))

theorem sum_pieceConv_apply (hV : PieceConvSpec) {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) {m : ℕ}
    (Λ : Fin m → ℝ → Z →L[ℝ] Y) (w : Fin m → C(Icc (0 : ℝ) L, ℝ)) (C : Fin m → ℝ)
    (hC : ∀ l, 0 ≤ C l) (hb : ∀ l τ, 0 < τ → τ ≤ 1 → ‖Λ l τ‖ ≤ C l * τ ^ (-(3 / 4 : ℝ)))
    (hc : ∀ l ζ, ContinuousOn (fun τ => Λ l τ ζ) (Ioi 0)) (ζ : Piece Z L) (s : Icc (0 : ℝ) L) :
    (∑ l, pieceConv L (Λ l) (w l)) ζ s =
      ∫ σ in (0 : ℝ)..s, ∑ l, extendPiece (w l) σ • Λ l (s - σ) (extendPiece ζ σ) := by
  classical
  have hb' : ∀ τ, 0 < τ → τ ≤ 1 → ‖combKernel Λ τ‖ ≤ (∑ l, C l) * τ ^ (-(3 / 4 : ℝ)) := by
    intro τ h0 h1
    rw [Finset.sum_mul]
    exact (norm_combKernel_le Λ τ).trans (Finset.sum_le_sum fun l _ => hb l τ h0 h1)
  have hc' : ∀ y, ContinuousOn (fun τ => combKernel Λ τ y) (Ioi 0) := by
    intro y
    simp only [combKernel_apply]
    exact continuousOn_finsetSum _ fun l _ => hc l (y l)
  have hPc := (hV (Fin m → Z) Y L (combKernel Λ) 1 (∑ l, C l) hL hL1
    (Finset.sum_nonneg fun l _ => hC l) hb' hc').1
  let ι : Fin m → Piece (Fin m → Z) L := fun l =>
    ⟨fun t => Pi.single l (w l t • ζ t), (continuous_single l).comp ((w l).continuous.smul ζ.continuous)⟩
  have hι : ∀ l, pieceConv L (Λ l) (w l) ζ s = pieceConv L (combKernel Λ) 1 (ι l) s := by
    intro l
    rw [(hV Z Y L (Λ l) (w l) (C l) hL hL1 (hC l) (hb l) (hc l)).1, hPc]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    simp only [extendPiece_eq hL.le, combKernel_apply, ι, ContinuousMap.coe_mk,
      ContinuousMap.one_apply, one_smul]
    rw [Finset.sum_eq_single l]
    · rw [Pi.single_eq_same, map_smul]
    · intro l' _ hl'
      rw [Pi.single_eq_of_ne hl', map_zero]
    · intro h
      exact absurd (Finset.mem_univ l) h
  rw [_root_.sum_apply, ContinuousMap.sum_apply]
  simp_rw [hι]
  rw [← ContinuousMap.sum_apply, ← map_sum, hPc]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  simp only [extendPiece_eq hL.le, combKernel_apply, ι, ContinuousMap.one_apply, one_smul,
    ContinuousMap.sum_apply, ContinuousMap.coe_mk, Finset.sum_apply, Pi.single_apply,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_smul]

/-- If `PieceConvSpec` holds, a finite sum of convolution operators `pieceConv L (Λ l) (w l)` on a
step of length `0 < L ≤ 1` has norm at most `4 * B`. The hypothesis is the bound
`‖∑ l, w l σ • Λ l τ z‖ ≤ B * τ ^ (-(3 / 4)) * ‖z‖` on the combined kernel for `0 < τ ≤ 1`, with
`B ≥ 0`. Each `Λ l` is continuous in `τ > 0` and bounded by `C l * τ ^ (-(3 / 4))` with `C l ≥ 0`.
-/
theorem norm_sum_pieceConv_le (hV : PieceConvSpec) {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) {m : ℕ}
    (Λ : Fin m → ℝ → Z →L[ℝ] Y) (w : Fin m → C(Icc (0 : ℝ) L, ℝ)) (C : Fin m → ℝ)
    (hC : ∀ l, 0 ≤ C l) (hb : ∀ l τ, 0 < τ → τ ≤ 1 → ‖Λ l τ‖ ≤ C l * τ ^ (-(3 / 4 : ℝ)))
    (hc : ∀ l ζ, ContinuousOn (fun τ => Λ l τ ζ) (Ioi 0)) (B : ℝ) (hB : 0 ≤ B)
    (hcomb : ∀ (σ : Icc (0 : ℝ) L) (τ : ℝ), 0 < τ → τ ≤ 1 → ∀ z,
      ‖∑ l, w l σ • Λ l τ z‖ ≤ B * τ ^ (-(3 / 4 : ℝ)) * ‖z‖) :
    ‖∑ l, pieceConv L (Λ l) (w l)‖ ≤ 4 * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ζ => ?_
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
  rw [sum_pieceConv_apply hV hL hL1 Λ w C hC hb hc ζ s]
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2.trans hL1
  have hint : IntervalIntegrable (fun σ => B * ‖ζ‖ * ((s : ℝ) - σ) ^ (-(3 / 4 : ℝ))) volume 0 s := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := (s : ℝ)) (b := 0)
      (r := -(3 / 4 : ℝ)) (by norm_num)).comp_sub_left (s : ℝ)
    simp only [sub_self, sub_zero] at this
    exact this.const_mul _
  have hne : ∀ᵐ σ ∂(volume : Measure ℝ), σ ≠ (s : ℝ) := by
    simp [ae_iff, measure_singleton]
  have hae : ∀ᵐ σ ∂volume, σ ∈ Ioc (0 : ℝ) s →
      ‖∑ l, extendPiece (w l) σ • Λ l (s - σ) (extendPiece ζ σ)‖ ≤
        B * ‖ζ‖ * ((s : ℝ) - σ) ^ (-(3 / 4 : ℝ)) := by
    filter_upwards [hne] with σ hσ hmem
    have hlt : σ < s := lt_of_le_of_ne hmem.2 hσ
    have hσL : σ ∈ Icc (0 : ℝ) L := ⟨hmem.1.le, hmem.2.trans s.2.2⟩
    simp only [extendPiece_eq hL.le, projIcc_of_mem hL.le hσL]
    have h1 := hcomb ⟨σ, hσL⟩ (s - σ) (by linarith) (by linarith [hmem.1]) (ζ ⟨σ, hσL⟩)
    have h2 : 0 ≤ B * ((s : ℝ) - σ) ^ (-(3 / 4 : ℝ)) :=
      mul_nonneg hB (Real.rpow_nonneg (by linarith) _)
    calc _ ≤ B * ((s : ℝ) - σ) ^ (-(3 / 4 : ℝ)) * ‖ζ ⟨σ, hσL⟩‖ := h1
      _ ≤ B * ((s : ℝ) - σ) ^ (-(3 / 4 : ℝ)) * ‖ζ‖ :=
          mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm ζ _) h2
      _ = _ := by ring
  refine (intervalIntegral.norm_integral_le_of_norm_le hs0 hae hint).trans ?_
  have hsub := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(3 / 4 : ℝ))) (s : ℝ)
    (a := 0) (b := s)
  simp only [sub_self, sub_zero] at hsub
  rw [intervalIntegral.integral_const_mul, hsub, integral_rpow (Or.inl (by norm_num)),
    show (-(3 / 4 : ℝ) + 1) = 1 / 4 by norm_num, Real.zero_rpow (by norm_num)]
  have : (s : ℝ) ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hs0 hs1 (by norm_num)
  have h3 : 0 ≤ B * ‖ζ‖ := mul_nonneg hB (norm_nonneg ζ)
  calc B * ‖ζ‖ * (((s : ℝ) ^ (1 / 4 : ℝ) - 0) / (1 / 4)) = 4 * (B * ‖ζ‖) * (s : ℝ) ^ (1 / 4 : ℝ) := by
        ring
    _ ≤ 4 * (B * ‖ζ‖) * 1 := mul_le_mul_of_nonneg_left this (by positivity)
    _ = 4 * B * ‖ζ‖ := by ring

end Conv

section Fields

theorem isTestField_sum {m : ℕ} (c : Fin m → ℝ) (φ : Fin m → Space → Space)
    (h : ∀ l, IsTestField (φ l)) (s : Finset (Fin m)) : IsTestField (∑ l ∈ s, c l • φ l) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using isTest_zero
  · intro l s hl ih
    rw [Finset.sum_insert hl]
    exact isTestField_add (isTestField_smul _ (h l)) ih

theorem embedX_sum (hE : Freq.EmbedLinear) {m : ℕ} (c : Fin m → ℝ) (φ : Fin m → Space → Space)
    (h : ∀ l, IsTestField (φ l)) (s : Finset (Fin m)) :
    Freq.embedX (∑ l ∈ s, c l • φ l) = ∑ l ∈ s, c l • Freq.embedX (φ l) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have e := hE.2.1 0 0 (isDecayField_of_isTestField isTest_zero)
      (isDecayField_of_isTestField isTest_zero)
    simpa using e
  · intro l s hl ih
    rw [Finset.sum_insert hl, Finset.sum_insert hl,
      hE.1 _ _ (isDecayField_of_isTestField (isTestField_smul _ (h l)))
        (isDecayField_of_isTestField (isTestField_sum c φ h s)),
      hE.2.2 _ _ (isDecayField_of_isTestField (h l)), ih]

def advInt (φ : Space → Space) (b : ℝ) (ζ : ShellData) : Space → Space :=
  (Metric.closedBall (0 : Space) b).indicator
    (fun y => ∑ j : Fin 3, (φ y j • (ζ.1 j : Space → Space) y +
      (ζ.2 : Space → Space) y j • Freq.partialField φ j y))

theorem advectShell_eq (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ) (ζ : ShellData) :
    advectShell φ hφ b ζ = Freq.toLpOrZero 2 (advInt φ b ζ) := rfl

theorem memLp_advInt {φ : Space → Space} (hφ : IsTestField φ) (b : ℝ) (ζ : ShellData) :
    MemLp (advInt φ b ζ) 2 volume := by
  unfold advInt
  rw [memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Space) b)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hc : Continuous φ := hφ.1.continuous
  have hd : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  refine memLp_finsetSum _ fun j _ => MemLp.add ?_ ?_
  · have h1 : MemLp (fun y => φ y j) ⊤ volume :=
      Continuous.memLp_top_of_hasCompactSupport (by fun_prop)
        (hφ.2.1.comp_left (g := fun v : Space => v j) (by simp)) volume
    exact (h1.smul (Lp.memLp (ζ.1 j))).restrict _
  · have h6 : MemLp (fun y => (ζ.2 : Space → Space) y j) 6 volume :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (Lp.memLp ζ.2)
    have hp : MemLp (Freq.partialField φ j) ⊤ volume :=
      Continuous.memLp_top_of_hasCompactSupport (hd.clm_apply continuous_const)
        ((hφ.2.1.fderiv ℝ).comp_left (g := fun T : Space →L[ℝ] Space => T (unitVector j)) (by simp))
        volume
    exact ((MemLp.smul (r := 6) h6 hp).restrict _).mono_exponent (by norm_num)

theorem advInt_add {f g : Space → Space} (hf : IsTestField f) (hg : IsTestField g) (b : ℝ)
    (ζ : ShellData) : advInt (f + g) b ζ = advInt f b ζ + advInt g b ζ := by
  funext y
  have e : ∀ j, Freq.partialField (f + g) j y = Freq.partialField f j y + Freq.partialField g j y := by
    intro j
    have d : fderiv ℝ (f + g) y = fderiv ℝ f y + fderiv ℝ g y :=
      fderiv_add (hf.1.differentiable (by simp) y) (hg.1.differentiable (by simp) y)
    simp only [Freq.partialField, d, _root_.add_apply]
  simp only [advInt, Pi.add_apply]
  by_cases hy : y ∈ Metric.closedBall (0 : Space) b
  · simp only [indicator_of_mem hy, e, PiLp.add_apply, add_smul, smul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    abel
  · simp only [indicator_of_notMem hy, add_zero]

theorem advInt_smul (c : ℝ) {f : Space → Space} (hf : IsTestField f) (b : ℝ) (ζ : ShellData) :
    advInt (c • f) b ζ = c • advInt f b ζ := by
  funext y
  have e : ∀ j, Freq.partialField (c • f) j y = c • Freq.partialField f j y := by
    intro j
    have d : fderiv ℝ (c • f) y = c • fderiv ℝ f y :=
      fderiv_const_smul (hf.1.differentiable (by simp) y) c
    simp only [Freq.partialField, d, _root_.smul_apply]
  simp only [advInt, Pi.smul_apply]
  by_cases hy : y ∈ Metric.closedBall (0 : Space) b
  · simp only [indicator_of_mem hy, e, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_add, PiLp.smul_apply, smul_eq_mul, mul_smul, smul_comm ((ζ.2 : Space → Space) y j) c]
  · simp only [indicator_of_notMem hy, smul_zero]

theorem advectShell_sum {m : ℕ} (c : Fin m → ℝ) (φ : Fin m → Space → Space)
    (h : ∀ l, IsTestField (φ l)) (b : ℝ) (ζ : ShellData) (s : Finset (Fin m)) :
    advectShell (∑ l ∈ s, c l • φ l) (isTestField_sum c φ h s) b ζ =
      ∑ l ∈ s, c l • advectShell (φ l) (h l) b ζ := by
  classical
  rw [advectShell_eq]
  simp only [advectShell_eq]
  refine Finset.induction_on s ?_ ?_
  · have e0 := advInt_smul 0 isTest_zero b ζ
    rw [zero_smul, zero_smul] at e0
    have e1 := Freq.toLpOrZero_two_smul 0 (MemLp.zero : MemLp (0 : Space → Space) 2 volume)
    rw [zero_smul, zero_smul] at e1
    simp only [Finset.sum_empty, e0, e1]
  · intro l s hl ih
    rw [Finset.sum_insert hl, Finset.sum_insert hl,
      advInt_add (isTestField_smul _ (h l)) (isTestField_sum c φ h s), advInt_smul _ (h l),
      Freq.toLpOrZero_two_add ((memLp_advInt (h l) b ζ).const_smul _) (memLp_advInt (isTestField_sum c φ h s) b ζ),
      Freq.toLpOrZero_two_smul _ (memLp_advInt (h l) b ζ), ih]

theorem lambdaR3_sum {m : ℕ} (c : Fin m → ℝ) (φ : Fin m → Space → Space)
    (h : ∀ l, IsTestField (φ l)) (b τ : ℝ) (ζ : ShellData) :
    ∑ l, c l • lambdaR3 (φ l) (h l) b τ ζ =
      lambdaR3 (∑ l, c l • φ l) (isTestField_sum c φ h Finset.univ) b τ ζ := by
  simp only [lambdaR3, _root_.neg_apply, ContinuousLinearMap.comp_apply]
  rw [advectShell_sum c φ h b ζ Finset.univ]
  simp only [map_sum, map_smul, smul_neg, Finset.sum_neg_distrib]

theorem lambdaTorus_sum {m : ℕ} (c : Fin m → ℝ) (φ : Fin m → Space → Space)
    (h : ∀ l, IsTestField (φ l)) (b μ τ : ℝ) (ζ : ShellData) :
    ∑ l, c l • lambdaTorus (φ l) (h l) b μ τ ζ =
      lambdaTorus (∑ l, c l • φ l) (isTestField_sum c φ h Finset.univ) b μ τ ζ := by
  simp only [lambdaTorus, _root_.neg_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply]
  rw [advectShell_sum c φ h b ζ Finset.univ]
  simp only [map_sum, map_smul, smul_neg, Finset.sum_neg_distrib, Finset.smul_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun l _ => ?_)
  rw [smul_comm]

end Fields

end OpBounds.Internal


namespace OpBounds.Internal

end OpBounds.Internal

set_option maxHeartbeats 4000000 in
open OpBounds.Internal in
/-- The source, restriction and shift operators on sequences of pieces are bounded, uniformly in
`T`. This is `OperatorNormBounds`, from nine hypotheses: one `C ≥ 0` gives `‖r3Lambda A‖ ≤ C M` and
`‖torusLambda A T λ‖ ≤ C M` when every `‖A.r3Piece n‖ ≤ M`, bounds both restrictions, and the shifts
have norm at most `e^(-P/(4k))/θ` and `λ^(1/4)/θ`, on the torus for `0 < T ≤ 1`, `0 < λ < 1` and
`√T b ≤ 1/8`. For the sources the proof combines the terms into `lambdaR3` of one test field with
`Breakdown.Periodic.OpBounds.Internal.lambdaR3_sum`, whose embedding has norm at most `M`, and
integrates `τ^(-3/4)` with `Breakdown.Periodic.OpBounds.Internal.norm_sum_pieceConv_le`. -/
theorem operatorNormBounds (hS : SeqOpSpec) (hC : PieceCompSpec) (hV : PieceConvSpec)
    (hRL : R3LambdaBound) (hTL : TorusLambdaBound) (hRR : RestrictR3Bound) (hE : Freq.EmbedLinear)
    (hH : ∀ x : Freq.L2R, ContinuousOn (fun τ => Freq.heatDivFree τ x) (Ioi 0))
    (hF : ∀ (μ : ℝ) (x : Freq.L2R), 0 < μ → ContinuousOn (fun τ => sourceOp μ τ x) (Ioi 0)) :
    OperatorNormBounds := by
  -- Take the constants `C1`, `C2`, `C3` of the three hypotheses and `C4` of
  -- `restrictTorusFun_bound`.
  obtain ⟨C1, hC1, hb1⟩ := hRL
  obtain ⟨C2, hC2, hb2⟩ := hTL
  obtain ⟨C3, hC3, hb3⟩ := hRR
  have hC4 := restrictTorusFun_bound.choose_spec.1
  set C4 := restrictTorusFun_bound.choose
  -- The constant of the statement is the largest of `4 * C1`, `4 * C2`, `C3` and `C4`.
  have hK : 0 ≤ max (max (4 * C1) (4 * C2)) (max C3 C4) :=
    le_max_of_le_right (le_max_of_le_left hC3)
  refine ⟨max (max (4 * C1) (4 * C2)) (max C3 C4), hK, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- First bound, `‖r3Lambda A‖ ≤ C * M`. Entry `n` of the sequence operator is a sum of piece
  -- convolutions, of norm at most `4 * (C1 * M)`.
  · intro L b M A hL hL1 hM
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hn : ∀ n, ‖∑ l, pieceConv L (fun τ => lambdaR3 (A.field n l) (A.isTest n l) b τ)
        (A.weight n l)‖ ≤ 4 * (C1 * M) := by
      intro n
      refine norm_sum_pieceConv_le hV hL hL1 (fun l τ => lambdaR3 (A.field n l) (A.isTest n l) b τ)
        (A.weight n) (fun l => C1 * ‖Freq.embedX (A.field n l)‖)
        (fun l => mul_nonneg hC1 (norm_nonneg _)) ?_ ?_ (C1 * M) (mul_nonneg hC1 hM0) ?_
      · intro l τ h0 h1
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg hC1 (norm_nonneg _)) (Real.rpow_nonneg h0.le _)) fun z => ?_
        exact (hb1 _ _ b τ h0 z).trans (le_of_eq (by ring))
      · intro l z
        simp only [lambdaR3, _root_.neg_apply, ContinuousLinearMap.comp_apply]
        exact (hH _).neg
      · intro σ τ h0 h1 z
        show ‖∑ l, A.weight n l σ • lambdaR3 (A.field n l) (A.isTest n l) b τ z‖ ≤ _
        rw [lambdaR3_sum (fun l => A.weight n l σ) (A.field n) (A.isTest n) b τ z]
        refine (hb1 _ _ b τ h0 z).trans ?_
        rw [embedX_sum hE (fun l => A.weight n l σ) (A.field n) (A.isTest n) Finset.univ]
        have hr : ‖∑ l, A.weight n l σ • Freq.embedX (A.field n l)‖ ≤ M :=
          (ContinuousMap.norm_coe_le_norm (A.r3Piece n) σ).trans (hM n)
        have hp : 0 ≤ C1 * τ ^ (-(3 / 4 : ℝ)) := mul_nonneg hC1 (Real.rpow_nonneg h0.le _)
        calc C1 * τ ^ (-(3 / 4 : ℝ)) * ‖∑ l, A.weight n l σ • Freq.embedX (A.field n l)‖ * ‖z‖ ≤
            C1 * τ ^ (-(3 / 4 : ℝ)) * M * ‖z‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hp) (norm_nonneg _)
          _ = C1 * M * τ ^ (-(3 / 4 : ℝ)) * ‖z‖ := by ring
    show ‖seqOp _‖ ≤ _
    refine ((hS _ _ _ (4 * (C1 * M)) hn (by positivity)).2.1).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_left _ _)) hM0
  -- Second bound, `‖torusLambda A T lam‖ ≤ C * M`. The same argument on the torus, with `C2` and
  -- the scales `stepScale T lam n`.
  · intro b T lam M A hT hT1 hl hl1 hb hsb hM
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hL : 0 < 1 - lam := by linarith
    have hL1 : 1 - lam ≤ 1 := by linarith
    have hμ := isShellScale_step hT hT1 hl hl1.le hb hsb
    have hμτ : ∀ n τ, 0 < τ → τ ≤ 1 → stepScale T lam n * τ ≤ 1 := fun n τ h0 h1 =>
      (mul_le_of_le_one_left h0.le (stepScale_le_one hT1 hl hl1.le n)).trans h1
    have hn : ∀ n, ‖∑ l, pieceConv (1 - lam)
        (fun τ => lambdaTorus (A.field n l) (A.isTest n l) b (stepScale T lam n) τ)
        (A.weight n l)‖ ≤ 4 * (C2 * M) := by
      intro n
      refine norm_sum_pieceConv_le hV hL hL1
        (fun l τ => lambdaTorus (A.field n l) (A.isTest n l) b (stepScale T lam n) τ)
        (A.weight n) (fun l => C2 * ‖Freq.embedX (A.field n l)‖)
        (fun l => mul_nonneg hC2 (norm_nonneg _)) ?_ ?_ (C2 * M) (mul_nonneg hC2 hM0) ?_
      · intro l τ h0 h1
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg hC2 (norm_nonneg _)) (Real.rpow_nonneg h0.le _)) fun z => ?_
        exact (hb2 _ _ b _ τ (hμ n) h0 (hμτ n τ h0 h1) z).trans (le_of_eq (by ring))
      · intro l z
        simp only [lambdaTorus, _root_.neg_apply, _root_.smul_apply,
          ContinuousLinearMap.comp_apply]
        exact ((hF _ _ (stepScale_pos hT hl n)).const_smul
          ((stepScale T lam n) ^ (-(1 / 4 : ℝ)))).neg
      · intro σ τ h0 h1 z
        show ‖∑ l, A.weight n l σ • lambdaTorus (A.field n l) (A.isTest n l) b (stepScale T lam n) τ z‖ ≤ _
        rw [lambdaTorus_sum (fun l => A.weight n l σ) (A.field n) (A.isTest n) b _ τ z]
        refine (hb2 _ _ b _ τ (hμ n) h0 (hμτ n τ h0 h1) z).trans ?_
        rw [embedX_sum hE (fun l => A.weight n l σ) (A.field n) (A.isTest n) Finset.univ]
        have hr : ‖∑ l, A.weight n l σ • Freq.embedX (A.field n l)‖ ≤ M :=
          (ContinuousMap.norm_coe_le_norm (A.r3Piece n) σ).trans (hM n)
        have hp : 0 ≤ C2 * τ ^ (-(3 / 4 : ℝ)) := mul_nonneg hC2 (Real.rpow_nonneg h0.le _)
        calc C2 * τ ^ (-(3 / 4 : ℝ)) * ‖∑ l, A.weight n l σ • Freq.embedX (A.field n l)‖ * ‖z‖ ≤
            C2 * τ ^ (-(3 / 4 : ℝ)) * M * ‖z‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hp) (norm_nonneg _)
          _ = C2 * M * τ ^ (-(3 / 4 : ℝ)) * ‖z‖ := by ring
    show ‖seqOp _‖ ≤ _
    refine ((hS _ _ _ (4 * (C2 * M)) hn (by positivity)).2.1).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _)) hM0
  -- Third bound: the entries of `r3Restrict L b` have norm at most `C3`.
  · intro L b hL
    show ‖seqOp _‖ ≤ _
    refine ((hS _ _ _ C3 (fun _ => (hC _ _ L _ hL.le).2.trans (hb3 b)) hC3).2.1).trans ?_
    exact le_max_of_le_right (le_max_left _ _)
  -- Fourth bound: the entries of `torusRestrict (1 - lam) b T lam` have norm at most `C4`.
  · intro b T lam hT hT1 hl hl1 hb hsb
    have hR : ∀ n, ‖restrictTorus (stepScale T lam n) b‖ ≤ C4 := fun n =>
      LinearMap.mkContinuous_norm_le _ hC4 _
    show ‖seqOp _‖ ≤ _
    refine ((hS _ _ _ C4 (fun n => (hC _ _ (1 - lam) _ (by linarith)).2.trans (hR n)) hC4).2.1).trans ?_
    exact le_max_of_le_right (le_max_right _ _)
  -- Fifth bound, for `r3Shift F P k θ`, from the bound `Freq.norm_r3Shift_entry` on its entries.
  · intro F P k θ hP hk hθ
    have h0 : 0 ≤ Real.exp (-(P / k)) ^ (1 / 4 : ℝ) / θ :=
      div_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) hθ.le
    unfold r3Shift
    exact ((hS _ _ (fun _ => (0 : Piece Freq.X (MildFramework.stepLength P k) →L[ℝ]
      Piece Freq.X (MildFramework.stepLength P k))) _ (fun _ => by rw [norm_zero]; exact h0) h0).2.2.1 _
      (fun _ => Freq.norm_r3Shift_entry F P k hθ)).2
  -- Sixth bound, for `torusShift`, from `norm_torusShift_entry` in the same way.
  · intro hK T lam θ hT hT1 hl hl1 hθ
    have h0 : 0 ≤ lam ^ (1 / 4 : ℝ) / θ := div_nonneg (Real.rpow_nonneg hl.le _) hθ.le
    unfold torusShift
    exact ((hS _ _ (fun _ => (0 : Piece V (1 - lam) →L[ℝ] Piece V (1 - lam))) _
      (fun _ => by rw [norm_zero]; exact h0) h0).2.2.1 _
      (fun n => norm_torusShift_entry _ (1 - lam) _ h0)).2

end Breakdown.Periodic
