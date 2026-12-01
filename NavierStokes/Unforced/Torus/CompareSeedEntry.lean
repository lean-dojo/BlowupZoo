/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.CompareStatements
public import NavierStokes.Unforced.Transfer.StatementsLocal
public import PDE.Analysis.Complex.Definitions

/-!
# The seed carried through the shift: closed formulas on the whole space and on the torus

Applied to the seed of the linearized problem, `(1 - shift)⁻¹` gives at step `n` one heat operator
acting on the initial datum, which on the torus reads
`(λ^(1/4)/θ)ⁿ heat (T (λⁿ s + 1 - λⁿ)) (Jt e)`. `Breakdown.Periodic.r3SeedEntry` and
`Breakdown.Periodic.torusSeedEntry` prove these formulas from `InvSeriesEntry`, the chain formula of
each side and three further statements. On `ℝ³` the value is
`θ^(-n) heatX (s + λ^(-n) - 1) (dilX (λⁿ) (J e))`. `NavierStokes.Unforced.Torus.CompareFinal` passes
both to `Breakdown.Periodic.seedComparison`.

## Motivation

What is `(1 - shift)⁻¹` applied to the seed of the linearized problem, step by step? This
module gives the closed formulas on `ℝ³` and on the torus, the propositions
`Breakdown.Periodic.R3SeedEntry` and `Breakdown.Periodic.TorusSeedEntry`. It serves the
comparison of the seed parts in the torus chain (question `unforced`).

## The idea

The seed puts the free evolution of an initial datum in the first step and zero in all later
steps. By the Neumann series, `(1 - shift)⁻¹` of the seed has at step `n` the product of the
first `n` shift steps applied to that first piece. With the closed form of the product, the
semigroup law and, on `ℝ³`, the rule `D(μ) G(μ t) = G(t) D(μ)`, the result is one heat
operator applied to the datum: `θ^(-n) heatX(s + λ^(-n) - 1) dilX(λⁿ) J e` on `ℝ³`, and
`(λ^(1/4)/θ)ⁿ heat(T(λⁿ s + 1 - λⁿ)) Jt e` on the torus.

## Main results

* **all** `Breakdown.Periodic.r3SeedEntry`: for every framework `F` on `Freq.X` with
  `F.G = Freq.heatX` and `F.D = Freq.dilX`, `P > 0`, `k > 0`, `e^(-P/(4k)) < θ < 1`, every
  seed `J`, vector `e`, step `n` and time `s`, the value of
  `(1 - r3Shift)⁻¹ (r3Seed J e)` is the whole-space formula above. Hypotheses:
  `InvSeriesEntry`, `SeqOpSpec`, `R3ChainFormula`, `OperatorNormBounds`,
  `PieceOperatorStatement`.
* **all** `Breakdown.Periodic.torusSeedEntry`: for `0 < T ≤ 1`, `0 < λ < 1`,
  `λ^(1/4) < θ < 1`, every `Jt`, `e`, `n` and `s`, the value of
  `(1 - torusShift)⁻¹ (torusSeed Jt e)` is the torus formula above. Hypotheses:
  `InvSeriesEntry`, `SeqOpSpec`, `TorusChainFormula`, `OperatorNormBounds`,
  `PieceOperatorStatement`.
* **general lemma** `Breakdown.Periodic.CompareSeedEntry.Internal.inverse_seed`: for a weighted
  shift of norm below one, the `n`-th entry of `(1 - seqShift B)⁻¹ (seqSeed A e)` is
  `shiftChain B 0 n (A e)`.
* **all** `Breakdown.Periodic.CompareSeedEntry.Internal.r3_slot`,
  `Breakdown.Periodic.CompareSeedEntry.Internal.torus_slot`: the arithmetic of the heat times
  on the two sides.
* and 7 further lemmas.

## Relations

The hypotheses are proved by `Breakdown.Periodic.invSeriesEntry`,
`Breakdown.Periodic.r3ChainFormula`, `Breakdown.Periodic.torusChainFormula`,
`Breakdown.Periodic.operatorNormBounds` and `Breakdown.pieceOperator`.
`NavierStokes.Unforced.Torus.CompareFinal` passes the two formulas to
`Breakdown.Periodic.seedComparison`. The fractional analogue
`NavierStokes.Unforced.Frac.TorusCompareSeedEntry` reuses the internal lemmas.

## What stays open

Nothing inside the module: identities for all parameters as stated, from propositions proved
in other modules.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace Breakdown.Periodic

namespace CompareSeedEntry.Internal

theorem seqSeed_apply (hS : SeqOpSpec) {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (A : E →L[ℝ] X) (e : E) (n : ℕ) :
    seqSeed A e n = if n = 0 then A e else 0 := by
  have h0 : ∀ k : ℕ, ‖(fun _ : ℕ => (0 : X →L[ℝ] X)) k‖ ≤ 0 := fun _ => by simp
  have hid := ((hS X X (fun _ => 0) 0 h0 le_rfl).2.2.2 (ContinuousLinearMap.id ℝ X)).1
  have hex : ∃ T : E →L[ℝ] lp (fun _ : ℕ => X) ∞, ∀ e n, T e n = if n = 0 then A e else 0 :=
    ⟨(seqSeed (ContinuousLinearMap.id ℝ X)).comp A, fun e n => by
      rw [ContinuousLinearMap.comp_apply, hid]
      rfl⟩
  unfold seqSeed
  rw [dite_eq_left hex]
  exact hex.choose_spec e n

theorem seqShift_apply (hS : SeqOpSpec) {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (B : ℕ → X →L[ℝ] X) (C : ℝ) (hB : ∀ n, ‖B n‖ ≤ C) (hC : 0 ≤ C) :
    ∀ g n, seqShift B g n = if n = 0 then 0 else B (n - 1) (g (n - 1)) :=
  ((hS X X (fun _ => 0) C (fun _ => by simpa using hC) hC).2.2.1 B hB).1

/-- If `InvSeriesEntry` and `SeqOpSpec` hold, the `n`-th entry of
`Ring.inverse (1 - seqShift B) (seqSeed A e)` is `shiftChain B 0 n (A e)`. It assumes `‖B n‖ ≤ C`
for all `n`, with `0 ≤ C`, and `‖seqShift B‖ < 1`. `SeqOpSpec` gives the entries of `seqShift B` and
`seqSeed A e`, and `InvSeriesEntry` says that, when `‖seqShift B‖ < 1`, the `n`-th entry of
`Ring.inverse (1 - seqShift B) g` is the sum over `m ≤ n` of `shiftChain B m n (g m)`. -/
theorem inverse_seed (hN : InvSeriesEntry) (hS : SeqOpSpec) {E X : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : ℕ → X →L[ℝ] X) (C : ℝ) (hB : ∀ n, ‖B n‖ ≤ C) (hC : 0 ≤ C) (hlt : ‖seqShift B‖ < 1)
    (A : E →L[ℝ] X) (e : E) (n : ℕ) :
    (Ring.inverse (1 - seqShift B) (seqSeed A e)) n = shiftChain B 0 n (A e) := by
  rw [hN X B hlt (seqShift_apply hS B C hB hC) (seqSeed A e) n, Finset.sum_eq_single 0]
  · rw [seqSeed_apply hS, ite_eq_left rfl]
  · intro m _ hm
    rw [seqSeed_apply hS, ite_eq_right hm, map_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h

theorem shiftChain_zero_zero {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : ℕ → X →L[ℝ] X) : shiftChain B 0 0 = ContinuousLinearMap.id ℝ X := by
  simp [shiftChain]

theorem shiftChain_zero_add {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : ℕ → X →L[ℝ] X) (j : ℕ) : shiftChain B 0 (j + 1) = shiftChain B 0 (0 + j + 1) := by
  rw [Nat.zero_add]

theorem r3_slot
    (hadd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Freq.heatX (a + b) = (Freq.heatX a).comp (Freq.heatX b))
    (hDG : ∀ μ t : ℝ, 0 < μ → 0 ≤ t →
      (Freq.dilX μ).comp (Freq.heatX (μ * t)) = (Freq.heatX t).comp (Freq.dilX μ))
    {lam μ s : ℝ} (hl1 : lam < 1) (hμ : 0 < μ) (hμl : μ ≤ lam) (hs : 0 ≤ s) (x : Freq.X) {w : Freq.X}
    (hw : w = Freq.heatX (1 - lam) x) :
    Freq.dilX μ (Freq.heatX (μ * s + lam - μ) w) = Freq.heatX (s + μ⁻¹ - 1) (Freq.dilX μ x) := by
  subst hw
  have ha : 0 ≤ μ * s + lam - μ := by nlinarith
  have ht : 0 ≤ s + μ⁻¹ - 1 := by
    have := (one_le_inv₀ hμ).2 (hμl.trans hl1.le)
    linarith
  have heq : μ * s + lam - μ + (1 - lam) = μ * (s + μ⁻¹ - 1) := by
    rw [mul_sub, mul_add, mul_inv_cancel₀ hμ.ne']
    ring
  have h1 : Freq.heatX (μ * s + lam - μ) (Freq.heatX (1 - lam) x) =
      Freq.heatX (μ * (s + μ⁻¹ - 1)) x := by
    rw [← heq, hadd _ _ ha (by linarith), ContinuousLinearMap.comp_apply]
  have h2 : Freq.dilX μ (Freq.heatX (μ * (s + μ⁻¹ - 1)) x) =
      Freq.heatX (s + μ⁻¹ - 1) (Freq.dilX μ x) := by
    rw [← ContinuousLinearMap.comp_apply (Freq.dilX μ) (Freq.heatX (μ * (s + μ⁻¹ - 1))), hDG μ _ hμ ht,
      ContinuousLinearMap.comp_apply]
  exact (congrArg (Freq.dilX μ) h1).trans h2

theorem torus_slot {T lam μ s : ℝ} (hT : 0 < T) (hl1 : lam < 1) (hμl : μ ≤ lam) (hμ : 0 ≤ μ)
    (hs : 0 ≤ s) (x : V) :
    heat (T * (μ * s + lam - μ)) (heat (T * (1 - lam)) x) = heat (T * (μ * s + 1 - μ)) x := by
  have ha : 0 ≤ T * (μ * s + lam - μ) := mul_nonneg hT.le (by nlinarith)
  have hb : 0 ≤ T * (1 - lam) := mul_nonneg hT.le (by linarith)
  rw [← ContinuousLinearMap.comp_apply (heat _), ← heat_add _ _ ha hb,
    show T * (μ * s + lam - μ) + T * (1 - lam) = T * (μ * s + 1 - μ) by ring]

end CompareSeedEntry.Internal

open CompareSeedEntry.Internal

/-- `InvSeriesEntry`, `SeqOpSpec`, `R3ChainFormula`, `OperatorNormBounds` and
`PieceOperatorStatement` imply `R3SeedEntry`. It is the closed form of `(1 - r3Shift)⁻¹` applied to
the seed on `ℝ³`: for a framework `F` on `Freq.X` with `F.G = Freq.heatX` and `F.D = Freq.dilX`,
`P > 0`, `k > 0`, `λ = e^(-P/k)` and `λ^(1/4) < θ < 1`, `Ring.inverse (1 - r3Shift F P k θ) (r3Seed
F P k J e) n s = (θ⁻¹)^n • Freq.heatX (s + (λ^n)⁻¹ - 1) (Freq.dilX (λ^n) (J e))`. Here `J` is a
bounded linear map into `Freq.X`, `n` a step and `s` a time in `[0, MildFramework.stepLength P k]`.
-/
theorem r3SeedEntry (hN : InvSeriesEntry) (hS : SeqOpSpec) (hCh : R3ChainFormula)
    (hO : OperatorNormBounds) (hP : PieceOperatorStatement) : R3SeedEntry := by
  intro F hG hD P k θ E _ _ J hPk hk hθ hθ1 e n s
  obtain ⟨C, -, -, -, -, -, hr3, -⟩ := hO
  have hl : 0 < Real.exp (-(P / k)) := Real.exp_pos _
  have hPk' : 0 < P / k := div_pos hPk (Nat.cast_pos.2 hk)
  have hl1 : Real.exp (-(P / k)) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hPk')
  have hθ0 : 0 < θ := lt_trans (Real.rpow_pos_of_pos hl _) hθ
  have hnorm : ‖r3Shift F P k θ‖ < 1 :=
    lt_of_le_of_lt (hr3 F P k θ hPk hk hθ0) ((div_lt_one hθ0).2 hθ)
  have hL : 0 < MildFramework.stepLength P k := sub_pos.2 hl1
  have hfree : ∀ (x : Freq.X) (t : Icc (0 : ℝ) (MildFramework.stepLength P k)),
      F.stepFree P k x t = Freq.heatX t x := fun x t =>
    ((hP Freq.X F.toHeatBilinear _ hL).2.2.1 x t).trans
      (congrArg (fun G : ℝ → Freq.X →L[ℝ] Freq.X => G t x) hG)
  have hadd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      Freq.heatX (a + b) = (Freq.heatX a).comp (Freq.heatX b) := by
    rewrite [← hG]
    exact F.G_add
  have hDG : ∀ μ t : ℝ, 0 < μ → 0 ≤ t →
      (Freq.dilX μ).comp (Freq.heatX (μ * t)) = (Freq.heatX t).comp (Freq.dilX μ) := by
    rewrite [← hG, ← hD]
    exact F.D_G
  have hD1 : Freq.dilX 1 = ContinuousLinearMap.id ℝ Freq.X := by
    rewrite [← hD]
    exact F.D_one
  have key : (Ring.inverse (1 - r3Shift F P k θ) (r3Seed F P k J e)) n =
      shiftChain (r3Step F P k θ) 0 n (F.stepFree P k (J e)) :=
    inverse_seed hN hS (r3Step F P k θ) ‖r3Step F P k θ 0‖ (fun _ => le_rfl) (norm_nonneg _) hnorm
      ((F.stepFree P k).comp J) e n
  refine Eq.trans (congrArg (fun f : Piece Freq.X (MildFramework.stepLength P k) => f s) key) ?_
  rcases n with _ | j
  · refine (DFunLike.congr_fun (DFunLike.congr_fun (shiftChain_zero_zero (r3Step F P k θ)) _) s).trans
      ((hfree (J e) s).trans ?_)
    simp only [pow_zero, inv_one, one_smul, add_sub_cancel_right, hD1, ContinuousLinearMap.id_apply]
  · have hend : pieceEnd (MildFramework.stepLength P k) (F.stepFree P k (J e)) =
        Freq.heatX (1 - Real.exp (-(P / k))) (J e) :=
      (pieceEnd_eq hL.le _).trans (hfree (J e) _)
    have hc := hCh F hG hD P k θ hPk hk (F.stepFree P k (J e)) 0 j s
    refine (DFunLike.congr_fun (DFunLike.congr_fun (shiftChain_zero_add (r3Step F P k θ) j) _) s).trans
      (hc.trans ?_)
    exact congrArg (HSMul.hSMul ((θ⁻¹) ^ (j + 1))) (r3_slot hadd hDG hl1 (pow_pos hl (j + 1))
      (pow_le_of_le_one hl.le hl1.le (Nat.succ_ne_zero j)) s.2.1 (J e) hend)

/-- `InvSeriesEntry`, `SeqOpSpec`, `TorusChainFormula`, `OperatorNormBounds` and
`PieceOperatorStatement` imply `TorusSeedEntry`. It is the closed form of `(1 - torusShift)⁻¹`
applied to the seed on the torus: for `0 < T ≤ 1`, `0 < lam < 1`, `lam^(1/4) < θ < 1` and a proof
`hK` of `KernelSharpBound`, `Ring.inverse (1 - torusShift hK T lam θ hT hT1 hl hl1) (torusSeed hK T
lam hT hT1 hl hl1 Jt e) n s = (lam^(1/4)/θ)^n • heat (T * (lam^n * s + 1 - lam^n)) (Jt e)`. Here
`Jt` is a bounded linear map into `V`, `n` a step and `s` a time in `[0, 1 - lam]`. -/
theorem torusSeedEntry (hN : InvSeriesEntry) (hS : SeqOpSpec) (hCh : TorusChainFormula)
    (hO : OperatorNormBounds) (hP : PieceOperatorStatement) : TorusSeedEntry := by
  intro hK T lam θ hT hT1 hl hl1 E _ _ Jt hlt hθ hθ1 e n s
  obtain ⟨C, -, -, -, -, -, -, htor⟩ := hO
  have hθ0 : 0 < θ := lt_trans (Real.rpow_pos_of_pos hl _) hθ
  have hnorm : ‖torusShift hK T lam θ hT hT1 hl hl1‖ < 1 :=
    lt_of_le_of_lt (htor hK T lam θ hT hT1 hl hl1 hθ0) ((div_lt_one hθ0).2 hθ)
  have hL : 0 < 1 - lam := sub_pos.2 hlt
  have hB : ∀ i, ‖torusStep hK T lam θ hT hT1 hl hl1 i‖ ≤ ‖lam ^ (1 / 4 : ℝ) / θ‖ := fun i => by
    unfold torusStep
    refine (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_pieceFree_le _ _)).trans
        (pieceEnd_norm_le _))
  have key : (Ring.inverse (1 - torusShift hK T lam θ hT hT1 hl hl1)
      (torusSeed hK T lam hT hT1 hl hl1 Jt e)) n =
      shiftChain (torusStep hK T lam θ hT hT1 hl hl1) 0 n
        ((stepFrame hK (stepScale T lam 0) (stepScale_pos hT hl 0)
          (stepScale_le_one hT1 hl hl1 0)).pieceFree (1 - lam) (Jt e)) :=
    inverse_seed hN hS (torusStep hK T lam θ hT hT1 hl hl1) _ hB (norm_nonneg _) hnorm _ e n
  have hfree : ∀ t : Icc (0 : ℝ) (1 - lam),
      (stepFrame hK (stepScale T lam 0) (stepScale_pos hT hl 0)
        (stepScale_le_one hT1 hl hl1 0)).pieceFree (1 - lam) (Jt e) t = heat (T * t) (Jt e) :=
    fun t => by
      refine ((hP V _ (1 - lam) hL).2.2.1 (Jt e) t).trans ?_
      show heat (stepScale T lam 0 * t) (Jt e) = _
      rw [stepScale, pow_zero, mul_one]
  rw [key]
  rcases n with _ | j
  · rw [shiftChain_zero_zero, ContinuousLinearMap.id_apply, hfree]
    simp only [pow_zero, one_smul, one_mul, add_sub_cancel_right]
  · have hc := hCh hK T lam θ hT hT1 hl hl1 hlt
      ((stepFrame hK (stepScale T lam 0) (stepScale_pos hT hl 0)
        (stepScale_le_one hT1 hl hl1 0)).pieceFree (1 - lam) (Jt e)) 0 j s
    rw [zero_add] at hc
    rw [hc, pieceEnd_eq hL.le, hfree, stepScale, pow_zero, mul_one]
    exact congrArg _ (torus_slot hT hlt (pow_le_of_le_one hl.le hl1 (Nat.succ_ne_zero j))
      (pow_nonneg hl.le _) s.2.1 (Jt e))

end Breakdown.Periodic
