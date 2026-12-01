/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
public import PDE.Analysis.Complex.Definitions

/-!
# Symbols of test fields are dense in `X` and in the graph of the Laplacian

Symbols of test fields approximate every `χ` in `X`, and when `ψ = 4π²|ξ|² χ` is also in `X` they
approximate `χ` and `ψ` at once, the second by the symbols of `-Δφ`. The main result is
`Breakdown.Freq.testDenseGraphDense`: if `NiceDense` and `NiceApprox` hold, then `TestDenseGraph`
holds and `testSpan` is dense in `X` (`TestDense`). `NavierStokes.Unforced.FreqTr.Realization`
closes it as `Breakdown.Freq.testDense_holds`, which gives the field `test_dense` of
`Breakdown.Freq.realization`.

## Motivation

The notion of a realization asks for a dense subspace of `X` whose elements are symbols of
smooth, compactly supported, divergence-free fields (fields `test` and `test_dense` of
`Breakdown.Realization`). The passage from weak to mild solutions needs more: density in the
graph of `-Δ`. The module derives both from the two approximation steps of the folder. It
serves the realization of the equations on the Fourier side (step 1 of the chain;
question `unforced`). Every headline chain reaches it.

## The idea

Density in the graph: given `χ` and `ψ = 4π²|ξ|² χ` in `X`, first pick a nice symbol `m` close
to `χ` with `4π²|ξ|² m` close to `ψ` (statement `NiceDense`), then a test field whose symbol is
close to `m`, again together with the Laplacian (statement `NiceApprox`). The triangle
inequality gives the claim. Density in `X`: an element `x` of `X` is close to its restriction
`χ` to a large ball `|ξ| ≤ R`. The restriction lies in `X`, because the indicator of a ball is
real and even, and `4π²|ξ|² χ` lies in `X` because the factor is bounded on the ball. So the
pair is in the graph and the first part applies.

## Main results

* **all** `Breakdown.Freq.testDenseGraphDense`: if `NiceDense` and `NiceApprox` hold, then for
  all `χ`, `ψ` in `X` with `ψ = 4π²|ξ|² χ` and every `ε > 0` there is a test field `φ` with
  `‖embedX φ - χ‖ < ε` and `‖embedX (negSsp φ) - ψ‖ < ε` (`TestDenseGraph`), and `testSpan` is
  dense in `X` (`TestDense`). The hypothesis `FieldOpRealized` is not used.
* **all** `Breakdown.Freq.Internal.TestDense.testDenseGraph_of`,
  `Breakdown.Freq.Internal.TestDense.testDense_of`: the two parts separately; the second
  follows from the first.
* **general lemma** `Breakdown.Freq.Internal.TestDense.mem_sig_of_ae`: the product of an element of
  `X` with an even real function, if it is in `L²`, lies in `Sig`.
* **general lemma** `Breakdown.Freq.Internal.TestDense.memLp_smul_of_bounded`: the product of an
  element of `L²` with a bounded measurable real function is in `L²`.

There are 7 further lemmas.

* **general lemma** `Breakdown.Freq.exists_mul`, in the last section of the file: basic facts that
  several modules use. Each has its own docstring.

## Relations

`NavierStokes.Unforced.FreqTr.NiceDense` and `NavierStokes.Unforced.FreqTr.NiceApprox` prove
the hypotheses. `NavierStokes.Unforced.FreqTr.Realization` closes the theorem as
`Breakdown.Freq.testDense_holds`, which 29 modules use; it supplies the field `test_dense` of
`Breakdown.Freq.realization`. `NavierStokes.Unforced.Cert.TestDense` and
`NavierStokes.Unforced.CertTorus.VelocityOfSymbol` reuse two lemmas.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.TestDense

theorem ae_comp_neg {f f' : Space → Coef} (h : f =ᵐ[volume] f') :
    (fun ξ => f (-ξ)) =ᵐ[volume] fun ξ => f' (-ξ) :=
  (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving.quasiMeasurePreserving.ae_eq_comp h

/-- The product of an element of `X` with an even real function, if it is in `L²`, lies in `Sig`. -/
theorem mem_sig_of_ae (x : X) (g : Space → ℝ) (hg : ∀ ξ, g (-ξ) = g ξ) (y : L2C)
    (hy : (y : Space → Coef) =ᵐ[volume] fun ξ => g ξ • (x : L2C) ξ) : y ∈ Sig := by
  have hx := x.2
  simp only [Sig, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hx ⊢
  obtain ⟨e1, e2⟩ := hx
  refine ⟨?_, ?_⟩
  · rcases fieldOp_cases (fun ξ => -ξ) (fun _ => conjVec) with h0 | hR
    · have hr : reflConj = 0 := h0
      rw [hr] at e1 ⊢
      have hx0 : (x : L2C) = 0 := by simpa using e1.symm
      have hy0 : y = 0 := by
        apply Lp.ext
        filter_upwards [hy, Lp.coeFn_zero Coef 2 (volume : Measure Space)] with ξ h1 h2
        rw [h1, h2, hx0]
        simp
      simp [hy0]
    · apply Lp.ext
      filter_upwards [hR y, ae_comp_neg hy, hR (x : L2C), hy] with ξ h1 h2 h3 h4
      have h2' : y (-ξ) = g (-ξ) • (x : L2C) (-ξ) := h2
      have h3' : (reflConj (x : L2C)) ξ = conjVec ((x : L2C) (-ξ)) := h3
      rw [e1] at h3'
      have h1' : (reflConj y) ξ = conjVec (y (-ξ)) := h1
      rw [h1', h2', map_smul, hg, ← h3', h4]
  · rcases fieldOp_cases id longitudinal with h0 | hR
    · rw [h0]
      rfl
    · apply Lp.ext
      filter_upwards [hR y, hR (x : L2C), hy, Lp.coeFn_zero Coef 2 (volume : Measure Space)]
        with ξ h1 h2 h3 h4
      rw [e2, h4] at h2
      rw [h1, h4, id, h3, map_smul]
      simp only [id] at h2
      rw [← h2]
      simp

/-- The product of an element of `L²` with a bounded measurable real function is in `L²`. -/
theorem memLp_smul_of_bounded (x : L2C) (g : Space → ℝ) (hg : Measurable g) (C : ℝ)
    (hC : ∀ ξ, |g ξ| ≤ C) : MemLp (fun ξ => g ξ • (x : Space → Coef) ξ) 2 volume :=
  (Lp.memLp x).of_le_mul (c := C) (hg.aestronglyMeasurable.smul (Lp.aestronglyMeasurable x))
    (Filter.Eventually.of_forall fun ξ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _))

theorem norm_sub_toLp (a : L2C) {f : Space → Coef} (hf : MemLp f 2 volume) :
    ‖a - hf.toLp f‖ = (eLpNorm (fun ξ => a ξ - f ξ) 2 volume).toReal := by
  rw [Lp.norm_def]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sub a (hf.toLp f), hf.coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.sub_apply, h2]

theorem norm_toLp_sub (a : L2C) {f : Space → Coef} (hf : MemLp f 2 volume) :
    ‖hf.toLp f - a‖ = (eLpNorm (fun ξ => f ξ - a ξ) 2 volume).toReal := by
  rw [Lp.norm_def]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) a, hf.coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.sub_apply, h2]

theorem continuous_sspFactor : Continuous sspFactor :=
  show Continuous fun ξ : Space => 4 * π ^ 2 * ‖ξ‖ ^ 2 from continuous_const.mul (continuous_norm.pow 2)

theorem testDenseGraph_of (h2 : NiceDense) (h3 : NiceApprox) : TestDenseGraph := by
  intro χ ψ hχψ ε hε
  obtain ⟨m, hm, hm1, hm2⟩ := h2 χ ψ hχψ (ε / 2) (half_pos hε)
  obtain ⟨φ, hφ, hφ1, hφ2⟩ := h3 m hm (ε / 2) (half_pos hε)
  have hmc : Continuous m := hm.1.continuous
  have hmL : MemLp m 2 volume := hmc.memLp_of_hasCompactSupport hm.2.1
  have hlc : Continuous (fun ξ => sspFactor ξ • m ξ) := continuous_sspFactor.smul hmc
  have hms : HasCompactSupport m := hm.2.1
  have hls : HasCompactSupport (fun ξ => sspFactor ξ • m ξ) :=
    HasCompactSupport.smul_left (f := sspFactor) hms
  have hlL : MemLp (fun ξ => sspFactor ξ • m ξ) 2 volume := hlc.memLp_of_hasCompactSupport hls
  refine ⟨φ, hφ, ?_, ?_⟩
  · change ‖(embedX φ : L2C) - (χ : L2C)‖ < ε
    calc ‖(embedX φ : L2C) - (χ : L2C)‖
        ≤ ‖(embedX φ : L2C) - hmL.toLp m‖ + ‖hmL.toLp m - (χ : L2C)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := by
          rw [norm_sub_toLp, norm_toLp_sub]
          exact add_lt_add hφ1 hm1
      _ = ε := add_halves ε
  · change ‖(embedX (negSsp φ) : L2C) - (ψ : L2C)‖ < ε
    calc ‖(embedX (negSsp φ) : L2C) - (ψ : L2C)‖
        ≤ ‖(embedX (negSsp φ) : L2C) - hlL.toLp _‖ + ‖hlL.toLp _ - (ψ : L2C)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := by
          rw [norm_sub_toLp, norm_toLp_sub]
          exact add_lt_add hφ2 hm2
      _ = ε := add_halves ε

theorem closedBall_indicator_even (R : ℝ) (f : Space → ℝ) (hf : ∀ ξ, f (-ξ) = f ξ) (ξ : Space) :
    (Metric.closedBall (0 : Space) R).indicator f (-ξ) =
      (Metric.closedBall (0 : Space) R).indicator f ξ := by
  simp only [Set.indicator, Metric.mem_closedBall, dist_zero_right, norm_neg, hf]

theorem sspFactor_neg (ξ : Space) : sspFactor (-ξ) = sspFactor ξ := by
  simp only [sspFactor, norm_neg]

theorem testDense_of (hG : TestDenseGraph) : TestDense := by
  rw [TestDense, Metric.dense_iff]
  intro x ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨G, hGc, hGn, -, -⟩ := (Lp.memLp (x : L2C)).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ε := ENNReal.ofReal (ε / 4)) (ENNReal.ofReal_pos.2 hε4).ne'
  obtain ⟨R, hR⟩ := hGc.isCompact.isBounded.subset_closedBall (0 : Space)
  have hGz : ∀ ξ, ξ ∉ Metric.closedBall (0 : Space) R → G ξ = 0 :=
    fun ξ hξ => image_eq_zero_of_notMem_tsupport (fun h => hξ (hR h))
  let g1 : Space → ℝ := (Metric.closedBall (0 : Space) R).indicator (fun _ => 1)
  let g2 : Space → ℝ := (Metric.closedBall (0 : Space) R).indicator sspFactor
  have hm1 : Measurable g1 :=
    measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have hm2 : Measurable g2 :=
    continuous_sspFactor.measurable.indicator Metric.isClosed_closedBall.measurableSet
  have hb1 : ∀ ξ, |g1 ξ| ≤ 1 := by
    intro ξ
    by_cases h : ξ ∈ Metric.closedBall (0 : Space) R <;> simp [g1, h]
  have hb2 : ∀ ξ, |g2 ξ| ≤ 4 * π ^ 2 * R ^ 2 := by
    intro ξ
    by_cases h : ξ ∈ Metric.closedBall (0 : Space) R
    · have hn : ‖ξ‖ ≤ R := by simpa using h
      have hl : 0 ≤ sspFactor ξ := by unfold sspFactor; positivity
      rw [show g2 ξ = sspFactor ξ from Set.indicator_of_mem h _, abs_of_nonneg hl]
      unfold sspFactor
      have : ‖ξ‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [pi_pos]
    · rw [show g2 ξ = 0 from Set.indicator_of_notMem h _, abs_zero]
      positivity
  have he1 : ∀ ξ, g1 (-ξ) = g1 ξ := closedBall_indicator_even R _ (fun _ => rfl)
  have he2 : ∀ ξ, g2 (-ξ) = g2 ξ := closedBall_indicator_even R _ sspFactor_neg
  have hL1 := memLp_smul_of_bounded (x : L2C) g1 hm1 1 hb1
  have hL2 := memLp_smul_of_bounded (x : L2C) g2 hm2 _ hb2
  let χ : X := ⟨hL1.toLp _, mem_sig_of_ae x g1 he1 _ hL1.coeFn_toLp⟩
  let ψ : X := ⟨hL2.toLp _, mem_sig_of_ae x g2 he2 _ hL2.coeFn_toLp⟩
  have hssp : IsSspOf χ ψ := by
    filter_upwards [hL1.coeFn_toLp, hL2.coeFn_toLp] with ξ h1 h2
    change (hL2.toLp _ : Space → Coef) ξ = sspFactor ξ • (hL1.toLp _ : Space → Coef) ξ
    rw [h1, h2]
    by_cases h : ξ ∈ Metric.closedBall (0 : Space) R <;> simp [g1, g2, h]
  obtain ⟨φ, hφ, hφ1, -⟩ := hG χ ψ hssp (ε / 2) (half_pos hε)
  have hχx : ‖χ - x‖ ≤ ε / 4 := by
    change ‖hL1.toLp _ - (x : L2C)‖ ≤ ε / 4
    rw [norm_toLp_sub]
    apply ENNReal.toReal_le_of_le_ofReal hε4.le
    refine le_trans (eLpNorm_mono
      (hL1.aestronglyMeasurable.sub (Lp.aestronglyMeasurable _)) fun ξ => ?_) hGn
    by_cases h : ξ ∈ Metric.closedBall (0 : Space) R
    · simp [g1, h]
    · simp [g1, h, hGz ξ h]
  refine ⟨embedX φ, ?_, Submodule.subset_span ⟨φ, hφ, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖embedX φ - x‖ ≤ ‖embedX φ - χ‖ + ‖χ - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 4 := add_lt_add_of_lt_of_le hφ1 hχx
    _ < ε := by linarith

end Internal.TestDense

open Internal.TestDense in
/-- If `NiceDense` and `NiceApprox` hold, symbols of test fields are dense in the graph of the
Laplacian (`TestDenseGraph`) and in `X` (`TestDense`). `TestDenseGraph` says that for all `χ`, `ψ`
in `X` with `ψ = 4π²|ξ|² χ` and every `ε > 0` there is a test field `φ` with `‖embedX φ - χ‖ < ε`
and `‖embedX (negSsp φ) - ψ‖ < ε`, and `TestDense` that `testSpan` is dense in `X`. The hypothesis
`FieldOpRealized` is not used. -/
theorem testDenseGraphDense (_h1 : FieldOpRealized) (h2 : NiceDense) (h3 : NiceApprox) :
    TestDenseGraph ∧ TestDense :=
  ⟨testDenseGraph_of h2 h3, testDense_of (testDenseGraph_of h2 h3)⟩

end Breakdown.Freq

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Freq

open MeasureTheory Set Real Filter in
open scoped ENNReal Topology FourierTransform in
/-- Let `x` be in `X` and let `c : ℝ³ → ℝ` be measurable with `|c ξ| ≤ C` and `c (-ξ) = c ξ` for
every `ξ`. Then there is `z` in `X` that is almost everywhere `ξ ↦ c ξ • x ξ`. The product is
in `L²` because `c` is bounded, and it stays in `X` because `c` is real and even. -/
theorem exists_mul (x : X) (c : Space → ℝ) (hc : Measurable c) (C : ℝ)
    (hC : ∀ ξ, |c ξ| ≤ C) (he : ∀ ξ, c (-ξ) = c ξ) :
    ∃ z : X, ((z : L2C) : Space → Coef) =ᵐ[volume] fun ξ => c ξ • (x : L2C) ξ := by
  have hmem := Internal.TestDense.memLp_smul_of_bounded (x : L2C) c hc C hC
  refine ⟨⟨hmem.toLp _, ?_⟩, hmem.coeFn_toLp⟩
  exact Internal.TestDense.mem_sig_of_ae x c he _ hmem.coeFn_toLp

end Breakdown.Freq
