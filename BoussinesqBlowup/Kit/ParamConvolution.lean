/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Hypotheses
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Smooth dependence of kernel integrals on a parameter

For a locally integrable kernel `k` and a family `F p` jointly smooth in `(p, x)` on `S × V` and
vanishing outside a fixed ball, the convolution `(p, x) ↦ ∫ k y • F p (x - y) dy` is jointly
smooth (`paramKernel_contDiffOn`). Applied to the Newtonian potential, this makes the potential
and the Biot-Savart velocity of a vorticity that depends smoothly on time jointly smooth in time
and space (`biotSavart_contDiffOn_Icc`).
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology

namespace BoussinesqBlowup.Kit

/-- The joint derivative of a family vanishing outside a ball vanishes there too. -/
theorem paramKernel_contDiffOn_aux0 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set P) (hU : UniqueDiffOn ℝ S)
    (F : P → V → E) (ρ : ℝ)
    (hsupp : ∀ p ∈ S, ∀ x, x ∉ closedBall (0 : V) ρ → F p x = 0) :
    ∀ p ∈ S, ∀ x, x ∉ closedBall (0 : V) ρ →
      fderivWithin ℝ (fun z : P × V ↦ F z.1 z.2) (S ×ˢ univ) (p, x) = 0 := by
  intro p hp x hx
  have hopen : IsOpen ((closedBall (0 : V) ρ)ᶜ) := isClosed_closedBall.isOpen_compl
  have hev : (fun z : P × V ↦ F z.1 z.2) =ᶠ[𝓝[S ×ˢ univ] (p, x)] fun _ ↦ 0 := by
    have hmem : {z : P × V | z.2 ∈ (closedBall (0 : V) ρ)ᶜ} ∈ 𝓝 (p, x) :=
      (hopen.preimage continuous_snd).mem_nhds hx
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with z hz hzS
    exact hsupp z.1 hzS.1 z.2 hz
  have h0 : HasFDerivWithinAt (fun z : P × V ↦ F z.1 z.2) (0 : P × V →L[ℝ] E) (S ×ˢ univ) (p, x) :=
    (hasFDerivWithinAt_const (0 : E) (p, x) (S ×ˢ univ)).congr_of_eventuallyEq hev (hsupp p hp x hx)
  exact h0.fderivWithin ((hU.prod uniqueDiffOn_univ) (p, x) ⟨hp, mem_univ _⟩)

/-- A locally integrable kernel against a continuous function vanishing outside a ball is
integrable, `y ↦ k y • H (x - y)`. -/
theorem paramKernel_contDiffOn_auxInt {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : V → ℝ) (hk : LocallyIntegrable k volume) (H : V → E) (hH : Continuous H) (ρ : ℝ)
    (hs : ∀ x, x ∉ closedBall (0 : V) ρ → H x = 0) (x : V) :
    Integrable (fun y ↦ k y • H (x - y)) volume := by
  apply hk.integrable_smul_right_of_hasCompactSupport (hH.comp (continuous_const.sub continuous_id))
  refine HasCompactSupport.intro (isCompact_closedBall x ρ) (fun y hy ↦ ?_)
  apply hs
  intro h
  apply hy
  rw [mem_closedBall] at h ⊢
  rw [dist_comm]
  simpa [dist_eq_norm] using h

/-- Differentiation under the kernel integral: if `F` has continuous joint derivative `G` on
`S × V` and both vanish outside a ball, then `(p, x) ↦ ∫ k y • F p (x - y) dy` has derivative
`∫ k y • G p (x - y) dy`. -/
theorem paramKernel_contDiffOn_aux1 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
    {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set P) (hS : Convex ℝ S) (hSc : IsClosed S) (k : V → ℝ) (hk : LocallyIntegrable k volume)
    (F : P → V → E) (G : P → V → (P × V →L[ℝ] E)) (ρ : ℝ)
    (hFc : ContinuousOn (fun z : P × V ↦ F z.1 z.2) (S ×ˢ univ))
    (hGc : ContinuousOn (fun z : P × V ↦ G z.1 z.2) (S ×ˢ univ))
    (hFG : ∀ z ∈ S ×ˢ univ, HasFDerivWithinAt (fun w : P × V ↦ F w.1 w.2) (G z.1 z.2) (S ×ˢ univ) z)
    (hsF : ∀ p ∈ S, ∀ x, x ∉ closedBall (0 : V) ρ → F p x = 0)
    (hsG : ∀ p ∈ S, ∀ x, x ∉ closedBall (0 : V) ρ → G p x = 0) :
    ∀ z ∈ S ×ˢ univ, HasFDerivWithinAt (fun w : P × V ↦ ∫ y, k y • F w.1 (w.2 - y))
      (∫ y, k y • G z.1 (z.2 - y)) (S ×ˢ univ) z := by
  rintro ⟨p₀, x₀⟩ ⟨hp₀, -⟩
  have hρ : ∀ x : V, x ∉ closedBall (0 : V) ρ ↔ ρ < ‖x‖ := fun x ↦ by norm_num
  have hFsl : ∀ p ∈ S, Continuous (F p) := fun p hp ↦
    (hFc.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨hp, mem_univ _⟩)
  have hGsl : ∀ p ∈ S, Continuous (G p) := fun p hp ↦
    (hGc.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨hp, mem_univ _⟩)
  have hIF : ∀ p ∈ S, ∀ x, Integrable (fun y ↦ k y • F p (x - y)) volume := fun p hp x ↦
    paramKernel_contDiffOn_auxInt k hk (F p) (hFsl p hp) ρ (hsF p hp) x
  have hIG : ∀ p ∈ S, ∀ x, Integrable (fun y ↦ k y • G p (x - y)) volume := fun p hp x ↦
    paramKernel_contDiffOn_auxInt k hk (G p) (hGsl p hp) ρ (hsG p hp) x
  apply HasFDerivWithinAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set B : Set V := closedBall x₀ (ρ + 1) with hB
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hkB : IntegrableOn (fun y ↦ |k y|) B volume := (hk.integrableOn_isCompact hBc).norm
  set Λ : ℝ := ∫ y in B, |k y| with hΛ
  set ε' : ℝ := ε / (Λ + 1) with hε'
  have hε'pos : 0 < ε' := by positivity
  have hε'Λ : ε' * Λ ≤ ε := by
    rw [hε', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  set K : Set (P × V) := (S ∩ closedBall p₀ 1) ×ˢ closedBall (0 : V) (ρ + 2)
  have hKc : IsCompact K :=
    ((isCompact_closedBall p₀ 1).inter_left hSc).prod (isCompact_closedBall _ _)
  have hKsub : K ⊆ S ×ˢ univ := prod_mono inter_subset_left (subset_univ _)
  obtain ⟨δ₂, hδ₂, hG₂⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous (hGc.mono hKsub)) ε' hε'pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ₂ 1, by positivity, ?_⟩
  rintro ⟨p, x⟩ hdist ⟨hp, -⟩
  have hd2 : dist (p, x) (p₀, x₀) < δ₂ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd1 : dist (p, x) (p₀, x₀) < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hdp : dist p p₀ < 1 := lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _) hd1
  have hdx : dist x x₀ < 1 := lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _) hd1
  have hdisteq : dist (p, x) (p₀, x₀) = ‖((p, x) : P × V) - (p₀, x₀)‖ := dist_eq_norm _ _
  set v : P × V := ((p, x) : P × V) - (p₀, x₀) with hv
  have hIGv : Integrable (fun y ↦ k y • G p₀ (x₀ - y) v) volume := by
    have := ((ContinuousLinearMap.apply ℝ E v).integrable_comp (hIG p₀ hp₀ x₀))
    simpa using this
  have eL : (∫ y, k y • G p₀ (x₀ - y)) v = ∫ y, k y • G p₀ (x₀ - y) v := by
    rw [ContinuousLinearMap.integral_apply (hIG p₀ hp₀ x₀)]
    rfl
  have eΔ : (∫ y, k y • F p (x - y)) - (∫ y, k y • F p₀ (x₀ - y)) - (∫ y, k y • G p₀ (x₀ - y)) v =
      ∫ y, k y • (F p (x - y) - F p₀ (x₀ - y) - G p₀ (x₀ - y) v) := by
    have h12 : Integrable (fun y ↦ k y • F p (x - y) - k y • F p₀ (x₀ - y)) volume :=
      (hIF p hp x).sub (hIF p₀ hp₀ x₀)
    rw [eL, ← integral_sub (hIF p hp x) (hIF p₀ hp₀ x₀), ← integral_sub h12 hIGv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [smul_sub]
  have hpt : ∀ y, ‖k y • (F p (x - y) - F p₀ (x₀ - y) - G p₀ (x₀ - y) v)‖ ≤
      B.indicator (fun y ↦ |k y| * (ε' * ‖v‖)) y := by
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy, norm_smul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      set Ks : Set (P × V) := (S ×ˢ univ) ∩ closedBall ((p₀, x₀) : P × V) (dist (p, x) (p₀, x₀))
      have hKconv : Convex ℝ Ks := (hS.prod convex_univ).inter (convex_closedBall _ _)
      have hz₀K : ((p₀, x₀) : P × V) ∈ Ks := ⟨⟨hp₀, mem_univ _⟩, mem_closedBall_self dist_nonneg⟩
      have hwK : ((p, x) : P × V) ∈ Ks := ⟨⟨hp, mem_univ _⟩, mem_closedBall.mpr le_rfl⟩
      have hder : ∀ q ∈ Ks, HasFDerivWithinAt (fun w : P × V ↦ F w.1 (w.2 - y))
          (G q.1 (q.2 - y)) Ks q := by
        intro q hq
        have hq1 : q.1 ∈ S := hq.1.1
        have h1 := hFG (q.1, q.2 - y) ⟨hq1, mem_univ _⟩
        have h2 : HasFDerivWithinAt (fun w : P × V ↦ ((w.1, w.2 - y) : P × V))
            ((ContinuousLinearMap.fst ℝ P V).prod (ContinuousLinearMap.snd ℝ P V)) (S ×ˢ univ) q :=
          (ContinuousLinearMap.fst ℝ P V).hasFDerivWithinAt.prodMk
            ((ContinuousLinearMap.snd ℝ P V).hasFDerivWithinAt.sub_const y)
        have hmt : MapsTo (fun w : P × V ↦ ((w.1, w.2 - y) : P × V)) (S ×ˢ univ) (S ×ˢ univ) :=
          fun w hw ↦ ⟨hw.1, mem_univ _⟩
        have h3 := h1.comp q h2 hmt
        have e : (G q.1 (q.2 - y)).comp
            ((ContinuousLinearMap.fst ℝ P V).prod (ContinuousLinearMap.snd ℝ P V)) =
            G q.1 (q.2 - y) := by rfl
        rw [e] at h3
        exact h3.mono inter_subset_left
      have hbound : ∀ q ∈ Ks, ‖G q.1 (q.2 - y) - G p₀ (x₀ - y)‖ ≤ ε' := by
        intro q hq
        have hq1 : q.1 ∈ S := hq.1.1
        have hqd : dist q (p₀, x₀) ≤ dist (p, x) (p₀, x₀) := mem_closedBall.mp hq.2
        have hq1d : dist q.1 p₀ ≤ dist (p, x) (p₀, x₀) :=
          le_trans (by rw [Prod.dist_eq]; exact le_max_left _ _) hqd
        have hq2d : dist q.2 x₀ ≤ dist (p, x) (p₀, x₀) :=
          le_trans (by rw [Prod.dist_eq]; exact le_max_right _ _) hqd
        have hyB : dist y x₀ ≤ ρ + 1 := mem_closedBall.mp hy
        have hmem1 : ((q.1, q.2 - y) : P × V) ∈ K := by
          refine ⟨⟨hq1, mem_closedBall.mpr (by linarith)⟩, mem_closedBall.mpr ?_⟩
          rw [dist_zero_right]
          calc ‖q.2 - y‖ = dist q.2 y := (dist_eq_norm _ _).symm
            _ ≤ dist q.2 x₀ + dist x₀ y := dist_triangle _ _ _
            _ ≤ 1 + (ρ + 1) := add_le_add (by linarith) (by rw [dist_comm]; exact hyB)
            _ = ρ + 2 := by ring
        have hmem2 : ((p₀, x₀ - y) : P × V) ∈ K := by
          refine ⟨⟨hp₀, mem_closedBall_self zero_le_one⟩, mem_closedBall.mpr ?_⟩
          rw [dist_zero_right]
          calc ‖x₀ - y‖ = dist y x₀ := by rw [dist_comm, dist_eq_norm]
            _ ≤ ρ + 1 := hyB
            _ ≤ ρ + 2 := by linarith
        have hdq : dist ((q.1, q.2 - y) : P × V) (p₀, x₀ - y) < δ₂ := by
          have : dist ((q.1, q.2 - y) : P × V) (p₀, x₀ - y) = dist q (p₀, x₀) := by
            rw [Prod.dist_eq, Prod.dist_eq]
            congr 1
            rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
          rw [this]
          exact lt_of_le_of_lt hqd hd2
        have := hG₂ _ hmem1 _ hmem2 hdq
        rw [dist_eq_norm] at this
        exact this.le
      have hmvt := hKconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' hder hbound hz₀K hwK
      simpa only [hv] using hmvt
    · rw [indicator_of_notMem hy]
      have hy' : ρ + 1 < dist y x₀ := by rwa [hB, mem_closedBall, not_le] at hy
      have h1 : F p (x - y) = 0 := by
        apply hsF p hp
        rw [hρ]
        have : dist y x₀ ≤ ‖x - y‖ + dist x x₀ := by
          calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle _ _ _
            _ = ‖x - y‖ + dist x x₀ := by rw [dist_comm, dist_eq_norm]
        linarith
      have h2 : F p₀ (x₀ - y) = 0 := by
        apply hsF p₀ hp₀
        rw [hρ, ← dist_eq_norm, dist_comm]
        linarith
      have h3 : G p₀ (x₀ - y) = 0 := by
        apply hsG p₀ hp₀
        rw [hρ, ← dist_eq_norm, dist_comm]
        linarith
      rw [h1, h2, h3]
      simp
  have hgI : Integrable (B.indicator (fun y ↦ |k y| * (ε' * ‖v‖))) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (hkB.mul_const _)
  change ‖(∫ y, k y • F p (x - y)) - (∫ y, k y • F p₀ (x₀ - y)) -
      (∫ y, k y • G p₀ (x₀ - y)) v‖ ≤ ε * ‖v‖
  rw [eΔ]
  calc ‖∫ y, k y • (F p (x - y) - F p₀ (x₀ - y) - G p₀ (x₀ - y) v)‖
      ≤ ∫ y, B.indicator (fun y ↦ |k y| * (ε' * ‖v‖)) y :=
        norm_integral_le_of_norm_le hgI (Filter.Eventually.of_forall hpt)
    _ = (∫ y in B, |k y|) * (ε' * ‖v‖) := by
        rw [integral_indicator measurableSet_closedBall, integral_mul_const]
    _ = (ε' * Λ) * ‖v‖ := by rw [hΛ]; ring
    _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right hε'Λ (norm_nonneg _)

/-- For `F` smooth on `S × V` and zero outside a fixed ball, `fderiv F` is again smooth and zero
there, and the kernel integral of `fderiv F` is the derivative of the kernel integral of `F`. -/
theorem hasFDerivWithinAt_integral_smul_sub {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (S : Set P) (hS : Convex ℝ S) (hSc : IsClosed S) (hU : UniqueDiffOn ℝ S)
    (k : V → ℝ) (hk : LocallyIntegrable k volume) (ρ : ℝ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : P → V → E)
    (hF : ContDiffOn ℝ ∞ (fun z : P × V ↦ F z.1 z.2) (S ×ˢ univ))
    (hs : ∀ p ∈ S, ∀ x, x ∉ closedBall (0 : V) ρ → F p x = 0) :
    ContDiffOn ℝ ∞ (fun z : P × V ↦
      fderivWithin ℝ (fun z : P × V ↦ F z.1 z.2) (S ×ˢ univ) (z.1, z.2))
        (S ×ˢ univ) ∧
      (∀ p ∈ S, ∀ x, x ∉ closedBall (0 : V) ρ →
        fderivWithin ℝ (fun z : P × V ↦ F z.1 z.2) (S ×ˢ univ) (p, x) = 0) ∧
      ∀ z ∈ S ×ˢ univ, HasFDerivWithinAt (fun w : P × V ↦ ∫ y, k y • F w.1 (w.2 - y))
        (∫ y, k y • fderivWithin ℝ (fun z : P × V ↦ F z.1 z.2) (S ×ˢ univ) (z.1, z.2 - y))
          (S ×ˢ univ) z := by
  have hT : UniqueDiffOn ℝ (S ×ˢ (univ : Set V)) := hU.prod uniqueDiffOn_univ
  have hG : ContDiffOn ℝ ∞ (fun z : P × V ↦
      fderivWithin ℝ (fun z : P × V ↦ F z.1 z.2) (S ×ˢ univ) (z.1, z.2))
      (S ×ˢ univ) := by
    simpa using ((contDiffOn_infty_iff_fderivWithin hT).1 hF).2
  have hsG := paramKernel_contDiffOn_aux0 S hU F ρ hs
  have hFG : ∀ z ∈ S ×ˢ univ, HasFDerivWithinAt (fun w : P × V ↦ F w.1 w.2)
      (fderivWithin ℝ (fun z : P × V ↦ F z.1 z.2) (S ×ˢ univ) (z.1, z.2)) (S ×ˢ univ) z := by
    intro z hz
    simpa using (hF.differentiableOn (by simp) z hz).hasFDerivWithinAt
  exact ⟨hG, hsG, paramKernel_contDiffOn_aux1 S hS hSc k hk F
    (fun p x ↦ fderivWithin ℝ (fun z : P × V ↦ F z.1 z.2) (S ×ˢ univ) (p, x)) ρ hF.continuousOn
    hG.continuousOn hFG hs hsG⟩

/-- The induction of `paramKernel_contDiffOn`: the kernel integral of a smooth family vanishing
outside a ball is `C^n` for every `n`. -/
theorem paramKernel_contDiffOn_aux2 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (S : Set P) (hS : Convex ℝ S) (hSc : IsClosed S) (hU : UniqueDiffOn ℝ S)
    (k : V → ℝ) (hk : LocallyIntegrable k volume) (ρ : ℝ) (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (F : P → V → E),
      ContDiffOn ℝ ∞ (fun z : P × V ↦ F z.1 z.2) (S ×ˢ univ) →
      (∀ p ∈ S, ∀ x, x ∉ closedBall (0 : V) ρ → F p x = 0) →
        ContDiffOn ℝ n (fun z : P × V ↦ ∫ y, k y • F z.1 (z.2 - y)) (S ×ˢ univ) := by
  have hT : UniqueDiffOn ℝ (S ×ˢ (univ : Set V)) := hU.prod uniqueDiffOn_univ
  induction n with
  | zero =>
    intro E _ _ _ F hF hs
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    intro z hz
    exact ((hasFDerivWithinAt_integral_smul_sub S hS hSc hU k hk ρ F hF hs).2.2 z
        hz).continuousWithinAt
  | succ n ih =>
    intro E _ _ _ F hF hs
    obtain ⟨hG, hsG, hder⟩ := hasFDerivWithinAt_integral_smul_sub S hS hSc hU k hk ρ F hF hs
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hT]
    refine ⟨fun h ↦ absurd h (by simp), _, ?_, hder⟩
    exact ih (fun p x ↦ fderivWithin ℝ (fun z : P × V ↦ F z.1 z.2) (S ×ˢ univ) (p, x)) hG hsG

/-- The kernel integral `(p, x) ↦ ∫ k y • F p (x - y) dy` of a family jointly smooth on `S × ℝ^2`
and vanishing outside a fixed ball is jointly smooth. -/
theorem paramKernel_contDiffOn {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Set P) (hS : Convex ℝ S) (hSc : IsClosed S) (hU : UniqueDiffOn ℝ S)
    (k : R2 → ℝ) (hk : LocallyIntegrable k volume) (F : P → R2 → E) (ρ : ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : P × R2 ↦ F z.1 z.2) (S ×ˢ univ))
    (hsupp : ∀ p ∈ S, ∀ x, x ∉ closedBall (0 : R2) ρ → F p x = 0) :
    ContDiffOn ℝ ∞ (fun z : P × R2 ↦ ∫ y, k y • F z.1 (z.2 - y)) (S ×ˢ univ) := by
  rw [contDiffOn_infty]
  intro n
  exact paramKernel_contDiffOn_aux2 S hS hSc hU k hk ρ n F hF hsupp

/-- For a family jointly smooth on `[a, b] × ℝ^2`, each directional derivative in space is jointly
smooth. -/
private theorem biotSavart_contDiffOn_Icc_aux (a b : ℝ) (hab : a < b) (N : ℝ → R2 → ℝ)
    (hN : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ N z.1 z.2) (Icc a b ×ˢ univ)) (v : R2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ fderiv ℝ (N z.1) z.2 v) (Icc a b ×ˢ univ) := by
  set G : ℝ × R2 → ℝ := fun z ↦ N z.1 z.2
  set S : Set (ℝ × R2) := Icc a b ×ˢ univ
  have hU : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have h1 : ∀ t ∈ Icc a b, ∀ x : R2,
      HasFDerivAt (N t) ((fderivWithin ℝ G S (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ R2)) x := by
    intro t ht x
    have hd : HasFDerivWithinAt G (fderivWithin ℝ G S (t, x)) S (t, x) :=
      (hN.differentiableOn (by simp) (t, x) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun y : R2 ↦ ((t, y) : ℝ × R2))
        (ContinuousLinearMap.inr ℝ ℝ R2) univ x :=
      (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
    exact (hd.comp x h2 (fun y _ ↦ ⟨ht, mem_univ _⟩)).hasFDerivAt_of_univ
  have hD : ContDiffOn ℝ ∞ (fun z ↦
      (fderivWithin ℝ G S z).comp (ContinuousLinearMap.inr ℝ ℝ R2) v) S :=
    (((contDiffOn_infty_iff_fderivWithin hU).1 hN).2.clm_comp contDiffOn_const).clm_apply
      contDiffOn_const
  refine hD.congr ?_
  rintro ⟨t, x⟩ ⟨ht, -⟩
  change fderiv ℝ (N t) x v = _
  rw [(h1 t ht x).fderiv]

/-- For a vorticity jointly smooth in time and space on `[a, b] × ℝ^2` and supported in a fixed
ball, its Newtonian potential, its Biot-Savart velocity and each velocity component are jointly
smooth. -/
theorem biotSavart_contDiffOn_Icc (a b : ℝ) (hab : a < b) (ζ : ℝ → R2 → ℝ) (ρ : ℝ)
    (hζ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ζ z.1 z.2) (Icc a b ×ˢ univ))
    (hsupp : ∀ t ∈ Icc a b, ∀ x, x ∉ closedBall (0 : R2) ρ → ζ t x = 0) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ newtonPotential (ζ z.1) z.2) (Icc a b ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ biotSavart (ζ z.1) z.2) (Icc a b ×ˢ univ) ∧
    ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ biotSavart (ζ z.1) z.2 i) (Icc a b ×ˢ univ) := by
  have hrepr : ∀ t x, newtonPotential (ζ t) x = ∫ y, Gfun y • ζ t (x - y) := by
    intro t x
    rw [biotSavart_contDiff_param_aux1]
    unfold MeasureTheory.convolution
    simp only [ContinuousLinearMap.mul_apply', smul_eq_mul]
  have hN : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ newtonPotential (ζ z.1) z.2) (Icc a b ×ˢ univ) := by
    have h := paramKernel_contDiffOn (P := ℝ) (E := ℝ) (Icc a b) (convex_Icc a b) isClosed_Icc
      (uniqueDiffOn_Icc hab) Gfun Gfun_locallyIntegrable ζ ρ hζ hsupp
    exact h.congr (fun z _ ↦ hrepr z.1 z.2)
  have hpd : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd i (newtonPotential (ζ z.1)) z.2)
      (Icc a b ×ˢ univ) :=
    fun i ↦ biotSavart_contDiffOn_Icc_aux a b hab (fun t x ↦ newtonPotential (ζ t) x) hN (e i)
  have hBS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ biotSavart (ζ z.1) z.2) (Icc a b ×ˢ univ) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ perpGrad (newtonPotential (ζ z.1)) z.2)
        (Icc a b ×ˢ univ)
    unfold perpGrad
    exact ((hpd 1).neg.smul contDiffOn_const).add ((hpd 0).smul contDiffOn_const)
  refine ⟨hN, hBS, fun i ↦ ?_⟩
  have h := ((EuclideanSpace.proj i).contDiff (n := ∞)).comp_contDiffOn hBS
  simpa [Function.comp_def] using h

end BoussinesqBlowup.Kit
