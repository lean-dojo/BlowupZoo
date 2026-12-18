/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Uniqueness.ClassicalWeak
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import PDE.Analysis.Calculus.Rademacher.Local
import PDE.FDeriv.PartialDeriv.Support

public import AffineCore.Assembly.Statement.Uniqueness
import BoussinesqBlowup.Uniqueness.LipschitzSolutions.LipschitzFields

/-!
# Lemma 7.4 (a): calculus for Lipschitz fields

The facts about Lipschitz functions that the uniqueness argument uses. A locally Lipschitz function
on the plane is differentiable almost everywhere, has an almost everywhere bounded gradient on each
ball, and integrates by parts against smooth compactly supported test functions. A family that is
locally Lipschitz in space-time with an almost everywhere gradient bound `L` is `L`-Lipschitz at
every time, a continuous family with almost everywhere `L²` bounds is in `L²` at every time with the
same bound, and a velocity divergence free almost everywhere is weakly divergence free at every time
(`LipschitzFieldFactsStatement.proof`).
-/

public section

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace AffineCore

open BoussinesqBlowup

namespace Assembly

namespace LipschitzFieldFactsStatement

open PDE

/-- On each closed ball, a locally Lipschitz function agrees with a globally Lipschitz function. -/
private theorem exists_lipschitz_extension (g : R2 → ℝ) (hg : LocallyLipschitz g) (R : ℝ) :
    ∃ K : ℝ≥0, ∃ G : R2 → ℝ, LipschitzWith K G ∧ EqOn g G (closedBall (0 : R2) R) := by
  obtain ⟨K, hK⟩ :=
    (hg.locallyLipschitzOn (s := closedBall (0 : R2) R)).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : R2) R)
  obtain ⟨G, hG, hEq⟩ := hK.extend_real
  exact ⟨K, G, hG, hEq⟩

/-- Two functions equal on a closed ball have the same derivative inside the open ball. -/
private theorem fderiv_eq_of_eqOn {g G : R2 → ℝ} {R : ℝ} (h : EqOn g G (closedBall (0 : R2) R))
    {x : R2} (hx : x ∈ ball (0 : R2) R) : fderiv ℝ g x = fderiv ℝ G x := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact h (ball_subset_closedBall hy)

/-- A locally Lipschitz function has a bounded derivative on each closed ball. -/
private theorem fderiv_bounded_on_ball (g : R2 → ℝ) (hg : LocallyLipschitz g) (R : ℝ) :
    ∃ C : ℝ, ∀ x : R2, ‖x‖ ≤ R → ‖fderiv ℝ g x‖ ≤ C := by
  obtain ⟨K, G, hG, hEq⟩ := exists_lipschitz_extension g hg (R + 1)
  refine ⟨K, fun x hx ↦ ?_⟩
  have hx' : x ∈ ball (0 : R2) (R + 1) := by
    rw [mem_ball, dist_zero_right]
    linarith
  rw [fderiv_eq_of_eqOn hEq hx']
  exact norm_fderiv_le_of_lipschitz ℝ hG

/-- The almost everywhere form of that bound. -/
private theorem clause_i_ae_bound (g : R2 → ℝ) (hg : LocallyLipschitz g) (R : ℝ) :
    ∃ C : ℝ, ∀ᵐ x : R2, ‖x‖ ≤ R → ‖fderiv ℝ g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := fderiv_bounded_on_ball g hg R
  exact ⟨C, Eventually.of_forall hC⟩

/-- Integration by parts for a locally Lipschitz `g` against a smooth compactly supported `φ`:
`∫ g ∂_i φ = -∫ ∂_i g φ`. -/
theorem clause_i_ibp (g : R2 → ℝ) (hg : LocallyLipschitz g) (φ : R2 → ℝ)
    (hφ : ContDiff ℝ ∞ φ)
    (hcφ : HasCompactSupport φ) (i : Fin 2) :
    ∫ x, g x * pd i φ x = -∫ x, pd i g x * φ x := by
  obtain ⟨R, hR⟩ := hcφ.isCompact.isBounded.subset_closedBall (0 : R2)
  obtain ⟨K, G, hG, hEq⟩ := exists_lipschitz_extension g hg (R + 1)
  obtain ⟨D, hD⟩ := hφ.lipschitzWith_of_hasCompactSupport hcφ (by simp)
  have hsub : closedBall (0 : R2) R ⊆ ball (0 : R2) (R + 1) :=
    closedBall_subset_ball (by linarith)
  have h1 : (fun x ↦ g x * pd i φ x) = fun x ↦ G x * pd i φ x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hEq (ball_subset_closedBall (hsub (hR hx)))]
    · have : pd i φ x = 0 := by
        simp [pd, fderiv_of_notMem_tsupport ℝ hx]
      rw [this, mul_zero, mul_zero]
  have h2 : (fun x ↦ pd i g x * φ x) = fun x ↦ pd i G x * φ x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [pd, pd, fderiv_eq_of_eqOn hEq (hsub (hR hx))]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  rw [h1, h2, SolutionConstruction.uniq_transport_zero_aux3 G φ K D hG hD hcφ i, neg_neg]

/-- Clause (i) of Lemma 7.4 (a): almost everywhere differentiability, local almost everywhere
gradient bounds and integration by parts for a locally Lipschitz function. -/
private theorem clause_i (g : R2 → ℝ) (hg : LocallyLipschitz g) :
    (∀ᵐ x : R2, DifferentiableAt ℝ g x) ∧
    (∀ R : ℝ, ∃ C : ℝ, ∀ᵐ x : R2, ‖x‖ ≤ R → ‖fderiv ℝ g x‖ ≤ C) ∧
    (∀ φ : R2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i : Fin 2,
      ∫ x, g x * pd i φ x = -∫ x, pd i g x * φ x) :=
  ⟨by simpa using hg.locallyLipschitzOn.ae_differentiableAt (μ := volume) isOpen_univ,
    clause_i_ae_bound g hg, clause_i_ibp g hg⟩

/-- An almost everywhere statement on the slab `[0, τ] × ℝ²` holds for almost every time at almost
every point. -/
private theorem ae_slice {τ : ℝ} {Q : ℝ → R2 → Prop}
    (h : ∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 τ ×ˢ univ)), Q z.1 z.2) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Icc 0 τ)), ∀ᵐ x : R2, Q t x := by
  have h' : ∀ᵐ z : ℝ × R2 ∂((volume.restrict (Icc 0 τ)).prod ((volume : Measure R2).restrict univ)),
      Q z.1 z.2 := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [Measure.restrict_univ] at h'
  exact Measure.ae_ae_of_ae_prod h'

/-- A property holding for almost every time of `[0, τ]` holds along a sequence of such times
tending to any given `t ∈ [0, τ]`. -/
private theorem exists_seq_of_ae {τ : ℝ} (hτ : 0 < τ) {P : ℝ → Prop}
    (h : ∀ᵐ t : ℝ ∂(volume.restrict (Icc 0 τ)), P t) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ Icc 0 τ ∧ P (u n)) ∧ Tendsto u atTop (𝓝 t) := by
  have hmem : t ∈ closure {s | s ∈ Icc 0 τ ∧ P s} := by
    rw [mem_closure_iff_nhds]
    intro U hU
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    have hzero : volume.restrict (Icc 0 τ) U = 0 := by
      have hPc : volume.restrict (Icc 0 τ) {s | ¬P s} = 0 := h
      refine measure_mono_null ?_ ?_ (t := {s | ¬P s} ∪ (Icc 0 τ)ᶜ)
      · intro s hs
        by_cases hsI : s ∈ Icc 0 τ
        · left
          intro hPs
          have : s ∈ U ∩ {s | s ∈ Icc 0 τ ∧ P s} := ⟨hs, hsI, hPs⟩
          rw [hne] at this
          exact this
        · right; exact hsI
      · rw [measure_union_null_iff]
        exact ⟨hPc,
            by rw [Measure.restrict_apply' measurableSet_Icc, compl_inter_self, measure_empty]⟩
    have hpos : 0 < volume.restrict (Icc 0 τ) U := by
      rw [Measure.restrict_apply' measurableSet_Icc]
      have hsub : Ioo (max 0 (t - ε)) (min τ (t + ε)) ⊆ U ∩ Icc 0 τ := by
        intro s hs
        rw [mem_Ioo, max_lt_iff, lt_min_iff] at hs
        refine ⟨hball ?_, hs.1.1.le, hs.2.1.le⟩
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1.2, hs.2.2]
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioo]
      have : max 0 (t - ε) < min τ (t + ε) := by grind
      simpa using this
    exact absurd hzero hpos.ne'
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  exact ⟨u, hu, hlim⟩

/-- For a family continuous on the slab, `w (u n) x → w t x` along any sequence of times `u n → t`.
-/
private theorem continuousWithinAt_section {F : Type*} [TopologicalSpace F] {τ : ℝ}
    {w : ℝ → R2 → F}
    (hc : ContinuousOn (fun z : ℝ × R2 ↦ w z.1 z.2) (Icc 0 τ ×ˢ univ))
    {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Icc 0 τ) {t : ℝ} (ht : t ∈ Icc 0 τ)
    (hlim : Tendsto u atTop (𝓝 t)) (x : R2) :
    Tendsto (fun n ↦ w (u n) x) atTop (𝓝 (w t x)) := by
  have h1 : Tendsto (fun n ↦ ((u n, x) : ℝ × R2)) atTop (𝓝[Icc 0 τ ×ˢ univ] (t, x)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ ⟨hu n, mem_univ _⟩⟩
    exact (hlim.prodMk_nhds tendsto_const_nhds)
  exact ((hc (t, x) ⟨ht, mem_univ _⟩).tendsto).comp h1

/-- A family locally Lipschitz on the slab with `|∇w| ≤ L` almost everywhere is `L`-Lipschitz at
every time. -/
private theorem lipschitz_sections {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (τ L : ℝ) (w : ℝ → R2 → F) (hτ : 0 < τ) (hL : 0 ≤ L)
    (hw : LocallyLipschitzOn (Icc 0 τ ×ˢ univ) (fun z : ℝ × R2 ↦ w z.1 z.2))
    (hb : ∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 τ ×ˢ univ)), ‖fderiv ℝ (w z.1) z.2‖ ≤ L) :
    ∀ t ∈ Icc 0 τ, LipschitzWith (Real.toNNReal L) (w t) := by
  have hgood : ∀ᵐ s : ℝ ∂(volume.restrict (Icc 0 τ)),
      s ∈ Icc 0 τ → LipschitzWith (Real.toNNReal L) (w s) := by
    filter_upwards [ae_slice (Q := fun s x ↦ ‖fderiv ℝ (w s) x‖ ≤ L) hb] with s hs hsI
    refine SolutionConstruction.uniq_lipschitzWith_of_fderiv_le (w s) (Real.toNNReal L) ?_ ?_
    · exact SolutionConstruction.uniqueness_lipschitz_auxSlice
          (fun z : ℝ × R2 ↦ w z.1 z.2) τ hw s hsI
    · filter_upwards [hs] with x hx
      rwa [Real.coe_toNNReal L hL]
  have hgood' : ∀ᵐ s : ℝ ∂(volume.restrict (Icc 0 τ)), LipschitzWith (Real.toNNReal L) (w s) := by
    filter_upwards [hgood, ae_restrict_mem measurableSet_Icc] with s hs hsI
    exact hs hsI
  intro t ht
  obtain ⟨u, hu, hlim⟩ := exists_seq_of_ae hτ hgood' ht
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hxy : Tendsto (fun n ↦ dist (w (u n) x) (w (u n) y)) atTop (𝓝 (dist (w t x) (w t y))) :=
    (continuousWithinAt_section hw.continuousOn (fun n ↦ (hu n).1) ht hlim x).dist
      (continuousWithinAt_section hw.continuousOn (fun n ↦ (hu n).1) ht hlim y)
  exact le_of_tendsto' hxy fun n ↦ (hu n).2.dist_le_mul x y

/-- A family continuous on the slab with `‖w t‖₂ ≤ m` for almost every time is in `L²` with the same
bound at every time. -/
private theorem memLp_sections {F : Type*} [NormedAddCommGroup F] (τ m : ℝ)
    (w : ℝ → R2 → F) (hτ : 0 < τ)
    (hc : ContinuousOn (fun z : ℝ × R2 ↦ w z.1 z.2) (Icc 0 τ ×ˢ univ))
    (hb : ∀ᵐ t : ℝ ∂(volume.restrict (Icc 0 τ)),
      MemLp (w t) 2 (volume : Measure R2) ∧ (eLpNorm (w t) 2 (volume : Measure R2)).toReal ≤ m) :
    ∀ t ∈ Icc 0 τ, MemLp (w t) 2 (volume : Measure R2) ∧
      (eLpNorm (w t) 2 (volume : Measure R2)).toReal ≤ m := by
  intro t ht
  obtain ⟨u, hu, hlim⟩ := exists_seq_of_ae hτ hb ht
  have hcont : ∀ s ∈ Icc 0 τ, Continuous (w s) := fun s hs ↦ by
    have : Continuous (fun x : R2 ↦ ((s, x) : ℝ × R2)) := by fun_prop
    exact hc.comp_continuous this fun x ↦ ⟨hs, mem_univ _⟩
  have hm : 0 ≤ m := le_trans ENNReal.toReal_nonneg (hu 0).2.2
  have hbound : ∀ n, eLpNorm (w (u n)) 2 (volume : Measure R2) ≤ ENNReal.ofReal m := fun n ↦
    (ENNReal.le_ofReal_iff_toReal_le (hu n).2.1.eLpNorm_ne_top hm).2 (hu n).2.2
  have hlim' : ∀ᵐ x : R2 ∂(volume : Measure R2), Tendsto (fun n ↦ w (u n) x) atTop (𝓝 (w t x)) :=
    Eventually.of_forall fun x ↦
      continuousWithinAt_section hc (fun n ↦ (hu n).1) ht hlim x
  have hle : eLpNorm (w t) 2 (volume : Measure R2) ≤ ENNReal.ofReal m := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun n ↦ ((hcont (u n) (hu n).1).aestronglyMeasurable)) (w t)
      (hcont t ht).aestronglyMeasurable hlim').trans ?_
    exact Filter.liminf_le_of_frequently_le (Frequently.of_forall hbound)
  have hmem : MemLp (w t) 2 (volume : Measure R2) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)
  exact ⟨hmem, ENNReal.toReal_le_of_le_ofReal hm hle⟩

/-- Each component of a velocity locally Lipschitz on the slab is locally Lipschitz in space at each
time. -/
private theorem locallyLipschitz_component {τ : ℝ} {v : ℝ → R2 → R2}
    (hv : LocallyLipschitzOn (Icc 0 τ ×ˢ univ) (fun z : ℝ × R2 ↦ v z.1 z.2))
    {s : ℝ} (hs : s ∈ Icc 0 τ) (j : Fin 2) : LocallyLipschitz (fun x ↦ (v s x) j) := by
  have h1 : LocallyLipschitz (fun x ↦ v s x) :=
    SolutionConstruction.uniqueness_lipschitz_auxSlice (fun z : ℝ × R2 ↦ v z.1 z.2) τ hv s hs
  exact (EuclideanSpace.proj j : R2 →L[ℝ] ℝ).lipschitzWith.locallyLipschitz.comp h1

/-- For locally Lipschitz `g` and smooth compactly supported `φ`, the product `∂_j g φ` is
integrable. -/
private theorem integrable_pd_mul (g : R2 → ℝ) (hg : LocallyLipschitz g) (φ : R2 → ℝ)
    (hφ : ContDiff ℝ ∞ φ)
    (hcφ : HasCompactSupport φ) (j : Fin 2) :
    Integrable (fun x ↦ pd j g x * φ x) (volume : Measure R2) := by
  obtain ⟨R, hR⟩ := hcφ.isCompact.isBounded.subset_closedBall (0 : R2)
  obtain ⟨C, hC⟩ := fderiv_bounded_on_ball g hg R
  refine Integrable.mono' ((hφ.continuous.integrable_of_hasCompactSupport hcφ).norm.const_mul C)
    ((measurable_fderiv_apply_const ℝ g (e j)).aestronglyMeasurable.mul
      hφ.continuous.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul]
  by_cases hx : x ∈ tsupport φ
  · have hxR : ‖x‖ ≤ R := by simpa using hR hx
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖pd j g x‖ ≤ ‖fderiv ℝ g x‖ * ‖e j‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ g x‖ := by rw [iteratedFDeriv_iterPartial_aux2, mul_one]
      _ ≤ C := hC x hxR
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero, mul_zero]

/-- A field with locally Lipschitz components and `div g = 0` almost everywhere is weakly divergence
free. -/
private theorem weak_div_of_ae_div (g : R2 → R2)
    (hg : ∀ j : Fin 2, LocallyLipschitz (fun x ↦ (g x) j))
    (hdiv : ∀ᵐ x : R2, div2 g x = 0) (φ : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hcφ : HasCompactSupport φ) :
    ∫ x, ((g x) 0 * pd 0 φ x + (g x) 1 * pd 1 φ x) = 0 := by
  have hint : ∀ j : Fin 2, Integrable (fun x ↦ (g x) j * pd j φ x) (volume : Measure R2) := fun j ↦
    ((hg j).continuous.mul
      (contDiff_top_partialDeriv (i := j) hφ).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.partialDeriv hcφ j).mul_left
  rw [integral_add (hint 0) (hint 1), clause_i_ibp _ (hg 0) φ hφ hcφ 0,
      clause_i_ibp _ (hg 1) φ hφ hcφ 1,
    ← neg_add, ← integral_add (integrable_pd_mul _ (hg 0) φ hφ hcφ 0)
      (integrable_pd_mul _ (hg 1) φ hφ hcφ 1),
    neg_eq_zero]
  have hae : (fun x ↦ pd 0 (fun y ↦ (g y) 0) x * φ x + pd 1 (fun y ↦ (g y) 1) x * φ x)
      =ᵐ[(volume : Measure R2)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hdiv] with x hx
    have : div2 g x * φ x = 0 := by rw [hx, zero_mul]
    simpa [div2, add_mul] using this
  rw [integral_congr_ae hae, integral_zero]

/-- A velocity locally Lipschitz on the slab and divergence free almost everywhere there is weakly
divergence free at every time. -/
private theorem weak_divFree_sections (τ : ℝ) (v : ℝ → R2 → R2) (hτ : 0 < τ)
    (hv : LocallyLipschitzOn (Icc 0 τ ×ˢ univ) (fun z : ℝ × R2 ↦ v z.1 z.2))
    (hdiv : ∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 τ ×ˢ univ)), div2 (v z.1) z.2 = 0) :
    ∀ t ∈ Icc 0 τ, ∀ φ : R2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, ((v t x) 0 * pd 0 φ x + (v t x) 1 * pd 1 φ x) = 0 := by
  intro t ht φ hφ hcφ
  have hgood : ∀ᵐ s : ℝ ∂(volume.restrict (Icc 0 τ)),
      ∫ x, ((v s x) 0 * pd 0 φ x + (v s x) 1 * pd 1 φ x) = 0 := by
    filter_upwards [ae_slice (Q := fun s x ↦ div2 (v s) x = 0) hdiv,
        ae_restrict_mem measurableSet_Icc]
      with s hs hsI
    exact weak_div_of_ae_div (v s)
        (locallyLipschitz_component hv hsI) hs φ hφ hcφ
  obtain ⟨u, hu, hlim⟩ := exists_seq_of_ae hτ hgood ht
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod hcφ.isCompact).exists_bound_of_continuousOn
    (hv.continuousOn.mono (prod_mono_right (subset_univ _)))
  set B : ℝ := max B₀ 0
  have hB : ∀ s ∈ Icc 0 τ, ∀ x ∈ tsupport φ, ∀ j : Fin 2, |(v s x) j| ≤ B := fun s hs x hx j ↦
    ((BoussinesqBlowup.abs_apply_le_norm (v s x) j).trans (hB₀ (s, x) ⟨hs, hx⟩)).trans
      (le_max_left _ _)
  have hpdφ : ∀ x ∉ tsupport φ, ∀ j : Fin 2, pd j φ x = 0 := fun x hx j ↦ by
    simp [pd, fderiv_of_notMem_tsupport ℝ hx]
  have hF : ∀ s ∈ Icc 0 τ, ∀ x : R2,
      ‖(v s x) 0 * pd 0 φ x + (v s x) 1 * pd 1 φ x‖ ≤ B * (|pd 0 φ x| + |pd 1 φ x|) := by
    intro s hs x
    by_cases hx : x ∈ tsupport φ
    · rw [Real.norm_eq_abs, mul_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
        exact mul_le_mul_of_nonneg_right (hB s hs x hx _) (abs_nonneg _)
    · rw [hpdφ x hx 0, hpdφ x hx 1]
      simp
  have hcont : ∀ s ∈ Icc 0 τ, Continuous fun x ↦ (v s x) 0 * pd 0 φ x + (v s x) 1 * pd 1 φ x := by
    intro s hs
    have hc : Continuous (v s) :=
      (SolutionConstruction.uniqueness_lipschitz_auxSlice _ τ hv s hs).continuous
    have hcj : ∀ j : Fin 2, Continuous fun x ↦ (v s x) j := fun j ↦
      (EuclideanSpace.proj j : R2 →L[ℝ] ℝ).continuous.comp hc
    exact ((hcj 0).mul (contDiff_top_partialDeriv (i := 0) hφ).continuous).add
      ((hcj 1).mul (contDiff_top_partialDeriv (i := 1) hφ).continuous)
  have hconv : Tendsto (fun n ↦ ∫ x, ((v (u n) x) 0 * pd 0 φ x + (v (u n) x) 1 * pd 1 φ x)) atTop
      (𝓝 (∫ x, ((v t x) 0 * pd 0 φ x + (v t x) 1 * pd 1 φ x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ B * (|pd 0 φ x| + |pd 1 φ x|))
      (fun n ↦ (hcont (u n) (hu n).1).aestronglyMeasurable) ?_
      (fun n ↦ Eventually.of_forall (hF (u n) (hu n).1)) (Eventually.of_forall fun x ↦ ?_)
    · exact ((((contDiff_top_partialDeriv (i := 0) hφ).continuous.abs).add
        ((contDiff_top_partialDeriv (i := 1) hφ).continuous.abs)).integrable_of_hasCompactSupport
        ((HasCompactSupport.partialDeriv hcφ 0).abs.add
          (HasCompactSupport.partialDeriv hcφ 1).abs)).const_mul B
    · have hvj : ∀ j : Fin 2, Tendsto (fun n ↦ (v (u n) x) j) atTop (𝓝 ((v t x) j)) := fun j ↦
        ((EuclideanSpace.proj j : R2 →L[ℝ] ℝ).continuous.tendsto _).comp
          (continuousWithinAt_section hv.continuousOn (fun n ↦ (hu n).1) ht hlim x)
      exact ((hvj 0).mul_const _).add ((hvj 1).mul_const _)
  have hzero : (fun n ↦ ∫ x, ((v (u n) x) 0 * pd 0 φ x + (v (u n) x) 1 * pd 1 φ x)) = fun _ ↦ 0 :=
    funext fun n ↦ (hu n).2
  rw [hzero] at hconv
  exact (tendsto_nhds_unique tendsto_const_nhds hconv).symm

end LipschitzFieldFactsStatement

open Assembly.LipschitzFieldFactsStatement in
/-- Lemma 7.4 (a), its three clauses together. -/
theorem LipschitzFieldFactsStatement.proof : LipschitzFieldFactsStatement :=
  ⟨clause_i,
    fun τ L g hτ hL hg hb ↦ lipschitz_sections τ L g hτ hL hg hb,
    fun τ L w hτ hL hw hb ↦ lipschitz_sections τ L w hτ hL hw hb,
    fun τ v hτ hv hdiv ↦ weak_divFree_sections τ v hτ hv hdiv,
    fun τ m g hτ hg hb ↦ memLp_sections τ m g hτ hg.continuousOn hb,
    fun τ m w hτ hw hb ↦ memLp_sections τ m w hτ hw.continuousOn hb⟩

end Assembly

end AffineCore
