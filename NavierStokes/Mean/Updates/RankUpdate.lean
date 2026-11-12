/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Mean.Updates.RankScaling
public import NavierStokes.Profiles.Similarity.CoordinateBounds

/-!
# The physical five-row mean update

The five-dimensional moment correction of Section 8.6 is placed in the physical charts. The scaled
inverse of `NavierStokes.Mean.Updates.RankScaling` is evaluated on the normalized model geometry and
pulled back to the chart variables. The azimuthal potential is built from the scaled primitive
kernels, and its curl gives the radial and axial stream increments.

Every velocity increment lies in the weighted mean classes on the normalized strip, and the stream
realizes the desired moment increments.

## Main definitions

* `ModelPoint`, `shapedAmplitude`, `modelLength`, `modelVelocity`: the normalized model geometry.
* `chartKernel`, `chartAngular`, `chartAxial`: the increments at chart points.
* `scaledPrimitive`: a smooth formula for `r⁻¹ ∫₀ʳ s f(s) ds`, defined also at the axis.

## Main results

* `meanClass_chartAngular_chartAxial`: the five-row correction maps `S_α` to `M_α`, uniformly in the
  band.
* `slow_streamPotential_eq_scaledPrimitive`: the stream is the zero-axis primitive of a slow
  zero-mass source.
* `slow_streamGamma_eq_desired_slice`: the stream realizes the desired slow axial field.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 8.7, Step 3: the bounds from `S_α` to `M_α` and the axial realization by
  (8.14).
-/

public section

open NavierStokes.FiveRowRank (Debt)

noncomputable section

namespace NavierStokes.MeanRankUpdate

open Set Function MeasureTheory Filter
open scoped BigOperators ContDiff Topology

section NormalizedGeometry

/-- Points `(q, R, η)` of the normalized model geometry. -/
abbrev ModelPoint := PhysicalCoordinateBounds.Point

/-- The fixed shaped amplitude on the untouched patch. -/
noncomputable def shapedAmplitude (B η : ℝ) : ℝ := B / (1 + η ^ 2)

/-- The shaped amplitude is smooth. -/
theorem shapedAmplitude_contDiff (B : ℝ) : ContDiff ℝ ∞ (shapedAmplitude B) :=
  contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) (fun η ↦ by positivity)

/-- The shaped amplitude is nonzero for nonzero `B`. -/
private theorem shapedAmplitude_ne_zero {B : ℝ} (hB : B ≠ 0) (η : ℝ) :
    shapedAmplitude B η ≠ 0 := div_ne_zero hB (by positivity)

/-- The model shell length `√q`. -/
noncomputable def modelLength (y : ModelPoint) : ℝ := Real.sqrt y.1
/-- The model velocity scale `q ^ (-A)`. -/
noncomputable def modelVelocity (A : ℝ) (y : ModelPoint) : ℝ := y.1 ^ (-A)
/-- The shaped amplitude at the normalized axial coordinate `η / q ^ D`. -/
noncomputable def modelAmplitude (coord B : ℝ) (y : ModelPoint) : ℝ :=
  shapedAmplitude B (y.2.2 / y.1 ^ PhysicalCoordinateBounds.D coord)

/-- The model length is smooth for positive `q`. -/
private theorem modelLength_contDiffOn :
    ContDiffOn ℝ ∞ modelLength PhysicalCoordinateBounds.positiveTime := by
  intro y hy
  exact (contDiffAt_fst.sqrt (ne_of_gt hy)).contDiffWithinAt

/-- The model velocity scale is smooth for positive `q`. -/
private theorem modelVelocity_contDiffOn (A : ℝ) :
    ContDiffOn ℝ ∞ (modelVelocity A) PhysicalCoordinateBounds.positiveTime := by
  intro y hy
  exact (contDiffAt_fst.rpow_const_of_ne (ne_of_gt hy)).contDiffWithinAt

/-- The model amplitude is smooth for positive `q`. -/
private theorem modelAmplitude_contDiffOn (coord B : ℝ) :
    ContDiffOn ℝ ∞ (modelAmplitude coord B) PhysicalCoordinateBounds.positiveTime := by
  intro y hy
  exact ((shapedAmplitude_contDiff B).contDiffAt.comp y
    (contDiffAt_snd.snd.div (contDiffAt_fst.rpow_const_of_ne (ne_of_gt hy))
      (Real.rpow_pos_of_pos hy _).ne')).contDiffWithinAt

/-- A closed box of model points. -/
noncomputable def modelBox (qlo qhi rlo rhi : ℝ) : Set ModelPoint :=
  Icc qlo qhi ×ˢ (Icc rlo rhi ×ˢ Icc (-1 : ℝ) 1)

/-- The map from model points to inverse-coordinate variables. -/
noncomputable def modelToInverse (coord : ℝ) (y : ModelPoint) : ModelPoint :=
  (y.1, (y.2.1, y.2.2 * y.1 ^ PhysicalCoordinateBounds.D coord))

/-- The similarity slope at the image of a model point is `1 - coord η²`. -/
private theorem modelToInverse_slope {q : ℝ} (hq : 0 < q) (coord R η : ℝ) :
    SimilarityCoordinates.scalarSlope coord (modelToInverse coord (q, R, η)).2.2
      (modelToInverse coord (q, R, η)).1 = 1 - coord * η ^ 2 := by
  have hp : (q ^ PhysicalCoordinateBounds.D coord) ^ (2 : ℕ) * q ^ (coord - 1) = 1 := by
    unfold PhysicalCoordinateBounds.D
    cas using hq
  simp only [modelToInverse, SimilarityCoordinates.scalarSlope, mul_pow]
  calc
    1 - η ^ 2 * (q ^ PhysicalCoordinateBounds.D coord) ^ 2 * coord * q ^ (coord - 1) =
      1 - coord * η ^ 2 * ((q ^ PhysicalCoordinateBounds.D coord) ^ 2 * q ^ (coord - 1)) := by ring
    _ = 1 - coord * η ^ 2 := by rw [hp, mul_one]

/-- Inverse coordinates of a point with `q` and `R` in range lie in the model box. -/
private theorem inverseCoordinates_mem_modelBox {coord qlo qhi rlo rhi : ℝ}
    (hc : 0 < coord) (hc1 : coord < 1) {p : ModelPoint}
    (hp : p ∈ PhysicalCoordinateBounds.positiveTime)
    (hq : PhysicalCoordinateBounds.qCoord coord p ∈ Icc qlo qhi) (hR : p.2.1 ∈ Icc rlo rhi) :
    PhysicalCoordinateBounds.inverseCoordinates coord p ∈
      modelToInverse coord '' modelBox qlo qhi rlo rhi := by
  have hqpos := PhysicalCoordinateBounds.qCoord_pos hc hc1 hp
  have hη := SimilarityCoordinates.coordinateEta_abs_lt_one hc hc1
    (p := (p.1, p.2.2)) hp
  refine ⟨(PhysicalCoordinateBounds.qCoord coord p, p.2.1,
    PhysicalCoordinateBounds.etaCoord coord p), ⟨hq, hR, ?_⟩, ?_⟩
  · exact ⟨(abs_lt.mp hη).1.le, (abs_lt.mp hη).2.le⟩
  · simp only [modelToInverse, PhysicalCoordinateBounds.inverseCoordinates,
      PhysicalCoordinateBounds.etaCoord]
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hqpos _).ne']

/-- Inverse-coordinate jets remain bounded on a normalized closed
`q` interval, including both limiting values `η=±1`. -/
private theorem inverse_kernel_jet_bound {coord qlo qhi rlo rhi : ℝ}
    (hc : 0 < coord) (hc1 : coord < 1) (hqlo : 0 < qlo) {g : ModelPoint → ℝ}
    (hg : ContDiffOn ℝ ∞ g PhysicalCoordinateBounds.positiveTime) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ PhysicalCoordinateBounds.positiveTime,
      PhysicalCoordinateBounds.qCoord coord p ∈ Icc qlo qhi → p.2.1 ∈ Icc rlo rhi →
      ‖iteratedFDeriv ℝ j (g ∘ PhysicalCoordinateBounds.inverseCoordinates coord) p‖ ≤ C := by
  have hK : IsCompact (modelToInverse coord '' modelBox qlo qhi rlo rhi) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn fun y hy ↦
      (continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk (continuousAt_snd.snd.mul
        (continuousAt_fst.rpow_const (Or.inl (hqlo.trans_le hy.1.1).ne'))))).continuousWithinAt
  have hcont : ContinuousOn (PhysicalCoordinateBounds.inverseJet coord g j)
      (modelToInverse coord '' modelBox qlo qhi rlo rhi) := by
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    have hq : 0 < (modelToInverse coord z).1 := hqlo.trans_le hz.1.1
    have hs : 0 < SimilarityCoordinates.scalarSlope coord (modelToInverse coord z).2.2
        (modelToInverse coord z).1 := by
      rw [modelToInverse_slope (hqlo.trans_le hz.1.1)]
      have hη : z.2.2 ^ 2 ≤ 1 := by nlinarith [hz.2.2.1, hz.2.2.2]
      nlinarith [mul_le_mul_of_nonneg_left hη hc.le]
    exact (PhysicalCoordinateBounds.inverseJet_contDiffAt hq hs.ne'
      (hg.contDiffAt (PhysicalCoordinateBounds.positiveTime_isOpen.mem_nhds hq))
          j).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro p hp hq hR
  rw [PhysicalCoordinateBounds.iteratedFDeriv_comp_inverse hc hc1 hg j hp]
  exact (hC _ (inverseCoordinates_mem_modelBox hc hc1 hp hq hR)).trans (le_max_left _ _)

end NormalizedGeometry

section ClassTools

variable {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform bounds on each derivative give finite jet bounds of every order. -/
private theorem finiteJetBounds_of_orderBounds (f : D → ℝ) (S : Set D)
    (h : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ‖iteratedFDeriv ℝ j f x‖ ≤ C) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ JetBounds.FiniteJetBound m f S C := by
  choose C hC hb using h
  exact fun m ↦ ⟨∑ j ∈ Finset.range (m + 1), C j, Finset.sum_nonneg fun j _ ↦ hC j,
    fun j hj x hx ↦ (hb j x hx).trans
      (Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))⟩

/-- Iterated derivatives of a composition with a continuous linear map. -/
theorem iteratedFDeriv_comp_linear {f : F → ℝ} {S : Set F}
    (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) (L : D →L[ℝ] F) (j : ℕ)
    {x : D} (hx : L x ∈ S) :
    iteratedFDeriv ℝ j (f ∘ L) x =
      (iteratedFDeriv ℝ j f (L x)).compContinuousLinearMap (fun _ ↦ L) := by
  have hpre := hS.preimage L.continuous
  have hd := L.iteratedFDerivWithin_comp_right hf hS.uniqueDiffOn hpre.uniqueDiffOn hx
    (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j).le
  rwa [iteratedFDerivWithin_of_isOpen j hpre hx, iteratedFDerivWithin_of_isOpen j hS hx] at hd

/-- An interior support and finite jet bounds convert! a fixed
coefficient to the weighted mean class. -/
private theorem meanClass_of_interior_support (s : WeightedClasses.StripData D) (f : D → ℝ)
    (hf : ContDiffOn ℝ ∞ f s.domain)
    (hb : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ JetBounds.FiniteJetBound m f s.domain C)
    {K : Set D} (hK : IsClosed K) (hzero : ∀ x ∈ s.domain, x ∉ K → f x = 0)
    (hz : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s.domain, x ∈ K → δ ≤ s.zeta x) :
    WeightedClasses.MeanClass s 0 (fun _ ↦ f) := by
  obtain ⟨δ, hδ, hz⟩ := hz
  refine ⟨fun _ x hx ↦ s.zeta_nonneg x hx, fun _ ↦ hf, ?_⟩
  intro m
  obtain ⟨C, hC, hjet⟩ := hb m
  refine ⟨C / δ, div_nonneg hC hδ.le, 0, ?_⟩
  intro n x hx j hj
  simp only [WeightedClasses.majorant, Real.rpow_zero, pow_zero, mul_one]
  by_cases hxK : x ∈ K
  · calc
      ‖iteratedFDeriv ℝ j f x‖ ≤ C := hjet j hj x hx
      _ = (C / δ) * δ := by field_simp
      _ ≤ (C / δ) * s.zeta x :=
        mul_le_mul_of_nonneg_left (hz x hx hxK) (div_nonneg hC hδ.le)
  · have he : f =ᶠ[𝓝 x] (fun _ ↦ 0) := by
      filter_upwards [s.isOpen_domain.mem_nhds hx, hK.isOpen_compl.mem_nhds hxK] with y hy hyK
      exact hzero y hy hyK
    rw [(he.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_fun_zero]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg (div_nonneg hC hδ.le) (s.zeta_nonneg x hx)

end ClassTools

section ChartFields

/-- Points `(R, (T, Z), Y)` of the physical chart. -/
abbrev ChartPoint := PressureStream.Lift Plane

/-- `(R,(T,Z),Y)` to the inverse-coordinate variables `(T,R,Z)`. -/
noncomputable def chartInput : ChartPoint →L[ℝ] ModelPoint :=
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ Plane Plane).comp
      (ContinuousLinearMap.snd ℝ ℝ (Plane × Plane))))).prod
  ((ContinuousLinearMap.fst ℝ ℝ (Plane × Plane)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.fst ℝ Plane Plane).comp
        (ContinuousLinearMap.snd ℝ ℝ (Plane × Plane)))))

/-- `chartInput` maps `p` to `(p.2.1.1, p.1, p.2.1.2)`. -/
@[simp] theorem chartInput_apply (p : ChartPoint) : chartInput p = (p.2.1.1, p.1, p.2.1.2) := by rfl

/-- The chart input map has norm at most one. -/
private theorem chartInput_norm_le_one : ‖chartInput‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  simp only [chartInput_apply, one_mul, Prod.norm_def]
  apply max_le
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact max_le (le_max_left _ _)
        ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))

/-- The similarity coordinate `q` of a chart point. -/
noncomputable def chartQ (coord : ℝ) (p : ChartPoint) : ℝ :=
  PhysicalCoordinateBounds.qCoord coord (chartInput p)

/-- The normalized axial coordinate `η` of a chart point. -/
noncomputable def chartEta (coord : ℝ) (p : ChartPoint) : ℝ :=
  PhysicalCoordinateBounds.etaCoord coord (chartInput p)

/-- A model kernel pulled back to the chart through inverse coordinates. -/
noncomputable def chartKernel (coord : ℝ) (g : ModelPoint → ℝ) : ChartPoint → ℝ :=
  (g ∘ PhysicalCoordinateBounds.inverseCoordinates coord) ∘ chartInput

/-- The angular increment evaluated at a chart point. -/
noncomputable def chartAngular (coord A B lam a b : ℝ) (d : ChartPoint → Debt)
    (p : ChartPoint) : ℝ :=
  angularIncrement lam (shapedAmplitude B (chartEta coord p)) a b
    (Real.sqrt (chartQ coord p)) (chartQ coord p ^ (-A)) (d p) p.1

/-- The desired axial increment evaluated at a chart point. -/
noncomputable def chartAxial (coord A B lam a b : ℝ) (d : ChartPoint → Debt) (p : ChartPoint) : ℝ :=
  desiredAxialIncrement lam (shapedAmplitude B (chartEta coord p)) a b
    (Real.sqrt (chartQ coord p)) (chartQ coord p ^ (-A)) (d p) p.1

/-- A pulled-back kernel is smooth where the chart input has positive time. -/
theorem chartKernel_contDiffOn {coord : ℝ} (hc : 0 < coord) (hc1 : coord < 1)
    {S : Set ChartPoint} (hS : ∀ p ∈ S, chartInput p ∈ PhysicalCoordinateBounds.positiveTime)
    {g : ModelPoint → ℝ} (hg : ContDiffOn ℝ ∞ g PhysicalCoordinateBounds.positiveTime) :
    ContDiffOn ℝ ∞ (chartKernel coord g) S :=
  (PhysicalCoordinateBounds.pullback_contDiffOn hc hc1 hg).comp chartInput.contDiff.contDiffOn hS

/-- All stripped jets of the inverse-coordinate pullback are uniformly
bounded, with no band in either the coefficient or the constant. -/
theorem chartKernel_finiteJetBounds {coord qlo qhi rlo rhi : ℝ}
    (hc : 0 < coord) (hc1 : coord < 1) (hqlo : 0 < qlo) {S : Set ChartPoint}
    (hT : ∀ p ∈ S, chartInput p ∈ PhysicalCoordinateBounds.positiveTime)
    (hq : ∀ p ∈ S, chartQ coord p ∈ Icc qlo qhi) (hR : ∀ p ∈ S, p.1 ∈ Icc rlo rhi)
    {g : ModelPoint → ℝ} (hg : ContDiffOn ℝ ∞ g PhysicalCoordinateBounds.positiveTime) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ JetBounds.FiniteJetBound m (chartKernel coord g) S C := by
  apply finiteJetBounds_of_orderBounds
  intro j
  obtain ⟨C, hC, hb⟩ := inverse_kernel_jet_bound (qhi := qhi) (rlo := rlo) (rhi := rhi)
    hc hc1 hqlo hg j
  refine ⟨C, hC, ?_⟩
  intro p hp
  change ‖iteratedFDeriv ℝ j
      ((g ∘ PhysicalCoordinateBounds.inverseCoordinates coord) ∘ chartInput) p‖ ≤ C
  rw [iteratedFDeriv_comp_linear PhysicalCoordinateBounds.positiveTime_isOpen
    (PhysicalCoordinateBounds.pullback_contDiffOn hc hc1 hg) chartInput j (hT p hp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (g ∘ PhysicalCoordinateBounds.inverseCoordinates coord)
        (chartInput p)‖ *
        ‖chartInput‖ ^ j := by
      simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ j (g ∘ PhysicalCoordinateBounds.inverseCoordinates coord) (chartInput p))
        (fun _ ↦ chartInput)
    _ ≤ C * 1 := mul_le_mul (hb _ (hT p hp) (hq p hp) (hR p hp))
      (pow_le_one₀ (norm_nonneg _) chartInput_norm_le_one) (pow_nonneg (norm_nonneg _) _) hC
    _ = C := mul_one _

end ChartFields

section RankClass

/-- The radial band `[√qlo a, √qhi b]` containing every increment. -/
noncomputable def supportBand (a b qlo qhi : ℝ) : Set ChartPoint :=
  Prod.fst ⁻¹' Icc (Real.sqrt qlo * a) (Real.sqrt qhi * b)

/-- The five-row correction of Lemma 8.7 maps the slow defect class `S_α` to `M_α` in every finite
stripped jet, uniformly over the band index. Each increment is a debt-weighted sum of
pulled-back kernels, and each kernel lies in `M₀` because it is smooth, has bounded jets,
and vanishes off the support band where the weight is bounded below. -/
theorem meanClass_chartAngular_chartAxial (s : WeightedClasses.StripData ChartPoint)
    {coord A B lam a b qlo qhi rlo rhi α : ℝ} (hc : 0 < coord) (hc1 : coord < 1)
    (ha : 0 < a) (hab : a < b) (hB : B ≠ 0) (hqlo : 0 < qlo)
    (hT : ∀ p ∈ s.domain, chartInput p ∈ PhysicalCoordinateBounds.positiveTime)
    (hq : ∀ p ∈ s.domain, chartQ coord p ∈ Icc qlo qhi)
    (hR : ∀ p ∈ s.domain, p.1 ∈ Icc rlo rhi)
    (hz : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ s.domain, p ∈ supportBand a b qlo qhi → δ ≤ s.zeta p)
    {d : ℕ → ChartPoint → Debt} (hd : WeightedClasses.UnweightedClass s α d) :
    WeightedClasses.MeanClass s α (fun n ↦ chartAngular coord A B lam a b (d n)) ∧
      WeightedClasses.MeanClass s α (fun n ↦ chartAxial coord A B lam a b (d n)) := by
  have key (K : Debt → ModelPoint → ℝ) (F : (ChartPoint → Debt) → ChartPoint → ℝ)
      (hK : ∀ e, ContDiffOn ℝ ∞ (K e) PhysicalCoordinateBounds.positiveTime)
      (hsupp : ∀ e p, 0 < chartQ coord p → chartKernel coord (K e) p ≠ 0 →
        p.1 ∈ Ioo (Real.sqrt (chartQ coord p) * a) (Real.sqrt (chartQ coord p) * b))
      (hF : ∀ e p, F e p = ∑ i : Fin 3, e p i * chartKernel coord (K (Pi.single i 1)) p) :
      WeightedClasses.MeanClass s α (fun n ↦ F (d n)) := by
    have hzero e p (hq : chartQ coord p ∈ Icc qlo qhi) (hp : p ∉ supportBand a b qlo qhi) :
        chartKernel coord (K e) p = 0 := by
      by_contra hn
      have hs := hsupp e p (hqlo.trans_le hq.1) hn
      exact hp ⟨(mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hq.1) ha.le).trans hs.1.le,
        hs.2.le.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hq.2) (ha.trans hab).le)⟩
    have ht (i : Fin 3) : WeightedClasses.MemClass s (fun _ p ↦ s.zeta p) α
        (fun n p ↦ d n p i * chartKernel coord (K (Pi.single i 1)) p) := by
      have hi : WeightedClasses.UnweightedClass s α (fun n p ↦ d n p i) :=
        hd.map (ContinuousLinearMap.proj i)
      simpa only [add_zero, one_mul] using hi.mul
        (meanClass_of_interior_support s _ (chartKernel_contDiffOn hc hc1 hT (hK _))
          (chartKernel_finiteJetBounds hc hc1 hqlo hT hq hR (hK _))
          (isClosed_Icc.preimage continuous_fst) (fun p hp ↦ hzero _ p (hq p hp)) hz)
    rw [show (fun n ↦ F (d n)) = _ from funext fun n ↦ funext (hF (d n))]
    exact WeightedClasses.MemClass.sum Finset.univ _ (fun _ p hp ↦ s.zeta_nonneg p hp)
      (fun i _ ↦ ht i)
  have hmodel : ContDiff ℝ ∞ (fun y : ModelPoint ↦ (y.2.1, y)) :=
    (contDiff_fst.comp contDiff_snd).prodMk contDiff_id
  exact ⟨key _ (chartAngular coord A B lam a b)
      (fun e ↦ (angularFamily_contDiffOn lam a b modelLength_contDiffOn
        (modelVelocity_contDiffOn A) (modelAmplitude_contDiffOn coord B) contDiffOn_const
        (fun y hy ↦ (Real.sqrt_pos.mpr hy).ne') (fun y hy ↦ (Real.rpow_pos_of_pos hy _).ne')
        (fun y _ ↦ shapedAmplitude_ne_zero hB _) (d := fun _ ↦ e)).comp hmodel.contDiffOn
          (fun y hy ↦ ⟨mem_univ _, hy⟩))
      (fun e p hpos hn ↦ angularIncrement_tsupport lam _ a b _ (Real.sqrt_pos.mpr hpos) hab e
        (subset_closure hn))
      (fun _ _ ↦ angularIncrement_eq_sum _ _ _ _ _ _ _ _),
    key _ (chartAxial coord A B lam a b)
      (fun e ↦ (desiredAxialFamily_contDiffOn lam a b modelLength_contDiffOn
        (modelVelocity_contDiffOn A) (modelAmplitude_contDiffOn coord B) contDiffOn_const
        (fun y hy ↦ (Real.sqrt_pos.mpr hy).ne') (fun y hy ↦ (Real.rpow_pos_of_pos hy _).ne')
        (fun y _ ↦ shapedAmplitude_ne_zero hB _) (d := fun _ ↦ e)).comp hmodel.contDiffOn
          (fun y hy ↦ ⟨mem_univ _, hy⟩))
      (fun e p hpos hn ↦ desiredAxialIncrement_tsupport lam _ a b _ (Real.sqrt_pos.mpr hpos)
        hab e (subset_closure hn))
      (fun _ _ ↦ desiredAxialIncrement_eq_sum _ _ _ _ _ _ _ _)⟩

end RankClass

section ConcreteStrip

/-- The normalized strip: positive time, `q` in `(qlo, qhi)` and `R` in `(rlo, rhi)`. -/
noncomputable def normalizedDomain (coord qlo qhi rlo rhi : ℝ) : Set ChartPoint :=
  {p | chartInput p ∈ PhysicalCoordinateBounds.positiveTime ∧
    chartQ coord p ∈ Ioo qlo qhi ∧ p.1 ∈ Ioo rlo rhi}

/-- The normalized strip is open. -/
theorem normalizedDomain_isOpen {coord : ℝ} (hc : 0 < coord) (hc1 : coord < 1)
    (qlo qhi rlo rhi : ℝ) : IsOpen (normalizedDomain coord qlo qhi rlo rhi) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have ht : chartInput ⁻¹' PhysicalCoordinateBounds.positiveTime ∈ 𝓝 p :=
    (PhysicalCoordinateBounds.positiveTime_isOpen.preimage chartInput.continuous).mem_nhds hp.1
  have hqcont : ContinuousAt (chartQ coord) p :=
    (PhysicalCoordinateBounds.qCoord_contDiffAt hc hc1 hp.1).continuousAt.comp
      chartInput.continuous.continuousAt
  have hq : (chartQ coord) ⁻¹' Ioo qlo qhi ∈ 𝓝 p :=
    hqcont.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp.2.1)
  have hr : Prod.fst ⁻¹' Ioo rlo rhi ∈ 𝓝 p :=
    (isOpen_Ioo.preimage continuous_fst).mem_nhds hp.2.2
  exact inter_mem ht (inter_mem hq hr)

end ConcreteStrip

section FinalClass

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Mean classes depend only on values on the strip domain. -/
theorem meanClass_congr_on {s : WeightedClasses.StripData D} {α : ℝ}
    {f g : ℕ → D → ℝ} (hf : WeightedClasses.MeanClass s α f)
    (he : ∀ n x, x ∈ s.domain → g n x = f n x) : WeightedClasses.MeanClass s α g := by
  refine ⟨hf.weight_nonneg, fun n ↦ (hf.smooth n).congr (fun x hx ↦ he n x hx), ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  refine ⟨C, hC, p, ?_⟩
  intro n x hx j hj
  have hgerm : g n =ᶠ[𝓝 x] f n := by
    filter_upwards [s.isOpen_domain.mem_nhds hx] with y hy
    exact he n y hy
  rw [(hgerm.iteratedFDeriv ℝ j).self_of_nhds]
  exact hb n x hx j hj

end FinalClass

section PhysicalStream

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Above `lo`, the stream potential of a zero-mass radially supported source
is its scaled primitive. -/
private theorem slow_streamPotential_eq_primitive {lo hi power M : ℝ}
    (hlo : 0 < lo) (horder : lo < hi) (hp : 0 < power) (v : Plane)
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported lo hi f)
    (hm : ∀ s, (∫ r, r * f (r, s)) = 0) (p : PressureStream.Lift E) (hr : lo ≤ p.1) :
    PressureStream.streamPotential power lo hi M ((0 : E), v) (slowLift f) p =
      (∫ r in lo..p.1, r * f (r, p.2.1)) / p.1 := by
  unfold PressureStream.streamPotential PressureStream.divideRadius
  rw [RadialPullback.physicalCompact_eq_radialIntegral hlo horder hp
    (PressureStream.weightedSource_contDiff (slowLift_contDiff hf))
    (PressureStream.weightedSource_supported (slowLift_supported hs)) M ((0 : E), v) p hr]
  have he : (∫ r in lo..hi, r * f (r, p.2.1)) = 0 := by
    change (∫ r in lo..hi, PressureStream.weightedSource f (r, p.2.1)) = 0
    rw [radial_integral_eq_interval (PressureStream.weightedSource_contDiff hf).continuous
      (PressureStream.weightedSource_supported hs)]
    exact hm p.2.1
  simp [PressureStream.weightedSource, slowLift, he]

end PhysicalStream

section PrimitiveKernels

/-- A smooth formula for `r⁻¹∫₀ʳ s f(s) ds`, also defined at the axis. -/
noncomputable def scaledPrimitive (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * ∫ t in (0 : ℝ)..1, t * f (r * t)

/-- The scaled primitive is `(∫₀ʳ s f s ds) / r` for nonzero `r`. -/
private theorem scaledPrimitive_eq_integral (f : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) :
    scaledPrimitive f r = (∫ s in (0 : ℝ)..r, s * f s) / r := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun s ↦ s * f s) r
  simp only [smul_eq_mul, mul_zero, mul_one] at h
  have he : (fun t ↦ r * t * f (r * t)) = (fun t ↦ r * (t * f (r * t))) := by grind
  rw [he, intervalIntegral.integral_const_mul] at h
  unfold scaledPrimitive
  rw [← h]
  field_simp

/-- The scaled primitive vanishes below the support of its source. -/
private theorem scaledPrimitive_zero_below {l r : ℝ} (hl : 0 ≤ l) {f : ℝ → ℝ}
    (hf : ∀ x, x ≤ l → f x = 0) (hr : r ≤ l) : scaledPrimitive f r = 0 := by
  have he : EqOn (fun t ↦ t * f (r * t)) (fun _ ↦ 0) (uIcc 0 1) := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hf _ ((mul_le_mul_of_nonneg_right hr ht.1).trans (mul_le_of_le_one_right hl ht.2)),
      mul_zero]
  rw [scaledPrimitive, intervalIntegral.integral_congr he, intervalIntegral.integral_zero, mul_zero]

/-- The scaled primitive of a zero-mass source supported in `(l, u)` vanishes
outside that interval. -/
theorem scaledPrimitive_zero_of_support {l u r : ℝ} (hl : 0 < l) (_ : l < u)
    {f : ℝ → ℝ} (hs : tsupport f ⊆ Ioo l u) (hm : (∫ s, s * f s) = 0)
    (hr : r ∉ Ioo l u) : scaledPrimitive f r = 0 := by
  by_cases hrl : r ≤ l
  · refine scaledPrimitive_zero_below hl.le (fun x hx ↦ ?_) hrl
    by_contra hn
    exact (hs (subset_closure hn)).1.not_ge hx
  · have hru : u ≤ r := le_of_not_gt (fun hh ↦ hr ⟨lt_of_not_ge hrl, hh⟩)
    have hrpos : 0 < r := hl.trans (lt_of_not_ge hrl)
    rw [scaledPrimitive_eq_integral f hrpos.ne']
    have he : (∫ s in (0 : ℝ)..r, s * f s) = ∫ s, s * f s :=
      intervalIntegral.integral_eq_integral_of_support_subset fun s hs0 ↦
        have hsu := hs (subset_closure (right_ne_zero_of_mul hs0))
        ⟨hl.trans hsu.1, hsu.2.le.trans hru⟩
    rw [he, hm, zero_div]

end PrimitiveKernels

section ExactPrimitive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The stream is the ordinary zero-axis primitive for a slow zero-mass
source. Thus neither its cutoff nor its transport parameter changes it. -/
private theorem slow_streamPotential_eq_scaledPrimitive {lo hi power M : ℝ}
    (hlo : 0 < lo) (horder : lo < hi) (hp : 0 < power) (v : Plane)
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported lo hi f)
    (hm : ∀ s, (∫ r, r * f (r, s)) = 0) (p : PressureStream.Lift E) :
    PressureStream.streamPotential power lo hi M ((0 : E), v) (slowLift f) p =
      scaledPrimitive (fun r ↦ f (r, p.2.1)) p.1 := by
  have hc : Continuous (fun r ↦ f (r, p.2.1)) :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  have hsup : support (fun r ↦ f (r, p.2.1)) ⊆ Ioo lo hi := by
    simpa only [interior_Icc] using hc.isOpen_support.subset_interior_iff.mpr
      (show support (fun r ↦ f (r, p.2.1)) ⊆ Icc lo hi from fun r hr ↦ hs hr)
  have hzero (r : ℝ) (hr : r ≤ lo) : f (r, p.2.1) = 0 := by
    by_contra hn
    exact (not_lt_of_ge hr) (hsup hn).1
  by_cases hr : lo ≤ p.1
  · rw [slow_streamPotential_eq_primitive hlo horder hp v hf hs hm p hr,
      scaledPrimitive_eq_integral _ (hlo.trans_le hr).ne']
    have hz : (∫ r in (0 : ℝ)..lo, r * f (r, p.2.1)) = 0 := by
      have he : EqOn (fun r ↦ r * f (r, p.2.1)) (fun _ ↦ 0) (uIcc 0 lo) := fun r hr ↦ by
        rw [uIcc_of_le hlo.le] at hr
        simp only [hzero r hr.2, mul_zero]
      rw [intervalIntegral.integral_congr he, intervalIntegral.integral_zero]
    have hi : (∫ r in (0 : ℝ)..lo, r * f (r, p.2.1)) +
        (∫ r in lo..p.1, r * f (r, p.2.1)) = (∫ r in (0 : ℝ)..p.1, r * f (r, p.2.1)) :=
      intervalIntegral.integral_add_adjacent_intervals
      ((continuous_id.mul hc).intervalIntegrable 0 lo)
      ((continuous_id.mul hc).intervalIntegrable lo p.1)
    rw [← hi, hz, zero_add]
  · rw [TransportPrimitive.radial_zero_of_lt
      (PressureStream.streamPotential_supported hlo horder hp ((0 : E), v)
        (slowLift_contDiff hf) (slowLift_supported hs)) (lt_of_not_ge hr),
      scaledPrimitive_zero_below hlo.le hzero (lt_of_not_ge hr).le]

/-- The stream potential depends only on the radial slice of the source. -/
private theorem slow_streamPotential_congr_slice (lo hi power M : ℝ) (v : Plane)
    {f g : ℝ × E → ℝ} (p : PressureStream.Lift E) (he : ∀ r, f (r, p.2.1) = g (r, p.2.1)) :
    PressureStream.streamPotential power lo hi M ((0 : E), v) (slowLift f) p =
      PressureStream.streamPotential power lo hi M ((0 : E), v) (slowLift g) p := by
  simp [PressureStream.streamPotential, PressureStream.divideRadius, RadialPullback.physicalCompact,
    RadialPullback.pullback, TransportPrimitive.compactIntegral, TransportPrimitive.pastIntegral,
    TransportPrimitive.totalIntegral, TransportPrimitive.shift, RadialPullback.normalizeSource,
    RadialPullback.liftChart, PressureStream.weightedSource, slowLift, he]

/-- On each radial slice, the slow stream potential equals the scaled primitive.
Only the slice enters, so the slow data need not extend beyond its open domain. -/
theorem slow_streamPotential_eq_scaledPrimitive_slice {lo hi power M : ℝ}
    (hlo : 0 < lo) (horder : lo < hi) (hp : 0 < power) (v : Plane)
    (f : ℝ × E → ℝ) (p : PressureStream.Lift E)
    (hf : ContDiff ℝ ∞ (fun r ↦ f (r, p.2.1)))
    (hs : support (fun r ↦ f (r, p.2.1)) ⊆ Icc lo hi)
    (hm : (∫ r, r * f (r, p.2.1)) = 0) :
    PressureStream.streamPotential power lo hi M ((0 : E), v) (slowLift f) p =
      scaledPrimitive (fun r ↦ f (r, p.2.1)) p.1 := by
  let g : ℝ × E → ℝ := fun z ↦ f (z.1, p.2.1)
  have hg : ContDiff ℝ ∞ g := hf.comp contDiff_fst
  have hgs : RadialAlias.RadiallySupported lo hi g := fun z hz ↦ hs hz
  rw [slow_streamPotential_congr_slice lo hi power M v (f := f) (g := g) p (fun _ ↦ rfl)]
  exact slow_streamPotential_eq_scaledPrimitive hlo horder hp v hg hgs (fun _ ↦ hm) p

end ExactPrimitive

section LocalSlowStream

/-- Functions that agree along a line have the same derivative in its direction. -/
private theorem fderiv_apply_eq_of_line_eq {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f g : D → ℝ} {x : D} (v : D) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : ∀ t : ℝ, f (x + t • v) = g (x + t • v)) : fderiv ℝ f x v = fderiv ℝ g x v := by
  have hc : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul, zero_add, id_eq] using
      (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hfc := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
  have hgc := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
  have hfun : f ∘ (fun t : ℝ ↦ x + t • v) = g ∘ (fun t : ℝ ↦ x + t • v) := funext he
  rw [hfun] at hfc
  exact hfc.unique hgc

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local differentiability hypothesis suffices for the true slow axial
identity; the source need only be smooth along its radial slice. -/
theorem slow_streamGamma_eq_desired_slice {lo hi power M : ℝ}
    (hlo : 0 < lo) (horder : lo < hi) (hp : 0 < power) (v : Plane)
    (f : ℝ × E → ℝ) (p : PressureStream.Lift E)
    (hf : ContDiff ℝ ∞ (fun r ↦ f (r, p.2.1)))
    (hs : support (fun r ↦ f (r, p.2.1)) ⊆ Icc lo hi)
    (hm : (∫ r, r * f (r, p.2.1)) = 0)
    (hΨ : DifferentiableAt ℝ
        (PressureStream.streamPotential power lo hi M ((0 : E), v) (slowLift f)) p) :
    PressureStream.streamGamma (PressureStream.physicalSpeed power M) ((0 : E), v)
      (PressureStream.streamPotential power lo hi M ((0 : E), v) (slowLift f)) p = f
          (p.1, p.2.1) := by
  let g : ℝ × E → ℝ := fun z ↦ f (z.1, p.2.1)
  have hg : ContDiff ℝ ∞ g := hf.comp contDiff_fst
  have hgs : RadialAlias.RadiallySupported lo hi g := fun z hz ↦ hs hz
  have hΨg := PressureStream.streamPotential_contDiff (M := M) hlo horder hp ((0 : E), v)
    (slowLift_contDiff hg) (slowLift_supported hgs)
  let u := PressureStream.radialVector (PressureStream.physicalSpeed power M) ((0 : E), v) p
  have hDr := fderiv_apply_eq_of_line_eq u hΨ (hΨg.differentiable (by simp) p) (fun t ↦ by
    apply slow_streamPotential_congr_slice lo hi power M v (f := f) (g := g) (p + t • u)
    intro r
    simp [g, u, PressureStream.radialVector])
  have hval := slow_streamPotential_congr_slice lo hi power M v (f := f) (g := g) p (fun r ↦ rfl)
  have hAx := slow_streamGamma_eq_desired (M := M) hlo horder hp v hg hgs (fun _ ↦ hm) p
  calc
    _ = PressureStream.streamGamma (PressureStream.physicalSpeed power M) ((0 : E), v)
        (PressureStream.streamPotential power lo hi M ((0 : E), v) (slowLift g)) p := by
      unfold PressureStream.streamGamma PressureStream.graphDr PressureStream.divideRadius
      rw [hDr, hval]
    _ = f (p.1, p.2.1) := hAx

end LocalSlowStream

end NavierStokes.MeanRankUpdate
