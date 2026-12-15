module

public import PDE.Fluid.Incompressible.HalfPlane.BiotSavart
public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.StrainHolder
public import PDE.Fluid.Incompressible.HalfPlane.OriginTaylor

/-!
# Freezing a weight in the strain principal value

## Motivation
Which part of a weighted strain can be estimated by horizontal reflection?

## The idea
Localize the principal value before multiplying its density by the weight. The difference of
the two weights stays inside an ordinary integral; the weighted density gives the reflected one.

## Main results
* `integral_box_commutator_translate` (all): the ordinary integral on a common offset box.
* `weighted_local_strain_eq_reflected` (all): freeze the weight inside a local principal value.
* `weighted_strain_eq_reflected_add_integrals` (all): localization on a bounded symmetric set.

## Relations
Uses `PDE.Analysis.hasPrincipalValueAt_iff_of_ball_subset` and `tendsto_setIntegral_diff_ball`.

## What stays open
The identity estimates neither the commutator nor the exterior integral.
-/

public section

open PDE.Common Filter MeasureTheory Metric Set PotentialTheory.Planar PDE.Analysis
open scoped Topology NNReal

namespace IncompressibleFlow.SharpHolder

/-- Regroup the absolutely integrable terms of a localized principal value. On the annulus
`R \ S` the frozen density `c * raw` is `weighted + comm`; the commutator can then be split
at a different set `T`. The singular integral on `S` is not touched. -/
theorem regroup_frozen_exterior {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S R T : Set X} (hS : MeasurableSet S) (hR : MeasurableSet R) (hT : MeasurableSet T)
    (hsr : S ⊆ R) (htr : T ⊆ R) {raw weighted comm : X → ℝ} {c : ℝ}
    (hi : IntegrableOn raw (univ \ S) μ) (hc : IntegrableOn comm R μ)
    (he : ∀ y ∈ R \ S, weighted y = c * raw y - comm y) :
    (∫ y in S, comm y ∂μ) + c * (∫ y in univ \ S, raw y ∂μ) =
      c * (∫ y in univ \ R, raw y ∂μ) + (∫ y in R \ S, weighted y ∂μ) +
        (∫ y in R \ T, comm y ∂μ) + ∫ y in T, comm y ∂μ := by
  have hsub : R \ S ⊆ univ \ S := fun _ hy ↦ ⟨mem_univ _, hy.2⟩
  have hid : (univ \ S) \ (R \ S) = univ \ R := by ext; grind
  have hsplit := setIntegral_sdiff (hR.diff hS) hi hsub
  rw [hid] at hsplit
  rw [setIntegral_congr_fun (hR.diff hS) he,
    integral_sub ((hi.mono_set hsub).const_mul c) (hc.mono_set sdiff_subset), integral_const_mul,
    setIntegral_sdiff hT hc htr, setIntegral_sdiff hS hc hsr, hsplit]
  ring

/-- A density vanishing to first order in the sense `F(y) = O(|x-y|)` removes the planar
Hessian's nonintegrable singularity. Away from the pole compactness and continuity suffice. -/
theorem integrableOn_hessianKernel_mul_of_isBigO {S : Set (ℝ^2)} (hS : IsCompact S)
    (i j : Fin 2) (x : ℝ^2) {F : ℝ^2 → ℝ} (hm : Measurable F) (hc : ContinuousOn F S)
    (hF : F =O[𝓝 x] (· - x)) : IntegrableOn (fun y ↦ hessianKernel i j (x - y) * F y) S := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 hF
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 hC
  have hnear : IntegrableOn (fun y ↦ hessianKernel i j (x - y) * F y) (ball x r) := by
    apply ((integrableOn_ball_norm_sub_inv x r).const_mul (C / 2)).mono'
      (((measurable_hessianKernel i j).comp (measurable_const.sub measurable_id)).mul
        hm).aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hFy := hb hy
    change ‖F y‖ ≤ C * ‖y - x‖ at hFy
    rw [norm_sub_rev] at hFy
    change ‖hessianKernel i j (x - y) * F y‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (abs_hessianKernel_le i j _) hFy (abs_nonneg _) (by positivity)).trans ?_
    by_cases he : x - y = 0
    · simp [he]
    · have hn := norm_ne_zero_iff.2 he
      exact le_of_eq (by field_simp)
  have hfar : IntegrableOn (fun y ↦ hessianKernel i j (x - y) * F y) (S \ ball x r) := by
    apply ContinuousOn.integrableOn_compact (hS.diff isOpen_ball)
    apply ContinuousOn.mul _ (hc.mono sdiff_subset)
    intro y hy
    have hne : x - y ≠ 0 := fun he ↦ hy.2 ((sub_eq_zero.1 he) ▸ mem_ball_self hr)
    exact ((contDiffAt_hessianKernel i j (n := 1) hne).continuousAt.comp
      (continuousAt_const.sub continuousAt_id)).continuousWithinAt
  exact (hnear.union hfar).mono_set (fun y hy ↦ (em (y ∈ ball x r)).imp_right (⟨hy, ·⟩))

/-- With no truncation window, the weighted density has a principal value whenever the raw
one exists and the commutator is absolutely integrable. The two ordinary integrals may be
split at any measurable set, without ever integrating the absolute singular kernel. -/
theorem hasPrincipalValueAt_weighted_split {K : ℝ^2 → ℝ^2 → ℝ} {W w : ℝ^2 → ℝ} {x : ℝ^2}
    {v : ℝ} {T : Set (ℝ^2)} (hT : MeasurableSet T) (hpv : HasPrincipalValueAt univ K W x v)
    (hc : Integrable (fun y ↦ K x y * ((w x - w y) * W y))) :
    HasPrincipalValueAt univ K (fun y ↦ w y * W y) x (w x * v -
      ((∫ y in Tᶜ, K x y * ((w x - w y) * W y)) + ∫ y in T, K x y * ((w x - w y) * W y))) := by
  rw [add_comm (∫ _ in Tᶜ, _), integral_add_compl hT hc]
  have hreg := hasPrincipalValueAt_of_integrable hc
  have heq : (fun y ↦ K x y * (w y * W y)) = (fun y ↦ w x * (K x y * W y) -
      K x y * ((w x - w y) * W y)) := by funext y; ring
  constructor
  · filter_upwards [hpv.1] with ε hε
    rw [heq]
    exact (hε.const_mul _).sub hc.integrableOn
  · apply ((hpv.2.const_mul (w x)).sub hreg.2).congr'
    filter_upwards [hpv.1] with ε hε
    unfold principalValueTruncation
    rw [heq, integral_sub (hε.const_mul _) hc.integrableOn, integral_const_mul]

/-- Freeze the weight in a local principal value, without an exterior integrability premise.
The weighted density supplies the reflected term and the difference of weights is integrable. -/
theorem weighted_local_strain_eq_reflected {S : Set (ℝ^2)} {x : ℝ^2}
    {K W w F : ℝ^2 → ℝ} {v : ℝ} {C : ℝ≥0}
    (hK : ∀ y, K y = y 0 * y 1 / ‖y‖ ^ 4)
    (hS : MeasurableSet S) (hR : ∀ y ∈ S, verticalReflection (x 0) y ∈ S)
    (hb : Bornology.IsBounded S) (hpv : HasPrincipalValueAt S (fun p y ↦ K (p - y)) W x v)
    (hF : EqOn F (fun y ↦ W y * w y) S) (hm : AEStronglyMeasurable F)
    (hi : IntegrableOn F S) (hC : HolderSpace.directionalSeminorm 0 (1 / 2) S F ≤ C)
    (hc : IntegrableOn (fun y ↦ K (x - y) * (w x - w y) * W y) S) :
    w x * v = reflectedIntegral K F S x + ∫ y in S, K (x - y) * (w x - w y) * W y := by
  let G := fun y ↦ K (x - y) * (w x - w y) * W y
  have hcomm := hasPrincipalValueAt_of_integrable (x := x) (K := fun _ _ ↦ (1 : ℝ))
    (f := S.indicator G) (by simpa only [one_mul] using hc.integrable_indicator hS)
  have hlim := (hpv.2.const_mul (w x)).sub hcomm.2
  simp only [principalValueTruncation, one_mul, univ_inter, setIntegral_indicator hS,
    integral_indicator hS] at hlim
  have hweighted := tendsto_setIntegral_diff_ball hK hS hR hb hm hi hC
  have heq : w x * v - ∫ y in S, G y = reflectedIntegral K F S x := by
    apply tendsto_nhds_unique _ hweighted
    apply hlim.congr'
    filter_upwards [hpv.1] with ε hε
    rw [inter_comm _ S, ← integral_const_mul, ← integral_sub (hε.const_mul (w x))
      (hc.mono_set inter_subset_left)]
    have hcut : MeasurableSet {y : ℝ^2 | ε < ‖x - y‖} :=
      measurableSet_lt measurable_const (measurable_const.sub measurable_id).norm
    refine (setIntegral_congr_fun (hS.inter hcut) (g := fun y ↦ K (x - y) * F y) ?_).trans
      (setIntegral_congr_set ?_)
    · intro y hy
      dsimp only
      rw [hF hy.1]
      ring
    · refine eventuallyEqSet_iff.2 ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume x ε)] with y hy
      simp only [mem_sphere, dist_eq_norm, norm_sub_rev y x] at hy
      simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, mem_ball, dist_eq_norm,
        norm_sub_rev y x, not_lt]
      exact and_congr_right' ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (Ne.symm hy)⟩
  change w x * v = _ + ∫ y in S, G y
  linarith only [heq]

/-- Freezing `w` at `x` gives a reflected singular term with density `F = W w` on `S`, an
ordinary weight-difference integral there, and the unchanged exterior. The split is made on
the punctured domain, so it does not presume absolute convergence of the singular integral. -/
theorem weighted_strain_eq_reflected_add_integrals {S : Set (ℝ^2)} {x : ℝ^2}
    {K W w F : ℝ^2 → ℝ} {v r : ℝ} {C : ℝ≥0}
    (hK : ∀ y, K y = y 0 * y 1 / ‖y‖ ^ 4)
    (hS : MeasurableSet S) (hR : ∀ y ∈ S, verticalReflection (x 0) y ∈ S)
    (hb : Bornology.IsBounded S) (hr : 0 < r) (hball : ball x r ⊆ S)
    (hpv : HasPrincipalValueAt univ (fun p y ↦ K (p - y)) W x v)
    (hfar : IntegrableOn (fun y ↦ K (x - y) * W y) (univ \ S))
    (hF : EqOn F (fun y ↦ W y * w y) S) (hm : AEStronglyMeasurable F)
    (hi : IntegrableOn F S) (hC : HolderSpace.directionalSeminorm 0 (1 / 2) S F ≤ C)
    (hc : IntegrableOn (fun y ↦ K (x - y) * (w x - w y) * W y) S) :
    w x * v = reflectedIntegral K F S x + (∫ y in S, K (x - y) * (w x - w y) * W y) +
      w x * ∫ y in univ \ S, K (x - y) * W y := by
  let far := ∫ y in univ \ S, K (x - y) * W y
  have hloc : HasPrincipalValueAt S (fun p y ↦ K (p - y)) W x (v - far) := by
    rw [hasPrincipalValueAt_iff_of_ball_subset hS MeasurableSet.univ (subset_univ _) hr hball hfar]
    simpa [far] using hpv
  have heq := weighted_local_strain_eq_reflected hK hS hR hb hloc hF hm hi hC hc
  change w x * v = _ + _ + w x * far
  linarith only [heq, mul_sub (w x) v far]

/-- The sharp strain rectangle and the velocity cutoff box have the same four edges. -/
theorem box_eq_velocityBox (x : ℝ^2) {a b₁ b₂ : ℝ} : box a b₁ b₂ x = velocityBox x a b₁ b₂ := by
  ext y
  simp only [box, velocityBox, mem_ofPred_eq, abs_le]
  constructor <;> intro h <;> obtain ⟨_, _, _⟩ := h <;> grind

/-- A sharp strain rectangle is compact, also when its coordinate intervals are empty. -/
theorem isCompact_box (x : ℝ^2) {a b₁ b₂ : ℝ} : IsCompact (box a b₁ b₂ x) := by
  have h₀ : Continuous fun y : ℝ^2 ↦ y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h₁ : Continuous fun y : ℝ^2 ↦ y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact isCompact_iff_isClosed_bounded.2 ⟨(isClosed_le continuous_const h₀).inter
    ((isClosed_le h₀ continuous_const).inter ((isClosed_le continuous_const h₁).inter
      (isClosed_le h₁ continuous_const))), isBounded_box x⟩

/-- A continuous source on a compact window preserves integrability of the Hessian times a
weight difference. Only at the pole is a derivative of the weight required. -/
theorem integrableOn_hessianKernel_weight_difference {S : Set (ℝ^2)} (hS : IsCompact S)
    (i j : Fin 2) (x : ℝ^2) {w ω : ℝ^2 → ℝ} (hm : Measurable w) (hc : ContinuousOn w S)
    (hd : DifferentiableAt ℝ w x) (hω : ContinuousOn ω S) :
    IntegrableOn (fun y ↦ hessianKernel i j (x - y) * (w x - w y) * ω y) S := by
  have hdr : DifferentiableAt ℝ (fun y ↦ w x - w y) x := (differentiableAt_const _).sub hd
  have h := integrableOn_hessianKernel_mul_of_isBigO hS i j x (F := fun y ↦ w x - w y)
    (measurable_const.sub hm) (continuousOn_const.sub hc) (by simpa using hdr.isBigO_sub)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hω
  exact h.mul_bdd (hω.aestronglyMeasurable hS.measurableSet)
    ((ae_restrict_mem hS.measurableSet).mono fun y hy ↦ hM y hy)

/-- The preimage of a centered strain rectangle by translation is independent of the center. -/
theorem preimage_add_right_box (a b₁ b₂ : ℝ) (x : ℝ^2) :
    (· + x) ⁻¹' box a b₁ b₂ x = box a b₁ b₂ 0 := by
  ext s
  simp only [mem_preimage, box, mem_ofPred_eq, PiLp.add_apply, PiLp.zero_apply, zero_add, zero_sub]
  constructor <;> intro h <;> obtain ⟨_, _, _, _⟩ := h <;> constructor <;> grind

private theorem commutator_translate_eqOn (K w ω : ℝ^2 → ℝ) (a b₁ b₂ : ℝ) (x : ℝ^2)
    (hw : ∀ y ∈ box a b₁ b₂ x, w y ≠ 0) :
    EqOn ((fun y ↦ K (x - y) * (w x - w y) * ω y) ∘ (· + x))
      (fun s ↦ K (-s) * (w x / w (s + x) - 1) * (ω (s + x) * w (s + x))) (box a b₁ b₂ 0) := by
  intro s hs
  have hy : s + x ∈ box a b₁ b₂ x := by
    change s ∈ (· + x) ⁻¹' box a b₁ b₂ x; rwa [preimage_add_right_box]
  dsimp only [Function.comp_apply]
  rw [show x - (s + x) = -s by abel]
  field_simp [hw _ hy]

/-- In translated coordinates the weight difference times the raw source is the relative
change of the weight times the weighted source. Integrability is preserved by the same shift. -/
theorem integral_box_commutator_translate (K w ω : ℝ^2 → ℝ) (a b₁ b₂ : ℝ) (x : ℝ^2)
    (hw : ∀ y ∈ box a b₁ b₂ x, w y ≠ 0) :
    let raw := fun y ↦ K (x - y) * (w x - w y) * ω y
    let shifted := fun s ↦ K (-s) * (w x / w (s + x) - 1) * (ω (s + x) * w (s + x))
    (IntegrableOn raw (box a b₁ b₂ x) ↔ IntegrableOn shifted (box a b₁ b₂ 0)) ∧
      (∫ y in box a b₁ b₂ x, raw y) = ∫ s in box a b₁ b₂ 0, shifted s := by
  intro raw shifted
  have he := commutator_translate_eqOn K w ω a b₁ b₂ x hw
  have hmp := measurePreserving_add_right volume x
  have emb := (MeasurableEquiv.addRight x).measurableEmbedding
  constructor
  · rw [← hmp.integrableOn_comp_preimage emb, preimage_add_right_box]
    exact integrableOn_congr_fun he (measurableSet_box _)
  · rw [← hmp.setIntegral_preimage_emb emb, preimage_add_right_box]
    exact setIntegral_congr_fun (measurableSet_box _) he

end IncompressibleFlow.SharpHolder
