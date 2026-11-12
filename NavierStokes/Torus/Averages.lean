/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Measure.Haar.Unique

public import NavierStokes.Analysis.Smooth.FourierData
public import NavierStokes.Analysis.Smooth.Families.Loop
public import NavierStokes.Profiles.Pulse.Covariance

/-!
# Torus and native-coordinate averages

Lemma 6.2 needs changes of torus that preserve normalized Haar averages. The integer covering
`J_g` of (6.2) is treated as a surjective additive homomorphism of the compact torus, so Haar
invariance is a conclusion, not an assumption. Periodizing a compactly supported field over
`ℤ²` turns its plane integral into a unit-square average after any covering power. For native
slot fields in the chart with columns `v_r, v_t` and transverse scale `c_i` this gives the
determinant and `|c_i|` factors, and the last part computes the real-cosine factor `1/2` and
the column formula (7.27) in the proof of Proposition 7.5.

## Main definitions

* `covering`, `torusCovering`: the covering matrix on the plane and on the torus.
* `squareAverage`: the average over the unit square.
* `periodize`: the sum of a field over its integer translates.
* `nativeField`: a native field placed in a linear coordinate chart.

## Main results

* `squareAverage_covering_iterate`: unit-square averages are invariant under covering powers.
* `integral_periodize`: the integral of a periodization is the plane integral.
* `integral_nativeField`: the change of variables for a native field.
* `primary_covariance_average`: the covariance column (7.27).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 6.2 and equation (6.19); the proof of Proposition 7.5, Step 1: equation (7.27).
-/

public section

noncomputable section

open Set Function MeasureTheory
open scoped BigOperators Topology ContDiff Interval

namespace NavierStokes.TorusAverages

open TorusInverse SmoothFourierData

/-- Planar volume is the product of the two one-dimensional Haar measures. -/
private local instance : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

/-- The product torus measure is an additive Haar measure. -/
local instance : Measure.IsAddHaarMeasure torusMeasure := by
  unfold torusMeasure
  infer_instance

/-- The projection of the plane onto the torus `(ℝ/ℤ)²`. -/
@[expose] noncomputable def quotientPoint (z : Plane) : Torus :=
  ((z.1 : UnitAddCircle), (z.2 : UnitAddCircle))

/-- The paper's real covering matrix `[[3,1],[1,5]]`. -/
@[expose] noncomputable def covering (z : Plane) : Plane := (3 * z.1 + z.2, z.1 + 5 * z.2)

/-- The covering `J_g` of the torus as an additive homomorphism. -/
noncomputable def torusCovering : Torus →+ Torus where
  toFun z := ((3 : ℕ) • z.1 + z.2, z.1 + (5 : ℕ) • z.2)
  map_zero' := by simp
  map_add' := by
    intro z w
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, nsmul_add] <;> abel

/-- The real covering descends to the torus covering. -/
private theorem quotient_covering (z : Plane) :
    quotientPoint (covering z) = torusCovering (quotientPoint z) := by
  apply Prod.ext <;> simp [quotientPoint, covering, torusCovering, ← AddCircle.coe_nsmul]

/-- Surjectivity is explicit: choose real lifts and apply the inverse matrix
`(1/14)[[5,-1],[-1,3]]` before projecting to the torus. -/
private theorem torusCovering_surjective : Surjective torusCovering := by
  rintro ⟨x, y⟩
  refine Quotient.inductionOn' x (fun a ↦ ?_)
  refine Quotient.inductionOn' y (fun b ↦ ?_)
  refine ⟨quotientPoint ((5 * a - b) / 14, (-a + 3 * b) / 14), ?_⟩
  rw [← quotient_covering]
  have heq : covering ((5 * a - b) / 14, (-a + 3 * b) / 14) = (a, b) := by
    apply Prod.ext <;> dsimp [covering] <;> ring
  rw [heq]
  rfl

/-- The real covering is continuous. -/
theorem covering_continuous : Continuous covering :=
  ((continuous_const.mul continuous_fst).add continuous_snd).prodMk
    (continuous_fst.add (continuous_const.mul continuous_snd))

/-- The average over the unit square `[0,1]²`. -/
@[expose] noncomputable def squareAverage {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Plane → V) : V := ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f (x, y)

/-- The unit-square average of a lifted torus field is its Haar integral. -/
theorem squareAverage_torusLift (f : C(Torus, ℂ)) :
    squareAverage (torusLift f) = ∫ z, f z ∂torusMeasure := by
  rw [squareAverage, ← coefficient_zero_eq_integral, coefficient_zero_eq_mean]

/-- Unit-square version for a continuous unit-periodic complex field. -/
theorem squareAverage_covering_iterate {f : Plane → ℂ}
    (hf : Continuous f) (hp : UnitPeriodic f) (n : ℕ) :
    squareAverage (fun z ↦ f (covering^[n] z)) = squareAverage f := by
  let g : C(Torus, ℂ) := descendContinuous f hf hp
  have hc : Continuous torusCovering := ((continuous_fst.nsmul 3).add continuous_snd).prodMk
    (continuous_fst.add (continuous_snd.nsmul 5))
  let h : C(Torus, ℂ) :=
    ⟨fun z ↦ g (torusCovering^[n] z), g.continuous.comp (hc.iterate n)⟩
  have heq : torusLift h = (fun z ↦ f (covering^[n] z)) := by
    funext z
    change g (torusCovering^[n] (quotientPoint z)) = f (covering^[n] z)
    rw [← (Semiconj.iterate_right (f := quotientPoint) quotient_covering n) z]
    rfl
  have hm : MeasurePreserving (torusCovering^[n]) torusMeasure torusMeasure :=
    (torusCovering.measurePreserving hc torusCovering_surjective
      rfl).iterate n
  have hg : squareAverage f = ∫ z, g z ∂torusMeasure := squareAverage_torusLift g
  rw [← heq, squareAverage_torusLift, hg]
  exact (integral_map hm.measurable.aemeasurable g.continuous.aestronglyMeasurable).symm.trans
    (by rw [hm.map_eq])

/-- Real-valued form, with the same unit-square integral. -/
theorem squareAverage_covering_iterate_real {f : Plane → ℝ}
    (hf : Continuous f)
    (hp : ∀ z : Plane, ∀ k : Frequency, f (z + ((k.1 : ℝ), (k.2 : ℝ))) = f z)
    (n : ℕ) : squareAverage (fun z ↦ f (covering^[n] z)) = squareAverage f := by
  have hp' : UnitPeriodic (fun z ↦ (f z : ℂ)) := fun z k ↦ congrArg Complex.ofReal (hp z k)
  have h := squareAverage_covering_iterate (Complex.continuous_ofReal.comp hf) hp' n
  apply Complex.ofReal_injective
  simpa only [squareAverage, Function.comp_def, ← intervalIntegral.integral_ofReal] using h

/-! ## Lattice periodization and its integral -/

/-- The integer lattice point `k ∈ ℤ²` in the plane. -/
@[expose] noncomputable def latticePoint (k : Frequency) : Plane := ((k.1 : ℝ), (k.2 : ℝ))

/-- Lattice points are additive. -/
theorem latticePoint_add (k l : Frequency) :
    latticePoint (k + l) = latticePoint k + latticePoint l := by
  ext <;> simp [latticePoint]

/-- On a set embedded in the torus, at most one lattice translate of a point lies in the set. -/
theorem latticeTranslate_unique {s : Set Plane} (hs : InjOn quotientPoint s)
    {z : Plane} {k l : Frequency} (hk : latticePoint k + z ∈ s)
    (hl : latticePoint l + z ∈ s) : k = l := by
  simpa [latticePoint, Prod.ext_iff] using
    hs hk hl (by simp [quotientPoint, latticePoint, circle_int_eq_zero])

/-- Integer frequencies act on the plane by translation by their lattice points. -/
local instance latticeAddAction : AddAction Frequency Plane where
  vadd k z := latticePoint k + z
  zero_vadd z := by
    change latticePoint 0 + z = z
    simp [latticePoint]
  add_vadd k l z := by
    change latticePoint (k + l) + z = latticePoint k + (latticePoint l + z)
    simp [latticePoint, Prod.add_def, add_assoc]

/-- Translation of the plane by integer lattice frequencies is measurable. -/
local instance : MeasurableVAdd Frequency Plane where
  measurable_const_vadd _ := measurable_const.add measurable_id
  measurable_vadd_const _ := measurable_of_countable _

/-- Planar Lebesgue measure is invariant under integer lattice translation. -/
local instance : VAddInvariantMeasure Frequency Plane (volume : Measure Plane) where
  measure_preimage_vadd k s _ :=
    measure_preimage_add (volume : Measure Plane) (latticePoint k) s

/-- The half-open unit square, a fundamental domain for `ℤ²`. -/
@[expose] noncomputable def fundamentalSquare : Set Plane := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1

/-- The half-open unit square is proved to tile the plane, using integer floors. -/
private theorem fundamentalSquare_isAddFundamentalDomain :
    IsAddFundamentalDomain Frequency fundamentalSquare (volume : Measure Plane) := by
  apply IsAddFundamentalDomain.mk'
    ((measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet)
  intro z
  refine ⟨(-⌊z.1⌋, -⌊z.2⌋), ?_, ?_⟩
  · change ((-⌊z.1⌋ : ℤ) : ℝ) + z.1 ∈ Ico (0 : ℝ) 1 ∧
      ((-⌊z.2⌋ : ℤ) : ℝ) + z.2 ∈ Ico (0 : ℝ) 1
    simpa only [Int.cast_neg, Int.fract, sub_eq_add_neg, add_comm]
      using And.intro ⟨Int.fract_nonneg z.1, Int.fract_lt_one z.1⟩
        ⟨Int.fract_nonneg z.2, Int.fract_lt_one z.2⟩
  · intro k hk
    have h1 : ⌊(k.1 : ℝ) + z.1⌋ = 0 := Int.floor_eq_zero_iff.mpr hk.1
    have h2 : ⌊(k.2 : ℝ) + z.2⌋ = 0 := Int.floor_eq_zero_iff.mpr hk.2
    rw [Int.floor_intCast_add] at h1 h2
    apply Prod.ext <;> dsimp
    · omega
    · omega

/-- The periodization is the sum over integer translates. -/
@[expose] noncomputable def periodize {V : Type*} [NormedAddCommGroup V] (f : Plane → V)
    (z : Plane) : V := ∑' k : Frequency, f (latticePoint k + z)

/-- A compactly supported field has only finitely many active translates on
every bounded set. This supplies a local finite-sum formula. -/
theorem finite_translates_on_ball {V : Type*} [Zero V] {f : Plane → V}
    (hf : HasCompactSupport f) (R : ℝ) :
    ∃ s : Finset Frequency, ∀ z : Plane, ‖z‖ ≤ R →
      ∀ k : Frequency, k ∉ s → f (latticePoint k + z) = 0 := by
  classical
  obtain ⟨C, hC⟩ := hf.isCompact.isBounded.exists_norm_le
  let N : ℤ := ⌈C + R⌉
  refine ⟨(Finset.Icc (-N) N).product (Finset.Icc (-N) N), ?_⟩
  intro z hz k hk
  by_contra hne
  have hnorm : ‖latticePoint k‖ ≤ C + R := by
    calc
      ‖latticePoint k‖ = ‖(latticePoint k + z) - z‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖latticePoint k + z‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ C + R := add_le_add (hC _ (subset_tsupport f hne)) hz
  have hn : C + R ≤ (N : ℝ) := Int.le_ceil _
  have hk1 : |(k.1 : ℝ)| ≤ (N : ℝ) := (norm_fst_le (latticePoint k)).trans (hnorm.trans hn)
  have hk2 : |(k.2 : ℝ)| ≤ (N : ℝ) := (norm_snd_le (latticePoint k)).trans (hnorm.trans hn)
  have hm (a : ℤ) (ha : |(a : ℝ)| ≤ N) : a ∈ Finset.Icc (-N) N := by
    rw [abs_le] at ha
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩
  exact hk (Finset.mem_product.2 ⟨hm _ hk1, hm _ hk2⟩)

/-- The periodization of a continuous compactly supported field is continuous. -/
theorem periodize_continuous {V : Type*} [NormedAddCommGroup V] {f : Plane → V}
    (hf : Continuous f) (hcf : HasCompactSupport f) : Continuous (periodize f) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  obtain ⟨s, hs⟩ := finite_translates_on_ball hcf (‖z‖ + 1)
  have hsum : Continuous (fun w ↦ ∑ k ∈ s, f (latticePoint k + w)) :=
    continuous_finsetSum _ (fun k _ ↦ hf.comp (continuous_const.add continuous_id))
  refine hsum.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
    (lt_add_one ‖z‖)] with w hw
  exact tsum_eq_sum (hs w hw.le)

/-- The periodization is lattice periodic. -/
private theorem periodize_periodic {V : Type*} [NormedAddCommGroup V]
    (f : Plane → V) (z : Plane) (k : Frequency) :
    periodize f (z + latticePoint k) = periodize f z := by
  unfold periodize
  calc
    (∑' l : Frequency, f (latticePoint l + (z + latticePoint k))) =
        ∑' l : Frequency, f (latticePoint (l + k) + z) := by
      apply tsum_congr
      intro l
      rw [latticePoint_add]
      congr 1
      abel
    _ = ∑' l : Frequency, f (latticePoint l + z) :=
      (Equiv.addRight k).tsum_eq (fun l : Frequency ↦ f (latticePoint l + z))

/-- On an injective slot, a periodization equals the one native copy present
there. The result includes the case that the native value itself is zero. -/
private theorem periodize_eq_native_copy {V : Type*} [NormedAddCommGroup V]
    {s : Set Plane} (hs : InjOn quotientPoint s) {f : Plane → V}
    (hf : Function.support f ⊆ s) {z : Plane} {k : Frequency}
    (hk : latticePoint k + z ∈ s) : periodize f z = f (latticePoint k + z) := by
  apply tsum_eq_single k
  intro l hl
  by_contra hne
  exact hl (latticeTranslate_unique hs (hf hne) hk)

/-- Products of periodized fields have no cross-copy terms when both
native fields are supported in the same injective slot. -/
theorem periodize_mul_of_injective_support {s : Set Plane} (hs : InjOn quotientPoint s)
    {f g : Plane → ℝ} (hf : Function.support f ⊆ s) (hg : Function.support g ⊆ s)
    (z : Plane) : periodize f z * periodize g z = periodize (fun w ↦ f w * g w) z := by
  have hfg : Function.support (fun w ↦ f w * g w) ⊆ s := by
    intro w hw
    exact hf (mul_ne_zero_iff.mp hw).1
  by_cases h : ∃ k : Frequency, f (latticePoint k + z) ≠ 0
  · obtain ⟨k, hk⟩ := h
    rw [periodize_eq_native_copy hs hf (hf hk),
      periodize_eq_native_copy hs hg (hf hk),
      periodize_eq_native_copy hs hfg (hf hk)]
  · have hzero : ∀ k : Frequency, f (latticePoint k + z) = 0 := by
      simpa only [not_exists, not_not] using h
    simp [periodize, hzero]

/-- The set-integral and iterated-integral descriptions of the unit-square
average agree. Endpoint choices have zero Lebesgue measure. -/
theorem squareAverage_eq_setIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Plane → V} (hf : Continuous f) :
    squareAverage f = ∫ z in fundamentalSquare, f z := by
  have hi : Integrable f ((volume.restrict (Ico (0 : ℝ) 1)).prod
      (volume.restrict (Ico (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  have h := integral_prod_symm f hi
  rw [Measure.prod_restrict] at h
  change (∫ z in fundamentalSquare, f z) =
    ∫ y in Ico (0 : ℝ) 1, ∫ x in Ico (0 : ℝ) 1, f (x, y) at h
  simp only [restrict_Ico_eq_restrict_Ioc] at h
  simp only [squareAverage, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact h.symm

/-- Every integrable field, in particular a smooth compactly supported slot,
has exactly its plane integral as the integral of its lattice periodization. -/
private theorem integral_periodize {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Plane → V} (hf : Integrable f) :
    (∫ z in fundamentalSquare, periodize f z) = ∫ z, f z := by
  have hm (k : Frequency) :
      AEStronglyMeasurable (fun z ↦ f (latticePoint k + z))
        (volume.restrict fundamentalSquare) :=
    (hf.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_add_left (volume : Measure Plane) (latticePoint k))).restrict
  have hn : (∑' k : Frequency,
      ∫⁻ z in fundamentalSquare, ‖f (latticePoint k + z)‖ₑ) ≠ ⊤ := by
    change (∑' k : Frequency, ∫⁻ z in fundamentalSquare, ‖f (k +ᵥ z)‖ₑ) ≠ ⊤
    rw [← fundamentalSquare_isAddFundamentalDomain.lintegral_eq_tsum''
      (fun z ↦ ‖f z‖ₑ)]
    exact hf.hasFiniteIntegral.ne
  change (∫ z in fundamentalSquare, ∑' k : Frequency, f (latticePoint k + z)) = _
  rw [integral_tsum hm hn]
  exact (fundamentalSquare_isAddFundamentalDomain.integral_eq_tsum'' f hf).symm

/-! ## Native coordinates and the determinant prefactor -/

/-- A native field placed at `center` in the linear coordinate chart `L`. -/
@[expose] noncomputable def nativeField {V : Type*} (L : Plane ≃L[ℝ] Plane) (center : Plane)
    (f : Plane → V) (z : Plane) : V := f (L.symm (z - center))

/-- A native field of a continuous field is continuous. -/
theorem nativeField_continuous {V : Type*} [TopologicalSpace V]
    (L : Plane ≃L[ℝ] Plane) (center : Plane) {f : Plane → V} (hf : Continuous f) :
    Continuous (nativeField L center f) :=
  hf.comp (L.symm.continuous.comp (continuous_id.sub continuous_const))

/-- A native field of a compactly supported field has compact support. -/
theorem nativeField_hasCompactSupport {V : Type*} [Zero V]
    (L : Plane ≃L[ℝ] Plane) (center : Plane) {f : Plane → V} (hf : HasCompactSupport f) :
    HasCompactSupport (nativeField L center f) :=
  (hf.comp_homeomorph L.symm.toHomeomorph).comp_homeomorph
    (Homeomorph.subRight center)

/-- The linear change of variables, including the absolute determinant. -/
private theorem integral_nativeField {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Plane ≃L[ℝ] Plane) (center : Plane) (f : Plane → V) :
    (∫ z, nativeField L center f z) =
      |LinearMap.det (L : Plane →ₗ[ℝ] Plane)| • ∫ z, f z := by
  unfold nativeField
  rw [integral_sub_right_eq_self (fun z ↦ f (L.symm z)) center]
  change (∫ x, f (L.symm.toHomeomorph.toMeasurableEquiv x)) = _
  rw [← integral_map_equiv (μ := (volume : Measure Plane)) L.symm.toHomeomorph.toMeasurableEquiv f]
  have hmap : Measure.map L.symm (volume : Measure Plane) =
      ENNReal.ofReal |(LinearMap.det (L.symm : Plane →ₗ[ℝ] Plane))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Plane)
      (LinearEquiv.isUnit_det' L.symm.toLinearEquiv).ne_zero
  change (∫ y, f y ∂Measure.map L.symm volume) = _
  rw [hmap, integral_smul_measure]
  have hd : LinearMap.det (L.symm : Plane →ₗ[ℝ] Plane) =
      (LinearMap.det (L : Plane →ₗ[ℝ] Plane))⁻¹ :=
    LinearEquiv.det_coe_symm L.toLinearEquiv
  rw [hd, inv_inv, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The linear map with the radial and longitudinal vectors as its columns. -/
@[expose] noncomputable def slotLinearMap (vr vt : Plane) : Plane →ₗ[ℝ] Plane :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![vr.1, vt.1; vr.2, vt.2]

/-- The determinant of the slot linear map. -/
private theorem det_slotLinearMap (vr vt : Plane) :
    LinearMap.det (slotLinearMap vr vt) = vr.1 * vt.2 - vr.2 * vt.1 := by
  simp [slotLinearMap, LinearMap.det_toLin, Matrix.det_fin_two, mul_comm]

/-- The nondegenerate native chart. -/
@[expose] noncomputable def slotChart (vr vt : Plane) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) :
    Plane ≃L[ℝ] Plane :=
  ((slotLinearMap vr vt).equivOfDetNeZero
    (by exact (det_slotLinearMap vr vt).trans_ne hdet)).toContinuousLinearEquiv

/-- Evaluation of the native chart. -/
theorem slotChart_apply (vr vt : Plane) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (z : Plane) :
    slotChart vr vt hdet z = z.1 • vr + z.2 • vt := by
  change slotLinearMap vr vt z = _
  rw [slotLinearMap, Matrix.toLin_finTwoProd_apply]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- The determinant of the native chart. -/
private theorem det_slotChart (vr vt : Plane) (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) :
    LinearMap.det (slotChart vr vt hdet : Plane →ₗ[ℝ] Plane) =
      vr.1 * vt.2 - vr.2 * vt.1 := det_slotLinearMap vr vt

/-- Rescaling the transverse coordinate by `ci`. -/
noncomputable def transverseChart (ci : ℝ) (hci : ci ≠ 0) : Plane ≃L[ℝ] Plane :=
  slotChart (1, 0) (0, ci) (by simpa using hci)

/-- Evaluation of the transverse chart. -/
theorem transverseChart_apply (ci : ℝ) (hci : ci ≠ 0) (z : Plane) :
    transverseChart ci hci z = (z.1, ci * z.2) := by
  rw [transverseChart, slotChart_apply]
  ext <;> simp [mul_comm]

/-- Evaluation of the inverse transverse chart. -/
theorem transverseChart_symm_apply (ci : ℝ) (hci : ci ≠ 0) (z : Plane) :
    (transverseChart ci hci).symm z = (z.1, z.2 / ci) := by
  apply (transverseChart ci hci).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, transverseChart_apply]
  ext <;> simp [hci, mul_div_cancel₀]

/-- `η = ci * v - r0`, written as the field in the native `(ξ,η)` coordinates. -/
@[expose]
noncomputable def transverseStretch {V : Type*} (ci r0 : ℝ) (f : Plane → V) (z : Plane) : V :=
  f (z.1, (z.2 + r0) / ci)

/-- The transverse stretch is a native field in the transverse chart. -/
private theorem transverseStretch_eq_nativeField {V : Type*} (ci r0 : ℝ) (hci : ci ≠ 0)
    (f : Plane → V) :
    transverseStretch ci r0 f = nativeField (transverseChart ci hci) (0, -r0) f := by
  funext z
  simp [transverseStretch, nativeField, transverseChart_symm_apply]

/-- The transverse stretch of a continuous field is continuous. -/
theorem transverseStretch_continuous {V : Type*} [TopologicalSpace V] (ci r0 : ℝ)
    (hci : ci ≠ 0) {f : Plane → V} (hf : Continuous f) :
    Continuous (transverseStretch ci r0 f) := by
  rw [transverseStretch_eq_nativeField ci r0 hci]
  exact nativeField_continuous _ _ hf

/-- The transverse stretch of a compactly supported field has compact support. -/
theorem transverseStretch_hasCompactSupport {V : Type*} [Zero V] (ci r0 : ℝ)
    (hci : ci ≠ 0) {f : Plane → V} (hf : HasCompactSupport f) :
    HasCompactSupport (transverseStretch ci r0 f) := by
  rw [transverseStretch_eq_nativeField ci r0 hci]
  exact nativeField_hasCompactSupport _ _ hf

/-- A product of compactly supported profiles has compact support. -/
theorem productProfile_hasCompactSupport {a b : ℝ → ℝ}
    (ha : HasCompactSupport a) (hb : HasCompactSupport b) :
    HasCompactSupport (fun z : Plane ↦ a z.1 * b z.2) := by
  apply HasCompactSupport.of_support_subset_isCompact (ha.isCompact.prod hb.isCompact)
  intro z hz
  exact ⟨subset_tsupport a (mul_ne_zero_iff.mp hz).1,
    subset_tsupport b (mul_ne_zero_iff.mp hz).2⟩

/-- The native covariance coefficient before angular averaging. -/
@[expose] noncomputable def pulseProfile (χ ψ x : ℝ → ℝ) (t : ℝ → Vec2)
    (i : Fin 2) (z : Plane) : ℝ := χ z.1 ^ 2 * (ψ z.2 ^ 2 * x z.2 * t z.2 i)

/-! ## The real-cosine factor in (7.27) -/

/-- An arbitrary phase shift does not change the average of a nonzero integer
angular harmonic squared. -/
theorem angularMean_cos_sq_harmonic (j : ℤ) (hj : j ≠ 0) (phase : ℝ) :
    SmoothLoop.angularMean (fun θ ↦ Real.cos ((j : ℝ) * θ + phase) ^ 2) = 1 / 2 := by
  have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  have hs : Real.sin ((j : ℝ) * (2 * Real.pi) + phase) = Real.sin phase := by
    rw [add_comm]
    exact Real.sin_add_int_mul_two_pi phase j
  have hc : Real.cos ((j : ℝ) * (2 * Real.pi) + phase) = Real.cos phase := by
    rw [add_comm]
    exact Real.cos_add_int_mul_two_pi phase j
  unfold SmoothLoop.angularMean
  rw [intervalIntegral.integral_comp_mul_add (fun θ ↦ Real.cos θ ^ 2) hjR phase,
    integral_cos_sq]
  simp only [mul_zero, zero_add, hs, hc, smul_eq_mul]
  field_simp [hjR, Real.pi_ne_zero] ; ring

/-- The unit-square average is homogeneous. -/
theorem squareAverage_const_mul (c : ℝ) (f : Plane → ℝ) :
    squareAverage (fun z ↦ c * f z) = c * squareAverage f := by
  simp only [squareAverage, intervalIntegral.integral_const_mul]

/-- The covariance column (7.27) in Step 1 of the proof of Proposition 7.5, for periodized slot
coefficients and angular averages. The harmonic is the rounded integer
`k*p`, so its only required property here is nonzero integrality. -/
theorem primary_covariance_average (vr vt center : Plane)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (ci r0 : ℝ) (hci : 0 < ci)
    {χ ψ x : ℝ → ℝ} {t : ℝ → Vec2}
    (hχ : Continuous χ) (hψ : Continuous ψ) (hx : Continuous x) (ht : Continuous t)
    (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ) (i : Fin 2) (n : ℕ)
    (phase : Plane → ℝ) (j : ℤ) (hj : j ≠ 0) :
    let a := fun z ↦ periodize
      (nativeField (slotChart vr vt hdet) center
        (transverseStretch ci r0 (pulseProfile χ ψ x t i)))
      (covering^[n] z)
    squareAverage (fun z ↦ SmoothLoop.angularMean
      (fun θ ↦ a z * Real.cos ((j : ℝ) * θ + phase z) ^ 2)) =
      (|vr.1 * vt.2 - vr.2 * vt.1| / 2) * (∫ ξ : ℝ, χ ξ ^ 2) *
        PulseCovariance.pulseColumn ci ψ x t i := by
  simp only [SmoothLoop.angularMean_const_mul, angularMean_cos_sq_harmonic j hj,
    mul_comm _ (1 / 2 : ℝ), squareAverage_const_mul]
  have hb : Continuous (fun v ↦ ψ v ^ 2 * x v * t v i) :=
    ((hψ.pow 2).mul hx).mul ((continuous_apply i).comp ht)
  have hf : Continuous (pulseProfile χ ψ x t i) :=
    ((hχ.pow 2).comp continuous_fst).mul (hb.comp continuous_snd)
  have hcf : HasCompactSupport (pulseProfile χ ψ x t i) :=
    productProfile_hasCompactSupport (a := fun ξ ↦ χ ξ ^ 2)
      (b := fun v ↦ ψ v ^ 2 * x v * t v i)
      (hcχ.mono fun ξ hξ h ↦ hξ (by simp [h])) (hcψ.mono fun v hv h ↦ hv (by simp [h]))
  have hs := nativeField_continuous (slotChart vr vt hdet) center
    (transverseStretch_continuous ci r0 hci.ne' hf)
  have hc := nativeField_hasCompactSupport (slotChart vr vt hdet) center
    (transverseStretch_hasCompactSupport ci r0 hci.ne' hcf)
  have hprod : ∫ z, pulseProfile χ ψ x t i z =
      (∫ ξ : ℝ, χ ξ ^ 2) * ∫ v : ℝ, ψ v ^ 2 * x v * t v i := by
    exact integral_prod_mul (fun ξ ↦ χ ξ ^ 2) (fun v ↦ ψ v ^ 2 * x v * t v i)
  rw [squareAverage_covering_iterate_real (periodize_continuous hs hc) (periodize_periodic _) n,
    squareAverage_eq_setIntegral (periodize_continuous hs hc),
    integral_periodize (hs.integrable_of_hasCompactSupport hc), integral_nativeField,
    det_slotChart, transverseStretch_eq_nativeField ci r0 hci.ne', integral_nativeField,
    transverseChart, det_slotChart, hprod]
  simp only [PulseCovariance.pulseColumn, smul_eq_mul, abs_of_pos hci, mul_zero,
    sub_zero, one_mul]
  ring

end NavierStokes.TorusAverages
