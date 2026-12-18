/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Mean.Updates.IntegratedMeanBalances
import PDE.Analysis.Integration.ParametricIntervalSmooth.Local
import Mathlib.MeasureTheory.Group.Integral

/-!
# Slow moments of flat weighted mean fields

These are the mean coefficient classes of Section 6.4 of the paper, closed under the operations of
Proposition 6.6. The two-edge weight absorbs every fixed inverse-edge polynomial, so the
derivatives of a supported mean field have global band bounds.

Finite torus averaging and radial integration preserve these bounds. All derivatives here are
`iteratedFDeriv` of the integral.

## Main definitions

* `affineAverage`: a finite affine average of a function.
* `liftedTorusAverage`: the auxiliary torus average on lifted points.
* `liftedPressureMass`: the pressure mass on lifted points.
* `radialWeighted`: a field multiplied by the radial power `r^k`.

## Main results

* `norm_iteratedFDeriv_affine_le`: precomposition with an affine map with `‖L‖ ≤ 1` does not
  increase any jet.
* `liftedTorusAverage_contDiff`, `liftedTorusAverage_supported`: the torus average is smooth and
  keeps the radial support.
* `liftedPressureMass_eq`: the pressure mass is the radial integral of the torus average.
* `pressureMass_radialWeighted`: the radial power passes outside the torus average.
-/

public section

namespace NavierStokes.MeanMomentBounds

noncomputable section

open Set Function MeasureTheory Filter
open scoped ContDiff Topology Interval BigOperators
open WeightedClasses WeightedRadialPrimitive

variable {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
/-- A continuous radially supported field vanishes wherever the radius is outside `(a, b)`. -/
theorem supported_zero_outside_open {a b : ℝ} {f : ℝ × D → E}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    {x : ℝ × D} (hx : x.1 ∉ Ioo a b) : f x = 0 := by
  have hslice : Continuous (fun r ↦ f (r, x.2)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have hclosed : support (fun r ↦ f (r, x.2)) ⊆ Icc a b := fun r hr ↦ hs hr
  have hopen : support (fun r ↦ f (r, x.2)) ⊆ Ioo a b := by
    simpa only [interior_Icc] using hslice.isOpen_support.subset_interior_iff.mpr hclosed
  by_contra hn
  exact hx (hopen hn)

/-- Exact higher chain rule for an affine map. -/
theorem iteratedFDeriv_affine (L : D →L[ℝ] E) (v : E) {f : E → F}
    (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : D) :
    iteratedFDeriv ℝ j (fun y ↦ f (L y + v)) x =
      (iteratedFDeriv ℝ j f (L x + v)).compContinuousLinearMap (fun _ ↦ L) := by
  have ht : ContDiff ℝ ∞ (fun y ↦ f (y + v)) :=
    hf.comp (contDiff_id.add contDiff_const)
  have he := L.iteratedFDeriv_comp_right ht x
    (show (j : WithTop ℕ∞) ≤ ∞ from by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
  simpa only [Function.comp_def, iteratedFDeriv_comp_add_right] using he

/-- Precomposition with `y ↦ L y + v`, `‖L‖ ≤ 1`, does not increase the norm of any jet. -/
theorem norm_iteratedFDeriv_affine_le (L : D →L[ℝ] E) (hL : ‖L‖ ≤ 1)
    (v : E) {f : E → F} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : D) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f (L y + v)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (L x + v)‖ := by
  rw [iteratedFDeriv_affine L v hf]
  refine ((iteratedFDeriv ℝ j f (L x + v)).norm_compContinuousLinearMap_le _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg L) hL)

/-- The unweighted slow strip keeps precisely the same band scales. -/
noncomputable def slowStripData (ε S : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hS : ∀ n, 1 ≤ S n) :
    StripData D where
  domain := univ
  isOpen_domain := isOpen_univ
  epsilon := ε
  epsilon_pos := hε
  epsilon_le_one := hεone
  slow := S
  one_le_slow := hS
  delta := fun _ ↦ 1
  delta_pos := fun _ _ ↦ zero_lt_one
  zeta := fun _ ↦ 1
  zeta_smooth := contDiffOn_const
  zeta_nonneg := fun _ _ ↦ zero_le_one

section AffineAverage

variable [CompleteSpace F]

/-- A finite affine average; coordinate projections and torus insertion are
special cases. -/
noncomputable def affineAverage (L : D →L[ℝ] E) (v : E) (a b : ℝ) (f : E → F) (x : D) : F :=
  ∫ t in a..b, f (L x + t • v)

/-- The affine average of a smooth function is smooth. -/
theorem affineAverage_contDiff (L : D →L[ℝ] E) (v : E) (a b : ℝ) {f : E → F}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (affineAverage L v a b f) := by
  exact PDE.Analysis.contDiff_intervalIntegral
    (H := fun q : D × ℝ ↦ f (L q.1 + q.2 • v))
    (hf.comp ((L.contDiff.comp contDiff_fst).add (contDiff_snd.smul contDiff_const))) a b

end AffineAverage

section Torus

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The projection that sets the first auxiliary torus coordinate to zero. -/
noncomputable def eraseAuxX : PressureStream.Lift P →L[ℝ] PressureStream.Lift P where
  toFun x := (x.1, (x.2.1, (0, x.2.2.2)))
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp
  cont := continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_const.prodMk continuous_snd.snd.snd))

/-- The projection that sets the second auxiliary torus coordinate to zero. -/
noncomputable def eraseAuxY : PressureStream.Lift P →L[ℝ] PressureStream.Lift P where
  toFun x := (x.1, (x.2.1, (x.2.2.1, 0)))
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp
  cont := continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_snd.snd.fst.prodMk continuous_const))

/-- Erasing the first auxiliary coordinate has norm at most one. -/
theorem norm_eraseAuxX_le : ‖eraseAuxX (P := P)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(x.1, (x.2.1, (0, x.2.2.2)))‖ ≤ 1 * ‖x‖
  simp only [one_mul, Prod.norm_def, norm_zero]
  exact max_le_max le_rfl (max_le_max le_rfl (max_le_max (norm_nonneg _) le_rfl))

/-- Erasing the second auxiliary coordinate has norm at most one. -/
theorem norm_eraseAuxY_le : ‖eraseAuxY (P := P)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(x.1, (x.2.1, (x.2.2.1, 0)))‖ ≤ 1 * ‖x‖
  simp only [one_mul, Prod.norm_def, norm_zero]
  exact max_le_max le_rfl (max_le_max le_rfl (max_le_max le_rfl (norm_nonneg _)))

/-- The unit vector of the first auxiliary torus coordinate. -/
noncomputable def auxX : PressureStream.Lift P := (0, (0, (1, 0)))
/-- The unit vector of the second auxiliary torus coordinate. -/
noncomputable def auxY : PressureStream.Lift P := (0, (0, (0, 1)))

/-- Erasing the first auxiliary coordinate and adding `t auxX` sets that coordinate to `t`. -/
@[simp] theorem eraseAuxX_add_smul (x : PressureStream.Lift P) (t : ℝ) :
    eraseAuxX x + t • auxX = (x.1, (x.2.1, (t, x.2.2.2))) := by
  ext <;> simp [eraseAuxX, auxX]

/-- Erasing the second auxiliary coordinate and adding `t auxY` sets that coordinate to `t`. -/
@[simp] theorem eraseAuxY_add_smul (x : PressureStream.Lift P) (t : ℝ) :
    eraseAuxY x + t • auxY = (x.1, (x.2.1, (x.2.2.1, t))) := by
  ext <;> simp [eraseAuxY, auxY]

/-- The auxiliary torus average, viewed again as a function on lifted points. -/
noncomputable def liftedTorusAverage (f : PressureStream.Lift P → ℝ)
    (x : PressureStream.Lift P) : ℝ := PressureStream.torusAverage f (x.1, x.2.1)

/-- The torus average is the iterate of the two coordinate affine averages over `[0, 1]`. -/
theorem liftedTorusAverage_eq_affine (f : PressureStream.Lift P → ℝ) :
    liftedTorusAverage f = affineAverage eraseAuxY auxY 0 1
      (affineAverage eraseAuxX auxX 0 1 f) := by
  funext x
  simp only [affineAverage, eraseAuxY_add_smul, eraseAuxX_add_smul,
    liftedTorusAverage, PressureStream.torusAverage, PressureStream.torusInner]

/-- The torus average of a smooth function is smooth. -/
theorem liftedTorusAverage_contDiff {f : PressureStream.Lift P → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (liftedTorusAverage f) :=
  (PressureStream.torusAverage_contDiff hf).comp (contDiff_fst.prodMk contDiff_snd.fst)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The torus average keeps the radial support. -/
theorem liftedTorusAverage_supported {a b : ℝ} {f : PressureStream.Lift P → ℝ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (liftedTorusAverage f) := by
  intro x hx
  exact PressureStream.torusAverage_supported hs hx

end Torus

section PressureMass

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The pressure mass, viewed again as a function on lifted points. -/
noncomputable def liftedPressureMass (f : PressureStream.Lift P → ℝ)
    (x : PressureStream.Lift P) : ℝ := PressureStream.pressureMass f x.2.1

/-- The pressure mass is the radial integral of the torus average. -/
theorem liftedPressureMass_eq (f : PressureStream.Lift P → ℝ) :
    liftedPressureMass f = TransportPrimitive.totalIntegral 0 0 (liftedTorusAverage f) := by
  funext x
  have h : TransportPrimitive.totalIntegral 0 0 (liftedTorusAverage f) x =
      ∫ r, liftedTorusAverage f (r, x.2) := by
    simp only [TransportPrimitive.totalIntegral, TransportPrimitive.shift, zero_mul, zero_smul]
    change (∫ u, liftedTorusAverage f (x.1 + u, x.2 + 0)) = _
    simp only [add_zero]
    exact integral_add_left_eq_self (μ := volume) (fun r ↦ liftedTorusAverage f (r, x.2)) x.1
  rw [h]
  rfl

/-- The pressure mass of a smooth radially supported field is smooth. -/
theorem liftedPressureMass_contDiff {a b : ℝ} {f : PressureStream.Lift P → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) :
    ContDiff ℝ ∞ (liftedPressureMass f) :=
  (PressureStream.pressureMass_contDiff hf hs).comp contDiff_snd.fst

/-- The embedding of the slow plane into lifted points, with the other coordinates zero. -/
noncomputable def insertSlow : P →L[ℝ] PressureStream.Lift P where
  toFun p := (0, (p, (0, 0)))
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp
  cont := continuous_const.prodMk (continuous_id.prodMk continuous_const)

/-- The slow embedding has norm at most one. -/
theorem norm_insertSlow_le : ‖insertSlow (P := P)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change ‖((0 : ℝ), (p, ((0 : ℝ), (0 : ℝ))))‖ ≤ 1 * ‖p‖
  simp only [one_mul, Prod.norm_def, norm_zero, max_self,
    max_eq_left (norm_nonneg p), max_eq_right (norm_nonneg p)]
  exact le_rfl

end PressureMass

section WeightedMoments

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A smooth function of the radius alone is in the unweighted class of order zero. -/
theorem radialCoefficient_unweighted
    {a b cL cR : ℝ} (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε S : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1)
    (hS : ∀ n, 1 ≤ S n) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    UnweightedClass (logStripData (E := P) a b cL cR ha hcL hcR ε S hε hεone hS) 0
      (fun _ x ↦ g x.1) := by
  apply unweighted_of_finiteJetBounds _ _ (hg.comp contDiff_fst).contDiffOn
  intro m
  obtain ⟨C, _, hb⟩ := cutoff_finiteJet_bound (E := P) a b g hg m
  exact ⟨C, fun j hj x hx ↦ hb j hj x ⟨hx.1.le, hx.2.le⟩⟩

/-- The field multiplied by the radial power `r^k`. -/
noncomputable def radialWeighted (k : ℕ) (f : ℝ × P → ℝ) (x : ℝ × P) : ℝ :=
  x.1 ^ k * f x

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The radial power is outside the auxiliary torus average, exactly as in
the pressure and two integrated flux defects. -/
theorem pressureMass_radialWeighted (k : ℕ) (f : PressureStream.Lift P → ℝ) (p : P) :
    PressureStream.pressureMass (radialWeighted k f) p =
      IntegratedMeanBalances.radialMoment k (PressureStream.torusAverage f) p := by
  simp only [PressureStream.pressureMass, PressureStream.torusAverage,
    PressureStream.torusInner, radialWeighted, IntegratedMeanBalances.radialMoment,
    IntegratedMeanBalances.moment, intervalIntegral.integral_const_mul]

end WeightedMoments

end

end NavierStokes.MeanMomentBounds
