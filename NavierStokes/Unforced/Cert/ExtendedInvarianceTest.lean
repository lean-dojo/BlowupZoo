/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedInvarianceTrace
public import NavierStokes.Unforced.Cert.TestPairing
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.MeasureTheory.AlmostEverywhere

/-!
# Test fields and right sides under time shifts and rotations

To show that the defect of an extended certificate is symmetric, we pair it with a test field and
move the symmetry there. `Breakdown.Cert.Internal.ExtendedInvarianceTest.isSpaceTimeTestField_rot`
shows that if `φ` is a divergence-free space-time test field, so is `(σ, y) ↦ R⁻¹ φ(σ, R y)` for a
linear isometry `R`, and likewise for time shifts. The embedding `testInHH` commutes with shifts
and, given one clause of `ProjectionHolds`, with rotations, and both are adjoint to their inverses
on `HH`. `NavierStokes.Unforced.Cert.ExtendedInvariance` uses six of these lemmas, and
`NavierStokes.Unforced.CertCell.AssemblyFlipAverage` the one on rotated test fields.

## Motivation

To show that the defect of an extended certificate has the symmetries of the profile, the proof
pairs it with a test field and moves the symmetry to the test field. This module provides what
that step needs: shifted and rotated test fields are test fields, and the embedding of test
fields into the space of right sides commutes with shifts and rotations. It serves the fixed
point argument that leads from an extended certificate to a weak profile (question `unforced`);
the chains certificate and cell reach it.

## The idea

A divergence-free space-time test field `φ` stays one after a time shift, and after the
rotation `(σ, y) ↦ R⁻¹ φ(σ, R y)`, because the divergence is a trace and a trace does not
change under conjugation by an isometry. On `HH`, the square integrable maps from the circle of
times to `HBar`, the shift by `a` is an isometry whose inverse is the shift by `-a`, so the two
are adjoint; the rotation `rotHH R` is adjoint to `rotHH R⁻¹`. The map `physToHH`, which takes
the solenoidal part at each time, commutes with shifts of periodic fields and with rotations.
Hence `testInHH` sends a shifted or rotated test field to the shifted or rotated element.

## Main results

* **general lemma** `Breakdown.Cert.Internal.ExtendedInvarianceTest.isSpaceTimeTestField_shift`,
  `Breakdown.Cert.Internal.ExtendedInvarianceTest.isSpaceTimeTestField_rot`: if `φ` is a
  divergence-free space-time test field, so are `(σ, y) ↦ φ(σ + b, y)` and
  `(σ, y) ↦ R⁻¹ φ(σ, R y)`.
* **general lemma** `Breakdown.Cert.Internal.ExtendedInvarianceTest.shiftLp_testInHH`: the shift by
  `b` of `testInHH φ` is `testInHH` of `(σ, y) ↦ φ(σ + b, y)`.
* **general lemma** `Breakdown.Cert.Internal.ExtendedInvarianceTest.rotHH_testInHH`: `rotHH R⁻¹` of
  `testInHH φ` is `testInHH` of `(σ, y) ↦ R⁻¹ φ(σ, R y)`. Hypothesis: the identity
  `⟨solProj F, x⟩ = ⟨F, toPhysH x⟩`.
* **general lemma** `Breakdown.Cert.Internal.ExtendedInvarianceTest.inner_shiftLp`,
  `Breakdown.Cert.Internal.ExtendedInvarianceTest.inner_rotHH`: in `HH`,
  `⟨shiftLp a f, g⟩ = ⟨f, shiftLp (-a) g⟩` and `⟨rotHH R f, g⟩ = ⟨f, rotHH R⁻¹ g⟩`.
* **general lemma** `Breakdown.Cert.Internal.ExtendedInvarianceTest.physToHH_comp_add`,
  `Breakdown.Cert.Internal.ExtendedInvarianceTest.physToHH_comp_pushForward`: `physToHH`
  commutes with the time shift of a periodic field, and with the rotation of a field (under the
  same hypothesis on `solProj`).

The other seven public declarations are the corresponding facts for `circleLpOrZero`,
`periodize` and `rotX`, a coordinate identity for an isometry, and the fact that the shifts by
`a` and `-a` are inverse to each other.

## Relations

The module uses `Breakdown.Cert.Internal.ExtendedInvarianceTrace.bilin_trace_rot` of
`NavierStokes.Unforced.Cert.ExtendedInvarianceTrace` for the divergence of a rotated test field,
and `NavierStokes.Unforced.Cert.TestPairing`. `NavierStokes.Unforced.Cert.ExtendedInvariance`
uses six of the lemmas in the proof that the defect is symmetric, and
`NavierStokes.Unforced.CertCell.AssemblyFlipAverage` uses the lemma on rotated test fields.

## What stays open

Nothing: the lemmas are proved as stated. The identity for `solProj` that two of them assume is
one clause of `Breakdown.Cert.ProjectionHolds`, proved in
`NavierStokes.Unforced.Cert.ProjectionSpec`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.ExtendedInvarianceTest

open Internal.Invariance Internal.ExtendedInvarianceTrace

theorem isSpaceTimeTestField_shift {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) (b : ℝ) :
    IsSpaceTimeTestField (fun σ y => φ (σ + b) y) := by
  obtain ⟨hs, hc, hdiv⟩ := hφ
  refine ⟨hs.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd), ?_,
    fun s y => hdiv (s + b) y⟩
  exact hc.comp_homeomorph ((Homeomorph.addRight b).prodCongr (Homeomorph.refl Space))

theorem coord_symm_eq (R : Space ≃ₗᵢ[ℝ] Space) (w : Space) (i : Fin 3) :
    (R.symm w) i = inner ℝ (R (unitVector i)) w := by
  have e1 : (R.symm w) i = inner ℝ (unitVector i) (R.symm w) := by
    simp [unitVector, EuclideanSpace.inner_single_left]
  rw [e1, ← R.inner_map_map (unitVector i) (R.symm w), LinearIsometryEquiv.apply_symm_apply]

theorem isSpaceTimeTestField_rot {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ)
    (R : Space ≃ₗᵢ[ℝ] Space) : IsSpaceTimeTestField (fun σ y => R.symm (φ σ (R y))) := by
  obtain ⟨hs, hc, hdiv⟩ := hφ
  refine ⟨R.symm.contDiff.comp (hs.comp (contDiff_fst.prodMk (R.contDiff.comp contDiff_snd))), ?_,
    fun s y => ?_⟩
  · have h1 := hc.comp_homeomorph ((Homeomorph.refl ℝ).prodCongr R.toHomeomorph)
    exact h1.comp_left (g := R.symm) (map_zero _)
  · have hd : Differentiable ℝ (φ s) :=
      (hs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have e : (fun y => R.symm (φ s (R y))) = pushForward R.symm (φ s) := by
      funext y
      simp [pushForward]
    show divergenceAt (fun y => R.symm (φ s (R y))) y = 0
    rw [e]
    simp only [divergenceAt]
    simp only [fderiv_pushForward_apply R.symm hd, LinearIsometryEquiv.symm_symm, coord_symm_eq]
    let B : Space →L[ℝ] Space →L[ℝ] ℝ :=
      (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ).bilinearComp (ContinuousLinearMap.id ℝ Space)
        (fderiv ℝ (φ s) (R y))
    have hB : ∀ x x', B x x' = inner ℝ x (fderiv ℝ (φ s) (R y) x') := fun x x' => by
      simp [B]
    have h := bilin_trace_rot B R
    simp only [hB] at h
    rw [h]
    have h2 := hdiv s (R y)
    simp only [divergenceAt] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [unitVector, EuclideanSpace.inner_single_left]

theorem circleLpOrZero_comp_add (u : UnitAddCircle → HBar) (b : ℝ) :
    circleLpOrZero (fun t => u (t + (b : UnitAddCircle))) =
      (shiftLp b : HH →L[ℝ] HH) (circleLpOrZero u) := by
  have hmp := measurePreserving_add_right (volume : Measure UnitAddCircle) (b : UnitAddCircle)
  by_cases hm : MemLp u 2 volume
  · have hm' : MemLp (fun t => u (t + (b : UnitAddCircle))) 2 volume := hm.comp_measurePreserving hmp
    have e0 : circleLpOrZero u = hm.toLp u := dite_eq_left hm
    have e1 : circleLpOrZero (fun t => u (t + (b : UnitAddCircle))) = hm'.toLp _ := dite_eq_left hm'
    have k0 : ((circleLpOrZero u : HH) : UnitAddCircle → HBar) =ᵐ[volume] u :=
      (EventuallyEq.of_eq (congrArg (fun w : HH => (w : UnitAddCircle → HBar)) e0)).trans hm.coeFn_toLp
    have k1 : ((circleLpOrZero (fun t => u (t + (b : UnitAddCircle))) : HH) : UnitAddCircle → HBar) =ᵐ[volume]
        fun t => u (t + (b : UnitAddCircle)) :=
      (EventuallyEq.of_eq (congrArg (fun w : HH => (w : UnitAddCircle → HBar)) e1)).trans hm'.coeFn_toLp
    refine Lp.ext ?_
    filter_upwards [k1, shift_coe b (circleLpOrZero u), ae_unitAddCircle_add_coe b k0] with t h1 h2 h3
    exact h1.trans (h3.symm.trans h2.symm)
  · have hm' : ¬ MemLp (fun t => u (t + (b : UnitAddCircle))) 2 volume := fun h => hm (by
      have h' := h.comp_measurePreserving
        (measurePreserving_add_right (volume : Measure UnitAddCircle) ((-b : ℝ) : UnitAddCircle))
      have e : ((fun t => u (t + (b : UnitAddCircle))) ∘ fun t => t + ((-b : ℝ) : UnitAddCircle)) = u := by
        funext t
        simp [add_assoc]
      rwa [e] at h')
    have e0 : circleLpOrZero u = 0 := dite_eq_right hm
    have e1 : circleLpOrZero (fun t => u (t + (b : UnitAddCircle))) = 0 := dite_eq_right hm'
    calc circleLpOrZero (fun t => u (t + (b : UnitAddCircle))) = (0 : HH) := e1
      _ = (shiftLp b : HH →L[ℝ] HH) 0 := (map_zero _).symm
      _ = (shiftLp b : HH →L[ℝ] HH) (circleLpOrZero u) := congrArg _ e0.symm

theorem physToHH_comp_add {F : ℝ → Space → Space} (hF : IsTimePeriodic F) (b : ℝ) :
    physToHH (fun σ => F (σ + b)) = (shiftLp b : HH →L[ℝ] HH) (physToHH F) := by
  unfold physToHH
  rw [← circleLpOrZero_comp_add]
  congr 1
  funext t
  simp only [onCircle]
  rw [periodic_shift hF t b]

theorem periodize_comp_add (φ : ℝ → Space → Space) (b : ℝ) :
    periodize (fun σ y => φ (σ + b) y) = fun σ => periodize φ (σ + b) := by
  funext σ y
  simp only [periodize]
  refine tsum_congr fun n => ?_
  rw [add_right_comm]

/-- The shift by `b` of `testInHH φ` is `testInHH` of `(σ, y) ↦ φ(σ + b, y)`. -/
theorem shiftLp_testInHH (φ : ℝ → Space → Space) (b : ℝ) :
    (shiftLp b : HH →L[ℝ] HH) (testInHH φ) = testInHH (fun σ y => φ (σ + b) y) := by
  exact (physToHH_comp_add Internal.TestPairing.periodize_periodic b).symm.trans
    (congrArg physToHH (periodize_comp_add φ b).symm)

theorem inner_shiftLp (a : ℝ) (f g : HH) :
    inner ℝ ((shiftLp a : HH →L[ℝ] HH) f) g = inner ℝ f ((shiftLp (-a) : HH →L[ℝ] HH) g) := by
  conv_lhs => rw [← shift_neg_shift a g]
  exact (Lp.compMeasurePreservingₗᵢ ℝ (fun t : UnitAddCircle => t + (a : UnitAddCircle))
    (measurePreserving_add_right volume (a : UnitAddCircle))).inner_map_map f _

theorem inner_rotX (R : Space ≃ₗᵢ[ℝ] Space) (v w : HBar) :
    inner ℝ (rotX R v) w = inner ℝ v (rotX R.symm w) :=
  calc inner ℝ (rotX R v) w = inner ℝ (rotX R v) (rotX R (rotX R.symm w)) := by rw [rotX_rotX_symm]
    _ = inner ℝ v (rotX R.symm w) := (rotX R).inner_map_map _ _

theorem inner_rotHH (R : Space ≃ₗᵢ[ℝ] Space) (f g : HH) :
    inner ℝ (rotHH R f) g = inner ℝ f (rotHH R.symm g) := by
  refine (L2.inner_def (rotHH R f) g).trans ((integral_congr_ae ?_).trans
    (L2.inner_def f (rotHH R.symm g)).symm)
  filter_upwards [rot_coe R f, rot_coe R.symm g] with t h1 h2
  exact (congrArg (fun v => inner ℝ v ((g : UnitAddCircle → HBar) t)) h1).trans
    ((inner_rotX R _ _).trans (congrArg (fun v => inner ℝ ((f : UnitAddCircle → HBar) t) v) h2.symm))

theorem circleLpOrZero_comp_rot (R : Space ≃ₗᵢ[ℝ] Space) (u : UnitAddCircle → HBar) :
    circleLpOrZero (fun t => rotX R (u t)) = rotHH R (circleLpOrZero u) := by
  by_cases hm : MemLp u 2 volume
  · have hm' : MemLp (fun t => rotX R (u t)) 2 volume :=
      ((rotX R).toContinuousLinearEquiv : Freq.X →L[ℝ] Freq.X).comp_memLp' hm
    have e0 : circleLpOrZero u = hm.toLp u := dite_eq_left hm
    have e1 : circleLpOrZero (fun t => rotX R (u t)) = hm'.toLp _ := dite_eq_left hm'
    have k0 : ((circleLpOrZero u : HH) : UnitAddCircle → HBar) =ᵐ[volume] u :=
      (EventuallyEq.of_eq (congrArg (fun w : HH => (w : UnitAddCircle → HBar)) e0)).trans hm.coeFn_toLp
    have k1 : ((circleLpOrZero (fun t => rotX R (u t)) : HH) : UnitAddCircle → HBar) =ᵐ[volume]
        fun t => rotX R (u t) :=
      (EventuallyEq.of_eq (congrArg (fun w : HH => (w : UnitAddCircle → HBar)) e1)).trans hm'.coeFn_toLp
    refine Lp.ext ?_
    filter_upwards [k1, rot_coe R (circleLpOrZero u), k0] with t h1 h2 h3
    exact h1.trans ((congrArg (rotX R) h3.symm).trans h2.symm)
  · have hm' : ¬ MemLp (fun t => rotX R (u t)) 2 volume := fun h => hm (by
      have h' := ((rotX R.symm).toContinuousLinearEquiv : Freq.X →L[ℝ] Freq.X).comp_memLp' h
      have e : (((rotX R.symm).toContinuousLinearEquiv : Freq.X →L[ℝ] Freq.X) ∘
          fun t => rotX R (u t)) = u := by
        funext t
        have := rotX_rotX_symm R.symm (u t)
        simpa using this
      rwa [e] at h')
    have e0 : circleLpOrZero u = 0 := dite_eq_right hm
    have e1 : circleLpOrZero (fun t => rotX R (u t)) = 0 := dite_eq_right hm'
    calc circleLpOrZero (fun t => rotX R (u t)) = (0 : HH) := e1
      _ = rotHH R 0 := (map_zero _).symm
      _ = rotHH R (circleLpOrZero u) := congrArg _ e0.symm

theorem physToHH_comp_pushForward (hP : ∀ F (x : HBar), inner ℝ (solProj F) x = inner ℝ F (toPhysH x))
    (R : Space ≃ₗᵢ[ℝ] Space) (F : ℝ → Space → Space) :
    physToHH (fun σ => pushForward R (F σ)) = rotHH R (physToHH F) := by
  unfold physToHH
  rw [← circleLpOrZero_comp_rot]
  congr 1
  funext t
  simp only [onCircle]
  exact solField_pushForward hP R _

theorem periodize_rot (R : Space ≃ₗᵢ[ℝ] Space) (φ : ℝ → Space → Space) :
    periodize (fun σ y => R.symm (φ σ (R y))) = fun σ => pushForward R.symm (periodize φ σ) := by
  funext σ y
  simp only [periodize, pushForward, LinearIsometryEquiv.symm_symm]
  exact (R.symm.toContinuousLinearEquiv.map_tsum (f := fun n : ℤ => φ (σ + n) (R y))).symm

/-- If `⟨solProj F, x⟩ = ⟨F, toPhysH x⟩` for all `F` and `x`, then `rotHH R⁻¹` of `testInHH φ` is
`testInHH` of `(σ, y) ↦ R⁻¹ φ(σ, R y)`. -/
theorem rotHH_testInHH (hP : ∀ F (x : HBar), inner ℝ (solProj F) x = inner ℝ F (toPhysH x))
    (R : Space ≃ₗᵢ[ℝ] Space) (φ : ℝ → Space → Space) :
    rotHH R.symm (testInHH φ) = testInHH (fun σ y => R.symm (φ σ (R y))) := by
  exact (physToHH_comp_pushForward hP R.symm (periodize φ)).symm.trans
    (congrArg physToHH (periodize_rot R φ).symm)

end Internal.ExtendedInvarianceTest

end Breakdown.Cert
