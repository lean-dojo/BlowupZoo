/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.GradientIntegrability
public import NavierStokes.Nonuniqueness.Profile.HessianWeakDerivatives
public import PDE.Spaces.Sobolev.GraphSpace.Representatives.FirstOrder
public import PDE.Spaces.Sobolev.Calculus.Divergence.FirstOrder
public import PDE.Spaces.Sobolev.Calculus.Differentiation.SecondDerivatives
public import PDE.FDeriv.Operators
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Whole-space Sobolev realizations of reconstructed spectral fields

The reconstructed fields are locally Lipschitz through the origin and smooth away from it. For
such a field with finite energy and finite gradient energy the ordinary partial derivatives are
global weak derivatives, so its components are whole-space H¹ functions with these
representatives; if the classical divergence vanishes off the origin, the weak divergence
vanishes. These statements concern an arbitrary field; they are applied to the finite-rank fields
and to the difference of the candidate and its reference field.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal Sobolev

/-- A locally Lipschitz field, differentiable off the origin, with finite energy and finite
gradient energy has whole-space H¹ components whose base and first derivative representatives
are its components and their ordinary partial derivatives. -/
theorem exists_wholeSpace_H1_of_locallyLipschitz {U : ℝ^3 → ℝ^3} (hlip : LocallyLipschitz U)
    (hdiff : ∀ {x : ℝ^3}, x ≠ 0 → DifferentiableAt ℝ U x) (hU : MemLp U 2 volume)
    (hD : MemLp (fderiv ℝ U) 2 volume) :
    ∃ V : Fin 3 → H¹(ℝ^3),
      (∀ i, baseRepresentative (V i) =ᵐ[domainMeasure 3 Set.univ] (fun x ↦ U x i)) ∧
      (∀ i j, (wkpCoordinateCLM (singleDerivIndex 3 j) (V i) : ℝ^3 → ℝ)
        =ᵐ[domainMeasure 3 Set.univ] PDE.partialDeriv j (fun x ↦ U x i)) := by
  have hexists (i : Fin 3) : ∃ V : H¹(ℝ^3),
      baseRepresentative V =ᵐ[domainMeasure 3 Set.univ] (fun x ↦ U x i) ∧
      (wkpGradientCLM V : ℝ^3 → ℝ^3) =ᵐ[domainMeasure 3 Set.univ]
        gradient (fun x ↦ U x i) := by
    apply exists_of_weakGradient
    · simpa only [domainMeasure, Measure.restrict_univ, EuclideanSpace.coe_proj,
        Function.comp_def] using hU.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    · apply memLp_piLp_iff.mpr
      intro j
      simpa only [gradient_apply_eq_partialDeriv, domainMeasure, Measure.restrict_univ] using
        memLp_partialDeriv_component_of_memLp_fderiv hdiff hD i j
    · intro j
      simpa only [gradient_apply_eq_partialDeriv] using
        hasWeakDerivativeOn_component_of_locallyLipschitz hlip i j
  choose V hbase hgradient using hexists
  refine ⟨V, hbase, fun i j ↦ ?_⟩
  filter_upwards [wkpGradientCLM_apply_ae (V i), hgradient i] with x hx hy
  calc
    _ = wkpGradientCLM (V i) x j := (hx j).symm
    _ = gradient (fun y ↦ U y i) x j := congrArg (fun z : ℝ^3 ↦ z j) hy
    _ = _ := gradient_apply_eq_partialDeriv _ _ _

/-- If moreover the classical divergence vanishes off the origin, the whole-space H¹
components have zero weak divergence. -/
theorem exists_solenoidal_wholeSpace_H1_of_locallyLipschitz {U : ℝ^3 → ℝ^3}
    (hlip : LocallyLipschitz U) (hdiff : ∀ {x : ℝ^3}, x ≠ 0 → DifferentiableAt ℝ U x)
    (hdiv : ∀ {x : ℝ^3}, x ≠ 0 → PDE.divergence U x = 0) (hU : MemLp U 2 volume)
    (hD : MemLp (fderiv ℝ U) 2 volume) :
    ∃ V : Fin 3 → H¹(ℝ^3),
      (∀ i, baseRepresentative (V i) =ᵐ[domainMeasure 3 Set.univ] (fun x ↦ U x i)) ∧
      (∀ i j, (wkpCoordinateCLM (singleDerivIndex 3 j) (V i) : ℝ^3 → ℝ)
        =ᵐ[domainMeasure 3 Set.univ] PDE.partialDeriv j (fun x ↦ U x i)) ∧
      negativeDivergence V = 0 := by
  obtain ⟨V, hbase, hderiv⟩ := exists_wholeSpace_H1_of_locallyLipschitz hlip hdiff hU hD
  refine ⟨V, hbase, hderiv, ?_⟩
  have hzero : ((0 : DerivLp 3 2 Set.univ) : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 Set.univ] 0 :=
    Lp.coeFn_zero ℝ 2 (domainMeasure 3 Set.univ)
  apply Lp.ext
  filter_upwards [negativeDivergence_ae V, ae_all_iff.mpr (fun i ↦ hderiv i i),
    ae_restrict_of_ae (volume.ae_ne (0 : ℝ^3)), hzero] with x hneg hcoord hx hz
  rw [hneg]
  simp only [hcoord]
  change -PDE.divergence U x = (0 : DerivLp 3 2 Set.univ) x
  rw [hdiv hx, hz]
  exact neg_zero

end NavierStokes.SpectralProfile
