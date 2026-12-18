/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.H1.OperatorProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import PDE.Analysis.Evolution.ODE.Linear.Fundamental.Interval

/-!
# The forced initial value problem from a homogeneous evolution

Starting from a homogeneous fundamental evolution, the forced path is a Bochner integral. It
satisfies the differential equation and the initial trace, it is unique, and it obeys weighted
bounds.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LinearDuhamel

open Set MeasureTheory ContinuousLinearMap Euler.VolterraConvolution
open PDE.Analysis.Evolution (fundamentalSolutionIcc)
open scoped Topology Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T) (B : C(Icc (0 : ℝ) T, E →L[ℝ] E))

/-- A fundamental solution `Φ` of `Φ' = B Φ` on `[0,T]`, together with its pointwise inverse. -/
structure Evolution where
  /-- The fundamental solution `t ↦ Φ(t)` of `Φ' = B Φ`. -/
  forward : C(Icc (0 : ℝ) T, E →L[ℝ] E)
  /-- The pointwise inverse `t ↦ Φ(t)⁻¹`. -/
  backward : C(Icc (0 : ℝ) T, E →L[ℝ] E)
  /-- `Φ(t) Φ(t)⁻¹ = 1`. -/
  forward_backward : ∀ t, (forward t).comp (backward t) = ContinuousLinearMap.id ℝ E
  /-- `Φ(t)⁻¹ Φ(t) = 1`. -/
  backward_forward : ∀ t, (backward t).comp (forward t) = ContinuousLinearMap.id ℝ E
  /-- `Φ` solves `Φ' = B Φ` within `[0,T]`. -/
  derivative : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT forward) ((B t).comp (forward t)) (Icc (0 : ℝ) T) t

namespace Evolution

variable {T hT B} (U : Evolution T hT B)

/-- The algebraic unit represented by the homogeneous fundamental map. -/
def unit (t : Icc (0 : ℝ) T) : (E →L[ℝ] E)ˣ where
  val := U.forward t
  inv := U.backward t
  val_inv := U.forward_backward t
  inv_val := U.backward_forward t

omit [CompleteSpace E] in
/-- The supplied inverse is the ring inverse. -/
private theorem backward_eq_inverse (t : Icc (0 : ℝ) T) :
    U.backward t = Ring.inverse (U.forward t) :=
  (Ring.inverse_unit (U.unit t)).symm

/-- The inverse fundamental map's derivative follows from the inverse theorem. -/
theorem backward_derivative (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT U.backward)
      (-((U.backward t).comp (B t))) (Icc (0 : ℝ) T) t := by
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) (U.unit t)
  change HasFDerivAt Ring.inverse
    (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) (U.backward t) (U.backward t))
        (U.forward t) at hi
  have hf := U.derivative t
  have hv : extendPath T hT U.forward t = U.forward t := by
    simp only [extendPath, projIcc_of_mem hT t.property]
  rw [← hv] at hi
  have hc := hi.comp_hasDerivWithinAt (t : ℝ) hf
  have hc' : HasDerivWithinAt (fun s ↦ Ring.inverse (extendPath T hT U.forward s))
      (-((U.backward t).comp (B t))) (Icc (0 : ℝ) T) t := by
    convert hc using 1 <;> try rfl
    simp only [neg_apply, mulLeftRight_apply, mul_def, comp_assoc,
      U.forward_backward t, comp_id]
  apply hc'.congr_of_mem _ t.property
  intro s hs
  simp only [extendPath, projIcc_of_mem hT hs]
  exact U.backward_eq_inverse ⟨s, hs⟩

/-- The two-time homogeneous propagator. -/
@[expose] def propagator (t s : Icc (0 : ℝ) T) : E →L[ℝ] E :=
  (U.forward t).comp (U.backward s)

/-- The forcing pulled back by the inverse homogeneous evolution. -/
@[expose] def transformedForcing (f : C(Icc (0 : ℝ) T, E)) : ℝ → E :=
  fun s ↦ extendPath T hT U.backward s (extendPath T hT f s)

omit [CompleteSpace E] in
/-- The pulled-back forcing is continuous. -/
private theorem transformedForcing_continuous (f : C(Icc (0 : ℝ) T, E)) :
    Continuous (U.transformedForcing f) :=
  (extendPath_continuous T hT U.backward).clm_apply (extendPath_continuous T hT f)

/-- Duhamel's formula, as an interval integral. -/
@[expose] def solutionReal (f : C(Icc (0 : ℝ) T, E)) (a₀ : E) : ℝ → E :=
  fun t ↦ extendPath T hT U.forward t
    (U.backward ⟨0, le_rfl, hT⟩ a₀ + ∫ s in (0 : ℝ)..t, U.transformedForcing f s)

/-- The constructed forced path is continuous. -/
private theorem solutionReal_continuous (f : C(Icc (0 : ℝ) T, E)) (a₀ : E) :
    Continuous (U.solutionReal f a₀) := by
  exact (extendPath_continuous T hT U.forward).clm_apply
    (continuous_const.add (intervalIntegral.differentiable_integral_of_continuous
      (U.transformedForcing_continuous f)).continuous)

/-- The continuous forced solution on the time interval. -/
@[expose] def solution (f : C(Icc (0 : ℝ) T, E)) (a₀ : E) : C(Icc (0 : ℝ) T, E) :=
  ⟨fun t ↦ U.solutionReal f a₀ t, by
    exact (U.solutionReal_continuous f a₀).comp continuous_subtypeVal⟩

/-- Duhamel's formula attains the prescribed initial data. -/
@[simp] theorem solution_initial (f : C(Icc (0 : ℝ) T, E)) (a₀ : E) :
    U.solution f a₀ ⟨0, le_rfl, hT⟩ = a₀ := by
  change extendPath T hT U.forward 0
    (U.backward ⟨0, le_rfl, hT⟩ a₀ + ∫ s in (0 : ℝ)..0, U.transformedForcing f s) = a₀
  simp only [intervalIntegral.integral_same, add_zero, extendPath,
    projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩)]
  exact congrArg (fun A : E →L[ℝ] E ↦ A a₀) (U.forward_backward ⟨0, le_rfl, hT⟩)

/-- The constructed path solves the inhomogeneous differential equation. -/
theorem solution_derivative (f : C(Icc (0 : ℝ) T, E)) (a₀ : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (U.solutionReal f a₀)
      (B t (U.solution f a₀ t) + f t) (Icc (0 : ℝ) T) t := by
  have hcont := U.transformedForcing_continuous f
  have hi := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ))
    (hcont.intervalIntegrable (0 : ℝ) (t : ℝ))
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hv := hi.const_add (U.backward ⟨0, le_rfl, hT⟩ a₀)
  have hd := (U.derivative t).clm_apply hv.hasDerivWithinAt
  convert hd using 1
  · rfl
  change B t (U.solution f a₀ t) + f t =
    B t (U.forward t (U.backward ⟨0, le_rfl, hT⟩ a₀ +
      ∫ s in (0 : ℝ)..(t : ℝ), U.transformedForcing f s)) +
    extendPath T hT U.forward t (U.transformedForcing f t)
  simp only [solution, ContinuousMap.coe_mk, solutionReal, transformedForcing, extendPath,
    projIcc_of_mem hT t.property]
  exact congrArg (fun z ↦ B t (U.forward t (U.backward ⟨0, le_rfl, hT⟩ a₀ +
      ∫ s in (0 : ℝ)..(t : ℝ), extendPath T hT U.backward s (extendPath T hT f s))) + z)
    (congrArg (fun A : E →L[ℝ] E ↦ A (f t)) (U.forward_backward t)).symm

/-- The same solution has the two-time Duhamel formula. -/
private theorem solution_duhamel (f : C(Icc (0 : ℝ) T, E)) (a₀ : E) (t : Icc (0 : ℝ) T) :
    U.solution f a₀ t = U.propagator t ⟨0, le_rfl, hT⟩ a₀ +
      ∫ s in (0 : ℝ)..(t : ℝ), U.forward t (U.transformedForcing f s) := by
  change extendPath T hT U.forward t
    (U.backward ⟨0, le_rfl, hT⟩ a₀ + ∫ s in (0 : ℝ)..(t : ℝ), U.transformedForcing f s) = _
  rw [show extendPath T hT U.forward t = U.forward t by
    simp only [extendPath, projIcc_of_mem hT t.property], map_add]
  rw [(U.forward t).intervalIntegral_comp_comm
    ((U.transformedForcing_continuous f).intervalIntegrable 0 t)]
  rfl

/-- Any differentiable path with the same forcing and initial data equals the
integral construction. This is LeanPDE's uniqueness on a closed interval. -/
theorem solution_unique (f : C(Icc (0 : ℝ) T, E)) (a₀ : E) (a : ℝ → E)
    (ha : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt a (B t (a t) + f t) (Icc (0 : ℝ) T) t)
    (h₀ : a 0 = a₀) (t : Icc (0 : ℝ) T) : a t = U.solution f a₀ t := by
  have hd (v : ℝ → E) (hv : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt v (B t (v t) + f t) (Icc (0 : ℝ) T) t) (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivWithinAt v (extendPath T hT B s (v s) + extendPath T hT f s) (Icc 0 T) s := by
    simpa only [extendPath, projIcc_of_mem hT (Ioo_subset_Icc_self hs)] using
      hv ⟨s, Ioo_subset_Icc_self hs⟩
  exact (fundamentalSolutionIcc (extendPath_continuous T hT B).continuousOn
    ⟨0, le_rfl, hT⟩).eqOn_of_hasDerivWithinAt (fun s hs ↦ (ha ⟨s, hs⟩).continuousWithinAt)
    (fun s hs ↦ (U.solution_derivative f a₀ ⟨s, hs⟩).continuousWithinAt)
    (extendPath_continuous T hT f).continuousOn (hd a ha) (hd _ (U.solution_derivative f a₀))
    (h₀.trans (U.solution_initial f a₀).symm) t.property

/-- A relative homogeneous propagator bound yields the forced bound with the
same profile. No exponential in the coefficient norm is introduced. -/
theorem solution_profile_bound (f : C(Icc (0 : ℝ) T, E)) (a₀ : E)
    (g : Icc (0 : ℝ) T → ℝ) (hg : ∀ t, 0 < g t)
    (hg₀ : g ⟨0, le_rfl, hT⟩ = 1) (C D : ℝ) (hC : 0 ≤ C)
    (hU : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ‖U.propagator t s‖ ≤ C * g t / g s)
    (hf : ∀ s, ‖f s‖ ≤ D * g s) (t : Icc (0 : ℝ) T) :
    ‖U.solution f a₀ t‖ ≤ C * g t * (‖a₀‖ + (t : ℝ) * D) := by
  have hinit : ‖U.propagator t ⟨0, le_rfl, hT⟩ a₀‖ ≤ C * g t * ‖a₀‖ := by
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [hg₀, div_one] using hU t ⟨0, le_rfl, hT⟩ t.property.1) (norm_nonneg a₀))
  have hint : ‖∫ s in (0 : ℝ)..(t : ℝ), U.forward t (U.transformedForcing f s)‖ ≤
      C * g t * D * (t : ℝ) := by
    have hpoint : ∀ s ∈ Ι (0 : ℝ) (t : ℝ),
        ‖U.forward t (U.transformedForcing f s)‖ ≤ C * g t * D := by
      intro s hs
      rw [uIoc_of_le t.property.1] at hs
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.property.2⟩
      simp only [transformedForcing, extendPath, projIcc_of_mem hT hsT]
      change ‖U.propagator t ⟨s, hsT⟩ (f ⟨s, hsT⟩)‖ ≤ _
      calc
        _ ≤ ‖U.propagator t ⟨s, hsT⟩‖ * ‖f ⟨s, hsT⟩‖ := le_opNorm _ _
        _ ≤ (C * g t / g ⟨s, hsT⟩) * (D * g ⟨s, hsT⟩) :=
          mul_le_mul (hU t ⟨s, hsT⟩ hs.2) (hf ⟨s, hsT⟩) (norm_nonneg _)
            (div_nonneg (mul_nonneg hC (hg t).le) (hg ⟨s, hsT⟩).le)
        _ = C * g t * D := by field_simp [(hg ⟨s, hsT⟩).ne']
    simpa only [sub_zero, abs_of_nonneg t.property.1] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  rw [U.solution_duhamel]
  exact (norm_add_le _ _).trans ((add_le_add hinit hint).trans_eq (by ring))

end Evolution

end Euler.LinearDuhamel
