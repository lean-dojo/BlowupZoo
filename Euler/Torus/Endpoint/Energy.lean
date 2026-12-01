/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointEnergy.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Ring

/-!
# The energy identity of the endpoint problem at one label (equation (4.7))

In the displacement `ξ = F z`, where `F' = M F`, the label form `∫₀ᵀ (K v·v + Ω v·z)` with
`K = Fᵀ F` and `Ω = Fᵀ (Mᵀ - M) F` becomes `∫₀ᵀ (‖ξ'‖² - ⟨H ξ, ξ⟩)` with `H = -(M' + M²)`.
`TorusEuler.integral_endpointLabelEnergy_eq` proves this identity for `T ≥ 0` and a path `z` with a
continuous derivative `v` and `z(0) = z(T) = 0`, with `M'` continuous.
`Euler.Torus.Endpoint.Coercivity` combines it with a Poincaré inequality, and eleven modules use
`TorusEuler.endpointHessian`, the operator `H`.

## Motivation

The inverse of Section 4 of the paper needs a lower bound for the label form
`∫₀ᵀ (K z_t·z_t + Ω z_t·z) dt`, where `K = (D_a X)ᵀ D_a X` and `Ω = (D_a X)ᵀ (Mᵀ - M) D_a X` are
the coefficients (4.1) of a flow `X` with velocity gradient `M = (∇u) ∘ X`. In which variable
does this form become transparent? In the displacement `ξ = D_a X z`: there it equals
`∫₀ᵀ (|ξ_t|² - H^# ξ·ξ) dt` with `H^# = -(M_t + M²)`, the second variation with fixed endpoints.
This module proves that identity, (4.7) of the paper, at one label and for paths with a
continuous derivative. It is the first half of the proof of Lemma 4.1, which gives the
coercivity for Theorem 4.2.

## The idea

Write `F` for `D_a X` at the label, so that `F' = M F`. By the product rule
`ξ_t = M ξ + F z_t`, which is (4.4). Substituting `F z_t = ξ_t - M ξ` and `F z = ξ` in the two
terms of the form and collecting gives, at each time,
`K z_t·z_t + Ω z_t·z = |ξ_t|² - H^# ξ·ξ - ∂ₜ(ξ·M ξ)`. The last term is a total derivative. Its
integral over `[0, T]` is `ξ·M ξ` at `T` minus the same at `0`, and both vanish because
`z(0) = z(T) = 0`. No symmetry of `M` or of `H^#` is used.

## Main results

* **definition** `TorusEuler.endpointHessian`: the operator `H^# = -(M_t + M²)` of (4.1), for two
  bounded operators `M` and `M_t` on a real Hilbert space.
* **definition** `TorusEuler.endpointLabelEnergy`: the integrand `K v·v + Ω v·z` of the label
  form, written with `F`, `M`, a displacement `z` and a velocity `v`.
* **definition** `TorusEuler.endpointDisplacementDerivative`: the vector `M F z + F v`, which is
  `ξ_t` for `ξ = F z` when `F' = M F` and `z' = v`.
* **lemma** `TorusEuler.hasDerivWithinAt_endpointDisplacement`: the product rule (4.4): if
  `F' = M F` and `z' = v` at a time `t` within a set, then `F z` has the derivative
  `M F z + F v` there.
* **lemma** `TorusEuler.endpointLabelEnergy_eq`: for all operators `F`, `M`, `M_t` and vectors
  `z`, `v`, the integrand equals `‖ξ_t‖² - ⟨H^# ξ, ξ⟩` minus the boundary term
  `⟨ξ, M_t ξ + M ξ_t⟩ + ⟨ξ_t, M ξ⟩`.
* **lemma** `TorusEuler.integral_endpointLabelEnergy_eq`: the identity (4.7). Let `T ≥ 0`, let
  `F' = M F` and `M' = M_t` on `[0, T]` with `M_t` continuous, and let `z` have a continuous
  derivative `v` with `z(0) = z(T) = 0`. Then
  `∫₀ᵀ (K v·v + Ω v·z) dt = ∫₀ᵀ (‖ξ_t‖² - ⟨H^# ξ, ξ⟩) dt`.

## Relations

The module uses only Mathlib. `Euler.Torus.Endpoint.Coercivity` combines
`integral_endpointLabelEnergy_eq` with the Poincaré inequality to obtain the estimate (4.8).
`Euler.Torus.Endpoint.Norm` uses the product rule for (4.6), and
`Euler.Torus.Endpoint.L2Coercivity` extends the form to velocities in `L²`. The operator
`endpointHessian` is the form in which the hypothesis `H^# ≤ Id` is stated in the whole library:
in the identity (4.3) of `Euler.Torus.Endpoint.ResidualGradient`, in the standing hypotheses of a
parent (`Euler.Torus.Hierarchy.ParentGeometry`, `Euler.Torus.Hierarchy.PhysicalSolvers`) and in
the statements of Lemma 4.1 and Theorem 4.2 in the folder `Paper/`. The coefficients `K` and `Ω`
as operators are `TorusEuler.kineticForm` and `TorusEuler.vorticityForm` in
`Euler.Torus.Endpoint.Kinetic`.

## What stays open

The identity is for one label and for paths with a continuous derivative; the passage to
displacements with a square integrable derivative is made in `Euler.Torus.Endpoint.L2Coercivity`.
The relations `F' = M F` and `M' = M_t` are hypotheses on curves of operators; for a flow the
first is the identity `∂ₜ D_a X = M D_a X` of (4.2) and the second defines `M_t`. Nothing is
assumed or proved here about the sign of `H^#`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The operator in (4.1), which can be nonsymmetric for an approximate parent: for two bounded
operators `M` and `Mt` on a real Hilbert space, the operator `-(Mt + M²)`. With `M = (∇u) ∘ X`
along a flow and `Mt` its time derivative this is `H^#`, which by (4.3) is the pressure Hessian
minus the gradient of the residual along the flow. The only structural hypothesis of the endpoint
inverse, `H^# ≤ Id` as quadratic forms, is stated with it throughout the library. -/
def endpointHessian (M Mt : E →L[ℝ] E) : E →L[ℝ] E :=
  -(Mt + M.comp M)

/-- The integrand of the label form of Section 4: `⟪Fᵀ F v, v⟫ + ⟪Fᵀ (Mᵀ - M) F v, z⟫`, which is
`K v·v + Ω v·z` for the coefficients `K = Fᵀ F` and `Ω = Fᵀ (Mᵀ - M) F` of (4.1). Here `F` stands
for the label gradient of the flow, `M` for the velocity gradient along the flow, `z` for the
label displacement and `v` for its time derivative. Coercivity of the endpoint problem is a lower
bound for the time integral of this quantity (`Euler.Torus.Endpoint.Coercivity`). -/
noncomputable def endpointLabelEnergy (F M : E →L[ℝ] E) (z v : E) : ℝ :=
  ⟪F.adjoint (F v), v⟫_ℝ +
    ⟪F.adjoint ((M.adjoint - M) (F v)), z⟫_ℝ

/-- The vector `M (F z) + F v`. When `F' = M F` and `z' = v` it is the time derivative `ξ_t` of
the displacement `ξ = F z`, as in (4.4); see `hasDerivWithinAt_endpointDisplacement`. The energy
identity and the coercivity estimates are written with it. -/
def endpointDisplacementDerivative (F M : E →L[ℝ] E) (z v : E) : E :=
  M (F z) + F v

/-- The quantity `⟪ξ, Mt ξ + M dξ⟫ + ⟪dξ, M ξ⟫`, which is the time derivative of `⟪ξ, M ξ⟫` when
`ξ' = dξ` and `M' = Mt`. It is the total derivative that integrates to zero in (4.7). -/
noncomputable def endpointBoundaryDerivative (M Mt : E →L[ℝ] E) (ξ dξ : E) : ℝ :=
  ⟪ξ, Mt ξ + M dξ⟫_ℝ + ⟪dξ, M ξ⟫_ℝ

omit [CompleteSpace E] in
/-- The product rule in (4.4) for the displacement from label coordinates: if at a time `t`,
within a set `s`, the curve of operators `F` has the derivative `M t ∘ F t` and the path `z` has
the derivative `v t`, then `r ↦ F r (z r)` has the derivative `M (F z) + F v` at `t` within `s`.
In the paper this is `ξ_t = M ξ + D_a X z_t` for `ξ = D_a X z`. The energy identity and the
comparison (4.6) in `Euler.Torus.Endpoint.Norm` start from it. It is the product rule for the
application of an operator to a vector. -/
theorem hasDerivWithinAt_endpointDisplacement
    {F M : ℝ → E →L[ℝ] E} {z v : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hF : HasDerivWithinAt F ((M t).comp (F t)) s t)
    (hz : HasDerivWithinAt z (v t) s t) :
    HasDerivWithinAt (fun r => F r (z r))
      (endpointDisplacementDerivative (F t) (M t) (z t) (v t)) s t := by
  simpa only [endpointDisplacementDerivative, ContinuousLinearMap.comp_apply] using hF.clm_apply hz

/-- The pointwise algebra in §4.2, prior to integrating the boundary derivative: for all bounded
operators `F`, `M`, `Mt` on a real Hilbert space and all vectors `z`, `v`, with `ξ = F z` and
`dξ = M ξ + F v`, the integrand `endpointLabelEnergy F M z v` equals
`‖dξ‖² - ⟪H^# ξ, ξ⟫ - (⟪ξ, Mt ξ + M dξ⟫ + ⟪dξ, M ξ⟫)`, where `H^# = endpointHessian M Mt`. This
is the identity `K z_t·z_t + Ω z_t·z = |ξ_t|² - H^# ξ·ξ - ∂ₜ(ξ·M ξ)` of the paper at one time;
`integral_endpointLabelEnergy_eq` integrates it. The proof expands both sides with the adjoint
and compares. -/
theorem endpointLabelEnergy_eq (F M Mt : E →L[ℝ] E) (z v : E) :
    let ξ := F z
    let dξ := endpointDisplacementDerivative F M z v
    endpointLabelEnergy F M z v =
      ‖dξ‖ ^ 2 - ⟪endpointHessian M Mt ξ, ξ⟫_ℝ - endpointBoundaryDerivative M Mt ξ dξ := by
  simp only [endpointLabelEnergy, endpointHessian, endpointDisplacementDerivative,
    endpointBoundaryDerivative, ContinuousLinearMap.comp_apply, sub_apply, neg_apply, add_apply,
    ContinuousLinearMap.adjoint_inner_left, norm_add_sq_real, inner_add_left, inner_add_right,
    inner_sub_left, inner_neg_left, map_add]
  rw [real_inner_self_eq_norm_sq (F v), real_inner_self_eq_norm_sq (M (F z)),
    real_inner_comm (F z) (Mt (F z)), real_inner_comm (F z) (M (M (F z))),
    real_inner_comm (M (F z)) (F v), real_inner_comm (M (F v)) (F z)]
  ring

/-- Integrated identity (4.7) at one label for paths with continuous derivatives. Let `T ≥ 0`.
Let `F`, `M` be curves of operators on a real Hilbert space with `F' = M F` and `M' = Mt` on
`[0, T]`, `Mt` continuous, and let `z` have the continuous derivative `v` with `z 0 = z T = 0`.
With `ξ = F z` and `dξ = M ξ + F v`, the integral over `[0, T]` of `endpointLabelEnergy`, the
form `K v·v + Ω v·z`, equals the integral of `‖dξ‖² - ⟪H^# ξ, ξ⟫`, where
`H^# = endpointHessian (M t) (Mt t)`. `Euler.Torus.Endpoint.Coercivity` derives the estimate
(4.8) of Lemma 4.1 from it. The proof integrates `endpointLabelEnergy_eq`; the boundary term is
the derivative of `⟪ξ, M ξ⟫`, which vanishes at both ends. -/
theorem integral_endpointLabelEnergy_eq {T : ℝ} {F M Mt : ℝ → E →L[ℝ] E} {z v : ℝ → E}
    (hT : 0 ≤ T)
    (hF : ∀ t ∈ Icc 0 T, HasDerivWithinAt F ((M t).comp (F t)) (Icc 0 T) t)
    (hM : ∀ t ∈ Icc 0 T, HasDerivWithinAt M (Mt t) (Icc 0 T) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (v t) (Icc 0 T) t)
    (hMt : ContinuousOn Mt (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hz0 : z 0 = 0) (hzT : z T = 0) :
    let ξ := fun t => F t (z t)
    let dξ := fun t => endpointDisplacementDerivative (F t) (M t) (z t) (v t)
    (∫ t in (0 : ℝ)..T, endpointLabelEnergy (F t) (M t) (z t) (v t)) =
      ∫ t in (0 : ℝ)..T, ‖dξ t‖ ^ 2 - ⟪endpointHessian (M t) (Mt t) (ξ t), ξ t⟫_ℝ := by
  let ξ := fun t => F t (z t)
  let dξ := fun t => endpointDisplacementDerivative (F t) (M t) (z t) (v t)
  let boundary := fun t => endpointBoundaryDerivative (M t) (Mt t) (ξ t) (dξ t)
  -- continuity on `[0, T]` of the curves, the displacement, its derivative and the two integrands
  have cF : ContinuousOn F (Icc 0 T) := fun t ht => (hF t ht).continuousWithinAt
  have cM : ContinuousOn M (Icc 0 T) := fun t ht => (hM t ht).continuousWithinAt
  have cz : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht).continuousWithinAt
  have cξ : ContinuousOn ξ (Icc 0 T) := cF.clm_apply cz
  have cdξ : ContinuousOn dξ (Icc 0 T) := (cM.clm_apply cξ).add (cF.clm_apply hv)
  have cb : ContinuousOn boundary (Icc 0 T) :=
    (cξ.inner ((hMt.clm_apply cξ).add (cM.clm_apply cdξ))).add (cdξ.inner (cM.clm_apply cξ))
  have cH : ContinuousOn (fun t => endpointHessian (M t) (Mt t)) (Icc 0 T) :=
    (hMt.add (cM.clm_comp cM)).neg
  have cenergy : ContinuousOn (fun t => ‖dξ t‖ ^ 2 -
      ⟪endpointHessian (M t) (Mt t) (ξ t), ξ t⟫_ℝ) (Icc 0 T) :=
    (cdξ.norm.pow 2).sub ((cH.clm_apply cξ).inner cξ)
  have ib : IntervalIntegrable boundary volume 0 T := (by simpa only [uIcc_of_le hT] using cb :
    ContinuousOn boundary (uIcc 0 T)).intervalIntegrable
  have ie : IntervalIntegrable (fun t => ‖dξ t‖ ^ 2 -
      ⟪endpointHessian (M t) (Mt t) (ξ t), ξ t⟫_ℝ) volume 0 T :=
    (by simpa only [uIcc_of_le hT] using cenergy :
    ContinuousOn (fun t => ‖dξ t‖ ^ 2 -
      ⟪endpointHessian (M t) (Mt t) (ξ t), ξ t⟫_ℝ) (uIcc 0 T)).intervalIntegrable
  -- the boundary term is the derivative of `⟪ξ, M ξ⟫`, and `ξ` vanishes at `0` and at `T`
  have hb : (∫ t in (0 : ℝ)..T, boundary t) = 0 := by
    have hcont : ContinuousOn (fun t => ⟪ξ t, M t (ξ t)⟫_ℝ) (Icc 0 T) :=
      cξ.inner (cM.clm_apply cξ)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont (fun t ht => ?_) ib
    · simpa [ξ, hz0, hzT] using h
    · have hs : Icc 0 T ∈ 𝓝 t :=
        mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
      have hd := hasDerivWithinAt_endpointDisplacement
        (hF t (Ioo_subset_Icc_self ht)) (hz t (Ioo_subset_Icc_self ht))
      exact (hd.inner ℝ ((hM t (Ioo_subset_Icc_self ht)).clm_apply hd)).hasDerivAt hs
  -- integrate the pointwise identity and drop the boundary term
  change _ = ∫ t in (0 : ℝ)..T, ‖dξ t‖ ^ 2 - ⟪endpointHessian (M t) (Mt t) (ξ t), ξ t⟫_ℝ
  calc
    (∫ t in (0 : ℝ)..T, endpointLabelEnergy (F t) (M t) (z t) (v t)) =
        ∫ t in (0 : ℝ)..T, ‖dξ t‖ ^ 2 -
          ⟪endpointHessian (M t) (Mt t) (ξ t), ξ t⟫_ℝ - boundary t := by
      apply intervalIntegral.integral_congr
      intro t _
      exact endpointLabelEnergy_eq (F t) (M t) (Mt t) (z t) (v t)
    _ = _ := by rw [intervalIntegral.integral_sub ie ib, hb, sub_zero]

end TorusEuler
