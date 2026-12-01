/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.LocalTrajectory.Clock
public import PDE.Hyperbolic.Transport.Support
public import PDE.Fluid.DeGregorio.Iteration.Picard.CoupledShapeRescaling
import CAS.ExactTactic

/-!
# Endpoint normalization of the Picard trajectory

The characteristic clock constructs an equal-rate normalized local solution
from the physical Picard output. Oddness passes through the pullback. The
stationary transport boundaries at `±10` and continuous endpoint traces give
fixed normalized support, using only the classical regularity of the Picard
solution.

`LocalTrajectory.Clock` constructs the change of time, and the support argument is LeanPDE's
`PDE.Hyperbolic.Transport.Support`. `Characteristics`, `Traces` and `Sobolev` give the
regularity needed to restart the solution, and `OriginJets` and `OriginBounds` control it near
the singular weights at zero. LeanPDE's `PDE.Fluid.DeGregorio.Iteration.Derivative.FirstOrder`
compares the spatial derivative of the Picard solution with the higher-order derivative
evolution: both satisfy the same characteristic equation in `H¹` (`LocalTrajectory.Derivative`),
so integral uniqueness identifies them and gives the solution its `H²` spatial derivative.
-/

@[expose] public noncomputable section

open Set PDE.Analysis PDE.Common PDE.Representations.Similarity SobolevSpace.GraphSpace
open scoped Sobolev

namespace DeGregorio

/-- The local normalized equation and its closed-time shape and initial trace.
No propagation of C² or smoothness is included in this classical contract. -/
structure IsNormalizedLocalTrajectory
    (w₀ : ℝ → ℝ) (fields : Fields) (rate : ℝ → ℝ) (S : ℝ) : Prop where
  /-- Positive rescaled duration. -/
  duration_pos : 0 < S
  /-- The equal-rate rescaled PDE. -/
  solution : IsClassicalRescaledSolutionOn 1 fields rate rate (Ioo 0 S)
  /-- The initial slice is the given datum. -/
  initial : ∀ x, fields.vorticity x 0 = w₀ x
  /-- The initial velocity is the normalized principal-value primitive. -/
  initial_velocity : ∀ x, fields.velocity x 0 = hilbertPVVelocity w₀ x
  /-- Closed-time vorticity traces. -/
  continuous_vorticity : Continuous (fun p : ℝ × Icc (0 : ℝ) S ↦ fields.vorticity p.1 p.2)
  /-- Closed-time velocity traces. -/
  continuous_velocity : Continuous (fun p : ℝ × Icc (0 : ℝ) S ↦ fields.velocity p.1 p.2)
  /-- The Picard spatial regularity survives normalization. -/
  spatial_vorticity : ∀ τ ∈ Icc 0 S, ContDiff ℝ 1 (fun x ↦ fields.vorticity x τ)
  /-- The normalization rate is continuous up to the endpoints. -/
  continuous_rate : ContinuousOn rate (Icc 0 S)
  /-- The velocity primitive is based at zero. -/
  origin : ∀ τ ∈ Icc 0 S, fields.velocity 0 τ = 0
  /-- The common rate fixes the right transport boundary. -/
  endpoint : ∀ τ ∈ Icc 0 S, rate τ = -fields.velocity 10 τ / 10
  /-- Odd vorticity and velocity on every closed slice. -/
  odd : ∀ τ ∈ Icc 0 S,
    Function.Odd (fun x ↦ fields.vorticity x τ) ∧
    Function.Odd (fun x ↦ fields.velocity x τ)
  /-- Fixed normalized support, including both endpoint traces. -/
  support : ∀ τ ∈ Icc 0 S, tsupport (fun x ↦ fields.vorticity x τ) ⊆ Icc (-10) 10

namespace Iteration

/-- The odd Picard solution admits a constructed local endpoint
normalization with fixed support. The normalization witness is retained,
so the normalized fields remain an explicit pullback of that same solution. -/
theorem IsHkFrozenOutput.exists_normalized_local_trajectory
    {B : NNReal} {T R : ℝ} {hT : 0 ≤ T}
    {F : C(Icc (0 : ℝ) T,
      supportedHkBaseBall 1 2 univ
        (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-R) R) B)}
    {W₀ : W^{2,2}(ℝ^1)} {w₀ : ℝ → ℝ} {c w : ℝ → ℝ → ℝ}
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w) (hTpos : 0 < T)
    (hodd : Function.Odd w₀) (hsupp : Function.support w₀ ⊆ Icc (-10) 10) :
    ∃ n : LocalEndpointNormalization (hkCurveHilbertVelocity hT F) T,
      IsNormalizedLocalTrajectory w₀
        (dynamicallyRescaledFields n.data ⟨w, hkCurveHilbertVelocity hT F⟩)
        n.data.spatialRate n.duration := by
  obtain ⟨n⟩ := exists_localEndpointNormalization hTpos
    (continuous_hkCurveHilbertVelocity hT F) (2 * B)
    (fun t _ ↦ lipschitzWith_hkCurveHilbertVelocity hT F t)
  let data := n.data
  let fields := dynamicallyRescaledFields data ⟨w, hkCurveHilbertVelocity hT F⟩
  have hL : ContinuousOn data.spatialScale (Icc 0 n.duration) :=
    continuousOn_iff_continuous_domRestrict.mpr n.continuous_spatialScale
  have hA : ContinuousOn data.vorticityScale (Icc 0 n.duration) :=
    continuousOn_iff_continuous_domRestrict.mpr n.continuous_vorticityScale
  obtain ⟨hsol, _, _, hshape⟩ := h.rescaled_odd_support_on_Icc hodd data
    n.duration_pos.le hL n.scale_pos n.time_mem n.time_mem_interior
    (fun τ hτ ↦ n.laws τ (Ioo_subset_Icc_self hτ))
  have hsol' : IsClassicalRescaledSolutionOn 1 fields
      data.spatialRate data.spatialRate (Ioo 0 n.duration) := by
    simpa only [fields, data, n.rates_eq] using hsol
  let time : Icc (0 : ℝ) n.duration → Icc (0 : ℝ) T :=
    fun τ ↦ ⟨data.physicalTime τ, n.time_mem τ.property⟩
  have htime : Continuous time :=
    n.continuous_physicalTime
  have hLc : Continuous (fun τ : Icc (0 : ℝ) n.duration ↦ data.spatialScale τ) :=
    n.continuous_spatialScale
  have hAc : Continuous (fun τ : Icc (0 : ℝ) n.duration ↦ data.vorticityScale τ) :=
    n.continuous_vorticityScale
  have htc : Continuous (fun τ : Icc (0 : ℝ) n.duration ↦ data.physicalTime τ) :=
    continuous_subtype_val.comp n.continuous_physicalTime
  have hrc : Continuous (fun τ : Icc (0 : ℝ) n.duration ↦ data.spatialRate τ) :=
    continuousOn_iff_continuous_domRestrict.mp n.rate_continuous
  have hspace : Continuous (fun p : ℝ × Icc (0 : ℝ) n.duration ↦
      data.spatialScale p.2 * p.1) := (hLc.comp continuous_snd).mul continuous_fst
  have hωcont : Continuous (fun p : ℝ × Icc (0 : ℝ) n.duration ↦
      fields.vorticity p.1 p.2) :=
    (hAc.comp continuous_snd).mul
      (h.continuous.comp (hspace.prodMk (htime.comp continuous_snd)))
  have hucont : Continuous (fun p : ℝ × Icc (0 : ℝ) n.duration ↦
      fields.velocity p.1 p.2) :=
    ((hAc.div hLc (fun τ ↦ (n.scale_pos τ τ.property).ne')).comp continuous_snd).mul
      ((continuous_hkCurveHilbertVelocity hT F).comp
        (hspace.prodMk (htc.comp continuous_snd)))
  have hinit (x : ℝ) : fields.vorticity x 0 = w₀ x := by
    change data.vorticityScale 0 * w (data.spatialScale 0 * x) (data.physicalTime 0) = _
    simp only [data, n.amplitude_eq, n.scale_zero, inv_one, n.time_zero, one_mul, h.initial]
  have hderiv (τ : ℝ) (hτ : τ ∈ Icc 0 n.duration) (x : ℝ) :
      HasDerivAt (fun y ↦ fields.velocity y τ)
        (data.vorticityScale τ * c (data.spatialScale τ * x) (data.physicalTime τ)) x := by
    exact hasDerivAt_dynamicallyRescaledFields_velocity data ⟨w, hkCurveHilbertVelocity hT F⟩
      x τ (n.scale_pos τ hτ).ne'
      (h.velocity_derivative (data.spatialScale τ * x) (data.physicalTime τ))
  let b : ℝ → ℝ → ℝ := fun x τ ↦ fields.velocity x τ + data.spatialRate τ * x
  let k : ℝ → ℝ → ℝ := fun x τ ↦ data.spatialRate τ +
    data.vorticityScale τ * c (data.spatialScale τ * x) (data.physicalTime τ)
  have hb : Continuous (fun p : ℝ × Icc (0 : ℝ) n.duration ↦ b p.1 p.2) :=
    hucont.add ((hrc.comp continuous_snd).mul continuous_fst)
  have hk : Continuous (fun p : ℝ × Icc (0 : ℝ) n.duration ↦ k p.1 p.2) :=
    (hrc.comp continuous_snd).add ((hAc.comp continuous_snd).mul
      (h.coefficient_continuous.comp (hspace.prodMk (htc.comp continuous_snd))))
  obtain ⟨CA, hCA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨Cr, hCr⟩ := isCompact_Icc.exists_bound_of_continuousOn n.rate_continuous
  let K : NNReal := Real.toNNReal (CA * (2 * (B : ℝ)) + Cr)
  have hLip (τ : ℝ) (hτ : τ ∈ Icc 0 n.duration) : LipschitzWith K (fun x ↦ b x τ) := by
    have hd (x : ℝ) := (hderiv τ hτ x).add
      ((hasDerivAt_id x).const_mul (data.spatialRate τ))
    apply lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv]
    apply NNReal.coe_le_coe.mp
    change ‖data.vorticityScale τ * c (data.spatialScale τ * x) (data.physicalTime τ) +
      data.spatialRate τ * 1‖ ≤ (K : ℝ)
    calc
      _ ≤ ‖data.vorticityScale τ‖ *
          ‖c (data.spatialScale τ * x) (data.physicalTime τ)‖ +
          ‖data.spatialRate τ‖ := by
        simpa only [mul_one, norm_mul] using norm_add_le
          (data.vorticityScale τ * c (data.spatialScale τ * x) (data.physicalTime τ))
          (data.spatialRate τ)
      _ ≤ CA * (2 * (B : ℝ)) + Cr := add_le_add
        (mul_le_mul (hCA τ hτ) (h.coefficient_bound _ _) (norm_nonneg _)
          ((norm_nonneg _).trans (hCA τ hτ))) (hCr τ hτ)
      _ ≤ (K : ℝ) := Real.le_coe_toNNReal _
  have hright (τ : ℝ) (_hτ : τ ∈ Icc 0 n.duration) : b 10 τ = 0 := by
    change fields.velocity 10 τ + data.spatialRate τ * 10 = 0
    have hr : data.spatialRate τ = -fields.velocity 10 τ / 10 := n.rate_eq τ
    rw [hr]
    cas
  have hleft (τ : ℝ) (hτ : τ ∈ Icc 0 n.duration) : b (-10) τ = 0 := by
    change fields.velocity (-10) τ + data.spatialRate τ * (-10) = 0
    have ho : fields.velocity (-10) τ = -fields.velocity 10 τ := (hshape τ hτ).2.1 10
    have hr : fields.velocity 10 τ + data.spatialRate τ * 10 = 0 := hright τ hτ
    rw [ho, mul_neg, ← neg_add, hr, neg_zero]
  have hs := TransportEquation.transport_support_subset_Icc_of_interior
    n.duration_pos.le hb hk hωcont K hLip hleft hright
    (fun _ _ hτ ↦ hsol'.regularity.vorticity_differentiableAt hτ)
    (fun x τ hτ ↦ ?_) (show Function.support (fun x ↦ fields.vorticity x 0) ⊆
      Icc (-10) 10 by simpa only [hinit] using hsupp)
  · refine ⟨n, ⟨n.duration_pos, hsol', hinit, ?_, hωcont, hucont, ?_,
      n.rate_continuous, ?_, fun τ _ ↦ n.rate_eq τ,
      fun τ hτ ↦ ⟨(hshape τ hτ).1, (hshape τ hτ).2.1⟩,
      fun τ hτ ↦ closure_minimal (hs τ hτ) isClosed_Icc⟩⟩
    · intro x
      change data.vorticityScale 0 / data.spatialScale 0 *
        hkCurveHilbertVelocity hT F (data.spatialScale 0 * x) (data.physicalTime 0) = _
      simp only [data, n.amplitude_eq, n.scale_zero, inv_one, n.time_zero,
        one_div, one_mul]
      simpa only [h.initial] using congrFun
        (h.velocity_eq_hilbertPVVelocity_on_Icc (left_mem_Icc.mpr hT)) x
    · intro τ hτ
      change ContDiff ℝ 1 (fun x ↦ data.vorticityScale τ *
        w (data.spatialScale τ * x) (data.physicalTime τ))
      exact contDiff_const.mul ((h.contDiff_vorticity_on_Icc (n.time_mem hτ)).comp
        (contDiff_const.mul contDiff_id))
    · intro τ hτ
      exact (hshape τ hτ).2.1.map_zero
  · have hp := hsol'.transport (x := x) hτ
    simpa only [b, k, one_mul, (hderiv τ (Ioo_subset_Icc_self hτ) x).deriv,
      add_comm (data.spatialRate τ * x)] using hp

end Iteration
end DeGregorio
