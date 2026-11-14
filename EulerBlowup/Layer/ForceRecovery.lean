/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.Support

import BoussinesqBlowup.Main
import BoussinesqBlowup.Layer.Objects
public import EulerBlowup.Geometry.Objects
import PDE.DistributionTheory.TestFunction.IntegrationByParts
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# The vanishing moment of the vorticity residual

In axisymmetric flow the vorticity equation `∂_t ω + v · ∇ω - (v_r / r) ω - r⁻³ ∂_z (Γ²)` has a
residual `omResidual` whose integral over the meridional half-plane is the time derivative of the
total vorticity (`moment_identity`), because the transport and stretching terms and the torque each
integrate to zero (`moment_transport`, `moment_torque`). So a vorticity with zero total integral at
all times has a residual with zero integral (`moment_zero`). The corrector bump `IsCorrectorBumpR`
and `omegaCorrected` produce such a vorticity from any integrable one (`corrector_meanZero_ring`).
Book chapter 16, "A force from a vanishing moment", explains why this one integral lets the force be
recovered.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup

/-- Residual of the axisymmetric vorticity equation for swirl `Γ`, vorticity `vor` and stream
function `Ψ`: `∂_t ω + v · ∇ω - (v_r / r) ω - r⁻³ ∂_z (Γ²)` with `v = vOfPsi Ψ`. -/
@[expose] def omResidual (g : RingGeom) (Γ vor Ψ : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  pdt vor t x + advect (vOfPsi g (Ψ t)) (vor t) x -
    (vOfPsi g (Ψ t) x) 1 / g.rad x * vor t x - torque g (Γ t) x

/-- Transport and stretching integrate to zero: for a stream function `C^2` on the half-plane and a
compactly supported `C^1` vorticity in it, `∫ (v · ∇ω - (v_r / r) ω) = 0`, since `r v` is divergence
free. -/
private theorem moment_transport (g : RingGeom) (Ψ vor : R2 → ℝ) (hΨ : ContDiffOn ℝ 2 Ψ g.halfPlane)
    (hvor : ContDiff ℝ 1 vor) (hc : HasCompactSupport vor) (hsupp : tsupport vor ⊆ g.halfPlane) :
    ∫ x, (advect (vOfPsi g Ψ) vor x - (vOfPsi g Ψ x) 1 / g.rad x * vor x) = 0 := by
  have hc1 : ContDiff ℝ 2 (fun y : R2 ↦ y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have hU : IsOpen g.halfPlane := by
    change IsOpen {x : R2 | -g.r₀ < x 1}
    exact isOpen_lt continuous_const hc1.continuous
  have hradU : ∀ x ∈ g.halfPlane, g.rad x ≠ 0 := by
    intro x hx
    have : -g.r₀ < x 1 := hx
    change g.r₀ + x 1 ≠ 0
    linarith
  have hv0 : ∀ x, (vOfPsi g Ψ x) 0 = (g.rad x)⁻¹ * pd 1 Ψ x := by
    intro x
    simp [Ring3D.streamVel, perpGrad, BoussinesqBlowup.e]
  have hv1 : ∀ x, (vOfPsi g Ψ x) 1 = -((g.rad x)⁻¹ * pd 0 Ψ x) := by
    intro x
    simp [Ring3D.streamVel, perpGrad, BoussinesqBlowup.e]
  have hpd : ∀ i : Fin 2, ContDiffOn ℝ 1 (pd i Ψ) g.halfPlane := fun i ↦
    (hΨ.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hinv : ContDiffOn ℝ 1 (fun x : R2 ↦ (g.rad x)⁻¹) g.halfPlane :=
    (contDiff_const.add (hc1.of_le (by norm_num))).contDiffOn.inv hradU
  have hq0 : ContDiffOn ℝ 1 (fun x ↦ (vOfPsi g Ψ x) 0) g.halfPlane := by
    rw [show (fun x ↦ (vOfPsi g Ψ x) 0) = fun x ↦ (g.rad x)⁻¹ * pd 1 Ψ x from funext hv0]
    exact hinv.mul (hpd 1)
  have hq1 : ContDiffOn ℝ 1 (fun x ↦ (vOfPsi g Ψ x) 1) g.halfPlane := by
    rw [show (fun x ↦ (vOfPsi g Ψ x) 1) = fun x ↦ -((g.rad x)⁻¹ * pd 0 Ψ x) from funext hv1]
    exact (hinv.mul (hpd 0)).neg
  obtain ⟨hh0, hh0c, -⟩ := contDiff_mul_of_contDiffOn_tsupport hU hsupp hvor hc hq0
  obtain ⟨hh1, hh1c, -⟩ := contDiff_mul_of_contDiffOn_tsupport hU hsupp hvor hc hq1
  have hint0 : ∫ x, pd 0 (fun y ↦ vor y * (vOfPsi g Ψ y) 0) x = 0 :=
    PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport 0 hh0 hh0c
  have hint1 : ∫ x, pd 1 (fun y ↦ vor y * (vOfPsi g Ψ y) 1) x = 0 :=
    PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport 1 hh1 hh1c
  have key : ∀ x, advect (vOfPsi g Ψ) vor x - (vOfPsi g Ψ x) 1 / g.rad x * vor x =
      pd 0 (fun y ↦ vor y * (vOfPsi g Ψ y) 0) x + pd 1 (fun y ↦ vor y * (vOfPsi g Ψ y) 1) x := by
    intro x
    by_cases hx : x ∈ g.halfPlane
    · have hdv : DifferentiableAt ℝ vor x := (hvor.differentiable one_ne_zero) x
      have hd0 : DifferentiableAt ℝ (fun y ↦ (vOfPsi g Ψ y) 0) x :=
        (hq0.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)
      have hd1 : DifferentiableAt ℝ (fun y ↦ (vOfPsi g Ψ y) 1) x :=
        (hq1.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)
      have hdiv := Ring.div_vOfPsi g Ψ x (hΨ.contDiffAt (hU.mem_nhds hx)) (hradU x hx)
      unfold div2 pd at hdiv
      unfold advect pd
      rw [fderiv_fun_mul hdv hd0, fderiv_fun_mul hdv hd1]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(vor x)) * hdiv
    · have hx' : x ∉ tsupport vor := fun h ↦ hx (hsupp h)
      have h0 : vor =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx'
      have hvx : vor x = 0 := h0.self_of_nhds
      have h00 : (fun y ↦ vor y * (vOfPsi g Ψ y) 0) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
        filter_upwards [h0] with y hy; simp [hy]
      have h11 : (fun y ↦ vor y * (vOfPsi g Ψ y) 1) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
        filter_upwards [h0] with y hy; simp [hy]
      have hv0' : vor =ᶠ[𝓝 x] (fun _ ↦ 0) := h0
      unfold advect pd
      rw [h00.fderiv_eq, h11.fderiv_eq, hv0'.fderiv_eq, hvx]
      simp
  have hI : ∀ {h : R2 → ℝ}, ContDiff ℝ 1 h → HasCompactSupport h →
      ∀ i : Fin 2, Integrable (pd i h) := by
    intro h hh hhc i
    exact ((hh.continuous_fderiv (by norm_num)).clm_apply
        continuous_const).integrable_of_hasCompactSupport
      (hhc.fderiv_apply (𝕜 := ℝ) (e i))
  rw [show (fun x ↦ advect (vOfPsi g Ψ) vor x - (vOfPsi g Ψ x) 1 / g.rad x * vor x) =
      fun x ↦ pd 0 (fun y ↦ vor y * (vOfPsi g Ψ y) 0) x + pd 1 (fun y ↦ vor y * (vOfPsi g Ψ y) 1) x
      from funext key, integral_add (hI hh0 hh0c 0) (hI hh1 hh1c 1), hint0, hint1, add_zero]

/-- The torque `r⁻³ ∂_z (Γ²)` of a compactly supported `C^1` swirl in the half-plane has integral
zero. -/
private theorem moment_torque (g : RingGeom) (Γ : R2 → ℝ) (hΓ : ContDiff ℝ 1 Γ)
    (hc : HasCompactSupport Γ) (hsupp : tsupport Γ ⊆ g.halfPlane) :
    ∫ x, torque g Γ x = 0 := by
  have hc1 : Continuous (fun y : R2 ↦ y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hU : IsOpen g.halfPlane := by
    change IsOpen {x : R2 | -g.r₀ < x 1}
    exact isOpen_lt continuous_const hc1
  have hG : ContDiff ℝ 1 (fun y ↦ Γ y ^ 2) := hΓ.pow 2
  have hGc : HasCompactSupport (fun y ↦ Γ y ^ 2) := hc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)
  have hGs : tsupport (fun y ↦ Γ y ^ 2) ⊆ g.halfPlane :=
    (closure_mono (Function.support_comp_subset (g := fun t : ℝ ↦ t ^ 2) (by simp) Γ)).trans hsupp
  have hq : ContDiffOn ℝ 1 (fun y : R2 ↦ (g.rad y)⁻¹ ^ 3) g.halfPlane := by
    have h1 : ContDiffOn ℝ 1 (fun y : R2 ↦ g.r₀ + y 1) g.halfPlane :=
      (contDiff_const.add (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).contDiffOn
    have h2 : ∀ y ∈ g.halfPlane, g.r₀ + y 1 ≠ 0 := by
      intro y hy
      have : -g.r₀ < y 1 := hy
      linarith
    exact (h1.inv h2).pow 3
  obtain ⟨hh, hhc, -⟩ := contDiff_mul_of_contDiffOn_tsupport hU hGs hG hGc hq
  have hint := PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport 0 hh hhc
  have hpt : ∀ x, torque g Γ x = pd 0 (fun y ↦ Γ y ^ 2 * (g.rad y)⁻¹ ^ 3) x := by
    intro x
    by_cases hx : x ∈ g.halfPlane
    · have hxr : g.r₀ + x 1 ≠ 0 := by
        have : -g.r₀ < x 1 := hx
        linarith
      have hdG : DifferentiableAt ℝ (fun y ↦ Γ y ^ 2) x := (hG.differentiable one_ne_zero) x
      have hφ : DifferentiableAt ℝ (fun s : ℝ ↦ (g.r₀ + s)⁻¹ ^ 3) (x 1) :=
        (((differentiableAt_const _).add differentiableAt_id).inv hxr).pow 3
      have hq' :=
        hφ.hasDerivAt.comp_hasFDerivAt x (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt
      have hfun :
          ((fun s : ℝ ↦ (g.r₀ + s)⁻¹ ^ 3) ∘ ⇑(EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) =
          fun y : R2 ↦ (g.rad y)⁻¹ ^ 3 := by rfl
      rw [hfun] at hq'
      unfold torque pd
      rw [fderiv_fun_mul hdG hq'.differentiableAt, hq'.fderiv]
      simp [BoussinesqBlowup.e]
    · have hx' : x ∉ tsupport Γ := fun h ↦ hx (hsupp h)
      have h0 : Γ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx'
      have h1 : (fun y ↦ Γ y ^ 2) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
        filter_upwards [h0] with y hy; simp [hy]
      have h2 : (fun y ↦ Γ y ^ 2 * (g.rad y)⁻¹ ^ 3) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
        filter_upwards [h0] with y hy; simp [hy]
      unfold torque pd
      rw [h1.fderiv_eq, h2.fderiv_eq]
      simp
  rw [show (fun x ↦ torque g Γ x) = fun x ↦
      pd 0 (fun y ↦ Γ y ^ 2 * (g.rad y)⁻¹ ^ 3) x from funext hpt]
  exact hint

/-- The product of a continuous compactly supported function with a function continuous on an open
set containing its support is integrable. -/
private theorem moment_identity_s_pot_1_aux_mulInt {f q : R2 → ℝ} {U : Set R2} (hU : IsOpen U)
    (hsub : tsupport f ⊆ U) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hq : ContinuousOn q U) :
    Integrable (fun x ↦ f x * q x) := by
  obtain ⟨h1, h2, -⟩ := contDiff_mul_of_contDiffOn_tsupport (n := 0) hU hsub
    (contDiff_zero.2 hf) hfc (contDiffOn_zero.2 hq)
  exact (contDiff_zero.1 h1).integrable_of_hasCompactSupport h2

/-- The total vorticity evolves by the integral of the residual: `d/dt ∫ ω = ∫ omResidual` on
`[0, T)`, for a jointly `C^1` vorticity supported in a fixed compact subset of the half-plane. -/
private theorem moment_identity (g : RingGeom) (T : ℝ) (Γ vor Ψ : ℝ → R2 → ℝ) (K : Set R2)
    (hK : IsCompact K)
    (hKsub : K ⊆ g.halfPlane)
    (hvor : ContDiffOn ℝ 1 (fun z : ℝ × R2 ↦ vor z.1 z.2) (Ico 0 T ×ˢ univ))
    (hvorK : ∀ t ∈ Ico 0 T, tsupport (vor t) ⊆ K)
    (hΨ : ∀ t ∈ Ico 0 T, ContDiffOn ℝ 2 (Ψ t) g.halfPlane)
    (hΓ : ∀ t ∈ Ico 0 T, ContDiff ℝ 1 (Γ t) ∧ HasCompactSupport (Γ t) ∧
      tsupport (Γ t) ⊆ g.halfPlane)
    (t : ℝ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s ↦ ∫ x, vor s x) (∫ x, omResidual g Γ vor Ψ t x) (Ici 0) t := by
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = (t + T) / 2 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hbdef]; linarith [ht.1, ht.2]
  have htb : t < b := by rw [hbdef]; linarith [ht.2]
  have hbT : b < T := by rw [hbdef]; linarith [ht.2]
  have htI : t ∈ Icc 0 b := ⟨ht.1, htb.le⟩
  have hsubI : Icc 0 b ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hbT⟩
  have hF : ContDiffOn ℝ 1 (fun z : ℝ × R2 ↦ vor z.1 z.2) (Icc 0 b ×ˢ univ) :=
    hvor.mono (prod_mono hsubI le_rfl)
  obtain ⟨hslice, hcontD⟩ := Layer.corrector_small_aux_slice hb0 hF
  have hz : ∀ τ ∈ Icc 0 b, ∀ x ∉ K, vor τ x = 0 := fun τ hτ x hx ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hvorK τ (hsubI hτ) h))
  have hz' : ∀ τ ∈ Icc 0 b, ∀ x ∉ K,
      fderivWithin ℝ (fun z : ℝ × R2 ↦ vor z.1 z.2) (Icc 0 b ×ˢ univ) (τ, x)
        ((1 : ℝ), (0 : R2)) = 0 := by
    intro τ hτ x hx
    have h1 := hslice x τ hτ
    have h2 : HasDerivWithinAt (fun σ ↦ vor σ x) 0 (Icc 0 b) τ :=
      (hasDerivWithinAt_const τ (Icc 0 b) (0 : ℝ)).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun σ hσ ↦ hz σ hσ x hx) (hz τ hτ x hx)
    exact (uniqueDiffOn_Icc hb0 τ hτ).eq_deriv _ h1 h2
  have hcontvor : ∀ τ ∈ Icc 0 b, Continuous (vor τ) := fun τ hτ ↦
    hF.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨hτ, mem_univ _⟩
  have hcptvor : ∀ τ ∈ Icc 0 b, HasCompactSupport (vor τ) := fun τ hτ ↦
    IsCompact.of_isClosed_subset hK (isClosed_tsupport _) (hvorK τ (hsubI hτ))
  have hint : ∀ τ ∈ Icc 0 b, Integrable (vor τ) volume := fun τ hτ ↦
    (hcontvor τ hτ).integrable_of_hasCompactSupport (hcptvor τ hτ)
  have hcontH' : ∀ τ ∈ Icc 0 b, Continuous (fun x ↦
      fderivWithin ℝ (fun z : ℝ × R2 ↦ vor z.1 z.2) (Icc 0 b ×ˢ univ) (τ, x) ((1 : ℝ), (0 : R2))) :=
    fun τ hτ ↦ hcontD.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦
      ⟨hτ, mem_univ _⟩
  have hint' : ∀ τ ∈ Icc 0 b, Integrable (fun x ↦
      fderivWithin ℝ (fun z : ℝ × R2 ↦ vor z.1 z.2) (Icc 0 b ×ˢ univ) (τ, x)
        ((1 : ℝ), (0 : R2))) volume :=
    fun τ hτ ↦ (hcontH' τ hτ).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK (hz' τ hτ))
  have hD := Layer.corrector_small_aux_paramInt vor
    (fun τ x ↦ fderivWithin ℝ (fun z : ℝ × R2 ↦ vor z.1 z.2) (Icc 0 b ×ˢ univ)
      (τ, x) ((1 : ℝ), (0 : R2)))
    K hK (hcontD.mono (prod_mono le_rfl (subset_univ _))) hslice hz hz' hint hint' t htI
  rw [← Ici_inter_Iic, hasDerivWithinAt_inter (Iic_mem_nhds htb)] at hD
  have hpdt : ∀ x, pdt vor t x =
      fderivWithin ℝ (fun z : ℝ × R2 ↦ vor z.1 z.2) (Icc 0 b ×ˢ univ) (t, x)
        ((1 : ℝ), (0 : R2)) := by
    intro x
    have h1 := hslice x t htI
    rw [← Ici_inter_Iic, hasDerivWithinAt_inter (Iic_mem_nhds htb)] at h1
    exact h1.derivWithin (uniqueDiffOn_Ici 0 t ht.1)
  have hc1 : ContDiff ℝ 2 (fun y : R2 ↦ y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have hU : IsOpen g.halfPlane := by
    change IsOpen {x : R2 | -g.r₀ < x 1}
    exact isOpen_lt continuous_const hc1.continuous
  have hradU : ∀ x ∈ g.halfPlane, g.rad x ≠ 0 := by
    intro x hx
    have : -g.r₀ < x 1 := hx
    change g.r₀ + x 1 ≠ 0
    linarith
  have hradc : ContinuousOn (fun x : R2 ↦ g.rad x) g.halfPlane :=
    (continuous_const.add hc1.continuous).continuousOn
  have hΨt := hΨ t ht
  obtain ⟨hΓ1, hΓc, hΓs⟩ := hΓ t ht
  have hsuppt : tsupport (vor t) ⊆ g.halfPlane := (hvorK t ht).trans hKsub
  have hvor1 : ContDiff ℝ 1 (vor t) := contDiffOn_univ.1
    (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ ↦ ⟨htI, mem_univ _⟩)
  have hpdω : ∀ i : Fin 2, Continuous (pd i (vor t)) ∧ HasCompactSupport (pd i (vor t)) ∧
      tsupport (pd i (vor t)) ⊆ g.halfPlane := fun i ↦
    ⟨(hvor1.continuous_fderiv (by norm_num)).clm_apply continuous_const,
      (hcptvor t htI).fderiv_apply (𝕜 := ℝ) (e i),
      (PDE.tsupport_partialDeriv_subset (f := vor t) i).trans hsuppt⟩
  have hpdΨ : ∀ i : Fin 2, ContinuousOn (pd i (Ψ t)) g.halfPlane := fun i ↦
    (hΨt.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const
  have hv0 : ∀ x, (vOfPsi g (Ψ t) x) 0 = (g.rad x)⁻¹ * pd 1 (Ψ t) x := by
    intro x; simp [Ring3D.streamVel, perpGrad, BoussinesqBlowup.e]
  have hv1 : ∀ x, (vOfPsi g (Ψ t) x) 1 = -((g.rad x)⁻¹ * pd 0 (Ψ t) x) := by
    intro x; simp [Ring3D.streamVel, perpGrad, BoussinesqBlowup.e]
  have hinvc : ContinuousOn (fun x : R2 ↦ (g.rad x)⁻¹) g.halfPlane := hradc.inv₀ hradU
  have hq0 : ContinuousOn (fun x ↦ (vOfPsi g (Ψ t) x) 0) g.halfPlane := by
    rw [show (fun x ↦ (vOfPsi g (Ψ t) x) 0) = fun x ↦ (g.rad x)⁻¹ * pd 1 (Ψ t) x from funext hv0]
    exact hinvc.mul (hpdΨ 1)
  have hq1 : ContinuousOn (fun x ↦ (vOfPsi g (Ψ t) x) 1) g.halfPlane := by
    rw [show (fun x ↦ (vOfPsi g (Ψ t) x) 1) = fun x ↦ -((g.rad x)⁻¹ * pd 0 (Ψ t) x) from funext hv1]
    exact (hinvc.mul (hpdΨ 0)).neg
  have hB1 : Integrable (fun x ↦ pd 0 (vor t) x * (vOfPsi g (Ψ t) x) 0) :=
    moment_identity_s_pot_1_aux_mulInt hU (hpdω 0).2.2 (hpdω 0).1 (hpdω 0).2.1 hq0
  have hB2 : Integrable (fun x ↦ pd 1 (vor t) x * (vOfPsi g (Ψ t) x) 1) :=
    moment_identity_s_pot_1_aux_mulInt hU (hpdω 1).2.2 (hpdω 1).1 (hpdω 1).2.1 hq1
  have hB3 : Integrable (fun x ↦ vor t x * ((vOfPsi g (Ψ t) x) 1 / g.rad x)) :=
    moment_identity_s_pot_1_aux_mulInt hU hsuppt (hcontvor t htI) (hcptvor t htI)
      (hq1.div hradc hradU)
  have hΓ2 : ContDiff ℝ 1 (fun y ↦ Γ t y ^ 2) := hΓ1.pow 2
  have hΓ2c : HasCompactSupport (fun y ↦ Γ t y ^ 2) :=
    hΓc.comp_left (g := fun s : ℝ ↦ s ^ 2) (by simp)
  have hΓ2s : tsupport (fun y ↦ Γ t y ^ 2) ⊆ g.halfPlane :=
    (closure_mono (Function.support_comp_subset (g := fun s : ℝ ↦ s ^ 2) (by simp) (Γ t))).trans hΓs
  have hC : Integrable (fun x ↦ pd 0 (fun y ↦ Γ t y ^ 2) x * (g.rad x)⁻¹ ^ 3) :=
    moment_identity_s_pot_1_aux_mulInt hU
      ((PDE.tsupport_partialDeriv_subset 0).trans hΓ2s)
      ((hΓ2.continuous_fderiv (by norm_num)).clm_apply continuous_const)
      (hΓ2c.fderiv_apply (𝕜 := ℝ) (e 0)) ((hinvc.pow 3))
  have hTr : Integrable (fun x ↦ advect (vOfPsi g (Ψ t)) (vor t) x -
      (vOfPsi g (Ψ t) x) 1 / g.rad x * vor t x) := by
    have h := (hB1.add hB2).sub hB3
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [advect, Pi.add_apply, Pi.sub_apply]
    ring
  have hCt : Integrable (fun x ↦ torque g (Γ t) x) := by
    refine hC.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [torque]
    ring
  have hres : (∫ x, omResidual g Γ vor Ψ t x) =
      ∫ x, fderivWithin ℝ (fun z : ℝ × R2 ↦ vor z.1 z.2) (Icc 0 b ×ˢ univ) (t, x)
        ((1 : ℝ), (0 : R2)) := by
    have h1 : (fun x ↦ omResidual g Γ vor Ψ t x) = fun x ↦
        fderivWithin ℝ (fun z : ℝ × R2 ↦ vor z.1 z.2) (Icc 0 b ×ˢ univ) (t, x) ((1 : ℝ), (0 : R2)) +
          ((advect (vOfPsi g (Ψ t)) (vor t) x - (vOfPsi g (Ψ t) x) 1 / g.rad x * vor t x) -
            torque g (Γ t) x) := by
      funext x
      simp only [omResidual, hpdt x]
      ring
    have hTC : Integrable (fun x ↦ (advect (vOfPsi g (Ψ t)) (vor t) x -
        (vOfPsi g (Ψ t) x) 1 / g.rad x * vor t x) - torque g (Γ t) x) := hTr.sub hCt
    rw [h1, integral_add (hint' t htI) hTC, integral_sub hTr hCt,
      moment_transport g (Ψ t) (vor t) hΨt hvor1 (hcptvor t htI) hsuppt,
      moment_torque g (Γ t) hΓ1 hΓc hΓs]
    simp
  rw [hres]
  exact hD

/-- If the total vorticity is zero at all times of `[0, T)`, the vorticity residual has integral
zero at all those times. -/
theorem moment_zero (g : RingGeom) (T : ℝ) (Γ vor Ψ : ℝ → R2 → ℝ) (K : Set R2) (hK : IsCompact K)
    (hKsub : K ⊆ g.halfPlane)
    (hvor : ContDiffOn ℝ 1 (fun z : ℝ × R2 ↦ vor z.1 z.2) (Ico 0 T ×ˢ univ))
    (hvorK : ∀ t ∈ Ico 0 T, tsupport (vor t) ⊆ K)
    (hΨ : ∀ t ∈ Ico 0 T, ContDiffOn ℝ 2 (Ψ t) g.halfPlane)
    (hΓ : ∀ t ∈ Ico 0 T, ContDiff ℝ 1 (Γ t) ∧ HasCompactSupport (Γ t) ∧
      tsupport (Γ t) ⊆ g.halfPlane)
    (hmean : ∀ s ∈ Ico 0 T, ∫ x, vor s x = 0) :
    ∀ t ∈ Ico 0 T, ∫ x, omResidual g Γ vor Ψ t x = 0 := by
  intro t ht
  have hud : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) t := uniqueDiffOn_Ici 0 t ht.1
  have h1 := moment_identity g T Γ vor Ψ K hK hKsub hvor hvorK hΨ hΓ t ht
  have hmem : Ico 0 T ∈ 𝓝[Ici (0 : ℝ)] t :=
    mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2, fun s hs ↦ ⟨hs.2, hs.1⟩⟩
  have hev : (fun s ↦ ∫ x, vor s x) =ᶠ[𝓝[Ici (0 : ℝ)] t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hmem] with s hs
    exact hmean s hs
  have h0 : HasDerivWithinAt (fun s ↦ ∫ x, vor s x) 0 (Ici 0) t :=
    (hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)).congr_of_eventuallyEq hev (hmean t ht)
  rw [← h1.derivWithin hud, h0.derivWithin hud]

/-- A corrector bump on the ring: a smooth function supported in the core with integral 1. -/
structure IsCorrectorBumpR (g : RingGeom) (χ₀ : R2 → ℝ) : Prop where
  /-- The bump is smooth. -/
  smooth : ContDiff ℝ ∞ χ₀
  /-- It is supported in the core disc. -/
  supp : tsupport χ₀ ⊆ g.torus
  /-- Its integral is 1. -/
  integral_one : ∫ x, χ₀ x = 1

/-- The correction coefficient, minus the total integral of the uncorrected vorticity. -/
@[expose] def corrCoeffR (ωpre : ℝ → R2 → ℝ) (t : ℝ) : ℝ := -(∫ x, ωpre t x)

/-- The corrected vorticity `ω_pre + c χ₀` with the correction coefficient `c`. -/
@[expose] def omegaCorrected (χ₀ : R2 → ℝ) (ωpre : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  ωpre t x + corrCoeffR ωpre t * χ₀ x

/-- The corrected vorticity has total integral zero whenever the uncorrected one is integrable. -/
theorem corrector_meanZero_ring (g : RingGeom) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpR g χ₀)
    (ωpre : ℝ → R2 → ℝ) (t : ℝ) (hint : Integrable (ωpre t)) :
    ∫ x, omegaCorrected χ₀ ωpre t x = 0 := by
  have hχc : HasCompactSupport χ₀ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) g.R₀) (isClosed_tsupport χ₀) hχ.supp
  have hχi : Integrable χ₀ := hχ.smooth.continuous.integrable_of_hasCompactSupport hχc
  unfold omegaCorrected corrCoeffR
  rw [integral_add hint (hχi.const_mul _), integral_const_mul, hχ.integral_one]
  ring

end EulerBlowup.Ring.Layer
