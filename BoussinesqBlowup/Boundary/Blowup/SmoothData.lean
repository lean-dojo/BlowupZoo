/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Blowup.InitialData
public import BoussinesqBlowup.Boundary.Interfaces.Statements
public import BoussinesqBlowup.Boundary.Stream.FiniteEnergy
import PDE.Spaces.Sobolev.Extension.HalfSpace.Reflection.HigherOrder.ClassicalExtension

/-!
# Smooth compactly supported data with small initial energy

## Motivation

Are there smooth, compactly supported data with the symmetry (Sym) whose initial energy is below
`E_*`? Theorems 3 and 4 start from such data. (step 6 of the outline, blowup; question
`bb-steps`)

## The idea

Part I, Theorems 3 and 4 start from data `(ω₀, θ₀)` with the symmetry (Sym), `C_c^∞` regularity
and `E_in(ω₀ - ω̄, θ₀ₓ - θ̄ₓ, θ₀ᵧ - θ̄ᵧ) < E_*`; the paper does not construct them.
`exists_smooth_data` does, for every positive energy budget. The profile is extended from the
closed upper half-plane to `C⁴` functions `F` (odd in `x₁`) and `F_θ` (even in `x₁`, zero on the
vertical axis); `exists_odd_data` and `exists_even_data` approximate them by smooth compactly
supported data whose errors are small jets, and `energy₄_le_of_isSmallState` turns small jets into
small energy. The data are admissible for every order and every Hölder exponent at most one,
keep the derivative `∂ₓω̄(0)` of the profile, and the velocity of their Green stream function is
square integrable on the upper half-plane.

## Main results

* `exists_profile_extensions`: the extensions `F` and `F_θ` of the profile, of class `C⁴`, with
  the parities, equal to `ω̄` and `θ̄` on the closed upper half-plane (construction, for all
  profiles with `FrozenProfile.Spec`).
* `isHolderClass_of_hasCompactSupport`: a smooth compactly supported function is in `C^{k,α}` for
  every `k` and every `α ≤ 1`.
* `originLimit_eq_of_eqOn`, `IsSmallJet.congr`, `decay_of_eqOn`, `nonneg_of_decay`: the limit at
  the origin, small jets and decay bounds depend only on the values on the upper half-plane.
* `exists_smooth_data`: for every `ε > 0` there are smooth compactly supported data with the
  symmetry (Sym), admissible for every order and every `α ≤ 1`, with `∂ₓω₀(0) = ∂ₓω̄(0)`, with a
  Green stream function of square integrable velocity, and with initial energy below `ε`
  (construction, for all profiles with `FrozenProfile.Spec`).
* `IsBlowupData.isAdmissibleData`: the data of Theorem 1 are admissible for every order and every
  `α ≤ 1` (all data of Theorem 1).
* `exists_isBlowupData`: the data of Theorem 1 exist (construction, for all profiles with
  `FrozenProfile.Spec`).

## Relations

The two approximations are `exists_odd_data` and `exists_even_data` of `Blowup/InitialData.lean`;
the bound of the energy by the jets is `energy₄_le_of_isSmallState` of `Blowup/EnergyBound.lean`.
The regularity, the symmetry and the decay of the profile are the fields `vorticity_regular`,
`temperature_regular`, `symmetric`, `vorticity_decay`, `temperature_decay` and
`farFieldExponent_mem` of `FrozenProfile.Spec` (`Interfaces/ProfileSpec.lean`). The extension
across the boundary is `exists_contDiff_extension_halfSpace` of PDEAtlas. The stream function and
its energy are `isHalfPlaneStream_halfSpaceGreenPotential` (`Stream/HalfPlaneStream.lean`) and
`IsHalfPlaneStream.memLp_planarStreamVelocity` (`Stream/FiniteEnergy.lean`).

`Blowup/FiniteTime.lean` uses `exists_isBlowupData` and `IsBlowupData.isAdmissibleData`. For 3D
Euler,
`EulerBlowup/Boundary/Blowup/InitialData.lean` uses the extensions and the auxiliary lemmas.

## What stays open

Nothing in this module beyond the hypothesis `FrozenProfile.Spec` on the profile.
-/

@[expose] public section

noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter MeasureTheory
open GreenFunction IncompressibleFlow PDE.Analysis PDE.Common
open scoped ContDiff Topology NNReal

set_option linter.missingDocs true

/-- A function that agrees on the upper half-plane with a function continuous at the origin has
the value of that function at the origin as its origin limit. -/
theorem originLimit_eq_of_eqOn {g h : ℝ^2 → ℝ} (hgh : EqOn g h upperHalfPlane)
    (hh : ContinuousAt h 0) : originLimit g = h 0 := by
  have hne : (𝓝[upperHalfPlane] (0 : ℝ^2)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [Boussinesq.closure_upperHalfPlane]
    simp
  exact ((hh.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventually_mem_nhdsWithin.mono fun x hx ↦ (hgh hx).symm)).limUnder_eq

/-- Small jets only depend on the values on the upper half-plane. -/
theorem IsSmallJet.congr {b δ : ℝ} {f g : ℝ^2 → ℝ} (h : IsSmallJet b δ f)
    (hfg : EqOn f g upperHalfPlane) : IsSmallJet b δ g where
  differentiableOn := h.differentiableOn.congr fun x hx ↦ (hfg hx).symm
  axis x hx0 hx1 := (hfg (show x ∈ upperHalfPlane from hx1)).symm.trans (h.axis x hx0 hx1)
  bound x hx := by
    have he : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) hfg
    rw [← hfg hx, ← he.fderiv_eq]
    exact h.bound x hx

/-- A smooth compactly supported function is in `C^{k,α}` for every `k` and every `α ≤ 1`. -/
theorem isHolderClass_of_hasCompactSupport {f : ℝ^2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1) : IsHolderClass k α f := by
  refine ⟨hf.of_le (by simp), ?_⟩
  have hD : ContDiff ℝ ∞ (iteratedFDeriv ℝ k f) := hf.iteratedFDeriv_right (by simp)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hc.iteratedFDeriv k) hD
    (by simp)
  obtain ⟨B, hB⟩ := hD.continuous.bounded_above_of_compact_support (hc.iteratedFDeriv k)
  have h0 : HolderWith (2 * ⟨max B 0, le_max_right _ _⟩) 0 (iteratedFDeriv ℝ k f) := by
    intro x y
    have hd : dist (iteratedFDeriv ℝ k f x) (iteratedFDeriv ℝ k f y) ≤ 2 * max B 0 :=
      calc dist (iteratedFDeriv ℝ k f x) (iteratedFDeriv ℝ k f y)
          ≤ ‖iteratedFDeriv ℝ k f x‖ + ‖iteratedFDeriv ℝ k f y‖ := dist_le_norm_add_norm _ _
        _ ≤ max B 0 + max B 0 := add_le_add ((hB x).trans (le_max_left _ _))
            ((hB y).trans (le_max_left _ _))
        _ = 2 * max B 0 := by ring
    rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, eDist_nnDist, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, coe_nnDist]
    exact hd
  exact ⟨_, h0.of_le_of_le hL.holderWith (by simp) hα⟩

/-- The extensions of the profile: `F` odd in `x₁`, `F_θ` even in `x₁` and zero on the vertical
axis, both `C⁴`, equal to `ω̄` and `θ̄` on the closed upper half-plane. The approximation by
smooth data works on the whole plane, so it starts from these. Proof: extend across the
boundary with a `C⁴` extension, take the odd part in `x₁` for the vorticity and the even part
for the temperature, and subtract from the latter its values on the vertical axis. -/
theorem exists_profile_extensions {P : FrozenProfile} (hP : P.Spec) :
    ∃ F Fθ : ℝ^2 → ℝ, ContDiff ℝ 4 F ∧ ContDiff ℝ 4 Fθ ∧
      IsOddUnderCoordinateReflection 0 F ∧ IsEvenUnderCoordinateReflection 0 Fθ ∧
      (∀ x : ℝ^2, x 0 = 0 → Fθ x = 0) ∧
      EqOn F P.vorticity {x | 0 ≤ x 1} ∧ EqOn Fθ P.temperature {x | 0 ≤ x 1} := by
  obtain ⟨E, hE, hEeq⟩ :=
    exists_contDiff_extension_halfSpace (1 : Fin 2) 4 hP.vorticity_regular.contDiffOn
  obtain ⟨Eθ, hEθ, hEθeq⟩ :=
    exists_contDiff_extension_halfSpace (1 : Fin 2) 4 hP.temperature_regular.contDiffOn
  have hR : ContDiff ℝ 4 (coordinateReflection 0 : ℝ^2 → ℝ^2) :=
    (contDiff_coordinateReflection 0 ⊤).of_le (by simp)
  have hmem : ∀ x : ℝ^2, 0 ≤ x 1 → coordinateReflection 0 x ∈ {x : ℝ^2 | 0 ≤ x 1} :=
    fun x hx ↦ by
      change 0 ≤ coordinateReflection 0 x 1
      rwa [coordinateReflection_apply_of_ne 0 1 (by decide)]
  set Ev : ℝ^2 → ℝ := fun x ↦ (Eθ x + Eθ (coordinateReflection 0 x)) / 2 with hEv_def
  have hEv : ContDiff ℝ 4 Ev := (hEθ.add (hEθ.comp hR)).div_const 2
  have hEveven : ∀ x, Ev (coordinateReflection 0 x) = Ev x := fun x ↦ by
    simp only [hEv_def, coordinateReflection_involutive 0 x]
    ring
  have hEveq : EqOn Ev P.temperature {x | 0 ≤ x 1} := fun x hx ↦ by
    simp only [hEv_def, hEθeq hx, hEθeq (hmem x hx), hP.symmetric.temperature_even x hx]
    ring
  refine ⟨fun x ↦ (E x - E (coordinateReflection 0 x)) / 2, fun x ↦ Ev x - Ev (verticalProj x),
    (hE.sub (hE.comp hR)).div_const 2, hEv.sub (hEv.comp verticalProj.contDiff), fun x ↦ ?_,
    fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [coordinateReflection_involutive 0 x]
    ring
  · simp only [hEveven x, verticalProj_coordinateReflection x]
  · simp only [verticalProj_of_apply_zero hx, sub_self]
  · simp only [hEeq hx, hEeq (hmem x hx), hP.symmetric.vorticity_odd x hx]
    ring
  · have hv : verticalProj x ∈ {x : ℝ^2 | 0 ≤ x 1} := by
      change 0 ≤ verticalProj x 1
      simpa [verticalProj_apply] using hx
    simp only [hEveq hx, hEveq hv, hP.symmetric.temperature_axis _ (verticalProj_apply_zero x)
      (by simpa [verticalProj_apply] using hx), sub_zero]

/-- Decay bounds on the upper half-plane pass to a function equal to the profile on the closed
upper half-plane. -/
theorem decay_of_eqOn {F f : ℝ^2 → ℝ} (hFf : EqOn F f {x | 0 ≤ x 1}) {C α : ℝ} {k : ℕ}
    (hdec : ∀ i ≤ k, ∀ x ∈ upperHalfPlane,
      ‖iteratedFDeriv ℝ i f x‖ ≤ C * (1 + ‖x‖) ^ (α - i)) :
    ∀ i ≤ k, ∀ x ∈ upperHalfPlane, ‖iteratedFDeriv ℝ i F x‖ ≤ C * (1 + ‖x‖) ^ (α - i) := by
  intro i hi x hx
  have he : F =ᶠ[𝓝 x] f := Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx)
    fun y hy ↦ hFf (le_of_lt (show (0 : ℝ) < y 1 from hy))
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
  exact hdec i hi x hx

/-- The constant of a decay bound is nonnegative. -/
theorem nonneg_of_decay {f : ℝ^2 → ℝ} {C α : ℝ} {k : ℕ}
    (hdec : ∀ i ≤ k, ∀ x ∈ upperHalfPlane,
      ‖iteratedFDeriv ℝ i f x‖ ≤ C * (1 + ‖x‖) ^ (α - i)) : 0 ≤ C := by
  have hx : (EuclideanSpace.single 1 1 : ℝ^2) ∈ upperHalfPlane := by
    change (0 : ℝ) < (EuclideanSpace.single 1 1 : ℝ^2) 1
    simp
  have h := (norm_nonneg _).trans (hdec 0 (Nat.zero_le _) _ hx)
  exact (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos (by positivity) _)).1 h

/-- **Smooth compactly supported data in the class** (Part I, Theorems 3 and 4).
For every energy budget `ε > 0` there are smooth compactly supported data `(ω₀, θ₀)` with the
symmetry (Sym), admissible for every order `k` and every Hölder exponent `α ≤ 1`, with the
derivative `∂ₓω̄(0)` of the profile, whose Green stream function is a half-plane stream function
with square integrable velocity on the upper half-plane, and with initial energy
`E₄(ω₀ - ω̄, θ₀ₓ - θ̄ₓ, θ₀ᵧ - θ̄ᵧ) < ε`. Proof: approximate the extensions of the profile with
`exists_odd_data` and `exists_even_data` for a bound `δ` with `energyConstant · δ < ε`; the
errors agree with the perturbation on the upper half-plane, so the perturbation is a small
state and `energy₄_le_of_isSmallState` bounds its energy. -/
theorem exists_smooth_data {P : FrozenProfile} (hP : P.Spec) {ε : ℝ} (hε : 0 < ε) :
    ∃ ω₀ θ₀ : ℝ^2 → ℝ, ContDiff ℝ ∞ ω₀ ∧ ContDiff ℝ ∞ θ₀ ∧ HasCompactSupport ω₀ ∧
      HasCompactSupport θ₀ ∧ IsSymmetricData ω₀ θ₀ ∧
      (∀ (k : ℕ) (α : ℝ≥0), α ≤ 1 → IsAdmissibleData k α ω₀ θ₀) ∧
      xDerivAtOrigin ω₀ = xDerivAtOrigin P.vorticity ∧
      IsHalfPlaneStream ω₀ (halfSpaceGreenPotential ω₀) ∧
      MemLp (planarStreamVelocity (halfSpaceGreenPotential ω₀)) 2
        (volume.restrict upperHalfPlane) ∧
      energy₄ (initialPerturbation P ω₀ θ₀) (initialPerturbation P ω₀ θ₀) <
        ENNReal.ofReal ε := by
  obtain ⟨F, Fθ, hF, hFθ, hFodd, hFθeven, hFθaxis, hFeq, hFθeq⟩ := exists_profile_extensions hP
  obtain ⟨C, hC⟩ := hP.vorticity_decay
  obtain ⟨Cθ, hCθ⟩ := hP.temperature_decay
  have hα := hP.farFieldExponent_mem
  set δ : ℝ := ε / (2 * (|energyConstant| + 1)) with hδ_def
  have hδ : 0 < δ := by positivity
  have hEδ : energyConstant * δ < ε := by
    have h1 : energyConstant * δ ≤ |energyConstant| * δ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hδ.le
    have h2 : |energyConstant| * δ < ε := by
      have := abs_nonneg energyConstant
      rw [hδ_def, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hdecF := decay_of_eqOn hFeq (k := 1) fun i hi ↦ hC i (by omega)
  have hdecθ := decay_of_eqOn hFθeq (k := 2) fun i hi ↦ hCθ i (by omega)
  obtain ⟨ω₀, hω₀, hω₀c, hω₀odd, hω₀x, hω₀jet, hω₀mixed⟩ :=
    exists_odd_data hF hFodd (nonneg_of_decay hdecF) (by linarith [hα.2]) hdecF hδ
  obtain ⟨θ₀, hθ₀, hθ₀c, hθ₀even, hθ₀axis, hθ₀jet₀, hθ₀jet₁, hθ₀mixed⟩ :=
    exists_even_data hFθ hFθeven hFθaxis (nonneg_of_decay hdecθ) (by linarith [hα.2]) hdecθ hδ
  have hsym : IsSymmetricData ω₀ θ₀ :=
    ⟨fun x _ ↦ hω₀odd x, fun x _ ↦ hθ₀even x, fun x hx _ ↦ hθ₀axis x hx⟩
  have hodd' : IsTangentiallyOdd ω₀ := fun x _ ↦ hω₀odd x
  have hstream := isHalfPlaneStream_halfSpaceGreenPotential (hω₀.of_le (by simp)) hω₀c hodd'
  -- equality with the profile near the points of the upper half-plane
  have hnear : ∀ x ∈ upperHalfPlane, (fun z ↦ ω₀ z - F z) =ᶠ[𝓝 x]
      (fun z ↦ ω₀ z - P.vorticity z) := fun x hx ↦
    Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) fun y hy ↦ by
      simp only [hFeq (le_of_lt (show (0 : ℝ) < y 1 from hy))]
  have hnearθ : ∀ x ∈ upperHalfPlane, (fun z ↦ θ₀ z - Fθ z) =ᶠ[𝓝 x]
      (fun z ↦ θ₀ z - P.temperature z) := fun x hx ↦
    Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) fun y hy ↦ by
      simp only [hFθeq (le_of_lt (show (0 : ℝ) < y 1 from hy))]
  have hf4 : ContDiff ℝ 4 (fun z ↦ ω₀ z - F z) := (hω₀.of_le (by simp)).sub hF
  have hg4 : ContDiff ℝ 4 (fun z ↦ θ₀ z - Fθ z) := (hθ₀.of_le (by simp)).sub hFθ
  have hstate : IsSmallState δ (initialPerturbation P ω₀ θ₀) := by
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i
      · change IsSmallJet (1 / 4) δ (fun x ↦ ω₀ x - P.vorticity x)
        exact hω₀jet.congr fun x hx ↦ (hnear x hx).eq_of_nhds
      · change IsSmallJet (1 / 2) δ (PerturbationState.ofScalars (fun x ↦ ω₀ x - P.vorticity x)
          (fun x ↦ θ₀ x - P.temperature x)).eta
        exact hθ₀jet₀.congr fun x hx ↦ ((hnearθ x hx).partialDeriv 0).eq_of_nhds.trans
          (PerturbationState.ofScalars_eta_eqOn _ _ hx).symm
      · change IsSmallJet (1 / 2) δ (PerturbationState.ofScalars (fun x ↦ ω₀ x - P.vorticity x)
          (fun x ↦ θ₀ x - P.temperature x)).xi
        exact hθ₀jet₁.congr fun x hx ↦ ((hnearθ x hx).partialDeriv 1).eq_of_nhds.trans
          (PerturbationState.ofScalars_xi_eqOn _ _ hx).symm
    · have h3 : ContDiff ℝ 3 (∂[0] (fun z ↦ θ₀ z - Fθ z)) := hg4.partialDeriv 0
      have h2 : ContDiff ℝ 2 (∂[1] (∂[0] (fun z ↦ θ₀ z - Fθ z))) := h3.partialDeriv 1
      have h1 : ContDiff ℝ 1 (∂[0] (∂[1] (∂[0] (fun z ↦ θ₀ z - Fθ z)))) := h2.partialDeriv 0
      change mixedDerivAtOrigin (PerturbationState.ofScalars (fun x ↦ ω₀ x - P.vorticity x)
        (fun x ↦ θ₀ x - P.temperature x)).eta = 0
      rw [mixedDerivAtOrigin_congr (PerturbationState.ofScalars_eta_eqOn _ _)]
      change originLimit (∂[0] (∂[1] (∂[0] (fun x ↦ θ₀ x - P.temperature x)))) = 0
      rw [originLimit_eq_of_eqOn (fun x hx ↦
        ((((hnearθ x hx).partialDeriv 0).partialDeriv 1).partialDeriv 0).eq_of_nhds.symm)
        h1.continuous.continuousAt]
      exact hθ₀mixed
    · have h3 : ContDiff ℝ 3 (∂[1] (fun z ↦ ω₀ z - F z)) := hf4.partialDeriv 1
      have h2 : ContDiff ℝ 2 (∂[0] (∂[1] (fun z ↦ ω₀ z - F z))) := h3.partialDeriv 0
      change originLimit (∂[0] (∂[1] (fun x ↦ ω₀ x - P.vorticity x))) = 0
      rw [originLimit_eq_of_eqOn (fun x hx ↦
        (((hnear x hx).partialDeriv 1).partialDeriv 0).eq_of_nhds.symm)
        h2.continuous.continuousAt]
      exact hω₀mixed
  refine ⟨ω₀, θ₀, hω₀, hθ₀, hω₀c, hθ₀c, hsym, fun k α hα1 ↦
    ⟨isHolderClass_of_hasCompactSupport hω₀ hω₀c k hα1,
      isHolderClass_of_hasCompactSupport hθ₀ hθ₀c (k + 1) hα1, hsym, hω₀c, hθ₀c⟩, ?_, hstream,
    hstream.memLp_planarStreamVelocity (hω₀.of_le (by simp)) hω₀c hodd',
    (energy₄_le_of_isSmallState hstate).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 hEδ)⟩
  have hF3 : ContDiff ℝ 3 (∂[0] F) := hF.partialDeriv 0
  have hω₀1 : ContDiff ℝ ∞ (∂[0] ω₀) := hω₀.partialDeriv 0
  have hFx : ContinuousAt (∂[0] F) 0 := hF3.continuous.continuousAt
  change originLimit (∂[0] ω₀) = originLimit (∂[0] P.vorticity)
  rw [originLimit_eq_of_eqOn (fun _ _ ↦ rfl) hω₀1.continuous.continuousAt,
    originLimit_eq_of_eqOn (h := ∂[0] F) (fun x hx ↦ ?_) hFx, hω₀x]
  have he : F =ᶠ[𝓝 x] P.vorticity := Filter.eventuallyEq_of_mem
    (isOpen_upperHalfPlane.mem_nhds hx) fun y hy ↦ hFeq (le_of_lt (show (0 : ℝ) < y 1 from hy))
  exact (he.partialDeriv 0).eq_of_nhds.symm

/-- The data of Theorem 1 are admissible data of Theorem 4 for every order `k` and every
`α ≤ 1`. -/
theorem IsBlowupData.isAdmissibleData {P : FrozenProfile} {ω₀ θ₀ : ℝ^2 → ℝ}
    (h : IsBlowupData P ω₀ θ₀) (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1) : IsAdmissibleData k α ω₀ θ₀ :=
  ⟨isHolderClass_of_hasCompactSupport h.vorticity_smooth h.vorticity_compact k hα,
    isHolderClass_of_hasCompactSupport h.temperature_smooth h.temperature_compact (k + 1) hα,
    h.symmetric, h.vorticity_compact, h.temperature_compact⟩

/-- The family of data of Theorem 1 is nonempty: `exists_smooth_data` with the budget `E_*`. -/
theorem exists_isBlowupData {P : FrozenProfile} (hP : P.Spec) :
    ∃ ω₀ θ₀ : ℝ^2 → ℝ, IsBlowupData P ω₀ θ₀ := by
  obtain ⟨ω₀, θ₀, hω₀, hθ₀, hω₀c, hθ₀c, hsym, -, -, -, -, hE⟩ :=
    exists_smooth_data hP (show (0 : ℝ) < energyThreshold by norm_num [energyThreshold])
  exact ⟨ω₀, θ₀, hω₀, hθ₀, hω₀c, hθ₀c, hsym, hE⟩

end Boussinesq.BoundaryBlowup
