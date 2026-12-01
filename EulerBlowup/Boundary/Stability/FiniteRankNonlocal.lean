/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankNonlocalFar
public import EulerBlowup.Boundary.Stability.CouplingTail
public import EulerBlowup.Boundary.Stability.CouplingIdentity

/-!
# The corrected nonlocal part of the finite-rank comparison

## Motivation

The nonlocal part of the operator difference on `Ŵ₂` compares the transport of the truncated
profile by the 3D velocity of `Ŵ₂` with the transport of the untruncated profile by its planar
velocity. Which part of this difference comes from the two velocities, and which from the
truncation? (step 4 of the Euler outline, the operators of `Ŵ₂` in Part I, Section 6.4.9;
questions `bb-steps` and `bb-euler`)

## The idea

On the open upper half-plane the corrected nonlocal part with the streams `φ` (3D, at the scale
`c`) and `ψ` (planar) splits into two terms. The first is the transport of the truncated profile
`Q` by `u(φ) - ∇^⊥ψ` with the strain difference `s = u_x(φ)(0) - c_ω(ψ)`
(`profileTransportDifference`, with the jets `s D²ₖW̄(0)`). The second is the truncation tails
transported by the planar velocity of `ψ` with its own strain `c_ω(ψ)`: these are the coupling
tails `couplingTail` with the strain `c_ω(ψ)` in place of the 3D strain, that is, with the stream
`strainStream (c_ω(ψ))` of the pure strain flow, whose 3D strain is `c_ω(ψ)`. The identity is
the product rule for the transports and the symmetry of the second derivatives.

## Main results

* `strainStream` (definition) and `rescaledStrain_strainStream`: the stream `-a x₀ x₁` of the
  strain flow `a (x₀, -x₁)`, and its 3D strain at every scale, which is `a` (all `a` and `c`).
* `correctedNonlocalDifference_omega_eq_add`, `correctedNonlocalDifference_eta_eq_add`,
  `correctedNonlocalDifference_xi_eq_add`: the split of the three components of the corrected
  nonlocal part at a point of the open upper half-plane; for `η` and `ξ` the components of
  `u(φ)` are differentiable at the point, or the point lies beyond `2ν` (all profiles with
  `P.Spec`, all truncation cutoffs, all streams `φ` and all `C²` streams `ψ`).

## Relations

The corrected nonlocal part is `correctedNonlocalDifference` (`FiniteRankComparison.lean`), the
transport difference `profileTransportDifference` is defined in `FiniteRankNonlocalFar.lean`,
and the tails `couplingTail` in `CouplingTerms.lean`, with `temperatureTail` and `vorticityTail`
of `ResidualTailTerms.lean`. The strain-free velocity near a point is
`strainFreeVelocity_eventuallyEq` (`CouplingIdentity.lean`).

`SplitHistory.exists_isComponentBounded_correctedNonlocalDifference` (`FiniteRankEstimate.lean`)
uses the three identities and `rescaledStrain_strainStream` to bound the corrected nonlocal part
on `Ŵ₂` by the bounds of the transport difference and of the tails. No other module uses them.

## What stays open

Nothing in this module: it proves identities, with no constant.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.4.9.
-/

@[expose] public noncomputable section

open PDE (advectiveDerivative_eq_sum_mul_partialDeriv partialDeriv_add partialDeriv_congr_nhds
  partialDeriv_const_smul partialDeriv_coord partialDeriv_mul partialDeriv_neg
  partialDeriv_partialDeriv_comm_at partialDeriv_sub)

open PDE (partialDeriv_const)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open PDE (advectiveDerivative partialDerivWithin)
open SobolevSpace.Approximation (radialCutoff)
open scoped Topology

set_option linter.missingDocs true

/-! ### The stream of a strain flow -/

/-- **The stream of the strain flow** `a (x₀, -x₁)`: `-a x₀ x₁`, whose planar velocity
`∇^⊥(-a x₀ x₁)` is the strain flow (its rescaled velocity is not). -/
def strainStream (a : ℝ) (y : ℝ^2) : ℝ :=
  -a * y 0 * y 1

/-- The partial derivatives of `-a y₀ y₁` with respect to the coordinates. -/
private theorem partialDeriv_strainStream (a : ℝ) (y : ℝ^2) (k : Fin 2) :
    (∂[k] (strainStream a)) y = -a * ((if k = 0 then 1 else 0) * y 1 + y 0 *
      (if k = 1 then 1 else 0)) := by
  have c0 := differentiableAt_apply_coord 0 y
  have c1 := differentiableAt_apply_coord 1 y
  change (∂[k] fun z : ℝ^2 ↦ -a * z 0 * z 1) y = _
  rw [partialDeriv_mul (c0.const_mul (-a)) c1]
  have e : (∂[k] fun z : ℝ^2 ↦ -a * z 0) y = -a * (∂[k] fun z : ℝ^2 ↦ z 0) y :=
    partialDeriv_const_smul (i := k) (f := fun z : ℝ^2 ↦ z 0) (x := y) (-a)
  rw [e, partialDeriv_coord, partialDeriv_coord]
  ring

/-- The 3D strain of the stream of a strain flow at any scale is its strain. -/
theorem rescaledStrain_strainStream (c a : ℝ) : rescaledStrain c (strainStream a) = a := by
  have c0 := differentiableAt_apply_coord 0
  have c1 := differentiableAt_apply_coord 1
  have e : (fun y ↦ rescaledVelocity c (strainStream a) y 0) =
      fun y ↦ a * y 0 + c / radius c y * (-a * y 0 * y 1) := by
    funext y
    simp only [rescaledVelocity, Matrix.cons_val_zero, PiLp.toLp_apply,
      partialDeriv_strainStream, strainStream]
    simp
  have hw : DifferentiableAt ℝ (radius c) 0 :=
    (differentiableAt_const _).sub ((differentiableAt_const _).mul (c1 0))
  have hw0 : radius c 0 ≠ 0 := by
    rw [radius]; simp
  have hr : DifferentiableAt ℝ (fun y : ℝ^2 ↦ c / radius c y) 0 := by
    simp only [div_eq_mul_inv]
    exact (differentiableAt_const c).mul (hw.inv hw0)
  have hq : DifferentiableAt ℝ (fun y : ℝ^2 ↦ -a * y 0 * y 1) 0 :=
    ((c0 0).const_mul (-a)).mul (c1 0)
  have hq' : (∂[0] fun y : ℝ^2 ↦ -a * y 0 * y 1) 0 = 0 := by
    change (∂[0] (strainStream a)) 0 = 0
    rw [partialDeriv_strainStream]
    simp
  have ha : (∂[0] fun y : ℝ^2 ↦ a * y 0) 0 = a := by
    have e2 : (∂[0] fun z : ℝ^2 ↦ a * z 0) 0 = a * (∂[0] fun z : ℝ^2 ↦ z 0) 0 :=
      partialDeriv_const_smul (i := 0) (f := fun z : ℝ^2 ↦ z 0) (x := 0) a
    rw [e2, partialDeriv_coord]
    simp
  have hm : DifferentiableAt ℝ (fun y : ℝ^2 ↦ c / radius c y * (-a * y 0 * y 1)) 0 :=
    hr.mul hq
  have ha' : DifferentiableAt ℝ (fun y : ℝ^2 ↦ a * y 0) 0 := (c0 0).const_mul a
  rw [rescaledStrain, e, partialDeriv_add ha' hm, partialDeriv_mul hr hq, ha, hq']
  simp


/-! ### The split of the corrected nonlocal part -/

section Split

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν c : ℝ} {φ ψ : ℝ^2 → ℝ}

/-- The product rule for `a f + b g`. -/
private theorem partialDeriv_mul_add_mul {a b f g : ℝ^2 → ℝ} {x : ℝ^2}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (k : Fin 2) :
    (∂[k] fun y ↦ a y * f y + b y * g y) x =
      (∂[k] a) x * f x + a x * (∂[k] f) x + ((∂[k] b) x * g x + b x * (∂[k] g) x) := by
  rw [partialDeriv_add (f := fun y ↦ a y * f y) (g := fun y ↦ b y * g y) (ha.mul hf)
    (hb.mul hg), partialDeriv_mul ha hf, partialDeriv_mul hb hg]

/-- **The derivative of the 3D transport of the truncated temperature** at a point of the open
upper half-plane where the components of `u` are differentiable or beyond `2ν` (where `θ̄₀`
vanishes near the point): the product rule. -/
private theorem partialDeriv_advectiveDerivative_truncated (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) (hν : 0 < ν) (u : ℝ^2 → ℝ^2) {x : ℝ^2} (hx : x ∈ upperHalfPlane)
    (hu : (∀ j, DifferentiableAt ℝ (fun z ↦ u z j) x) ∨ 2 * ν < ‖x‖) (k : Fin 2) :
    (∂[k] (advectiveDerivative u (truncatedProfile P χ ν).2)) x =
      (∂[k] fun z ↦ u z 0) x * (∂[0] (truncatedProfile P χ ν).2) x +
        u x 0 * (∂[k] (∂[0] (truncatedProfile P χ ν).2)) x +
        ((∂[k] fun z ↦ u z 1) x * (∂[1] (truncatedProfile P χ ν).2) x +
          u x 1 * (∂[k] (∂[1] (truncatedProfile P χ ν).2)) x) := by
  have e : advectiveDerivative u (truncatedProfile P χ ν).2 = fun y ↦
      u y 0 * (∂[0] (truncatedProfile P χ ν).2) y +
        u y 1 * (∂[1] (truncatedProfile P χ ν).2) y := by
    funext y; simp only [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two]
  rcases hu with hu | hfar
  · have hQ : ContDiffAt ℝ 4 (truncatedProfile P χ ν).2 x :=
      (contDiffOn_truncatedProfile_snd hP hχ hν).contDiffAt
        (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx)
    have dQ : ∀ j : Fin 2, DifferentiableAt ℝ (∂[j] (truncatedProfile P χ ν).2) x := fun j ↦
      (hQ.partialDeriv j (k := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [e, partialDeriv_mul_add_mul (hu 0) (hu 1) (dQ 0) (dQ 1)]
  · obtain ⟨-, -, h2, h3⟩ := truncatedProfile_derivatives_eq_zero (P := P) hχ hν x hfar
    have hz : advectiveDerivative u (truncatedProfile P χ ν).2 =ᶠ[𝓝 x] fun _ ↦ 0 := by
      rw [e]
      filter_upwards [h2 0, h2 1] with y e0 e1
      rw [e0, e1]; ring
    rw [partialDeriv_congr_nhds k hz, partialDeriv_const, (h2 0).self_of_nhds, (h2 1).self_of_nhds,
      (h3 0 k).self_of_nhds, (h3 1 k).self_of_nhds]
    ring

/-- **The vorticity component of the split**: on the open upper half-plane,
`N_ω = T_ω + couplingTail_ω` with the strain `c_ω(ψ)` in the tail. With the two other components
it separates the difference of the velocities from the truncation in the corrected nonlocal
part. Proof: `ω̄₀ = ω̄ + (ω̄₀ - ω̄)` in the planar transport, and the strain-free velocity of `ψ`
near the point. -/
theorem correctedNonlocalDifference_omega_eq_add (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) {x : ℝ^2} (hx : x ∈ upperHalfPlane) :
    (correctedNonlocalDifference P (truncatedProfile P χ ν) c φ ψ).component 0 x =
      profileTransportDifference P χ ν (rescaledVelocity c φ) (planarStreamVelocity ψ)
          (rescaledStrain c φ - streamStrain ψ)
          (fun k ↦ (rescaledStrain c φ - streamStrain ψ) * P.state.originJet k) 0 x +
        (couplingTail P χ ν c (strainStream (streamStrain ψ)) ψ).component 0 x := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  have hQ : DifferentiableAt ℝ (truncatedProfile P χ ν).1 x :=
    ((contDiffOn_truncatedProfile_fst hP hχ hν).contDiffAt hH).differentiableAt (by norm_num)
  have hω : DifferentiableAt ℝ P.vorticity x :=
    (hP.vorticity_regular.contDiffOn.contDiffAt hH).differentiableAt (by norm_num)
  have hT : ∀ k : Fin 2, (∂[k] (vorticityTail P χ ν)) x =
      (∂[k] (truncatedProfile P χ ν).1) x - (∂[k] P.vorticity) x := fun k ↦ by
    rw [vorticityTail_eq, partialDeriv_sub hQ hω]
  have hv : vorticityTail P χ ν x = (truncatedProfile P χ ν).1 x - P.vorticity x :=
    congrFun (vorticityTail_eq P χ ν) x
  obtain ⟨hBu, hBv⟩ := strainFreeVelocity_eventuallyEq (ψ := ψ) hx
  rw [correctedNonlocalDifference_component]
  simp only [PerturbationState.component_zero, nonlocalDifference, couplingTail,
    profileTransportDifference, Matrix.cons_val_zero, advectiveDerivative_eq_sum_mul_partialDeriv,
    Fin.sum_univ_two, transportTerm, PDE.partialDerivWithin_of_mem_nhds _ hH,
    rescaledStrain_strainStream, hBu.self_of_nhds, hBv.self_of_nhds,
    planarStreamVelocity_apply_zero, planarStreamVelocity_apply_one, hT 0, hT 1, hv]
  ring

/-- The facts at a point of the open upper half-plane used in the temperature components of the
split: the regularity of the profile, of `θ̄₀` and of `ψ`, the derivatives of the temperature tail
near the point, and the transport of the tail by the strain-free velocity of `ψ`. -/
private theorem split_facts (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 0 < ν)
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 ≤ y 1}) {x : ℝ^2} (hx : x ∈ upperHalfPlane) :
    (∀ k : Fin 2, DifferentiableAt ℝ (∂[k] P.temperature) x) ∧
      (∀ k : Fin 2, DifferentiableAt ℝ (∂[k] (truncatedProfile P χ ν).2) x) ∧
      (∀ k : Fin 2, DifferentiableAt ℝ (∂[k] ψ) x) ∧
      (∀ k : Fin 2, DifferentiableAt ℝ (∂[k] (temperatureTail P χ ν)) x) ∧
      (∀ k l : Fin 2, (∂[l] (∂[k] (temperatureTail P χ ν))) x =
        (∂[l] (∂[k] (truncatedProfile P χ ν).2)) x - (∂[l] (∂[k] P.temperature)) x) ∧
      (∀ k : Fin 2, (∂[k] (temperatureTail P χ ν)) x =
        (∂[k] (truncatedProfile P χ ν).2) x - (∂[k] P.temperature) x) ∧
      (∂[1] (∂[0] (temperatureTail P χ ν))) x = (∂[0] (∂[1] (temperatureTail P χ ν))) x ∧
      (∂[1] (∂[0] P.temperature)) x = (∂[0] (∂[1] P.temperature)) x ∧
      (∂[1] (∂[0] (truncatedProfile P χ ν).2)) x = (∂[0] (∂[1] (truncatedProfile P χ ν).2)) x ∧
      (∂[1] (∂[0] ψ)) x = (∂[0] (∂[1] ψ)) x ∧
      transportTerm (strainFreeVelocity ψ .u) (strainFreeVelocity ψ .v) (temperatureTail P χ ν)
        =ᶠ[𝓝 x] fun y ↦ (-(∂[1] ψ) y - streamStrain ψ * y 0) * (∂[0] (temperatureTail P χ ν)) y +
          ((∂[0] ψ) y + streamStrain ψ * y 1) * (∂[1] (temperatureTail P χ ν)) y := by
  have hn : ∀ y ∈ upperHalfPlane, {z : ℝ^2 | 0 ≤ z 1} ∈ 𝓝 y := fun y hy ↦
    FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
  have hθ : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 4 P.temperature y := fun y hy ↦
    hP.temperature_regular.contDiffOn.contDiffAt (hn y hy)
  have hQ : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 4 (truncatedProfile P χ ν).2 y := fun y hy ↦
    (contDiffOn_truncatedProfile_snd hP hχ hν).contDiffAt (hn y hy)
  have hTe : temperatureTail P χ ν = fun y ↦
      (truncatedProfile P χ ν).2 y - (truncationLevel P ν + P.temperature y) :=
    temperatureTail_eq P χ ν
  have hT : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 4 (temperatureTail P χ ν) y := fun y hy ↦ by
    rw [hTe]; exact (hQ y hy).sub (contDiffAt_const.add (hθ y hy))
  have hψc : ContDiffAt ℝ 2 ψ x := hψ.contDiffAt (hn x hx)
  have d1 : ∀ (f : ℝ^2 → ℝ) (y : ℝ^2), ContDiffAt ℝ 4 f y → ∀ k : Fin 2,
      DifferentiableAt ℝ (∂[k] f) y := fun f y hf k ↦
    (hf.partialDeriv k (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have hTd : ∀ k : Fin 2, ∂[k] (temperatureTail P χ ν) =ᶠ[𝓝 x]
      fun y ↦ (∂[k] (truncatedProfile P χ ν).2) y - (∂[k] P.temperature) y := by
    intro k
    filter_upwards [isOpen_upperHalfPlane.mem_nhds hx] with y hy
    rw [hTe, partialDeriv_sub (g := fun z ↦ truncationLevel P ν + P.temperature z)
      ((hQ y hy).differentiableAt (by norm_num))
      ((differentiableAt_const _).add ((hθ y hy).differentiableAt (by norm_num))),
      partialDeriv_add (differentiableAt_const _) ((hθ y hy).differentiableAt (by norm_num)),
      partialDeriv_const, zero_add]
  obtain ⟨hBu, hBv⟩ := strainFreeVelocity_eventuallyEq (ψ := ψ) hx
  refine ⟨d1 _ x (hθ x hx), d1 _ x (hQ x hx), fun k ↦
    (hψc.partialDeriv k (k := 1) (by norm_num)).differentiableAt (by norm_num),
    d1 _ x (hT x hx), fun k l ↦ ?_, fun k ↦ (hTd k).self_of_nhds,
    (partialDeriv_partialDeriv_comm_at 0 1 ((hT x hx).of_le (by norm_num))).symm,
    (partialDeriv_partialDeriv_comm_at 0 1 ((hθ x hx).of_le (by norm_num))).symm,
    (partialDeriv_partialDeriv_comm_at 0 1 ((hQ x hx).of_le (by norm_num))).symm,
    (partialDeriv_partialDeriv_comm_at 0 1 hψc).symm, ?_⟩
  · rw [partialDeriv_congr_nhds l (hTd k), partialDeriv_sub (d1 _ x (hQ x hx) k)
      (d1 _ x (hθ x hx) k)]
  · filter_upwards [isOpen_upperHalfPlane.mem_nhds hx, hBu, hBv] with y hy hu hv
    simp only [transportTerm, PDE.partialDerivWithin_of_mem_nhds _ (hn y hy), hu, hv]

/-- **The `η` component of the split**: on the open upper half-plane, where the components of
`u(φ)` are differentiable or beyond `2ν`, `N_η = T_η + couplingTail_η` with the strain `c_ω(ψ)`
in the tail. Proof: the product rule for the `x`-derivatives of the three transports of the
temperatures, and the symmetry of the second derivatives. -/
theorem correctedNonlocalDifference_eta_eq_add (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hψ : ContDiffOn ℝ 2 ψ {y | 0 ≤ y 1}) {x : ℝ^2} (hx : x ∈ upperHalfPlane)
    (hu : (∀ j, DifferentiableAt ℝ (fun z ↦ rescaledVelocity c φ z j) x) ∨ 2 * ν < ‖x‖) :
    (correctedNonlocalDifference P (truncatedProfile P χ ν) c φ ψ).component 1 x =
      profileTransportDifference P χ ν (rescaledVelocity c φ) (planarStreamVelocity ψ)
          (rescaledStrain c φ - streamStrain ψ)
          (fun k ↦ (rescaledStrain c φ - streamStrain ψ) * P.state.originJet k) 1 x +
        (couplingTail P χ ν c (strainStream (streamStrain ψ)) ψ).component 1 x := by
  obtain ⟨dθ, dQ, dψ, dT, eTT, eT, sT, sθ, sQ, sψ, tT⟩ := split_facts hP hχ hν hψ hx
  -- the derivatives of the planar velocity of `ψ` and of its strain-free velocity at `x`
  have c0 := differentiableAt_apply_coord 0 x
  have c1 := differentiableAt_apply_coord 1 x
  have dn : DifferentiableAt ℝ (fun y ↦ -(∂[1] ψ) y) x := (dψ 1).neg
  have du : DifferentiableAt ℝ (fun y ↦ -(∂[1] ψ) y - streamStrain ψ * y 0) x :=
    dn.sub (c0.const_mul _)
  have dv : DifferentiableAt ℝ (fun y ↦ (∂[0] ψ) y + streamStrain ψ * y 1) x :=
    (dψ 0).add (c1.const_mul _)
  have hw : advectiveDerivative (planarStreamVelocity ψ) P.temperature = fun y ↦
      -(∂[1] ψ) y * (∂[0] P.temperature) y + (∂[0] ψ) y * (∂[1] P.temperature) y := by
    funext y
    simp only [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two,
      planarStreamVelocity_apply_zero, planarStreamVelocity_apply_one]
  have ew0 : (∂[0] fun y ↦ planarStreamVelocity ψ y 0) x = -(∂[0] (∂[1] ψ)) x := by
    rw [show (fun y ↦ planarStreamVelocity ψ y 0) = fun y ↦ -(∂[1] ψ) y from
      funext fun y ↦ planarStreamVelocity_apply_zero _ y]
    exact partialDeriv_neg
  have ew1 : (∂[0] fun y ↦ planarStreamVelocity ψ y 1) x = (∂[0] (∂[0] ψ)) x := by
    rw [show (fun y ↦ planarStreamVelocity ψ y 1) = ∂[0] ψ from
      funext fun y ↦ planarStreamVelocity_apply_one _ y]
  have eu0 : (∂[0] fun y ↦ -(∂[1] ψ) y - streamStrain ψ * y 0) x =
      -(∂[0] (∂[1] ψ)) x - streamStrain ψ := by
    rw [partialDeriv_sub dn (c0.const_mul _)]
    have h1 : (∂[0] fun y ↦ -(∂[1] ψ) y) x = -(∂[0] (∂[1] ψ)) x := partialDeriv_neg
    have h2 : (∂[0] fun z : ℝ^2 ↦ streamStrain ψ * z 0) x =
        streamStrain ψ * (∂[0] fun z : ℝ^2 ↦ z 0) x :=
      partialDeriv_const_smul (i := 0) (f := fun z : ℝ^2 ↦ z 0) (x := x) _
    rw [h1, h2, partialDeriv_coord]; simp
  have ev0 : (∂[0] fun y ↦ (∂[0] ψ) y + streamStrain ψ * y 1) x = (∂[0] (∂[0] ψ)) x := by
    rw [partialDeriv_add (dψ 0) (c1.const_mul _)]
    have h2 : (∂[0] fun z : ℝ^2 ↦ streamStrain ψ * z 1) x =
        streamStrain ψ * (∂[0] fun z : ℝ^2 ↦ z 1) x :=
      partialDeriv_const_smul (i := 0) (f := fun z : ℝ^2 ↦ z 1) (x := x) _
    rw [h2, partialDeriv_coord]; simp
  -- the product rule in the three transports, then algebra
  rw [correctedNonlocalDifference_component]
  simp only [PerturbationState.component_one, nonlocalDifference, couplingTail,
    profileTransportDifference, Matrix.cons_val_one, Matrix.cons_val_zero,
    rescaledStrain_strainStream]
  rw [partialDeriv_advectiveDerivative_truncated hP hχ hν _ hx hu 0, hw,
    partialDeriv_mul_add_mul dn (dψ 0) (dθ 0) (dθ 1) 0, partialDeriv_congr_nhds 0 tT,
    partialDeriv_mul_add_mul du dv (dT 0) (dT 1) 0, eu0, ev0, ew0, ew1,
    eTT 0 0, eTT 1 0, eT 0, eT 1, sT, eTT 1 0]
  have h1 : (∂[0] fun y ↦ -(∂[1] ψ) y) x = -(∂[0] (∂[1] ψ)) x := partialDeriv_neg
  rw [h1]
  simp only [planarStreamVelocity_apply_zero, planarStreamVelocity_apply_one]
  ring

/-- **The `ξ` component of the split**: on the open upper half-plane, where the components of
`u(φ)` are differentiable or beyond `2ν`, `N_ξ = T_ξ + couplingTail_ξ` with the strain `c_ω(ψ)`
in the tail. Proof: as for the `η` component, with the `y`-derivatives. -/
theorem correctedNonlocalDifference_xi_eq_add (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hψ : ContDiffOn ℝ 2 ψ {y | 0 ≤ y 1}) {x : ℝ^2} (hx : x ∈ upperHalfPlane)
    (hu : (∀ j, DifferentiableAt ℝ (fun z ↦ rescaledVelocity c φ z j) x) ∨ 2 * ν < ‖x‖) :
    (correctedNonlocalDifference P (truncatedProfile P χ ν) c φ ψ).component 2 x =
      profileTransportDifference P χ ν (rescaledVelocity c φ) (planarStreamVelocity ψ)
          (rescaledStrain c φ - streamStrain ψ)
          (fun k ↦ (rescaledStrain c φ - streamStrain ψ) * P.state.originJet k) 2 x +
        (couplingTail P χ ν c (strainStream (streamStrain ψ)) ψ).component 2 x := by
  obtain ⟨dθ, dQ, dψ, dT, eTT, eT, sT, sθ, sQ, sψ, tT⟩ := split_facts hP hχ hν hψ hx
  have c0 := differentiableAt_apply_coord 0 x
  have c1 := differentiableAt_apply_coord 1 x
  have dn : DifferentiableAt ℝ (fun y ↦ -(∂[1] ψ) y) x := (dψ 1).neg
  have du : DifferentiableAt ℝ (fun y ↦ -(∂[1] ψ) y - streamStrain ψ * y 0) x :=
    dn.sub (c0.const_mul _)
  have dv : DifferentiableAt ℝ (fun y ↦ (∂[0] ψ) y + streamStrain ψ * y 1) x :=
    (dψ 0).add (c1.const_mul _)
  have hw : advectiveDerivative (planarStreamVelocity ψ) P.temperature = fun y ↦
      -(∂[1] ψ) y * (∂[0] P.temperature) y + (∂[0] ψ) y * (∂[1] P.temperature) y := by
    funext y
    simp only [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two,
      planarStreamVelocity_apply_zero, planarStreamVelocity_apply_one]
  have h1 : (∂[1] fun y ↦ -(∂[1] ψ) y) x = -(∂[1] (∂[1] ψ)) x := partialDeriv_neg
  have ew0 : (∂[1] fun y ↦ planarStreamVelocity ψ y 0) x = -(∂[1] (∂[1] ψ)) x := by
    rw [show (fun y ↦ planarStreamVelocity ψ y 0) = fun y ↦ -(∂[1] ψ) y from
      funext fun y ↦ planarStreamVelocity_apply_zero _ y]
    exact h1
  have ew1 : (∂[1] fun y ↦ planarStreamVelocity ψ y 1) x = (∂[1] (∂[0] ψ)) x := by
    rw [show (fun y ↦ planarStreamVelocity ψ y 1) = ∂[0] ψ from
      funext fun y ↦ planarStreamVelocity_apply_one _ y]
  have eu1 : (∂[1] fun y ↦ -(∂[1] ψ) y - streamStrain ψ * y 0) x = -(∂[1] (∂[1] ψ)) x := by
    rw [partialDeriv_sub dn (c0.const_mul _)]
    have h2 : (∂[1] fun z : ℝ^2 ↦ streamStrain ψ * z 0) x =
        streamStrain ψ * (∂[1] fun z : ℝ^2 ↦ z 0) x :=
      partialDeriv_const_smul (i := 1) (f := fun z : ℝ^2 ↦ z 0) (x := x) _
    rw [h1, h2, partialDeriv_coord]; simp
  have ev1 : (∂[1] fun y ↦ (∂[0] ψ) y + streamStrain ψ * y 1) x =
      (∂[1] (∂[0] ψ)) x + streamStrain ψ := by
    rw [partialDeriv_add (dψ 0) (c1.const_mul _)]
    have h2 : (∂[1] fun z : ℝ^2 ↦ streamStrain ψ * z 1) x =
        streamStrain ψ * (∂[1] fun z : ℝ^2 ↦ z 1) x :=
      partialDeriv_const_smul (i := 1) (f := fun z : ℝ^2 ↦ z 1) (x := x) _
    rw [h2, partialDeriv_coord]; simp
  rw [correctedNonlocalDifference_component]
  simp only [PerturbationState.component_two, nonlocalDifference, couplingTail,
    profileTransportDifference, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    rescaledStrain_strainStream]
  rw [partialDeriv_advectiveDerivative_truncated hP hχ hν _ hx hu 1, hw,
    partialDeriv_mul_add_mul dn (dψ 0) (dθ 0) (dθ 1) 1, partialDeriv_congr_nhds 1 tT,
    partialDeriv_mul_add_mul du dv (dT 0) (dT 1) 1, eu1, ev1, ew0, ew1, h1,
    eTT 0 1, eTT 1 1, eT 0, eT 1, ← sT, eTT 0 1]
  simp only [planarStreamVelocity_apply_zero, planarStreamVelocity_apply_one]
  ring

end Split

end Euler.BoundaryBlowup
