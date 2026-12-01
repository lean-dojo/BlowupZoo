/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.NonlinearVanishing
public import PDE.Fluid.Boussinesq.VorticityStream.OriginJetUniqueness
import PDE.FDeriv.Calculus
import PDE.FDeriv.PartialDeriv.OpenSet
import PDE.FDeriv.PartialDeriv.WithinTaylor
import PDE.FDeriv.PartialDeriv.WithinVanishing
import PDE.Analysis.Calculus.HalfSpaceGluing
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The quadratic jets of a symmetric state at the origin

## Motivation

Which Taylor polynomial of second order does a component of a symmetric state have at the
origin, and is the coefficient the jet that the modified system removes? This module proves the
Taylor shapes that the symmetry forces and identifies the jets with derivatives within the
closed half-plane (step 4 of the outline, the bootstrap: the near-origin terms of the modified
system, Part I, Section 5.8; question `bb-steps`).

## The idea

Part I, Section 5.8, after (5.99b), uses `D²ᵢ B_op,ᵢ(U, (ω, η, ξ))(0) = U_x(0) Vᵢ` with
`V = (ω_xy(0), η_xy(0), ξ_xx(0))`, so that the modified nonlinearity `Ñᵢ = Iᵢ - D²ᵢIᵢ(0) f_{χ,i}`,
`I = B_op(U, W)`, is `B_op(U, W) - U_x(0) D²W(0) f_χ`. The jets are the interior limits
`originJet` of the second derivatives. Two inputs of that identity are proved here.

* The Taylor shape of the state from the symmetry (Sym): a component `C³` up to the boundary that
  is odd in `x₁` with `∂ₓf(0) = 0` has the quadratic jet `f_xy(0) x y`
  (`hasQuadraticJet_of_odd`), and one that is even in `x₁` and vanishes on the vertical axis has
  `f_xx(0) x²/2` (`hasQuadraticJet_of_even`). The jets are not free coefficients: for
  `ω = x²` the designated jet `ω_xy(0)` is zero while `B_op((x, -y), (ω, 0, 0)) = -x²`.
* Regularity of `I` up to the boundary, so that a cubic remainder determines its second
  derivatives at the origin: `C²` velocity quantities and a `C³` state give a `C²` term
  (`contDiffOn_velocityTerm`).

The mechanism of the Taylor shapes is parity. For an odd function the value, `∂ᵧf`, `∂ₓ²f` and
`∂ᵧ²f` vanish at the origin, and `∂ₓf(0) = 0` is a hypothesis; so each first derivative minus
`f_xy(0)` times the derivative of `x y` vanishes with its gradient at the origin, hence is
`O(|x|²)`, and one integration along segments gives `f - f_xy(0) x y = O(|x|³)`. The even case
is the same with `x²/2`.

## Main results

* `mixedDerivAtOrigin_eq_partialDerivWithin`, `xxDerivAtOrigin_eq_partialDerivWithin`: for a
  function `C²` on the closed upper half-plane the jets `f_xy(0)` and `f_xx(0)`, defined as
  limits from the open half-plane, are the second derivatives within the closed half-plane at
  the origin (all such functions).
* `hasQuadraticJet_of_odd`, `hasQuadraticJet_of_even`: the Taylor shapes of an odd and of an even
  component (all functions `C³` up to the boundary with the stated symmetry).
* `PerturbationState.hasQuadraticJet`: each component of a symmetric state has its quadratic jet
  with the coefficient `originJet` (all states with components `C³` up to the boundary and the
  symmetry (Sym)).
* `contDiffOn_velocityTerm`: `B_op(U, G)` is `C²` up to the boundary (all velocities with `C²`
  quantities and all states with `C³` components).

## Relations

The property `HasQuadraticJet`, the monomials `jetMonomial`, `jetMonomialDeriv` and the lemmas on
derivatives within the half-plane are from `Stability/NonlinearVanishing.lean`;
`vanishesToOrder_two_of_partialDerivWithin` is from `Stability/Linearization.lean`. The parity of
the derivatives of an odd or even function is
`PDE.partialDerivWithin_coordinateReflection_of_odd` and its even form, and the integration along
segments is `PDE.isBigO_pow_succ_of_partialDerivWithin`, of PDEAtlas.
`PerturbationState.hasQuadraticJet` is the two shapes applied to the three components.

`FiniteRank/LocalResidualOperator.lean` uses `contDiffOn_velocityTerm` and the two identities for
the jets, `Stability/ModeIntegrals.lean` uses the two identities, and for 3D Euler
`EulerBlowup/Boundary/Stability/FiniteRankNearOrigin.lean` uses
`PerturbationState.hasQuadraticJet`.

## What stays open

The identity `D²B_op(U, G)(0) = U_x(0) D²G(0)` for a velocity with a strain expansion is not in
this module. The symmetry of the state and `∂ₓω(0) = ∂ₓη(0) = 0` are hypotheses.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 5.8, (5.99).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter Asymptotics PDE PDE.Common
open PDE (partialDerivWithin)
open scoped Topology

set_option linter.missingDocs true

/-! ### Interior limits of derivatives within the closed half-plane -/

section Limits

variable {f g : ℝ^2 → ℝ}

/-- The interior limit at the origin of a function that agrees on the open upper half-plane with
a function continuous on the closed half-plane at the origin is the value of the latter. -/
theorem originLimit_eq_of_continuousWithinAt {F : ℝ^2 → ℝ}
    (hF : ContinuousWithinAt F {x | 0 ≤ x 1} 0) (h : EqOn g F upperHalfPlane) :
    originLimit g = F 0 := by
  have := neBot_upperHalfPlane
  have ht : Tendsto g (𝓝[upperHalfPlane] 0) (𝓝 (F 0)) :=
    (hF.mono upperHalfPlane_subset_closed).tendsto.congr' (eventuallyEq_nhdsWithin_of_eqOn h).symm
  exact ht.limUnder_eq

/-- For `f` `C²` on the closed upper half-plane, `ω_xy(0)` of `mixedDerivAtOrigin` is the mixed
derivative within the closed half-plane at the origin. -/
theorem mixedDerivAtOrigin_eq_partialDerivWithin (hf : ContDiffOn ℝ 2 f {x | 0 ≤ x 1}) :
    mixedDerivAtOrigin f =
      partialDerivWithin 0 (partialDerivWithin 1 f {x | 0 ≤ x 1}) {x | 0 ≤ x 1} 0 := by
  have h := streamStrain_eq_neg_partialDerivWithin hf
  rw [streamStrain] at h
  linarith

/-- For `f` `C²` on the closed upper half-plane, `xxDerivAtOrigin f` is the second horizontal
derivative within the closed half-plane at the origin. -/
theorem xxDerivAtOrigin_eq_partialDerivWithin (hf : ContDiffOn ℝ 2 f {x | 0 ≤ x 1}) :
    xxDerivAtOrigin f =
      partialDerivWithin 0 (partialDerivWithin 0 f {x | 0 ≤ x 1}) {x | 0 ≤ x 1} 0 := by
  have hU : UniqueDiffOn ℝ {x : ℝ^2 | 0 ≤ x 1} := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  refine originLimit_eq_of_continuousWithinAt
    (((hf.partialDerivWithin (m := 1) 0 hU (by norm_num)).partialDerivWithin (m := 0) 0 hU
      (by norm_num)).continuousOn 0 (by simp)) fun y hy ↦ ?_
  exact (eqOn_partialDerivWithin_partialDerivWithin isOpen_upperHalfPlane
    upperHalfPlane_subset_closed 0 0 hy).symm

end Limits

/-! ### Taylor shapes from the symmetry -/

section Shapes

variable {f : ℝ^2 → ℝ}

private theorem reflection_mem_H (y : ℝ^2) (hy : y ∈ {x : ℝ^2 | 0 ≤ x 1}) :
    coordinateReflection (0 : Fin 2) y ∈ {x : ℝ^2 | 0 ≤ x 1} := by
  change 0 ≤ coordinateReflection (0 : Fin 2) y 1
  rw [coordinateReflection_apply_of_ne _ _ (by decide)]
  exact hy

private theorem reflection_zero : coordinateReflection (0 : Fin 2) (0 : ℝ^2) = 0 := by
  ext j
  fin_cases j <;> simp [coordinateReflection_apply_same, coordinateReflection_apply_of_ne]

/-- At a point of the vertical axis the derivative of an even function in the reflected
direction vanishes. -/
private theorem partialDerivWithin_zero_eq_zero_of_even (hpar : ∀ y ∈ {x : ℝ^2 | 0 ≤ x 1},
    f (coordinateReflection 0 y) = f y) (hd : DifferentiableWithinAt ℝ f {x | 0 ≤ x 1} 0) :
    partialDerivWithin 0 f {x | 0 ≤ x 1} 0 = 0 := by
  have hU : UniqueDiffOn ℝ {x : ℝ^2 | 0 ≤ x 1} := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have h := partialDerivWithin_coordinateReflection_of_even reflection_mem_H hpar (by simp)
    (hU 0 (by simp)) (by rwa [reflection_zero]) 0
  rw [reflection_zero] at h
  simp at h
  linarith

/-- At a point of the vertical axis the tangential derivative of an odd function vanishes. -/
private theorem partialDerivWithin_one_eq_zero_of_odd (hpar : ∀ y ∈ {x : ℝ^2 | 0 ≤ x 1},
    f (coordinateReflection 0 y) = -f y) (hd : DifferentiableWithinAt ℝ f {x | 0 ≤ x 1} 0) :
    partialDerivWithin 1 f {x | 0 ≤ x 1} 0 = 0 := by
  have hU : UniqueDiffOn ℝ {x : ℝ^2 | 0 ≤ x 1} := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have h := partialDerivWithin_coordinateReflection_of_odd reflection_mem_H hpar (by simp)
    (hU 0 (by simp)) (by rwa [reflection_zero]) 1
  rw [reflection_zero] at h
  simp at h
  linarith

/-- The horizontal derivative of an odd function is even, and the vertical derivative is odd,
on the closed half-plane. -/
private theorem parity_partialDerivWithin_of_odd (hf : DifferentiableOn ℝ f {x | 0 ≤ x 1})
    (hpar : ∀ y ∈ {x : ℝ^2 | 0 ≤ x 1}, f (coordinateReflection 0 y) = -f y) :
    (∀ y ∈ {x : ℝ^2 | 0 ≤ x 1}, partialDerivWithin 0 f {x | 0 ≤ x 1} (coordinateReflection 0 y) =
      partialDerivWithin 0 f {x | 0 ≤ x 1} y) ∧
    ∀ y ∈ {x : ℝ^2 | 0 ≤ x 1}, partialDerivWithin 1 f {x | 0 ≤ x 1} (coordinateReflection 0 y) =
      -partialDerivWithin 1 f {x | 0 ≤ x 1} y := by
  have hU : UniqueDiffOn ℝ {x : ℝ^2 | 0 ≤ x 1} := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have key := fun (y : ℝ^2) (hy : y ∈ {x : ℝ^2 | 0 ≤ x 1}) (j : Fin 2) ↦
    partialDerivWithin_coordinateReflection_of_odd reflection_mem_H hpar hy (hU y hy)
      (hf _ (reflection_mem_H y hy)) j
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have := key y hy 0
    simp at this
    linarith
  · have := key y hy 1
    simp at this
    linarith

/-- The derivatives of an even function: the horizontal one is odd, the vertical one even. -/
private theorem parity_partialDerivWithin_of_even (hf : DifferentiableOn ℝ f {x | 0 ≤ x 1})
    (hpar : ∀ y ∈ {x : ℝ^2 | 0 ≤ x 1}, f (coordinateReflection 0 y) = f y) :
    (∀ y ∈ {x : ℝ^2 | 0 ≤ x 1}, partialDerivWithin 0 f {x | 0 ≤ x 1} (coordinateReflection 0 y) =
      -partialDerivWithin 0 f {x | 0 ≤ x 1} y) ∧
    ∀ y ∈ {x : ℝ^2 | 0 ≤ x 1}, partialDerivWithin 1 f {x | 0 ≤ x 1} (coordinateReflection 0 y) =
      partialDerivWithin 1 f {x | 0 ≤ x 1} y := by
  have hU : UniqueDiffOn ℝ {x : ℝ^2 | 0 ≤ x 1} := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have key := fun (y : ℝ^2) (hy : y ∈ {x : ℝ^2 | 0 ≤ x 1}) (j : Fin 2) ↦
    partialDerivWithin_coordinateReflection_of_even reflection_mem_H hpar hy (hU y hy)
      (hf _ (reflection_mem_H y hy)) j
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have := key y hy 0
    simp at this
    linarith
  · have := key y hy 1
    simp at this
    linarith

/-- The derivative within a set at the origin of `p ↦ g p - a * m p` for a differentiable `m`,
by linearity. -/
private theorem partialDerivWithin_sub_mul {g m : ℝ^2 → ℝ} {s : Set (ℝ^2)} (a : ℝ) (k : Fin 2)
    (hu : UniqueDiffWithinAt ℝ s 0) (hg : DifferentiableWithinAt ℝ g s 0)
    (hm : DifferentiableAt ℝ m 0) :
    partialDerivWithin k (fun y ↦ g y - a * m y) s 0 =
      partialDerivWithin k g s 0 - a * (∂[k] m) 0 := by
  have hm' : DifferentiableAt ℝ (fun y ↦ a * m y) 0 := hm.const_mul a
  rw [partialDerivWithin_fun_sub (f := g) (g := fun y ↦ a * m y) k hu hg
    hm'.differentiableWithinAt, hm'.partialDerivWithin_eq k hu]
  simp only [partialDeriv_const_mul_fun]

private theorem coord_contDiffOn (i : Fin 2) :
    ContDiffOn ℝ 2 (fun y : ℝ^2 ↦ y i) {x | 0 ≤ x 1} :=
  (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).contDiff.contDiffOn

/-- From the vanishing of the derivatives of `d = ∂ⱼf - a ∂ⱼq` to the quadratic jet. -/
private theorem hasQuadraticJet_of_deriv {a : ℝ} {i : Fin 3}
    (hf : ContDiffOn ℝ 3 f {x | 0 ≤ x 1}) (hf0 : f 0 = 0)
    (hd : ∀ j : Fin 2, VanishesToOrder 2
      (fun x ↦ partialDerivWithin j f {y | 0 ≤ y 1} x - a * jetMonomialDeriv i j x)) :
    HasQuadraticJet f a i := by
  set H : Set (ℝ^2) := {y | 0 ≤ y 1}
  have hU : UniqueDiffOn ℝ H := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have hconv : Convex ℝ H := convex_halfSpace_ge (EuclideanSpace.proj (1 : Fin 2)).isLinear 0
  have hq : ContDiff ℝ 2 (jetMonomial i) := by
    have h0 := (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff (n := 2)
    have h1 := (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff (n := 2)
    fin_cases i
    · exact h0.mul h1
    · exact h0.mul h1
    · exact (h0.pow 2).div_const 2
  have hqd : ∀ j x, (∂[j] (jetMonomial i)) x = jetMonomialDeriv i j x := fun j x ↦ by
    have d0 := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0).differentiableAt
    have d1 := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 1).differentiableAt
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (x 0) (x 0) := by
      simpa using (hasDerivAt_pow 2 (x 0)).div_const 2
    fin_cases i <;> fin_cases j
    · change (∂[0] fun y : ℝ^2 ↦ y 0 * y 1) x = x 1
      rw [partialDeriv_mul d0 d1, partialDeriv_coord, partialDeriv_coord]
      simp
    · change (∂[1] fun y : ℝ^2 ↦ y 0 * y 1) x = x 0
      rw [partialDeriv_mul d0 d1, partialDeriv_coord, partialDeriv_coord]
      simp
    · change (∂[0] fun y : ℝ^2 ↦ y 0 * y 1) x = x 1
      rw [partialDeriv_mul d0 d1, partialDeriv_coord, partialDeriv_coord]
      simp
    · change (∂[1] fun y : ℝ^2 ↦ y 0 * y 1) x = x 0
      rw [partialDeriv_mul d0 d1, partialDeriv_coord, partialDeriv_coord]
      simp
    · change (∂[0] fun y : ℝ^2 ↦ (fun s : ℝ ↦ s ^ 2 / 2) (y 0)) x = x 0
      rw [partialDeriv_comp_coord 0 0 hsq.differentiableAt, hsq.deriv]
      simp
    · change (∂[1] fun y : ℝ^2 ↦ (fun s : ℝ ↦ s ^ 2 / 2) (y 0)) x = 0
      rw [partialDeriv_comp_coord 1 0 hsq.differentiableAt]
      simp
  refine ⟨?_, hd⟩
  have hq' : DifferentiableOn ℝ (fun y ↦ a * jetMonomial i y) H :=
    ((hq.differentiable (by norm_num)).differentiableOn).const_mul a
  have hdiff : DifferentiableOn ℝ (fun y ↦ f y - a * jetMonomial i y) H :=
    (hf.differentiableOn (by norm_num)).sub hq'
  have hpd : ∀ j : Fin 2, (fun x ↦ partialDerivWithin j (fun y ↦ f y - a * jetMonomial i y) H x)
      =O[𝓝[H] 0] fun x ↦ ‖x - 0‖ ^ 2 := fun j ↦ by
    have e : ∀ x ∈ H, partialDerivWithin j f H x - a * jetMonomialDeriv i j x =
        partialDerivWithin j (fun y ↦ f y - a * jetMonomial i y) H x := fun x hx ↦ by
      have hm : DifferentiableAt ℝ (fun y ↦ a * jetMonomial i y) x :=
        ((hq.differentiable (by norm_num)) x).const_mul a
      rw [partialDerivWithin_fun_sub (f := f) (g := fun y ↦ a * jetMonomial i y) j (hU x hx)
        ((hf.differentiableOn (by norm_num)) x hx) hm.differentiableWithinAt,
        hm.partialDerivWithin_eq j (hU x hx)]
      simp only [partialDeriv_const_mul_fun, hqd]
    have h := IsBigO.congr' (hd j) (eventually_nhdsWithin_of_forall e) EventuallyEq.rfl
    simpa only [sub_zero] using h
  have hval : (fun y ↦ f y - a * jetMonomial i y) 0 = 0 := by
    fin_cases i <;> simp [hf0, jetMonomial]
  have hbig := PDE.isBigO_pow_succ_of_partialDerivWithin (k := 2) hconv
    (show (0 : ℝ^2) ∈ H by simp [H]) hdiff hval hpd
  simpa only [VanishesToOrder, sub_zero] using hbig

/-- **The Taylor shape of an odd component**: a function `C³` up to the boundary, odd in `x₁`
and with `∂ₓf(0) = 0` has the quadratic jet `f_xy(0) x y` (components `ω`, `η` of a symmetric
state). So the jet removed in the modified system is the whole second-order part of the
component. Proof: by parity the value, `∂ᵧf`, `∂ₓ²f` and `∂ᵧ²f` vanish at the origin; each first
derivative minus `f_xy(0)` times the derivative of `x y` is then `O(|x|²)`, and
`hasQuadraticJet_of_deriv` integrates. -/
theorem hasQuadraticJet_of_odd (hf : ContDiffOn ℝ 3 f {x : ℝ^2 | 0 ≤ x 1})
    (ho : IsTangentiallyOdd f)
    (hx : partialDerivWithin 0 f {x : ℝ^2 | 0 ≤ x 1} 0 = 0) {i : Fin 3} (hi : i ≠ 2) :
    HasQuadraticJet f (mixedDerivAtOrigin f) i := by
  have hU : UniqueDiffOn ℝ {x : ℝ^2 | 0 ≤ x 1} := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have h0H : (0 : ℝ^2) ∈ {x : ℝ^2 | 0 ≤ x 1} := by simp
  have hpar : ∀ y ∈ {x : ℝ^2 | 0 ≤ x 1}, f (coordinateReflection 0 y) = -f y := fun y hy ↦ ho y hy
  -- an odd function vanishes at the origin
  have f0 : f 0 = 0 := by
    have := ho 0 (by simp)
    rw [reflection_zero] at this
    linarith
  have ψ0 : ContDiffOn ℝ 2 (partialDerivWithin 0 f {x : ℝ^2 | 0 ≤ x 1}) {x : ℝ^2 | 0 ≤ x 1} :=
    hf.partialDerivWithin (m := 2) 0 hU (by norm_num)
  have ψ1 : ContDiffOn ℝ 2 (partialDerivWithin 1 f {x : ℝ^2 | 0 ≤ x 1}) {x : ℝ^2 | 0 ≤ x 1} :=
    hf.partialDerivWithin (m := 2) 1 hU (by norm_num)
  -- `∂ₓf` is even and `∂ᵧf` is odd in `x₁`, so `∂ᵧf`, `∂ₓ²f` and `∂ᵧ²f` vanish at the origin
  obtain ⟨ev0, od1⟩ := parity_partialDerivWithin_of_odd (hf.differentiableOn (by norm_num)) hpar
  have e1 : partialDerivWithin 1 f {x : ℝ^2 | 0 ≤ x 1} 0 = 0 :=
    partialDerivWithin_one_eq_zero_of_odd hpar ((hf.differentiableOn (by norm_num)) 0 h0H)
  have e00 : partialDerivWithin 0 (partialDerivWithin 0 f {x : ℝ^2 | 0 ≤ x 1})
      {x : ℝ^2 | 0 ≤ x 1} 0 = 0 :=
    partialDerivWithin_zero_eq_zero_of_even ev0 ((ψ0.differentiableOn (by norm_num)) 0 h0H)
  have e11 : partialDerivWithin 1 (partialDerivWithin 1 f {x : ℝ^2 | 0 ≤ x 1})
      {x : ℝ^2 | 0 ≤ x 1} 0 = 0 :=
    partialDerivWithin_one_eq_zero_of_odd od1 ((ψ1.differentiableOn (by norm_num)) 0 h0H)
  have hcomm : partialDerivWithin 1 (partialDerivWithin 0 f {x : ℝ^2 | 0 ≤ x 1})
      {x : ℝ^2 | 0 ≤ x 1} 0 =
      partialDerivWithin 0 (partialDerivWithin 1 f {x : ℝ^2 | 0 ≤ x 1}) {x : ℝ^2 | 0 ≤ x 1} 0 :=
    partialDerivWithin_partialDerivWithin_comm (hf.of_le (by norm_num)) (by simp)
  have ha := mixedDerivAtOrigin_eq_partialDerivWithin (f := f) (hf.of_le (by norm_num))
  -- each first derivative minus `f_xy(0)` times that of `x y` vanishes with its gradient at `0`
  have hderiv : ∀ j : Fin 2,
      VanishesToOrder 2 (fun x ↦ partialDerivWithin j f {x : ℝ^2 | 0 ≤ x 1} x -
      mixedDerivAtOrigin f * ![fun y : ℝ^2 ↦ y 1, fun y : ℝ^2 ↦ y 0] j x) := fun j ↦ by
    have hm : ∀ x, DifferentiableAt ℝ (![fun y : ℝ^2 ↦ y 1, fun y : ℝ^2 ↦ y 0] j) x := fun x ↦ by
      fin_cases j
      exacts [(PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 1).differentiableAt,
        (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0).differentiableAt]
    have hmc : ContDiffOn ℝ 2 (![fun y : ℝ^2 ↦ y 1, fun y : ℝ^2 ↦ y 0] j) {x : ℝ^2 | 0 ≤ x 1} := by
      fin_cases j
      exacts [coord_contDiffOn 1, coord_contDiffOn 0]
    have hψ : ContDiffOn ℝ 2 (partialDerivWithin j f {x : ℝ^2 | 0 ≤ x 1}) {x : ℝ^2 | 0 ≤ x 1} := by
      fin_cases j
      exacts [ψ0, ψ1]
    refine vanishesToOrder_two_of_partialDerivWithin (hψ.sub (contDiffOn_const.mul hmc))
      (by fin_cases j <;> simp [hx, e1]) fun k ↦ ?_
    rw [partialDerivWithin_sub_mul _ k (hU 0 h0H) ((hψ.differentiableOn (by norm_num)) 0 h0H)
      (hm 0)]
    fin_cases j <;> fin_cases k
    · simp [e00]
    · simp [hcomm, ha]
    · simp [ha]
    · simp [e11]
  have hm : ∀ j, jetMonomialDeriv i j = ![fun y : ℝ^2 ↦ y 1, fun y : ℝ^2 ↦ y 0] j := fun j ↦ by
    fin_cases i
    · fin_cases j <;> rfl
    · fin_cases j <;> rfl
    · exact absurd rfl hi
  exact hasQuadraticJet_of_deriv hf f0 fun j ↦ by simpa only [hm] using hderiv j

/-- **The Taylor shape of an even component**: a function `C³` up to the boundary, even in `x₁`
and vanishing on the vertical half-axis has the quadratic jet `f_xx(0) x²/2` (the component
`ξ = θ_y` of a symmetric state). Proof: `∂ₓf(0) = 0` by parity, and `∂ᵧf` vanishes on the axis
because `f` does, so `∂ᵧf`, `∂ₓ∂ᵧf` and `∂ᵧ²f` vanish at the origin; each first derivative minus
`f_xx(0)` times the derivative of `x²/2` is then `O(|x|²)`, and `hasQuadraticJet_of_deriv`
integrates. -/
theorem hasQuadraticJet_of_even (hf : ContDiffOn ℝ 3 f {x : ℝ^2 | 0 ≤ x 1})
    (he : IsTangentiallyEven f)
    (hax : ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → f x = 0) :
    HasQuadraticJet f (xxDerivAtOrigin f) 2 := by
  have hU : UniqueDiffOn ℝ {x : ℝ^2 | 0 ≤ x 1} := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have h0H : (0 : ℝ^2) ∈ {x : ℝ^2 | 0 ≤ x 1} := by simp
  have hpar : ∀ y ∈ {x : ℝ^2 | 0 ≤ x 1}, f (coordinateReflection 0 y) = f y := fun y hy ↦ he y hy
  have f0 : f 0 = 0 := hax 0 (by simp) (by simp)
  have ψ0 : ContDiffOn ℝ 2 (partialDerivWithin 0 f {x : ℝ^2 | 0 ≤ x 1}) {x : ℝ^2 | 0 ≤ x 1} :=
    hf.partialDerivWithin (m := 2) 0 hU (by norm_num)
  have ψ1 : ContDiffOn ℝ 2 (partialDerivWithin 1 f {x : ℝ^2 | 0 ≤ x 1}) {x : ℝ^2 | 0 ≤ x 1} :=
    hf.partialDerivWithin (m := 2) 1 hU (by norm_num)
  -- `∂ᵧf` is even in `x₁`, and `∂ₓf(0) = 0` by parity
  obtain ⟨-, ev1⟩ := parity_partialDerivWithin_of_even (hf.differentiableOn (by norm_num)) hpar
  have e0 : partialDerivWithin 0 f {x : ℝ^2 | 0 ≤ x 1} 0 = 0 :=
    partialDerivWithin_zero_eq_zero_of_even hpar ((hf.differentiableOn (by norm_num)) 0 h0H)
  -- `∂ᵧf` vanishes on the vertical axis because `f` does; so does `∂ᵧ²f` at the origin
  have d1ax : ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → partialDerivWithin 1 f {x : ℝ^2 | 0 ≤ x 1} x = 0 :=
    fun x hx0 hx1 ↦ partialDerivWithin_eq_zero_of_ray 1 hx1
      ((hf.differentiableOn (by norm_num)) x hx1) fun t ht ↦
        hax _ (by simp [hx0]) (by simp; linarith)
  have e1 : partialDerivWithin 1 f {x : ℝ^2 | 0 ≤ x 1} 0 = 0 := d1ax 0 (by simp) (by simp)
  have e01 : partialDerivWithin 0 (partialDerivWithin 1 f {x : ℝ^2 | 0 ≤ x 1})
      {x : ℝ^2 | 0 ≤ x 1} 0 = 0 :=
    partialDerivWithin_zero_eq_zero_of_even ev1 ((ψ1.differentiableOn (by norm_num)) 0 h0H)
  have e11 : partialDerivWithin 1 (partialDerivWithin 1 f {x : ℝ^2 | 0 ≤ x 1})
      {x : ℝ^2 | 0 ≤ x 1} 0 = 0 :=
    partialDerivWithin_eq_zero_of_ray 1 (by simp) ((ψ1.differentiableOn (by norm_num)) 0 h0H)
      fun t ht ↦ d1ax _ (by simp) (by simpa using ht)
  have hcomm : partialDerivWithin 1 (partialDerivWithin 0 f {x : ℝ^2 | 0 ≤ x 1})
      {x : ℝ^2 | 0 ≤ x 1} 0 =
      partialDerivWithin 0 (partialDerivWithin 1 f {x : ℝ^2 | 0 ≤ x 1}) {x : ℝ^2 | 0 ≤ x 1} 0 :=
    partialDerivWithin_partialDerivWithin_comm (hf.of_le (by norm_num)) (by simp)
  have ha := xxDerivAtOrigin_eq_partialDerivWithin (f := f) (hf.of_le (by norm_num))
  -- each first derivative minus `f_xx(0)` times that of `x²/2` vanishes with its gradient at `0`
  refine hasQuadraticJet_of_deriv hf f0 fun j ↦ ?_
  have hm : ∀ x, DifferentiableAt ℝ (jetMonomialDeriv 2 j) x := fun x ↦ by
    fin_cases j
    exacts [(PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0).differentiableAt, differentiableAt_const _]
  have hmc : ContDiffOn ℝ 2 (jetMonomialDeriv 2 j) {x : ℝ^2 | 0 ≤ x 1} := by
    fin_cases j
    exacts [coord_contDiffOn 0, contDiffOn_const]
  have hψ : ContDiffOn ℝ 2 (partialDerivWithin j f {x : ℝ^2 | 0 ≤ x 1}) {x : ℝ^2 | 0 ≤ x 1} := by
    fin_cases j
    exacts [ψ0, ψ1]
  refine vanishesToOrder_two_of_partialDerivWithin (hψ.sub (contDiffOn_const.mul hmc))
    (by fin_cases j <;> simp [jetMonomialDeriv, e0, e1]) fun k ↦ ?_
  rw [partialDerivWithin_sub_mul _ k (hU 0 h0H) ((hψ.differentiableOn (by norm_num)) 0 h0H)
    (hm 0)]
  fin_cases j <;> fin_cases k
  · simp [jetMonomialDeriv, ha]
  · simp [jetMonomialDeriv, hcomm, e01]
  · simp [jetMonomialDeriv, e01]
  · simp [jetMonomialDeriv, e11]

/-- **The Taylor shapes of a symmetric state**: if the components are `C³` up to the boundary,
`ω` and `η` are odd in `x₁` with `ω_x(0) = η_x(0) = 0`, and `ξ` is even and vanishes on the
vertical half-axis, then each component has its quadratic jet with the coefficient `originJet`.
The near-origin estimate of 3D Euler uses it for the finite-rank part. Proof: the odd shape for
`ω` and `η`, the even shape for `ξ`. -/
theorem PerturbationState.hasQuadraticJet {G : PerturbationState}
    (hG : ∀ j, ContDiffOn ℝ 3 (G.component j) {x | 0 ≤ x 1})
    (hω : IsTangentiallyOdd G.omega) (hη : IsTangentiallyOdd G.eta)
    (hξ : IsTangentiallyEven G.xi) (hξa : ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → G.xi x = 0)
    (hω0 : partialDerivWithin 0 G.omega {x | 0 ≤ x 1} 0 = 0)
    (hη0 : partialDerivWithin 0 G.eta {x | 0 ≤ x 1} 0 = 0) (i : Fin 3) :
    HasQuadraticJet (G.component i) (G.originJet i) i := by
  fin_cases i
  · exact hasQuadraticJet_of_odd (hG 0) hω hω0 (by decide)
  · exact hasQuadraticJet_of_odd (hG 1) hη hη0 (by decide)
  · exact hasQuadraticJet_of_even (hG 2) hξ hξa

end Shapes

/-! ### The jets of the velocity term -/

section Jets

variable {U : VelocityComponent → ℝ^2 → ℝ} {c : ℝ} {G : PerturbationState} {a : Fin 3 → ℝ}

/-- `B_op(U, G)` is `C²` up to the boundary when the velocity quantities are `C²` and the state is
`C³` up to the boundary. The jets of `B_op` at the origin are then derivatives within the
closed half-plane. Proof: `B_op` is a sum of products of the velocity quantities with the state
and its first derivatives. -/
theorem contDiffOn_velocityTerm (hU : ∀ f, ContDiffOn ℝ 2 (U f) {x | 0 ≤ x 1})
    (hG : ∀ j, ContDiffOn ℝ 3 (G.component j) {x | 0 ≤ x 1}) (i : Fin 3) :
    ContDiffOn ℝ 2 ((velocityTerm U c G).component i) {x | 0 ≤ x 1} := by
  set H : Set (ℝ^2) := {y | 0 ≤ y 1}
  have hHu : UniqueDiffOn ℝ H := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have d : ∀ j (k : Fin 2), ContDiffOn ℝ 2 (partialDerivWithin k (G.component j) H) H :=
    fun j k ↦ (hG j).partialDerivWithin (m := 2) k hHu (by norm_num)
  have g2 : ∀ j, ContDiffOn ℝ 2 (G.component j) H := fun j ↦ (hG j).of_le (by norm_num)
  have tr : ∀ j, ContDiffOn ℝ 2 (transportTerm (U .u) (U .v) (G.component j)) H := fun j ↦
    ((hU .u).mul (d j 0)).add ((hU .v).mul (d j 1))
  fin_cases i
  · exact (tr 0).neg.add (contDiffOn_const.mul (g2 0))
  · exact ((((tr 1).neg.add (contDiffOn_const.mul (g2 1))).sub ((hU .ux).mul (g2 1))).sub
      ((hU .vx).mul (g2 2)))
  · exact ((((tr 2).neg.add (contDiffOn_const.mul (g2 2))).sub ((hU .uy).mul (g2 1))).add
      ((hU .ux).mul (g2 2)))

end Jets

end Boussinesq.BoundaryBlowup
