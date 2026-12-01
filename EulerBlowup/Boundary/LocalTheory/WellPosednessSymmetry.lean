/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.WellPosednessData
public import EulerBlowup.Boundary.LocalTheory.WallLawRegularity
public import EulerBlowup.Boundary.LocalTheory.WallCoefficient
public import EulerBlowup.Boundary.LocalTheory.CellStreamLowerHolder
public import PDE.Fluid.HalfPlaneSystem.Uniqueness
import PDE.FDeriv.Reflection.Coordinate

/-!
# The reflection class is preserved by the wall system

## Motivation

The stream function of the cell exists only for vorticities that are odd in `x`. The solution
of the half-plane system with the wall law starts from an odd vorticity and an even
temperature (Part I (6.14)). Does it keep this symmetry at later times? Without it the solution
would not solve the Euler system near the wall (step 1 of the Euler outline, the local theory
near the wall; question `bb-steps`).

## The idea

The wall law sees only the odd part of the vorticity on the closed upper half-plane `H̄`: it is
built from the smoothings of `tangentialOddPart f`, so that `ω ↦ -ω ∘ σ`, `σ x = (-x₀, x₁)`,
does not change it. In the disc of radius `1/4`, where the cutoff of the law is one, the law is
the velocity of the cell stream of the odd part, and the velocity of an odd stream is
equivariant: `U f (σ x) = σ (U f x)`. The coefficient `κ = r⁻⁴` of the forcing is even in the
disc of radius `1/2`. Outside these discs the fields of a solution vanish near the point, so the
reflected fields `ω ↦ -ω ∘ σ`, `θ ↦ θ ∘ σ` of a solution of the half-plane system with the wall
law solve it, and uniqueness keeps data odd in `x` (vorticity) and even (temperature) in this
class at all later times.

## Main results

* `isTangentiallyOdd_and_even_of_isSolutionOn`: for **all** solutions of the wall system on an
  interval that contains `0`, with vorticity odd and temperature even in `x` at time `0`, the
  vorticity is odd and the temperature is even in `x` on `H̄` at every later time of the
  interval.
* `isSolutionOn_reflectFields`: the reflected fields `reflectFields sol` of **all** solutions of
  the wall system solve it.
* `wallLaw_tangentialOddPart`, `wallLaw_neg_comp_reflection`: the wall law depends only on the
  odd part of the datum and does not see `f ↦ -f ∘ σ` (**all** data).
* `wallLaw_reflection`: equivariance of the wall law in the disc of radius `1/4`, for **all**
  Hölder data supported in a disc of radius `R ≤ 1/16`.
* `wallCoefficient_reflection`, `advectiveDerivative_wallLaw_comp_reflection`,
  `wallCoefficient_mul_partialDeriv_comp_reflection`: the coefficient is even in the disc of radius
  `1/2`, transport along the wall law commutes with the reflection, and the forcing changes sign
  (**all** `C¹` fields supported in a disc of radius below `1/16`).

## Relations

The law is the cut-off velocity of the cell stream by `wallLaw_eq_cutVelocity` (`WallLaw.lean`),
two cell streams of one datum have the same cut-off velocity by
`cutVelocity_eq_of_isRescaledStream` (`WallLawVelocity.lean`), and the stream of the odd part
exists by `isRescaledStream_cellStream_of_holder` (`CellStreamLowerHolder.lean`). The reflection
of a stream and of its velocity are `IsRescaledStream.reflect` and `rescaledVelocity_reflect`
(`Interfaces/WellPosedness.lean`). Uniqueness for the half-plane system is
`HalfPlaneSystem.IsSolutionOn.eq_of_hasDataAt`.

`WellPosedness.lean` uses `isTangentiallyOdd_and_even_of_isSolutionOn` to give the oddness that
`WellPosednessSolution.lean` and `WellPosednessContinuation.lean` take as a hypothesis. The
theorem `WallWellPosedness.isTangentiallyOdd_and_isTangentiallyEven` of
`Interfaces/WellPosedness.lean` is the same statement for the physical system, proved from the
uniqueness clause of the interface.

## What stays open

Nothing in this module.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE.Common PDE.Analysis
open scoped Topology

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

set_option quotPrecheck false in
local notation "σ" => coordinateReflection (0 : Fin 2)

/-- The wall law depends only on the odd part of the datum. -/
theorem wallLaw_tangentialOddPart (f : ℝ^2 → ℝ) : wallLaw (tangentialOddPart f) = wallLaw f := by
  have h : tangentialOddPart (tangentialOddPart f) = tangentialOddPart f := by
    funext x
    have hinv : σ (σ x) = x := coordinateReflection_involutive 0 x
    simp only [tangentialOddPart, hinv]
    ring
  funext x
  simp only [wallLaw, wallLawApprox, halfPlaneSmoothing, h]

/-- The wall law does not see the reflection `f ↦ -f ∘ σ`. -/
theorem wallLaw_neg_comp_reflection (f : ℝ^2 → ℝ) :
    wallLaw (fun y ↦ -f (σ y)) = wallLaw f := by
  have h : tangentialOddPart (fun y ↦ -f (σ y)) = tangentialOddPart f := by
    funext x
    have hinv : σ (σ x) = x := coordinateReflection_involutive 0 x
    simp only [tangentialOddPart, hinv]
    ring
  funext x
  simp only [wallLaw, wallLawApprox, halfPlaneSmoothing, h]

/-- **Equivariance of the wall law** in the disc of radius `1/4`: for a datum continuous and
Hölder on `H̄` and vanishing there outside the disc of radius `R ≤ 1/16`,
`U f (σ x) = σ (U f x)`. -/
theorem wallLaw_reflection {f : ℝ^2 → ℝ} (hf : ContinuousOn f H̄) {α M : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hM : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α)
    {R : ℝ} (hR : R ≤ 1 / 16) (hfR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) {x : ℝ^2}
    (hx : 0 ≤ x 1) (hx4 : ‖x‖ ≤ 1 / 4) : wallLaw f (σ x) = σ (wallLaw f x) := by
  set o := tangentialOddPart f
  have ho : ContinuousOn o H̄ := continuousOn_tangentialOddPart hf
  have hoM : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |o y - o z| ≤ M * ‖y - z‖ ^ α :=
    fun y z hy hz ↦ abs_tangentialOddPart_sub_le hM hy hz
  have hodd : IsTangentiallyOdd o := fun y _ ↦ isOddUnderCoordinateReflection_tangentialOddPart f y
  have hoR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → o y = 0 := fun y hy hyR ↦
    tangentialOddPart_eq_zero hfR hy hyR
  have hψ : IsRescaledStream 1 o (cellStream o) :=
    isRescaledStream_cellStream_of_holder hα hα1 ho hoM hodd (R := 1 / 8) (by norm_num)
      fun y hy hyR ↦ hoR y hy (by linarith)
  have hoσ : (fun y ↦ -o (σ y)) = o := by
    funext y
    change -tangentialOddPart f (σ y) = tangentialOddPart f y
    rw [isOddUnderCoordinateReflection_tangentialOddPart f y, neg_neg]
  have hψ' : IsRescaledStream 1 o (fun y ↦ -cellStream o (σ y)) := by
    have := hψ.reflect
    rwa [hoσ] at this
  have hσx : 0 ≤ (σ x) 1 := coordinateReflection_zero_mem hx
  have hσ4 : ‖σ x‖ ≤ 1 / 4 := by rwa [norm_coordinateReflection]
  rw [← wallLaw_tangentialOddPart f, wallLaw_eq_cutVelocity ho hodd hR hoR hψ hσx,
    wallLaw_eq_cutVelocity ho hodd hR hoR hψ hx,
    cutVelocity_eq_of_isRescaledStream ho hψ hψ' hx]
  simp only [cutVelocity, velocityCutoff_eq_one hσ4, velocityCutoff_eq_one hx4, one_smul]
  rw [rescaledVelocity_reflect ((hψ.contDiff.differentiable (by norm_num)) _),
    coordinateReflection_involutive]

/-- The forcing coefficient of the wall is even in the disc of radius `1/2`. -/
theorem wallCoefficient_reflection {x : ℝ^2} (hx : ‖x‖ ≤ 1 / 2) :
    wallCoefficient (σ x) = wallCoefficient x := by
  rw [wallCoefficient_eq hx, wallCoefficient_eq (by rwa [norm_coordinateReflection]),
    radius_coordinateReflection]

/-- The reflected fields `ω ↦ -ω ∘ σ`, `θ ↦ θ ∘ σ` of the half-plane system. -/
def reflectFields (sol : HalfPlaneSystem.Fields) : HalfPlaneSystem.Fields where
  vorticity x t := -sol.vorticity (σ x) t
  temperature x t := sol.temperature (σ x) t

/-- Transport along the wall law commutes with the reflection: at a point `x` of the open upper
half-plane, `(U ω · ∇)(g ∘ σ)(x) = (U ω · ∇) g (σ x)` for `ω` and `g` vanishing on `H̄` outside
the disc of radius `R < 1/16`, `ω` of class `C¹`. -/
theorem advectiveDerivative_wallLaw_comp_reflection {ω g : ℝ^2 → ℝ} (hω : ContDiff ℝ 1 ω)
    (hg : ContDiff ℝ 1 g) {R : ℝ} (hR : R < 1 / 16)
    (hωR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → ω y = 0) (hgR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → g y = 0)
    {x : ℝ^2} (hx : 0 < x 1) :
    PDE.advectiveDerivative (wallLaw ω) (fun y ↦ g (σ y)) x =
      PDE.advectiveDerivative (wallLaw ω) g (σ x) := by
  have hσx : 0 < (σ x) 1 := by rwa [coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide)]
  by_cases hx4 : ‖x‖ ≤ 1 / 4
  · obtain ⟨M, -, -, hM⟩ := exists_abs_le_and_abs_sub_le_of_contDiff hω hωR
      (α := 1 / 2) (by norm_num) (by norm_num)
    refine advectiveDerivative_comp_reflection ((hg.differentiable one_ne_zero) _) ?_
    rw [wallLaw_reflection hω.continuous.continuousOn (by norm_num) (by norm_num) hM hR.le hωR
      hx.le hx4, coordinateReflection_involutive]
  · have hxR : R < ‖x‖ := by linarith
    have hgσR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → g (σ y) = 0 := fun y hy hyR ↦
      hgR _ (coordinateReflection_zero_mem hy) (by rwa [norm_coordinateReflection])
    simp only [PDE.advectiveDerivative, fderiv_eq_zero_of_eq_zero hgσR hx hxR,
      fderiv_eq_zero_of_eq_zero hgR hσx (by rwa [norm_coordinateReflection]),
      zero_apply]

/-- The forcing `κ ∂₀θ` changes sign under the reflection `θ ↦ θ ∘ σ`, for `θ` of class `C¹`
vanishing on `H̄` outside the disc of radius `R < 1/16`, at a point of the open upper half-plane. -/
theorem wallCoefficient_mul_partialDeriv_comp_reflection {θ : ℝ^2 → ℝ} (hθ : ContDiff ℝ 1 θ)
    {R : ℝ} (hR : R < 1 / 16) (hθR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → θ y = 0) {x : ℝ^2}
    (hx : 0 < x 1) :
    wallCoefficient x * PDE.partialDeriv 0 (fun y ↦ θ (σ y)) x =
      -(wallCoefficient (σ x) * PDE.partialDeriv 0 θ (σ x)) := by
  have hd : PDE.partialDeriv 0 (fun y ↦ θ (σ y)) x = -PDE.partialDeriv 0 θ (σ x) :=
    partialDeriv_comp_coordinateReflection_same (0 : Fin 2) θ x ((hθ.differentiable one_ne_zero) _)
  rw [hd]
  by_cases hx2 : ‖x‖ ≤ 1 / 2
  · rw [wallCoefficient_reflection hx2]
    ring
  · have hσx : 0 < (σ x) 1 := by rwa [coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide)]
    rw [partialDeriv_eq_zero_of_eq_zero hθR 0 hσx (by rw [norm_coordinateReflection]; linarith)]
    ring

/-- **The reflected fields of a solution of the wall system solve it.** -/
theorem isSolutionOn_reflectFields {sol : HalfPlaneSystem.Fields} {I : Set ℝ}
    (h : HalfPlaneSystem.IsSolutionOn wallLaw wallCoefficient (1 / 16) sol I) :
    HalfPlaneSystem.IsSolutionOn wallLaw wallCoefficient (1 / 16) (reflectFields sol) I := by
  set M : ℝ^2 × ℝ →L[ℝ] ℝ^2 × ℝ :=
    (((coordinateReflectionLinearIsometryEquiv (0 : Fin 2)).toContinuousLinearEquiv :
      ℝ^2 →L[ℝ] ℝ^2)).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hM : MapsTo M (univ ×ˢ I) (univ ×ˢ I) := fun p hp ↦ ⟨mem_univ _, hp.2⟩
  -- At every time the fields vanish on `H̄` outside a disc of radius below `1/16`.
  have hsupp : ∀ t ∈ I, ∃ R < (1 / 16 : ℝ), ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ →
      sol.vorticity y t = 0 ∧ sol.temperature y t = 0 := fun t ht ↦ by
    obtain ⟨R, hR, hz⟩ := h.support t t (by simpa using ht)
    exact ⟨R, hR, fun y hy hyR ↦ hz t ⟨le_rfl, le_rfl⟩ y hy hyR⟩
  -- The wall law of the reflected vorticity is the wall law of the vorticity.
  have hU : ∀ t, wallLaw (fun y ↦ (reflectFields sol).vorticity y t) =
      wallLaw (fun y ↦ sol.vorticity y t) := fun t ↦
    wallLaw_neg_comp_reflection (fun y ↦ sol.vorticity y t)
  -- Regularity; the vorticity and the temperature equation at `x` from those at `σ x`; support.
  refine ⟨?_, ?_, fun ht ↦ ?_, fun ht ↦ ?_, fun {x t} hx ht ↦ ?_, fun {x t} hx ht ↦ ?_, ?_⟩
  · exact (h.vorticity_contDiffOn.comp M.contDiff.contDiffOn hM).neg
  · exact h.temperature_contDiffOn.comp M.contDiff.contDiffOn hM
  · exact (h.vorticity_differentiableAt_time ht).neg
  · exact h.temperature_differentiableAt_time ht
  · obtain ⟨R, hR, hz⟩ := hsupp t ht
    have hσx : 0 < (σ x) 1 := by rwa [coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide)]
    have he := h.vorticity_equation hσx ht
    have ha := advectiveDerivative_wallLaw_comp_reflection (h.contDiff_vorticity ht)
      (h.contDiff_vorticity ht) hR (fun y hy hyR ↦ (hz y hy hyR).1) (fun y hy hyR ↦ (hz y hy hyR).1)
      hx
    have hf := wallCoefficient_mul_partialDeriv_comp_reflection (h.contDiff_temperature ht) hR
      (fun y hy hyR ↦ (hz y hy hyR).2) hx
    have hneg : PDE.advectiveDerivative (wallLaw fun y ↦ sol.vorticity y t)
        (fun y ↦ (reflectFields sol).vorticity y t) x =
        -PDE.advectiveDerivative (wallLaw fun y ↦ sol.vorticity y t)
          (fun y ↦ sol.vorticity (σ y) t) x := by
      simp only [reflectFields, PDE.advectiveDerivative]
      rw [show (fun y ↦ -sol.vorticity (σ y) t) = -(fun y ↦ sol.vorticity (σ y) t) from rfl,
        fderiv_neg]
      rfl
    have hdt : deriv (fun s ↦ (reflectFields sol).vorticity x s) t =
        -deriv (fun s ↦ sol.vorticity (σ x) s) t := by
      simp only [reflectFields]
      exact deriv.neg
    rw [hU t, hneg, ha, hdt]
    change _ = wallCoefficient x * PDE.partialDeriv 0 (fun y ↦ sol.temperature (σ y) t) x
    rw [hf]
    linarith
  · obtain ⟨R, hR, hz⟩ := hsupp t ht
    have hσx : 0 < (σ x) 1 := by rwa [coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide)]
    have he := h.temperature_equation hσx ht
    have ha := advectiveDerivative_wallLaw_comp_reflection (h.contDiff_vorticity ht)
      (h.contDiff_temperature ht) hR (fun y hy hyR ↦ (hz y hy hyR).1)
      (fun y hy hyR ↦ (hz y hy hyR).2) hx
    rw [hU t]
    change deriv (fun s ↦ sol.temperature (σ x) s) t + PDE.advectiveDerivative
      (wallLaw fun y ↦ sol.vorticity y t) (fun y ↦ sol.temperature (σ y) t) x = 0
    rw [ha]
    exact he
  · intro a b hab
    obtain ⟨R, hR, hz⟩ := h.support a b hab
    refine ⟨R, hR, fun t ht y hy hyR ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hz t ht _ (coordinateReflection_zero_mem hy)
      (by rwa [norm_coordinateReflection])
    exact ⟨by simp [reflectFields, h1], h2⟩

/-- **Preservation of the reflection class by the wall system.** A solution on an interval `I`
containing `0` whose vorticity at time `0` is odd in `x` and whose temperature is even keeps this
symmetry on `H̄` at every later time of `I`. It matters because only an odd vorticity has a
stream function of the cell. Proof: the reflected fields solve the same system with the same
data, and uniqueness for the half-plane system identifies them with the solution. -/
theorem isTangentiallyOdd_and_even_of_isSolutionOn {sol : HalfPlaneSystem.Fields} {I : Set ℝ}
    (h : HalfPlaneSystem.IsSolutionOn wallLaw wallCoefficient (1 / 16) sol I)
    (hI : I.OrdConnected) (h0 : (0 : ℝ) ∈ I)
    (hω₀ : IsTangentiallyOdd fun x ↦ sol.vorticity x 0)
    (hθ₀ : IsTangentiallyEven fun x ↦ sol.temperature x 0) {t : ℝ} (ht : t ∈ I) (ht0 : 0 ≤ t) :
    IsTangentiallyOdd (fun x ↦ sol.vorticity x t) ∧
      IsTangentiallyEven (fun x ↦ sol.temperature x t) := by
  have hd : ∀ x : ℝ^2, 0 ≤ x 1 → sol.vorticity x 0 = (reflectFields sol).vorticity x 0 ∧
      sol.temperature x 0 = (reflectFields sol).temperature x 0 := fun x hx ↦ by
    refine ⟨?_, (hθ₀ x hx).symm⟩
    change sol.vorticity x 0 = -sol.vorticity (σ x) 0
    have h1 : sol.vorticity (σ x) 0 = -sol.vorticity x 0 := hω₀ x hx
    rw [h1, neg_neg]
  have he := fun (x : ℝ^2) (hx : 0 ≤ x 1) ↦ h.eq_of_hasDataAt isVelocityLaw_wall
    isForcingCoefficient_wallCoefficient (isSolutionOn_reflectFields h) hI h0 hd ht ht0 hx
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 := (he x hx).1
    change sol.vorticity x t = -sol.vorticity (σ x) t at h1
    linarith
  · exact ((he x hx).2).symm

end Euler.BoundaryBlowup
