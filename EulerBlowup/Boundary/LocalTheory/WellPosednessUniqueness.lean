/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.WellPosednessSolution
public import PDE.Fluid.HalfPlaneSystem.BoussinesqInstance
import PDE.FDeriv.Laplacian.Congruence

/-!
# Uniqueness for the physical system near the wall

## Motivation

Is the solution of the Euler system near the wall unique in the class of the local theory? The
interface asks it for every pair of solutions of the physical system, and such a solution is
not given as a solution of the half-plane system (step 1 of the Euler outline, the local theory
near the wall; question `bb-steps`).

## The idea

A solution of the physical system near the wall whose slices are in the class of the local
theory solves the half-plane system with the wall law, so uniqueness for the half-plane system
gives uniqueness in the class.

The vorticity of such a solution is odd in `x` on the closed upper half-plane `H̄`. Its stream
function `φ` is odd there, so on the open upper half-plane `-φ ∘ σ = φ` near every point, with
`σ x = (-x₀, x₁)`, and the elliptic equation of the cell at `x` and at `σ x` gives
`r ω(σ x) = -r ω(x)`; on the boundary line oddness passes to the limit. In the disc of radius
`1/4` the velocity of the stream is therefore the wall law, and outside the central cell the
fields vanish at all times.

## Main results

* `IsRescaledStream.isTangentiallyOdd`: the vorticity of a stream of the cell at the scale one
  is odd in `x` on `H̄`, for **all** continuous vorticities that vanish on `H̄` outside a disc of
  radius at most `1`.
* `IsWallSolutionOn.isSolutionOn`: **all** solutions of the physical system near the wall whose
  slices are in the class of the local theory solve the half-plane system with `wallLaw` and
  `wallCoefficient` (their fields are `HalfPlaneSystem.fieldsOfBoussinesq sol`).
* `IsWallSolutionOn.eq_of_hasInitialData`: two such solutions with the same data agree on `H̄`
  at every common time (**all** pairs of solutions in the class).
* `HasWallSupportsOn` (a definition): on every compact interval of times the fields vanish on
  `H̄` outside one disc of radius below `1/16`, the support part of the class with no Hölder
  class; `HasWallSlicesOn.hasWallSupportsOn` (slices in the class have it).
* `IsWallSolutionOn.isSolutionOn_of_supports` and `IsWallSolutionOn.eq_of_hasWallSupportsOn`:
  the two results above with `HasWallSupportsOn` in place of the class of the slices (**all**
  solutions, and all pairs of solutions, with these supports).
* `deriv_eq_zero_of_eqOn_lifeSpan`: a function of time that vanishes on `[0, T)` has derivative zero
  there (**all** such functions).

## Relations

Transport along the velocity of the cell is transport along the wall law by
`advectiveDerivative_rescaledVelocity_eq_wallLaw`, and the forcing is rewritten by
`wallCoefficient_mul_eq_div` (`WellPosednessSolution.lean`). The reflected stream is
`IsRescaledStream.reflect` (`Interfaces/WellPosedness.lean`). Uniqueness for the half-plane
system is `HalfPlaneSystem.IsSolutionOn.eq_of_hasDataAt` with `isVelocityLaw_wall` and
`isForcingCoefficient_wallCoefficient`.

`WellPosedness.lean` uses `IsWallSolutionOn.eq_of_hasInitialData` for the uniqueness clause of
`wallWellPosedness`. `Normalization/Uniqueness.lean` uses
`IsWallSolutionOn.eq_of_hasWallSupportsOn` for the uniqueness of the rescaled solution of
Theorem 5. `PhysicalStream.lean` uses `IsRescaledStream.isTangentiallyOdd`.
`IsWallSolutionOn.isSolutionOn` is the converse of `isWallSolutionOn_cellStreamFields`
(`WellPosednessSolution.lean`).

## What stays open

Uniqueness is in the class of the local theory, slices in `C^{k,α} × C^{k+1,α}` with supports
in half-discs of radius below `1/16`, and in the class of the solutions of the physical system
with such supports. Other classes are not treated.
-/

@[expose] public noncomputable section

open PDE (partialDeriv_congr_nhds)

namespace Euler.BoundaryBlowup

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE.Common PDE.Analysis
open PDE (laplacian)
open Boussinesq.HalfPlane (lifeSpan)
open scoped Topology NNReal ENNReal

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

set_option quotPrecheck false in
local notation "σ" => coordinateReflection (0 : Fin 2)

/-- **The vorticity of a stream of the cell is odd in `x`** on `H̄`, for a continuous vorticity
vanishing on `H̄` outside a disc of radius at most `1`. Proof: the reflected stream `-φ ∘ σ` is
`φ` near every point of the open upper half-plane, so the elliptic equation at `x` and at `σ x`
gives `ω(σ x) = -ω(x)` in the cell; outside the cell both values vanish, and the boundary line
follows by continuity. -/
theorem IsRescaledStream.isTangentiallyOdd {ω φ : ℝ^2 → ℝ} (hφ : IsRescaledStream 1 ω φ)
    (hω : Continuous ω) {ρ : ℝ} (hρ : ρ ≤ 1) (hωρ : ∀ y : ℝ^2, 0 ≤ y 1 → ρ ≤ ‖y‖ → ω y = 0) :
    IsTangentiallyOdd ω := by
  have hopen : ∀ x : ℝ^2, 0 < x 1 → ω (σ x) = -ω x := by
    intro x hx
    by_cases hD : x ∈ rescaledDomain 1
    · have h1 := hφ.equation x hD
      have h2 := hφ.reflect.equation x hD
      have hev : (fun y ↦ -φ (σ y)) =ᶠ[𝓝 x] φ := by
        filter_upwards [(isOpen_lt continuous_const
          (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous).mem_nhds hx] with y hy
        rw [hφ.odd y (le_of_lt hy), neg_neg]
      have hl : laplacian (fun y ↦ -φ (σ y)) x = laplacian φ x :=
        EuclideanLaplacian.laplacian_congr_nhds hev
      have hp : (∂[(1 : Fin 2)] fun y ↦ -φ (σ y)) x = (∂[(1 : Fin 2)] φ) x :=
        partialDeriv_congr_nhds 1 hev
      have hv : -φ (σ x) = φ x := by rw [hφ.odd x hx.le, neg_neg]
      rw [hl, hp] at h2
      simp only [hv] at h2
      have hr : 0 < radius 1 x := by
        simp only [radius]
        linarith [hD.2.2, show (1 : ℝ) / 1 = 1 by norm_num]
      have h3 : radius 1 x * ω x = radius 1 x * -ω (σ x) := by linarith
      have h4 := mul_left_cancel₀ hr.ne' h3
      linarith
    · have h1 := one_le_norm_of_notMem_rescaledDomain hx hD
      rw [hωρ x hx.le (hρ.trans h1), hωρ (σ x) (coordinateReflection_zero_mem hx.le)
        (by rw [norm_coordinateReflection]; linarith), neg_zero]
  intro x hx
  have hc : IsClosed {y : ℝ^2 | ω (σ y) = -ω y} :=
    isClosed_eq (hω.comp (contDiff_coordinateReflection (0 : Fin 2) 0).continuous) hω.neg
  have hx' : x ∈ closure upperHalfPlane := by rw [closure_upperHalfPlane]; exact hx
  exact closure_minimal (fun y hy ↦ hopen y hy) hc hx'

/-- A function of time differentiable at `t ∈ [0, T)` and vanishing on `[0, T)` has derivative
zero at `t`. -/
theorem deriv_eq_zero_of_eqOn_lifeSpan {g : ℝ → ℝ} {T : ℝ≥0∞} {t : ℝ} (ht : t ∈ lifeSpan T)
    (hg : DifferentiableAt ℝ g t) (h0 : ∀ s ∈ lifeSpan T, g s = 0) : deriv g t = 0 := by
  have h1 : HasDerivWithinAt g (deriv g t) (lifeSpan T) t := hg.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt g 0 (lifeSpan T) t :=
    (hasDerivWithinAt_const t _ (0 : ℝ)).congr (fun s hs ↦ h0 s hs) (h0 t ht)
  exact (Boussinesq.HalfPlane.uniqueDiffOn_lifeSpan T t ht).eq_deriv _ h1 h2

/-- On every `[0, t₀] ⊂ [0, T)` the fields of `sol` vanish on the closed upper half-plane outside
one disk of radius `ρ < 1/16` around the wall point: the support part of `HasWallSlicesOn`, with
no Hölder class. -/
def HasWallSupportsOn (sol : VorticityStreamFields) (T : ℝ≥0∞) : Prop :=
  ∀ t₀ ∈ lifeSpan T, ∃ ρ < (1 / 16 : ℝ), ∀ t ∈ Icc 0 t₀, IsWallSupportedAt sol ρ t

/-- The vorticity and temperature of a wall solution as fields on the upper half-plane. -/
abbrev halfPlaneFields (sol : VorticityStreamFields) : HalfPlaneSystem.Fields :=
  HalfPlaneSystem.fieldsOfBoussinesq sol

variable {sol : VorticityStreamFields} {k : ℕ} {α : ℝ≥0} {T : ℝ≥0∞}

/-- Slices in the class of the local theory have the supports of the class. -/
theorem HasWallSlicesOn.hasWallSupportsOn (h : HasWallSlicesOn k α sol T) :
    HasWallSupportsOn sol T := fun t₀ ht₀ ↦ by
  obtain ⟨ρ, hρ, hsl⟩ := h t₀ ht₀
  exact ⟨ρ, hρ, fun t ht x hx hxρ ↦ ((hsl t ht).support x hx hxρ).symm⟩

/-- **A solution of the physical system with supports below `1/16` solves the wall system**: the
Hölder class of the slices is not used. -/
theorem IsWallSolutionOn.isSolutionOn_of_supports (h : IsWallSolutionOn sol (lifeSpan T))
    (hs : HasWallSupportsOn sol T) :
    HalfPlaneSystem.IsSolutionOn wallLaw wallCoefficient (1 / 16)
      (HalfPlaneSystem.fieldsOfBoussinesq sol) (Boussinesq.HalfPlane.lifeSpan T) := by
  have hreg := h.regularity
  -- At every time the fields vanish outside a disc of radius below `1/16`.
  have hsupp : ∀ t ∈ lifeSpan T, ∃ ρ < (1 / 16 : ℝ), ∀ y : ℝ^2, 0 ≤ y 1 → ρ ≤ ‖y‖ →
      sol.vorticity y t = 0 ∧ sol.temperature y t = 0 := fun t ht ↦ by
    obtain ⟨ρ, hρ, h'⟩ := hs t ht
    exact ⟨ρ, hρ, fun y hy hyρ ↦ (h' t ⟨ht.1, le_rfl⟩ y hy hyρ).symm⟩
  have hω1 : ∀ t ∈ lifeSpan T, ContDiff ℝ 1 (fun y ↦ sol.vorticity y t) := fun t ht ↦
    contDiffOn_univ.1 (hreg.vorticity_contDiffOn.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ ↦ ⟨mem_univ _, ht⟩)
  have hz : ∀ t ∈ lifeSpan T, ∃ ρ < (1 / 16 : ℝ), ∀ y : ℝ^2, 0 ≤ y 1 → ρ < ‖y‖ →
      sol.vorticity y t = 0 ∧ sol.temperature y t = 0 := fun t ht ↦ by
    obtain ⟨ρ, hρ, hsl⟩ := hsupp t ht
    exact ⟨ρ, hρ, fun y hy hyρ ↦ hsl y hy hyρ.le⟩
  -- The vorticity is odd in `x`, because its stream function is.
  have hodd : ∀ t ∈ lifeSpan T, IsTangentiallyOdd (fun y ↦ sol.vorticity y t) := fun t ht ↦ by
    obtain ⟨ρ, hρ, hsl⟩ := hsupp t ht
    exact (h.stream t ht).isTangentiallyOdd (hω1 t ht).continuous (by linarith)
      fun y hy hyρ ↦ (hsl y hy hyρ).1
  have hfar : ∀ s ∈ lifeSpan T, ∀ y : ℝ^2, 0 ≤ y 1 → 1 / 16 ≤ ‖y‖ →
      sol.vorticity y s = 0 ∧ sol.temperature y s = 0 := fun s hs' y hy hy16 ↦ by
    obtain ⟨ρ, hρ, hsl⟩ := hsupp s hs'
    exact hsl y hy (by linarith)
  -- Regularity, then the two equations at a point of the open upper half-plane: in the cell the
  -- velocity acts as the wall law and the coefficient is `r⁻⁴`; outside the cell every term
  -- vanishes. Last, the support.
  refine ⟨hreg.vorticity_contDiffOn, hreg.temperature_contDiffOn,
    fun ht ↦ hreg.vorticity_differentiableAt_time ht,
    fun ht ↦ hreg.temperature_differentiableAt_time ht, fun {x t} hx ht ↦ ?_,
    fun {x t} hx ht ↦ ?_, ?_⟩
  · obtain ⟨ρ, hρ, hzt⟩ := hz t ht
    by_cases hD : x ∈ rescaledDomain 1
    · have he := h.vorticity_equation t ht x hD
      rw [advectiveDerivative_rescaledVelocity_eq_wallLaw (hω1 t ht).continuous.continuousOn
        (hodd t ht) hρ (fun y hy hyρ ↦ (hzt y hy hyρ).1) (h.stream t ht)
        (fun y hy hyρ ↦ (hzt y hy hyρ).1) hx,
        ← wallCoefficient_mul_eq_div hρ (fun y hy hyρ ↦ (hzt y hy hyρ).2) hx] at he
      exact he
    · have h1 := one_le_norm_of_notMem_rescaledDomain hx hD
      have hd : deriv (fun s ↦ sol.vorticity x s) t = 0 :=
        deriv_eq_zero_of_eqOn_lifeSpan ht (hreg.vorticity_differentiableAt_time ht)
          fun s hs ↦ (hfar s hs x hx.le (by linarith)).1
      change deriv (fun s ↦ sol.vorticity x s) t + PDE.advectiveDerivative
        (wallLaw fun y ↦ sol.vorticity y t) (fun y ↦ sol.vorticity y t) x =
          wallCoefficient x * PDE.partialDeriv 0 (fun y ↦ sol.temperature y t) x
      rw [hd, PDE.advectiveDerivative,
        fderiv_eq_zero_of_eq_zero (fun y hy hyρ ↦ (hzt y hy hyρ).1) hx (by linarith),
        partialDeriv_eq_zero_of_eq_zero (fun y hy hyρ ↦ (hzt y hy hyρ).2) 0 hx (by linarith)]
      simp
  · obtain ⟨ρ, hρ, hzt⟩ := hz t ht
    by_cases hD : x ∈ rescaledDomain 1
    · have he := h.temperature_equation t ht x hD
      rw [advectiveDerivative_rescaledVelocity_eq_wallLaw (hω1 t ht).continuous.continuousOn
        (hodd t ht) hρ (fun y hy hyρ ↦ (hzt y hy hyρ).1) (h.stream t ht)
        (fun y hy hyρ ↦ (hzt y hy hyρ).2) hx] at he
      exact he
    · have h1 := one_le_norm_of_notMem_rescaledDomain hx hD
      have hd : deriv (fun s ↦ sol.temperature x s) t = 0 :=
        deriv_eq_zero_of_eqOn_lifeSpan ht (hreg.temperature_differentiableAt_time ht)
          fun s hs ↦ (hfar s hs x hx.le (by linarith)).2
      change deriv (fun s ↦ sol.temperature x s) t + PDE.advectiveDerivative
        (wallLaw fun y ↦ sol.vorticity y t) (fun y ↦ sol.temperature y t) x = 0
      rw [hd, PDE.advectiveDerivative,
        fderiv_eq_zero_of_eq_zero (fun y hy hyρ ↦ (hzt y hy hyρ).2) hx (by linarith)]
      simp
  · intro a b hab
    by_cases hab' : a ≤ b
    · have hb : b ∈ lifeSpan T := hab ⟨hab', le_rfl⟩
      have ha : 0 ≤ a := (hab ⟨le_rfl, hab'⟩).1
      obtain ⟨ρ, hρ, hsl⟩ := hs b hb
      exact ⟨ρ, hρ, fun t ht y hy hyρ ↦ (hsl t ⟨ha.trans ht.1, ht.2⟩ y hy hyρ.le).symm⟩
    · refine ⟨0, by norm_num, fun t ht ↦ absurd (ht.1.trans ht.2) hab'⟩

/-- **A solution of the physical system in the class of the local theory solves the wall
system.** Proof: `isSolutionOn_of_supports` with the supports of the slices. -/
theorem IsWallSolutionOn.isSolutionOn (h : IsWallSolutionOn sol (lifeSpan T))
    (hs : HasWallSlicesOn k α sol T) :
    HalfPlaneSystem.IsSolutionOn wallLaw wallCoefficient (1 / 16)
      (HalfPlaneSystem.fieldsOfBoussinesq sol) (Boussinesq.HalfPlane.lifeSpan T) :=
  h.isSolutionOn_of_supports hs.hasWallSupportsOn

/-- **Uniqueness with supports below `1/16`.** Two solutions of the physical system near the wall
with the same data whose fields vanish outside a disk of radius below `1/16` on every compact
interval of times agree on `H̄` at every common time. Proof: both solve the half-plane system with
the wall law (`isSolutionOn_of_supports`), for which uniqueness is known. -/
theorem IsWallSolutionOn.eq_of_hasWallSupportsOn {ω₀ θ₀ : ℝ^2 → ℝ} {T' : ℝ≥0∞}
    {sol' : VorticityStreamFields} (h : IsWallSolutionOn sol (lifeSpan T))
    (hd : HasInitialData sol ω₀ θ₀) (hs : HasWallSupportsOn sol T)
    (h' : IsWallSolutionOn sol' (lifeSpan T')) (hd' : HasInitialData sol' ω₀ θ₀)
    (hs' : HasWallSupportsOn sol' T') :
    ∀ t ∈ lifeSpan (min T T'), ∀ x : ℝ^2, 0 ≤ x 1 →
      sol.vorticity x t = sol'.vorticity x t ∧ sol.temperature x t = sol'.temperature x t := by
  intro t ht x hx
  have hS := (h.isSolutionOn_of_supports hs).mono
    (Boussinesq.HalfPlane.lifeSpan_mono (min_le_left T T'))
  have hS' := (h'.isSolutionOn_of_supports hs').mono
    (Boussinesq.HalfPlane.lifeSpan_mono (min_le_right T T'))
  have h0 : (0 : ℝ) ∈ Boussinesq.HalfPlane.lifeSpan (min T T') :=
    ⟨le_rfl, (ENNReal.ofReal_le_ofReal ht.1).trans_lt ht.2⟩
  exact hS.eq_of_hasDataAt isVelocityLaw_wall isForcingCoefficient_wallCoefficient hS'
    (Boussinesq.HalfPlane.ordConnected_lifeSpan _) h0
    (fun y hy ↦ ⟨(hd y hy).1.trans (hd' y hy).1.symm, (hd y hy).2.trans (hd' y hy).2.symm⟩)
    ht ht.1 hx

/-- **Uniqueness in the class of the local theory.** Two solutions of the physical system near the
wall with the same data whose slices are in the class agree on `H̄` at every common time. It is
the uniqueness clause of the well-posedness near the wall. Proof: `eq_of_hasWallSupportsOn` with
the supports of the slices. -/
theorem IsWallSolutionOn.eq_of_hasInitialData {ω₀ θ₀ : ℝ^2 → ℝ} {T' : ℝ≥0∞}
    {sol' : VorticityStreamFields} (h : IsWallSolutionOn sol (lifeSpan T))
    (hd : HasInitialData sol ω₀ θ₀) (hs : HasWallSlicesOn k α sol T)
    (h' : IsWallSolutionOn sol' (lifeSpan T')) (hd' : HasInitialData sol' ω₀ θ₀)
    (hs' : HasWallSlicesOn k α sol' T') :
    ∀ t ∈ lifeSpan (min T T'), ∀ x : ℝ^2, 0 ≤ x 1 →
      sol.vorticity x t = sol'.vorticity x t ∧ sol.temperature x t = sol'.temperature x t :=
  h.eq_of_hasWallSupportsOn hd hs.hasWallSupportsOn h' hd' hs'.hasWallSupportsOn

end Euler.BoundaryBlowup
