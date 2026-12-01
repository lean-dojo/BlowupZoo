/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Interfaces.WellPosedness
public import EulerBlowup.Boundary.LocalTheory.WallCoefficient
public import PDE.Analysis.Calculus.SmoothFamilyEvolution
import EulerBlowup.Boundary.SupportTransport
import PDE.FDeriv.PartialDeriv.OpenSet
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The origin jets of the physical system near the wall

## Motivation

The normalization (6.69) of the rescaled system is written with `∂ₓω(0)`, `∂ₓₓθ(0)` and
`∂ₓu(0)` at the wall point. How do these numbers evolve along a solution of the Euler system
near the wall? The answer is a pair of ordinary differential equations in which the factor
`r⁻⁴` and the term `(C_l / r) φ` of the cylinder leave no trace, and it is what keeps the traces
of the normalized solution constant (step 1 of the Euler outline, the normalized dynamic
rescaling equations; question `bb-steps`).

## The idea

Let `P` be a solution of the physical system near the wall (`IsWallSolutionOn`) with a particle
field `v` (`IsWallParticleField`). At the wall point `0` the stream function of the cell
vanishes together with its derivatives along the wall and, by its oddness in `x`, its
derivative across the wall, so `0` is a stagnation point. With `w(t) = ∂ₓω(0, t)`,
`h(t) = ∂ₓₓθ(0, t)` and the strain `s(t) = ∂ₓu(0, t)` (`wallStrain`), the origin jets solve

```text
w' = -s w + h,     h' = -2 s h
```

at positive times. The proof writes the right sides of the transport equations with the
particle field, which agrees with the velocity near the support and whose spatial derivatives
of order at most two are jointly continuous, and with the smooth coefficient
`wallCoefficient = r⁻⁴` near the wall. These tendencies are smooth families, so the time
derivatives of the jets at the boundary point `0` are the jets of the tendencies there
(`PDE.Analysis.IsSmoothFamilyOn.hasDerivAt_iteratedPartialDeriv`). At `0` the particle field
vanishes, it is tangent to the wall, `∂ₓθ(0) = 0` by the evenness of `θ` in `x`, and the
coefficient is `1` with `∂ₓ r⁻⁴ = 0`. The Euler term `(C_l / r) φ` of the velocity does not
change `∂ₓu(0)`, since `φ` vanishes on the wall.

## Main results

* `wallStrain`: the strain `∂ₓu(0, t)` of the physical system (definition).
* `hasDerivAt_vorticityXAtOrigin`: `w' = -s w + h` at positive times, for **all** solutions of
  the physical system near the wall with a particle field whose vorticity and temperature
  slices are smooth families of orders two and three.
* `hasDerivAt_temperatureXXAtOrigin`: `h' = -2 s h` at positive times, for **all** such
  solutions with a temperature even in `x`.
* `IsRescaledStream.rescaledVelocity_zero`, `IsWallParticleField.apply_zero`: the wall point is
  a stagnation point of the velocity of the cell and of the particle field (**all** cell streams
  at the scale one).
* `wallStrain_eq`, `continuousOn_wallStrain`: the strain is the derivative of the particle field at
  the wall point, and it is continuous on the life span (**all** solutions with a particle field).
* `HasWallSlicesOn.contDiff_vorticity`, `HasWallSlicesOn.contDiff_temperature`: the slices of a
  solution in the class are `C^k` and `C^{k+1}` (**all** `k`).
* `continuousOn_vorticityXAtOrigin_of_isSmoothFamilyOn`,
  `continuousOn_temperatureXXAtOrigin_of_isSmoothFamilyOn`: the traces are continuous in time
  (**all** smooth families of the stated orders).
* `IsRescaledStream.differentiableAt_rescaledVelocity_zero`, `IsWallParticleField.contDiff`,
  `IsWallParticleField.contDiff_apply`: regularity of the velocity and of the particle field
  (**all** cell streams at the scale one and all particle fields).

## Relations

The classes `IsWallSolutionOn`, `HasWallSlicesOn` and `IsWallParticleField` are defined in
`Interfaces/WellPosedness.lean`. The coefficient is `wallCoefficient` with `wallCoefficient_eq`
(`LocalTheory/WallCoefficient.lean`). The derivative along the wall of a function that vanishes
on the wall is `partialDeriv_zero_eq_zero_of_boundary` (`SupportTransport.lean`).

`Traces.lean` combines the two jet equations with the scale laws to prove that the traces of
the normalized rescaled solution are constant. `Rescaling.lean` uses the strain and the
continuity of the traces to define the rates of the normalization. `Existence.lean`,
`Stability/WallHistory.lean` and `Blowup/LiftSolution.lean` use the regularity of the slices,
and `ParticleField.lean` uses `IsWallParticleField.apply_zero`.

## What stays open

The jet equations are proved at positive times; the time `0` is reached by continuity where it
is needed. The evenness of the temperature in `x` is a hypothesis of the second equation.
-/

@[expose] public noncomputable section

open PDE (contDiff_partialDeriv_of_succ fderiv_apply_eq_sum_smul_partialDeriv partialDeriv_add
  partialDeriv_mul)

namespace Euler.BoundaryBlowup

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE.Common PDE.Analysis
open PDE (advectiveDerivative)
open Boussinesq.HalfPlane (lifeSpan)
open scoped Topology NNReal ENNReal

set_option linter.missingDocs true

/-- The strain `∂ₓu(0, t)` of the physical system: the horizontal derivative at the wall point of
the first component of the velocity of the stream function of the cell. -/
def wallStrain (P : VorticityStreamFields) (t : ℝ) : ℝ :=
  (∂[(0 : Fin 2)] (fun x ↦ rescaledVelocity 1 (fun q ↦ P.streamFunction q t) x 0)) 0

/-! ### Calculus at the wall point -/

section Calculus

/-- Two functions differentiable at `x` that agree near `x` on the line through `x` in the
direction `eᵢ` have the same partial derivative `∂ᵢ` at `x`. -/
private theorem partialDeriv_eq_of_eventuallyEq_line {f g : ℝ^2 → ℝ} {i : Fin 2} {x : ℝ^2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h : ∀ᶠ s : ℝ in 𝓝 0, f (x + s • EuclideanSpace.single i (1 : ℝ)) =
      g (x + s • EuclideanSpace.single i (1 : ℝ))) :
    (∂[i] f) x = (∂[i] g) x := by
  have hf' := hf.lineDeriv_eq_fderiv (v := EuclideanSpace.single i (1 : ℝ))
  have hg' := hg.lineDeriv_eq_fderiv (v := EuclideanSpace.single i (1 : ℝ))
  simp only [PDE.partialDeriv, ← hf', ← hg', lineDeriv]
  exact Filter.EventuallyEq.deriv_eq h

/-- A differentiable function that vanishes on the closed upper part of the vertical axis has zero
vertical derivative at the origin. -/
private theorem partialDeriv_one_eq_zero_of_axis {f : ℝ^2 → ℝ} (hf : DifferentiableAt ℝ f 0)
    (h : ∀ s : ℝ, 0 ≤ s → f (s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0) :
    (∂[(1 : Fin 2)] f) 0 = 0 := by
  set e : ℝ^2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hline : HasDerivAt (fun s : ℝ ↦ f (s • e)) (fderiv ℝ f 0 e) 0 := by
    have hpath : HasDerivAt (fun s : ℝ ↦ s • e) e 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
    have hf' : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • e) := by
      rw [zero_smul]
      exact hf.hasFDerivAt
    exact hf'.comp_hasDerivAt (x := (0 : ℝ)) hpath
  have h1 := hline.hasDerivWithinAt (s := Ici 0)
  have h2 : HasDerivWithinAt (fun s : ℝ ↦ f (s • e)) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr (fun s hs ↦ h s hs) (h 0 le_rfl)
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ h1 h2

/-- A differentiable function even in `x` on the closed upper half-plane has zero horizontal
derivative at the origin. -/
private theorem partialDeriv_zero_eq_zero_of_even {f : ℝ^2 → ℝ} (hf : DifferentiableAt ℝ f 0)
    (heven : IsTangentiallyEven f) : (∂[(0 : Fin 2)] f) 0 = 0 := by
  set e : ℝ^2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  set g : ℝ → ℝ := fun s ↦ f (s • e)
  have hline : HasDerivAt g (fderiv ℝ f 0 e) 0 := by
    have hpath : HasDerivAt (fun s : ℝ ↦ s • e) e 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
    have hf' : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • e) := by
      rw [zero_smul]
      exact hf.hasFDerivAt
    exact hf'.comp_hasDerivAt (x := (0 : ℝ)) hpath
  have hsymm : (fun s ↦ g (-s)) = g := by
    funext s
    have hσ : coordinateReflection (0 : Fin 2) (s • e) = (-s) • e := by
      ext i
      fin_cases i <;> simp [e, coordinateReflection_apply_same]
    have := heven (s • e) (by simp [e])
    simp only [g]
    rw [← hσ, this]
  have hneg : HasDerivAt (fun s ↦ g (-s)) (-(fderiv ℝ f 0 e)) 0 := by
    have hl : HasDerivAt g (fderiv ℝ f 0 e) (-(0 : ℝ)) := by
      rw [neg_zero]
      exact hline
    have := hl.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    rw [mul_neg_one] at this
    exact this
  rw [hsymm] at hneg
  have := hline.unique hneg
  change fderiv ℝ f 0 e = 0
  linarith

/-- **The product rule for second derivatives**:
`∂ᵢ∂ᵢ(f g) = ∂ᵢ∂ᵢf g + 2 ∂ᵢf ∂ᵢg + f ∂ᵢ∂ᵢg` for `C²` functions. -/
private theorem partialDeriv_partialDeriv_mul {f g : ℝ^2 → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (i : Fin 2) (x : ℝ^2) :
    (∂[i] (fun y ↦ (∂[i] (fun z ↦ f z * g z)) y)) x =
      (∂[i] (fun y ↦ (∂[i] f) y)) x * g x + 2 * ((∂[i] f) x * (∂[i] g) x) +
        f x * (∂[i] (fun y ↦ (∂[i] g) y)) x := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf1 : Differentiable ℝ (fun y ↦ (∂[i] f) y) :=
    (contDiff_partialDeriv_of_succ (m := 1) hf).differentiable one_ne_zero
  have hg1 : Differentiable ℝ (fun y ↦ (∂[i] g) y) :=
    (contDiff_partialDeriv_of_succ (m := 1) hg).differentiable one_ne_zero
  have h1 : (fun y ↦ (∂[i] (fun z ↦ f z * g z)) y) =
      fun y ↦ (∂[i] f) y * g y + f y * (∂[i] g) y :=
    funext fun y ↦ partialDeriv_mul (hfd y) (hgd y)
  have ha : DifferentiableAt ℝ (fun y ↦ (∂[i] f) y * g y) x := (hf1 x).mul (hgd x)
  have hb : DifferentiableAt ℝ (fun y ↦ f y * (∂[i] g) y) x := (hfd x).mul (hg1 x)
  rw [h1]
  calc (∂[i] (fun y ↦ (∂[i] f) y * g y + f y * (∂[i] g) y)) x
      = (∂[i] (fun y ↦ (∂[i] f) y * g y)) x + (∂[i] (fun y ↦ f y * (∂[i] g) y)) x :=
        partialDeriv_add ha hb
    _ = _ := by
        rw [partialDeriv_mul (hf1 x) (hgd x), partialDeriv_mul (hfd x) (hg1 x)]
        ring

end Calculus

/-! ### The stagnation point and the strain -/

section Stagnation

variable {ω φ : ℝ^2 → ℝ}

/-- **The wall point is a stagnation point**: the velocity of the stream function of the cell
vanishes at `0`. -/
theorem IsRescaledStream.rescaledVelocity_zero (h : IsRescaledStream 1 ω φ) :
    rescaledVelocity 1 φ 0 = 0 := by
  have hd : DifferentiableAt ℝ φ 0 := h.contDiff.differentiable (by norm_num) 0
  have hφ0 : φ 0 = 0 := h.boundary 0 (Or.inl (by simp))
  have h0 : (∂[(0 : Fin 2)] φ) 0 = 0 :=
    partialDeriv_zero_eq_zero_of_boundary (fun x hx ↦ h.boundary x (Or.inl hx)) (by simp)
  have h1 : (∂[(1 : Fin 2)] φ) 0 = 0 := by
    refine partialDeriv_one_eq_zero_of_axis hd fun s hs ↦ ?_
    set x : ℝ^2 := s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hσ : coordinateReflection (0 : Fin 2) x = x := by
      ext i
      fin_cases i <;> simp [x, coordinateReflection_apply_same]
    have := h.odd x (by simpa [x] using hs)
    rw [hσ] at this
    linarith
  ext i
  fin_cases i <;> simp [rescaledVelocity, hφ0, h0, h1]

/-- The first velocity component of the stream function of the cell is differentiable where the
radius does not vanish. -/
theorem IsRescaledStream.differentiableAt_rescaledVelocity_zero (h : IsRescaledStream 1 ω φ)
    {x : ℝ^2} (hx : radius 1 x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ rescaledVelocity 1 φ y 0) x := by
  have hφ1 : Differentiable ℝ (fun y ↦ (∂[(1 : Fin 2)] φ) y) :=
    (contDiff_partialDeriv_of_succ (m := 1) h.contDiff).differentiable one_ne_zero
  have hr : DifferentiableAt ℝ (radius 1) x := by
    unfold radius
    fun_prop
  have heq : (fun y ↦ rescaledVelocity 1 φ y 0) =
      fun y ↦ -(∂[(1 : Fin 2)] φ) y + (radius 1 y)⁻¹ * φ y := by
    funext y
    simp [rescaledVelocity]
  rw [heq]
  exact (hφ1 x).neg.add ((hr.inv hx).mul
    (h.contDiff.differentiable (by norm_num) x))

variable {P : VorticityStreamFields} {T : ℝ≥0∞} {v : ℝ → ℝ^2 → ℝ^2}

/-- The particle field is a `C²` map at every time of the life span. -/
theorem IsWallParticleField.contDiff (hv : IsWallParticleField P v T) {t : ℝ}
    (ht : t ∈ lifeSpan T) : ContDiff ℝ 2 (v t) :=
  (hv.smooth t ht).contDiff ⟨ht.1, le_rfl⟩

/-- The components of the particle field are `C²` at every time of the life span. -/
theorem IsWallParticleField.contDiff_apply (hv : IsWallParticleField P v T) {t : ℝ}
    (ht : t ∈ lifeSpan T) (i : Fin 2) : ContDiff ℝ 2 (fun x ↦ v t x i) :=
  (contDiff_piLp (p := (2 : ℝ≥0∞))).1 (hv.contDiff ht) i

/-- The particle field vanishes at the wall point. -/
theorem IsWallParticleField.apply_zero (hsol : IsWallSolutionOn P (lifeSpan T))
    (hv : IsWallParticleField P v T) {t : ℝ} (ht : t ∈ lifeSpan T) : v t 0 = 0 := by
  rw [hv.eq_velocity t ht 0 (by simp) (by norm_num)]
  exact (hsol.stream t ht).rescaledVelocity_zero

/-- **The strain through the particle field**: `∂ₓu(0, t)` is the horizontal derivative at `0` of
the first component of the particle field. -/
theorem wallStrain_eq (hsol : IsWallSolutionOn P (lifeSpan T)) (hv : IsWallParticleField P v T)
    {t : ℝ} (ht : t ∈ lifeSpan T) :
    wallStrain P t = (∂[(0 : Fin 2)] (fun x ↦ v t x 0)) 0 := by
  refine partialDeriv_eq_of_eventuallyEq_line
    ((hsol.stream t ht).differentiableAt_rescaledVelocity_zero (by simp [radius]))
    (((hv.contDiff_apply ht 0).differentiable (by norm_num)) 0) ?_
  filter_upwards [ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs
  have hs' : |s| < 1 / 4 := by simpa using hs
  have h1 : (0 + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
  have hn : ‖0 + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ < 1 / 4 := by
    simpa [norm_smul] using hs'
  rw [hv.eq_velocity t ht _ h1.ge hn]

/-- **The strain is continuous** on the life span. -/
theorem continuousOn_wallStrain (hsol : IsWallSolutionOn P (lifeSpan T))
    (hv : IsWallParticleField P v T) : ContinuousOn (wallStrain P) (lifeSpan T) := by
  intro t ht
  obtain ⟨t₁, ht₁, htt₁⟩ := exists_gt_mem_lifeSpan ht
  have hsub : Icc 0 t₁ ⊆ lifeSpan T := Boussinesq.HalfPlane.Icc_subset_lifeSpan ht₁
  have hfam : IsSmoothFamilyOn 1 (fun s x ↦ v s x 0) (Icc 0 t₁) :=
    ((hv.smooth t₁ ht₁).clm_comp (EuclideanSpace.proj (0 : Fin 2))).mono (by norm_num)
      |>.congr fun _ _ ↦ rfl
  have hc : ContinuousOn (wallStrain P) (Icc 0 t₁) :=
    (IsSmoothFamilyOn.continuousOn_iteratedPartialDeriv_apply [0] hfam 0).congr
      fun s hs ↦ wallStrain_eq hsol hv (hsub hs)
  refine (hc t ⟨ht.1, htt₁.le⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.2 ⟨Iio t₁, isOpen_Iio, htt₁, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩

end Stagnation

/-! ### The jet equations -/

section Jets

variable {P : VorticityStreamFields} {T : ℝ≥0∞} {v : ℝ → ℝ^2 → ℝ^2}

/-- The vorticity slices of a solution with slices in the class are `C^k`. -/
theorem HasWallSlicesOn.contDiff_vorticity {k : ℕ} {α : ℝ≥0} (h : HasWallSlicesOn k α P T)
    {t : ℝ} (ht : t ∈ lifeSpan T) : ContDiff ℝ k (fun x ↦ P.vorticity x t) := by
  obtain ⟨ρ, -, hs⟩ := h t ht
  exact (hs t ⟨ht.1, le_rfl⟩).vorticity_holder.1

/-- The temperature slices of a solution with slices in the class are `C^{k+1}`. -/
theorem HasWallSlicesOn.contDiff_temperature {k : ℕ} {α : ℝ≥0} (h : HasWallSlicesOn k α P T)
    {t : ℝ} (ht : t ∈ lifeSpan T) : ContDiff ℝ (k + 1 : ℕ) (fun x ↦ P.temperature x t) := by
  obtain ⟨ρ, -, hs⟩ := h t ht
  exact (hs t ⟨ht.1, le_rfl⟩).temperature_holder.1

/-- The trace `∂ₓω(0, t)` is continuous where the vorticity slices form a smooth family of order
one. -/
theorem continuousOn_vorticityXAtOrigin_of_isSmoothFamilyOn {I : Set ℝ}
    (hω : IsSmoothFamilyOn 1 (fun s x ↦ P.vorticity x s) I) :
    ContinuousOn (vorticityXAtOrigin P) I :=
  IsSmoothFamilyOn.continuousOn_iteratedPartialDeriv_apply [0] hω 0

/-- The trace `∂ₓₓθ(0, t)` is continuous where the temperature slices form a smooth family of
order two. -/
theorem continuousOn_temperatureXXAtOrigin_of_isSmoothFamilyOn {I : Set ℝ}
    (hθ : IsSmoothFamilyOn 2 (fun s x ↦ P.temperature x s) I) :
    ContinuousOn (temperatureXXAtOrigin P) I :=
  IsSmoothFamilyOn.continuousOn_iteratedPartialDeriv_apply [0, 0] hθ 0

/-- The right side `r⁻⁴ ∂ₓθ - v · ∇ω` of the vorticity equation, written with the particle field
`v` and the smooth coefficient `wallCoefficient`. -/
private def vorticityTendency (P : VorticityStreamFields) (v : ℝ → ℝ^2 → ℝ^2) (s : ℝ)
    (y : ℝ^2) : ℝ :=
  wallCoefficient y * (∂[(0 : Fin 2)] (fun x ↦ P.temperature x s)) y +
    -v s y 0 * (∂[(0 : Fin 2)] (fun x ↦ P.vorticity x s)) y +
    -v s y 1 * (∂[(1 : Fin 2)] (fun x ↦ P.vorticity x s)) y

/-- The right side `-v · ∇θ` of the temperature equation, written with the particle field `v`. -/
private def temperatureTendency (P : VorticityStreamFields) (v : ℝ → ℝ^2 → ℝ^2) (s : ℝ)
    (y : ℝ^2) : ℝ :=
  -v s y 0 * (∂[(0 : Fin 2)] (fun x ↦ P.temperature x s)) y +
    -v s y 1 * (∂[(1 : Fin 2)] (fun x ↦ P.temperature x s)) y

/-- The negated components of a smooth family of vector fields are smooth families. -/
private theorem isSmoothFamilyOn_neg_apply {m : ℕ} {I : Set ℝ} (hv : IsSmoothFamilyOn m v I)
    (i : Fin 2) : IsSmoothFamilyOn m (fun s y ↦ -v s y i) I :=
  (hv.clm_comp (-(EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ))).congr fun _ _ ↦ funext fun _ ↦ by simp

/-- A coordinate derivative of a smooth family of order `m + 1` is a smooth family of order
`m`. -/
private theorem isSmoothFamilyOn_partialDeriv {m : ℕ} {F : ℝ → ℝ^2 → ℝ} {I : Set ℝ}
    (hF : IsSmoothFamilyOn (m + 1) F I) (i : Fin 2) :
    IsSmoothFamilyOn m (fun s y ↦ (∂[i] (F s)) y) I :=
  (hF.iteratedPartialDeriv (m := m) [i]).congr fun _ _ ↦ rfl

/-- Products of scalar smooth families are smooth families. -/
private theorem isSmoothFamilyOn_mul {m : ℕ} {F G : ℝ → ℝ^2 → ℝ} {I : Set ℝ}
    (hF : IsSmoothFamilyOn m F I) (hG : IsSmoothFamilyOn m G I) :
    IsSmoothFamilyOn m (fun s y ↦ F s y * G s y) I :=
  (hF.bilinear (ContinuousLinearMap.mul ℝ ℝ) hG).congr fun _ _ ↦ funext fun _ ↦ by simp

/-- Points of the open quarter disc `{0 < y, |x| < 1/4}` lie in the central cell, where the
particle field is the velocity. -/
private theorem mem_rescaledDomain_of_mem {y : ℝ^2}
    (hy : y ∈ upperHalfPlane ∩ ball (0 : ℝ^2) (1 / 4)) :
    y ∈ rescaledDomain 1 ∧ 0 ≤ y 1 ∧ ‖y‖ < 1 / 4 ∧ ‖y‖ ≤ 1 / 2 := by
  have h1 : 0 < y 1 := hy.1
  have hn : ‖y‖ < 1 / 4 := by simpa using hy.2
  have h0' : |y 0| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le (p := 2) y 0
  have h1' : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le (p := 2) y 1
  refine ⟨⟨by linarith, h1, by linarith [le_abs_self (y 1)]⟩, h1.le, hn, by linarith⟩

/-- The wall point is in the closure of the open quarter disc. -/
private theorem zero_mem_closure :
    (0 : ℝ^2) ∈ closure (upperHalfPlane ∩ ball (0 : ℝ^2) (1 / 4)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ := min ε (1 / 4) / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hδε : δ < ε := by linarith [min_le_left ε (1 / 4)]
  have hδ4 : δ < 1 / 4 := by linarith [min_le_right ε (1 / 4)]
  have hnorm : ‖EuclideanSpace.single (1 : Fin 2) δ‖ = δ := by
    simp [abs_of_pos hδ]
  refine ⟨EuclideanSpace.single (1 : Fin 2) δ, ⟨?_, ?_⟩, ?_⟩
  · change 0 < (EuclideanSpace.single (1 : Fin 2) δ) 1
    simpa using hδ
  · rw [mem_ball_zero_iff, hnorm]
    exact hδ4
  · rw [dist_zero_left, hnorm]
    exact hδε

/-- The coefficient `r⁻⁴` is `1` on the wall near the wall point, with zero derivative along the
wall there. -/
private theorem wallCoefficient_zero_and_partialDeriv :
    wallCoefficient 0 = 1 ∧ (∂[(0 : Fin 2)] wallCoefficient) 0 = 0 := by
  have hκd : Differentiable ℝ wallCoefficient :=
    isForcingCoefficient_wallCoefficient.contDiff.differentiable (by simp)
  refine ⟨by rw [wallCoefficient_eq (by simp)]; simp [radius], ?_⟩
  have h := partialDeriv_eq_of_eventuallyEq_line (i := 0) (x := 0) (hκd 0)
    (differentiableAt_const (1 : ℝ)) ?_
  · rw [h]
    simp [PDE.partialDeriv]
  filter_upwards [ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
  have hs' : |s| < 1 / 2 := by simpa using hs
  rw [wallCoefficient_eq (by simpa [norm_smul] using hs'.le)]
  simp [radius]

/-- **The vorticity trace equation** `w' = -s w + h` of the physical system at positive times:
`w(t) = ∂ₓω(0, t)`, `h(t) = ∂ₓₓθ(0, t)` and `s(t) = ∂ₓu(0, t)`. With the equation of `h` it
makes the trace `ω̃_x(0)` of the normalized rescaled solution constant. Proof: near the wall
point the vorticity equation reads `ω_t = r⁻⁴ θ_x - v · ∇ω` with the particle field `v`; the
right side is a smooth family, so the time derivative of `∂ₓω(0, t)` is its `x`-derivative at
`0`, which is evaluated with `v(0) = 0`, the tangency of `v` and `r⁻⁴ = 1`, `∂ₓ r⁻⁴ = 0` at `0`. -/
theorem hasDerivAt_vorticityXAtOrigin (hsol : IsWallSolutionOn P (lifeSpan T))
    (hv : IsWallParticleField P v T)
    (hω : IsSmoothFamilyOn 2 (fun s x ↦ P.vorticity x s) (lifeSpan T))
    (hθ : IsSmoothFamilyOn 3 (fun s x ↦ P.temperature x s) (lifeSpan T))
    {t : ℝ} (ht : t ∈ lifeSpan T) (ht0 : 0 < t) :
    HasDerivAt (vorticityXAtOrigin P)
      (-wallStrain P t * vorticityXAtOrigin P t + temperatureXXAtOrigin P t) t := by
  obtain ⟨t₁, ht₁, htt₁⟩ := exists_gt_mem_lifeSpan ht
  have hJsub : Ioo 0 t₁ ⊆ lifeSpan T :=
    Ioo_subset_Icc_self.trans (Boussinesq.HalfPlane.Icc_subset_lifeSpan ht₁)
  have hv2 : IsSmoothFamilyOn 2 v (Ioo 0 t₁) := (hv.smooth t₁ ht₁).mono_set Ioo_subset_Icc_self
  have hω2 := hω.mono_set hJsub
  have hθ3 := hθ.mono_set hJsub
  have hκ : IsSmoothFamilyOn 1 (fun (_ : ℝ) y ↦ wallCoefficient y) (Ioo 0 t₁) :=
    isSmoothFamilyOn_const (isForcingCoefficient_wallCoefficient.contDiff.of_le (by simp))
  have hG : IsSmoothFamilyOn 1 (vorticityTendency P v) (Ioo 0 t₁) :=
    (((isSmoothFamilyOn_mul hκ (isSmoothFamilyOn_partialDeriv (hθ3.mono (by norm_num)) 0)).add
      (isSmoothFamilyOn_mul ((isSmoothFamilyOn_neg_apply hv2 0).mono (by norm_num))
        (isSmoothFamilyOn_partialDeriv hω2 0))).add
      (isSmoothFamilyOn_mul ((isSmoothFamilyOn_neg_apply hv2 1).mono (by norm_num))
        (isSmoothFamilyOn_partialDeriv hω2 1))).congr fun _ _ ↦ rfl
  have hFG : ∀ s ∈ Ioo 0 t₁, ∀ y ∈ upperHalfPlane ∩ ball (0 : ℝ^2) (1 / 4),
      HasDerivAt (fun ρ ↦ P.vorticity y ρ) (vorticityTendency P v s y) s := by
    intro s hs y hy
    have hs' := hJsub hs
    obtain ⟨hyD, hy1, hy4, hy2⟩ := mem_rescaledDomain_of_mem hy
    have he := hsol.vorticity_equation s hs' y hyD
    have hd := (hsol.regularity.vorticity_differentiableAt_time (x := y) hs').hasDerivAt
    have hadv : advectiveDerivative (rescaledVelocity 1 (fun q ↦ P.streamFunction q s))
        (fun x ↦ P.vorticity x s) y =
        v s y 0 * (∂[(0 : Fin 2)] (fun x ↦ P.vorticity x s)) y +
          v s y 1 * (∂[(1 : Fin 2)] (fun x ↦ P.vorticity x s)) y := by
      rw [PDE.advectiveDerivative, ← hv.eq_velocity s hs' y hy1 hy4,
        fderiv_apply_eq_sum_smul_partialDeriv, Fin.sum_univ_two, smul_eq_mul, smul_eq_mul]
    refine hd.congr_deriv ?_
    rw [vorticityTendency, wallCoefficient_eq hy2, one_div_mul_eq_div]
    linarith
  have hj := IsSmoothFamilyOn.hasDerivAt_iteratedPartialDeriv [0] isOpen_Ioo
    (isOpen_upperHalfPlane.inter isOpen_ball) (hω2.mono (by norm_num)) hG hFG ⟨ht0, htt₁⟩
    zero_mem_closure
  refine (hj : HasDerivAt (vorticityXAtOrigin P) _ t).congr_deriv ?_
  change (∂[(0 : Fin 2)] (vorticityTendency P v t)) 0 = _
  -- the pieces and their regularity
  have hκd : Differentiable ℝ wallCoefficient :=
    isForcingCoefficient_wallCoefficient.contDiff.differentiable (by simp)
  have hb : Differentiable ℝ (fun y ↦ (∂[(0 : Fin 2)] (fun x ↦ P.temperature x t)) y) :=
    (contDiff_partialDeriv_of_succ (m := 2) (hθ.contDiff ht)).differentiable (by norm_num)
  have hc (i : Fin 2) : Differentiable ℝ (fun y ↦ (∂[i] (fun x ↦ P.vorticity x t)) y) :=
    (contDiff_partialDeriv_of_succ (m := 1) (hω.contDiff ht)).differentiable (by norm_num)
  have ha (i : Fin 2) : Differentiable ℝ (fun y ↦ -v t y i) :=
    ((hv.contDiff_apply ht i).differentiable (by norm_num)).neg
  have hA : DifferentiableAt ℝ (fun y ↦ wallCoefficient y *
      (∂[(0 : Fin 2)] (fun x ↦ P.temperature x t)) y) 0 := (hκd 0).mul (hb 0)
  have hB (i : Fin 2) : DifferentiableAt ℝ (fun y ↦ -v t y i *
      (∂[i] (fun x ↦ P.vorticity x t)) y) 0 := (ha i 0).mul (hc i 0)
  have hsplit : (∂[(0 : Fin 2)] (vorticityTendency P v t)) 0 =
      (∂[(0 : Fin 2)] (fun y ↦ wallCoefficient y *
        (∂[(0 : Fin 2)] (fun x ↦ P.temperature x t)) y)) 0 +
      (∂[(0 : Fin 2)] (fun y ↦ -v t y 0 * (∂[(0 : Fin 2)] (fun x ↦ P.vorticity x t)) y)) 0 +
      (∂[(0 : Fin 2)] (fun y ↦ -v t y 1 * (∂[(1 : Fin 2)] (fun x ↦ P.vorticity x t)) y)) 0 := by
    change (∂[(0 : Fin 2)] (fun y ↦ (wallCoefficient y *
        (∂[(0 : Fin 2)] (fun x ↦ P.temperature x t)) y +
        -v t y 0 * (∂[(0 : Fin 2)] (fun x ↦ P.vorticity x t)) y) +
        -v t y 1 * (∂[(1 : Fin 2)] (fun x ↦ P.vorticity x t)) y)) 0 = _
    have hAB : DifferentiableAt ℝ (fun y ↦ wallCoefficient y *
        (∂[(0 : Fin 2)] (fun x ↦ P.temperature x t)) y +
        -v t y 0 * (∂[(0 : Fin 2)] (fun x ↦ P.vorticity x t)) y) 0 := hA.add (hB 0)
    rw [partialDeriv_add hAB (hB 1), partialDeriv_add hA (hB 0)]
  rw [hsplit, partialDeriv_mul (hκd 0) (hb 0), partialDeriv_mul (ha 0 0) (hc 0 0),
    partialDeriv_mul (ha 1 0) (hc 1 0)]
  -- the values at the wall point
  obtain ⟨hκ0, hκx⟩ := wallCoefficient_zero_and_partialDeriv
  have hv0 := hv.apply_zero hsol ht
  have hv00 : v t 0 0 = 0 := by rw [hv0]; rfl
  have hv01 : v t 0 1 = 0 := by rw [hv0]; rfl
  have ha0 : (∂[(0 : Fin 2)] (fun y ↦ -v t y 0)) 0 = -wallStrain P t := by
    rw [PDE.partialDeriv_neg_fun, wallStrain_eq hsol hv ht]
  have ha1 : (∂[(0 : Fin 2)] (fun y ↦ -v t y 1)) 0 = 0 := by
    refine partialDeriv_zero_eq_zero_of_boundary (fun y hy ↦ ?_) (by simp)
    rw [hv.tangent t ht y hy, neg_zero]
  rw [hκ0, hκx, hv00, hv01, ha0, ha1]
  change 0 * _ + 1 * temperatureXXAtOrigin P t + (-wallStrain P t * vorticityXAtOrigin P t +
    -0 * _) + (0 * _ + -0 * _) = _
  ring

/-- **The temperature trace equation** `h' = -2 s h` of the physical system at positive times,
for a temperature even in `x`: `h(t) = ∂ₓₓθ(0, t)` and `s(t) = ∂ₓu(0, t)`. With the equation of
`w` it makes the trace `θ̃_xx(0)` of the normalized rescaled solution constant. Proof: the
temperature equation reads `θ_t = -v · ∇θ` near the wall point; the time derivative of
`∂ₓₓθ(0, t)` is the second `x`-derivative of the right side at `0`, which is evaluated with the
product rule, `v(0) = 0`, the tangency of `v` and `∂ₓθ(0) = 0`. -/
theorem hasDerivAt_temperatureXXAtOrigin (hsol : IsWallSolutionOn P (lifeSpan T))
    (hv : IsWallParticleField P v T)
    (hθ : IsSmoothFamilyOn 3 (fun s x ↦ P.temperature x s) (lifeSpan T))
    {t : ℝ} (ht : t ∈ lifeSpan T) (ht0 : 0 < t)
    (heven : IsTangentiallyEven (fun x ↦ P.temperature x t)) :
    HasDerivAt (temperatureXXAtOrigin P)
      (-2 * wallStrain P t * temperatureXXAtOrigin P t) t := by
  obtain ⟨t₁, ht₁, htt₁⟩ := exists_gt_mem_lifeSpan ht
  have hJsub : Ioo 0 t₁ ⊆ lifeSpan T :=
    Ioo_subset_Icc_self.trans (Boussinesq.HalfPlane.Icc_subset_lifeSpan ht₁)
  have hv2 : IsSmoothFamilyOn 2 v (Ioo 0 t₁) := (hv.smooth t₁ ht₁).mono_set Ioo_subset_Icc_self
  have hθ3 := hθ.mono_set hJsub
  have hG : IsSmoothFamilyOn 2 (temperatureTendency P v) (Ioo 0 t₁) :=
    ((isSmoothFamilyOn_mul (isSmoothFamilyOn_neg_apply hv2 0)
        (isSmoothFamilyOn_partialDeriv hθ3 0)).add
      (isSmoothFamilyOn_mul (isSmoothFamilyOn_neg_apply hv2 1)
        (isSmoothFamilyOn_partialDeriv hθ3 1))).congr fun _ _ ↦ rfl
  have hFG : ∀ s ∈ Ioo 0 t₁, ∀ y ∈ upperHalfPlane ∩ ball (0 : ℝ^2) (1 / 4),
      HasDerivAt (fun ρ ↦ P.temperature y ρ) (temperatureTendency P v s y) s := by
    intro s hs y hy
    have hs' := hJsub hs
    obtain ⟨hyD, hy1, hy4, -⟩ := mem_rescaledDomain_of_mem hy
    have he := hsol.temperature_equation s hs' y hyD
    have hd := (hsol.regularity.temperature_differentiableAt_time (x := y) hs').hasDerivAt
    have hadv : advectiveDerivative (rescaledVelocity 1 (fun q ↦ P.streamFunction q s))
        (fun x ↦ P.temperature x s) y =
        v s y 0 * (∂[(0 : Fin 2)] (fun x ↦ P.temperature x s)) y +
          v s y 1 * (∂[(1 : Fin 2)] (fun x ↦ P.temperature x s)) y := by
      rw [PDE.advectiveDerivative, ← hv.eq_velocity s hs' y hy1 hy4,
        fderiv_apply_eq_sum_smul_partialDeriv, Fin.sum_univ_two, smul_eq_mul, smul_eq_mul]
    refine hd.congr_deriv ?_
    rw [temperatureTendency]
    linarith
  have hj := IsSmoothFamilyOn.hasDerivAt_iteratedPartialDeriv [0, 0] isOpen_Ioo
    (isOpen_upperHalfPlane.inter isOpen_ball) (hθ3.mono (by norm_num)) hG hFG ⟨ht0, htt₁⟩
    zero_mem_closure
  refine (hj : HasDerivAt (temperatureXXAtOrigin P) _ t).congr_deriv ?_
  change (∂[(0 : Fin 2)] (fun y ↦ (∂[(0 : Fin 2)] (temperatureTendency P v t)) y)) 0 = _
  -- the pieces and their regularity
  have hb (i : Fin 2) : ContDiff ℝ 2 (fun y ↦ (∂[i] (fun x ↦ P.temperature x t)) y) :=
    contDiff_partialDeriv_of_succ (m := 2) (hθ.contDiff ht)
  have ha (i : Fin 2) : ContDiff ℝ 2 (fun y ↦ -v t y i) := (hv.contDiff_apply ht i).neg
  have hp (i : Fin 2) : ContDiff ℝ 2 (fun y ↦ -v t y i * (∂[i] (fun x ↦ P.temperature x t)) y) :=
    (ha i).mul (hb i)
  have hp1 (i : Fin 2) : Differentiable ℝ (fun y ↦ (∂[(0 : Fin 2)] (fun z ↦
      -v t z i * (∂[i] (fun x ↦ P.temperature x t)) z)) y) :=
    (contDiff_partialDeriv_of_succ (m := 1) (hp i)).differentiable one_ne_zero
  have hfirst : (fun y ↦ (∂[(0 : Fin 2)] (temperatureTendency P v t)) y) =
      fun y ↦ (∂[(0 : Fin 2)] (fun z ↦ -v t z 0 *
          (∂[(0 : Fin 2)] (fun x ↦ P.temperature x t)) z)) y +
        (∂[(0 : Fin 2)] (fun z ↦ -v t z 1 *
          (∂[(1 : Fin 2)] (fun x ↦ P.temperature x t)) z)) y := by
    funext y
    exact partialDeriv_add (((hp 0).differentiable (by norm_num)) y)
      (((hp 1).differentiable (by norm_num)) y)
  rw [hfirst, partialDeriv_add (hp1 0 0) (hp1 1 0),
    partialDeriv_partialDeriv_mul (ha 0) (hb 0), partialDeriv_partialDeriv_mul (ha 1) (hb 1)]
  -- the values at the wall point
  have hv0 := hv.apply_zero hsol ht
  have hv00 : -v t 0 0 = 0 := by rw [hv0]; simp
  have hv01 : -v t 0 1 = 0 := by rw [hv0]; simp
  have ha0 : (∂[(0 : Fin 2)] (fun y ↦ -v t y 0)) 0 = -wallStrain P t := by
    rw [PDE.partialDeriv_neg_fun, wallStrain_eq hsol hv ht]
  have hline : ∀ y : ℝ^2, y 1 = 0 → -v t y 1 = 0 := fun y hy ↦ by
    rw [hv.tangent t ht y hy, neg_zero]
  have ha1 : (∂[(0 : Fin 2)] (fun y ↦ -v t y 1)) 0 = 0 :=
    partialDeriv_zero_eq_zero_of_boundary hline (by simp)
  have ha11 : (∂[(0 : Fin 2)] (fun y ↦ (∂[(0 : Fin 2)] (fun z ↦ -v t z 1)) y)) 0 = 0 :=
    partialDeriv_zero_eq_zero_of_boundary
      (fun _ hy ↦ partialDeriv_zero_eq_zero_of_boundary hline hy) (by simp)
  have hθx : (∂[(0 : Fin 2)] (fun x ↦ P.temperature x t)) 0 = 0 :=
    partialDeriv_zero_eq_zero_of_even
      (((hθ.contDiff ht).differentiable (by norm_num)) 0) heven
  rw [hv00, hv01, ha0, ha1, ha11, hθx]
  change _ * 0 + 2 * (-wallStrain P t * temperatureXXAtOrigin P t) + 0 * _ +
    (0 * _ + 2 * (0 * _) + 0 * _) = _
  ring

end Jets

end Euler.BoundaryBlowup
