/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.Boussinesq.HalfPlane.Lagrangian
public import PDE.Fluid.HalfPlaneSystem.Lagrangian
import PDE.Analysis.Calculus.SliceDerivative

/-!
# Transport by the velocity of a half-plane solution

## Motivation

Are two functions that the velocity of a solution of the half-plane system transports, from the
same values at time `0`, equal at every later time? The uniqueness of the solution in the
cylinder (`Blowup/Descent.lean`) needs it for the angular momentum, which the wall system near
the wall does not carry: its temperature is the square of the momentum, and the square does not
fix the sign.

## The idea

The temperature lemmas of `PDE.Fluid.HalfPlaneSystem.Lagrangian` use of the temperature only
that it is `C¹` and transported. For an arbitrary function `f` with these properties the
derivative of `f` along a trajectory of the velocity field vanishes, so `f` at a point of the
closed half-plane is its initial value at the label of the point; two such functions with the
same initial values are their initial values at the same label.

## Main results

* `HalfPlaneSystem.IsSolutionOn.eq_trajectory_of_transport`: a transported function is constant
  along the trajectories (**all** `C¹` transported functions and all labels of `H̄`).
* `HalfPlaneSystem.IsSolutionOn.eq_label_of_transport`: it is its initial value at the label.
* `HalfPlaneSystem.IsSolutionOn.eq_of_transport`: two transported functions with the same values
  at time `0` on `H̄` agree there at every time `t ≥ 0` with `[0, t]` among the times (**all**
  pairs of such functions, for every solution with a velocity law).

## Relations

The proofs follow the temperature lemmas `deriv_time_add_eq_of_upperHalfPlane`,
`hasDerivWithinAt_comp_path` and the labels of `PDE.Fluid.HalfPlaneSystem.Lagrangian`, with the
`C¹` velocity field of `HalfPlaneSystem.IsSolutionOn.exists_isC1FieldOn`. `Blowup/Descent.lean`
uses `eq_of_transport` for the angular momentum in the uniqueness of the solution in the
cylinder. The lemmas are general and belong next to the temperature lemmas in PDEAtlas.

## What stays open

Nothing: the lemmas are proved for every solution of the half-plane system with a velocity law.
-/

public section

open Set Filter Metric MeasureTheory PDE.Analysis PDE.Analysis.ODE IncompressibleFlow
open Boussinesq.HalfPlane
open scoped Topology

namespace HalfPlaneSystem.IsSolutionOn

variable {U : (ℝ^2 → ℝ) → ℝ^2 → ℝ^2} {sol : Fields}
variable {R₀ : ℝ} {C : ℕ → ℝ → ℝ} {κ : ℝ^2 → ℝ} {I : Set ℝ} {b : ℝ}
variable {Du : ℝ → ℝ^2 → ℝ^2 →L[ℝ] ℝ^2} {K : NNReal}

section Transport

variable {f : ℝ^2 → ℝ → ℝ}
  (hf : ContDiffOn ℝ 1 (fun p : ℝ^2 × ℝ ↦ f p.1 p.2) (univ ×ˢ I))
  (htime : ∀ {x : ℝ^2} {t : ℝ}, t ∈ I → DifferentiableAt ℝ (fun s ↦ f x s) t)
  (heq : ∀ {x : ℝ^2} {t : ℝ}, 0 < x 1 → t ∈ I →
    deriv (fun s ↦ f x s) t +
      PDE.advectiveDerivative (U (fun y ↦ sol.vorticity y t)) (fun y ↦ f y t) x = 0)

variable (hU : IsVelocityLaw U R₀ C) (h : IsSolutionOn U κ R₀ sol I)
  (hb : 0 < b) (hI : Icc 0 b ⊆ I) (hv : IsC1FieldOn (velocityField U sol) Du 0 b K)
include hb hI hv hf htime heq

/-- On the closed half-plane a function transported by the velocity of the solution satisfies
`f_t = -Df(u)` with the velocity field. Proof: the equation on the open half-plane extends to
its closure by continuity, as for the temperature. -/
theorem deriv_add_eq_of_transport {t : ℝ} (ht : t ∈ Icc 0 b) {x : ℝ^2} (hx : 0 ≤ x 1) :
    deriv (fun s ↦ f x s) t +
      fderiv ℝ (fun y ↦ f y t) x (velocityField U sol t x) = 0 := by
  refine deriv_time_add_eq_of_upperHalfPlane (f := f) hb hI hf htime ht
    (contDiff_slice (F := fun p : ℝ^2 × ℝ ↦ f p.1 p.2) hf (hI ht))
    (continuous_iff_continuousAt.mpr fun y ↦ (hv.hasFDerivAt t ht y).continuousAt)
    continuous_const (fun y hy ↦ ?_) hx
  have hey := heq (x := y) hy (hI ht)
  rw [velocityField_eq (le_of_lt hy)]
  exact hey

include hU h in
/-- **A transported function is carried by the flow**: `f(X(s, a), s) = f(a, 0)` for every label
`a` of the closed half-plane and every time `s ∈ [0, b]`. Proof: the derivative in time of `f`
along a trajectory vanishes by `deriv_add_eq_of_transport`, as for the temperature. -/
theorem eq_trajectory_of_transport {a : ℝ^2} (ha : 0 ≤ a 1) {s : ℝ} (hs : s ∈ Icc 0 b) :
    f (trajectory U sol b s a) s = f a 0 := by
  have hL := hv.isLipschitzFieldOn
  have hderiv (r : ℝ) (hr : r ∈ Icc 0 b) :
      HasDerivWithinAt (fun r ↦ f (trajectory U sol b r a) r) 0 (Icc 0 b) r := by
    have hd := hasDerivWithinAt_comp_path (f := f) hb hI hf htime hr
      (hasDerivAt_trajectory hL hb.le hr a).hasDerivWithinAt
    have hzero := deriv_add_eq_of_transport hf htime heq hb hI hv hr
      (h.trajectory_mem hU hI hL hb.le hr ha)
    rw [add_comm] at hzero
    rwa [hzero] at hd
  have hsub := sub_eq_integral_of_hasDerivWithinAt hderiv continuousOn_const hs
  simp only [intervalIntegral.integral_zero, sub_eq_zero] at hsub
  rw [hsub, trajectory_zero hL hb.le]

include hU h in
/-- **A transported function in Eulerian form.** At a point of the closed half-plane a
transported function is its initial value at the label. Proof: `eq_trajectory_of_transport` at
the label, which lies in the closed half-plane. -/
theorem eq_label_of_transport {s : ℝ} (hs : s ∈ Icc 0 b) {x : ℝ^2} (hx : 0 ≤ x 1) :
    f x s = f (label U sol b x s) 0 := by
  have hL := hv.isLipschitzFieldOn
  have hlab := h.label_mem hU hI hL hb.le hs hx
  have h1 := eq_trajectory_of_transport hf htime heq hU h hb hI hv hlab hs
  rwa [trajectory_label hL hb.le hs] at h1

end Transport

/-- **Uniqueness of transported functions.** Two functions transported by the velocity of the
solution with the same values at time `0` on the closed half-plane agree there at every time
`t ≥ 0` with `[0, t] ⊆ I`. Proof: both are their initial values at the same label
(`eq_label_of_transport` with the `C¹` velocity field of `exists_isC1FieldOn`). -/
theorem eq_of_transport (hU : IsVelocityLaw U R₀ C) (h : IsSolutionOn U κ R₀ sol I) {t : ℝ}
    (ht : 0 ≤ t) (hI : Icc 0 t ⊆ I) {f g : ℝ^2 → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ^2 × ℝ ↦ f p.1 p.2) (univ ×ˢ I))
    (htf : ∀ {x : ℝ^2} {t : ℝ}, t ∈ I → DifferentiableAt ℝ (fun s ↦ f x s) t)
    (hef : ∀ {x : ℝ^2} {t : ℝ}, 0 < x 1 → t ∈ I →
      deriv (fun s ↦ f x s) t +
        PDE.advectiveDerivative (U (fun y ↦ sol.vorticity y t)) (fun y ↦ f y t) x = 0)
    (hg : ContDiffOn ℝ 1 (fun p : ℝ^2 × ℝ ↦ g p.1 p.2) (univ ×ˢ I))
    (htg : ∀ {x : ℝ^2} {t : ℝ}, t ∈ I → DifferentiableAt ℝ (fun s ↦ g x s) t)
    (heg : ∀ {x : ℝ^2} {t : ℝ}, 0 < x 1 → t ∈ I →
      deriv (fun s ↦ g x s) t +
        PDE.advectiveDerivative (U (fun y ↦ sol.vorticity y t)) (fun y ↦ g y t) x = 0)
    (h0 : ∀ y : ℝ^2, 0 ≤ y 1 → f y 0 = g y 0) {x : ℝ^2} (hx : 0 ≤ x 1) : f x t = g x t := by
  rcases ht.eq_or_lt with rfl | htpos
  · exact h0 x hx
  obtain ⟨K, hv⟩ := h.exists_isC1FieldOn hU htpos hI
  have hs : t ∈ Icc 0 t := ⟨htpos.le, le_rfl⟩
  rw [eq_label_of_transport hf htf hef hU h htpos hI hv hs hx,
    eq_label_of_transport hg htg heg hU h htpos hI hv hs hx]
  exact h0 _ (h.label_mem hU hI hv.isLipschitzFieldOn htpos.le hs hx)

end HalfPlaneSystem.IsSolutionOn
