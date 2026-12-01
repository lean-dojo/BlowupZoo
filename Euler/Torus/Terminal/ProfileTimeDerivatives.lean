/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalProfileTimeDerivatives.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.TwistedProfiles
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Time derivatives of the profiles of the hierarchy

The time derivative of a profile `f(t, a, s)` holds the label `a` and the phase `s` fixed, and we
define it at every order as a linear map of profiles. `TorusEuler.HierarchyTwistedProfile.timeJet`
is this map, and by `TorusEuler.HierarchyTwistedProfile.timeJet_directionDerivative` it commutes
with the derivative in every fixed direction of the slab, hence with label and phase derivatives. By
`TorusEuler.HierarchyTwistedProfile.timeJet_apply` its value is the derivative of order `i` of
`u ↦ f(u, a, s)` within `[0, T]`, one-sided at the ends. The time norms
`TorusEuler.HierarchyTwistedProfile.timeJetSeminorm` are built on it.

## Motivation

Section 2 of the auxiliary note on terminal smoothness measures a profile `f(t, a, s)` of the
expansion together with its time derivatives, where the time derivative holds the label `a`
and the independent phase `s` fixed. What is this derivative as an operation on the space of
profiles, and does it commute with the label and phase derivatives that define the norms of
Appendix D of the paper? This module defines the time derivative of every order as a linear
map of profiles and proves the commutation. The norms with time derivatives of the note are
built on it. The module serves the auxiliary theorem on terminal smoothness.

## The idea

A profile is a smooth function on the slab `[0, T] × ℝ³ × ℝ` of time, label and phase, with the
periodicity of the hierarchy. Its derivative within the slab, applied to a fixed vector `v` of
the slab, is again a profile; this is the derivative in the direction `v`. The time derivative
is the case `v = (1, 0, 0)`, and its `i`-th power is the time derivative of order `i`. At a
point `(t, a, s)` with `t ∈ [0, T]` it is the `i`-th derivative of `u ↦ f(u, a, s)` within
`[0, T]`, one-sided at the two ends. Derivatives in two fixed directions commute, because the
second derivative of a smooth function within a convex set with interior points is symmetric
at every point of the set. So a time derivative of any order commutes with every label
derivative and every phase derivative.

## Main results

* **definition** `TorusEuler.HierarchyTwistedProfile.timeJet`: the time derivative of order `i`
  at fixed label and phase, as a linear map of profiles on `[0, T]`, `T > 0`.
* **definition** `TorusEuler.HierarchyTwistedProfile.directionDerivative` and
  `TorusEuler.HierarchyTwistedProfile.timeDerivative`: the derivative of a profile in a fixed
  direction of the slab, and the case of the time direction.
* **lemma** `TorusEuler.HierarchyTwistedProfile.timeJet_apply`: for `t ∈ [0, T]`, the value of
  `timeJet hT i f` at `(t, a, s)` is the derivative of order `i` at `t`, within `[0, T]`, of
  `u ↦ f(u, a, s)`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.directionDerivative_comm`: the derivatives of a
  profile in two fixed directions of the slab commute.
* **lemma** `TorusEuler.HierarchyTwistedProfile.timeJet_directionDerivative`: the time
  derivative of order `i` commutes with the derivative in every fixed direction.

## Relations

The module uses the space of profiles `TorusEuler.HierarchyTwistedProfile` with its derivative
`TorusEuler.HierarchyTwistedProfile.derivative` and its maps
`TorusEuler.HierarchyTwistedProfile.map` (`Euler.Torus.Hierarchy.TwistedProfiles`), and Mathlib's
symmetry of the second derivative within a convex set. Later use:
`TorusEuler.HierarchyTwistedProfile.timeJetSeminorm` is defined with `timeJet`;
`TorusEuler.HierarchyTwistedProfile.phaseDerivative` is a `directionDerivative`; `timeJet_apply`
reads the profile derivative as a pointwise derivative in the modules on the mean, on the
leading wave and on the Eulerian time derivatives; and `timeJet_directionDerivative` moves time
derivatives through the label and phase derivatives of the linear operators of the hierarchy
(`Euler.Torus.Terminal.HierarchyLinearTime`, `Euler.Torus.Terminal.TransverseTime`).

## What stays open

Nothing of interest: the module contains definitions and identities, and no estimate. The
Leibniz rule in time for products of profiles is in `Euler.Torus.Terminal.TimeLeibniz`.
-/

@[expose] public section

open Set ContinuousLinearMap
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3} {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A derivative in a fixed direction of the slab: the linear map that sends a profile `f` on
`[0, T] × ℝ³ × ℝ` to the profile whose value at a point of the slab is the derivative of `f`
within the slab, applied to the fixed vector `v` of time, label and phase. The time derivative
and the phase derivative of profiles are instances. -/
def directionDerivative (hT : 0 < T) (v : HierarchyProfilePoint) :
    HierarchyTwistedProfile T k E →ₗ[ℝ] HierarchyTwistedProfile T k E :=
  (map (ContinuousLinearMap.apply ℝ E v)).comp (derivative hT)

/-- At a point `x` of the slab, the value of `directionDerivative hT v f` is the derivative of
`f` within the slab at `x`, applied to `v`. -/
theorem directionDerivative_apply (hT : 0 < T) (v : HierarchyProfilePoint)
    (f : HierarchyTwistedProfile T k E) {x : HierarchyProfilePoint}
    (hx : x ∈ hierarchyProfileSlab T) :
    (directionDerivative hT v f).val.val.val x =
      fderivWithin ℝ f.val.val.val (hierarchyProfileSlab T) x v := by
  simp [directionDerivative, HierarchyPeriodicProfile.map_val, HierarchySmoothProfile.map_apply,
    HierarchyPeriodicProfile.derivative_val, HierarchySmoothProfile.derivative_apply, hx]

/-- Differentiate in time with the label and independent phase fixed: the derivative of
profiles in the direction `(1, 0, 0)` of the slab. This is the time derivative of Section 2 of
the auxiliary note. -/
abbrev timeDerivative (hT : 0 < T) :
    HierarchyTwistedProfile T k E →ₗ[ℝ] HierarchyTwistedProfile T k E :=
  directionDerivative hT (1, 0, 0)

/-- At a time `t ∈ [0, T]` and a point `x` of label and phase, the value of `timeDerivative hT f`
is the derivative at `t`, within `[0, T]`, of the function `u ↦ f(u, x)`. -/
theorem timeDerivative_apply (hT : 0 < T) (f : HierarchyTwistedProfile T k E)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3 × ℝ) :
    (timeDerivative hT f).val.val.val (t, x) =
      derivWithin (fun u => f.val.val.val (u, x)) (Icc 0 T) t := by
  rw [timeDerivative, directionDerivative_apply hT _ _ ⟨ht, mem_univ _⟩]
  let j : ℝ → HierarchyProfilePoint := fun u => (u, x)
  have hj : HasDerivAt j (1, 0, 0) t :=
    hasDerivAt_id t |>.prodMk (hasDerivAt_const t x)
  have hf := ((HierarchySmoothProfile.smooth f.val.val).differentiableOn (by simp)
    (t, x) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  exact (hf.comp_hasDerivWithinAt t hj.hasDerivWithinAt
    (show MapsTo j (Icc 0 T) (hierarchyProfileSlab T) from fun _ hu => ⟨hu, mem_univ _⟩)).derivWithin
      (uniqueDiffOn_Icc hT t ht) |>.symm

/-- The iterated time derivative as a linear profile operator: `timeJet hT i` is the `i`-th
power of `timeDerivative hT`, so it sends a profile `f(t, a, s)` to `∂ₜⁱf`, with the label and
the phase fixed. The norms with time derivatives of the auxiliary note
(`timeJetSeminorm`) are sums of norms of these profiles, and `timeJet_apply` identifies them
with pointwise derivatives. -/
def timeJet (hT : 0 < T) (i : ℕ) :
    HierarchyTwistedProfile T k E →ₗ[ℝ] HierarchyTwistedProfile T k E :=
  (timeDerivative hT) ^ i

/-- The time derivative of order zero of a profile is the profile. -/
@[simp] theorem timeJet_zero (hT : 0 < T) (f : HierarchyTwistedProfile T k E) :
    timeJet hT 0 f = f := rfl

/-- The time derivative of order `i + 1` of a profile is the time derivative of its time
derivative of order `i`. -/
theorem timeJet_succ (hT : 0 < T) (i : ℕ) (f : HierarchyTwistedProfile T k E) :
    timeJet hT (i + 1) f = timeDerivative hT (timeJet hT i f) := by
  rw [timeJet, pow_succ']
  rfl

/-- The time derivative of order `i + 1` of a profile is the time derivative of order `i` of its
time derivative. -/
theorem timeJet_succ' (hT : 0 < T) (i : ℕ) (f : HierarchyTwistedProfile T k E) :
    timeJet hT (i + 1) f = timeJet hT i (timeDerivative hT f) := by
  rw [timeJet, pow_succ]
  rfl

/-- The profile derivative is the genuine one-variable closed-slab derivative: for a profile `f`
on `[0, T]`, `T > 0`, a time `t ∈ [0, T]` and a point `x` of label and phase, the value of
`timeJet hT i f` at `(t, x)` is the derivative of order `i` at `t`, within `[0, T]`, of the
function `u ↦ f(u, x)`. The modules on the mean, on the leading wave and on the Eulerian time
derivatives use it to pass between the profile and its values. The proof is an induction on
`i` with `timeDerivative_apply`. -/
theorem timeJet_apply (hT : 0 < T) (i : ℕ) (f : HierarchyTwistedProfile T k E)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3 × ℝ) :
    (timeJet hT i f).val.val.val (t, x) =
      iteratedDerivWithin i (fun u => f.val.val.val (u, x)) (Icc 0 T) t := by
  induction i generalizing t with
  | zero => simp
  | succ n ih =>
    rw [timeJet_succ, timeDerivative_apply hT _ ht, iteratedDerivWithin_succ]
    exact derivWithin_congr (fun _ hu => ih hu) (ih ht)

/-- The second within-slab derivative commutes along any two fixed directions: for a profile `f`
on `[0, T]`, `T > 0`, and two vectors `v` and `w` of the slab, the derivative in the direction `v`
of the derivative in the direction `w` of `f` is the derivative in the direction `w` of the
derivative in the direction `v`. `timeJet_directionDerivative` follows from it. The proof uses
that the second derivative of a smooth function within the slab, a convex set with interior
points, is symmetric at every point of the slab, the two faces `t = 0` and `t = T` included. -/
theorem directionDerivative_comm (hT : 0 < T) (v w : HierarchyProfilePoint)
    (f : HierarchyTwistedProfile T k E) :
    directionDerivative hT v (directionDerivative hT w f) =
      directionDerivative hT w (directionDerivative hT v f) := by
  apply HierarchyTwistedProfile.ext
  intro x hx
  let S := hierarchyProfileSlab T
  let D := fderivWithin ℝ f.val.val.val S
  have hu := uniqueDiffOn_hierarchyProfileSlab hT
  have hd := (HierarchySmoothProfile.smooth f.val.val).fderivWithin hu (m := ∞) (by simp)
  have hInterior : (interior S).Nonempty := by
    refine ⟨(T / 2, 0, 0), ?_⟩
    change (T / 2, (0 : Vec3), (0 : ℝ)) ∈ interior (Icc 0 T ×ˢ (univ : Set (Vec3 × ℝ)))
    rw [interior_prod_eq, interior_Icc, interior_univ]
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have hConvex : Convex ℝ S := (convex_Icc 0 T).prod convex_univ
  have hsym :=
    hConvex.second_derivative_within_at_symmetric (f := f.val.val.val) (f' := D) hInterior
      (fun y hy =>
        (((HierarchySmoothProfile.smooth f.val.val).differentiableOn (by simp)
          y (interior_subset hy)).hasFDerivWithinAt).hasFDerivAt (mem_interior_iff_mem_nhds.mp hy))
      hx (((hd.differentiableOn (by simp) x hx).hasFDerivWithinAt).mono interior_subset) v w
  have hDeriv (a b : HierarchyProfilePoint) :
      (directionDerivative hT a (directionDerivative hT b f)).val.val.val x =
        fderivWithin ℝ D S x a b := by
    rw [directionDerivative_apply hT _ _ hx,
      fderivWithin_congr' (show EqOn (directionDerivative hT b f).val.val.val
        (fun y => D y b) S from fun y hy => directionDerivative_apply hT b f hy) hx]
    exact congrArg (fun L : HierarchyProfilePoint →L[ℝ] E => L a)
      (((ContinuousLinearMap.apply ℝ E b).hasFDerivAt.comp_hasFDerivWithinAt x
        ((hd.differentiableOn (by simp) x hx).hasFDerivWithinAt)).fderivWithin (hu x hx))
  rw [hDeriv, hDeriv]
  exact hsym

/-- Arbitrary time jets commute with a fixed label, phase, or time direction: for a profile `f`
on `[0, T]`, `T > 0`, every order `i` and every vector `v` of the slab, the time derivative of
order `i` of the derivative of `f` in the direction `v` is the derivative in the direction `v` of
the time derivative of order `i` of `f`. So the time derivatives pass through the label and
phase derivatives of the norms and of the linear operators of the hierarchy
(`Euler.Torus.Terminal.HierarchyLinearTime`, `TransverseResult.timeJet_bound`). The proof is an
induction on `i` with `directionDerivative_comm`. -/
theorem timeJet_directionDerivative (hT : 0 < T) (i : ℕ) (v : HierarchyProfilePoint)
    (f : HierarchyTwistedProfile T k E) :
    timeJet hT i (directionDerivative hT v f) = directionDerivative hT v (timeJet hT i f) := by
  induction i with
  | zero => rfl
  | succ n ih =>
    rw [timeJet_succ, timeJet_succ, ih, directionDerivative_comm hT (1, 0, 0) v]

end

end TorusEuler.HierarchyTwistedProfile
