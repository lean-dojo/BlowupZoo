/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyConcreteTransverse.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ConcreteOperators
public import Euler.Torus.Hierarchy.FiniteHierarchyConstruction

/-!
# The transverse equation on smooth profiles

A smooth solution `(v, q)` of the transverse equation `∂ₜv + M v + (∂ₛq) κ = F`, with `κ·v = 0` and
zero phase mean, becomes an oscillation of the expansion and its pressure.
`TorusEuler.HierarchySmoothProfile.exists_hierarchyConcreteTransverseOutput_of_solution` gives a
transverse output `o` of the concrete operators with `(∂ₜ + M) o.V + κ ∂ₛ o.p = F`, `o.V = v` and
`o.p = q`. It asks that `M` and `κ` do not depend on the phase.
`Euler.Torus.Hierarchy.TwistedSolves` applies it to the solution of
`Euler.Torus.Hierarchy.OscillatorySolveSymmetries`.

## Motivation

How does a smooth solution of the transverse equation enter the expansion? The transverse
equation (5.15) of the paper (Section 5.4), `Vₜ + M V + κ ∂ₛ𝗽 = f` with `κ·V = 0` and zero phase
mean, is a linear ordinary differential equation in time at each label and phase. Its solution is
a pair of functions `v(t, a, s)` and `q(t, a, s)`. The algebra of the expansion works with the
operators of the hierarchy on profiles. This module reads an actual smooth solution of the
transverse equation as a transverse output of the concrete hierarchy: the profiles of the
oscillation and of its pressure, with the two properties of an oscillation that the residual
identity of Proposition 5.4 uses. The oscillations are the corrections that remove the
oscillatory part of the error at each step of the construction of Theorem 1.1.

## The idea

A function that is smooth on the slab `[0, T] × ℝ³ × ℝ` is a profile. The time derivative of the
solution along a line of fixed label and phase is the derivative of the profile within the slab in
the direction `(1, 0, 0)`, also at the two ends of `[0, T]`, and the phase derivative of the
pressure is the derivative in the direction `(0, 0, 1)`. So the differential equation at each
`(a, s)` is the equation `(∂ₜ + M) V + κ ∂ₛ𝗽 = F` between profiles. The zero phase mean of `v` is
the property `average V = 0`, and `κ·v = 0` says that `V` does not advect any phase.

## Main results

* **lemma**
  `TorusEuler.HierarchySmoothProfile.exists_hierarchyConcreteTransverseOutput_of_solution`:
  let the profiles `M` and `κ` not depend on the phase, with values `m(t, a)` and `k(t, a)`. For
  all functions `v`, `q` that are smooth on the slab, with `v` of zero phase mean and
  perpendicular to `k`, such that at each label and phase `v` has on `[0, T]` the time derivative
  `F - m v - (∂ₛq) k`, there is a transverse output `o` of the concrete operators with
  `(∂ₜ + M) o.V + κ ∂ₛ o.p = F`, `o.V = v` and `o.p = q` on the slab.
* **lemma** `TorusEuler.HierarchySmoothProfile.hasDerivWithinAt_profileTime`: for every smooth
  profile, the time derivative along a line of fixed label and phase, within `[0, T]`, is its
  derivative within the slab in the direction `(1, 0, 0)`.
* **lemma** `TorusEuler.HierarchySmoothProfile.hasDerivAt_profilePhase`: for every smooth profile
  and every time of `[0, T]`, the phase derivative at fixed time and label is its derivative
  within the slab in the direction `(0, 0, 1)`.

## Relations

The operators are `TorusEuler.HierarchySmoothProfile.hierarchyConcreteOperators`
(`Euler.Torus.Hierarchy.ConcreteOperators`), and the record of a transverse output is
`TorusEuler.HierarchyTransverseOutput` (`Euler.Torus.Hierarchy.FiniteHierarchyConstruction`).
`exists_hierarchyConcreteTransverseOutput_of_solution` is used in
`Euler.Torus.Hierarchy.TwistedSolves`, where the solution is the one of
`Euler.Torus.Hierarchy.OscillatorySolveSymmetries`. The two lemmas on derivatives
along lines are used in `Euler.Torus.Hierarchy.ConcreteMean`,
`Euler.Torus.Hierarchy.TwistedRelayBounds`, `Euler.Torus.Hierarchy.TwistedSourceCancellation`,
`Euler.Torus.Hierarchy.PhysicalGraph` and in the modules of the folders `Launch` and `Paper` that
build the leading wave.

## What stays open

The solution `(v, q)` is an input: its existence, its smoothness in all variables, its zero mean
and `κ·v = 0` are proved in the modules on the oscillatory solve. The statement asks that `M` and
`κ` do not depend on the phase. No estimate is proved here.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

namespace HierarchySmoothProfile

variable {T : ℝ}

local notation "VP" => HierarchySmoothProfile T Vec3
local notation "SP" => HierarchySmoothProfile T ℝ
local notation "VPmap" => HierarchySmoothProfile T (Vec3 →L[ℝ] Vec3)

section Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction to a time line extracts the actual time derivative, including
at the boundary of the closed slab.

Statement: for a smooth profile `f`, a time `t` of `[0, T]`, a label `a` and a phase `s`, the
function `r ↦ f(r, a, s)` has at `t`, within `[0, T]`, the derivative of `f` within the slab at
`(t, a, s)` in the direction `(1, 0, 0)`. The operator `∂ₜ + M` of the hierarchy is defined by the
derivative within the slab; this lemma identifies it with the time derivative at fixed label and
phase, one-sided at `0` and `T`. The proof is the chain rule along the line. -/
theorem hasDerivWithinAt_profileTime (f : HierarchySmoothProfile T E)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    HasDerivWithinAt (fun r => f.val (r, a, s))
      (fderivWithin ℝ f.val (hierarchyProfileSlab T) (t, a, s) (1, 0, 0))
      (Icc 0 T) t := by
  have hF := ((smooth f).differentiableOn (by simp) (t, a, s) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have hd : HasDerivWithinAt (fun r : ℝ => (r, a, s)) (1, 0, 0) (Icc 0 T) t :=
    (hasDerivWithinAt_id t (Icc 0 T)).prodMk (hasDerivWithinAt_const t (Icc 0 T) (a, s))
  have hMap : MapsTo (fun r : ℝ => (r, a, s)) (Icc 0 T) (hierarchyProfileSlab T) :=
    fun _ hr => ⟨hr, mem_univ _⟩
  exact hF.comp_hasDerivWithinAt t hd hMap

/-- The phase direction ranges over the entire real line at each fixed time and label.

Statement: for a smooth profile `f`, a time `t` of `[0, T]`, a label `a` and a phase `s`, the
function `r ↦ f(t, a, r)` has at `s` the derivative of `f` within the slab at `(t, a, s)` in the
direction `(0, 0, 1)`. This identifies the phase gradient and the phase advection of the
hierarchy with `∂ₛ`. The proof is the chain rule along the line, which stays in the slab. -/
theorem hasDerivAt_profilePhase (f : HierarchySmoothProfile T E)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    HasDerivAt (fun r => f.val (t, a, r))
      (fderivWithin ℝ f.val (hierarchyProfileSlab T) (t, a, s) (0, 0, 1)) s := by
  have hF := ((smooth f).differentiableOn (by simp) (t, a, s) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have hd : HasDerivAt (fun r : ℝ => (t, a, r)) (0, 0, 1) s :=
    (hasDerivAt_const (c := t) s).prodMk
      ((hasDerivAt_const (c := a) s).prodMk (hasDerivAt_id s))
  have hInside (r : ℝ) : (t, a, r) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  exact hF.comp_hasDerivAt s hd (Filter.Eventually.of_forall hInside)

end Slices

set_option maxHeartbeats 1000000 in
/-- A smooth phase solution realizes the concrete transverse momentum,
with the original velocity and pressure on every slice.

Statement: let `G`, `M`, `κ` and `F` be smooth profiles on the slab with `M(t, a, s) = m(t, a)` and
`κ(t, a, s) = k(t, a)` there. Let `v` and `q` be smooth on the slab, with
`∫₀¹ v(t, a, s) ds = 0` and `k(t, a)·v(t, a, s) = 0` for `t ∈ [0, T]`, and let `u ↦ v(u, a, s)` have
at each `t ∈ [0, T]`, within `[0, T]`, the derivative
`F(t, a, s) - m(t, a) v(t, a, s) - ∂ₛq(t, a, s) k(t, a)`. Then there is a transverse output `o` of
the concrete operators with `(∂ₜ + M) o.V + κ ∂ₛ o.p = F`, and `o.V = v`, `o.p = q` at every point
of the slab. As a transverse output, `o.V` has zero phase average and does not advect any phase.

This is how a solution of the transverse equation (5.15) becomes the oscillation `V_p` and the
pressure `𝗽_p` of a level of the expansion. The proof takes `v` and `q` as profiles and checks the
two properties and the equation pointwise with the derivatives along the time and phase lines. -/
theorem exists_hierarchyConcreteTransverseOutput_of_solution
    {m : ℝ → Vec3 → Vec3 →L[ℝ] Vec3} {k : ℝ → Vec3 → Vec3}
    (hT : 0 < T) (G M : VPmap) (κ F : VP)
    (hM : ∀ x ∈ hierarchyProfileSlab T, M.val x = m x.1 x.2.1)
    (hκ : ∀ x ∈ hierarchyProfileSlab T, κ.val x = k x.1 x.2.1)
    {v : ℝ → (Vec3 × ℝ) → Vec3} {q : ℝ → (Vec3 × ℝ) → ℝ}
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (hierarchyProfileSlab T))
    (hq : ContDiffOn ℝ ∞ (Function.uncurry q) (hierarchyProfileSlab T))
    (hmean : ∀ a t, t ∈ Icc 0 T → phaseMean (fun s => v t (a, s)) = 0)
    (htransverse : ∀ t ∈ Icc 0 T, ∀ a s, ⟪k t a, v t (a, s)⟫_ℝ = 0)
    (hmomentum : ∀ t ∈ Icc 0 T, ∀ a s, HasDerivWithinAt (fun u => v u (a, s))
      (F.val (t, a, s) - m t a (v t (a, s)) -
        deriv (fun σ => q t (a, σ)) s • k t a) (Icc 0 T) t) :
    let A := hierarchyConcreteOperators hT G M κ
    ∃ o : HierarchyTransverseOutput A,
      A.material o.V + A.phaseGrad o.p = F ∧
      ∀ t ∈ Icc 0 T, ∀ a s, o.V.val (t, a, s) = v t (a, s) ∧
        o.p.val (t, a, s) = q t (a, s) := by
  intro A
  let vP := ofSmooth (Function.uncurry v) hv
  let qP := ofSmooth (Function.uncurry q) hq
  have hVVal (t : ℝ) (a : Vec3) (s : ℝ) (ht : t ∈ Icc 0 T) :
      vP.val (t, a, s) = v t (a, s) := ofSmooth_apply hv ⟨ht, mem_univ _⟩
  have hPVal (t : ℝ) (a : Vec3) (s : ℝ) (ht : t ∈ Icc 0 T) :
      qP.val (t, a, s) = q t (a, s) := ofSmooth_apply hq ⟨ht, mem_univ _⟩
  -- zero phase mean
  have hAverage : A.average vP = 0 := by
    apply ext
    rintro ⟨t, a, s⟩ hx
    change (profilePhaseAverage hT vP).val (t, a, s) = 0
    rw [profilePhaseAverage_apply hT vP hx,
      show (fun σ => vP.val (t, a, σ)) = (fun σ => v t (a, σ)) from
        funext (fun σ => hVVal t a σ hx.1)]
    exact hmean a t hx.1
  -- `κ·v = 0`: the oscillation does not advect a phase
  have htrans (r : VP) : A.phaseAdv vP r = 0 := by
    apply ext
    rintro ⟨t, a, s⟩ hx
    change (advect hT (phaseDirections κ) vP r).val (t, a, s) = 0
    rw [advect_apply hT _ vP r hx, phaseDirections_apply κ vP hx, hκ _ hx,
      hVVal t a s hx.1, htransverse t hx.1 a s]
    exact map_zero _
  refine ⟨⟨vP, qP, hAverage, htrans⟩, ?_, ?_⟩
  -- the equation, pointwise: time derivative at fixed `(a, s)` and phase derivative of `q`
  · apply ext
    rintro ⟨t, a, s⟩ hx
    have ht := hx.1
    have hqSlice : (fun σ => qP.val (t, a, σ)) = (fun σ => q t (a, σ)) :=
      funext (fun σ => hPVal t a σ ht)
    have hqd := (hasDerivAt_profilePhase qP ht a s).deriv
    rw [hqSlice] at hqd
    have hvt := hmomentum t ht a s
    have hvtP := hvt.congr (fun r hr => hVVal r a s hr) (hVVal t a s ht)
    have hvd := ((hasDerivWithinAt_profileTime vP ht a s).derivWithin
      (uniqueDiffOn_Icc hT t ht)).symm.trans (hvtP.derivWithin (uniqueDiffOn_Icc hT t ht))
    change (A.material vP).val (t, a, s) + (phaseGradient hT κ qP).val (t, a, s) = F.val (t, a, s)
    rw [hierarchyConcreteOperators_material_apply hT G M κ vP hx, phaseGradient_apply hT κ qP hx,
      hM _ hx, hκ _ hx, hVVal t a s ht, ← hqd, hvd]
    abel
  · exact fun t ht a s => ⟨hVVal t a s ht, hPVal t a s ht⟩

end HierarchySmoothProfile

end

end TorusEuler
