/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyPeriodicSolves.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ConcreteMean
public import Euler.Torus.Hierarchy.PeriodicProfiles

/-!
# A solution of the mean equation as a mean of the expansion, in the periodic profiles

A solution `(B, q)` of the mean equation on the labels, read as profiles that are constant in the
phase, is a mean of the expansion.
`TorusEuler.HierarchyPeriodicProfile.exists_periodicHierarchyMeanOutput`: if `B`, `q` are smooth on
`[0, T] × ℝ³` with `∂ₜB + M B + Gᵀ∇ₐq = F` for periodic profiles `G`, `M`, `F`, a mean output has
the values `B`, `q` and solves the equation between profiles. A mean output equals its phase average
and has no phase advection or phase gradient. `Euler.Torus.Hierarchy.TwistedSolves` uses the
theorem.

## Motivation

The mean correction of a level is a solution `(B, q)` of the mean equation
`∂ₜB + M B + d q = f`, equation (5.11) of the paper (Section 5.3), with `B` and `q` functions of
the time and the label only. The recursion of Section 5.5 takes its mean as a pair of profiles
that satisfy the same equation in terms of the operators of the expansion. This module makes
the passage in the space of profiles of period one in the phase.

## The idea

A function of the time and the label is read as a profile that is constant in the phase. Such
a profile has period one in the phase, equals its own phase average, has no derivative in the
phase, and so is neither advected through the phase nor has a phase gradient. These are the
properties that the recursion asks of a mean. For such profiles the operator `∂ₜ + M` and the
label gradient `d` of the expansion are the ordinary time derivative and the gradient
`(DₐX)⁻ᵀ∇ₐ`, so the equation on the labels is the equation between profiles.

## Main results

* **lemma** `TorusEuler.HierarchyPeriodicProfile.exists_periodicHierarchyMeanOutput`: let `G`,
  `M`, `κ` and `F` be periodic profiles on the slab over `[0, T]`, `T > 0`, and let `B(t, a)` and
  `q(t, a)` be smooth on `[0, T] × ℝ³` with
  `∂ₜB(t, a) + M(t, a, s) B(t, a) + G(t, a, s)ᵀ∇ₐq(t, a) = F(t, a, s)` at all times of `[0, T]`,
  labels and phases. Then there is a mean output of the operators on periodic profiles with
  the values `B` and `q` at every phase and with `(∂ₜ + M) B + d q = F` as profiles.

## Relations

The lemma is `TorusEuler.HierarchySmoothProfile.exists_hierarchyConcreteMeanOutput`
(`Euler.Torus.Hierarchy.ConcreteMean`), which is the same statement for smooth profiles, with
the two profiles placed in the periodic space by
`TorusEuler.HierarchyPeriodicProfile.ofPhaseIndependent`. The operators are
`TorusEuler.HierarchyPeriodicProfile.periodicHierarchyOperators`
(`Euler.Torus.Hierarchy.PeriodicProfiles`), and a mean output is the record
`TorusEuler.HierarchyMeanOutput` (`Euler.Torus.Hierarchy.FiniteHierarchyConstruction`).
`TorusEuler.HierarchyTwistedProfile.exists_meanOutput_of_solution`
(`Euler.Torus.Hierarchy.TwistedSolves`) repeats the step for the profiles that are invariant
under the lattice shifts, when `B` and `q` are periodic in the label, and
`Euler.Torus.Hierarchy.PhysicalSolvers` applies it to the solution of the endpoint problem.

## What stays open

The solution `(B, q)` of the mean equation is an input. It comes from the endpoint inverse of
Theorem 4.2 in `Euler.Torus.Hierarchy.PhysicalSolvers`. The transverse equation is treated in
`Euler.Torus.Hierarchy.OscillatoryJointRegularity` and `Euler.Torus.Hierarchy.TwistedSolves`,
not here. No estimate is proved in this module.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

namespace HierarchyPeriodicProfile

variable {T : ℝ}

local notation "VP" => HierarchyPeriodicProfile T Vec3
local notation "SP" => HierarchyPeriodicProfile T ℝ
local notation "VPmap" => HierarchyPeriodicProfile T (Vec3 →L[ℝ] Vec3)

set_option maxHeartbeats 1200000 in
/-- The phase-independent smooth mean output and its pressure also lie in the
periodic profile space. Statement: let `G`, `M`, `κ` and `F` be periodic profiles on the slab
over `[0, T]`, `T > 0`, and let `B(t, a)` and `q(t, a)` be smooth on `[0, T] × ℝ³` with
`∂ₜB(t, a) + M(t, a, s) B(t, a) + G(t, a, s)ᵀ∇ₐq(t, a) = F(t, a, s)` for all `t ∈ [0, T]`, all
labels `a` and all phases `s`, the time derivative taken within `[0, T]`. Then there is a mean
output `o` of the operators on periodic profiles with `(∂ₜ + M) o.B + d o.q = F` and with
`o.B = B` and `o.q = q` at every phase. As a mean output, `o.B` equals its phase average, is
not advected through the phase, and `o.q` has no phase gradient. This is how a solution of the
mean equation (5.11) becomes the mean and the pressure of a level of the expansion. The proof
takes the output for smooth profiles and notes that a profile that is constant in the phase
has period one. -/
theorem exists_periodicHierarchyMeanOutput (hT : 0 < T) (G M : VPmap) (κ F : VP)
    (B : ℝ → Vec3 → Vec3) (q : ℝ → Vec3 → ℝ)
    (hB : ContDiffOn ℝ ∞ (Function.uncurry B) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hq : ContDiffOn ℝ ∞ (Function.uncurry q) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (heq : ∀ (t : ℝ) (a : Vec3) (s : ℝ), t ∈ Icc 0 T →
      derivWithin (fun r => B r a) (Icc 0 T) t + M.val.val (t, a, s) (B t a) +
          (G.val.val (t, a, s)).adjoint (gradient (q t) a) = F.val.val (t, a, s)) :
    let A := periodicHierarchyOperators hT G M κ
    ∃ o : HierarchyMeanOutput A,
      A.material o.B + A.labelGrad o.q = F ∧
      ∀ (t : ℝ) (a : Vec3) (s : ℝ), t ∈ Icc 0 T →
        o.B.val.val (t, a, s) = B t a ∧ o.q.val.val (t, a, s) = q t a := by
  intro A
  obtain ⟨o, hEq, hVal⟩ :=
    HierarchySmoothProfile.exists_hierarchyConcreteMeanOutput hT G.val M.val κ.val F.val B q hB hq heq
  let v := ofPhaseIndependent o.B fun x hx σ =>
    (hVal x.1 x.2.1 σ hx.1).1.trans (hVal x.1 x.2.1 x.2.2 hx.1).1.symm
  let p := ofPhaseIndependent o.q fun x hx σ =>
    (hVal x.1 x.2.1 σ hx.1).2.trans (hVal x.1 x.2.1 x.2.2 hx.1).2.symm
  have hmean : A.average v = v := by
    apply Subtype.ext
    exact o.average_B
  have hphase (f : VP) : A.phaseAdv f v = 0 := by
    apply Subtype.ext
    exact o.phaseAdv_B f.val
  have hp : A.phaseGrad p = 0 := by
    apply Subtype.ext
    exact o.phaseGrad_q
  refine ⟨⟨v, p, hmean, hphase, hp⟩, ?_, hVal⟩
  apply Subtype.ext
  exact hEq

end HierarchyPeriodicProfile

end

end TorusEuler
