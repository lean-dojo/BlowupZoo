/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyParityPropagation.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.FiniteHierarchyConstruction
public import Euler.Torus.Hierarchy.TwistedProfiles

/-!
# The parity of the expansion under the reflection of label and phase

Under the reflection `(a, s) ↦ (-a, -s)` of label and phase, the velocities of the expansion are odd
and the pressures even. `TorusEuler.HierarchyTwistedProfile.construct_reflectionParity` proves this
for the recursion of depth `P ≥ 1`, if the coefficients and the leading pressure are even, the
leading velocity, switch term and parent residual are odd, and the solves preserve parity. The
argument is `TorusEuler.FiniteHierarchySolvers.construct_levelMem`, an induction on the level for
any two subspaces that the operators and the solves respect.
`Euler.Torus.Hierarchy.PhysicalApproximation` applies the parity theorem.

## Motivation

Is the corrected velocity odd? In Section 5.5 of the paper the expansion is symmetric under the
reflection `(a, s) ↦ (-a, -s)`: every `V_p`, `C_p` and `B_p` changes sign under it, and the
pressures are invariant. This makes the velocity of the step odd in the position, as the next
step asks of its parent and Theorem 1.1 of the solution. This module proves the symmetry for
the profiles of the ordered recursion, a clause of Proposition 5.4 and of Lemma 5.8.

## The idea

The velocity profiles that change sign under the reflection form a linear subspace, and so do
the pressure profiles that are invariant under it. The recursion builds each profile from
earlier ones by six operators (the material derivative, two gradients, two advections and the
phase average) and three solves (the mean, the transverse solve and the divergence
correction). The module states the argument for any two subspaces of velocities and pressures:
if the operators respect them, and each solve returns a solution in them whenever its source
is in them, then a strong induction on the level keeps every profile in them. For the
operators over a parent whose coefficients are even in the label the six conditions hold: a
derivative in the label or in the phase reverses the parity, and an even coefficient keeps it.

## Main results

* **definition** `TorusEuler.HierarchyOperators.PreservesSubmodules`: the six operators map a
  subspace of velocities and a subspace of pressures into the subspace of velocities.
* **lemma** `TorusEuler.FiniteHierarchySolvers.construct_levelMem`: for abstract operators that
  preserve the two subspaces and solvers whose three solves preserve them, if the leading
  velocity, the switch term and the residual of the parent are in the subspace of velocities
  and the leading pressure in the subspace of pressures, then at every level the five profiles
  of the recursion of depth `P ≥ 1` are in the subspaces.
* **definition** `TorusEuler.HierarchyTwistedProfile.reflectionSubmodule`: the profiles `f` with
  `f(t, -a, -s) = sign · f(t, a, s)`, for a fixed sign.
* **lemma** `TorusEuler.HierarchyTwistedProfile.concrete_preservesReflectionSubmodules`: if the
  profiles of the inverse deformation, of the strain and of the wave vector are even under the
  reflection, the operators over them preserve the odd velocities and the even pressures.
* **lemma** `TorusEuler.HierarchyTwistedProfile.construct_reflectionParity`: for even
  coefficients, odd leading velocity, switch term and parent residual, even leading pressure,
  and solves that preserve the parities, all `V_p`, `C_p`, `B_p` of the recursion are odd, all
  pressures are even, and the total velocity, the total pressure and the remainder `R_P` are
  odd, even and odd.
* **lemma** `TorusEuler.HierarchyTwistedProfile.remainder_add_switch_reflectionParity`: the
  remainder plus the two switch terms is odd, when the remainder and the completion switch are
  odd and the leading switch is the momentum of an odd velocity and an even pressure.

## Relations

The recursion and the identities for its levels are
`TorusEuler.FiniteHierarchySolvers.construct` and its lemmas
(`Euler.Torus.Hierarchy.FiniteHierarchyConstruction`), the source and the remainder are
`TorusEuler.HierarchyOperators.sourceBeforeMean` and `TorusEuler.HierarchyOperators.remainder`
(`Euler.Torus.Hierarchy.Cancellation`), and the parity of each operator over even coefficients
is from `Euler.Torus.Hierarchy.TwistedProfiles`
(`TorusEuler.HierarchyTwistedProfile.material_reflectionParity` and its companions).
`construct_reflectionParity` is `construct_levelMem` for the subspaces of odd velocities and
even pressures. `Euler.Torus.Hierarchy.PhysicalApproximation` applies it, with
`remainder_add_switch_reflectionParity`, to the expansion over a parent, and
`Euler.Torus.Paper.HierarchyIdentity` uses it for Proposition 5.4.

## What stays open

The parity of the three solves is a hypothesis here. It is proved for the mean solve in
`Euler.Torus.Hierarchy.PhysicalSolvers`, for the transverse solve in
`Euler.Torus.Hierarchy.OscillatorySolveSymmetries` and `Euler.Torus.Hierarchy.TwistedSolves`,
and for the divergence correction in `Euler.Torus.Hierarchy.TwistedCompletion`. The parity of
the coefficients of an odd parent is in `Euler.Torus.Hierarchy.ParentGeometry`. That a profile
which is odd under the reflection gives a field that is odd in the position is in
`Euler.Torus.Hierarchy.PhysicalGraph`.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

section Algebra

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

namespace HierarchyOperators

/-- Closure of the six hierarchy operations on the velocity and pressure subspaces: the
material derivative and the phase average map the subspace of velocities into itself, the two
gradients map the subspace of pressures into the subspace of velocities, and the two advections
map a pair of velocities of the subspace into it. With the odd velocities and the even
pressures as the two subspaces, this is what the propagation of the parity through the
recursion needs from the operators. -/
structure PreservesSubmodules (A : HierarchyOperators E F) (velocity : Submodule ℝ E)
    (pressure : Submodule ℝ F) : Prop where
  material_mem : ∀ v ∈ velocity, A.material v ∈ velocity
  labelGrad_mem : ∀ p ∈ pressure, A.labelGrad p ∈ velocity
  phaseGrad_mem : ∀ p ∈ pressure, A.phaseGrad p ∈ velocity
  labelAdv_mem : ∀ v ∈ velocity, ∀ w ∈ velocity, A.labelAdv v w ∈ velocity
  phaseAdv_mem : ∀ v ∈ velocity, ∀ w ∈ velocity, A.phaseAdv v w ∈ velocity
  average_mem : ∀ v ∈ velocity, A.average v ∈ velocity

end HierarchyOperators

namespace HierarchyProfiles

/-- The three velocity components and two pressures at one level have
the prescribed submodule memberships. -/
structure LevelMem (u : HierarchyProfiles E F) (velocity : Submodule ℝ E)
    (pressure : Submodule ℝ F) (p : ℕ) : Prop where
  V_mem : u.V p ∈ velocity
  C_mem : u.C p ∈ velocity
  B_mem : u.B p ∈ velocity
  p_mem : u.p p ∈ pressure
  q_mem : u.q p ∈ pressure

variable {u : HierarchyProfiles E F} {velocity : Submodule ℝ E} {pressure : Submodule ℝ F}
  {p : ℕ}

/-- If the profiles of the levels `p` and `p - 1` are in the subspaces, then
`Y_p = V_p + C_(p-1)` is in the subspace of velocities. -/
theorem LevelMem.Y_mem (h : u.LevelMem velocity pressure p)
    (hPrev : u.LevelMem velocity pressure (p - 1)) : u.Y p ∈ velocity :=
  velocity.add_mem h.V_mem hPrev.C_mem

/-- If the profiles of the levels `p` and `p - 1` are in the subspaces, then `Z_p = Y_p + B_p`
is in the subspace of velocities. -/
theorem LevelMem.Z_mem (h : u.LevelMem velocity pressure p)
    (hPrev : u.LevelMem velocity pressure (p - 1)) : u.Z p ∈ velocity :=
  velocity.add_mem (h.Y_mem hPrev) h.B_mem

/-- If the profiles of every level are in the subspaces, then the total velocity, the sum of
`V_p + C_p + B_p` over the levels `1 ≤ p ≤ P`, is in the subspace of velocities. -/
theorem velocity_mem_of_levelMem (h : ∀ i, u.LevelMem velocity pressure i) (P : ℕ) :
    u.velocity P ∈ velocity :=
  velocity.sum_mem fun i _ => velocity.add_mem
    (velocity.add_mem (h i).V_mem (h i).C_mem) (h i).B_mem

/-- If the profiles of every level are in the subspaces, then the total pressure, the sum of
the two pressures of the levels `1 ≤ p ≤ P`, is in the subspace of pressures. -/
theorem pressure_mem_of_levelMem (h : ∀ i, u.LevelMem velocity pressure i) (P : ℕ) :
    u.pressure P ∈ pressure :=
  pressure.sum_mem fun i _ => pressure.add_mem (h i).p_mem (h i).q_mem

end HierarchyProfiles

namespace HierarchyOperators

variable {A : HierarchyOperators E F} {velocity : Submodule ℝ E} {pressure : Submodule ℝ F}

/-- The preliminary source needs parity only at lower levels. Its
level-two switch contribution has the same parity as the completion. -/
theorem sourceBeforeMean_mem_of_mem_before
    (hA : A.PreservesSubmodules velocity pressure) {u : HierarchyProfiles E F}
    {P p : ℕ} (hp : 2 ≤ p) (hprev : ∀ i < p, u.LevelMem velocity pressure i)
    {completionSwitch : E} (hSwitch : completionSwitch ∈ velocity) :
    A.sourceBeforeMean u P completionSwitch p ∈ velocity := by
  have hlabel : hierarchyAdvectionAtLevel P 0 p (A.labelProduct u) ∈ velocity := by
    apply velocity.sum_mem
    intro ij hij
    obtain ⟨hi, hj, hsum⟩ := hierarchy_indices_of_mem_level hij
    obtain ⟨hi', hj'⟩ := hierarchy_label_inputs_previous hi hj (by simpa using hsum)
    exact hA.labelAdv_mem _ ((hprev _ hi').Z_mem (hprev _ (by omega)))
      _ ((hprev _ hj').Z_mem (hprev _ (by omega)))
  have hfast : hierarchyAdvectionAtLevel P 1 p (A.completionPhaseProduct u) ∈ velocity := by
    apply velocity.sum_mem
    intro ij hij
    obtain ⟨hi, hj, hsum⟩ := hierarchy_indices_of_mem_level hij
    obtain ⟨hi', hj', _, _⟩ := hierarchy_phase_inputs_previous hi hj hsum
    exact hA.phaseAdv_mem _ (hprev _ hi').C_mem _ ((hprev _ hj').Y_mem (hprev _ (by omega)))
  have hswitch : (if p = 2 then completionSwitch else 0) ∈ velocity := by
    split_ifs
    · exact hSwitch
    · exact velocity.zero_mem
  have hPrev := hprev (p - 1) (by omega)
  exact velocity.add_mem (velocity.add_mem (velocity.sub_mem
    (velocity.add_mem (hA.material_mem _ hPrev.C_mem) (hA.labelGrad_mem _ hPrev.p_mem))
    hswitch) hlabel) hfast

/-- The supplementary source uses the new mean but only older
oscillations and completions. -/
theorem meanPhaseAdvectionAtLevel_mem_of_mem_before
    (hA : A.PreservesSubmodules velocity pressure) {u : HierarchyProfiles E F}
    {P p : ℕ} (hp : p ≤ P) (hprev : ∀ i < p, u.LevelMem velocity pressure i)
    (hB : u.B p ∈ velocity) :
    hierarchyAdvectionAtLevel P 1 p (A.meanPhaseProduct u) ∈ velocity := by
  rw [A.meanPhaseAdvectionAtLevel_eq_sum u hp]
  apply velocity.sum_mem
  intro i hi
  obtain ⟨hi₂, hip⟩ := Finset.mem_Icc.mp hi
  have hmean : u.B i ∈ velocity := by
    rcases lt_or_eq_of_le hip with hlt | heq
    · exact (hprev i hlt).B_mem
    · rwa [heq]
  exact hA.phaseAdv_mem _ hmean _
    ((hprev _ (by omega)).Y_mem (hprev _ (by omega)))

/-- Every retained term and interaction above the retained depth has
the velocity parity of the exact hierarchy. -/
theorem remainder_mem_of_levelMem (hA : A.PreservesSubmodules velocity pressure)
    {u : HierarchyProfiles E F} (h : ∀ i, u.LevelMem velocity pressure i) (P : ℕ) :
    A.remainder u P ∈ velocity := by
  have hslow : (∑ ij ∈ hierarchyTailPairs P 0, A.labelProduct u ij) ∈ velocity :=
    velocity.sum_mem fun ij _ => hA.labelAdv_mem _
      ((h ij.1).Z_mem (h _)) _ ((h ij.2).Z_mem (h _))
  have hfast : (∑ ij ∈ hierarchyTailPairs P 1,
      (A.completionPhaseProduct u ij + A.meanPhaseProduct u ij)) ∈ velocity := by
    apply velocity.sum_mem
    intro ij _
    have hY := (h ij.2).Y_mem (h _)
    exact velocity.add_mem (hA.phaseAdv_mem _ (h (ij.1 - 1)).C_mem _ hY)
      (hA.phaseAdv_mem _ (h ij.1).B_mem _ hY)
  exact velocity.add_mem
    (velocity.add_mem (velocity.add_mem (hA.material_mem _ (h P).C_mem)
      (hA.labelGrad_mem _ (h P).p_mem)) hslow) hfast

end HierarchyOperators

namespace FiniteHierarchySolvers

variable {A : HierarchyOperators E F} {velocity : Submodule ℝ E} {pressure : Submodule ℝ F}

/-- The actual selected recursion keeps its velocity and pressure
submodules when each selected solver has the corresponding closure.
Statement: let the operators `A` preserve a subspace of velocities and a subspace of pressures
(`PreservesSubmodules`), and let `S` be solvers for `A`. Suppose the mean solve returns a mean
in the subspace of velocities and a pressure in the subspace of pressures for every source in
the subspace of velocities, the transverse solve does the same, and the completion maps the
velocity of a transverse output of the subspace into the subspace. If the completion switch,
the residual of the parent and the leading velocity are in the subspace of velocities and the
leading pressure is in the subspace of pressures, then for every depth `P ≥ 1` and every level
`p` the profiles `V_p`, `C_p`, `B_p` and the two pressures of `S.construct` are in the
subspaces. This is the algebra behind the oddness of the corrected velocity. The proof is a
strong induction on the level: the source of level `p` is built by the operators from the
profiles of lower levels and, for the transverse source, from the mean of level `p`, which is
solved first. -/
theorem construct_levelMem (S : FiniteHierarchySolvers A)
    (hA : A.PreservesSubmodules velocity pressure) {P : ℕ} (hP : 1 ≤ P)
    (completionSwitch parentResidual : E) (hR : A.average parentResidual = parentResidual)
    (leading : HierarchyTransverseOutput A)
    (hSwitch : completionSwitch ∈ velocity) (hResidual : parentResidual ∈ velocity)
    (hLeadingV : leading.V ∈ velocity) (hLeadingP : leading.p ∈ pressure)
    (hMean : ∀ (f : E) (hf : A.average f = f), f ∈ velocity →
      (S.solveMean f hf).val.B ∈ velocity ∧ (S.solveMean f hf).val.q ∈ pressure)
    (hTransverse : ∀ (f : E) (hf : A.average f = 0), f ∈ velocity →
      (S.solveTransverse f hf).val.V ∈ velocity ∧ (S.solveTransverse f hf).val.p ∈ pressure)
    (hCompletion : ∀ o : HierarchyTransverseOutput A, o.V ∈ velocity → S.complete o.V ∈ velocity) :
    ∀ p, (S.construct P completionSwitch parentResidual hR leading).LevelMem velocity pressure p := by
  let u := S.construct P completionSwitch parentResidual hR leading
  change ∀ p, u.LevelMem velocity pressure p
  intro p
  induction p using Nat.strongRecOn with
  | ind p hprev =>
    by_cases hzero : p = 0 ∨ P < p
    -- outside the levels `1, ..., P` all profiles are zero
    · obtain ⟨hV, hC, hB, hpress, hq⟩ :=
        S.construct_eq_zero_of_index hP hzero completionSwitch parentResidual hR leading
      exact ⟨hV.symm ▸ velocity.zero_mem, hC.symm ▸ velocity.zero_mem,
        hB.symm ▸ velocity.zero_mem, hpress.symm ▸ pressure.zero_mem,
        hq.symm ▸ pressure.zero_mem⟩
    · have hpP : p ≤ P := by omega
      have hretained : p ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr ⟨by omega, hpP⟩
      have hC := S.construct_completion hretained completionSwitch parentResidual hR leading
      by_cases hfirst : p = 1
      -- level one: the prescribed leading profiles and their completion
      · subst p
        obtain ⟨hV, hpress, hB, hq⟩ := S.construct_leading P completionSwitch parentResidual hR leading
        have hComp : u.C 1 ∈ velocity := by
          rw [hC, hV]
          exact hCompletion leading hLeadingV
        exact ⟨hV.symm ▸ hLeadingV, hComp, hB.symm ▸ velocity.zero_mem,
          hpress.symm ▸ hLeadingP, hq.symm ▸ pressure.zero_mem⟩
      -- a level `p ≥ 2`: the source `H`, then the mean, then the transverse solve, then `C`
      · have hp₂ : 2 ≤ p := by omega
        have hcorrection : p ∈ Finset.Icc 2 P := Finset.mem_Icc.mpr ⟨hp₂, hpP⟩
        let H := A.sourceBeforeMean u P completionSwitch p
        have hH : H ∈ velocity := HierarchyOperators.sourceBeforeMean_mem_of_mem_before hA hp₂ hprev hSwitch
        let meanForce := -A.average H - (if p = 2 then parentResidual else 0)
        have hparent : (if p = 2 then parentResidual else 0) ∈ velocity := by
          split_ifs
          · exact hResidual
          · exact velocity.zero_mem
        have hmeanForce : meanForce ∈ velocity :=
          velocity.sub_mem (velocity.neg_mem (hA.average_mem _ hH)) hparent
        obtain ⟨hm, hB, hq⟩ :=
          S.construct_mean_selected hcorrection completionSwitch parentResidual hR leading
        obtain ⟨hMeanB, hMeanQ⟩ := hMean meanForce hm hmeanForce
        have hBmem : u.B p ∈ velocity := hB.symm ▸ hMeanB
        have hfast := HierarchyOperators.meanPhaseAdvectionAtLevel_mem_of_mem_before hA hpP hprev hBmem
        let oscForce := -(H - A.average H) -
          hierarchyAdvectionAtLevel P 1 p (A.meanPhaseProduct u)
        have hoscForce : oscForce ∈ velocity := velocity.sub_mem
          (velocity.neg_mem (velocity.sub_mem hH (hA.average_mem _ hH))) hfast
        obtain ⟨ho, hV, hpress⟩ :=
          S.construct_transverse_selected hcorrection completionSwitch parentResidual hR leading
        obtain ⟨hOscV, hOscP⟩ := hTransverse oscForce ho hoscForce
        have hComp : u.C p ∈ velocity := by
          rw [hC, hV]
          exact hCompletion (S.solveTransverse oscForce ho).val hOscV
        exact ⟨hV.symm ▸ hOscV, hComp, hBmem, hpress.symm ▸ hOscP, hq.symm ▸ hMeanQ⟩

end FiniteHierarchySolvers

end Algebra

namespace HierarchyTwistedProfile

variable {T : ℝ} {k : Vec3}

/-- Profiles of a fixed reflection sign form a submodule of the twisted
profile space: the profiles `f` with `f(t, -a, -s) = sign • f(t, a, s)` at every point. With
`sign = -1` these are the odd velocities, and with `sign = 1` the even pressures and the even
coefficients. -/
def reflectionSubmodule (sign : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (HierarchyTwistedProfile T k E) where
  carrier := {f | HierarchyProfileReflectionParity sign f.val.val.val}
  zero_mem' := by intro x; exact (smul_zero sign).symm
  add_mem' := by
    intro f g hf hg x
    change f.val.val.val (hierarchyProfileReflection x) + g.val.val.val (hierarchyProfileReflection x) =
      sign • (f.val.val.val x + g.val.val.val x)
    rw [hf x, hg x, smul_add]
  smul_mem' := by
    intro c f hf x
    change c • f.val.val.val (hierarchyProfileReflection x) = sign • (c • f.val.val.val x)
    rw [hf x, smul_comm]

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "SP" => HierarchyTwistedProfile T k ℝ
local notation "VPmap" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)

/-- Even coframe, material matrix, and covector give closure on odd
velocities and even pressures. Statement: if the profiles `G` of the inverse deformation, `M`
of the strain and `κ` of the wave vector are even under the reflection of label and phase,
then the six operators over them preserve the subspace of odd velocities and the subspace of
even pressures. This supplies the hypothesis of `construct_levelMem` for the expansion over an
odd parent. The proof quotes the parity of each operator: `∂ₜ + M` and the phase average keep
the parity, and each derivative in label or phase reverses it. -/
theorem concrete_preservesReflectionSubmodules (hT : 0 < T) (G M : VPmap) (κ : VP)
    (hG : HierarchyProfileReflectionParity 1 G.val.val.val)
    (hM : HierarchyProfileReflectionParity 1 M.val.val.val)
    (hκ : HierarchyProfileReflectionParity 1 κ.val.val.val) :
    (twistedHierarchyOperators hT G M κ).PreservesSubmodules
      (reflectionSubmodule (-1) Vec3) (reflectionSubmodule 1 ℝ) := by
  constructor
  · intro f hf
    exact material_reflectionParity hT G M κ f (-1) hM hf
  · intro p hp
    exact labelGrad_reflectionParity hT G M κ p 1 hG hp
  · intro p hp
    exact phaseGrad_reflectionParity hT G M κ p 1 hκ hp
  · intro f hf g hg
    have h := labelAdv_reflectionParity hT G M κ f g (-1) (-1) hG hf hg
    exact (by norm_num at h; exact h)
  · intro f hf g hg
    have h := phaseAdv_reflectionParity hT G M κ f g (-1) (-1) hκ hf hg
    exact (by norm_num at h; exact h)
  · intro f hf
    exact average_reflectionParity hT f (-1) hf

/-- Odd leading velocities and parent and switch sources, even leading
pressure and coefficients, and parity-preserving selected solves give
the exact constructed hierarchy its reflection parity through all levels.
Statement: let the coefficient profiles `G`, `M`, `κ` be even under the reflection
`(a, s) ↦ (-a, -s)`, let the completion switch, the residual of the parent and the leading
velocity be odd and the leading pressure even, and let each of the three solves of `S` return
an odd velocity (and an even pressure) for an odd source or input. Then for the profiles `u` of
the recursion of depth `P ≥ 1`: every `V_i`, `C_i` and `B_i` is odd and every pressure is even,
the total velocity is odd, the total pressure is even, and the remainder `R_P` is odd. These
are the parities stated in Section 5.5 of the paper. They give an odd velocity and an even
pressure in the position (`PhysicalApproximationProperties.reflection`). The proof is
`construct_levelMem` for the subspaces of odd velocities and of even pressures. -/
theorem construct_reflectionParity (hT : 0 < T) (G M : VPmap) (κ : VP)
    (S : FiniteHierarchySolvers (twistedHierarchyOperators hT G M κ))
    {P : ℕ} (hP : 1 ≤ P) (completionSwitch parentResidual : VP)
    (hR : (twistedHierarchyOperators hT G M κ).average parentResidual = parentResidual)
    (leading : HierarchyTransverseOutput (twistedHierarchyOperators hT G M κ))
    (hG : HierarchyProfileReflectionParity 1 G.val.val.val)
    (hM : HierarchyProfileReflectionParity 1 M.val.val.val)
    (hκ : HierarchyProfileReflectionParity 1 κ.val.val.val)
    (hSwitch : HierarchyProfileReflectionParity (-1) completionSwitch.val.val.val)
    (hResidual : HierarchyProfileReflectionParity (-1) parentResidual.val.val.val)
    (hLeadingV : HierarchyProfileReflectionParity (-1) leading.V.val.val.val)
    (hLeadingP : HierarchyProfileReflectionParity 1 leading.p.val.val.val)
    (hMean : ∀ (f : VP) (hf : (twistedHierarchyOperators hT G M κ).average f = f),
      HierarchyProfileReflectionParity (-1) f.val.val.val →
      HierarchyProfileReflectionParity (-1) (S.solveMean f hf).val.B.val.val.val ∧
        HierarchyProfileReflectionParity 1 (S.solveMean f hf).val.q.val.val.val)
    (hTransverse : ∀ (f : VP) (hf : (twistedHierarchyOperators hT G M κ).average f = 0),
      HierarchyProfileReflectionParity (-1) f.val.val.val →
      HierarchyProfileReflectionParity (-1) (S.solveTransverse f hf).val.V.val.val.val ∧
        HierarchyProfileReflectionParity 1 (S.solveTransverse f hf).val.p.val.val.val)
    (hCompletion : ∀ o : HierarchyTransverseOutput (twistedHierarchyOperators hT G M κ),
      HierarchyProfileReflectionParity (-1) o.V.val.val.val →
      HierarchyProfileReflectionParity (-1) (S.complete o.V).val.val.val) :
    let u := S.construct P completionSwitch parentResidual hR leading
    (∀ i, HierarchyProfileReflectionParity (-1) (u.V i).val.val.val ∧
      HierarchyProfileReflectionParity (-1) (u.C i).val.val.val ∧
      HierarchyProfileReflectionParity (-1) (u.B i).val.val.val ∧
      HierarchyProfileReflectionParity 1 (u.p i).val.val.val ∧
      HierarchyProfileReflectionParity 1 (u.q i).val.val.val) ∧
    HierarchyProfileReflectionParity (-1) (u.velocity P).val.val.val ∧
    HierarchyProfileReflectionParity 1 (u.pressure P).val.val.val ∧
    HierarchyProfileReflectionParity (-1)
      ((twistedHierarchyOperators hT G M κ).remainder u P).val.val.val := by
  let u := S.construct P completionSwitch parentResidual hR leading
  let oddVel : Submodule ℝ VP := reflectionSubmodule (-1) Vec3
  let evenPressure : Submodule ℝ SP := reflectionSubmodule 1 ℝ
  have hA : (twistedHierarchyOperators hT G M κ).PreservesSubmodules oddVel evenPressure :=
    concrete_preservesReflectionSubmodules hT G M κ hG hM hκ
  have hLevels : ∀ i, u.LevelMem oddVel evenPressure i :=
    S.construct_levelMem hA hP completionSwitch parentResidual hR leading
      hSwitch hResidual hLeadingV hLeadingP hMean hTransverse hCompletion
  refine ⟨fun i => ?_, u.velocity_mem_of_levelMem hLevels P,
    u.pressure_mem_of_levelMem hLevels P, HierarchyOperators.remainder_mem_of_levelMem hA hLevels P⟩
  obtain ⟨hV, hC, hB, hpress, hq⟩ := hLevels i
  exact ⟨hV, hC, hB, hpress, hq⟩

/-- The leading switch term has odd parity by the leading momentum
equation. Adding it and the completion switch preserves the odd residual. Statement: let `M`
and `κ` be even, the leading velocity odd and the leading pressure even, and let the leading
switch be the left side `(∂ₜ + M) V₁ + κ ∂ₛp₁` of the leading equation. If the completion switch
and the remainder `R_P` are odd, then the sum of the remainder and of the two switch terms is
odd. This sum is the profile of the residual of the approximate solution, the right side of
(5.29), so the residual of the step is odd in the position. -/
theorem remainder_add_switch_reflectionParity (hT : 0 < T) (G M : VPmap) (κ : VP)
    (u : HierarchyProfiles VP SP) (P : ℕ) (leading : HierarchyTransverseOutput
      (twistedHierarchyOperators hT G M κ)) (leadingSwitch completionSwitch : VP)
    (hM : HierarchyProfileReflectionParity 1 M.val.val.val)
    (hκ : HierarchyProfileReflectionParity 1 κ.val.val.val)
    (hV : HierarchyProfileReflectionParity (-1) leading.V.val.val.val)
    (hP : HierarchyProfileReflectionParity 1 leading.p.val.val.val)
    (hLead : (twistedHierarchyOperators hT G M κ).material leading.V +
      (twistedHierarchyOperators hT G M κ).phaseGrad leading.p = leadingSwitch)
    (hC : HierarchyProfileReflectionParity (-1) completionSwitch.val.val.val)
    (hR : HierarchyProfileReflectionParity (-1)
      ((twistedHierarchyOperators hT G M κ).remainder u P).val.val.val) :
    HierarchyProfileReflectionParity (-1)
      (((twistedHierarchyOperators hT G M κ).remainder u P) +
        (leadingSwitch + completionSwitch)).val.val.val := by
  rw [← hLead]
  let oddVel : Submodule ℝ VP := reflectionSubmodule (-1) Vec3
  exact oddVel.add_mem hR (oddVel.add_mem
    (oddVel.add_mem (material_reflectionParity hT G M κ leading.V (-1) hM hV)
      (phaseGrad_reflectionParity hT G M κ leading.p 1 hκ hP)) hC)

end HierarchyTwistedProfile

end

end TorusEuler
