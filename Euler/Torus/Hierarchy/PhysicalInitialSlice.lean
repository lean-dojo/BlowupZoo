/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyPhysicalInitialSlice.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalApproximation

/-!
# The oscillation vanishes through the activation time, also when that time is zero

The oscillation of an expansion of depth `P ≥ 1` vanishes for `t ≤ τ`, the activation time `τ`
included, also when `τ = 0`.
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.oscillation_eq_zero_through_nonnegative_activation`
proves it when the leading wave, its pressure and the two switch terms vanish for `t < τ`, and the
leading wave vanishes at time zero if `τ = 0`. The same holds at the points whose label is outside a
closed set `S`, if these terms vanish at the labels outside `S`.
`Euler.Torus.Induction.LaterWaveSelection` applies the theorem to the later waves.

## Motivation

Does the oscillatory part of the new velocity vanish at the activation time itself, and not only
before it? Theorem 7.1 of the paper states that for `j ≥ 2` the oscillation `O_j` vanishes on
`[0, t_j]`, and the second wave is activated at `t_2 = 0`, where there is no earlier time. This
module proves the vanishing on the initial time slice for the expansion over a parent, which
covers that case (item 5 of the proof of Theorem 7.1, Section 7.2). The limit that gives
Theorem 1.1 needs the statement: on `[0, t_j]` the increment `U_j - U_{j-1}` then consists of the
mean and of the Fourier tail only, and these are small in every `C^{m,1/2}` (Section 8.1).

## The idea

At time zero every oscillatory profile is zero. The leading wave is zero there by hypothesis: in
the application its switch vanishes at the activation time. Each higher oscillation `V_p` solves
the transverse equation from zero initial data, the choice made in Section 5.4. A divergence
correction `C[V]` is built from `V` by a primitive in the phase and a curl in the label, with no
time derivative, so it vanishes on every time slice on which `V` does. The oscillatory part of
the expansion is the sum of the `V_p + C_p`, so its Eulerian reading vanishes at time zero. For a
positive activation time `τ` the vanishing for `t ≤ τ` is the support statement of
Proposition 5.4, proved in another module; the two cases together give the statement for every
`τ ≥ 0`.

## Main results

The first two results are in the namespace
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData`; their full names do not fit on a
line.

* **family** `oscillation_eq_zero_through_nonnegative_activation`: for every expansion over a
  parent (`PhysicalApproximationData`) of depth `P ≥ 1`, every activation time `τ ≥ 0` and every
  closed set `S` of labels: if the leading wave, its pressure and the two switch terms vanish
  before `τ` and at the labels outside `S`, and in the case `τ = 0` the leading wave vanishes at
  time zero, then the oscillation `W_osc^♮` vanishes at every `(t, x)` of the slab with `t ≤ τ`
  or with the label of `x` outside `S`.
* **family** `oscillation_eq_zero_at_zero`: if the leading wave of such an expansion vanishes at
  time zero at all labels and phases, then the oscillation vanishes at time zero.
* **lemma** `TorusEuler.HierarchySmoothProfile.profileCompletion_eq_zero_on_time_slice`: if a
  smooth profile `V` vanishes at a time `t` of the slab at all labels and phases, then so does
  its divergence correction `profileCompletion hT G κ hκ V`, for every coframe profile `G` and
  every wave vector profile `κ` without zeros.

## Relations

The expansion and its Eulerian fields are those of `Euler.Torus.Hierarchy.PhysicalApproximation`.
The case `τ > 0` is `PhysicalApproximationData.oscillation_eq_zero_through_activation` of that
module, and the case of a label outside `S` is `PhysicalApproximationData.inactive`. The proof at
time zero uses `TorusEuler.FiniteHierarchySolvers.construct_leading`,
`TorusEuler.FiniteHierarchySolvers.construct_transverse_selected` and
`TorusEuler.FiniteHierarchySolvers.construct_completion`
(`Euler.Torus.Hierarchy.FiniteHierarchyConstruction`) to identify each level with its solve, the
field `velocity_initial` of `TorusEuler.HierarchyTwistedProfile.TransverseResult`
(`Euler.Torus.Hierarchy.TwistedSolves`) for the zero initial data, and
`TorusEuler.wavePotential_zero_of_profile_zero` (`Euler.Torus.Flow.WaveDivergence`) for the
potential. The theorem `TorusEuler.InductiveEulerTip.SelectedLaterInput.oscillation_vanishes` in
`Euler.Torus.Induction.LaterWaveSelection` applies the main result to every later wave, and the
stages carry it to the limit theorem of `Euler.Torus.Limit.InductiveStages`.

## What stays open

That the leading wave vanishes at time zero when `τ = 0`, and that the leading input is inactive
before `τ` and outside `S`, are hypotheses. `Euler.Torus.Induction.LaterWaveSelection` supplies
them for the switched later waves. The first wave is not covered and is not meant to be: its
switch is identically one, and its oscillation is present from time zero.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped InnerProductSpace

namespace TorusEuler

namespace HierarchySmoothProfile

/-- Completion uses only the label and phase variables, so it preserves an
identically zero time slice, including at a slab endpoint. If the profile `V` vanishes at a time
`t ∈ [0, T]` at all labels and phases, then its divergence correction
`profileCompletion hT G κ hκ V` vanishes at that time, for every coframe profile `G` and every
wave vector profile `κ` that has no zero on the slab. `oscillation_eq_zero_at_zero` uses this
for the corrections `C_p` at time zero. The potential `Q[V]` vanishes at time `t`, because it is
a primitive in the phase of `κ × V`, and the curl in the label of the zero field is zero. -/
theorem profileCompletion_eq_zero_on_time_slice {T t : ℝ} (hT : 0 < T)
    (G : HierarchySmoothProfile T (Vec3 →L[ℝ] Vec3)) (κ V : HierarchySmoothProfile T Vec3)
    (hκ : ∀ r ∈ Icc 0 T, ∀ a, κ.val (r, a, 0) ≠ 0) (ht : t ∈ Icc 0 T)
    (hV : ∀ a s, V.val (t, a, s) = 0) (a : Vec3) (s : ℝ) :
    (profileCompletion hT G κ hκ V).val (t, a, s) = 0 := by
  let Q := profileWavePotential hT κ hκ V
  have hQ : (fun b : Vec3 => Q.val (t, b, s)) = fun _ => 0 := by
    funext b
    change (profileWavePotential hT κ hκ V).val (t, b, s) = 0
    rw [profileWavePotential_apply hT κ hκ V ht]
    exact wavePotential_zero_of_profile_zero (hV b) s
  change (profileSlowCurl hT G Q).val (t, a, s) = 0
  rw [profileSlowCurl_apply hT G Q ht, hQ]
  simp only [fderiv_fun_const, Pi.zero_apply, zero_comp]
  exact curlOfDerivativeCLM.map_zero

end HierarchySmoothProfile

namespace HierarchyTwistedProfile.PhysicalApproximationData

variable {T : ℝ} {k : Vec3} {U : Velocity} {X : ℝ → Velocity} {p : Pressure}
  {hT : 0 < T} {d : ParentGeometry hT U X k} {P : ℕ}

local notation "VP" => HierarchyTwistedProfile T k Vec3

private theorem velocity_profile_initial
    (b : PhysicalApproximationData d p P)
    (hLead : ∀ a s, b.leading.output.V.val.val.val (0, a, s) = 0)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 P) :
    profilePhaseAverage hT (b.profiles.V i) = 0 ∧
    ∀ a s, (b.profiles.V i).val.val.val (0, a, s) = 0 := by
  by_cases hOne : i = 1
  · subst i
    have hEq : b.profiles.V 1 = b.leading.output.V :=
      (b.solvers.construct_leading P b.leading.completionSwitch b.parentResidual
        b.parentResidual_average b.leading.output).1
    rw [hEq]
    exact ⟨b.leading.output.average_V, hLead⟩
  · obtain ⟨hi₁, hiP⟩ := Finset.mem_Icc.mp hi
    have hi' : i ∈ Finset.Icc 2 P := Finset.mem_Icc.mpr ⟨by omega, hiP⟩
    let f := -(b.operators.sourceBeforeMean b.profiles P b.leading.completionSwitch i -
      b.operators.average (b.operators.sourceBeforeMean b.profiles P b.leading.completionSwitch i)) -
      hierarchyAdvectionAtLevel P 1 i (b.operators.meanPhaseProduct b.profiles)
    obtain ⟨hf, hEq, _⟩ := b.solvers.construct_transverse_selected hi' b.leading.completionSwitch
      b.parentResidual b.parentResidual_average b.leading.output
    change b.operators.average f = 0 at hf
    let o := solveTransverse hT d.inverse d.strain d.covector d.oscillation f hf
    change b.profiles.V i = o.output.V at hEq
    rw [hEq]
    exact ⟨o.output.average_V, o.velocity_initial⟩

/-- If the leading wave vanishes on the initial slice, then the actual
Eulerian oscillation does too. Every higher transverse solve starts at zero. Precisely: if the
leading wave `V_1` of the expansion `b` vanishes at `(0, a, s)` for all labels `a` and phases
`s`, then `b.oscillation 0 = 0`. This is the case of an activation at time zero in
`oscillation_eq_zero_through_nonnegative_activation`. The oscillation is the reading of the sum
of the `V_p + C_p`. Each `V_p` with `p ≥ 2` is the selected transverse solve, which has zero
initial data, and each `C_p` is the completion of `V_p`, which vanishes at time zero by
`HierarchySmoothProfile.profileCompletion_eq_zero_on_time_slice`. -/
theorem oscillation_eq_zero_at_zero (b : PhysicalApproximationData d p P)
    (hLead : ∀ a s, b.leading.output.V.val.val.val (0, a, s) = 0) : b.oscillation 0 = 0 := by
  funext x
  let z := hierarchyGraphPoint (fun r => X r 0) k 0 x
  let E : VP →ₗ[ℝ] Vec3 := (LinearMap.proj z).comp (((hierarchySmoothProfileSubmodule T Vec3).subtype.comp
    (hierarchyPeriodicProfileSubmodule T Vec3).subtype).comp (hierarchyTwistedProfileSubmodule T k Vec3).subtype)
  rw [b.oscillation_eq_graph_sum]
  change E (∑ i ∈ Finset.Icc 1 P, (b.profiles.V i + b.profiles.C i)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨hMean, hV⟩ := velocity_profile_initial b hLead hi
  have hCompletion : b.profiles.C i = b.solvers.complete (b.profiles.V i) :=
    b.solvers.construct_completion hi b.leading.completionSwitch b.parentResidual
      b.parentResidual_average b.leading.output
  have hC (a : Vec3) (s : ℝ) : (b.profiles.C i).val.val.val (0, a, s) = 0 := by
    rw [hCompletion]
    change (complete hT d.inverse d.covector d.oscillation.covector_independent
      d.oscillation.covector_ne_zero (b.profiles.V i)).val.val.val (0, a, s) = 0
    rw [complete_val_val_of_phaseMean_zero hT d.inverse d.covector d.oscillation.covector_independent
      d.oscillation.covector_ne_zero (b.profiles.V i) hMean]
    exact HierarchySmoothProfile.profileCompletion_eq_zero_on_time_slice hT d.inverse.val.val
      d.covector.val.val (b.profiles.V i).val.val d.oscillation.covector_ne_zero
      (left_mem_Icc.mpr hT.le) hV a s
  change (b.profiles.V i).val.val.val (0, z.2.1, z.2.2) +
    (b.profiles.C i).val.val.val (0, z.2.1, z.2.2) = 0
  rw [hV, hC, add_zero]

/-- The oscillation vanishes through activation on the closed time slab,
including when activation is exactly at the initial endpoint. Hypotheses: `P ≥ 1`, `S` is a
closed set of labels, `τ ≥ 0`, the leading input is inactive for `(τ, S)` (the leading wave, its
pressure and the two switch terms vanish before `τ` and at the labels outside `S`), and if
`τ = 0` the leading wave vanishes at time zero. Conclusion: `b.oscillation t x = 0` for every
`t ∈ [0, T]` and `x` with `t ≤ τ` or with the label `X t 0 x` outside `S`. This gives the last
sentence of Theorem 7.1 of the paper, that `O_j` vanishes on `[0, t_j]` for `j ≥ 2`, where
`t_2 = 0`; it is applied in `InductiveEulerTip.SelectedLaterInput.oscillation_vanishes`. For
`τ > 0` this is `oscillation_eq_zero_through_activation`. For `τ = 0` the time zero is
`oscillation_eq_zero_at_zero` and a label outside `S` is `inactive`. -/
theorem oscillation_eq_zero_through_nonnegative_activation (b : PhysicalApproximationData d p P)
    {τ : ℝ} {S : Set Vec3} (hP : 1 ≤ P) (hS : IsClosed S) (hτ : 0 ≤ τ)
    (hL : b.leading.Inactive τ S)
    (hLead : τ = 0 → ∀ a s, b.leading.output.V.val.val.val (0, a, s) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3) (hx : t ≤ τ ∨ X t 0 x ∉ S) : b.oscillation t x = 0 := by
  obtain hτ | rfl := hτ.lt_or_eq
  · exact b.oscillation_eq_zero_through_activation hP hS hτ hL ht x hx
  · obtain ht₀ | hOutside := hx
    · have he := le_antisymm ht₀ ht.1
      subst t
      exact congrFun (b.oscillation_eq_zero_at_zero (hLead rfl)) x
    · exact (b.inactive hP hS hL ht x (Or.inr hOutside)).1

end HierarchyTwistedProfile.PhysicalApproximationData

end TorusEuler
