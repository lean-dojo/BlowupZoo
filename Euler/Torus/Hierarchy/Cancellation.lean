/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyCancellation.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.Exponents

/-!
# The residual identity of the finite expansion, as algebra

The momentum equation of the expanded velocity `W` reduces to algebra when the differential
operations are taken as linear and bilinear maps on profiles.
`TorusEuler.HierarchyOperators.momentum_eq_remainder_add_switch` says that if the leading, mean and
transverse equations of the levels hold, then `(∂ₜ + M)W + (W·d̃)W + d̃𝖯 + parentResidual = R_P +
leadingSwitch + completionSwitch`. So the expansion cancels the residual of the parent up to the
remainder `R_P` and two switch terms, given three conditions on the phase.
`TorusEuler.FiniteHierarchySolvers.construct_momentum` applies it to the profiles of the recursion.

## Motivation

Why is the residual of the expanded velocity only the remainder above the depth and the two terms
of the switch? This module proves the momentum identity (5.29) of Proposition 5.4 (Section 5.5 of
the paper, label `cc:uf:hier:prop:identity`) from the supplied mean and transverse equations of
the levels. The identity makes the parent plus the expansion an approximate solution of the Euler
equations with residual `R_P + R_χ̃` (Lemma 5.8). The residual of the parent is cancelled in it
exactly. These approximate solutions are the stages whose limit is the solution of Theorem 1.1.

## The idea

Only the algebra of the expansion is used. The velocity profiles form a real vector space and
the pressure profiles another one. The differential operations of the paper are represented by
their linear and bilinear actions on profiles: `∂ₜ + M`, the label gradient `d`, the phase
gradient `κ ∂ₛ`, the label advection `(Z·d)Z'`, the phase advection `(Z·κ) ∂ₛY` and the phase
average. So `(W·d̃)W` is the sum of the two advections of `W` with itself, and `d̃𝖯` is the sum of
the two gradients of `𝖯`.

Write the velocity `W = ∑_{p ≤ P} (V_p + C_p + B_p)` as `∑_{p ≤ P+1} Z_p` with
`Z_p = V_p + C_{p-1} + B_p`. Expand both advections over the pairs `(i, j)` and sort the pairs by
level: `i + j` for the label advection and `i + j - 1` for the phase advection, since a phase
derivative costs one level. For each level `2 ≤ p ≤ P` the terms of that level are `H_p` and the
advection of the phase by the means, and the mean equation and the transverse equation of level
`p` cancel them. At level two the mean equation also cancels the residual of the parent. What
remains is the linear term of level `P + 1` together with the pairs above the depth, which is the
remainder `R_P`, and the two terms that carry the time derivative of the switch.

## Main results

* **definition** `TorusEuler.HierarchyProfiles`: the profiles of an expansion: for each level `p`
  the oscillation `V_p`, its divergence correction `C_p`, the mean `B_p`, the oscillatory pressure
  `𝗽_p` and the mean pressure `q̄_p`. With it come `Y_p = V_p + C_{p-1}`, `Z_p = Y_p + B_p`, the
  velocity `W = ∑_{p ≤ P} (V_p + C_p + B_p)` and the pressure `𝖯 = ∑_{p ≤ P} (𝗽_p + q̄_p)`.
* **definition** `TorusEuler.HierarchyOperators`: the six operations on profiles listed above, as
  linear and bilinear maps on arbitrary real vector spaces.
* **definition** `TorusEuler.HierarchyOperators.sourceBeforeMean`: the term `H_p` of (5.25) and
  (5.26), which does not contain the advection of the phase by the means.
* **definition** `TorusEuler.HierarchyOperators.remainder`: the remainder `R_P` of (5.30).
* **lemma** `TorusEuler.HierarchyOperators.momentum_eq_remainder_add_switch`: for all operators
  and all profiles with `P ≥ 2`, `C_0 = 0`, `B_1 = 0`, `q̄_1 = 0` and `V_{P+1} = B_{P+1} = 0`:
  if no `V_i` advects a phase, no `B_j` and no `q̄_j` has a phase derivative, the leading pair
  satisfies `(∂ₜ + M)V_1 + κ ∂ₛ𝗽_1 = leadingSwitch`, and the mean and transverse equations hold at
  the levels `2 ≤ p ≤ P`, then the identity (5.29) holds in the form
  `(∂ₜ + M)W + (W·d̃)W + d̃𝖯 + parentResidual = R_P + leadingSwitch + completionSwitch`.
* **lemma** `TorusEuler.HierarchyProfiles.velocity_eq_sum_Z_add_completion`: if `C_0 = 0` and
  `P ≥ 1`, then `W = ∑_{p ≤ P} Z_p + C_P`. These are the two groupings of Proposition 5.4.
* **lemma** `TorusEuler.HierarchyProfiles.divergence_velocity_eq_zero`: a linear map that vanishes
  on every `V_p + C_p` and every `B_p`, `1 ≤ p ≤ P`, vanishes on `W`.
* **lemma** `TorusEuler.HierarchyProfiles.velocity_sub_average`: if a linear map `average`
  vanishes on every `V_p` and `C_p` and fixes every `B_p`, then
  `W - average W = ∑_{p ≤ P} (V_p + C_p)`.

## Relations

The index sets `TorusEuler.hierarchyAdvectionPairs` and `TorusEuler.hierarchyTailPairs` and the
regrouping `TorusEuler.hierarchy_advection_filtration` come from `Euler.Torus.Hierarchy.Exponents`.
`Euler.Torus.Hierarchy.FiniteHierarchyConstruction` builds profiles that satisfy the hypotheses
of the identity. Its theorem `TorusEuler.FiniteHierarchySolvers.construct_momentum` is a corollary
of `momentum_eq_remainder_add_switch`, and its theorems on the divergence and on the oscillatory
part are corollaries of `divergence_velocity_eq_zero` and `velocity_sub_average`.
`Euler.Torus.Hierarchy.LevelBounds` takes the norms of the two sources that are formed from
`sourceBeforeMean`, and `Euler.Torus.Hierarchy.DepthTail` and
`Euler.Torus.Hierarchy.SelectedDepthTail` bound `remainder`. The operators on actual profiles are
`TorusEuler.HierarchySmoothProfile.hierarchyConcreteOperators` and
`TorusEuler.HierarchyTwistedProfile.twistedHierarchyOperators`. Proposition 5.4 for the expansion
over a parent is the theorem
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paper_hierarchy_identity` in
`Euler.Torus.Paper.HierarchyIdentity`.

## What stays open

The equations of the levels are hypotheses here: the leading equation, the mean equations and the
transverse equations, and the three conditions on the phase. The recursion of
`Euler.Torus.Hierarchy.FiniteHierarchyConstruction` supplies them from a mean solver and a
transverse solver. Nothing in this module says that the operators are differential operators, and
there are no estimates. The supports, the symmetry and the smoothness that Proposition 5.4 also
states are proved in other modules of this folder.
-/

@[expose] public section

namespace TorusEuler

private theorem sum_Icc_previous {E : Type*} [AddCommMonoid E]
    (P : ℕ) (f : ℕ → E) :
    (∑ p ∈ Finset.Icc 2 (P + 1), f (p - 1)) = ∑ p ∈ Finset.Icc 1 P, f p := by
  refine Finset.sum_bij' (fun p _ => p - 1) (fun p _ => p + 1)
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p _ => by omega) (fun _ _ => rfl)
  · rw [Finset.mem_Icc] at hp ⊢
    omega
  · rw [Finset.mem_Icc] at hp ⊢
    omega
  · rw [Finset.mem_Icc] at hp
    omega

private theorem sum_Icc_split_first {E : Type*} [AddCommMonoid E]
    {P : ℕ} (hP : 1 ≤ P) (f : ℕ → E) :
    (∑ p ∈ Finset.Icc 1 P, f p) = f 1 + ∑ p ∈ Finset.Icc 2 P, f p := by
  rw [Finset.Icc_eq_cons_Ioc hP, Finset.sum_cons]
  rfl

private theorem bilinear_advection_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (adv : E →ₗ[ℝ] E →ₗ[ℝ] E) (s t : Finset ℕ) (f g : ℕ → E) :
    adv (∑ i ∈ s, f i) (∑ j ∈ t, g j) =
      ∑ ij ∈ s.product t, adv (f ij.1) (g ij.2) := by
  rw [map_sum adv, LinearMap.sum_apply]
  simp only [map_sum]
  exact (Finset.sum_product s t (fun ij => adv (f ij.1) (g ij.2))).symm

/-- The profiles, divergence completions and two parts of the pressure at
each level of the finite expansion.

For each level `p` the fields are the oscillation `V p`, its divergence correction `C p`, the mean
`B p`, the oscillatory pressure `p p` and the mean pressure `q p`, in vector spaces `E` (velocity
profiles) and `F` (pressure profiles) that are not specified. Every statement about the expansion
is a statement about such a record. Nothing is assumed about the entries: the equations between
them are hypotheses of the theorems. -/
structure HierarchyProfiles (E F : Type*) where
  V : ℕ → E
  C : ℕ → E
  B : ℕ → E
  p : ℕ → F
  q : ℕ → F

/-- The actions of `∂t+M`, the two gradient and advection terms, and the
phase average on profiles.

The fields are `material` for `∂ₜ + M`, `labelGrad` for the label gradient `d`, `phaseGrad` for
the phase gradient `κ ∂ₛ`, `labelAdv` for `(Z, Z') ↦ (Z·d)Z'`, `phaseAdv` for
`(Z, Y) ↦ (Z·κ) ∂ₛY` and `average` for the phase average. They are only assumed to be linear and
bilinear maps, so the identity of Proposition 5.4 is proved once for every choice of them. The
operators on actual profiles are built in the modules on smooth, periodic and twisted profiles. -/
structure HierarchyOperators (E F : Type*) [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] where
  material : E →ₗ[ℝ] E
  labelGrad : F →ₗ[ℝ] E
  phaseGrad : F →ₗ[ℝ] E
  labelAdv : E →ₗ[ℝ] E →ₗ[ℝ] E
  phaseAdv : E →ₗ[ℝ] E →ₗ[ℝ] E
  average : E →ₗ[ℝ] E

namespace HierarchyProfiles

variable {E F : Type*}

/-- The oscillatory part `Y_p = V_p + C_{p-1}` of level `p`: the oscillation together with the
divergence correction of the level before. For `p = 0` the index `p - 1` is read as `0`. -/
def Y [Add E] (u : HierarchyProfiles E F) (p : ℕ) : E := u.V p + u.C (p - 1)

/-- The term `Z_p = Y_p + B_p = V_p + C_{p-1} + B_p` of level `p` of the expansion. -/
def Z [Add E] (u : HierarchyProfiles E F) (p : ℕ) : E := u.Y p + u.B p

/-- The velocity of the expansion at depth `P`: `W = ∑_{p=1}^P (V_p + C_p + B_p)`. -/
def velocity [AddCommMonoid E] (u : HierarchyProfiles E F) (P : ℕ) : E :=
  ∑ p ∈ Finset.Icc 1 P, (u.V p + u.C p + u.B p)

/-- The pressure of the expansion at depth `P`: `𝖯 = ∑_{p=1}^P (𝗽_p + q̄_p)`, the sum of the
oscillatory pressures and the mean pressures. -/
def pressure [AddCommMonoid F] (u : HierarchyProfiles E F) (P : ℕ) : F :=
  ∑ p ∈ Finset.Icc 1 P, (u.p p + u.q p)

/-- The two groupings of the velocity in `cc:uf:hier:prop:identity`.

Statement: if `C_0 = 0` and `P ≥ 1`, then `∑_{p=1}^P (V_p + C_p + B_p) = ∑_{p=1}^P Z_p + C_P`,
with `Z_p = V_p + C_{p-1} + B_p`. This is the first display of Proposition 5.4, and the paper
statement in `Euler.Torus.Paper.HierarchyIdentity` quotes it. The proof shifts the index of the
sum of the corrections by one. -/
theorem velocity_eq_sum_Z_add_completion [AddCommGroup E] (u : HierarchyProfiles E F)
    {P : ℕ} (hP : 1 ≤ P) (hC₀ : u.C 0 = 0) :
    u.velocity P = (∑ i ∈ Finset.Icc 1 P, u.Z i) + u.C P := by
  have hC : (∑ i ∈ Finset.Icc 1 P, u.C (i - 1)) + u.C P = ∑ i ∈ Finset.Icc 1 P, u.C i := by
    have h := sum_Icc_previous P u.C
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ P + 1)] at h
    have hsplit := sum_Icc_split_first hP (fun i => u.C (i - 1))
    simp only [Nat.add_sub_cancel, Nat.sub_self, hC₀, zero_add] at h hsplit
    rw [hsplit]
    exact h
  simp only [velocity, Z, Y, Finset.sum_add_distrib]
  rw [← hC]
  abel

/-- The last index in the quadratic expansion is the last divergence correction. -/
theorem velocity_eq_sum_Z [AddCommGroup E] (u : HierarchyProfiles E F)
    {P : ℕ} (hP : 1 ≤ P) (hC₀ : u.C 0 = 0)
    (hVlast : u.V (P + 1) = 0) (hBlast : u.B (P + 1) = 0) :
    u.velocity P = ∑ i ∈ Finset.Icc 1 (P + 1), u.Z i := by
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ P + 1), u.velocity_eq_sum_Z_add_completion hP hC₀]
  simp only [Z, Y, hVlast, hBlast, Nat.add_sub_cancel, zero_add, add_zero]

/-- If each completed oscillation and each mean is divergence free, their
finite velocity is divergence free.

Statement: a linear map `divergence` that vanishes on `V_p + C_p` and on `B_p` for all
`1 ≤ p ≤ P` vanishes on the velocity `W`. With the total divergence `d̃·` as the map, this is the
clause `d̃·W = 0` of Proposition 5.4; `FiniteHierarchySolvers.construct_divergence_eq_zero` applies
it. The proof is linearity over the finite sum. -/
theorem divergence_velocity_eq_zero {G : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]
    (u : HierarchyProfiles E F) (P : ℕ) (divergence : E →ₗ[ℝ] G)
    (hC : ∀ i ∈ Finset.Icc 1 P, divergence (u.V i + u.C i) = 0)
    (hB : ∀ i ∈ Finset.Icc 1 P, divergence (u.B i) = 0) :
    divergence (u.velocity P) = 0 := by
  unfold velocity
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => by rw [map_add, hC i hi, hB i hi, add_zero]

/-- The oscillatory part of the total velocity is the sum of the
completed oscillations.

Statement: if a linear map `average` vanishes on every `V_p` and every `C_p` and fixes every
`B_p`, then `W - average W = ∑_{p=1}^P (V_p + C_p)`. This is the formula for `W_osc` in
Proposition 5.4, which the support statement and the velocity bounds use through
`FiniteHierarchySolvers.construct_velocity_sub_average`. The proof applies the map term by term. -/
theorem velocity_sub_average [AddCommGroup E] [Module ℝ E]
    (u : HierarchyProfiles E F) (P : ℕ) (average : E →ₗ[ℝ] E)
    (hV : ∀ p, average (u.V p) = 0) (hC : ∀ p, average (u.C p) = 0)
    (hB : ∀ p, average (u.B p) = u.B p) :
    u.velocity P - average (u.velocity P) =
      ∑ p ∈ Finset.Icc 1 P, (u.V p + u.C p) := by
  simp only [velocity, map_sum, map_add, hV, hC, hB, zero_add]
  rw [Finset.sum_add_distrib, add_sub_cancel_right]

end HierarchyProfiles

/-- The level-`p` contribution of a quadratic term: the sum of `f (i, j)` over the pairs of
`hierarchyAdvectionPairs P shift` whose level `i + j - shift` equals `p`. -/
def hierarchyAdvectionAtLevel {E : Type*} [AddCommMonoid E]
    (P shift p : ℕ) (f : ℕ × ℕ → E) : E :=
  ∑ ij ∈ hierarchyAdvectionPairs P shift with hierarchyAdvectionLevel shift ij = p, f ij

namespace HierarchyOperators

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The label advection `(Z_i·d)Z_j` of the pair of levels `(i, j)`. -/
def labelProduct (A : HierarchyOperators E F) (u : HierarchyProfiles E F) (ij : ℕ × ℕ) : E :=
  A.labelAdv (u.Z ij.1) (u.Z ij.2)

/-- The advection of the phase by a divergence correction, `(C_{i-1}·κ) ∂ₛY_j`, for the pair of
levels `(i, j)`. -/
def completionPhaseProduct (A : HierarchyOperators E F) (u : HierarchyProfiles E F)
    (ij : ℕ × ℕ) : E :=
  A.phaseAdv (u.C (ij.1 - 1)) (u.Y ij.2)

/-- The advection of the phase by a mean, `(B_i·κ) ∂ₛY_j`, for the pair of levels `(i, j)`. These
are the terms of the supplementary transverse source (5.28). -/
def meanPhaseProduct (A : HierarchyOperators E F) (u : HierarchyProfiles E F)
    (ij : ℕ × ℕ) : E :=
  A.phaseAdv (u.B ij.1) (u.Y ij.2)

private theorem phase_advection_expand
    (A : HierarchyOperators E F) (u : HierarchyProfiles E F)
    {P : ℕ} (hP : 1 ≤ P) (hC₀ : u.C 0 = 0) (hB₁ : u.B 1 = 0)
    (hVlast : u.V (P + 1) = 0) (hBlast : u.B (P + 1) = 0)
    (htransverse : ∀ i v, A.phaseAdv (u.V i) v = 0)
    (hmean : ∀ j v, A.phaseAdv v (u.B j) = 0) :
    A.phaseAdv (u.velocity P) (u.velocity P) =
      ∑ ij ∈ hierarchyAdvectionPairs P 1, (A.completionPhaseProduct u ij + A.meanPhaseProduct u ij) := by
  rw [u.velocity_eq_sum_Z hP hC₀ hVlast hBlast, bilinear_advection_sum]
  change (∑ ij ∈ hierarchyAdvectionPairs P 0, A.phaseAdv (u.Z ij.1) (u.Z ij.2)) = _
  have hsubset : hierarchyAdvectionPairs P 1 ⊆ hierarchyAdvectionPairs P 0 := by
    intro ij hij
    have h := (Finset.mem_product
      (s := Finset.Icc 2 (P + 1)) (t := Finset.Icc 1 (P + 1))).mp hij
    apply (Finset.mem_product
      (s := Finset.Icc 1 (P + 1)) (t := Finset.Icc 1 (P + 1))).mpr
    rw [Finset.mem_Icc] at h
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, h.1.2⟩, h.2⟩
  rw [← Finset.sum_subset hsubset]
  · refine Finset.sum_congr rfl fun ij _ => ?_
    rw [show u.Z ij.2 = u.Y ij.2 + u.B ij.2 from rfl]
    simp only [map_add, hmean, add_zero, completionPhaseProduct, meanPhaseProduct]
    rw [show u.Z ij.1 = u.V ij.1 + u.C (ij.1 - 1) + u.B ij.1 from rfl]
    simp only [map_add, LinearMap.add_apply, htransverse, zero_add]
  · intro ij hij hnot
    have h := (Finset.mem_product
      (s := Finset.Icc 1 (P + 1)) (t := Finset.Icc 1 (P + 1))).mp hij
    have hfirst : ij.1 = 1 := by
      by_contra hne
      apply hnot
      apply (Finset.mem_product
        (s := Finset.Icc 2 (P + 1)) (t := Finset.Icc 1 (P + 1))).mpr
      rw [Finset.mem_Icc] at h
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, h.1.2⟩, h.2⟩
    simp only [HierarchyProfiles.Z, HierarchyProfiles.Y, hfirst, Nat.sub_self, hC₀, hB₁,
      add_zero, htransverse]

/-- `H_p` before the mean's phase advection is added. At level two the
linear part is the switched linear term with the activation derivative
removed, as in `cc:uf:hier:eq:H2`.

In formulas, `H_p = (∂ₜ + M)C_{p-1} + d𝗽_{p-1} + ∑_{i+j=p} (Z_i·d)Z_j +
∑_{i+j=p+1, i ≥ 2} (C_{i-1}·κ) ∂ₛY_j`, with indices from `1` to `P + 1`, and at `p = 2` the vector
`completionSwitch` is subtracted. This is (5.25) for `p = 2` and (5.26) for `p ≥ 3`. Its phase
average is the source of the mean equation of level `p`, and its oscillatory part, together with
the advection of the phase by the means, is the source of the transverse equation. -/
def sourceBeforeMean (A : HierarchyOperators E F) (u : HierarchyProfiles E F)
    (P : ℕ) (completionSwitch : E) (p : ℕ) : E :=
  A.material (u.C (p - 1)) + A.labelGrad (u.p (p - 1)) -
    (if p = 2 then completionSwitch else 0) +
    hierarchyAdvectionAtLevel P 0 p (A.labelProduct u) +
    hierarchyAdvectionAtLevel P 1 p (A.completionPhaseProduct u)

/-- The two linear terms at level `P+1` and the quadratic interactions
above depth `P`, as in `cc:uf:hier:eq:tail`.

In formulas, `R_P = (∂ₜ + M)C_P + d𝗽_P + ∑ (Z_i·d)Z_j + ∑ ((C_{i-1} + B_i)·κ) ∂ₛY_j`, where both
sums run over `1 ≤ i, j ≤ P + 1`, the first with `i + j ≥ P + 1` and the second with `i ≥ 2` and
`i + j ≥ P + 2`. This is (5.30). It is the part of the residual that the depth `P` makes small
(Theorem 5.6, bound (5.38)). -/
def remainder (A : HierarchyOperators E F) (u : HierarchyProfiles E F) (P : ℕ) : E :=
  A.material (u.C P) + A.labelGrad (u.p P) +
    (∑ ij ∈ hierarchyTailPairs P 0, A.labelProduct u ij) +
    (∑ ij ∈ hierarchyTailPairs P 1, (A.completionPhaseProduct u ij + A.meanPhaseProduct u ij))

/-- The residual identity `cc:uf:hier:eq:residual` follows from the leading
wave equation, the mean and transverse equations at every retained level,
and the phase-advection compatibility of the profiles.

Statement: let `P ≥ 2`, `C_0 = 0`, `B_1 = 0`, `q̄_1 = 0`, `V_{P+1} = 0` and `B_{P+1} = 0`. Assume
that `phaseAdv (V_i, ·) = 0`, `phaseAdv (·, B_j) = 0` and `phaseGrad q̄_j = 0` for all `i`, `j`
(in the paper: `V_i` is perpendicular to `κ`, and the means and their pressures do not depend on
the phase), that `(∂ₜ + M)V_1 + κ ∂ₛ𝗽_1 = leadingSwitch`, and that for `2 ≤ p ≤ P` the mean equation
`(∂ₜ + M)B_p + dq̄_p = -⟨H_p⟩`, with `-parentResidual` added at `p = 2`, and the transverse
equation `(∂ₜ + M)V_p + κ ∂ₛ𝗽_p = -(H_p - ⟨H_p⟩) - ∑_{i=2}^p (B_i·κ) ∂ₛY_{p+1-i}` hold. Then
`(∂ₜ + M)W + (W·d)W + (W·κ) ∂ₛW + d𝖯 + κ ∂ₛ𝖯 + parentResidual
= R_P + (leadingSwitch + completionSwitch)`, which is (5.29) of Proposition 5.4.

This is the reason why the expansion gives an approximate solution; `construct_momentum` applies
it to the profiles of the recursion. The proof splits the linear terms by level, expands the two
advections over pairs of levels and sorts them into the levels `2 ≤ p ≤ P` and the tail, and then
cancels each level with its two equations. -/
theorem momentum_eq_remainder_add_switch
    (A : HierarchyOperators E F) (u : HierarchyProfiles E F)
    {P : ℕ} (hP : 2 ≤ P) (leadingSwitch completionSwitch parentResidual : E)
    (hC₀ : u.C 0 = 0) (hB₁ : u.B 1 = 0) (hq₁ : u.q 1 = 0)
    (hVlast : u.V (P + 1) = 0) (hBlast : u.B (P + 1) = 0)
    (htransverse : ∀ i v, A.phaseAdv (u.V i) v = 0)
    (hphaseMean : ∀ j v, A.phaseAdv v (u.B j) = 0)
    (hphasePressure : ∀ j, A.phaseGrad (u.q j) = 0)
    (hleading : A.material (u.V 1) + A.phaseGrad (u.p 1) = leadingSwitch)
    (hmean : ∀ p ∈ Finset.Icc 2 P,
      A.material (u.B p) + A.labelGrad (u.q p) =
        -A.average (A.sourceBeforeMean u P completionSwitch p) -
          (if p = 2 then parentResidual else 0))
    (hosc : ∀ p ∈ Finset.Icc 2 P,
      A.material (u.V p) + A.phaseGrad (u.p p) =
        -(A.sourceBeforeMean u P completionSwitch p -
          A.average (A.sourceBeforeMean u P completionSwitch p)) -
          hierarchyAdvectionAtLevel P 1 p (A.meanPhaseProduct u)) :
    A.material (u.velocity P) + A.labelAdv (u.velocity P) (u.velocity P) +
      A.phaseAdv (u.velocity P) (u.velocity P) +
      A.labelGrad (u.pressure P) + A.phaseGrad (u.pressure P) + parentResidual =
      A.remainder u P + (leadingSwitch + completionSwitch) := by
  let trans := fun p => A.material (u.V p) + A.phaseGrad (u.p p)
  let mean := fun p => A.material (u.B p) + A.labelGrad (u.q p)
  let completionLinear := fun p => A.material (u.C p) + A.labelGrad (u.p p)
  let slow := fun p => hierarchyAdvectionAtLevel P 0 p (A.labelProduct u)
  let fastC := fun p => hierarchyAdvectionAtLevel P 1 p (A.completionPhaseProduct u)
  let fastB := fun p => hierarchyAdvectionAtLevel P 1 p (A.meanPhaseProduct u)
  let levels := Finset.Icc 2 P
  have hP₁ : 1 ≤ P := by omega
  -- the label advection of `W` with itself, sorted into the levels `2 ≤ p ≤ P` and the tail
  have hslow : A.labelAdv (u.velocity P) (u.velocity P) =
      (∑ p ∈ levels, slow p) + ∑ ij ∈ hierarchyTailPairs P 0, A.labelProduct u ij := by
    rw [u.velocity_eq_sum_Z hP₁ hC₀ hVlast hBlast, bilinear_advection_sum]
    exact hierarchy_advection_filtration P 0 (A.labelProduct u)
  -- the same for the phase advection: only the corrections and the means advect a phase
  have hfast : A.phaseAdv (u.velocity P) (u.velocity P) =
      ((∑ p ∈ levels, fastC p) + (∑ p ∈ levels, fastB p)) +
        ∑ ij ∈ hierarchyTailPairs P 1, (A.completionPhaseProduct u ij + A.meanPhaseProduct u ij) := by
    rw [A.phase_advection_expand u hP₁ hC₀ hB₁ hVlast hBlast htransverse hphaseMean,
      hierarchy_advection_filtration P 1]
    simp only [levels, fastC, fastB, hierarchyAdvectionAtLevel, Finset.sum_add_distrib]
  -- the linear terms, split into the transverse, the mean and the completion part of each level
  have hlin : A.material (u.velocity P) + A.labelGrad (u.pressure P) + A.phaseGrad (u.pressure P) =
      (∑ p ∈ Finset.Icc 1 P, trans p) + (∑ p ∈ Finset.Icc 1 P, mean p) +
        ∑ p ∈ Finset.Icc 1 P, completionLinear p := by
    simp only [HierarchyProfiles.velocity, HierarchyProfiles.pressure, trans, mean, completionLinear,
      map_sum, map_add, Finset.sum_add_distrib, hphasePressure, Finset.sum_const_zero, add_zero]
    abel
  -- level one: the leading equation gives `leadingSwitch`, and there is no mean
  have htransSum : (∑ p ∈ Finset.Icc 1 P, trans p) = leadingSwitch + ∑ p ∈ levels, trans p := by
    rw [sum_Icc_split_first hP₁]
    exact congrArg (· + ∑ p ∈ levels, trans p) hleading
  have hmeanSum : (∑ p ∈ Finset.Icc 1 P, mean p) = ∑ p ∈ levels, mean p := by
    rw [sum_Icc_split_first hP₁]
    simp only [levels, mean, hB₁, hq₁, map_zero, zero_add]
  -- the linear term of the correction `C_{p-1}` belongs to level `p`; the last one is in the tail
  have hcompletionSum : (∑ p ∈ Finset.Icc 1 P, completionLinear p) =
      (∑ p ∈ levels, completionLinear (p - 1)) + completionLinear P := by
    rw [← sum_Icc_previous P completionLinear, Finset.sum_Icc_succ_top (by omega : 2 ≤ P + 1)]
    simp only [levels, Nat.add_sub_cancel]
  -- at each level `2 ≤ p ≤ P` the two equations cancel all terms, up to the two terms of level two
  have hlevel (p : ℕ) (hp : p ∈ levels) :
      trans p + mean p + completionLinear (p - 1) + slow p + fastC p + fastB p =
        (if p = 2 then completionSwitch else 0) - (if p = 2 then parentResidual else 0) := by
    have ht := hosc p hp
    have hm := hmean p hp
    change trans p = _ at ht
    change mean p = _ at hm
    rw [ht, hm]
    simp only [sourceBeforeMean, completionLinear, slow, fastC, fastB]
    abel
  -- summed over the levels, what is left is `completionSwitch - parentResidual`
  have hcancel :
      (∑ p ∈ levels, trans p) + (∑ p ∈ levels, mean p) +
        (∑ p ∈ levels, completionLinear (p - 1)) + (∑ p ∈ levels, slow p) +
        (∑ p ∈ levels, fastC p) + (∑ p ∈ levels, fastB p) =
          completionSwitch - parentResidual := by
    have htwo : 2 ∈ levels := Finset.mem_Icc.mpr ⟨le_rfl, hP⟩
    simp only [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hlevel, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', htwo, ite_true]
  calc
    _ = (A.material (u.velocity P) + A.labelGrad (u.pressure P) + A.phaseGrad (u.pressure P)) +
        A.labelAdv (u.velocity P) (u.velocity P) +
        A.phaseAdv (u.velocity P) (u.velocity P) + parentResidual := by abel
    _ = A.remainder u P + leadingSwitch +
        ((∑ p ∈ levels, trans p) + (∑ p ∈ levels, mean p) +
          (∑ p ∈ levels, completionLinear (p - 1)) + (∑ p ∈ levels, slow p) +
          (∑ p ∈ levels, fastC p) + (∑ p ∈ levels, fastB p)) + parentResidual := by
      rw [hlin, htransSum, hmeanSum, hcompletionSum, hslow, hfast]
      change _ = (completionLinear P + _ + _) + _ + _ + _
      abel
    _ = _ := by rw [hcancel]; abel

end HierarchyOperators

end TorusEuler
