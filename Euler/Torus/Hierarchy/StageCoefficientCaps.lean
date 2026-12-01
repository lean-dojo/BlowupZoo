/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyStageCoefficientCaps.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalHierarchyProfileBounds
public import Euler.Torus.Hierarchy.TwistedCoefficientNorms
public import Euler.Torus.Hierarchy.TwistedRelayCoefficientBudget
public import Euler.Torus.Hierarchy.TwistedSlowSourceBounds
public import Euler.Torus.Induction.ParentGeometry
public import Euler.Torus.Induction.StageVelocityJetBounds

/-!
# Coefficient bounds for a stage of the induction, with constants that do not see the stage

A label derivative of the inverse deformation of a stage of the induction costs `D^7`, and its
weight `ℓ = D^(-a)`, `a ≥ 7`, pays for it.
`TorusEuler.InductiveEulerStage.exists_stageCoefficientCaps` gives constants `C m ≥ 0` such that
every stage of frequency `μ ≥ 1` with slab data on `[0, T]`, `T ≤ 1`, satisfies
`TorusEuler.InductiveEulerStage.StageCoefficientCaps` with `D = μ^9` and this `ℓ`. The width is
`h = freq^(-1/2)`, with `freq > 0` the length of the transported wave vector at the origin at one
time. `Euler.Torus.Induction.ProfileBounds` and `Euler.Torus.Induction.UniformStageEstimates` start
from it.

## Motivation

The estimates of Section 5 of the paper for the expansion over a parent are stated with
coefficients built from the flow `X` of the parent: the inverse deformation `(D_a X)⁻¹`, the
strain `M = (∇U) ∘ X` and the transported wave vector `κ`. Do the stages of the common sequence
of Theorem 7.1 satisfy the bounds for these coefficients with constants that are fixed before
the schedule of frequencies? This module carries Proposition 5.1, in the weighted form (5.8), for
the actual parent of a step: a stage restricted to the slab `[0, T]` of its next wave, with the
parent bound `D = μ ^ 9` of Section 7.1, `μ` the frequency of the stage. The bounds are the
coefficient inputs of the advection estimate (5.39) and of the relay estimate of Lemma 5.5, which
Theorem 5.6 needs at every order and at every step of the induction. Theorem 1.1 is obtained
from that induction by passing to the limit.

## The idea

A stage has Fourier modes of size at most `2 μ ^ 5` only and its velocity is at most `μ`. By
Bernstein's inequality its derivatives of order `j` are at most a constant times `D ^ j`. The
bounds of Proposition 5.1 for the derivatives of the flow then give
`‖D^m (D_a X)⁻¹‖ ≤ C m * D ^ (7 * m + 1)` and similar bounds for the wave vector divided by its
length `freq` at the origin. Take the envelope radius `ℓ = D ^ (-a)` with `a ≥ 7`. In the norm
`‖c‖_[m]` each label derivative carries a factor `ℓ`, which pays for the seven powers of `D`
that the derivative costs. So at every order the norm is at most a constant times one fixed
power of `D`: the rows of the inverse deformation divided by `ℓ` cost `D ^ (a + 1)`, and the
form `Z ↦ (Z·κ)/h` with the width `h = freq ^ (-1/2)` costs `D ^ 2 * freq ^ (3/2)`. These are
the two coefficients of the slow and of the fast advection. The constants depend on the order
only, so one sequence `C` serves all stages and all schedules.

## Main results

* **definition** `TorusEuler.InductiveEulerStage.StageCoefficientCaps`: the record of the bounds
  for one stage on a slab, with parameters `a`, `D`, `ℓ`, `h`, `freq` and constants `C`:
  `0 < ℓ ≤ 1`, `ℓ * D ^ 7 ≤ 1`, `ℓ⁻¹ = D ^ a`, `0 < h`, `‖k‖ ≤ D * freq`, the deformation and
  its inverse are at most `D`, the flow maps and the inverse deformation are smooth, the bounds
  `C m * D ^ (7 * m + 1)` for the derivatives of the inverse deformation and their weighted
  form, and the two bounds for the scaled rows and for the scaled phase coefficient.
* **family** `TorusEuler.InductiveEulerStage.exists_stageCoefficientCaps`: there is one sequence
  `C m ≥ 0` such that, for every stage with frequency `μ ≥ 1` on a slab `[0, T]` with `T ≤ 1`,
  every wave vector `k` whose transported vector at the origin has length `freq > 0` at one time
  of the slab, and every `a ≥ 7`, the record holds with `D = μ ^ 9`, `ℓ = D ^ (-a)` and
  `h = freq ^ (-1/2)`.
* **family** `TorusEuler.InductiveEulerStage.StageCoefficientCaps.sourceCaps`: for a stage with
  the record, `D ≥ 1`, `freq ≥ 0`, `C j ≥ 0`, `a ≥ 7`, `b ≥ a + 1` and `K` at least
  `stageSourceCoefficientCost C m`, the coefficient costs of the slow and of the fast advection
  at order `m` are at most `K * D ^ b` and `K * D ^ b * freq ^ (3/2)`.
* **family** `TorusEuler.InductiveEulerStage.exists_stageRelayCoefficientBudgets`: there is one
  sequence `L m ≥ 0` such that, under the same hypotheses with `a ≥ 16`, on every set of times
  of the slab and at every order `m`, the coefficients of the linear relay of Lemma 5.5 satisfy
  `TorusEuler.HierarchyTwistedProfile.WaveRelayCoefficientBudget` with the bound
  `2 * L m * D ^ (15 + a)`.
* **definition** `TorusEuler.InductiveEulerStage.stageCoefficientOrderConstant`,
  `TorusEuler.InductiveEulerStage.stageCoframeOrderConstant` and
  `TorusEuler.InductiveEulerStage.stageSourceCoefficientCost`: the constants at order `m` built
  from `C`: the number of derivative words times the sum of `C j` for `j ≤ m`; one plus that
  sum; and `6` times the square of the product constant times the first.

## Relations

The bounds for the derivatives of the velocity of a stage are
`TorusEuler.InductiveEulerStage.exists_velocity_jet_bounds`
(`Euler.Torus.Induction.StageVelocityJetBounds`). The Lean form of Proposition 5.1 is
`TorusEuler.exists_parent_coefficientJetBounds` (`Euler.Torus.Flow.ParentCoframeEstimates`), and
`TorusEuler.scaledCoframe_jet_bound` gives the weighted form. The two weighted norms are bounded
by `unweightedSeminorm_scaledCoframeRowProfile_le_of_parent_power_bound`
(`Euler.Torus.Hierarchy.TwistedSlowSourceBounds`) and
`unweightedSeminorm_scaledPhaseCoefficient_le_of_normalizedJets`
(`Euler.Torus.Hierarchy.TwistedCoefficientNorms`), and the relay budget is
`TorusEuler.HierarchyTwistedProfile.exists_transportedWaveRelayCoefficientBudget`
(`Euler.Torus.Hierarchy.TwistedRelayCoefficientBudget`) with the factor `ℓ⁻¹` absorbed by
`WaveRelayCoefficientBudget.absorb_inverse_width`. The slab data of a stage are
`TorusEuler.InductiveEulerStage.OnSlab` (`Euler.Torus.Induction.ParentGeometry`).

The record and the two existence theorems are used in `Euler.Torus.Induction.ProfileBounds`,
`Euler.Torus.Induction.StageProfileFlowBounds`, `Euler.Torus.Induction.StageVelocityBounds`,
`Euler.Torus.Induction.StageResidualBounds` and `Euler.Torus.Induction.UniformStageEstimates`,
in `Euler.Torus.Paper.TruncatedHierarchyBounds`, and for the auxiliary theorem in
`Euler.Torus.Terminal.ScheduledProfileBounds` and `Euler.Torus.Terminal.ScheduledGraphReadout`.

## What stays open

The module bounds coefficients only; it says nothing about the profiles of the expansion. The
slab data `OnSlab` of a stage are an input, constructed in the folder `Induction`. The constants
`C m` and `L m` are not computed: they come from the constants of Bernstein's inequality and of
Proposition 5.1. The exponents `9`, `7`, `15` and `16` are the ones that this proof uses and are
not claimed to be the smallest.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.InductiveEulerStage

noncomputable section

local notation "Time(" T ")" => Icc (0 : ℝ) T

/-- One finite-order constant for all normalized coefficient seminorms: the number of sorted
derivative words of order at most `m` in the three labels and the phase, times the sum of the
constants `C j` for `j ≤ m`. The bounds `rowCap` and `fastCap` of `StageCoefficientCaps` are
stated with it, and the bounds for the sources of the expansion in the folder `Induction`
inherit it. -/
def stageCoefficientOrderConstant (C : ℕ → ℝ) (m : ℕ) : ℝ :=
  (hierarchyAdmissibleWords (Fin 4) m).card * ∑ j ∈ Finset.range (m + 1), C j

/-- The graph readout uses a common constant through the requested order: one plus the sum of
the constants `C j` for `j ≤ m`. It bounds every `C j` with `j ≤ m` and is at least one. The
weighted bound `scaledCoframe` of `StageCoefficientCaps` is stated with it, and the Eulerian
bounds for the velocity and the residual of a step use it as the constant of the inverse
deformation. -/
def stageCoframeOrderConstant (C : ℕ → ℝ) (m : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range (m + 1), C j

/-- The constant `stageCoefficientOrderConstant C m` is nonnegative when every `C j` is. -/
theorem stageCoefficientOrderConstant_nonneg (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j) (m : ℕ) :
    0 ≤ stageCoefficientOrderConstant C m :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => hC j)

/-- The constant `stageCoframeOrderConstant C m` is at least one when every `C j` is
nonnegative. -/
theorem stageCoframeOrderConstant_ge_one (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j) (m : ℕ) :
    1 ≤ stageCoframeOrderConstant C m := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hC j)

/-- The common constant is monotone in the order. -/
theorem stageCoframeOrderConstant_mono {C : ℕ → ℝ} (hC : ∀ j, 0 ≤ C j) :
    Monotone (stageCoframeOrderConstant C) := by
  intro m m' hm
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 (Nat.succ_le_succ hm)) (fun j _ _ => hC j))

/-- Each cost up to the requested order is at most the common constant. -/
theorem le_stageCoframeOrderConstant (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j) {j m : ℕ} (hj : j ≤ m) :
    C j ≤ stageCoframeOrderConstant C m :=
  (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_range.2 (Nat.lt_succ_iff.2 hj))).trans
    (le_add_of_nonneg_left zero_le_one)

variable {P : InductiveEulerParameters} {n : ℕ} {activation T : ℝ}
  {s : InductiveEulerStage P n activation} {hT : 0 < T} {k : Vec3}

local notation "G(" s "," t ")" => (fun a : Vec3 => fderiv ℝ (InductiveEulerStage.flow s t 0) (InductiveEulerStage.flow s 0 t a))
local notation "D(" P "," n ")" => (InductiveEulerParameters.frequency P n ^ (9 : ℕ))

/-- The actual coframe controls the slow rows, the normalized covector
controls fast advection, and the inverse chart gives the graph bounds. The record is about a
stage `s` on the slab `[0, T]` with slab data `d`, an exponent `a`, a parent bound `D`, an
envelope radius `ℓ`, a profile width `h`, a frequency `freq` and constants `C`. Its fields are:
the scales (`0 < ℓ ≤ 1`, `ℓ * D ^ 7 ≤ 1`, `ℓ⁻¹ = D ^ a`, `0 < h`, `‖k‖ ≤ D * freq`); the bound
`D` for the derivative of the flow map and of the inverse flow map; the smoothness of both maps
and of the inverse deformation `G`, written in labels; the identity that reads `G` at the label
of a point `x` as the derivative of the inverse flow map at `x`; the bounds
`C m * D ^ (7 * m + 1)` for the derivatives of `G`, their case `m = 1`, and their weighted form
`ℓ ^ j * ‖D^j G‖ ≤ stageCoframeOrderConstant C m * D` for `j ≤ m`; and the bounds for the norm of
order `m` of each row of `G` divided by `ℓ`, by `stageCoefficientOrderConstant C m * D ^ (a + 1)`,
and of the form `Z ↦ (Z·κ)/h`, by `stageCoefficientOrderConstant C m * D ^ 2 * freq ^ (3/2)`.
These are the coefficient hypotheses of the source estimates and of the Eulerian bounds of a
step; `exists_stageCoefficientCaps` proves them for every stage. -/
structure StageCoefficientCaps (d : s.OnSlab hT k) (a : ℕ) (D ℓ h freq : ℝ) (C : ℕ → ℝ) : Prop where
  label_pos : 0 < ℓ
  label_le_one : ℓ ≤ 1
  label_scale : ℓ * D ^ (7 : ℕ) ≤ 1
  label_inverse : ℓ⁻¹ = D ^ a
  phase_pos : 0 < h
  carrier : ‖k‖ ≤ D * freq
  deformation : ∀ t ∈ Time(T), ∀ x : Vec3,
    ‖fderiv ℝ (s.flow 0 t) x‖ ≤ D ∧ ‖fderiv ℝ (s.flow t 0) x‖ ≤ D
  forwardSmooth : ∀ t ∈ Time(T), ContDiff ℝ ∞ (s.flow 0 t)
  inverseSmooth : ∀ t ∈ Time(T), ContDiff ℝ ∞ (s.flow t 0)
  coframeSmooth : ∀ t ∈ Time(T), ContDiff ℝ ∞ (G(s,t))
  coframeGraph : ∀ t ∈ Time(T), ∀ x : Vec3, G(s,t) (s.flow t 0 x) = fderiv ℝ (s.flow t 0) x
  rawCoframe : ∀ m, ∀ t ∈ Time(T), ∀ x : Vec3,
    ‖iteratedFDeriv ℝ m (G(s,t)) x‖ ≤ C m * D ^ (7 * m + 1)
  coframeDerivative : ∀ t ∈ Time(T), ∀ x : Vec3,
    ‖fderiv ℝ (G(s,t)) x‖ ≤ C 1 * D ^ (8 : ℕ)
  scaledCoframe : ∀ m, ∀ t ∈ Time(T), ∀ j ≤ m, ∀ x : Vec3,
    ℓ ^ j * ‖iteratedFDeriv ℝ j (G(s,t)) x‖ ≤ stageCoframeOrderConstant C m * D
  rowCap : ∀ m (i : Fin 3), HierarchyTwistedProfile.unweightedSeminorm False ℓ h m hT
    (HierarchyTwistedProfile.scaledCoframeRowProfile ℓ d.geometry.inverse i) ≤
      stageCoefficientOrderConstant C m * D ^ (a + 1)
  fastCap : ∀ m, HierarchyTwistedProfile.unweightedSeminorm False ℓ h m hT
    (HierarchyTwistedProfile.scaledPhaseCoefficientProfile h d.geometry.covector) ≤
      stageCoefficientOrderConstant C m * D ^ (2 : ℕ) * freq ^ (3 / 2 : ℝ)

set_option maxHeartbeats 2500000 in
/-- The finite Fourier band of the actual stage supplies all coefficient
orders uniformly, with `D = μ^9`, `ℓ = D^(-a)` and the prescribed phase width. In detail: there
is one sequence of constants `C m ≥ 0` such that, for every set of parameters, every stage `s`
with frequency `μ ≥ 1`, every slab `[0, T]` with `T ≤ 1` on which `s` has slab data, every wave
vector `k` whose transported vector at the origin has length `freq > 0` at one time `t₀` of the
slab, and every exponent `a ≥ 7`, the record `StageCoefficientCaps` holds with `D = μ ^ 9`,
`ℓ = D ^ (-a)` and `h = freq ^ (-1/2)`. This is Proposition 5.1 of the paper for the parent of a
step, with constants that are chosen before the schedule; the bounds for the profiles of every
step in the folder `Induction` start from it. The proof takes the derivative bounds of the
velocity from the Fourier band, applies `exists_parent_coefficientJetBounds` to the flow of the
stage, and converts the bounds into weighted norms with `ℓ * D ^ 7 ≤ 1`. -/
theorem exists_stageCoefficientCaps :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {activation T : ℝ}
        {s : InductiveEulerStage P n activation} {hT : 0 < T} {k : Vec3}
        (d : s.OnSlab hT k), T ≤ 1 → 1 ≤ P.frequency n →
        ∀ {freq t₀ : ℝ}, 0 < freq → t₀ ∈ Time(T) → ‖labelWaveVector s.flow 0 0 k t₀‖ = freq →
        ∀ (a : ℕ), 7 ≤ a →
        StageCoefficientCaps d a (D(P,n)) ((D(P,n) ^ a)⁻¹) (freq ^ (-1 / 2 : ℝ)) freq C := by
  -- the constants: Bernstein bounds for the velocity of a stage, then Proposition 5.1
  obtain ⟨R, hR, hVelocity⟩ := exists_velocity_jet_bounds
  obtain ⟨C, hC, hParent⟩ := exists_parent_coefficientJetBounds R hR
  refine ⟨C, hC, ?_⟩
  intro P n activation T s hT k d hT₁ hμ freq t₀ hfreq ht₀ hCenter a ha
  let D := D(P,n)
  let ℓ := (D ^ a)⁻¹
  let h := freq ^ (-1 / 2 : ℝ)
  -- the scales `D ≥ 1`, `0 < ℓ ≤ 1` and `ℓ * D ^ 7 ≤ 1`
  have hD : 1 ≤ D := one_le_pow₀ hμ
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have haD : 1 ≤ D ^ a := one_le_pow₀ hD
  have hℓ : 0 < ℓ := inv_pos.mpr (pow_pos hDpos _)
  have hℓone : ℓ ≤ 1 := inv_le_one_of_one_le₀ haD
  have hScale : ℓ * D ^ (7 : ℕ) ≤ 1 := by
    calc
      _ ≤ ℓ * D ^ a := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD ha) hℓ.le
      _ = _ := inv_mul_cancel₀ (pow_pos hDpos _).ne'
  have hLabel : ℓ⁻¹ = D ^ a := inv_inv _
  have hμD : P.frequency n ≤ D := by
    simpa only [pow_one] using pow_le_pow_right₀ hμ (show (1 : ℕ) ≤ 9 by decide)
  let hX := d.deformationOn.flow
  have hPer (t : ℝ) (_ : t ∈ Time(T)) : SpatiallyPeriodic (s.velocity t) := s.periodic_velocity t
  have hSB (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) :
      ‖fderiv ℝ (s.flow 0 t) x‖ ≤ D ∧ ‖fderiv ℝ (s.flow t 0) x‖ ≤ D :=
    ⟨((d.deformationOn.bounds t ht).2.1 x).2.trans hμD,
      ((d.deformationOn.bounds t ht).2.2 x).2.trans hμD⟩
  have hF (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) : ‖fderiv ℝ (s.flow 0 t) x‖ ≤ D := (hSB t ht x).1
  have hG (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) : ‖G(s,t) x‖ ≤ D := (hSB t ht (s.flow 0 t x)).2
  -- the bounds of Proposition 5.1 for the flow of the stage
  have hJets := hParent hT hT₁ hD hX d.smooth_velocity hPer hF hG
    (fun m j hj hjm t ht x => hVelocity s hμ m j hj hjm t (d.subset ht) x) k hfreq ht₀ hCenter
  have hGval (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) :
      d.geometry.inverse.val.val.val (t,x,0) = G(s,t) x :=
    d.geometry.inverse_value (t,x,0) ⟨ht, mem_univ _⟩
  have hκval (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) :
      d.geometry.covector.val.val.val (t,x,0) = labelWaveVector s.flow 0 x k t :=
    d.geometry.covector_value (t,x,0) ⟨ht, mem_univ _⟩
  have hGjet (m : ℕ) (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) :
      ‖iteratedFDeriv ℝ m (G(s,t)) x‖ ≤ C m * D ^ (7 * m + 1) := (hJets m t ht x).2.1
  have hcarrier : ‖k‖ ≤ D * freq := (div_le_iff₀ hfreq).mp
    (hX.norm_normalizedLabelWaveVector_bounds hT (d.smooth_velocity.of_le (by simp)) hPer
      ht₀ ht₀ 0 k hD hfreq hCenter (hF t₀ ht₀ 0) (hG t₀ ht₀ 0) (hF t₀ ht₀ 0) (hG t₀ ht₀ 0)).1
  -- the fields of the record; first the smoothness of the two flow maps and of `G`
  refine ⟨hℓ, hℓone, hScale, hLabel, Real.rpow_pos_of_pos hfreq _, hcarrier, hSB, ?_, ?_, ?_,
    ?_, hGjet, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact contDiff_spatialSlice (hX.contDiffOn_forwardLabelFlow hT d.smooth_velocity hPer) ht
  · intro t ht
    exact contDiff_spatialSlice (f := fun r => s.flow r 0)
      (hX.contDiffOn_inverseLabelFlow hT d.smooth_velocity hPer) ht
  · intro t ht
    exact contDiff_spatialSlice (f := fun r => G(s,r))
      (hX.contDiffOn_inverseLabelDerivative hT d.smooth_velocity hPer) ht
  -- `G` at the label of `x` is the derivative of the inverse flow map at `x`
  · intro t ht x
    exact (hGval t ht (s.flow t 0 x)).symm.trans
      ((d.geometry.inverseGraph_values hX d.smooth_velocity hPer).2 t ht x 0).1
  -- the first derivative of `G`
  · intro t ht x
    simpa only [norm_iteratedFDeriv_one, Nat.reduceMul, Nat.reduceAdd] using hGjet 1 t ht x
  -- the weighted derivatives of `G`: each factor `ℓ` pays for seven powers of `D`
  · intro m t ht
    have hConst : 0 ≤ stageCoframeOrderConstant C m := by
      unfold stageCoframeOrderConstant
      exact add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => hC j)
    refine scaledCoframe_jet_bound hℓ.le hD hConst hScale ?_
    intro j hj x
    have hCj : C j ≤ stageCoframeOrderConstant C m := by
      unfold stageCoframeOrderConstant
      have hsum : C j ≤ ∑ i ∈ Finset.range (m + 1), C i :=
        Finset.single_le_sum (fun i _ => hC i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      exact hsum.trans (le_add_of_nonneg_left zero_le_one)
    exact (hGjet j t ht x).trans (mul_le_mul_of_nonneg_right hCj (pow_nonneg hD₀ _))
  -- the norm of a row of `G` divided by `ℓ`
  · intro m i
    refine (HierarchyTwistedProfile.unweightedSeminorm_scaledCoframeRowProfile_le_of_parent_power_bound
      (n := m) (h := h) (D := D) (L := 1) (q := 7) (p := 1) (C := C) hT d.geometry.inverse
      d.geometry.mean.inverse_independent hℓ.le hD₀ zero_le_one hScale (fun j _ => hC j) ?_ i).trans_eq ?_
    · intro t ht j _ x
      simpa only [hGval t ht, mul_one] using hGjet j t ht x
    · rw [hLabel, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hD₀ _), mul_one, pow_one,
        stageCoefficientOrderConstant, pow_succ]
      ring
  -- the norm of the form `Z ↦ (Z·κ)/h`
  · intro m
    refine HierarchyTwistedProfile.unweightedSeminorm_scaledPhaseCoefficient_le_of_normalizedJets
      hT d.geometry.covector d.geometry.oscillation.covector_independent hℓ.le hD₀ hScale hfreq rfl
      m C (fun j _ => hC j) ?_
    intro j _ t ht x
    simpa only [hκval t ht] using (hJets j t ht x).2.2.2.2.1


/-- The slow and fast advection terms are covered by one fixed-order cost: `6` times the
square of the product constant `hierarchyQuadraticConstant (Fin 4) m` times
`stageCoefficientOrderConstant C m`. The factor `6` is `2 * 3`, for the three label rows of the
slow advection; the fast advection needs the factor `2` only. `StageCoefficientCaps.sourceCaps`
compares both advection costs with it, and the cost tables of the induction contain it. -/
def stageSourceCoefficientCost (C : ℕ → ℝ) (m : ℕ) : ℝ :=
  6 * hierarchyQuadraticConstant (Fin 4) m ^ 2 * stageCoefficientOrderConstant C m

/-- The cost `stageSourceCoefficientCost C m` is nonnegative when every `C j` is. -/
theorem stageSourceCoefficientCost_nonneg (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j) (m : ℕ) :
    0 ≤ stageSourceCoefficientCost C m :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (stageCoefficientOrderConstant_nonneg C hC m)

/-- Promote the raw coframe and phase norms to the common recurrence budget.
The parent exponent is independent of the order and frequency. In detail: let a stage satisfy
`StageCoefficientCaps` with `D ≥ 1`, `freq ≥ 0`, `a ≥ 7` and `C j ≥ 0`, let `b ≥ a + 1`, and let
`K` be at least `stageSourceCoefficientCost C m`. Then the coefficient cost of the slow
advection at order `m`, which is twice the sum over the three rows of the bound `rowCap` times
the square of the product constant, is at most `K * D ^ b`; and the cost of the fast advection,
twice that square times the norm of the form `Z ↦ (Z·κ)/h`, is at most
`K * D ^ b * freq ^ (3/2)`. These are the two coefficient hypotheses of the recurrence between
the levels of the expansion, with one exponent `b` and one constant `K` for both; the bounds
for the profiles of a step in `Euler.Torus.Induction.ProfileBounds` use them. The proof is the
arithmetic of the constants together with `fastCap`. -/
theorem StageCoefficientCaps.sourceCaps {d : s.OnSlab hT k} {a b : ℕ} {D ℓ h freq K : ℝ}
    {C : ℕ → ℝ} (cap : StageCoefficientCaps d a D ℓ h freq C)
    (hD : 1 ≤ D) (hfreq : 0 ≤ freq) (ha : 7 ≤ a) (hb : a + 1 ≤ b)
    (hC : ∀ j, 0 ≤ C j) (m : ℕ) (hK : stageSourceCoefficientCost C m ≤ K) :
    2 * (3 * hierarchyQuadraticConstant (Fin 4) m ^ 2 *
      (stageCoefficientOrderConstant C m * D ^ (a + 1))) ≤ K * D ^ b ∧
    (2 * hierarchyQuadraticConstant (Fin 4) m ^ 2) *
      HierarchyTwistedProfile.unweightedSeminorm False ℓ h m hT
        (HierarchyTwistedProfile.scaledPhaseCoefficientProfile h d.geometry.covector) ≤
      K * D ^ b * freq ^ (3 / 2 : ℝ) := by
  let Q := hierarchyQuadraticConstant (Fin 4) m
  let J := stageCoefficientOrderConstant C m
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hJ : 0 ≤ J := stageCoefficientOrderConstant_nonneg C hC m
  have hK₀ : 0 ≤ K := (stageSourceCoefficientCost_nonneg C hC m).trans hK
  have hK' : 2 * Q ^ 2 * J ≤ K :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 6) (sq_nonneg Q)) hJ).trans hK
  constructor
  · calc
      _ = stageSourceCoefficientCost C m * D ^ (a + 1) := by unfold stageSourceCoefficientCost; ring
      _ ≤ _ := mul_le_mul hK (pow_le_pow_right₀ hD hb) (pow_nonneg hD₀ _) hK₀
  · calc
      _ ≤ (2 * Q ^ 2) * (J * D ^ (2 : ℕ) * freq ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (cap.fastCap m) (mul_nonneg zero_le_two (sq_nonneg Q))
      _ = (2 * Q ^ 2 * J) * D ^ (2 : ℕ) * freq ^ (3 / 2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hK' (pow_le_pow_right₀ hD (by omega)) (pow_nonneg hD₀ _) hK₀)
        (Real.rpow_nonneg hfreq _)

/-- The cutoff tail needs only the first unscaled inverse-coframe jet. -/
theorem StageCoefficientCaps.cutoffTailCoframeBudget {d : s.OnSlab hT k} {a : ℕ}
    {D ℓ h freq : ℝ} {C : ℕ → ℝ} (_cap : StageCoefficientCaps d a D ℓ h freq C)
    (hD : 1 ≤ D) (hC : 0 ≤ C 1) :
    max D (D * D + C 1 * D ^ (8 : ℕ)) ≤ (1 + C 1) * D ^ (8 : ℕ) := by
  have hD₂ : D ^ (2 : ℕ) ≤ D ^ (8 : ℕ) := pow_le_pow_right₀ hD (by decide)
  have hD₁ : D ≤ D ^ (8 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hD (show (1 : ℕ) ≤ 8 by decide)
  refine max_le ?_ ?_
  · exact hD₁.trans (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hD) _) (le_add_of_nonneg_right hC))
  · rw [add_mul, one_mul, ← pow_two]
    exact add_le_add hD₂ le_rfl


set_option maxHeartbeats 1500000 in
/-- The normalized linear-relay coefficient budget follows from the same
actual stage, on any closed or open portion of the parent slab. In detail: there is one sequence
of constants `L m ≥ 0` such that, for every set of parameters, every stage `s` with frequency
`μ ≥ 1`, every slab `[0, T]` with `T ≤ 1` on which `s` has slab data, every wave vector `k` whose
transported vector at the origin has length `freq > 0` at one time of the slab, every exponent
`a ≥ 16`, every set `S` of times of the slab and every order `m`, the coefficients of the linear
relay satisfy `WaveRelayCoefficientBudget` with `ℓ = D ^ (-a)`, `h = freq ^ (-1/2)`, `D = μ ^ 9`
and the bound `2 * L m * D ^ (15 + a)`. The coefficients are built from the inverse deformation,
the strain and the wave vector divided by `freq`. This is the coefficient input of the bound of
Lemma 5.5 of the paper for the divergence correction and the linear term that it leaves, at
every step of the induction. The proof applies `exists_transportedWaveRelayCoefficientBudget` to
the flow of the stage and absorbs the factor `1 + ℓ⁻¹` into the power of `D`. -/
theorem exists_stageRelayCoefficientBudgets :
    ∃ L : ℕ → ℝ, (∀ m, 0 ≤ L m) ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {activation T : ℝ}
        {s : InductiveEulerStage P n activation} {hT : 0 < T} {k : Vec3}
        (d : s.OnSlab hT k), T ≤ 1 → 1 ≤ P.frequency n →
        ∀ {freq t₀ : ℝ}, 0 < freq → t₀ ∈ Time(T) → ‖labelWaveVector s.flow 0 0 k t₀‖ = freq →
        ∀ (a : ℕ), 16 ≤ a → ∀ {S : Set ℝ}, S ⊆ Time(T) → ∀ m,
        HierarchyTwistedProfile.WaveRelayCoefficientBudget ((D(P,n) ^ a)⁻¹) (freq ^ (-1 / 2 : ℝ))
          m (2 * L m * D(P,n) ^ (15 + a))
          (fun (t : S) x => d.geometry.inverse.val.val.val (t,x,0))
          (fun (t : S) x => d.geometry.strain.val.val.val (t,x,0))
          (fun (t : S) x => freq⁻¹ • d.geometry.covector.val.val.val (t,x,0)) := by
  obtain ⟨R, hR, hVelocity⟩ := exists_velocity_jet_bounds
  obtain ⟨L, hL, hRelay⟩ := HierarchyTwistedProfile.exists_transportedWaveRelayCoefficientBudget R hR
  refine ⟨L, hL, ?_⟩
  intro P n activation T s hT k d hT₁ hμ freq t₀ hfreq ht₀ hCenter a ha S hS m
  let D := D(P,n)
  let ℓ := (D ^ a)⁻¹
  let h := freq ^ (-1 / 2 : ℝ)
  have hD : 1 ≤ D := one_le_pow₀ hμ
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hℓ : 0 ≤ ℓ := inv_nonneg.mpr (pow_nonneg hDpos.le _)
  have hScale : ℓ * D ^ (16 : ℕ) ≤ 1 := by
    calc
      _ ≤ ℓ * D ^ a := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD ha) hℓ
      _ = _ := inv_mul_cancel₀ (pow_pos hDpos _).ne'
  have hμD : P.frequency n ≤ D := by
    simpa only [pow_one] using pow_le_pow_right₀ hμ (show (1 : ℕ) ≤ 9 by decide)
  have hF (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) : ‖fderiv ℝ (s.flow 0 t) x‖ ≤ D :=
    ((d.deformationOn.bounds t ht).2.1 x).2.trans hμD
  have hG (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) : ‖G(s,t) x‖ ≤ D :=
    ((d.deformationOn.bounds t ht).2.2 (s.flow 0 t x)).2.trans hμD
  have hInv : ‖ℓ⁻¹‖ ≤ D ^ a := by
    rw [show ℓ⁻¹ = D ^ a from inv_inv _, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hDpos.le _)]
  exact HierarchyTwistedProfile.WaveRelayCoefficientBudget.absorb_inverse_width hD (hL m) hInv
    (hRelay hT hT₁ hD d.deformationOn.flow d.smooth_velocity (fun t _ => s.periodic_velocity t) hF hG
      (fun j i hi hj t ht x => hVelocity s hμ j i hi hj t (d.subset ht) x)
      hfreq ht₀ hCenter d.geometry.inverse d.geometry.strain d.geometry.covector
      (fun t ht x => d.geometry.inverse_value (t,x,0) ⟨ht, mem_univ _⟩)
      (fun t ht x => d.geometry.strain_value (t,x,0) ⟨ht, mem_univ _⟩)
      (fun t ht x => d.geometry.covector_value (t,x,0) ⟨ht, mem_univ _⟩) hS (h := h) hℓ hScale m)

end

end TorusEuler.InductiveEulerStage
