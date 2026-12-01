/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyCentralRemainder.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.GraphReadoutBounds
public import Euler.Torus.Hierarchy.PhysicalApproximation

/-!
# The error of the velocity gradient at the origin

Besides the leading wave, an expansion over a parent adds the rest of the oscillation and the mean
correction. `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.norm_centralRemainder_le`
bounds their gradients at the origin by a constant times a power of `D` times `freq^{-5/12}`, if the
profiles are at most `C₁ D^{e₁} freq^{-23/12}` and `C₂ D^{e₂} freq^{-5/2}` at order one. The other
hypotheses control the radius, the wave vector and the inverse label map in terms of `D ≥ 1` and fix
the width `freq^{-1/2}`. `Euler.Torus.Induction.StageVelocityBounds` and
`Euler.Torus.Paper.ApproximateSolution` use the bound.

## Motivation

How much do the corrections of a step change the velocity gradient at the origin, apart from the
rank-one gradient of the leading wave? The second assertion of Lemma 5.9 of the paper (Section
5.6), equation (5.50), reads `∇V(t, 0) = ∇U(t, 0) + χ̃(t) a(t, 0) ⊗ κ(t, 0) + E_c(t)` with
`|E_c| ≤ λ^{-1/3}`. This module bounds `E_c`, the gradient at the origin of everything that the
expansion adds except the leading wave. The gradient at the origin is what amplifies the next
wave, so the error must be small against the shear of the new wave. This is the estimate behind
clause (T4) of Theorem 7.1, the splitting of the gradient at the origin, from which the growth of
the vorticity at the origin in Theorem 1.1 is derived.

## The idea

The error has two parts: the Eulerian gradient of the oscillatory profile without the leading
wave, `W_osc - V_1 = C_1 + ∑_{p ≥ 2} (V_p + C_p)`, and the Eulerian gradient of the mean
`W̄ = ∑_p B_p`, both read at the inverse label and the transported phase. By Lemma 5.7 one
Eulerian derivative of an oscillatory profile costs a fixed power of `D` times `λ^{3/2}`, and one
derivative of a profile without phase costs a power of `D` only. The first profile is at most
`C D^C λ^{-23/12}` in the weighted norm of order one, which is the size of `V_2`, and the mean is
at most `C D^C λ^{-5/2}`. Since `γ ≤ 1`, both parts are at most `C D^C λ^{-5/12}`.

## Main results

* **family**
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.norm_centralRemainder_le`:
  for every expansion of depth `P ≥ 1` over a parent, every time `t` of `[t₀, T]` and every weight
  `0 < γ ≤ 1`: if the radius, the width and the wave vector satisfy `ℓ⁻¹ ≤ D^a`, `h = freq^{-1/2}`
  and `|k| ≤ D freq`, the Jacobian of the inverse label map at time `t` obeys the scaled bound
  `L D` through order one, `‖W_osc - V_1‖_[1],γ ≤ C₁ D^{e₁} freq^{-23/12}` and
  `‖W̄‖_[1] ≤ C₂ D^{e₂} freq^{-5/2}`, then the gradients at the origin of the two Eulerian fields
  have norms that add up to at most
  `(48 L C₁ D^{max(a,1)+1+e₁} + 24 L C₂ D^{a+1+e₂}) freq^{-5/12}`.

## Relations

The auxiliary identity `oscillationRemainder_eq_centeredGraph` says that the Eulerian field
`oscillationRemainder` is the reading of the profile `W - ⟨W⟩ - V_1`, for every expansion of
depth `P ≥ 1` over a parent. The two readings are bounded by
`TorusEuler.HierarchyTwistedProfile.graphRead_frequency_jetBound_weighted`
(`Euler.Torus.Hierarchy.GraphNorms`) and
`TorusEuler.HierarchyTwistedProfile.graphRead_frequency_jetBound_mean`
(`Euler.Torus.Hierarchy.GraphReadoutBounds`), which are Lemma 5.7 for the norms of Appendix D.
The fields `oscillationRemainder` and `meanCorrection` and the splitting of the oscillation into
the leading wave and the rest come from `Euler.Torus.Hierarchy.PhysicalApproximation`.
`norm_centralRemainder_le` is used in `Euler.Torus.Induction.StageVelocityBounds`, for the stages
of the construction, and in `Euler.Torus.Paper.ApproximateSolution`, for the statement of
Lemma 5.9 (`paperLemma59_pressureCenter`).

## What stays open

The two profile bounds of order one are hypotheses. They are the bounds (5.34), (5.36) and (5.37)
of Theorem 5.6, proved for the selected expansion in the modules on the level bounds. The bound
for the Jacobian of the inverse label map is Proposition 5.1. The result is the bound
`C D^C λ^{-5/12}`; the last step to `λ^{-1/3}`, which uses the smallness condition (5.43), and
the identification of the gradient of the leading wave with `χ̃ a ⊗ κ` are done by the users.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData

noncomputable section

variable {T : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3} {p : Pressure}
  {hT : 0 < T} {d : ParentGeometry hT U X k} {P : ℕ}

local notation "VP" => HierarchyTwistedProfile T k Vec3

/-- The remainder in the central derivative estimate is the exact
oscillatory profile minus the prescribed leading level.

Statement: for an expansion of depth `P ≥ 1` over a parent, the Eulerian field
`oscillationRemainder`, defined as the reading of `C_1 + ∑_{p=2}^P (V_p + C_p)`, equals the
reading of `W - ⟨W⟩ - V_1` at the inverse label and the transported phase. This puts the error of
Lemma 5.9 in the form in which Theorem 5.6 bounds it. The proof uses that `V_1` is the prescribed
leading wave and that the oscillation is the leading wave plus the remainder. -/
theorem oscillationRemainder_eq_centeredGraph (b : PhysicalApproximationData d p P) (hP : 1 ≤ P) :
    b.oscillationRemainder = graphRead (fun t => X t 0)
      (b.profiles.velocity P - b.operators.average (b.profiles.velocity P) - b.profiles.V 1) := by
  have hv : b.profiles.V 1 = b.leading.output.V :=
    (b.solvers.construct_leading P b.leading.completionSwitch b.parentResidual
      b.parentResidual_average b.leading.output).1
  funext t x
  rw [hv]
  change b.oscillationRemainder t x = b.oscillation t x - b.leadingVelocity t x
  have h : b.oscillation t x = b.leadingVelocity t x + b.oscillationRemainder t x :=
    congrFun (congrFun (b.oscillation_eq_leading_add_remainder hP) t) x
  rw [h]
  abel

set_option maxHeartbeats 2100000 in
/-- The actual central derivative of all terms beyond the leading wave
is bounded by the order-one hierarchy norms on the same parent graph.

Statement: let `b` be an expansion of depth `P ≥ 1` over a parent, `t ∈ [t₀, T]`, and `γ`
continuous on `[t₀, T]` with `0 < γ ≤ 1`. Let `ℓ, h > 0`, `D, freq, L ≥ 1`, `ℓ⁻¹ ≤ D^a`,
`h = freq^{-1/2}` and `|k| ≤ D freq`. Let the inverse label map at time `t` be smooth with
Jacobian `B` as a function of the label, `B` smooth with `ℓ^j |D^j B| ≤ L D` for `j ≤ 1`. If
`‖W - ⟨W⟩ - V_1‖_[1],γ ≤ C₁ D^{e₁} freq^{-23/12}` and `‖⟨W⟩‖_[1] ≤ C₂ D^{e₂} freq^{-5/2}`, then
`|∇(oscillationRemainder)(t, 0)| + |∇(meanCorrection)(t, 0)|` is at most
`(48 L C₁ D^{max(a,1)+1+e₁} + 24 L C₂ D^{a+1+e₂}) freq^{-5/12}`.

This is the bound for the error `E_c` in (5.50) of Lemma 5.9, before the powers of `D` are
absorbed. It keeps the rank-one gradient of the new wave dominant at the origin. The proof reads
both profiles on the graph of the inverse label map with the two forms of Lemma 5.7, at order
one, and uses `γ(t) ≤ 1` and `freq^{-5/2} ≤ freq^{-5/12}`. -/
theorem norm_centralRemainder_le (b : PhysicalApproximationData d p P) (hP : 1 ≤ P)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hγle : ∀ t ∈ Icc t₀ T, γ t ≤ 1)
    {ℓ h D freq L C₁ C₂ : ℝ} {a e₁ e₂ : ℕ}
    {t : ℝ} (ht : t ∈ Icc t₀ T) (hℓ : 0 < ℓ) (hh : 0 < h) (hD : 1 ≤ D) (hf : 1 ≤ freq)
    (hL : 1 ≤ L) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLabel : ℓ⁻¹ ≤ D ^ a) (hWidth : h = freq ^ (-1 / 2 : ℝ)) (hCarrier : ‖k‖ ≤ D * freq)
    (hA : ContDiff ℝ ∞ (X t 0)) {B : Vec3 → Vec3 →L[ℝ] Vec3}
    (hB : ∀ x, B (X t 0 x) = fderiv ℝ (X t 0) x) (hBreg : ContDiff ℝ ∞ B)
    (hcoeff : ∀ j ≤ 1, ∀ x, ℓ ^ j * ‖iteratedFDeriv ℝ j B x‖ ≤ L * D)
    (hOsc : amplitudeSeminorm False ℓ h 1 hT ht₀ htT γ hγ hpos
      (b.profiles.velocity P - b.operators.average (b.profiles.velocity P) - b.profiles.V 1) ≤
      C₁ * D ^ e₁ * freq ^ (-23 / 12 : ℝ))
    (hMean : unweightedSeminorm False ℓ h 1 hT (b.operators.average (b.profiles.velocity P)) ≤
      C₂ * D ^ e₂ * freq ^ (-5 / 2 : ℝ)) :
    ‖fderiv ℝ (b.oscillationRemainder t) 0‖ + ‖fderiv ℝ (b.meanCorrection t) 0‖ ≤
      (48 * L * C₁ * D ^ (max a 1 + 1 + e₁) + 24 * L * C₂ * D ^ (a + 1 + e₂)) *
        freq ^ (-5 / 12 : ℝ) := by
  let osc := b.profiles.velocity P - b.operators.average (b.profiles.velocity P) - b.profiles.V 1
  let mean := b.operators.average (b.profiles.velocity P)
  have hphase : HierarchyPeriodicProfile.PhaseIndependent mean.val.val :=
    (average_is_mean hT d.inverse d.strain d.covector (b.profiles.velocity P)).1
  have htime : t ∈ Icc 0 T := ⟨ht₀.trans ht.1,ht.2⟩
  -- Lemma 5.7 at order one: the oscillatory part costs `freq^{3/2}`, the mean a power of `D` only
  have ho := graphRead_frequency_jetBound_weighted (A := fun r => X r 0) (n := 1) (a := a) (p := e₁)
    hT ht₀ htT γ hγ hpos osc
    ht hℓ hh hD hf hL hC₁ hLabel hWidth hCarrier hA hB hBreg hcoeff hOsc
  have hm := graphRead_frequency_jetBound_mean (A := fun r => X r 0) (n := 1) (a := a) (p := e₂) hT mean hphase
    htime hℓ hD (zero_lt_one.trans_le hf) hL hC₂ hLabel hA hB hBreg hcoeff hMean
  -- evaluate the two first derivatives at the origin
  have hosc := ho 1 le_rfl (0 : Vec3)
  have hmean := hm 1 le_rfl (0 : Vec3)
  rw [norm_iteratedFDeriv_one] at hosc hmean
  have hOscGraph : b.oscillationRemainder t = graphRead (fun r => X r 0) osc t :=
    congrFun (b.oscillationRemainder_eq_centeredGraph hP) t
  have hMeanGraph : b.meanCorrection t = graphRead (fun r => X r 0) mean t := rfl
  rw [hOscGraph, hMeanGraph]
  -- the oscillatory part: `γ(t) ≤ 1` and `3/2 - 23/12 = -5/12`
  have hosc' : ‖fderiv ℝ (graphRead (fun r => X r 0) osc t) 0‖ ≤
      48 * L * C₁ * D ^ (max a 1 + 1 + e₁) * freq ^ (-5 / 12 : ℝ) := by
    norm_num only [pow_one, Nat.cast_one, Nat.mul_one] at hosc
    refine hosc.trans ?_
    calc
      _ ≤ 6 * (2 * L) * (4 * C₁) * D ^ (max a 1 + 1 + e₁) *
          (1 * freq ^ (-(5 / 12) : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hγle t ht) (by positivity)) (by positivity)
      _ = _ := by ring_nf
  -- the mean part: `freq^{-5/2} ≤ freq^{-5/12}`
  have hmean' : ‖fderiv ℝ (graphRead (fun r => X r 0) mean t) 0‖ ≤
      24 * L * C₂ * D ^ (a + 1 + e₂) * freq ^ (-5 / 12 : ℝ) := by
    norm_num only [pow_one, Nat.mul_one] at hmean
    have hfreq : freq ^ (-(5 / 2) : ℝ) ≤ freq ^ (-5 / 12 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hf (by norm_num)
    refine hmean.trans ?_
    calc
      _ ≤ (6 * L) * (4 * C₂) * D ^ (a + 1 + e₂) * freq ^ (-5 / 12 : ℝ) :=
        mul_le_mul_of_nonneg_left hfreq (by positivity)
      _ = _ := by ring
  exact (add_le_add hosc' hmean').trans_eq (by ring)

end

end TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData
