/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Design.Statement.Protocol.Protocol
import AffineCore.Framework.ODE.Flow
import AffineCore.Framework.ODE.FieldData
public import AffineCore.Skeleton.Framework.Regularity
public import AffineCore.Skeleton.Framework.StageAux.Stage1GrowthSet
import AffineCore.Skeleton.Framework.StageAux.Stage1Controls
import AffineCore.Skeleton.Framework.StageAux.Stage1Explicit
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The growth run of the first stage exists

The explicit curve `growthCurve`, the arc state with `Theta = seed e^{γ (t - a)}` on the growing
mode `Omega = u0 Theta`, solves the growth field of the first stage inside the admissible states
when `γ = sqrt A0 sin s` and `u0 = N / sqrt A0` (`solvesOn_growthCurve`). Under `ExistsData` it
starts at the planted state, so the growth flow exists on every interval (`solvable_growth`) and the
virtual growth run, the runs with any kick up to `t1` and the trajectory are this curve.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1GrowthExists

open Protocol Protocol.StageSetup Stage1GrowthSet

/-- The explicit growth curve: the arc state with `Theta = seed e^{γ (t - a)}` and slope `u0`. -/
@[expose] def growthCurve (u0 seed γ a : ℝ) (t : ℝ) : StageState 1 :=
  arcState u0 (seed * Real.exp (γ * (t - a)))

/-- The growth curve starts at the arc state with `Theta = seed`. -/
private theorem growthCurve_self (u0 seed γ a : ℝ) :
    growthCurve u0 seed γ a a = arcState u0 seed := by
  simp [growthCurve]

/-- `seed e^{γ (t - a)}` has derivative `γ seed e^{γ (t - a)}`. -/
private theorem hasDerivAt_amp (seed γ a t : ℝ) :
    HasDerivAt (fun s ↦ seed * Real.exp (γ * (s - a)))
      (γ * (seed * Real.exp (γ * (t - a)))) t := by cas

/-- A one-layer state is determined by its angle, flow map and two amplitudes. -/
private theorem eq_mk_of_components {x : StageState 1} {ψ θ ω : ℝ} {M : Mat2} (hψ : x.psi = ψ)
    (hM : x.M 0 = M) (hΘ : x.Theta 0 = θ) (hΩ : x.Omega 0 = ω) :
    x = StageState.mk ψ (fun _ ↦ Layer.mk M θ ω) := by
  refine Prod.ext hψ (funext fun i ↦ ?_)
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  exact Prod.ext hM (Prod.ext hΘ hΩ)

/-- The derivative of the growth curve: zero angle and flow map rates, amplitudes growing at rate
`γ`. -/
private theorem hasDerivAt_growthCurve (u0 seed γ a t : ℝ) :
    HasDerivAt (growthCurve u0 seed γ a)
      (StageState.mk 0 (fun _ ↦ Layer.mk 0 (γ * (seed * Real.exp (γ * (t - a))))
        (u0 * (γ * (seed * Real.exp (γ * (t - a))))))) t := by
  have hθ := hasDerivAt_amp seed γ a t
  unfold growthCurve arcState StageState.mk Layer.mk
  refine (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_pi.2 fun _ ↦ ?_)
  exact (hasDerivAt_const t (ContinuousLinearMap.id ℝ R2)).prodMk (hθ.prodMk (hθ.const_mul u0))

/-- The growth field at an arc state: no motion of angle and flow map,
`Theta' = (A0 sin s / N) u0 θ` and `Omega' = N sin s θ`. -/
private theorem growthField_arcState (pr : SteerProfiles) {P : Planting 1} {s : ℝ}
    (hp : P.p 0 = Mat2.unitAt s) (t u0 θ : ℝ) :
    StageField.growthField pr P t (arcState u0 θ) =
      StageState.mk 0 (fun _ ↦ Layer.mk 0 (P.A0 * Real.sin s / P.Nlay 0 * (u0 * θ))
        (P.Nlay 0 * Real.sin s * θ)) := by
  obtain ⟨hψ, hM⟩ := Stage1Controls.growthField_psi_M pr P t (arcState u0 θ)
  obtain ⟨hΘ, hΩ⟩ := Stage1Controls.growthField_Theta_Omega pr P t (arcState u0 θ)
  refine eq_mk_of_components hψ hM ?_ ?_
  · rw [hΘ, Stage1Controls.acoef_eq t hp (psi_arcState u0 θ) (M_arcState u0 θ 0), Omega_arcState]
  · rw [hΩ, Stage1Controls.bcoef_eq hp (M_arcState u0 θ 0), Theta_arcState]

/-- With `γ = sqrt A0 sin s` and `u0 = N / sqrt A0`, the growth curve has the growth field as
derivative. -/
private theorem hasDerivAt_growthCurve_field (pr : SteerProfiles) {P : Planting 1} {s γ u0 : ℝ}
    (hp : P.p 0 = Mat2.unitAt s) (hA : 0 < P.A0) (hN : P.Nlay 0 ≠ 0)
    (hγ : Real.sqrt P.A0 * Real.sin s = γ) (hu : P.Nlay 0 / Real.sqrt P.A0 = u0)
    (seed a t : ℝ) :
    HasDerivAt (growthCurve u0 seed γ a)
      (StageField.growthField pr P t (growthCurve u0 seed γ a t)) t := by
  refine (hasDerivAt_growthCurve u0 seed γ a t).congr_deriv ?_
  unfold growthCurve
  rw [growthField_arcState pr hp]
  obtain ⟨h1, h2⟩ := Stage1Explicit.slope_identities (s := s) hA hN
  rw [hu] at h1 h2
  rw [hγ] at h2
  have hb : P.Nlay 0 * Real.sin s = u0 * γ := by grind
  congr 1
  funext i
  rw [hb, h2]
  congr 1 <;> ring

/-- With thresholds `detLo < 1`, `lenLo < 1` and `z2Lo < cos s`, every arc state is admissible. -/
private theorem arcState_mem_Uopen {th : StageField.Thresholds} {P : Planting 1} {s : ℝ}
    (hp : P.p 0 = Mat2.unitAt s) (hdet : th.detLo < 1) (hlen : th.lenLo < 1)
    (hz2 : th.z2Lo < Real.cos s) (u0 θ : ℝ) : arcState u0 θ ∈ StageField.Uopen th P :=
  arc_subset_Uopen hp hdet hlen hz2 u0 θ 0 0 (arcState_mem_arc ⟨by simp, le_rfl⟩)

/-- Under these conditions the growth curve solves the growth field in the admissible states on
every interval. -/
private theorem solvesOn_growthCurve (pr : SteerProfiles) {th : StageField.Thresholds}
    {P : Planting 1} {s γ u0 : ℝ} (hp : P.p 0 = Mat2.unitAt s) (hA : 0 < P.A0) (hN : P.Nlay 0 ≠ 0)
    (hγ : Real.sqrt P.A0 * Real.sin s = γ) (hu : P.Nlay 0 / Real.sqrt P.A0 = u0)
    (hdet : th.detLo < 1) (hlen : th.lenLo < 1) (hz2 : th.z2Lo < Real.cos s) (seed a b : ℝ) :
    ODE.SolvesOn (StageField.growthField pr P) (StageField.Uopen th P) a b
      (growthCurve u0 seed γ a) where
  cont := ((continuous_arcState u0).comp (by fun_prop)).continuousOn
  derivAt := fun t _ ↦ hasDerivAt_growthCurve_field pr hp hA hN hγ hu seed a t
  mem := fun t _ ↦ arcState_mem_Uopen hp hdet hlen hz2 u0 _

/-- The data that make the explicit growth curve the growth run of the first stage: the planting
direction `unitAt s`, `A0 > 0`, `N ≠ 0`, the rate `γ` and slope `u0`, the planted arc state and the
thresholds. -/
structure ExistsData (th : StageField.Thresholds) (S : StageSetup 0) (s γ u0 : ℝ) : Prop where

  /-- The planting direction is `unitAt s`. -/
  p_eq : S.P.p 0 = Mat2.unitAt s

  /-- `A0 > 0`. -/
  A0_pos : 0 < S.P.A0

  /-- The frequency is nonzero. -/
  N_ne : S.P.Nlay 0 ≠ 0

  /-- `γ = sqrt A0 sin s`. -/
  gam_eq : Real.sqrt S.P.A0 * Real.sin s = γ

  /-- `u0 = N / sqrt A0`. -/
  u0_eq : S.P.Nlay 0 / Real.sqrt S.P.A0 = u0

  /-- The planted state is the arc state with `Theta = seed`. -/
  x0_eq : S.x0 = arcState u0 S.inp.seed

  /-- `detLo < 1`. -/
  detLo_lt : th.detLo < 1

  /-- `lenLo < 1`. -/
  lenLo_lt : th.lenLo < 1

  /-- `z2Lo < cos s`. -/
  z2Lo_lt : th.z2Lo < Real.cos s

/-- Under `ExistsData`, the growth curve from the planted state solves the growth field up to any
`b`. -/
private theorem solvesOn_from_x0 (pr : SteerProfiles) {th : StageField.Thresholds}
    {S : StageSetup 0} {s γ u0 : ℝ} (h : ExistsData th S s γ u0) (b : ℝ) :
    ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin b
      (growthCurve u0 S.inp.seed γ S.tin) :=
  solvesOn_growthCurve pr h.p_eq h.A0_pos h.N_ne h.gam_eq h.u0_eq h.detLo_lt h.lenLo_lt
    h.z2Lo_lt _ _ _

/-- Under `ExistsData`, the growth flow from the planted state exists up to every `T ≥ tin`. -/
private theorem solvable_growth (pr : SteerProfiles) {th : StageField.Thresholds} {S : StageSetup 0}
    {s γ u0 : ℝ} (h : ExistsData th S s γ u0) {T : ℝ} (hT : S.tin ≤ T) :
    ODE.Solvable (StageField.growthField pr S.P) (S.U th) S.tin S.x0 T :=
  ⟨hT, _, solvesOn_from_x0 pr h T, (growthCurve_self _ _ _ _).trans h.x0_eq.symm⟩

/-- Under `ExistsData` and regular inputs, the virtual growth run is the growth curve. -/
theorem virtualGrowth_eq {pr : SteerProfiles} {th : StageField.Thresholds} {S : StageSetup 0}
    {s γ u0 : ℝ} (h : ExistsData th S s γ u0) (H : RegularInputs pr th S) {T : ℝ} :
    ∀ t ∈ Icc S.tin T, S.virtualGrowth pr th t = growthCurve u0 S.inp.seed γ S.tin t :=
  ODE.flow_eqOn (RunGlue.uniqueSolutions_growthField H S.tin T) (solvesOn_from_x0 pr h T)
    ((growthCurve_self _ _ _ _).trans h.x0_eq.symm)

/-- Under `ExistsData` and regular inputs, the virtual growth run solves the growth field up to
`T`. -/
theorem virtualGrowth_solvesOn {pr : SteerProfiles} {th : StageField.Thresholds} {S : StageSetup 0}
    {s γ u0 : ℝ} (h : ExistsData th S s γ u0) (H : RegularInputs pr th S) {T : ℝ} (hT : S.tin ≤ T) :
    ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin T (S.virtualGrowth pr th) :=
  ODE.flow_solvesOn (RunGlue.uniqueSolutions_growthField H S.tin T) (solvable_growth pr h hT)

/-- Under `ExistsData` and regular inputs, the growth curve solves the stage field at every kick up
to `t1`. -/
private theorem solvesOn_fieldAt {pr : SteerProfiles} {th : StageField.Thresholds}
    {S : StageSetup 0}
    {s γ u0 : ℝ} (h : ExistsData th S s γ u0) (H : RegularInputs pr th S) (l : ℝ) :
    ODE.SolvesOn (S.fieldAt pr th l) (S.U th) S.tin (S.t1 pr th)
      (growthCurve u0 S.inp.seed γ S.tin) := by
  refine (solvesOn_from_x0 pr h (S.t1 pr th)).congr_field (fun t ht ↦ ?_)
  rw [agree_free_of H l t _ ht.2.le, Stage1Controls.preField_eq_growthField]

/-- Under `ExistsData` and regular inputs, every run with a kick equals the growth curve up to
`t1`. -/
private theorem family_eq {pr : SteerProfiles} {th : StageField.Thresholds} {S : StageSetup 0}
    {s γ u0 : ℝ} (h : ExistsData th S s γ u0) (H : RegularInputs pr th S) (l : ℝ) :
    ∀ t ∈ Icc S.tin (S.t1 pr th), S.family pr th l t = growthCurve u0 S.inp.seed γ S.tin t :=
  ODE.flow_eqOn (RunGlue.uniqueSolutions_fieldAt H l S.tin (S.t1 pr th)) (solvesOn_fieldAt h H l)
    ((growthCurve_self _ _ _ _).trans h.x0_eq.symm)

/-- Under `ExistsData` and regular inputs, the trajectory equals the growth curve up to `t1`. -/
theorem traj_eq {pr : SteerProfiles} {th : StageField.Thresholds} {S : StageSetup 0}
    {s γ u0 : ℝ} (h : ExistsData th S s γ u0) (H : RegularInputs pr th S) :
    ∀ t ∈ Icc S.tin (S.t1 pr th), S.traj pr th t = growthCurve u0 S.inp.seed γ S.tin t :=
  family_eq h H (S.lam pr th)

end Stage1GrowthExists
end StageAux
end Skeleton
end AffineCore
