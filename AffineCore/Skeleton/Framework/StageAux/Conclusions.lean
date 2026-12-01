/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageSchema
import AffineCore.Framework.ODE.Hitting
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
import Mathlib.Topology.Sheaves.Init

/-!
# Reading off the stage conclusions

Consequences of `StageConclusions` used throughout: the stage times are ordered, the kick lies in
`[0, lamMax]`, every family trajectory is recovered on the growth window and hits the target first
at `ta`, and the selected trajectory `traj` solves the field at `lam`, agrees with the growth and
pre-steer flows before `ta` and `t1`, and lands with zero top vorticity at `tb`.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux

open Protocol Protocol.StageSetup

/-- From the stage conclusions, `tin ≤ thor`. -/
theorem concl_tin_le_thor {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (C : StageConclusions pr th S D) : S.tin ≤ S.thor := by
  obtain ⟨_, ⟨t, ht, _⟩, _, _⟩ := C.noDefault
  exact ht.1.trans ht.2

/-- From the stage conclusions, `ta ∈ [tin, thor]`. -/
theorem concl_ta_mem_Icc {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (C : StageConclusions pr th S D) : S.ta pr th ∈ Icc S.tin S.thor :=
  ODE.hitTime_mem (concl_tin_le_thor C)

/-- From the stage conclusions, `tin < ta`. -/
theorem tin_lt_ta {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m}
    (C : StageConclusions pr th S D) : S.tin < S.ta pr th :=
  C.ta_mem.1

/-- From the stage conclusions, `ta ≤ thor`. -/
theorem ta_le_thor {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m}
    (C : StageConclusions pr th S D) : S.ta pr th ≤ S.thor :=
  (concl_ta_mem_Icc C).2

/-- From the stage conclusions, the selected kick lies in `[0, lamMax]`. -/
theorem lam_mem_Icc {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m}
    (C : StageConclusions pr th S D) : S.lam pr th ∈ Icc 0 S.inp.lamMax :=
  ⟨C.lam_mem.1.le, C.lam_mem.2⟩

/-- `ta ≤ t1` when the blend length is nonnegative. -/
theorem ta_le_t1_of_nonneg (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ}
    (S : StageSetup m)
    (h : 0 ≤ S.inp.blendLen / S.inp.Gam) : S.ta pr th ≤ S.t1 pr th := by
  change S.ta pr th ≤ S.ta pr th + S.inp.blendLen / S.inp.Gam
  linarith

/-- `t1 ≤ tb` when the steer length is nonnegative. -/
theorem t1_le_tb_of_nonneg (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ}
    (S : StageSetup m)
    (h : 0 ≤ S.inp.steerLen / S.inp.Gam) : S.t1 pr th ≤ S.tb pr th := by
  change S.t1 pr th ≤ S.t1 pr th + S.inp.steerLen / S.inp.Gam
  linarith

/-- From the stage conclusions, every family trajectory with a kick in `[0, lamMax]` lies in the
recovered growth bands on `[tin, ta]`. -/
private theorem family_recovered_G {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m}
    {D : StageRunData m} (C : StageConclusions pr th S D) {l : ℝ} (hl : l ∈ Icc 0 S.inp.lamMax) :
    ∀ t ∈ Icc S.tin (S.ta pr th), D.G.Recovered (S.family pr th l t) := by
  intro t ht
  rw [C.family_eq_growth l hl ht]
  exact C.growth_recovered t ⟨ht.1, ht.2.trans (ta_le_thor C)⟩

/-- From the stage conclusions, every family trajectory has amplitude equal to the target at
`ta`. -/
private theorem family_hit {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m}
    {D : StageRunData m} (C : StageConclusions pr th S D) {l : ℝ} (hl : l ∈ Icc 0 S.inp.lamMax) :
    Readings.Pamp (S.family pr th l (S.ta pr th)) (Fin.last m) = S.inp.target := by
  rw [C.family_eq_growth l hl ⟨(tin_lt_ta C).le, le_rfl⟩]
  exact C.hit

/-- From the stage conclusions, every family trajectory stays below the target before `ta`. -/
private theorem family_before_hit {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m}
    {D : StageRunData m} (C : StageConclusions pr th S D) {l : ℝ} (hl : l ∈ Icc 0 S.inp.lamMax) :
    ∀ t ∈ Ico S.tin (S.ta pr th), Readings.Pamp (S.family pr th l t) (Fin.last m) <
      S.inp.target := by
  intro t ht
  rw [C.family_eq_growth l hl ⟨ht.1, ht.2.le⟩]
  exact C.before_hit t ht

/-- From the stage conclusions, the stage trajectory is the family trajectory at the selected
kick. -/
theorem traj_eq_family {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m} (C : StageConclusions pr th S D) (t : ℝ) :
    S.traj pr th t = S.family pr th (S.lam pr th) t := by
  rw [C.traj_eq]

/-- From the stage conclusions, the stage trajectory solves the field at the selected kick on
`[tin, tb]`. -/
theorem traj_solves {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m} (C : StageConclusions pr th S D) :
    ODE.SolvesOn (S.fieldAt pr th (S.lam pr th)) (S.U th) S.tin (S.tb pr th) (S.traj pr th) := by
  rw [C.traj_eq]
  exact C.family_solves _ (lam_mem_Icc C)

/-- From the stage conclusions, the stage trajectory is continuous on `[tin, tb]`. -/
theorem traj_continuousOn {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m}
    {D : StageRunData m} (C : StageConclusions pr th S D) :
    ContinuousOn (S.traj pr th) (Icc S.tin (S.tb pr th)) :=
  (traj_solves C).cont

/-- From the stage conclusions, the stage trajectory agrees with the growth flow on `[tin, ta]`. -/
theorem traj_eq_growth {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m} (C : StageConclusions pr th S D) :
    EqOn (S.traj pr th) (S.virtualGrowth pr th) (Icc S.tin (S.ta pr th)) := by
  rw [C.traj_eq]
  exact C.family_eq_growth _ (lam_mem_Icc C)

/-- From the stage conclusions, the stage trajectory agrees with the pre-steer flow on
`[tin, t1]`. -/
theorem traj_eq_pre {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m} (C : StageConclusions pr th S D) :
    EqOn (S.traj pr th) (S.preSteer pr th) (Icc S.tin (S.t1 pr th)) := by
  rw [C.traj_eq]
  exact C.family_eq_pre _ (lam_mem_Icc C)

/-- At `ta` the stage trajectory is the growth flow. -/
theorem traj_ta {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m} (C : StageConclusions pr th S D) :
    S.traj pr th (S.ta pr th) = S.virtualGrowth pr th (S.ta pr th) :=
  traj_eq_growth C ⟨(tin_lt_ta C).le, le_rfl⟩

/-- At `t1` the stage trajectory is the pre-steer flow. -/
theorem traj_t1 {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m} (C : StageConclusions pr th S D) (h : S.tin ≤ S.t1 pr th) :
    S.traj pr th (S.t1 pr th) = S.preSteer pr th (S.t1 pr th) :=
  traj_eq_pre C ⟨h, le_rfl⟩

/-- From the stage conclusions, the stage trajectory lies in the recovered growth bands on
`[tin, ta]`. -/
theorem traj_recovered_G {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m}
    {D : StageRunData m} (C : StageConclusions pr th S D) :
    ∀ t ∈ Icc S.tin (S.ta pr th), D.G.Recovered (S.traj pr th t) := by
  rw [C.traj_eq]
  exact family_recovered_G C (lam_mem_Icc C)

/-- From the stage conclusions, the stage trajectory has amplitude equal to the target at `ta`. -/
theorem traj_hit {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m} (C : StageConclusions pr th S D) :
    Readings.Pamp (S.traj pr th (S.ta pr th)) (Fin.last m) = S.inp.target := by
  rw [C.traj_eq]
  exact family_hit C (lam_mem_Icc C)

/-- From the stage conclusions, the stage trajectory stays below the target before `ta`. -/
theorem traj_before_hit {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m} (C : StageConclusions pr th S D) :
    ∀ t ∈ Ico S.tin (S.ta pr th), Readings.Pamp (S.traj pr th t) (Fin.last m) < S.inp.target := by
  rw [C.traj_eq]
  exact family_before_hit C (lam_mem_Icc C)

/-- From the stage conclusions, the top vorticity of the stage trajectory vanishes at `tb`. -/
theorem traj_landing {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m} (C : StageConclusions pr th S D) :
    (S.traj pr th (S.tb pr th)).Omega (Fin.last m) = 0 := by
  rw [C.traj_eq]
  exact C.lam_root

end StageAux
end Skeleton
end AffineCore
