/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Stage1Arcsin
import AffineCore.Skeleton.Framework.StageAux.Stage1Explicit
import AffineCore.Skeleton.Framework.StageAux.Stage1SteerFrame

public import AffineCore.Skeleton.Framework.StageAux.Stage1SteerBridge
public import AffineCore.Skeleton.Framework.StageAux.Stage1SteerSet
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Recovering the steer box of the first stage

`SteerRun` collects what a first-stage steer run satisfies: it solves the stage field from the state
at `t1`, the flow map is `rot psi`, the planted direction is `unitAt s`, the profiles have their
facts and the kick is in `[0, lamMax]`. Along such a run the covector follows `Zsteer`, `psi` stays
in `[0, psiPlus]` (`psi_window`), the first clock unit is a `SteerFirst` system (`first_record`),
and the kick is a dip system (`dip_record`) whose normalised slope stays bounded (`dip_absw_le`).
Hence the run stays in the steer box `Stage1SteerSet.box` (`recover_box`).
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1SteerRecover

open Skeleton.StageAux

/-- A steer run of the first stage from `t1` to `c` with its hypotheses. -/
structure SteerRun (pr : SteerProfiles) (P : Planting 1) (cl : StageClock) (F : StageFrozen)
    (U : Set (StageState 1)) (x : ℝ → StageState 1) (s Γ lamMax H2 t1 c : ℝ) : Prop where
  /-- The first planted direction is the unit vector at angle s. -/
  hp : P.p 0 = Mat2.unitAt s
  /-- The curve x solves the frozen steer field in U from time t₁ to c. -/
  sol : ODE.SolvesOn (StageField.field pr P cl F) U t1 c x
  /-- The initial stirring angle at t₁ is zero. -/
  psi_init : (x t1).psi = 0
  /-- The first-layer flow map at t₁ is the identity. -/
  M_init : (x t1).M 0 = ContinuousLinearMap.id ℝ R2
  /-- The first-layer temperature amplitude at t₁ is negative. -/
  Theta_init : (x t1).Theta 0 < 0
  /-- At t₁, vorticity equals temperature amplitude times Nlay/sqrt A₀. -/
  Omega_init : (x t1).Omega 0 = P.Nlay 0 / Real.sqrt P.A0 * (x t1).Theta 0
  /-- The time step is continuous, monotone and constant outside [0,1]; the kick is continuous,
  nonnegative, supported in (0,1) and of unit mass. -/
  prof : Stage1SteerMass.ProfileFacts pr
  /-- The time step is differentiable on the real line. -/
  eta_diff : Differentiable ℝ pr.eta
  /-- The kick bump is differentiable on the real line. -/
  eta2_diff : Differentiable ℝ pr.eta2
  /-- The kick bump has absolute value at most H₂ everywhere. -/
  eta2_bound : ∀ y : ℝ, |pr.eta2 y| ≤ H2
  /-- The base amplitude A₀ is positive. -/
  A0_pos : 0 < P.A0
  /-- The first-layer frequency is positive. -/
  N_pos : 0 < P.Nlay 0
  /-- The initial horizontal covector component sin s is positive. -/
  sin_pos : 0 < Real.sin s
  /-- The planting angle s is nonnegative. -/
  s_nonneg : 0 ≤ s
  /-- The planting angle s is at most 1/8. -/
  s_le : s ≤ 1 / 8
  /-- The growth rate Γ equals sqrt A₀ times sin s. -/
  rate : Real.sqrt P.A0 * Real.sin s = Γ
  /-- The clock growth rate is the parameter Γ. -/
  Gam_eq : cl.Gam = Γ
  /-- The growth rate Γ is positive. -/
  Gam_pos : 0 < Γ
  /-- The steering-clock rate Λ is positive. -/
  Lam_pos : 0 < cl.Lam
  /-- The frozen start of steer equals t₁. -/
  t1_eq : F.t1 = t1
  /-- The frozen initial horizontal covector component equals sin s. -/
  z1_eq : F.z1 = Real.sin s
  /-- The frozen initial covector length is one. -/
  chi1_eq : F.chi1 = 1
  /-- The frozen kick strength is nonnegative. -/
  lam_nonneg : 0 ≤ F.lam
  /-- The frozen kick strength is at most lamMax. -/
  lam_le : F.lam ≤ lamMax
  /-- The run ends by t₁ + (1+1/Λ)/Γ, the full steer endpoint. -/
  c_le : c ≤ t1 + (1 + 1 / cl.Lam) / Γ
  /-- The stirring angle remains in [s-1, s+1] on the closed interval [t₁, c]. -/
  psi_box : ∀ t ∈ Icc t1 c, (x t).psi ∈ Icc (s - 1) (s + 1)

namespace SteerRun

/-- `1 < π/2`. -/
theorem one_lt_pi_div_two : (1 : ℝ) < Real.pi / 2 := by cega

/-- Along a steer run, `|s - psi| ≤ 1`. -/
private theorem branch {pr : SteerProfiles} {P : Planting 1} {cl : StageClock} {F : StageFrozen}
    {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) : ∀ t ∈ Icc t1 c, |s - (x t).psi| ≤ 1 := by
  intro t ht
  obtain ⟨h1, h2⟩ := R.psi_box t ht
  rw [abs_le]; constructor <;> linarith

/-- Along a steer run, `Zsteer` has derivative `Zdot`. -/
private theorem hasDerivAt_Z {pr : SteerProfiles} {P : Planting 1} {cl : StageClock}
    {F : StageFrozen} {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) :
    ∀ t ∈ Ioo t1 c, HasDerivAt (StageField.Zsteer pr cl F) (StageField.Zdot pr cl F t) t :=
  fun t _ ↦ Stage1SteerBridge.hasDerivAt_Zsteer R.eta_diff R.eta2_diff cl F t

/-- The clock rate of a steer run is positive. -/
theorem Gam_pos' {pr : SteerProfiles} {P : Planting 1} {cl : StageClock} {F : StageFrozen}
    {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) : 0 < cl.Gam := by
      rw [R.Gam_eq]; exact R.Gam_pos

/-- At `t1`, `Zsteer = sin s`. -/
private theorem Z_init {pr : SteerProfiles} {P : Planting 1} {cl : StageClock} {F : StageFrozen}
    {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) : StageField.Zsteer pr cl F t1 =
      Real.sin s := by
  have := Stage1SteerMass.Zsteer_eq_first R.prof R.Gam_pos' R.Lam_pos F (t := t1)
    (by rw [R.t1_eq]; exact le_add_of_nonneg_right (one_div_pos.mpr R.Gam_pos').le)
  rw [this, R.z1_eq, R.t1_eq, sub_self, mul_zero, R.prof.eta_zero 0 le_rfl, sub_zero, mul_one]

/-- Along a steer run, the horizontal covector is `Zsteer`, `psi = s - arcsin Zsteer`,
`ζ_1 = sqrt (1 - Zsteer^2)` and `bcoef = N Zsteer`. -/
theorem follow {pr : SteerProfiles} {P : Planting 1} {cl : StageClock} {F : StageFrozen}
    {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) :
    ∀ t ∈ Icc t1 c,
      Real.sin (s - (x t).psi) = StageField.Zsteer pr cl F t ∧
      (Readings.zeta P (x t) 0) 0 = StageField.Zsteer pr cl F t ∧
      (x t).psi = s - Real.arcsin (StageField.Zsteer pr cl F t) ∧
      (Readings.zeta P (x t) 0) 1 = Real.sqrt (1 - StageField.Zsteer pr cl F t ^ 2) ∧
      Readings.bcoef P (x t) 0 = P.Nlay 0 * StageField.Zsteer pr cl F t :=
  Stage1SteerFrame.frame_follow pr P cl F R.hp R.sol R.psi_init R.M_init
    ((Stage1SteerMass.continuous_Zsteer R.prof cl F).continuousOn) R.hasDerivAt_Z R.Z_init
    one_lt_pi_div_two R.branch

/-- With `sin s ≤ cZ`, `lamMax H2 ≤ cZ ≤ 1/4` and `s + 6 cZ / 5 ≤ psiPlus`, the flow map is
`rot psi`, `psi ∈ [0, psiPlus]` and `ζ_1 ≥ sqrt (1 - cZ^2)`. -/
theorem psi_window {pr : SteerProfiles} {P : Planting 1} {cl : StageClock} {F : StageFrozen}
    {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) {cZ psiPlus : ℝ} (hcZs : Real.sin s ≤ cZ)
    (hcZl : lamMax * H2 ≤ cZ) (hcZ : cZ ≤ 1 / 4) (hpsiPlus : s + 6 / 5 * cZ ≤ psiPlus) :
    ∀ t ∈ Icc t1 c, (x t).M 0 = Mat2.rot (x t).psi ∧ (x t).psi ∈ Icc 0 psiPlus ∧
      Real.sqrt (1 - cZ ^ 2) ≤ (Readings.zeta P (x t) 0) 1 := by
  have hZall := fun t ↦ Stage1SteerBridge.Zsteer_abs_le R.prof R.eta2_bound R.Gam_pos' R.Lam_pos F
    R.z1_eq R.sin_pos.le R.chi1_eq R.lam_nonneg R.lam_le t
  have hZb : ∀ t ∈ Icc t1 c, |StageField.Zsteer pr cl F t| ≤ cZ :=
    fun t _ ↦ (hZall t).1.trans (max_le hcZs hcZl)
  have hZle : ∀ t ∈ Icc t1 c, StageField.Zsteer pr cl F t ≤ Real.sin s := fun t _ ↦ (hZall t).2
  have hs : |s| ≤ Real.pi / 2 := by
    rw [abs_of_nonneg R.s_nonneg]; linarith [R.s_le, one_lt_pi_div_two]
  have hb := Stage1SteerFrame.frame_bounds pr P cl F R.hp R.sol R.psi_init R.M_init
    ((Stage1SteerMass.continuous_Zsteer R.prof cl F).continuousOn) R.hasDerivAt_Z R.Z_init
    one_lt_pi_div_two R.branch hZb hZle hs
  have hcZ0 : 0 ≤ cZ := R.sin_pos.le.trans hcZs
  have harc : Real.arcsin cZ ≤ 6 / 5 * cZ := Stage1Arcsin.arcsin_le_six_fifths_mul hcZ0 hcZ
  intro t ht
  obtain ⟨_, hz2, h0, hle⟩ := hb t ht
  obtain ⟨hM, _⟩ := Stage1SteerFrame.frame pr P cl F R.hp R.sol R.psi_init R.M_init t ht
  exact ⟨hM, ⟨h0, by linarith⟩, hz2⟩

/-- The coefficient `A0 sin s / N` is positive. -/
private theorem a1_pos {pr : SteerProfiles} {P : Planting 1} {cl : StageClock} {F : StageFrozen}
    {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) : 0 < P.A0 * Real.sin s / P.Nlay 0 :=
  div_pos (mul_pos R.A0_pos R.sin_pos) R.N_pos

/-- `Γ = (A0 sin s / N)(N / sqrt A0)`. -/
private theorem rate_div_a1 {pr : SteerProfiles} {P : Planting 1} {cl : StageClock}
    {F : StageFrozen}
    {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) :
    Γ = P.A0 * Real.sin s / P.Nlay 0 * (P.Nlay 0 / Real.sqrt P.A0) := by
  have h := (Stage1Explicit.slope_identities (s := s) R.A0_pos R.N_pos.ne').2
  rw [R.rate] at h
  exact h

/-- The first clock unit of a steer run is a `SteerFirst` system with `w₀ = Γ`. -/
theorem first_record {pr : SteerProfiles} {P : Planting 1} {cl : StageClock} {F : StageFrozen}
    {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) :
    Stage1SteerFirst.SteerFirst (fun t ↦ (x t).Theta 0) (fun t ↦ (x t).Omega 0)
      (fun t ↦ Readings.bcoef P (x t) 0) (P.A0 * Real.sin s / P.Nlay 0) Γ Γ t1
        (min c (t1 + 1 / Γ)) := by
  obtain ⟨hfirst, _⟩ := Stage1SteerBridge.zeta_fst_signs pr P cl F R.hp R.sol R.psi_init R.M_init
    R.prof R.hasDerivAt_Z one_lt_pi_div_two R.branch R.Gam_pos' R.Lam_pos R.z1_eq R.t1_eq
    R.sin_pos.le R.lam_nonneg (by rw [R.chi1_eq]; exact zero_le_one)
  refine Stage1SteerBridge.steerFirst_of_solution pr P cl F R.hp R.sol R.psi_init R.M_init R.A0_pos
    R.N_pos R.sin_pos R.Gam_pos (Stage1SteerBridge.rate_sq R.A0_pos.le R.rate) (min_le_left _ _)
    (fun t ht ↦ hfirst t ⟨ht.1.le, (ht.2.trans_le (min_le_left _ _)).le⟩ ?_) R.Theta_init
    (Stage1SteerBridge.slope_of_eigenline R.A0_pos R.N_pos.ne' R.rate R.Omega_init)
  rw [R.Gam_eq]
  exact (ht.2.trans_le (min_le_right _ _)).le

/-- During the first clock unit, `Theta` lies in `[e Theta (t1), Theta (t1)]` and `Omega` in
`[(N / sqrt A0) e Theta (t1), 0]`. -/
theorem first_windows {pr : SteerProfiles} {P : Planting 1} {cl : StageClock} {F : StageFrozen}
    {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) :
    ∀ t ∈ Icc t1 (min c (t1 + 1 / Γ)),
      (x t1).Theta 0 * Real.exp 1 ≤ (x t).Theta 0 ∧ (x t).Theta 0 ≤ (x t1).Theta 0 ∧
      P.Nlay 0 / Real.sqrt P.A0 * ((x t1).Theta 0 * Real.exp 1) ≤ (x t).Omega 0 ∧
      (x t).Omega 0 ≤ 0 := by
  have h := R.first_record
  intro t ht
  obtain ⟨hlo, hhi⟩ := Stage1SteerGlue.Theta_sandwich h t ht
  obtain ⟨hΩlo, hΩhi⟩ := h.Omega_bounds t ht
  have hneg := h.neg t ht
  have hτ : Γ * (t - t1) ≤ 1 := by
    have := ht.2.trans (min_le_right _ _)
    have hG := R.Gam_pos
    rw [← sub_le_iff_le_add'] at this
    calc Γ * (t - t1) ≤ Γ * (1 / Γ) := mul_le_mul_of_nonneg_left this hG.le
      _ = 1 := by field_simp
  have hexp : Real.exp (Γ * (t - t1)) ≤ Real.exp 1 := Real.exp_le_exp.mpr hτ
  have hΘ1 := R.Theta_init
  have hΘlo : (x t1).Theta 0 * Real.exp 1 ≤ (x t).Theta 0 :=
    (mul_le_mul_of_nonpos_left hexp hΘ1.le).trans hlo
  have ha := R.a1_pos
  have hu := R.rate_div_a1
  refine ⟨hΘlo, hhi, ?_, ?_⟩
  · have h1 : P.Nlay 0 / Real.sqrt P.A0 * (x t).Theta 0 ≤ (x t).Omega 0 := by nlinarith
    have hu0 : 0 ≤ P.Nlay 0 / Real.sqrt P.A0 := div_nonneg R.N_pos.le (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left hΘlo hu0).trans h1
  · exact hneg.2.le

/-- If the run goes past one clock unit, the kick starts at `t1 + 1/Γ`. -/
theorem td_facts {pr : SteerProfiles} {P : Planting 1} {cl : StageClock} {F : StageFrozen}
    {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) (hc : t1 + 1 / Γ < c) :
    t1 + 1 / Γ ∈ Icc t1 (min c (t1 + 1 / Γ)) ∧ Γ * (t1 + 1 / Γ - t1) = 1 := by
  have hG := R.Gam_pos
  refine ⟨⟨le_add_of_nonneg_right (one_div_pos.mpr hG).le, le_min hc.le le_rfl⟩, ?_⟩
  field_simp
  ring

/-- At the start of the kick, the run satisfies the dip hypotheses with slope in `[Γ/2, Γ]` and
`|Theta|` between `2` and `e` times its value at `t1`. -/
theorem dip_record {pr : SteerProfiles} {P : Planting 1} {cl : StageClock} {F : StageFrozen}
    {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) (hc : t1 + 1 / Γ < c) :
    Stage1Dip.Hyp (fun t ↦ (x t).Theta 0) (fun t ↦ (x t).Omega 0)
        (fun t ↦ Readings.bcoef P (x t) 0) (P.A0 * Real.sin s / P.Nlay 0) (t1 + 1 / Γ)
        (c - (t1 + 1 / Γ)) ∧
      (Γ / 2 ≤ P.A0 * Real.sin s / P.Nlay 0 * (x (t1 + 1 / Γ)).Omega 0 / (x (t1 + 1 / Γ)).Theta 0 ∧
        P.A0 * Real.sin s / P.Nlay 0 * (x (t1 + 1 / Γ)).Omega 0 / (x (t1 + 1 / Γ)).Theta 0 ≤ Γ) ∧
      (2 * |(x t1).Theta 0| ≤ |(x (t1 + 1 / Γ)).Theta 0| ∧
        |(x (t1 + 1 / Γ)).Theta 0| ≤ Real.exp 1 * |(x t1).Theta 0|) := by
  obtain ⟨htd, hτ⟩ := R.td_facts hc
  obtain ⟨_, hdip⟩ := Stage1SteerBridge.zeta_fst_signs pr P cl F R.hp R.sol R.psi_init R.M_init
    R.prof R.hasDerivAt_Z one_lt_pi_div_two R.branch R.Gam_pos' R.Lam_pos R.z1_eq R.t1_eq
    R.sin_pos.le R.lam_nonneg (by rw [R.chi1_eq]; exact zero_le_one)
  refine Stage1SteerBridge.dipHyp_of_solution pr P cl F R.hp R.sol R.psi_init R.M_init R.N_pos.le
    R.first_record htd hτ (sub_pos.mpr hc) (by linarith) fun t ht ↦ ?_
  have htc : t ∈ Icc t1 c := ⟨htd.1.trans ht.1, by linarith [ht.2]⟩
  exact hdip t htc (by rw [R.Gam_eq]; exact ht.1)

/-- During the kick, `Q = -a b ≤ A0 sin s lamMax H2`. -/
private theorem dip_Q_le {pr : SteerProfiles} {P : Planting 1} {cl : StageClock} {F : StageFrozen}
    {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) :
    ∀ t ∈ Icc t1 c, t1 + 1 / Γ ≤ t →
      -(P.A0 * Real.sin s / P.Nlay 0 * Readings.bcoef P (x t) 0) ≤
        P.A0 * Real.sin s * lamMax * H2 := by
  intro t ht htd
  obtain ⟨_, _, _, _, hb⟩ := R.follow t ht
  have hZ := Stage1SteerMass.Zsteer_eq_dip R.prof R.Gam_pos' F (t := t)
    (by rw [R.t1_eq, R.Gam_eq]; exact htd)
  rw [hb, hZ, R.chi1_eq, mul_one]
  have hη := R.prof.eta2_nonneg (cl.Lam * (cl.Gam * (t - F.t1) - 1))
  have hηH : pr.eta2 (cl.Lam * (cl.Gam * (t - F.t1) - 1)) ≤ H2 :=
    (le_abs_self _).trans (R.eta2_bound _)
  have hN := R.N_pos
  have hAs : 0 ≤ P.A0 * Real.sin s := (mul_pos R.A0_pos R.sin_pos).le
  have :
      -(P.A0 * Real.sin s / P.Nlay 0 *
        (P.Nlay 0 * -(F.lam * pr.eta2 (cl.Lam * (cl.Gam * (t - F.t1) - 1))))) =
      P.A0 * Real.sin s * (F.lam * pr.eta2 (cl.Lam * (cl.Gam * (t - F.t1) - 1))) := by grind
  rw [this, mul_assoc (P.A0 * Real.sin s)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul R.lam_le hηH hη (R.lam_nonneg.trans R.lam_le)) hAs

/-- During the kick, `Theta < 0` and `Theta / Theta (td)` lies between `1` minus the smallness term
and `1 + Γ / (Lam Γ)`. -/
theorem dip_chi_window {pr : SteerProfiles} {P : Planting 1} {cl : StageClock} {F : StageFrozen}
    {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) (hc : t1 + 1 / Γ < c)
    (hsmall : P.A0 * Real.sin s * lamMax * H2 * (1 + Γ * (1 / (cl.Lam * Γ))) *
      (1 / (cl.Lam * Γ)) ^ 2 < 2) :
    ∀ t ∈ Icc (t1 + 1 / Γ) c,
      (x t).Theta 0 < 0 ∧
      1 - P.A0 * Real.sin s * lamMax * H2 * (1 + Γ * (1 / (cl.Lam * Γ))) *
        (1 / (cl.Lam * Γ)) ^ 2 / 2 ≤
        (x t).Theta 0 / (x (t1 + 1 / Γ)).Theta 0 ∧
      (x t).Theta 0 / (x (t1 + 1 / Γ)).Theta 0 ≤ 1 + Γ * (1 / (cl.Lam * Γ)) := by
  obtain ⟨h, ⟨hwlo, hwhi⟩, _⟩ := R.dip_record hc
  set td := t1 + 1 / Γ
  set δ := c - td with hδ
  set δ' := 1 / (cl.Lam * Γ) with hδ'
  set Kq := P.A0 * Real.sin s * lamMax * H2
  have hcδ : td + δ = c := by rw [hδ]; ring
  have hKq_t : ∀ t ∈ Icc td (td + δ), -(P.A0 * Real.sin s / P.Nlay 0 * Readings.bcoef P (x t) 0) ≤
      Kq := by
    intro t ht
    rw [hcδ] at ht
    exact R.dip_Q_le t ⟨(R.td_facts hc).1.1.trans ht.1, ht.2⟩ ht.1
  have hδδ' : δ ≤ δ' := by
    have h1 := R.c_le
    have key : (1 + 1 / cl.Lam) / Γ - 1 / Γ = 1 / (cl.Lam * Γ) := by ring
    change c - (t1 + 1 / Γ) ≤ 1 / (cl.Lam * Γ)
    linarith
  have hKq0 : 0 ≤ Kq := by
    have := hKq_t td ⟨le_rfl, by rw [hcδ]; exact hc.le⟩
    exact (h.Q_nonneg td ⟨le_rfl, by rw [hcδ]; exact hc.le⟩).trans this
  have hδ'0 : 0 ≤ δ' := by rw [hδ']; exact (one_div_pos.mpr (mul_pos R.Lam_pos R.Gam_pos)).le
  have hmono : Kq * (1 + P.A0 * Real.sin s / P.Nlay 0 * (x td).Omega 0 / (x td).Theta 0 * δ') *
      δ' ^ 2 ≤
      Kq * (1 + Γ * δ') * δ' ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hKq0
    linarith [mul_le_mul_of_nonneg_right hwhi hδ'0]
  have hsmall' := hmono.trans_lt hsmall
  have hneg := Stage1Dip.Theta_neg_of_small_of_le h hKq_t hδδ' hsmall'
  have hlow := Stage1Dip.chi_lower_of_le h hKq_t hδδ' hsmall'
  have hup := Stage1Dip.chi_le h hneg
  intro t ht
  have ht' : t ∈ Icc td (td + δ) := by rw [hcδ]; exact ht
  refine ⟨hneg t ht', ?_, ?_⟩
  · exact le_trans (by linarith [hmono]) (hlow t ht')
  · refine (hup t ht').trans ?_
    have hwd0 : 0 ≤ P.A0 * Real.sin s / P.Nlay 0 * (x td).Omega 0 / (x td).Theta 0 :=
      le_trans (by linarith [R.Gam_pos]) hwlo
    have h1 := mul_le_mul_of_nonneg_left hδδ' hwd0
    have h2 := mul_le_mul_of_nonneg_right hwhi hδ'0
    linarith

/-- On the dip window the steer integrand equals `A0 * sin s * lam` times the rescaled bump. -/
private theorem dip_integrand_eqOn {pr : SteerProfiles} {P : Planting 1} {cl : StageClock}
    {F : StageFrozen} {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) (hc : t1 + 1 / Γ ≤ c) :
    EqOn (fun τ ↦ -(P.A0 * Real.sin s / P.Nlay 0 * Readings.bcoef P (x τ) 0))
      (fun τ ↦ P.A0 * Real.sin s * F.lam * pr.eta2 (cl.Lam * Γ * (τ - (t1 + 1 / Γ))))
      (uIcc (t1 + 1 / Γ) c) := by
  have hG := R.Gam_pos
  intro τ hτ
  rw [uIcc_of_le hc] at hτ
  have hτc : τ ∈ Icc t1 c := ⟨le_trans (le_add_of_nonneg_right (one_div_pos.mpr hG).le) hτ.1, hτ.2⟩
  obtain ⟨_, _, _, _, hb⟩ := R.follow τ hτc
  have hZ := Stage1SteerMass.Zsteer_eq_dip R.prof R.Gam_pos' F (t := τ)
    (by rw [R.t1_eq, R.Gam_eq]; exact hτ.1)
  have harg : cl.Lam * (cl.Gam * (τ - F.t1) - 1) = cl.Lam * Γ * (τ - (t1 + 1 / Γ)) := by
    rw [R.Gam_eq, R.t1_eq]; field_simp; ring
  change -(P.A0 * Real.sin s / P.Nlay 0 * Readings.bcoef P (x τ) 0) =
    P.A0 * Real.sin s * F.lam * pr.eta2 (cl.Lam * Γ * (τ - (t1 + 1 / Γ)))
  rw [hb, hZ, R.chi1_eq, mul_one, harg]
  have hN := R.N_pos.ne'
  field_simp

/-- Over the full dip window the steer integrand integrates to `A0 * sin s * lam / (Lam * Γ)`. -/
theorem dip_intQ_eq_of_end {pr : SteerProfiles} {P : Planting 1} {cl : StageClock}
    {F : StageFrozen} {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) (hc : c = t1 + 1 / Γ + 1 / (cl.Lam * Γ)) :
    (∫ τ in (t1 + 1 / Γ)..(t1 + 1 / Γ + (c - (t1 + 1 / Γ))),
        -(P.A0 * Real.sin s / P.Nlay 0 * Readings.bcoef P (x τ) 0)) =
      P.A0 * Real.sin s * F.lam * (1 / (cl.Lam * Γ)) := by
  have hG := R.Gam_pos
  have hcδ : t1 + 1 / Γ + (c - (t1 + 1 / Γ)) = c := by ring
  have htdc : t1 + 1 / Γ ≤ c := by
    rw [hc]; exact le_add_of_nonneg_right (one_div_pos.mpr (mul_pos R.Lam_pos hG)).le
  rw [hcδ, intervalIntegral.integral_congr (R.dip_integrand_eqOn htdc),
    intervalIntegral.integral_const_mul, hc,
    Stage1Dip.integral_eta2_rescaled pr.eta2 cl.Lam Γ (t1 + 1 / Γ) R.Lam_pos hG
      R.prof.eta2_support R.prof.eta2_integral]

/-- The kick integral is at most `A0 sin s lamMax / (Lam Γ)`. -/
private theorem dip_intQ_le {pr : SteerProfiles} {P : Planting 1} {cl : StageClock}
    {F : StageFrozen} {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) (hc : t1 + 1 / Γ < c) :
    (∫ τ in (t1 + 1 / Γ)..(t1 + 1 / Γ + (c - (t1 + 1 / Γ))),
        -(P.A0 * Real.sin s / P.Nlay 0 * Readings.bcoef P (x τ) 0)) ≤
      P.A0 * Real.sin s * lamMax * (1 / (cl.Lam * Γ)) := by
  have hcδ : t1 + 1 / Γ + (c - (t1 + 1 / Γ)) = c := by ring
  have hG := R.Gam_pos
  rw [hcδ, intervalIntegral.integral_congr (R.dip_integrand_eqOn hc.le),
    intervalIntegral.integral_const_mul]
  have hI := Stage1Dip.integral_eta2_rescaled_le pr.eta2 cl.Lam Γ (t1 + 1 / Γ) c R.Lam_pos hG
    R.prof.eta2_cont R.prof.eta2_nonneg R.prof.eta2_support R.prof.eta2_integral
  have hAs : 0 ≤ P.A0 * Real.sin s := (mul_pos R.A0_pos R.sin_pos).le
  have hI0 : 0 ≤ 1 / (cl.Lam * Γ) := (one_div_pos.mpr (mul_pos R.Lam_pos hG)).le
  calc P.A0 * Real.sin s * F.lam * ∫ τ in (t1 + 1 / Γ)..c, pr.eta2 (cl.Lam * Γ * (τ - (t1 + 1 / Γ)))
      ≤ P.A0 * Real.sin s * F.lam * (1 / (cl.Lam * Γ)) :=
        mul_le_mul_of_nonneg_left hI (mul_nonneg hAs R.lam_nonneg)
    _ ≤ P.A0 * Real.sin s * lamMax * (1 / (cl.Lam * Γ)) := by
        apply mul_le_mul_of_nonneg_right _ hI0
        exact mul_le_mul_of_nonneg_left R.lam_le hAs

/-- During the kick, the normalised slope is bounded by the maximum of `Γ` and the dip bound. -/
theorem dip_absw_le {pr : SteerProfiles} {P : Planting 1} {cl : StageClock} {F : StageFrozen}
    {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) (hc : t1 + 1 / Γ < c)
    (hsmall : P.A0 * Real.sin s * lamMax * H2 * (1 + Γ * (1 / (cl.Lam * Γ))) *
      (1 / (cl.Lam * Γ)) ^ 2 < 2)
    {χlo : ℝ} (hχlo : 0 < χlo)
    (hχ : χlo ≤ 1 - P.A0 * Real.sin s * lamMax * H2 * (1 + Γ * (1 / (cl.Lam * Γ))) *
      (1 / (cl.Lam * Γ)) ^ 2 / 2) :
    ∀ t ∈ Icc (t1 + 1 / Γ) c,
      |P.A0 * Real.sin s / P.Nlay 0 * (x t).Omega 0 / (x t).Theta 0| ≤
        max Γ
          (((1 + Γ * (1 / (cl.Lam * Γ))) *
            (P.A0 * Real.sin s * lamMax * (1 / (cl.Lam * Γ))) - Γ / 2) / χlo) := by
  obtain ⟨h, ⟨hwlo, hwhi⟩, _⟩ := R.dip_record hc
  have hcδ : t1 + 1 / Γ + (c - (t1 + 1 / Γ)) = c := by ring
  have hwin := R.dip_chi_window hc hsmall
  have hneg : ∀ t ∈ Icc (t1 + 1 / Γ) (t1 + 1 / Γ + (c - (t1 + 1 / Γ))), (x t).Theta 0 < 0 := by
    rw [hcδ]; exact fun t ht ↦ (hwin t ht).1
  have hfloor : ∀ t ∈ Icc (t1 + 1 / Γ) (t1 + 1 / Γ + (c - (t1 + 1 / Γ))),
      χlo ≤ (x t).Theta 0 / (x (t1 + 1 / Γ)).Theta 0 := by grind
  have hδ' : c - (t1 + 1 / Γ) ≤ 1 / (cl.Lam * Γ) := by
    have h1 := R.c_le
    have key : (1 + 1 / cl.Lam) / Γ - 1 / Γ = 1 / (cl.Lam * Γ) := by ring
    linarith
  have hwd0 : 0 ≤ P.A0 * Real.sin s / P.Nlay 0 * (x (t1 + 1 / Γ)).Omega 0 /
      (x (t1 + 1 / Γ)).Theta 0 :=
    le_trans (by linarith [R.Gam_pos]) hwlo
  have hδ'0 : 0 ≤ 1 / (cl.Lam * Γ) := (one_div_pos.mpr (mul_pos R.Lam_pos R.Gam_pos)).le
  have hC : 1 + P.A0 * Real.sin s / P.Nlay 0 * (x (t1 + 1 / Γ)).Omega 0 / (x (t1 + 1 / Γ)).Theta 0 *
      (c - (t1 + 1 / Γ)) ≤ 1 + Γ * (1 / (cl.Lam * Γ)) := by nlinarith
  have habs := Stage1Dip.abs_w_le h hneg (R.dip_intQ_le hc) hC hχlo hfloor
  intro t ht
  have ht' : t ∈ Icc (t1 + 1 / Γ) (t1 + 1 / Γ + (c - (t1 + 1 / Γ))) := by rw [hcδ]; exact ht
  refine (habs t ht').trans (max_le_max hwhi ?_)
  apply div_le_div_of_nonneg_right _ hχlo.le
  linarith

/-- Under the bounds on the box edges, a steer run stays in the first-stage steer box. -/
theorem recover_box {pr : SteerProfiles} {P : Planting 1} {cl : StageClock} {F : StageFrozen}
    {U : Set (StageState 1)} {x : ℝ → StageState 1} {s Γ lamMax H2 t1 c : ℝ}
    (R : SteerRun pr P cl F U x s Γ lamMax H2 t1 c) {cZ psiPlus : ℝ} (hcZs : Real.sin s ≤ cZ)
    (hcZl : lamMax * H2 ≤ cZ) (hcZ : cZ ≤ 1 / 4) (hpsiPlus : s + 6 / 5 * cZ ≤ psiPlus)
    (hsmall : P.A0 * Real.sin s * lamMax * H2 * (1 + Γ * (1 / (cl.Lam * Γ))) *
      (1 / (cl.Lam * Γ)) ^ 2 < 2)
    {χlo : ℝ} (hχlo : 0 < χlo)
    (hχ : χlo ≤ 1 - P.A0 * Real.sin s * lamMax * H2 * (1 + Γ * (1 / (cl.Lam * Γ))) *
      (1 / (cl.Lam * Γ)) ^ 2 / 2)
    {Tlo Thi : ℝ} (hTlo : Tlo ≤ (x t1).Theta 0) (hThi : (x t1).Theta 0 ≤ Thi)
    {θlo θhi ωlo ωhi : ℝ}
    (hθlo : θlo ≤ (1 + Γ * (1 / (cl.Lam * Γ))) * (Tlo * Real.exp 1))
    (hθhi : Thi ≤ θhi) (hθhi' : 2 * χlo * Thi ≤ θhi)
    (hωlo : ωlo ≤
      -(max Γ
        (((1 + Γ * (1 / (cl.Lam * Γ))) *
          (P.A0 * Real.sin s * lamMax * (1 / (cl.Lam * Γ))) - Γ / 2) / χlo) *
      ((1 + Γ * (1 / (cl.Lam * Γ))) * (-Tlo * Real.exp 1)) / (P.A0 * Real.sin s / P.Nlay 0)))
    (hωhi : max Γ
      (((1 + Γ * (1 / (cl.Lam * Γ))) *
        (P.A0 * Real.sin s * lamMax * (1 / (cl.Lam * Γ))) - Γ / 2) / χlo) *
      ((1 + Γ * (1 / (cl.Lam * Γ))) * (-Tlo * Real.exp 1)) / (P.A0 * Real.sin s / P.Nlay 0) ≤ ωhi) :
    ∀ t ∈ Icc t1 c, x t ∈ Stage1SteerSet.box 0 psiPlus θlo θhi ωlo ωhi := by
  set δ' := 1 / (cl.Lam * Γ)
  set a₁ := P.A0 * Real.sin s / P.Nlay 0
  set W := max Γ (((1 + Γ * δ') * (P.A0 * Real.sin s * lamMax * δ') - Γ / 2) / χlo)
  set X := (1 + Γ * δ') * (-Tlo * Real.exp 1) with hX
  have ha : 0 < a₁ := R.a1_pos
  have hG := R.Gam_pos
  have hΘ1 := R.Theta_init
  have hδ'0 : 0 ≤ δ' := (one_div_pos.mpr (mul_pos R.Lam_pos hG)).le
  have hfac : 1 ≤ 1 + Γ * δ' := le_add_of_nonneg_right (mul_nonneg hG.le hδ'0)
  have hfac0 : 0 ≤ 1 + Γ * δ' := zero_le_one.trans hfac
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hTe : Tlo * Real.exp 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hTlo.trans hΘ1.le) he0
  have hTΘ : Tlo * Real.exp 1 ≤ (x t1).Theta 0 * Real.exp 1 := mul_le_mul_of_nonneg_right hTlo he0
  have hTe' : (1 + Γ * δ') * (Tlo * Real.exp 1) ≤ Tlo * Real.exp 1 := by
    have := mul_le_mul_of_nonpos_right hfac hTe
    rwa [one_mul] at this
  have hWΓ : Γ ≤ W := le_max_left _ _
  have hW0 : 0 ≤ W := hG.le.trans hWΓ
  have hX0 : 0 ≤ X := mul_nonneg hfac0 (by rw [neg_mul]; exact neg_nonneg.mpr hTe)
  have hΩM0 : 0 ≤ W * X / a₁ := div_nonneg (mul_nonneg hW0 hX0) ha.le
  have hΩ_of : ∀ (Θ Ω : ℝ), Θ < 0 → |a₁ * Ω / Θ| ≤ W → (1 + Γ * δ') * (Tlo * Real.exp 1) ≤ Θ →
      |Ω| ≤ W * X / a₁ := by
    intro Θ Ω hΘ hw hΘlo
    have h1 : |Ω| = |a₁ * Ω / Θ| * |Θ| / a₁ := by
      rw [abs_div, abs_mul, abs_of_pos ha]
      field_simp [hΘ.ne, ha.ne']
    rw [h1]
    apply div_le_div_of_nonneg_right _ ha.le
    have hΘabs : |Θ| ≤ X := by
      rw [abs_of_neg hΘ, hX]; linarith
    exact mul_le_mul hw hΘabs (abs_nonneg _) hW0
  have hΩfirst : -(W * X / a₁) ≤ P.Nlay 0 / Real.sqrt P.A0 * ((x t1).Theta 0 * Real.exp 1) := by
    have hu : P.Nlay 0 / Real.sqrt P.A0 = Γ / a₁ := by
      rw [R.rate_div_a1]
      exact (mul_div_cancel_left₀ (P.Nlay 0 / Real.sqrt P.A0) ha.ne').symm
    have hmid : -((x t1).Theta 0 * Real.exp 1) ≤ X := by linarith
    have key : Γ * -((x t1).Theta 0 * Real.exp 1) ≤ W * X :=
      mul_le_mul hWΓ hmid (by linarith [mul_nonpos_of_nonpos_of_nonneg hΘ1.le he0]) hW0
    rw [hu, show Γ / a₁ * ((x t1).Theta 0 * Real.exp 1) =
        -(Γ * -((x t1).Theta 0 * Real.exp 1) / a₁) by ring]
    exact neg_le_neg (div_le_div_of_nonneg_right key ha.le)
  intro t ht
  obtain ⟨hM, hψ, _⟩ := R.psi_window hcZs hcZl hcZ hpsiPlus t ht
  apply Stage1SteerSet.mem_box_of_components hM hψ
  · rcases le_or_gt t (t1 + 1 / Γ) with htd | htd
    · obtain ⟨hlo, hhi, _, _⟩ := R.first_windows t ⟨ht.1, le_min ht.2 htd⟩
      exact ⟨hθlo.trans (hTe'.trans (hTΘ.trans hlo)), hhi.trans (hThi.trans hθhi)⟩
    · have hc : t1 + 1 / Γ < c := htd.trans_le ht.2
      obtain ⟨_, hχlo', hχhi⟩ := R.dip_chi_window hc hsmall t ⟨htd.le, ht.2⟩
      obtain ⟨hdlo, hdhi, _, _⟩ := R.first_windows (t1 + 1 / Γ) (R.td_facts hc).1
      have hΘd : (x (t1 + 1 / Γ)).Theta 0 < 0 := lt_of_le_of_lt hdhi hΘ1
      have hlow : (1 + Γ * δ') * (x (t1 + 1 / Γ)).Theta 0 ≤ (x t).Theta 0 :=
        (div_le_iff_of_neg hΘd).mp hχhi
      have hupp : (x t).Theta 0 ≤ χlo * (x (t1 + 1 / Γ)).Theta 0 :=
        (le_div_iff_of_neg hΘd).mp (hχ.trans hχlo')
      obtain ⟨_, _, hsize, _⟩ := R.dip_record hc
      have hΘd2 : (x (t1 + 1 / Γ)).Theta 0 ≤ 2 * (x t1).Theta 0 := by
        rw [abs_of_neg hΘ1, abs_of_neg hΘd] at hsize; linarith
      refine ⟨hθlo.trans (le_trans (mul_le_mul_of_nonneg_left (hTΘ.trans hdlo) hfac0) hlow), ?_⟩
      have h3 : χlo * (x (t1 + 1 / Γ)).Theta 0 ≤ χlo * (2 * (x t1).Theta 0) :=
        mul_le_mul_of_nonneg_left hΘd2 hχlo.le
      have h4 : χlo * (2 * (x t1).Theta 0) ≤ 2 * χlo * Thi := by
        have := mul_le_mul_of_nonneg_left hThi hχlo.le
        linarith
      exact hupp.trans (h3.trans (h4.trans hθhi'))
  · rcases le_or_gt t (t1 + 1 / Γ) with htd | htd
    · obtain ⟨_, _, hΩlo, hΩhi⟩ := R.first_windows t ⟨ht.1, le_min ht.2 htd⟩
      exact ⟨hωlo.trans (hΩfirst.trans hΩlo), hΩhi.trans (hΩM0.trans hωhi)⟩
    · have hc : t1 + 1 / Γ < c := htd.trans_le ht.2
      obtain ⟨hneg, _, hχhi⟩ := R.dip_chi_window hc hsmall t ⟨htd.le, ht.2⟩
      obtain ⟨hdlo, hdhi, _, _⟩ := R.first_windows (t1 + 1 / Γ) (R.td_facts hc).1
      have hΘd : (x (t1 + 1 / Γ)).Theta 0 < 0 := lt_of_le_of_lt hdhi hΘ1
      have hlow : (1 + Γ * δ') * (x (t1 + 1 / Γ)).Theta 0 ≤ (x t).Theta 0 :=
        (div_le_iff_of_neg hΘd).mp hχhi
      have hw := R.dip_absw_le hc hsmall hχlo hχ t ⟨htd.le, ht.2⟩
      have hΘlo : (1 + Γ * δ') * (Tlo * Real.exp 1) ≤ (x t).Theta 0 :=
        le_trans (mul_le_mul_of_nonneg_left (hTΘ.trans hdlo) hfac0) hlow
      have habs := abs_le.mp (hΩ_of _ _ hneg hw hΘlo)
      exact ⟨hωlo.trans habs.1, habs.2.trans hωhi⟩

end SteerRun

end Stage1SteerRecover
end StageAux
end Skeleton
end AffineCore
