/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes

public import EulerBlowup.Evolution.LocalStep
import CAS.CEGA
import BoussinesqBlowup.Tower.BaseRun.Exists.ChildRecords
import EulerBlowup.Evolution.PDE.Interface
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
# The phase box of a ring stage

We define the constants of the step facts of a ring stage, the read bounds `sfRXc` and `sfRXp`, the
level floor `sfRLev`, the slow-rate bounds `sfRVarpiLo` and `sfRVarpiHi`, the slope bounds
`sfRCSig` and `sfRBd`, and the phase box `sfRBox` in which the steering law reads its phase
data. In a reduced ring state the angle and the slow rate of a partial run lie in the box
(`sfR_book_aux_psi_box`, `sfR_book_aux_varpi`) and the box is admissible (`sfR_book_aux_boxOK`).
Under the stage records the child stretch, the rate and the gradient of layer `k` stay in their
windows, and the core step facts give the pre- and post-conditions of the local step
(`sfR_solves_aux_pre`, `sfR_solves_aux_post`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer BoussinesqBlowup.ReducedSystem
open EulerBlowup.Ring.Evolution

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- Read bound `6.5/ψ₀` on the normalised wave vector of the child layer. -/
@[expose] noncomputable def sfRXc (pn : LayerParams) : ℝ := 65 / 10 / pn.psi0

/-- Read bound `6.5/ψ₀` on the normalised wave vector of the parent layer `k`. -/
@[expose]
noncomputable def sfRXp {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr) (k : ℕ) :
    ℝ := 65 / 10 / (T.pl.P k).psi0

/-- Level floor `2^(-1/2) 2^(-1/2) / (2 √(1 + (7/ψ₀)²))` of the child layer, a lower bound on
`⟪ξ_{k+1}^⊥, ξ_k⟫` once normalised. -/
@[expose] noncomputable def sfRLev (pn : LayerParams) : ℝ :=
  ((2 : ℝ) ^ (-(1/2 : ℝ)) * (2 : ℝ) ^ (-(1/2 : ℝ))) / (2 * Real.sqrt (1 + (7 / pn.psi0) ^ 2))

/-- Lower bound on the slow rate of stage `k`:
`steer · (κ_c e^(0.123) A_flat)^(-1/3) · √(κ_c e^(-10⁻⁶) A_flat)`. -/
@[expose]
noncomputable def sfRVarpiLo {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr)
    (k : ℕ) (pn : LayerParams) : ℝ :=
  pn.steer * (κc * (Real.exp 0.123 * T.pl.Aflat k)) ^ (-(1 / 3 : ℝ)) *
    Real.sqrt (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k))

/-- Upper bound on the slow rate of stage `k`:
`steer · (κ_c e^(-10⁻⁶) A_flat)^(-1/3) · √(κ_c e^(0.123) A_flat)`. -/
@[expose]
noncomputable def sfRVarpiHi {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr)
    (k : ℕ) (pn : LayerParams) : ℝ :=
  pn.steer * (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k)) ^ (-(1 / 3 : ℝ)) *
    Real.sqrt (κc * (Real.exp 0.123 * T.pl.Aflat k))

/-- Bound on the crossing slope `σ_v` of the stage, built from the stretching constant `K_D`, the
read bounds, the level floor, the slow-rate floor and the steepest rate `4e⁻⁴/Z` of the smooth
step. -/
@[expose]
noncomputable def sfRCSig {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr) (k : ℕ)
    (pn : LayerParams) (KD : ℝ) : ℝ :=
  (KD + KD) * (sfRXc pn * sfRXp T k / sfRLev pn) * (1 + sfRXc pn * sfRXp T k / sfRLev pn) /
    sfRVarpiLo T k pn * (4 / 3)
    + 7 * (Real.exp (-4) / flatZ) * 2

/-- Bound `16 (1 + 1.6 sfRCSig)` on the slope `∂_C Ψ` of the flat control in the box. -/
@[expose]
noncomputable def sfRBd {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr) (k : ℕ)
    (pn : LayerParams) (KD : ℝ) : ℝ :=
  16 * (1 + (16 / 10) * sfRCSig T k pn KD)

/-- Denominator floor of the stage:
`min(lev, 1)² / ((1 + X_c)² (1 + X_p)² (1 + lev)(1 + max(B_d, 0)))`. -/
@[expose]
noncomputable def sfRDenFloor {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr)
    (k : ℕ) (pn : LayerParams) (KD : ℝ) : ℝ :=
  min (sfRLev pn) 1 ^ 2 / ((1 + sfRXc pn) ^ 2 * (1 + sfRXp T k) ^ 2 * (1 + sfRLev pn) *
    (1 + max (sfRBd T k pn KD) 0))

/-- The phase box of stage `k + 1`: angle range from `steerSched (2 κ_c e^(0.123) A_flat)^(-1/3)` to
`steerSched (0.9 κ_c e^(-10⁻⁶) A_flat)^(-1/3)`, slow rates between the window bounds, slope range
`[-σ_H, σ_H]`, excursion lengths `[D_lo, D_hi]`, slope floor and ceiling, level floor, era `Te` and
the latest crossing time. -/
@[expose] def sfRBox (T : TowerData g κc Pr) (k : ℕ) (Dlo Dhi σH lev Cfloor Chi Te : ℝ) :
    Evolution.Tower.PhaseBox :=
  { psiLo := T.pl.steerSched (k + 1) * (2 * (κc * (Real.exp 0.123 * T.pl.Aflat k))) ^ (-(1 / 3 : ℝ))
    psiHi := T.pl.steerSched (k + 1) *
        (0.9 * (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k))) ^ (-(1 / 3 : ℝ))
    varpiLo := T.pl.steerSched (k + 1) * (κc * (Real.exp 0.123 * T.pl.Aflat k)) ^ (-(1 / 3 : ℝ)) *
      Real.sqrt (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k))
    varpiHi := T.pl.steerSched (k + 1) * (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k)) ^
        (-(1 / 3 : ℝ)) *
      Real.sqrt (κc * (Real.exp 0.123 * T.pl.Aflat k))
    Tera := Te, sigLo := -σH, sigHi := σH, Dlo := Dlo, Dhi := Dhi, Cfloor := Cfloor, Chi :=
      Chi, levFloor := lev
    TcrossHi :=
      Te + 1 / (T.pl.steerSched (k + 1) * (κc * (Real.exp 0.123 * T.pl.Aflat k)) ^ (-(1 / 3 : ℝ)) *
      Real.sqrt (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k))) }

/-- In a reduced ring state the stage times `t_0 ≤ … ≤ t_k` are increasing. -/
theorem sfR_book_aux_t_mono {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} (hSR : T.StateRed Cn k) :
    ∀ i j : ℕ, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := by
  intro i j hij hjk
  rcases eq_or_lt_of_le hij with h | h
  · rw [h]
  · exact (hSR.t_mono (show i ∈ {i | i ≤ k} from le_trans hij hjk) (show j ∈
        {i | i ≤ k} from hjk) h).le

/-- In a reduced ring state all stage times up to `t_k` are nonnegative. -/
theorem sfR_book_aux_t_nonneg {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} (hSR : T.StateRed Cn k) :
    ∀ j : ℕ, j ≤ k → 0 ≤ T.pl.t j := by
  intro j hj
  rw [← hSR.t_zero]
  exact sfR_book_aux_t_mono hSR 0 j (Nat.zero_le _) hj

/-- In a reduced ring state with `k ≥ 1`, stage `k` lasts at least `N_{k-1}⁻¹`, so the ramp of layer
`k` has ended by `t_k`. -/
theorem sfR_book_aux_rampEnded {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} (hSR : T.StateRed Cn k)
    (hk : 1 ≤ k) : 1 ≤ T.pl.N (k - 1) * (T.pl.t k - T.pl.t (k - 1)) := by
  have h := hSR.ramp_end k hk le_rfl
  unfold Tower.TowerData.tIn at h
  have hN := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl (k - 1)
  have h2 : (T.pl.N (k - 1))⁻¹ ≤ T.pl.t k - T.pl.t (k - 1) := by linarith
  calc (1 : ℝ) = T.pl.N (k - 1) * (T.pl.N (k - 1))⁻¹ := by field_simp
    _ ≤ T.pl.N (k - 1) * (T.pl.t k - T.pl.t (k - 1)) := mul_le_mul_of_nonneg_left h2 hN.le

/-- In a reduced ring state with `k ≥ 1`, the first manoeuvre starts before `t_k`. -/
theorem sfR_book_aux_manStart1 {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} (hSR : T.StateRed Cn k)
    (hk : 1 ≤ k) : T.pl.manStart 1 ≤ T.pl.t k :=
  ((hSR.man_mem 1 le_rfl hk).2).le.trans (sfR_book_aux_t_mono hSR 1 k hk le_rfl)

/-- A reduced ring state forces `κ_c > 0`. -/
theorem sfR_book_aux_kappa_pos {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ}
    (hSR : T.StateRed Cn k) : 0 < κc := by
  by_contra h
  have hκ : κc ≤ 0 := le_of_not_gt h
  have hA0 : 0 ≤ T.pl.base.A0 := by linarith [T.pl.base.A0_ge]
  have h1 : κc * T.pl.base.A0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hκ hA0
  have h2 := hSR.S7_base
  linarith

/-- In a reduced ring state the steering schedule is positive for layers `1 ≤ m ≤ k + 1`. -/
theorem sfR_book_aux_steerSched_pos {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ}
    (hSR : T.StateRed Cn k)
    (hκ : 0 < κc) : ∀ m : ℕ, 1 ≤ m → m ≤ k + 1 → 0 < T.pl.steerSched m := by
  intro m _ hmk
  unfold Tower.TowerData.steerSched Tower.Schedule.steerR
  split_ifs with h
  · positivity
  · have hm3 : 1 ≤ m - 1 ∧ m - 1 ≤ k := by omega
    have hA : 0 < T.pl.frakA (m - 1) := by
      unfold Tower.TowerData.frakA; exact mul_pos hκ (hSR.Aflat_pos (m - 1) hm3.2)
    have hρ : 0 < T.pl.rho (m - 1) := lt_of_lt_of_le (by norm_num) (hSR.S7_rho (m - 1) hm3.1 hm3.2)
    positivity

/-- In a reduced ring state the angles `ψ₀` of the layers `1 ≤ m ≤ k` are positive. -/
theorem sfR_book_aux_psi0_prefix_pos {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ}
    (hSR : T.StateRed Cn k)
    (hκ : 0 < κc) : ∀ m : ℕ, 1 ≤ m → m ≤ k → 0 < T.pl.psi0 m := by
  intro m hm1 hmk
  unfold Tower.TowerData.psi0 LayerParams.psi0
  rw [(hSR.sched m hm1 hmk).1]
  exact mul_pos (sfR_book_aux_steerSched_pos hSR hκ m hm1 (by omega))
      (Real.rpow_pos_of_pos (T.pl.P m).aPrev_pos _)

/-- Along a partial run with the scheduled steering, the parameters of layer `k + 1` are `pn`. -/
theorem sfR_book_aux_pn_eq (pde : PDEIface g κc Pr) (K : KOp) (T T' : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (pn : LayerParams) (t₁ : ℝ)
    (hrun : T.IsPartialRun pde K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hpns : pn.steer = T.pl.steerSched (k + 1)) :
    T'.pl.P (k + 1) = pn := by
  obtain ⟨-, hβ, hst, -, -, -, hΛ, ha, -⟩ := hrun
  rcases hP : T'.pl.P (k + 1) with ⟨β, Λ, st, a, h1, h2, h3⟩
  rcases pn with ⟨β', Λ', st', a', h1', h2', h3'⟩
  rw [hP] at hβ hst hΛ ha
  simp only at hβ hst hΛ ha hpns
  subst hβ; subst hΛ; subst ha
  have hss : st = st' := by rw [hst, hpns]
  subst hss
  rfl

/-- Along a partial run of stage `k + 1` the angle `ψ₀` of the child is positive and the slow rate
is nonnegative. -/
theorem sfR_book_aux_psi0_pos {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} (hSR : T.StateRed Cn k)
    (hκ : 0 < κc) (hk : 1 ≤ k) (pde : PDEIface g κc Pr) (K : KOp) {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {βn Λn an t₁ : ℝ}
    (hrun : T.IsPartialRun pde K T' k c βn Λn an t₁) :
    0 < T'.pl.psi0 (k + 1) ∧ 0 ≤ T'.pl.varpiS k := by
  have hst : (T'.pl.P (k + 1)).steer = T.pl.steerSched (k + 1) := hrun.2.2.1
  have hψ : 0 < T'.pl.psi0 (k + 1) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0
    rw [hst]
    exact mul_pos (sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl)
      (Real.rpow_pos_of_pos (T'.pl.P (k + 1)).aPrev_pos _)
  refine ⟨hψ, ?_⟩
  unfold Tower.TowerData.varpiS
  exact mul_nonneg hψ.le (Real.sqrt_nonneg _)

/-- The power `x^(-1/3)` decreases: `0 < a ≤ b` gives `b^(-1/3) ≤ a^(-1/3)`. -/
theorem sfR_book_aux_rpow_anti {a b' : ℝ} (ha : 0 < a) (hab : a ≤ b') : b' ^ (-(1 / 3 : ℝ)) ≤
    a ^ (-(1 / 3 : ℝ)) :=
  Real.rpow_le_rpow_of_nonpos ha hab (by norm_num)

/-- Along a partial run with units in the amplitude window, the child angle `ψ₀` lies in the angle
range of the box, and more precisely between `steerSched (κ_c e^(0.123) A_flat)^(-1/3)` and
`steerSched (κ_c e^(-10⁻⁶) A_flat)^(-1/3)`. -/
theorem sfR_book_aux_psi_box {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ}
    (hSR : T.StateRed Cn k) (hκ : 0 < κc)
    (pde : PDEIface g κc Pr) (K : KOp) {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme}
    (pn : LayerParams) {t₁ : ℝ}
    (hrun : T.IsPartialRun pde K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    {psiLo psiHi : ℝ}
    (hpsiLo : psiLo ≤ T.pl.steerSched (k + 1) *
      (2 * (κc * (Real.exp 0.123 * T.pl.Aflat k))) ^ (-(1 / 3 : ℝ)))
    (hpsiHi : T.pl.steerSched (k + 1) * (0.9 * (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k))) ^
      (-(1 / 3 : ℝ)) ≤ psiHi) :
    (psiLo ≤ T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ psiHi) ∧
    (T.pl.steerSched (k + 1) * (κc * (Real.exp 0.123 * T.pl.Aflat k)) ^ (-(1 / 3 : ℝ)) ≤
      T'.pl.psi0 (k + 1) ∧
      T'.pl.psi0 (k + 1) ≤ T.pl.steerSched (k + 1) *
        (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k)) ^ (-(1 / 3 : ℝ))) := by
  have hP : T'.pl.P (k + 1) = pn := sfR_book_aux_pn_eq pde K T T' k c pn t₁ hrun hpns
  have hθ : 0 < T.pl.steerSched (k + 1) :=
    sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  have hA : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  set aLo : ℝ := κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k)
  set aHi : ℝ := κc * (Real.exp 0.123 * T.pl.Aflat k)
  have haLo0 : 0 < aLo := by positivity
  have hψ : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * pn.aPrev ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0; rw [hP, hpns]
  have h1 : T.pl.steerSched (k + 1) * aHi ^ (-(1 / 3 : ℝ)) ≤ T'.pl.psi0 (k + 1) := by
    rw [hψ]; exact mul_le_mul_of_nonneg_left (sfR_book_aux_rpow_anti pn.aPrev_pos hpa.2) hθ.le
  have h2 : T'.pl.psi0 (k + 1) ≤ T.pl.steerSched (k + 1) * aLo ^ (-(1 / 3 : ℝ)) := by
    rw [hψ]; exact mul_le_mul_of_nonneg_left (sfR_book_aux_rpow_anti haLo0 hpa.1) hθ.le
  have h3 : T.pl.steerSched (k + 1) * (2 * aHi) ^ (-(1 / 3 : ℝ)) ≤
      T.pl.steerSched (k + 1) * aHi ^ (-(1 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (sfR_book_aux_rpow_anti (by positivity)
        (by linarith [haLo0.trans_le (le_trans hpa.1 hpa.2)])) hθ.le
  have h4 : T.pl.steerSched (k + 1) * aLo ^ (-(1 / 3 : ℝ)) ≤ T.pl.steerSched (k + 1) * (0.9 * aLo) ^
      (-(1 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_left (sfR_book_aux_rpow_anti (by positivity) (by linarith)) hθ.le
  exact ⟨⟨hpsiLo.trans (h3.trans h1), h2.trans (h4.trans hpsiHi)⟩, h1, h2⟩

/-- With the gradient at the manoeuvre start within `[e^(-10⁻⁶), e^(0.123)] A_flat`, the slow rate
`ϖ_k` is positive and lies between any bounds below `sfRVarpiLo` and above `sfRVarpiHi`. -/
theorem sfR_book_aux_varpi {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ}
    (hSR : T.StateRed Cn k) (hκ : 0 < κc)
    {T' : TowerData g κc Pr}
    (hψlo : T.pl.steerSched (k + 1) * (κc * (Real.exp 0.123 * T.pl.Aflat k)) ^
      (-(1 / 3 : ℝ)) ≤ T'.pl.psi0 (k + 1))
    (hψhi : T'.pl.psi0 (k + 1) ≤
      T.pl.steerSched (k + 1) * (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k)) ^ (-(1 / 3 : ℝ)))
    (hAflat' : T'.pl.Aflat k = T.pl.Aflat k)
    (hAw : Real.exp (-(1e-6 : ℝ)) ≤ T'.pl.Agrad k (T'.pl.manStart (k + 1)) / T'.pl.Aflat k ∧
      T'.pl.Agrad k (T'.pl.manStart (k + 1)) / T'.pl.Aflat k ≤ Real.exp 0.123)
    {varpiLo varpiHi : ℝ}
    (hvLo : varpiLo ≤ T.pl.steerSched (k + 1) * (κc * (Real.exp 0.123 * T.pl.Aflat k)) ^
      (-(1 / 3 : ℝ)) *
      Real.sqrt (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k)))
    (hvHi : T.pl.steerSched (k + 1) * (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k)) ^
      (-(1 / 3 : ℝ)) *
      Real.sqrt (κc * (Real.exp 0.123 * T.pl.Aflat k)) ≤ varpiHi) :
    varpiLo ≤ T'.pl.varpiS k ∧ T'.pl.varpiS k ≤ varpiHi ∧ 0 < T'.pl.varpiS k := by
  have hθ : 0 < T.pl.steerSched (k + 1) :=
    sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  have hA : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  rw [hAflat'] at hAw
  obtain ⟨hlo, hhi⟩ := hAw
  rw [le_div_iff₀ hA] at hlo
  rw [div_le_iff₀ hA] at hhi
  have hψpos : 0 < T'.pl.psi0 (k + 1) := lt_of_lt_of_le (by positivity) hψlo
  have hv : T'.pl.varpiS k =
      T'.pl.psi0 (k + 1) * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) := rfl
  have hsq1 : Real.sqrt (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k)) ≤
      Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlo hκ.le)
  have hsq2 : Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ≤
      Real.sqrt (κc * (Real.exp 0.123 * T.pl.Aflat k)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hhi hκ.le)
  have hsqpos : 0 < Real.sqrt (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k)) :=
    Real.sqrt_pos.2 (by positivity)
  refine ⟨hvLo.trans ?_, le_trans ?_ hvHi, ?_⟩
  · rw [hv]; exact mul_le_mul hψlo hsq1 (Real.sqrt_nonneg _) hψpos.le
  · rw [hv]; exact mul_le_mul hψhi hsq2 (Real.sqrt_nonneg _) (by positivity)
  · rw [hv]; exact mul_pos hψpos (lt_of_lt_of_le hsqpos hsq1)

/-- With `|ψ'| ≤ 1/2` on the stage, the rate history of the run is at most 1 in size on `[0,
t₁]`. -/
theorem sfR_book_aux_hist_rate {T T' : TowerData g κc Pr} {k : ℕ} {t₁ : ℝ} (htk : 0 < T.pl.t k)
    (hag : ∀ t' ≤ T.pl.t k, T'.pl.ψ t' = T.pl.ψ t')
    (hS9 : ∀ t' ∈ Icc 0 (T.pl.t k), |derivWithin T.pl.ψ (Icc 0 (T.pl.t k)) t'| ≤ 1)
    (hdrive : ∀ u ∈ Icc (T.pl.t k) t₁, |deriv T'.pl.ψ u| ≤ 1 / 2) :
    ∀ s ∈ Icc 0 t₁, |Evolution.rateHist T' s| ≤ 1 := by
  intro s hs
  unfold Evolution.rateHist
  rcases le_or_gt (T.pl.t k) s with hks | hsk
  · exact (hdrive s ⟨hks, hs.2⟩).trans (by norm_num)
  · have heq : deriv T'.pl.ψ s = deriv T.pl.ψ s := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Iio_mem_nhds hsk] with u hu using hag u hu.le
    rw [heq]
    by_cases hd : DifferentiableAt ℝ T.pl.ψ s
    · have hud : UniqueDiffWithinAt ℝ (Icc 0 (T.pl.t k)) s := uniqueDiffOn_Icc htk s ⟨hs.1, hsk.le⟩
      rw [← hd.derivWithin hud]
      exact hS9 s ⟨hs.1, hsk.le⟩
    · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact zero_le_one

/-- If the child slope stays at most `3/5` after the manoeuvre start up to slow time 1, every
crossing before `t₁` happens at slow time at least 1. -/
theorem sfR_book_aux_svCoast {T T' : TowerData g κc Pr} {k : ℕ} {t₁ : ℝ}
    (htkm : T.pl.t k < T'.pl.manStart (k + 1))
    (hψpos : 0 < T'.pl.psi0 (k + 1)) (hψsmall : T'.pl.psi0 (k + 1) ≤ 1 / 100)
    (hϖ : 0 < T'.pl.varpiS k)
    (hcoast : ∀ u ∈ Icc (T.pl.t k) t₁, T'.pl.manStart (k + 1) ≤ u → T'.pl.slow k u ≤ 1 →
      T'.pl.childC k u ≤ 3 / 5) :
    ∀ sv : ℝ, Evolution.Crossed T' k sv → T'.pl.ofSlow k sv ≤ t₁ → 1 ≤ sv := by
  intro sv hsv hsvt
  by_contra hlt
  push Not at hlt
  have hofs : T'.pl.manStart (k + 1) ≤ T'.pl.ofSlow k sv := by
    unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hsv.1.le hϖ.le)
  have hslow : T'.pl.slow k (T'.pl.ofSlow k sv) = sv := by
    change T'.pl.varpiS k * (T'.pl.manStart (k + 1) + sv / T'.pl.varpiS k -
        T'.pl.manStart (k + 1)) = sv
    field_simp; ring
  have hu : T'.pl.ofSlow k sv ∈ Icc (T.pl.t k) t₁ := ⟨htkm.le.trans hofs, hsvt⟩
  have hC := hcoast _ hu hofs (by rw [hslow]; exact hlt.le)
  have hcross := hsv.2.2
  unfold overTilt at hcross
  have hp := ReducedSystem.flatRealizedControl_smooth_step_aux sv
  have hψpi : T'.pl.psi0 (k + 1) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have htanψ : Real.tan (T'.pl.psi0 (k + 1)) ≤ 4 / 3 * T'.pl.psi0 (k + 1) := by
    have h := Tower.stepFacts_suppliers_aux_tan _ hψpos hψsmall
    have htpos : 0 < Real.tan (T'.pl.psi0 (k + 1)) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hψpos hψpi
    rw [le_div_iff₀ htpos] at h; linarith
  have htan_le : Real.tan (T'.pl.psi0 (k + 1) * flatControl sv) ≤
      Real.tan (T'.pl.psi0 (k + 1)) := by
    unfold flatControl
    have h0 : 0 ≤ T'.pl.psi0 (k + 1) * flatStep sv := mul_nonneg hψpos.le hp.1
    have h1 : T'.pl.psi0 (k + 1) * flatStep sv ≤ T'.pl.psi0 (k + 1) := by nlinarith [hp.2]
    rcases eq_or_lt_of_le h1 with he | hl
    · rw [he]
    · exact (Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨by linarith [Real.pi_pos], hψpi⟩ hl).le
  have htan0 : 0 ≤ Real.tan (T'.pl.psi0 (k + 1) * flatControl sv) := by
    unfold flatControl
    apply Real.tan_nonneg_of_nonneg_of_le_pi_div_two (mul_nonneg hψpos.le hp.1)
    nlinarith [hp.2, hψpi.le]
  have hval : T'.pl.childC k (T'.pl.ofSlow k sv) * Real.tan (T'.pl.psi0 (k + 1) * flatControl sv) /
      T'.pl.psi0 (k + 1) ≤ 4 / 5 := by
    rw [div_le_iff₀ hψpos]
    rcases le_or_gt 0 (T'.pl.childC k (T'.pl.ofSlow k sv)) with _ | hC0
    · calc T'.pl.childC k (T'.pl.ofSlow k sv) * Real.tan (T'.pl.psi0 (k + 1) * flatControl sv)
          ≤ 3 / 5 * Real.tan (T'.pl.psi0 (k + 1)) := mul_le_mul hC htan_le htan0 (by norm_num)
        _ ≤ 4 / 5 * T'.pl.psi0 (k + 1) := by nlinarith
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hC0.le htan0]
  linarith

/-- In a reduced ring state with `k ≥ 1`, `steerSched (κ_c c A_flat)^(-1/3) ≤ 1/100` for every
`c ∈ [0.81, 1]`. -/
private theorem sfR_book_aux_psiHi {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hSR : T.StateRed Cn k)
    (hκ : 0 < κc) (c : ℝ) (hc9 : 0.81 ≤ c) (hc1 : c ≤ 1) :
    T.pl.steerSched (k + 1) * (κc * (c * T.pl.Aflat k)) ^ (-(1 / 3 : ℝ)) ≤ 1 / 100 := by
  have hApos : ∀ i, i ≤ k → 0 < T.pl.Aflat i := hSR.Aflat_pos
  have hA0 : T.pl.Aflat 0 = T.pl.base.A0 := TowerEstimates.TowerData.schedule_prefix_aux_aflat0 T.pl
  have hstep : ∀ n, n + 1 ≤ k → T.pl.Aflat n ≤ T.pl.Aflat (n + 1) := by
    intro n hn
    have hρ := hSR.S7_rho (n + 1) (by omega) hn
    unfold Tower.TowerData.rho at hρ
    rw [Nat.add_sub_cancel, le_div_iff₀ (hApos n (by omega))] at hρ
    nlinarith [hApos n (by omega)]
  have hmono : ∀ i, i ≤ k → T.pl.Aflat 0 ≤ T.pl.Aflat i := by
    intro i hi
    induction i with
    | zero => exact le_rfl
    | succ n ih => exact (ih (by omega)).trans (hstep n hi)
  have hκA : (1e5 : ℝ) ≤ κc * T.pl.Aflat k := by
    have h := hmono k le_rfl; rw [hA0] at h
    exact hSR.S7_base.trans (mul_le_mul_of_nonneg_left h hκ.le)
  have hc0 : 0 < c := by linarith
  set a : ℝ := κc * (c * T.pl.Aflat k) with ha
  have ha_ge : (8.1e4 : ℝ) ≤ a := by rw [ha]; nlinarith [hApos k le_rfl, hκ]
  have ha0 : 0 < a := by linarith
  have hcube : a ^ (-(1 / 3 : ℝ)) ≤ 1 / 40 := by
    rw [Real.rpow_neg ha0.le]
    have h2 : (40 : ℝ) ≤ a ^ (1 / 3 : ℝ) := by
      have h40 : (40 : ℝ) = ((64000 : ℝ)) ^ (1 / 3 : ℝ) := by norm_num
      rw [h40]
      exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    simpa using h2
  unfold Tower.TowerData.steerSched Tower.Schedule.steerR
  split
  · have hθ : 0.45 / Real.sqrt 2 ≤ (0.33 : ℝ) := by cega
    calc 0.45 / Real.sqrt 2 * a ^ (-(1 / 3 : ℝ)) ≤ 0.33 * (1 / 40) :=
        mul_le_mul hθ hcube (Real.rpow_nonneg ha0.le _) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  · rw [Nat.add_sub_cancel]
    have hfrak : T.pl.frakA k = κc * T.pl.Aflat k := rfl
    have hκA0 : 0 < κc * T.pl.Aflat k := mul_pos hκ (hApos k le_rfl)
    have hρ : (1e10 : ℝ) ≤ T.pl.rho k := hSR.S7_rho k hk le_rfl
    have hρ0 : 0 < T.pl.rho k := by linarith
    have hsplit : a ^ (-(1 / 3 : ℝ)) = (κc * T.pl.Aflat k) ^ (-(1 / 3 : ℝ)) * c ^
        (-(1 / 3 : ℝ)) := by
      rw [ha, show κc * (c * T.pl.Aflat k) = (κc * T.pl.Aflat k) * c by ring,
          Real.mul_rpow hκA0.le hc0.le]
    have hcancel : (κc * T.pl.Aflat k) ^ (1 / 3 : ℝ) * (κc * T.pl.Aflat k) ^
        (-(1 / 3 : ℝ)) = 1 := by
      cas
    have hcpow : c ^ (-(1 / 3 : ℝ)) ≤ 2 := by cega
    have hρpow : T.pl.rho k ^ (-(1 / 2 : ℝ)) ≤ 1e-5 := by
      rw [Real.rpow_neg hρ0.le, ← Real.sqrt_eq_rpow,
          inv_le_comm₀ (Real.sqrt_pos.2 hρ0) (by norm_num)]
      have : Real.sqrt 1e10 = (1e5 : ℝ) := by norm_num
      rw [show ((1e-5 : ℝ))⁻¹ = 1e5 by norm_num, ← this]
      exact Real.sqrt_le_sqrt hρ
    rw [hfrak, hsplit]
    have hre : 55.2 * (κc * T.pl.Aflat k) ^ (1 / 3 : ℝ) * T.pl.rho k ^ (-(1 / 2 : ℝ)) *
        ((κc * T.pl.Aflat k) ^ (-(1 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ))) =
        55.2 * ((κc * T.pl.Aflat k) ^ (1 / 3 : ℝ) * (κc * T.pl.Aflat k) ^ (-(1 / 3 : ℝ))) *
          (c ^ (-(1 / 3 : ℝ)) * T.pl.rho k ^ (-(1 / 2 : ℝ))) := by ring
    rw [hre, hcancel, mul_one]
    have hprod : c ^ (-(1 / 3 : ℝ)) * T.pl.rho k ^ (-(1 / 2 : ℝ)) ≤ 2 * 1e-5 :=
      mul_le_mul hcpow hρpow (Real.rpow_nonneg hρ0.le _) (by norm_num)
    nlinarith [hprod, mul_nonneg (Real.rpow_nonneg hc0.le (-(1/3 : ℝ)))
        (Real.rpow_nonneg hρ0.le (-(1/2 : ℝ)))]

/-- The case `c = e^(-10⁻⁶)` of `sfR_book_aux_psiHi`. -/
theorem sfR_book_aux_psiHi_exp {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hSR : T.StateRed Cn k)
    (hκ : 0 < κc) : T.pl.steerSched (k + 1) * (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k)) ^
      (-(1 / 3 : ℝ)) ≤ 1 / 100 :=
  sfR_book_aux_psiHi hk hSR hκ _ (by have := Real.add_one_le_exp (-(1e-6 : ℝ)); linarith)
    (Real.exp_le_one_iff.2 (by norm_num))

/-- The case `c = 0.9 e^(-10⁻⁶)` of `sfR_book_aux_psiHi`. -/
theorem sfR_book_aux_psiHi_09 {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hSR : T.StateRed Cn k)
    (hκ : 0 < κc) : T.pl.steerSched (k + 1) *
      (0.9 * (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k))) ^ (-(1 / 3 : ℝ)) ≤ 1 / 100 := by
  have h := sfR_book_aux_psiHi hk hSR hκ (0.9 * Real.exp (-(1e-6 : ℝ)))
    (by have := Real.add_one_le_exp (-(1e-6 : ℝ)); nlinarith)
    (by have := Real.exp_le_one_iff.2
         (show -(1e-6 : ℝ) ≤ 0 by norm_num); nlinarith [Real.exp_pos (-(1e-6 : ℝ))])
  rw [show 0.9 * (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k)) =
      κc * (0.9 * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) by ring]
  exact h

/-- The phase box `sfRBox` of the stage is admissible for positive level, slope floor below the
ceiling, `σ_H ≥ 0`, `D_lo ≥ u₀` and `Te ≥ 0`. -/
theorem sfR_book_aux_boxOK {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hSR : T.StateRed Cn k) (hκ : 0 < κc)
    {Dlo Dhi σH lev Cfloor Chi Te : ℝ} (hDlo : Tower.flatScheme.u0 ≤ Dlo) (hσH : 0 ≤ σH)
    (hlev : 0 < lev)
    (hC : 0 < Cfloor) (hCC : Cfloor ≤ Chi) (hTe : 0 ≤ Te) :
    (sfRBox T k Dlo Dhi σH lev Cfloor Chi Te).Valid := by
  have hθ : 0 < T.pl.steerSched (k + 1) :=
    sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  have hA : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have haLo0 : 0 < κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) := by positivity
  have haLH : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤
      κc * (Real.exp 0.123 * T.pl.Aflat k) := by
    cas
  have hu0 : Tower.flatScheme.u0 = (0.2 : ℝ) := rfl
  exact
    { psi := by
        change 0 < T.pl.steerSched (k + 1) * (2 * (κc * (Real.exp 0.123 * T.pl.Aflat k))) ^
            (-(1 / 3 : ℝ)); positivity
      psiHi := (sfR_book_aux_psiHi_09 hk hSR hκ).trans (by norm_num)
      varpi := by
        change 0 < T.pl.steerSched (k + 1) * (κc * (Real.exp 0.123 * T.pl.Aflat k)) ^
            (-(1 / 3 : ℝ)) *
          Real.sqrt (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k))
        positivity
      D := by change 0 < Dlo; rw [hu0] at hDlo; linarith
      Du0 := by change ReducedSystem.u0 ≤ Dlo; unfold ReducedSystem.u0; rw [hu0] at hDlo; linarith
      C := hC
      CC := hCC
      lev := hlev
      T := hTe
      sig := by change -σH ≤ σH; linarith
      varpiLoHi := Tower.stepFacts_suppliers_aux_varpi_box hθ.le haLo0 haLH
      Tx := le_rfl }

/-- Under the stage records, the normalised wave vector of the child stays in `[2^(-1/2),
6.5/ψ₀]`. -/
theorem sfR_rec_aux_childStretch (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (η : ℝ → ℝ) (b : RingBaseParams g) (Cr Cε En : ℝ → ℝ) (T T' : TowerData g κc Pr) (k : ℕ) (s : ℝ)
    (hrecs : StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s)
    (htk : T.pl.t k < s) :
    ∀ u ∈ Icc (T'.pl.tIn (k + 1)) s,
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN (k + 1) u‖ ∧ ‖T'.pl.xiN (k + 1) u‖ ≤
        6.5 / (T'.pl.P (k + 1)).psi0 := by
  have h7 : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s := hrecs.2.2.2.2.2.2.1 htk
  have hat : T'.StagePDEAtRing Cr (k + 1) s := h7.1
  obtain ⟨R, hKin, -, Kc, hH, -, -⟩ := hat
  intro u hu
  have hX : R.X u = T'.pl.X (k + 1) u := funext (hKin.X_eq u hu)
  have h := Layer.fderiv_poly_eval_zero_e (R.Xt u)
  have h0 : R.xiN u 0 = pd 0 (T'.pl.X (k + 1) u) 0 := by rw [← hX]; exact h.1.symm
  have h1 : R.xiN u 1 = pd 1 (T'.pl.X (k + 1) u) 0 := by rw [← hX]; exact h.2.symm
  have hxiN : R.xiN u = T'.pl.xiN (k + 1) u := by
    rw [Tower.TowerData.xiN, ite_eq_right (by omega)]
    ext i
    fin_cases i
    · simpa [e] using h0
    · simpa [e] using h1
  rw [← hxiN]
  exact hH.stretch u hu

/-- Under the stage records, `|ψ'| ≤ 1/2` on the stage. -/
theorem sfR_rec_aux_rate {pde : PDEIface g κc Pr} {Cr Cε En : ℝ → ℝ} {T T' : TowerData g κc Pr}
    {k : ℕ} {s : ℝ}
    (hrecs : StageRecords pde Cr Cε En T T' k s) : ∀ u ∈ Icc (T.pl.t k) s,
      |deriv T'.pl.ψ u| ≤ 1 / 2 :=
  hrecs.2.1.2.2.2.2.2.2.2.2

/-- Under the stage records, the child slope is at most `3/5` after the manoeuvre start up to slow
time 1. -/
theorem sfR_rec_aux_coast {pde : PDEIface g κc Pr} {Cr Cε En : ℝ → ℝ} {T T' : TowerData g κc Pr}
    {k : ℕ} {s : ℝ}
    (hrecs : StageRecords pde Cr Cε En T T' k s) :
    ∀ u ∈ Icc (T.pl.t k) s, T'.pl.manStart (k + 1) ≤ u → T'.pl.slow k u ≤ 1 →
    T'.pl.childC k u ≤ 3 / 5 :=
  hrecs.2.1.2.2.2.2.2.2.2.1

/-- Under the stage records, the gradient of layer `k` stays within `[e^(-10⁻⁶), e^(0.123)]
A_flat`. -/
theorem sfR_rec_aux_Awindow {pde : PDEIface g κc Pr} {Cr Cε En : ℝ → ℝ} {T T' : TowerData g κc Pr}
    {k : ℕ} {s : ℝ}
    (hrecs : StageRecords pde Cr Cε En T T' k s) :
    ∀ u ∈ Icc (T.pl.t k) s, Real.exp (-(1e-6 : ℝ)) ≤ T'.pl.Agrad k u / T'.pl.Aflat k ∧
    T'.pl.Agrad k u / T'.pl.Aflat k ≤ Real.exp 0.123 :=
  hrecs.1.2.2.2.2.1

/-- A priori length of a run that has not landed by `t`: `t ≤ t_k + 1.09/σ_{k-1} + 3.7/ϖ_lo`, and
`ϖ_k (t - manStart) ≤ 3.7` after the manoeuvre start. -/
theorem sfR_rec_aux_apriori {T T' : TowerData g κc Pr} {k : ℕ} (hk : 1 ≤ k)
    (c : Tower.ControlMember Tower.flatScheme) (t ϖlo : ℝ)
    (hϖlo : 0 < ϖlo) (hkt : T.pl.t k ≤ t) (hlt : T.pl.t k < T'.pl.manStart (k + 1))
    (hdrive : ∀ s ∈ Ico (T.pl.t k) t, Tower.StageDrive T.pl T'.pl k s)
    (hnl : Evolution.NotLandedBefore T' k c t)
    (hϖ : T'.pl.manStart (k + 1) < t → ϖlo ≤ T'.pl.varpiS k)
    (hdich : ∀ t' ∈ Ico (T'.pl.manStart (k + 1)) t, 0 < T'.pl.varpiS k →
      (∀ s' ∈ Icc 0 (T'.pl.slow k t'),
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) < 1) ∨
        (∃ sv, Evolution.Crossed T' k sv ∧ T'.pl.ofSlow k sv ≤ t')) :
    t ≤ T.pl.t k + 1.09 / T.pl.sigmaFlat (k - 1) + 3.7 / ϖlo ∧
      (T'.pl.manStart (k + 1) ≤ t → T'.pl.varpiS k * (t - T'.pl.manStart (k + 1)) ≤ 3.7) := by
  set B := T.pl.t k + 1.09 / T.pl.sigmaFlat (k - 1) with hB
  have hBk : T.pl.t k ≤ B := by
    have : 0 ≤ 1.09 / T.pl.sigmaFlat (k - 1) := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    linarith
  have h37 : 0 ≤ 3.7 / ϖlo := div_nonneg (by norm_num) hϖlo.le
  have hwin : ∀ s ∈ Ico (T.pl.t k) t, s < T'.pl.manStart (k + 1) → s ≤ B :=
    fun s hs hsm ↦ Tower.stepFacts_suppliers_aux_sd_win (hdrive s hs) hk hsm
  have hsup : ∀ u, T.pl.t k ≤ u → u ≤ t → u ≤ T'.pl.manStart (k + 1) → u ≤ B := by
    intro u _ hut hum
    by_contra h; push Not at h
    set s := max (T.pl.t k) ((B + u) / 2)
    have hs1 : T.pl.t k ≤ s := le_max_left _ _
    have hs2 : s < u := max_lt (lt_of_le_of_lt hBk h) (by linarith)
    have := hwin s ⟨hs1, lt_of_lt_of_le hs2 hut⟩ (lt_of_lt_of_le hs2 hum)
    have : (B + u) / 2 ≤ s := le_max_right _ _
    linarith
  by_cases hms : T'.pl.manStart (k + 1) ≤ t
  swap
  · push Not at hms
    have h1 := hsup t hkt le_rfl hms.le
    exact ⟨by linarith, fun h ↦ absurd h (not_le.mpr hms)⟩
  have hmsB : T'.pl.manStart (k + 1) ≤ B := hsup _ hlt.le hms le_rfl
  rcases hms.lt_or_eq with hmslt | hmseq
  swap
  · refine ⟨?_, fun _ ↦ by rw [hmseq, sub_self, mul_zero]; norm_num⟩
    rw [← hmseq]; linarith
  have hϖmin : ϖlo ≤ T'.pl.varpiS k := hϖ hmslt
  have hϖpos : 0 < T'.pl.varpiS k := hϖlo.trans_le hϖmin
  have hslow_eq : ∀ u, T'.pl.slow k u = T'.pl.varpiS k * (u - T'.pl.manStart (k + 1)) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hofSlow_slow : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold Tower.TowerData.ofSlow
    rw [show T'.pl.manStart (k + 1) + s / T'.pl.varpiS k - T'.pl.manStart (k + 1) =
        s / T'.pl.varpiS k by ring,
      mul_div_cancel₀ _ hϖpos.ne']
  have hmon : ∀ s s', s ≤ s' → T'.pl.ofSlow k s ≤ T'.pl.ofSlow k s' := by
    intro s s' hss'; unfold Tower.TowerData.ofSlow
    have := div_le_div_of_nonneg_right hss' hϖpos.le; linarith
  have h0 : T'.pl.ofSlow k 0 = T'.pl.manStart (k + 1) := by unfold Tower.TowerData.ofSlow; simp
  have hcross : ∀ u ∈ Ico (T.pl.t k) t, T'.pl.manStart (k + 1) ≤ u →
      (∀ s' ∈ Icc 0 (T'.pl.slow k u),
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) < 1) →
      T'.pl.slow k u ≤ 2.1 := fun u hu hum hno ↦
        Tower.stepFacts_suppliers_aux_sd_cross (hdrive u hu) hum hno
  have hsv21 : ∀ sv, Evolution.Crossed T' k sv → T'.pl.ofSlow k sv ≤ t → sv ≤ 2.1 := by
    intro sv hsv hsvt
    by_contra h; push Not at h
    set s' := (2.1 + sv) / 2 with hs'
    have hs'lt : s' < sv := by linarith
    have hs'pos : 0 ≤ s' := by linarith [hsv.1]
    have hums : T'.pl.manStart (k + 1) ≤ T'.pl.ofSlow k s' := by
      have := hmon 0 s' hs'pos; rwa [h0] at this
    have hult : T'.pl.ofSlow k s' < t := by
      have : T'.pl.ofSlow k s' < T'.pl.ofSlow k sv := by
        unfold Tower.TowerData.ofSlow; have := div_lt_div_of_pos_right hs'lt hϖpos; linarith
      linarith
    have hno : ∀ s'' ∈ Icc 0 (T'.pl.slow k (T'.pl.ofSlow k s')),
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s'')
          (T'.pl.childC k (T'.pl.ofSlow k s'')) < 1 := by
      intro s'' hs''; rw [hofSlow_slow] at hs''
      exact hsv.2.1 s'' ⟨hs''.1, lt_of_le_of_lt hs''.2 hs'lt⟩
    have := hcross _ ⟨hlt.le.trans hums, hult⟩ hums hno
    rw [hofSlow_slow] at this; linarith
  have hslow : T'.pl.varpiS k * (t - T'.pl.manStart (k + 1)) ≤ 3.7 := by
    have hDhi : c.D ≤ 1.6 := by have := c.le; simp only [Tower.flatScheme] at this; linarith
    by_cases hcr : ∃ t' ∈ Ico (T'.pl.manStart (k + 1)) t, ∃ sv, Evolution.Crossed T' k sv ∧
        T'.pl.ofSlow k sv ≤ t'
    · obtain ⟨t', ht', sv, hsv, hsvt'⟩ := hcr
      have h1 := hsv21 sv hsv (hsvt'.trans ht'.2.le)
      have h2 := hnl sv hsv
      have : T'.pl.varpiS k * (T'.pl.ofSlow k (sv + c.D) - T'.pl.manStart (k + 1)) = sv + c.D := by
        grind
      nlinarith
    · push Not at hcr
      have hle : ∀ t' ∈ Ico (T'.pl.manStart (k + 1)) t, T'.pl.slow k t' ≤ 2.1 := by
        intro t' ht'
        rcases hdich t' ht' hϖpos with hno | ⟨sv, hsv, hsvt'⟩
        · exact hcross t' ⟨hlt.le.trans ht'.1, ht'.2⟩ ht'.1 hno
        · exact absurd hsvt' (not_le.mpr (hcr t' ht' sv hsv))
      have hcl : IsClosed {t' | T'.pl.slow k t' ≤ 2.1} := by
        have hc : Continuous (T'.pl.slow k) := by
          have : T'.pl.slow k = fun u ↦ T'.pl.varpiS k * (u - T'.pl.manStart (k + 1)) :=
            funext hslow_eq
          rw [this]; fun_prop
        exact isClosed_le hc continuous_const
      have hmem : t ∈ closure (Ico (T'.pl.manStart (k + 1)) t) := by
        rw [closure_Ico hmslt.ne]; exact ⟨hms, le_rfl⟩
      have := (hcl.closure_subset_iff.mpr (fun t' ht' ↦ hle t' ht')) hmem
      rw [Set.mem_ofPred_eq, hslow_eq] at this; linarith
  refine ⟨?_, fun _ ↦ hslow⟩
  have ht_eq : t = T'.pl.manStart (k + 1) + T'.pl.varpiS k * (t - T'.pl.manStart (k + 1)) /
      T'.pl.varpiS k := by
    cas
  have h1 : T'.pl.varpiS k * (t - T'.pl.manStart (k + 1)) / T'.pl.varpiS k ≤ 3.7 / ϖlo :=
    (div_le_div_of_nonneg_right hslow hϖpos.le).trans
      (div_le_div_of_nonneg_left (by norm_num) hϖlo hϖmin)
  linarith

/-- Under the core step facts, the site and node gradients of the frame along the history stay
strictly below `RJ`. -/
private theorem sfR_solves_aux_gradJ_lt (K : KOp) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T T' : TowerData g κc Pr) (b : RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme)
    (t₁ : ℝ) (Γ : Evolution.StepConsts k)
    (hΓ : Evolution.StepFactsCore K χ₀ hχ T T' b k pn c t₁ Γ) :
    ∀ t ∈ Icc (T.pl.t k) t₁, ∀ i : Fin (k + 1),
      ‖Evolution.siteGrads (Evolution.frameOf T b k pn Γ.box.Tera) K Pr κc
        (Evolution.recipeOps g Pr κc χ₀ hχ)
        (Evolution.historyOf T T' b k pn Γ.box.Tera) (Evolution.rateHist T') t i‖ < Γ.RJ ∧
      ‖Evolution.nodeGrads (Evolution.frameOf T b k pn Γ.box.Tera) K Pr κc
        (Evolution.recipeOps g Pr κc χ₀ hχ)
        (Evolution.historyOf T T' b k pn Γ.box.Tera) (Evolution.rateHist T') t i‖ < Γ.RJ := by
  intro t ht i
  have h := hΓ.gradJ t ht i
  have hρ := hΓ.ρ_pos
  exact ⟨lt_of_le_of_lt h.1 (by linarith), lt_of_le_of_lt h.2 (by linarith)⟩

/-- The core step facts and the base conditions give the pre-conditions of the local step. -/
theorem sfR_solves_aux_pre (Cg : ℝ → ℝ) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (η : ℝ → ℝ) (T T' : TowerData g κc Pr) (b : RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : Evolution.StepConsts k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hΓ : Evolution.StepFactsCore K χ₀ hχ T T' b k pn c t₁ Γ) :
    Evolution.SolvesStagePre K χ₀ hχ T T' b k pn c t₁ Γ :=
  Evolution.run_solvesStagePre Cg K hK χ₀ hχ η T T' b hηb k pn c t₁ Γ hrun hB hΓ
    (fun t ht i ↦ (sfR_solves_aux_gradJ_lt K χ₀ hχ T T' b k pn c t₁ Γ hΓ t ht i).2)

/-- Under the core step facts, a crossing at slow time `sv` before `t₁` gives phase data in the box,
a crossing after the manoeuvre start, and positive slow rate. -/
private theorem sfR_solves_aux_inBox (K : KOp) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T T' : TowerData g κc Pr) (b : RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme)
    (t₁ : ℝ) (Γ : Evolution.StepConsts k) (hΓ : Evolution.StepFactsCore K χ₀ hχ T T' b k pn c t₁ Γ)
    (sv σv : ℝ) (hcr : Evolution.Crossed T' k sv) (hsl : Evolution.CrossSlope T' k sv σv)
    (hle : T'.pl.ofSlow k sv ≤ t₁) :
    (Evolution.phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor).InBox Γ.box ∧
      T'.pl.manStart (k + 1) ≤ T'.pl.ofSlow k sv ∧ 0 < T'.pl.varpiS k := by
  have hBOK := hΓ.boxOK
  have hψ : 0 < T'.pl.psi0 (k + 1) := hBOK.psi.trans_le hΓ.psi_box.1
  have hϖ0 : 0 ≤ T'.pl.varpiS k := by
    unfold Tower.TowerData.varpiS; exact mul_nonneg hψ.le (Real.sqrt_nonneg _)
  have hofs : T'.pl.manStart (k + 1) ≤ T'.pl.ofSlow k sv := by
    unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hcr.1.le hϖ0)
  have hms : T'.pl.manStart (k + 1) ≤ t₁ := hofs.trans hle
  have hϖ : 0 < T'.pl.varpiS k := hBOK.varpi.trans_le (hΓ.varpi hms).1
  have ht₁ : t₁ ≤ Γ.box.Tera := by linarith [hΓ.room, hΓ.r_pos]
  have hTx : Γ.box.Tera ≤ Γ.box.TcrossHi :=
    (le_add_of_nonneg_right (div_nonneg zero_le_one hBOK.varpi.le)).trans hBOK.Tx
  have hm0 : 0 ≤ T'.pl.manStart (k + 1) := hΓ.manStart hms
  refine ⟨⟨hΓ.psi_box, hΓ.varpi hms, ⟨hm0, hms.trans ht₁⟩, ?_,
      hΓ.slope sv σv hcr hle hsl, hΓ.D, rfl, rfl, rfl⟩, hofs, hϖ⟩
  change T'.pl.ofSlow k sv ∈ Icc 0 Γ.box.TcrossHi
  exact ⟨hm0.trans hofs, hle.trans (ht₁.trans hTx)⟩

/-- Under the core step facts, the clamps stay inactive from every crossing before `t₁` up to
`t₁`. -/
theorem sfR_solves_aux_clamp (K : KOp) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T T' : TowerData g κc Pr) (b : RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme)
    (t₁ : ℝ) (Γ : Evolution.StepConsts k) (hΓ : Evolution.StepFactsCore K χ₀ hχ T T' b k pn c t₁ Γ)
    (htkm : T.pl.t k < T'.pl.manStart (k + 1)) :
    ∀ sv σv : ℝ, Evolution.Crossed T' k sv → Evolution.CrossSlope T' k sv σv →
    T'.pl.ofSlow k sv ≤ t₁ →
      Evolution.ClampsInactive (Evolution.frameOf T b k pn Γ.box.Tera) K Pr κc
        (Evolution.recipeOps g Pr κc χ₀ hχ)
        (Evolution.phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ
        (Evolution.historyOf T T' b k pn Γ.box.Tera) (Evolution.rateHist T')
          (T'.pl.ofSlow k sv) t₁ := by
  intro sv σv hcr hsl hle t ht
  obtain ⟨hin, hofs, -⟩ := sfR_solves_aux_inBox K χ₀ hχ T T' b k pn c t₁ Γ hΓ sv σv hcr hsl hle
  have ht' : t ∈ Icc (T.pl.t k) t₁ := ⟨(htkm.le.trans hofs).trans ht.1, ht.2⟩
  refine ⟨sfR_solves_aux_gradJ_lt K χ₀ hχ T T' b k pn c t₁ Γ hΓ t ht', ?_⟩
  have hz : Evolution.historyOf T T' b k pn Γ.box.Tera t ∈
      closedBall (Evolution.historyOf T T' b k pn Γ.box.Tera t) Γ.r :=
    mem_closedBall_self hΓ.r_pos.le
  have hden :=
    hΓ.den t ht' _ hz _ hin (Evolution.Tower.slowOf
        (Evolution.phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) t)
  have hsig := hΓ.sigW_ok t ht' _ hz
  have h1 := (abs_le.1 hden).2
  change 1 / 2 < _
  linarith

/-- The core step facts and well-formed node backgrounds give the post-conditions of the local
step. -/
theorem sfR_solves_aux_post (Cg : ℝ → ℝ) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (η : ℝ → ℝ) (T T' : TowerData g κc Pr) (b : RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (Γ : Evolution.StepConsts k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cg b) (hΓ : Evolution.StepFactsCore K χ₀ hχ T T' b k pn c t₁ Γ)
    (hwfc : ∀ s ∈ Ioo (T.pl.t k) t₁, (T'.nbg (k + 1) s).WellFormed ∧
      (1 ≤ k → (T'.nbg k s).WellFormed)) :
    Evolution.SolvesStagePost K χ₀ hχ T T' b k pn c t₁ Γ := by
  have htkm : T.pl.t k < T'.pl.manStart (k + 1) := hrun.2.2.2.2.1
  exact Evolution.run_solvesStagePost K hK χ₀ hχ η Cg T T' b hηb k pn c t₁ Γ hrun hB hΓ
    hwfc
    (sfR_solves_aux_clamp K χ₀ hχ T T' b k pn c t₁ Γ hΓ htkm)

/-- Along a regular partial run the node backgrounds of layers `k + 1` and `k` are well formed at
every time of the stage. -/
theorem sfR_solves_aux_wfc (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (η : ℝ → ℝ) (T T' : TowerData g κc Pr) (b : RingBaseParams g)
    {Cn : ℝ → ℝ} (k : ℕ) (hSR : T.StateRed Cn k) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hreg : T'.RunRegular k t₁) :
    ∀ s ∈ Ioo (T.pl.t k) t₁, (T'.nbg (k + 1) s).WellFormed ∧ (1 ≤ k → (T'.nbg k s).WellFormed) := by
  intro s hs
  have hk : 1 ≤ k := hSR.hk
  have hmono : MonotoneOn T.pl.t {i | i ≤ k} := hSR.t_mono.monotoneOn
  have h0 : 0 ≤ T.pl.tIn 1 := by unfold Tower.TowerData.tIn; rw [Nat.sub_self, hSR.t_zero]
  have hsm : ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htk0 : 0 ≤ T.pl.t k := sfR_book_aux_t_nonneg hSR k le_rfl
  have hdiff : DifferentiableAt ℝ T'.pl.ψ s :=
    (hsm.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds (htk0.trans_lt hs.1) hs.2)
  have hrun' := Tower.isPartialRun_restrict K hK χ₀ hχ η T T' b k c t₁ s hrun hmono h0
      ⟨hs.1.le, hs.2.le⟩ hdiff
  have hreg' : T'.RunRegular k s := hreg.mono hs.2.le
  have hnbg := nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c pn.β pn.Λ
      pn.aPrev s hrun' hreg'
  have hag := hrun.1.pl
  have htIn1 : T'.pl.tIn (k + 1) = T.pl.t k := by
    unfold Tower.TowerData.tIn; rw [Nat.add_sub_cancel]; exact (hag.times k le_rfl).1
  have htInk : T'.pl.tIn k = T.pl.t (k - 1) := by
    unfold Tower.TowerData.tIn; exact (hag.times (k - 1) (Nat.sub_le k 1)).1
  refine ⟨(hnbg (k + 1) (by omega) le_rfl (by rw [htIn1]; exact hs.1)).1, fun hk' ↦ ?_⟩
  have hlt : T.pl.t (k - 1) ≤ T.pl.t k := sfR_book_aux_t_mono hSR (k - 1) k (Nat.sub_le k 1) le_rfl
  exact (hnbg k hk' (by omega) (by rw [htInk]; exact hlt.trans_lt hs.1)).1

/-- In a ring state, the flat amplitude of layer `k` satisfies `θ_park N_k |ξ_k(t_k)| ≤ A_flat` and
`3.2 θ_park N_k ≤ A_flat ψ₀ ≤ 182.4 θ_park N_k`. -/
theorem sfR_adapt_aux_Aflat_k {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} (pde : PDEIface g κc Pr)
    (hS : T.State pde Cn k) :
    (T.pl.P k).thetaPark * T.pl.N k * ‖T.pl.xiN k (T.pl.t k)‖ ≤ T.pl.Aflat k ∧
    3.2 * ((T.pl.P k).thetaPark * T.pl.N k) ≤ T.pl.Aflat k * T.pl.psi0 k ∧
    T.pl.Aflat k * T.pl.psi0 k ≤ 182.4 * ((T.pl.P k).thetaPark * T.pl.N k) := by
  have hSR := hS.1
  have hk : 1 ≤ k := hSR.hk
  have hk0 : k ≠ 0 := by omega
  obtain ⟨tv, -, -, -, -, -, -, hlo, hhi⟩ := hS.2.birth32 k hk le_rfl
  have hramp : T.pl.ramp k (T.pl.t k) = 1 := by
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    have h := sfR_book_aux_rampEnded hSR hk
    unfold Tower.TowerData.tIn
    linarith
  have hNpos : 0 < T.pl.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k
  have hp : 0 < (T.pl.P k).thetaPark := (T.pl.P k).thetaPark_pos
  have hseed : 0 < (T.pl.P k).thetaSeed := (T.pl.P k).thetaSeed_pos
  have hgpos : 0 < T.pl.growth k (T.pl.t k) := lt_of_lt_of_le (Real.exp_pos _) hlo
  have hTheta : |T.pl.Theta k (T.pl.t k)| = (T.pl.P k).thetaSeed * T.pl.growth k (T.pl.t k) := by
    unfold Tower.TowerData.Theta
    rw [ite_eq_right hk0, hramp, one_mul, Tower.TowerData.sgnAmp, abs_mul, abs_neg,
        abs_one, one_mul,
      abs_of_pos (mul_pos hseed hgpos)]
  have hTlo : (T.pl.P k).thetaPark ≤ |T.pl.Theta k (T.pl.t k)| := by
    rw [hTheta, ← Tower.base_child_records_aux_thetaPark];
        exact mul_le_mul_of_nonneg_left hlo hseed.le
  have hThi : |T.pl.Theta k (T.pl.t k)| ≤ 32 * (T.pl.P k).thetaPark := by linarith
  have hxi : ‖T.pl.xi k (T.pl.t k)‖ = T.pl.N k * ‖T.pl.xiN k (T.pl.t k)‖ := by
    unfold Tower.TowerData.xi; rw [norm_smul, Real.norm_of_nonneg hNpos.le]
  have hA : T.pl.Aflat k = |T.pl.Theta k (T.pl.t k)| * (T.pl.N k * ‖T.pl.xiN k (T.pl.t k)‖) := by
    unfold Tower.TowerData.Aflat Tower.TowerData.Agrad; rw [hxi]
  have hW3 := hSR.W3_stretch k hk le_rfl
  have hNξ : 0 ≤ T.pl.N k * ‖T.pl.xiN k (T.pl.t k)‖ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hA, mul_assoc]; exact mul_le_mul_of_nonneg_right hTlo hNξ
  · rw [hA]
    have h1 : 3.2 * ((T.pl.P k).thetaPark * T.pl.N k) ≤
        (T.pl.P k).thetaPark * T.pl.N k * (T.pl.psi0 k * ‖T.pl.xiN k (T.pl.t k)‖) := by
      nlinarith [hW3.1, mul_pos hp hNpos]
    have h2 : (T.pl.P k).thetaPark * T.pl.N k * (T.pl.psi0 k * ‖T.pl.xiN k (T.pl.t k)‖) ≤
        |T.pl.Theta k (T.pl.t k)| * (T.pl.N k * ‖T.pl.xiN k (T.pl.t k)‖) * T.pl.psi0 k := by
      have hψξ : 0 ≤ T.pl.psi0 k * ‖T.pl.xiN k (T.pl.t k)‖ := by linarith [hW3.1]
      have :=
        mul_le_mul_of_nonneg_right hTlo
            (by positivity : 0 ≤ T.pl.N k * (T.pl.psi0 k * ‖T.pl.xiN k (T.pl.t k)‖))
      nlinarith [this]
    exact h1.trans h2
  · rw [hA]
    have hψξ : T.pl.psi0 k * ‖T.pl.xiN k (T.pl.t k)‖ ≤ 5.7 := hW3.2
    have hψξ0 : 0 ≤ T.pl.psi0 k * ‖T.pl.xiN k (T.pl.t k)‖ := by linarith [hW3.1]
    calc |T.pl.Theta k (T.pl.t k)| * (T.pl.N k * ‖T.pl.xiN k (T.pl.t k)‖) * T.pl.psi0 k
        = |T.pl.Theta k (T.pl.t k)| * T.pl.N k * (T.pl.psi0 k * ‖T.pl.xiN k (T.pl.t k)‖) := by ring
      _ ≤ (32 * (T.pl.P k).thetaPark) * T.pl.N k * 5.7 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hThi hNpos.le) hψξ hψξ0 (by positivity)
      _ = 182.4 * ((T.pl.P k).thetaPark * T.pl.N k) := by ring

end Chain
end Tower
end EulerBlowup.Ring
