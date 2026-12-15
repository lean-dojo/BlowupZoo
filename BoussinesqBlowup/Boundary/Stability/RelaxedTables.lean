/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.Margins
public import BoussinesqBlowup.Boundary.Stability.NonlinearSupBounds
import BoussinesqBlowup.Boundary.Stability.NonlinearTables
import Upstream.PDEAtlas.Analysis.Integration.EnvelopeBudget

/-!
# The nonlinear tables for coefficients above their group bounds

## Motivation

The hypotheses on the nonlinear tables are stated for coefficients of the modes within their
bounds `c_m E_*`. Do they still hold, with which loss, when the coefficients exceed the bounds
by a factor `q` close to one? This module proves that they hold for relaxed budgets, with the
loss `q` or `q²` (step 4 of the outline, the bootstrap; the case `q > 1` is used by the
bootstrap of 3D Euler, the Boussinesq bootstrap has `q = 1`; question `bb-steps`).

## The idea

The hypotheses on the nonlinear tables (`NonlinearTableCertificates`,
`FiniteRankNonlinearCertificates`, `NonlinearHolderCertificates`) are stated for a finite-rank part
whose coefficients obey the group bounds `|a_m| ≤ c_m E_*` of Part I (5.89). The coefficients of
the 3D Euler split exceed these bounds by `O(δ)` relative to them (Part I, Section 6.4): they obey
`|a_m| ≤ q c_m E_*` with `q = 1 + O(δ)`. This module states the hypotheses for such a state. The
tables that are linear in the finite-rank part (its values, derivatives, strain flow, the velocity
of its stream) and the tables built from them by the formulas of `Interfaces/NonlinearTables.lean`
grow at most by the factor `q`; the tables of the finite-rank nonlinearity `N_{Ŵ₂}`, a product of
the combined velocity and `Ŵ₂`, grow by `q²`. The other inputs (the velocity remainder of `ω₁`,
the functionals `aᵢ(ω₁)` of the velocity approximation, the Poisson error, the strain bound and
the fixed local residual) do not involve the coefficients. The shared residual allowance grows
by `q` to cover its evolving part. All tables are
nonnegative, so the relaxed formulas are at most `q` (resp. `q²`) times the original ones.

## Main results

* `NonlinearTableBudget.scale`, `FiniteRankNonlinearBudget.scale`: all tables multiplied by `q`
  (constructions).
* `ForcingBudget.relax`, `NonlinearHolderBudget.relax`: the state tables multiplied by `q`, the
  tables of `N_{Ŵ₂}` by `q²`, and the shared two-point residual allowance by `q` (constructions).
* `Certificates.nonlinearTables_relax` and
  `Certificates.nonlinearHolder_relax`: the three hypotheses for the relaxed budgets, with the
  stability tables of `Budgets.scaleNonlinear` for the factor `q²` (all profiles, data and
  budgets with the bundle `Certificates P D B`, all `q ≥ 1`).
* `ForcingBudget.Dominates.scaleState_of_relax`: domination by the relaxed forcing budget gives
  domination by `ForcingBudget.scaleState (q²)` (all nonnegative forcing budgets).
* `ForcingBudget.Dominates.scaleState_mono`: domination by `ForcingBudget.scaleState s` is
  monotone in `s > 0` (all forcing budgets, points of the quadrant).
* `ForcingBudget.strainTransportBound_relax`: the transport bound of the relaxed forcing budget
  is `q` times that of the budget.
* `StrainBounds.joint_relax_le`: the nonlinear strain budget for the relaxed forcing
  budget is at most `q² N_k` (all data with the hypothesis `StrainBounds`, nonnegative
  forcing budgets with nonnegative strain-free ratio tables).

## Relations

The formulas of the envelopes are defined in `Interfaces/NonlinearTables.lean` and the budgets in
`Interfaces/NonlinearBudget.lean` and `Interfaces/ForcingBounds.lean`. The scaled stability
tables `Budgets.scaleNonlinear` are from `Stability/Margins.lean`, `ForcingBudget.scaleState` from
`Stability/WeightedForcing.lean`, and the nonnegativity of the tables of the bundle from
`Stability/BudgetNonneg.lean`. Each of the three theorems for the bundle is proved field by
field from the lemmas `..._relax_le` of this module on the envelopes.

`Stability/SplitNonlinearBounds.lean` states the facts of the nonlinear tables along a split
with the scaled budgets. For 3D Euler, `EulerBlowup/Boundary/Stability/PlanarTables.lean` and
`EulerBlowup/Boundary/Stability/FarXiForcing.lean` use the three theorems,
`EulerBlowup/Boundary/Stability/StrainForcingEstimate.lean` uses
`StrainBounds.joint_relax_le`, and `EulerBlowup/Boundary/Stability/InnerInputs.lean`
uses `ForcingBudget.Dominates.scaleState_mono`.

## What stays open

The hypotheses of the bundle for the original budgets are hypotheses here. The relaxed budgets
do not satisfy the other hypotheses of the bundle in general. That the forcing of a state with
larger coefficients is within the relaxed tables is not proved in this module.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (5.89), (D.3), (D.14), Section 6.4.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set MeasureTheory

set_option linter.missingDocs true

/-! ### The relaxed budgets -/

/-- The tables of the finite-mode velocity and of the segment maxima multiplied by `q`. -/
def NonlinearTableBudget.scale (bn : NonlinearTableBudget) (q : ℝ) : NonlinearTableBudget where
  toNonlinearTableInput := {
    gradientMax := fun k x z ↦ q * bn.gradientMax k x z
    derivativeMax := fun j n x z ↦ q * bn.derivativeMax j n x z }
  finiteVelocity f x := q * bn.finiteVelocity f x
  finiteVelocityIncrement f x z := q * bn.finiteVelocityIncrement f x z
  strainFlowIncrement j x z := q * bn.strainFlowIncrement j x z

/-- The tables of the inputs of `N_{Ŵ₂}` multiplied by `q`. -/
def FiniteRankNonlinearBudget.scale (bw : FiniteRankNonlinearBudget) (q : ℝ) :
    FiniteRankNonlinearBudget where
  velocity l x := q * bw.velocity l x
  range j x := q * bw.range j x
  rangeDeriv j l x := q * bw.rangeDeriv j l x
  strainFlow j x := q * bw.strainFlow j x

/-- The forcing budget for coefficients at most `q` times their group bounds: the transport
ratios, the strain-free ratios, the strain-free gradient and the local residual operator
multiplied by `q`, the finite-rank nonlinearity by `q²`, the tables of the velocity remainder of
`ω₁` and of the Poisson error unchanged. -/
def ForcingBudget.relax (bf : ForcingBudget) (q : ℝ) : ForcingBudget where
  vorticityVelocity := bf.vorticityVelocity
  poissonVelocity := bf.poissonVelocity
  transportRatio j x := q * bf.transportRatio j x
  strainFreeRatio j x := q * bf.strainFreeRatio j x
  strainFreeGradient j x := q * bf.strainFreeGradient j x
  finiteRankNonlinear i x := q ^ 2 * bf.finiteRankNonlinear i x
  residualOperator i x := q * bf.residualOperator i x

/-- The nonlinear Hölder budget for coefficients at most `q` times their group bounds: the
transport, stretching, common residual and velocity-increment tables multiplied by `q`, and
the finite-rank table by `q²`. The physical profile is fixed. -/
def NonlinearHolderBudget.relax (bh : NonlinearHolderBudget) (q : ℝ) : NonlinearHolderBudget where
  transport j x z := q * bh.transport j x z
  stretch j x z := q * bh.stretch j x z
  finiteRank j x z := q ^ 2 * bh.finiteRank j x z
  residualPair j x z := q * bh.residualPair j x z
  velocityIncrement x z := q • bh.velocityIncrement x z

section Projections

variable (bn : NonlinearTableBudget) (bw : FiniteRankNonlinearBudget) (bf : ForcingBudget)
  (bh : NonlinearHolderBudget) (q : ℝ)

/-- The table `finiteVelocity` of the scaled budget is `q` times that of the budget. -/
@[simp] theorem NonlinearTableBudget.scale_finiteVelocity (f : VelocityComponent) (x : ℝ^2) :
    (bn.scale q).finiteVelocity f x = q * bn.finiteVelocity f x := rfl

/-- The table `finiteVelocityIncrement` of the scaled budget is `q` times that of the budget. -/
@[simp] theorem NonlinearTableBudget.scale_finiteVelocityIncrement (f : VelocityComponent)
    (x z : ℝ^2) :
    (bn.scale q).finiteVelocityIncrement f x z = q * bn.finiteVelocityIncrement f x z := rfl

/-- The table `strainFlowIncrement` of the scaled budget is `q` times that of the budget. -/
@[simp] theorem NonlinearTableBudget.scale_strainFlowIncrement (j : Fin 3) (x z : ℝ^2) :
    (bn.scale q).strainFlowIncrement j x z = q * bn.strainFlowIncrement j x z := rfl

/-- The table `gradientMax` of the scaled budget is `q` times that of the budget. -/
@[simp] theorem NonlinearTableBudget.scale_gradientMax (k : Fin 3) (x z : ℝ^2) :
    (bn.scale q).gradientMax k x z = q * bn.gradientMax k x z := rfl

/-- The table `derivativeMax` of the scaled budget is `q` times that of the budget. -/
@[simp] theorem NonlinearTableBudget.scale_derivativeMax (j : Fin 3) (n : Fin 2) (x z : ℝ^2) :
    (bn.scale q).derivativeMax j n x z = q * bn.derivativeMax j n x z := rfl

/-- The table `velocity` of the scaled budget of the inputs of `N_{Ŵ₂}` is `q` times that of the
budget. -/
@[simp] theorem FiniteRankNonlinearBudget.scale_velocity (l : Fin 2) (x : ℝ^2) :
    (bw.scale q).velocity l x = q * bw.velocity l x := rfl

/-- The table `range` of the scaled budget of the inputs of `N_{Ŵ₂}` is `q` times that of the
budget. -/
@[simp] theorem FiniteRankNonlinearBudget.scale_range (j : Fin 3) (x : ℝ^2) :
    (bw.scale q).range j x = q * bw.range j x := rfl

/-- The table `rangeDeriv` of the scaled budget of the inputs of `N_{Ŵ₂}` is `q` times that of the
budget. -/
@[simp] theorem FiniteRankNonlinearBudget.scale_rangeDeriv (j : Fin 3) (l : Fin 2) (x : ℝ^2) :
    (bw.scale q).rangeDeriv j l x = q * bw.rangeDeriv j l x := rfl

/-- The table `strainFlow` of the scaled budget of the inputs of `N_{Ŵ₂}` is `q` times that of the
budget. -/
@[simp] theorem FiniteRankNonlinearBudget.scale_strainFlow (j : Fin 3) (x : ℝ^2) :
    (bw.scale q).strainFlow j x = q * bw.strainFlow j x := rfl

/-- Relaxing a forcing budget does not change the table `vorticityVelocity` of the velocity
remainder of `ω₁`. -/
@[simp] theorem ForcingBudget.relax_vorticityVelocity :
    (bf.relax q).vorticityVelocity = bf.vorticityVelocity := rfl

/-- Relaxing a forcing budget does not change the table `poissonVelocity` of the Poisson error. -/
@[simp] theorem ForcingBudget.relax_poissonVelocity :
    (bf.relax q).poissonVelocity = bf.poissonVelocity := rfl

/-- The table `transportRatio` of the relaxed forcing budget is `q` times that of the budget. -/
@[simp] theorem ForcingBudget.relax_transportRatio (j : Fin 2) (x : ℝ^2) :
    (bf.relax q).transportRatio j x = q * bf.transportRatio j x := rfl

/-- The table `strainFreeRatio` of the relaxed forcing budget is `q` times that of the budget. -/
@[simp] theorem ForcingBudget.relax_strainFreeRatio (j : Fin 2) (x : ℝ^2) :
    (bf.relax q).strainFreeRatio j x = q * bf.strainFreeRatio j x := rfl

/-- The table `strainFreeGradient` of the relaxed forcing budget is `q` times that of the budget. -/
@[simp] theorem ForcingBudget.relax_strainFreeGradient (k : Fin 3) (x : ℝ^2) :
    (bf.relax q).strainFreeGradient k x = q * bf.strainFreeGradient k x := rfl

/-- The table `finiteRankNonlinear` of the relaxed forcing budget is `q²` times that of the budget.
-/
@[simp] theorem ForcingBudget.relax_finiteRankNonlinear (i : Fin 3) (x : ℝ^2) :
    (bf.relax q).finiteRankNonlinear i x = q ^ 2 * bf.finiteRankNonlinear i x := rfl

/-- The table `residualOperator` of the relaxed forcing budget is `q` times that of the budget. -/
@[simp] theorem ForcingBudget.relax_residualOperator (i : Fin 3) (x : ℝ^2) :
    (bf.relax q).residualOperator i x = q * bf.residualOperator i x := rfl

/-- Relaxing a forcing budget does not change the bound `remainderValue` of the weighted velocity
remainder: it is built from the tables `vorticityVelocity` and `poissonVelocity`, which the
relaxation leaves as they are. -/
@[simp] theorem ForcingBudget.relax_remainderValue :
    (bf.relax q).remainderValue = bf.remainderValue := rfl

/-- The table `transport` of the relaxed nonlinear Hölder budget is `q` times that of the budget. -/
@[simp] theorem NonlinearHolderBudget.relax_transport (j : Fin 3) (x z : ℝ^2) :
    (bh.relax q).transport j x z = q * bh.transport j x z := rfl

/-- The table `stretch` of the relaxed nonlinear Hölder budget is `q` times that of the budget. -/
@[simp] theorem NonlinearHolderBudget.relax_stretch (j : Fin 3) (x z : ℝ^2) :
    (bh.relax q).stretch j x z = q * bh.stretch j x z := rfl

/-- The table `finiteRank` of the relaxed nonlinear Hölder budget is `q²` times that of the budget.
-/
@[simp] theorem NonlinearHolderBudget.relax_finiteRank (j : Fin 3) (x z : ℝ^2) :
    (bh.relax q).finiteRank j x z = q ^ 2 * bh.finiteRank j x z := rfl

/-- Scaling the common budget by `q ≥ 1` covers the fixed profile and the relaxed response. -/
@[simp] theorem NonlinearHolderBudget.relax_residualPair (j : Fin 3) (x z : ℝ^2) :
    (bh.relax q).residualPair j x z = q * bh.residualPair j x z := rfl

/-- The table `velocityIncrement` of the relaxed nonlinear Hölder budget is `q` times that of the
budget. -/
@[simp] theorem NonlinearHolderBudget.relax_velocityIncrement (x z : ℝ^2) :
    (bh.relax q).velocityIncrement x z = q • bh.velocityIncrement x z := rfl

/-- Scaling the tables of the finite-mode velocity and of the segment maxima by `1` gives the budget
back. -/
@[simp] theorem NonlinearTableBudget.scale_one : bn.scale 1 = bn := by
  obtain ⟨⟨_, _⟩, _, _, _⟩ := bn
  simp [NonlinearTableBudget.scale]

/-- Scaling the tables of the inputs of `N_{Ŵ₂}` by `1` gives the budget back. -/
@[simp] theorem FiniteRankNonlinearBudget.scale_one : bw.scale 1 = bw := by
  cases bw; simp [FiniteRankNonlinearBudget.scale]

end Projections

/-! ### Elementary inequalities -/

/-- `A + q b ≤ q (A + b)` for `A ≥ 0` and `q ≥ 1`. -/
private theorem add_mul_le_mul_add {A b q : ℝ} (hA : 0 ≤ A) (hq : 1 ≤ q) :
    A + q * b ≤ q * (A + b) := by
  nlinarith

/-- `q ≤ q²` for `q ≥ 1`. -/
private theorem le_sq_of_one_le {q : ℝ} (hq : 1 ≤ q) : q ≤ q ^ 2 := by nlinarith

/-- **The product estimate with relaxed inputs**: if the inputs of the two factors are at most
`r` and `s` times nonnegative inputs, and are nonnegative, the product estimate is at most `r s`
times the original one. -/
theorem productBound_le_mul_mul {r s df fx fz dg gx gz df' fx' fz' dg' gx' gz' : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hdf' : 0 ≤ df') (hfx' : 0 ≤ fx') (hfz' : 0 ≤ fz')
    (hdg' : 0 ≤ dg') (hgx' : 0 ≤ gx') (hgz' : 0 ≤ gz')
    (hdf : df' ≤ r * df) (hfx : fx' ≤ r * fx) (hfz : fz' ≤ r * fz)
    (hdg : dg' ≤ s * dg) (hgx : gx' ≤ s * gx) (hgz : gz' ≤ s * gz) :
    productBound df' fx' fz' dg' gx' gz' ≤ r * s * productBound df fx fz dg gx gz := by
  have hrs : 0 ≤ r * s := mul_nonneg hr hs
  have key : ∀ {a b c d a' b' c' d' : ℝ}, 0 ≤ a' → 0 ≤ b' → 0 ≤ c' → 0 ≤ d' →
      a' ≤ r * a → b' ≤ s * b → c' ≤ r * c → d' ≤ s * d →
      a' * b' + c' * d' ≤ r * s * (a * b + c * d) := by
    intro a b c d a' b' c' d' ha' hb' hc' hd' ha hb hc hd
    have h1 : a' * b' ≤ (r * a) * (s * b) := mul_le_mul ha hb hb' (ha'.trans ha)
    have h2 : c' * d' ≤ (r * c) * (s * d) := mul_le_mul hc hd hd' (hc'.trans hc)
    nlinarith
  unfold productBound
  rw [mul_min_of_nonneg _ _ hrs, mul_min_of_nonneg _ _ hrs]
  exact min_le_min (min_le_min (key hdf' hgx' hfz' hdg' hdf hgx hfz hdg)
    (key hdf' hgz' hfx' hdg' hdf hgz hfx hdg)) (key hfx' hgx' hfz' hgz' hfx hgx hfz hgz)

/-- The product estimate is positively homogeneous in the inputs of the first factor. -/
theorem productBound_mul_left {r : ℝ} (hr : 0 ≤ r) (df fx fz dg gx gz : ℝ) :
    productBound (r * df) (r * fx) (r * fz) dg gx gz = r * productBound df fx fz dg gx gz := by
  unfold productBound
  rw [mul_min_of_nonneg _ _ hr, mul_min_of_nonneg _ _ hr]
  ring_nf

/-- The product estimate is positively homogeneous in the inputs of the second factor. -/
theorem productBound_mul_right {r : ℝ} (hr : 0 ≤ r) (df fx fz dg gx gz : ℝ) :
    productBound df fx fz (r * dg) (r * gx) (r * gz) = r * productBound df fx fz dg gx gz := by
  unfold productBound
  rw [mul_min_of_nonneg _ _ hr, mul_min_of_nonneg _ _ hr]
  ring_nf

/-- `a b' c ≤ q (a b c)` from `b' ≤ q b` and `a, c ≥ 0`. -/
private theorem mul_mul_le_of_le {a b b' c q : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b' ≤ q * b) :
    a * b' * c ≤ q * (a * b * c) :=
  calc a * b' * c ≤ a * (q * b) * c :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb ha) hc
    _ = q * (a * b * c) := by ring

/-! ### The relaxed envelopes -/

/-- **The strain-free increments for coefficients `q` times their bounds** are `q` times those of
the original tables. -/
theorem NonlinearTableBudget.strainFreeIncrement_scale (bn : NonlinearTableBudget)
    (bw : FiniteRankNonlinearBudget) {q : ℝ} (hq : 0 ≤ q) (l : Fin 2) (x z : ℝ^2) :
    (bn.scale q).strainFreeIncrement (bw.scale q) l x z = q * bn.strainFreeIncrement bw l x z := by
  simp only [NonlinearTableBudget.strainFreeIncrement, NonlinearTableBudget.scale_gradientMax,
    FiniteRankNonlinearBudget.scale_velocity]
  rw [mul_min_of_nonneg _ _ hq]
  fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;> congr 1 <;> ring

/-- **The velocity-increment envelope for coefficients `q` times their bounds** is at most `q`
times the original one. -/
theorem NonlinearTableBudget.velocityIncrementEnvelope_scale_le (bn : NonlinearTableBudget)
    (P : FrozenProfile) (bw : FiniteRankNonlinearBudget) {q : ℝ} (hq : 1 ≤ q) (l : Fin 2)
    (x z : ℝ^2) :
    (bn.scale q).velocityIncrementEnvelope P (bw.scale q) l x z ≤
      q * bn.velocityIncrementEnvelope P bw l x z := by
  simp only [NonlinearTableBudget.velocityIncrementEnvelope]
  rw [bn.strainFreeIncrement_scale bw (zero_le_one.trans hq), mul_add]
  exact add_le_add le_rfl (le_mul_of_one_le_left (mul_nonneg P.strainBound_nonneg
    (abs_nonneg _)) hq)

/-- The velocity factors of `N_{Ŵ₂}` for the relaxed tables are `q` times the original ones. -/
theorem NonlinearTableBudget.velocityFactorValue_relax (bf : ForcingBudget)
    (bw : FiniteRankNonlinearBudget) (q : ℝ) (j : Fin 3) (y : ℝ^2) (k : Fin 4) :
    NonlinearTableBudget.velocityFactorValue (bf.relax q) (bw.scale q) j y k =
      q * NonlinearTableBudget.velocityFactorValue bf bw j y k := by
  fin_cases k <;> fin_cases j <;>
    simp [NonlinearTableBudget.velocityFactorValue] <;> ring

/-- The state factors of `N_{Ŵ₂}` for the relaxed tables are `q` times the original ones. -/
theorem NonlinearTableBudget.stateFactorValue_scale (bw : FiniteRankNonlinearBudget) (q : ℝ)
    (j : Fin 3) (y : ℝ^2) (k : Fin 4) :
    NonlinearTableBudget.stateFactorValue (bw.scale q) j y k =
      q * NonlinearTableBudget.stateFactorValue bw j y k := by
  fin_cases k <;> simp [NonlinearTableBudget.stateFactorValue] <;> ring

/-- The increments of the state factors for the relaxed tables are `q` times the original ones. -/
theorem NonlinearTableBudget.stateFactorIncrement_scale (bn : NonlinearTableBudget)
    (bw : FiniteRankNonlinearBudget) {q : ℝ} (hq : 0 ≤ q) (j : Fin 3) (x z : ℝ^2) (k : Fin 4) :
    (bn.scale q).stateFactorIncrement (bw.scale q) j x z k =
      q * bn.stateFactorIncrement bw j x z k := by
  have e : ∀ (a b c d g h : ℝ), productBound a b c (‖x - z‖ * (q * d)) (q * g) (q * h) =
      q * productBound a b c (‖x - z‖ * d) g h := fun a b c d g h ↦ by
    rw [← productBound_mul_right hq]; ring_nf
  fin_cases k <;>
    simp only [NonlinearTableBudget.stateFactorIncrement, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      NonlinearTableBudget.scale_derivativeMax, FiniteRankNonlinearBudget.scale_rangeDeriv,
      FiniteRankNonlinearBudget.scale_range, e]
  ring

namespace Certificates

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {q : ℝ}

/-- The functional and corrector part of the finite-mode value is nonnegative. -/
private theorem finiteModeBase_nonneg (C : Certificates P D B) (f : VelocityComponent)
    (y : ℝ^2) :
    0 ≤ ∑ i, NonlinearTableBudget.functionalBound B.velocity B.poissonError i *
        |D.approx.mode i f y| +
      B.poissonError.mixed * |streamVelocity poissonCorrector f y| :=
  add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (add_nonneg (mul_nonneg (C.coefficient_ge.1 i).1 energyThreshold_nonneg)
      ((abs_nonneg _).trans (C.poissonError.functional i))) (abs_nonneg _))
    (mul_nonneg ((abs_nonneg _).trans C.poissonError.mixed) (abs_nonneg _))

/-- The functional and corrector part of the finite-mode increment is nonnegative. -/
private theorem finiteModeIncrementBase_nonneg (C : Certificates P D B) (f : VelocityComponent)
    (x z : ℝ^2) :
    0 ≤ ∑ i, NonlinearTableBudget.functionalBound B.velocity B.poissonError i *
        |D.approx.mode i f x - D.approx.mode i f z| +
      B.poissonError.mixed *
        |streamVelocity poissonCorrector f x - streamVelocity poissonCorrector f z| :=
  add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (add_nonneg (mul_nonneg (C.coefficient_ge.1 i).1 energyThreshold_nonneg)
      ((abs_nonneg _).trans (C.poissonError.functional i))) (abs_nonneg _))
    (mul_nonneg ((abs_nonneg _).trans C.poissonError.mixed) (abs_nonneg _))

/-- **The finite-mode value for coefficients `q` times their bounds**: nonnegative and at most `q`
times the value of the bundle. -/
theorem finiteModeValue_scale_le (C : Certificates P D B) (hq : 1 ≤ q) (f : VelocityComponent)
    {y : ℝ^2} (_hy : y ∈ quadrant) :
    0 ≤ (B.nonlinearTables.scale q).finiteModeValue B.velocity B.poissonError f y ∧
      (B.nonlinearTables.scale q).finiteModeValue B.velocity B.poissonError f y ≤
        q * B.nonlinearTables.finiteModeValue B.velocity B.poissonError f y := by
  have hA := C.finiteModeBase_nonneg f y
  have hv : 0 ≤ B.nonlinearTables.finiteVelocity f y := ENNReal.toReal_nonneg
  simp only [NonlinearTableBudget.finiteModeValue, NonlinearTableBudget.scale_finiteVelocity]
  exact ⟨add_nonneg hA (mul_nonneg (zero_le_one.trans hq) hv), add_mul_le_mul_add hA hq⟩

/-- **The finite-mode increment for coefficients `q` times their bounds**. -/
theorem finiteModeIncrement_scale_le (C : Certificates P D B) (hq : 1 ≤ q)
    (f : VelocityComponent) {x z : ℝ^2} (_hx : x ∈ quadrant) (_hz : z ∈ quadrant)
    (_hxz : x 0 ≤ z 0) (_hne : x ≠ z) :
    0 ≤ (B.nonlinearTables.scale q).finiteModeIncrement B.velocity B.poissonError f x z ∧
      (B.nonlinearTables.scale q).finiteModeIncrement B.velocity B.poissonError f x z ≤
        q * B.nonlinearTables.finiteModeIncrement B.velocity B.poissonError f x z := by
  have hA := C.finiteModeIncrementBase_nonneg f x z
  have hv : 0 ≤ B.nonlinearTables.finiteVelocityIncrement f x z := ENNReal.toReal_nonneg
  simp only [NonlinearTableBudget.finiteModeIncrement,
    NonlinearTableBudget.scale_finiteVelocityIncrement]
  exact ⟨add_nonneg hA (mul_nonneg (zero_le_one.trans hq) hv), add_mul_le_mul_add hA hq⟩

/-- **The velocity envelope for coefficients `q` times their bounds**: only the velocity of the
finite-rank stream grows. -/
theorem velocityEnvelope_relax_le (C : Certificates P D B) (hq : 1 ≤ q) (g : VelocityComponent)
    {y : ℝ^2} (hy : y ∈ quadrant) :
    (B.nonlinearTables.scale q).velocityEnvelope B.velocity B.poissonError (B.forcing.relax q) g y ≤
      q * B.nonlinearTables.velocityEnvelope B.velocity B.poissonError B.forcing g y := by
  obtain ⟨hvv, hpv, -⟩ := C.forcing_nonneg y hy
  have hA : 0 ≤ (B.forcing.vorticityVelocity g y * energyThreshold +
      B.forcing.poissonVelocity g y) / g.supWeight y :=
    div_nonneg (add_nonneg (mul_nonneg (hvv g) energyThreshold_nonneg) (hpv g))
      (g.supWeight_pos (ne_zero_of_mem_quadrant hy)).le
  have h := (C.finiteModeValue_scale_le hq g hy).2
  simp only [NonlinearTableBudget.velocityEnvelope, ForcingBudget.relax_vorticityVelocity,
    ForcingBudget.relax_poissonVelocity]
  calc _ ≤ (B.forcing.vorticityVelocity g y * energyThreshold + B.forcing.poissonVelocity g y) /
          g.supWeight y + q * B.nonlinearTables.finiteModeValue B.velocity B.poissonError g y :=
        add_le_add le_rfl h
    _ ≤ _ := add_mul_le_mul_add hA hq

/-- **The weighted gradient increments for coefficients `q` times their bounds**. -/
theorem weightedGradientIncrement_relax_le (C : Certificates P D B) (hq : 1 ≤ q) (k : Fin 3)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    0 ≤ (B.nonlinearTables.scale q).weightedGradientIncrement B.velocity B.poissonError
      (P.poissonLegPrice D.approx)
        (B.forcing.relax q) k x z ∧
      (B.nonlinearTables.scale q).weightedGradientIncrement B.velocity B.poissonError
        (P.poissonLegPrice D.approx)
          (B.forcing.relax q) k x z ≤
        q * B.nonlinearTables.weightedGradientIncrement B.velocity B.poissonError
          (P.poissonLegPrice D.approx) B.forcing k x
          z := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hψx := (holderWeight_pos 0 (ne_zero_of_mem_quadrant hx)).le
  have hψz := (holderWeight_pos 0 (ne_zero_of_mem_quadrant hz)).le
  have hgx := (C.forcing_nonneg x hx).2.2.2.1 k
  have hgz := (C.forcing_nonneg z hz).2.2.2.1 k
  have hR := remainderPathBound_nonneg B.velocity
    (P.poissonLegPrice D.approx) (gradientComponent k) x z
  obtain ⟨hI0, hI⟩ := C.finiteModeIncrement_scale_le hq (gradientComponent k) hx hz hxz hne
  obtain ⟨hVx0, hVx⟩ := C.finiteModeValue_scale_le hq (gradientComponent k) hx
  obtain ⟨hVz0, hVz⟩ := C.finiteModeValue_scale_le hq (gradientComponent k) hz
  have hp := productBound_le_mul_mul (r := q) (s := 1) hq0 zero_le_one hI0 hVx0 hVz0
    (abs_nonneg (holderWeight 0 x - holderWeight 0 z)) hψx hψz hI hVx hVz (one_mul _).ge
    (one_mul _).ge (one_mul _).ge
  rw [mul_one] at hp
  have hp0 := productBound_nonneg hI0 hVx0 hVz0
    (abs_nonneg (holderWeight 0 x - holderWeight 0 z)) hψx hψz
  simp only [NonlinearTableBudget.weightedGradientIncrement,
    ForcingBudget.relax_strainFreeGradient]
  rw [mul_min_of_nonneg _ _ hq0]
  refine ⟨le_min (add_nonneg (mul_nonneg (mul_nonneg hq0 hgx) hψx)
    (mul_nonneg (mul_nonneg hq0 hgz) hψz)) (add_nonneg hR hp0),
    min_le_min (le_of_eq (by ring)) ?_⟩
  linarith [add_mul_le_mul_add (b := productBound
    (B.nonlinearTables.finiteModeIncrement B.velocity B.poissonError (gradientComponent k) x z)
    (B.nonlinearTables.finiteModeValue B.velocity B.poissonError (gradientComponent k) x)
    (B.nonlinearTables.finiteModeValue B.velocity B.poissonError (gradientComponent k) z)
    |holderWeight 0 x - holderWeight 0 z| (holderWeight 0 x) (holderWeight 0 z)) hR hq]

/-- **The gradient increments for coefficients `q` times their bounds**. -/
theorem gradientIncrement_relax_le (C : Certificates P D B) (hq : 1 ≤ q) (k : Fin 3)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    0 ≤ (B.nonlinearTables.scale q).gradientIncrement B.velocity B.poissonError
      (P.poissonLegPrice D.approx)
        (B.forcing.relax q) k x z ∧
      (B.nonlinearTables.scale q).gradientIncrement B.velocity B.poissonError
        (P.poissonLegPrice D.approx)
          (B.forcing.relax q) k x z ≤
        q * B.nonlinearTables.gradientIncrement B.velocity B.poissonError
          (P.poissonLegPrice D.approx) B.forcing k x z := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hψx := holderWeight_pos 0 (ne_zero_of_mem_quadrant hx)
  have hψz := (holderWeight_pos 0 (ne_zero_of_mem_quadrant hz)).le
  have hgx := (C.forcing_nonneg x hx).2.2.2.1 k
  have hgz := (C.forcing_nonneg z hz).2.2.2.1 k
  obtain ⟨hW0, hW⟩ := C.weightedGradientIncrement_relax_le hq k hx hz hxz hne
  simp only [NonlinearTableBudget.gradientIncrement, ForcingBudget.relax_strainFreeGradient]
  rw [mul_min_of_nonneg _ _ hq0]
  refine ⟨le_min (add_nonneg (mul_nonneg hq0 hgx) (mul_nonneg hq0 hgz))
    (add_nonneg (div_nonneg hW0 hψx.le) (mul_nonneg (mul_nonneg (mul_nonneg hq0 hgz) hψz)
      (abs_nonneg _))), min_le_min (le_of_eq (by ring)) ?_⟩
  have h1 : (B.nonlinearTables.scale q).weightedGradientIncrement B.velocity B.poissonError
    (P.poissonLegPrice D.approx)
      (B.forcing.relax q) k x z / holderWeight 0 x ≤
      q * (B.nonlinearTables.weightedGradientIncrement B.velocity B.poissonError
        (P.poissonLegPrice D.approx) B.forcing k x z /
        holderWeight 0 x) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hW hψx.le
  linarith [show q * B.forcing.strainFreeGradient k z * holderWeight 0 z *
      |(holderWeight 0 x)⁻¹ - (holderWeight 0 z)⁻¹| = q * (B.forcing.strainFreeGradient k z *
        holderWeight 0 z * |(holderWeight 0 x)⁻¹ - (holderWeight 0 z)⁻¹|) by ring]

/-- **The stretching envelope for coefficients `q` times their bounds**. -/
theorem stretchEnvelope_relax_le (C : Certificates P D B) (hq : 1 ≤ q) (j : Fin 3)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    (B.nonlinearTables.scale q).stretchEnvelope B.velocity B.poissonError P (B.forcing.relax q) j
        x z ≤
      q * B.nonlinearTables.stretchEnvelope B.velocity B.poissonError P B.forcing j x z := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have ha := P.strainBound_nonneg
  have hE := energyThreshold_nonneg
  have hg := (C.forcing_nonneg x hx).2.2.2.1
  have hI := fun k ↦ C.gradientIncrement_relax_le hq k hx hz hxz hne
  have hF := fun k ↦ holderFactor_nonneg k x z
  have hV := fun k ↦ holderValue_nonneg k hz
  have h12 : 0 ≤ holderFactor 1 x z / holderFactor 2 x z := div_nonneg (hF 1) (hF 2)
  have h21 : 0 ≤ holderFactor 2 x z / holderFactor 1 x z := div_nonneg (hF 2) (hF 1)
  have hs : ∀ {A b : ℝ}, 0 ≤ A → 0 ≤ b → (A + q * b) * energyThreshold ≤
      q * ((A + b) * energyThreshold) := fun {A b} hA _ ↦ by
    have := add_mul_le_mul_add (b := b) hA hq
    nlinarith
  have hr : ∀ A b : ℝ, A * (q * b) * energyThreshold = q * (A * b * energyThreshold) :=
    fun _ _ ↦ by ring
  fin_cases j <;>
    simp only [NonlinearTableBudget.stretchEnvelope, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ForcingBudget.relax_strainFreeGradient]
  · exact le_mul_of_one_le_left (mul_nonneg ha hE) hq
  · have e1 := hs ha (hg 0)
    have e2 := mul_mul_le_of_le (hF 1) (hV 1) (hI 0).2
    have e3 := hr (holderFactor 1 x z / holderFactor 2 x z) (B.forcing.strainFreeGradient 1 x)
    have e4 := mul_mul_le_of_le (hF 1) (hV 2) (hI 1).2
    linarith
  · have e1 := hs (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) ha) (hg 0)
    have e2 := mul_mul_le_of_le (hF 2) (hV 2) (hI 0).2
    have e3 := hr (holderFactor 2 x z / holderFactor 1 x z) (B.forcing.strainFreeGradient 2 x)
    have e4 := mul_mul_le_of_le (hF 2) (hV 1) (hI 2).2
    linarith

/-- **The increment of the strain-free transport rate for coefficients `q` times their
bounds**. -/
theorem transportRateIncrement_relax_le (C : Certificates P D B) (hq : 1 ≤ q) (j : Fin 3)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    (B.nonlinearTables.scale q).transportRateIncrement B.velocity B.poissonError
      (P.poissonLegPrice D.approx)
        (B.forcing.relax q) (B.finiteRankNonlinear.scale q) j x z ≤
      q * B.nonlinearTables.transportRateIncrement B.velocity B.poissonError
        (P.poissonLegPrice D.approx) B.forcing
        B.finiteRankNonlinear j x z := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hrv : ∀ f {y : ℝ^2}, y ∈ quadrant → 0 ≤ B.forcing.remainderValue f y := fun f y hy ↦
    mul_nonneg (div_nonneg (VelocityComponent.seminormWeight_pos f (ne_zero_of_mem_quadrant hy)).le
      (VelocityComponent.supWeight_pos f (ne_zero_of_mem_quadrant hy)).le)
      (add_nonneg (mul_nonneg ((C.forcing_nonneg y hy).1 f) energyThreshold_nonneg)
        ((C.forcing_nonneg y hy).2.1 f))
  simp only [NonlinearTableBudget.transportRateIncrement, ForcingBudget.relax_remainderValue,
    B.nonlinearTables.strainFreeIncrement_scale B.finiteRankNonlinear hq0,
    FiniteRankNonlinearBudget.scale_velocity, productBound_mul_left hq0]
  rw [mul_min_of_nonneg _ _ hq0, Finset.mul_sum, Finset.mul_sum]
  refine min_le_min le_rfl (Finset.sum_le_sum fun l _ ↦ ?_)
  obtain ⟨hI0, hI⟩ := C.finiteModeIncrement_scale_le hq (planarComponent l) hx hz hxz hne
  obtain ⟨hVx0, hVx⟩ := C.finiteModeValue_scale_le hq (planarComponent l) hx
  obtain ⟨hVz0, hVz⟩ := C.finiteModeValue_scale_le hq (planarComponent l) hz
  have hp := productBound_le_mul_mul (r := q) (s := 1) hq0 zero_le_one hI0 hVx0 hVz0
    (abs_nonneg (weightRateCoefficient j l x - weightRateCoefficient j l z))
    (abs_nonneg (weightRateCoefficient j l x)) (abs_nonneg (weightRateCoefficient j l z))
    hI hVx hVz (one_mul _).ge (one_mul _).ge (one_mul _).ge
  rw [mul_one] at hp
  have hR := productBound_nonneg (remainderPathBound_nonneg B.velocity (P.poissonLegPrice D.approx)
    (planarComponent l) x z) (hrv (planarComponent l) hx) (hrv (planarComponent l) hz)
    (abs_nonneg (remainderRateCoefficient j l x - remainderRateCoefficient j l z))
    (abs_nonneg (remainderRateCoefficient j l x)) (abs_nonneg (remainderRateCoefficient j l z))
  rw [mul_add]
  linarith [le_mul_of_one_le_left hR hq]

/-- **The transport envelope for coefficients `q` times their bounds**. -/
theorem transportEnvelope_relax_le (C : Certificates P D B) (hq : 1 ≤ q) (j : Fin 3)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    (B.nonlinearTables.scale q).transportEnvelope B.velocity B.poissonError P
        (B.forcing.relax q) (B.finiteRankNonlinear.scale q) j x z ≤
      q * B.nonlinearTables.transportEnvelope B.velocity B.poissonError P B.forcing
        B.finiteRankNonlinear j x z := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have ha := P.strainBound_nonneg
  have hE := energyThreshold_nonneg
  have hF := holderFactor_nonneg j x z
  have hVz := holderValue_nonneg j hz
  have hm : 0 ≤ min (holderValue j x) (holderValue j z) :=
    le_min (holderValue_nonneg j hx) hVz
  have hT := C.transportRateIncrement_relax_le hq j hx hz hxz hne
  have hM : 0 ≤ P.strainBound * max |strainWeightRate j x| |strainWeightRate j z| :=
    mul_nonneg ha ((abs_nonneg _).trans (le_max_left _ _))
  have hD : 0 ≤ holderFactor j x z * (P.strainBound * |strainWeightRate j x -
      strainWeightRate j z|) * min (holderValue j x) (holderValue j z) :=
    mul_nonneg (mul_nonneg hF (mul_nonneg ha (abs_nonneg _))) hm
  simp only [NonlinearTableBudget.transportEnvelope, FiniteRankNonlinearBudget.scale_velocity]
  have e0 : ∑ l, q * B.finiteRankNonlinear.velocity l x * |weightRateCoefficient j l x| =
      q * ∑ l, B.finiteRankNonlinear.velocity l x * |weightRateCoefficient j l x| := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [e0]
  have e1 := add_mul_le_mul_add (b := ∑ l, B.finiteRankNonlinear.velocity l x *
    |weightRateCoefficient j l x|) hM hq
  have e2 := mul_mul_le_of_le hF hVz hT
  have e3 := le_mul_of_one_le_left hD hq
  nlinarith

/-- **The increments of the velocity factors of `N_{Ŵ₂}` for coefficients `q` times their
bounds**. -/
theorem velocityFactorIncrement_relax_le (C : Certificates P D B) (hq : 1 ≤ q) (j : Fin 3)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z)
    (k : Fin 4) :
    0 ≤ (B.nonlinearTables.scale q).velocityFactorIncrement B.velocity B.poissonError
      (P.poissonLegPrice D.approx)
        (B.forcing.relax q) (B.finiteRankNonlinear.scale q) j x z k ∧
      (B.nonlinearTables.scale q).velocityFactorIncrement B.velocity B.poissonError
        (P.poissonLegPrice D.approx)
          (B.forcing.relax q) (B.finiteRankNonlinear.scale q) j x z k ≤
        q * B.nonlinearTables.velocityFactorIncrement B.velocity B.poissonError
          (P.poissonLegPrice D.approx) B.forcing
          B.finiteRankNonlinear j x z k := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hu : ∀ {y : ℝ^2}, y ∈ quadrant → 0 ≤ velocityHolderWeight y := fun hy ↦
    (velocityHolderWeight_pos (ne_zero_of_mem_quadrant hy)).le
  have hW := fun k ↦ C.weightedGradientIncrement_relax_le hq k hx hz hxz hne
  have hpb : ∀ l : Fin 2, 0 ≤ productBound
      (B.nonlinearTables.strainFreeIncrement B.finiteRankNonlinear l x z)
      (B.finiteRankNonlinear.velocity l x) (B.finiteRankNonlinear.velocity l z)
      |velocityHolderWeight x - velocityHolderWeight z| (velocityHolderWeight x)
      (velocityHolderWeight z) := fun l ↦
    productBound_nonneg (C.strainFreeIncrement_nonneg l hx hz hxz hne)
      (C.finiteRankVelocity_nonneg l hx) (C.finiteRankVelocity_nonneg l hz) (abs_nonneg _)
      (hu hx) (hu hz)
  fin_cases k
  · simp only [NonlinearTableBudget.velocityFactorIncrement, Fin.zero_eta, Matrix.cons_val_zero,
      B.nonlinearTables.strainFreeIncrement_scale B.finiteRankNonlinear hq0,
      FiniteRankNonlinearBudget.scale_velocity, productBound_mul_left hq0]
    exact ⟨mul_nonneg hq0 (hpb 0), le_rfl⟩
  · simp only [NonlinearTableBudget.velocityFactorIncrement, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, B.nonlinearTables.strainFreeIncrement_scale B.finiteRankNonlinear hq0,
      FiniteRankNonlinearBudget.scale_velocity, productBound_mul_left hq0]
    exact ⟨mul_nonneg hq0 (hpb 1), le_rfl⟩
  · fin_cases j <;> simp only [NonlinearTableBudget.velocityFactorIncrement, Fin.reduceFinMk,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons]
    · simp
    · exact hW 0
    · exact hW 2
  · fin_cases j <;> simp only [NonlinearTableBudget.velocityFactorIncrement, Fin.reduceFinMk,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
    · simp
    · exact hW 1
    · exact hW 0

/-- **The finite-rank envelope for coefficients `q` times their bounds** is at most `q²` times the
envelope of the bundle: it is a product of a velocity factor and a factor of `Ŵ₂`. -/
theorem finiteRankEnvelope_relax_le (C : Certificates P D B) (hq : 1 ≤ q) (j : Fin 3)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    (B.nonlinearTables.scale q).finiteRankEnvelope B.velocity B.poissonError P
        (B.forcing.relax q) (B.finiteRankNonlinear.scale q) j x z ≤
      q ^ 2 * B.nonlinearTables.finiteRankEnvelope B.velocity B.poissonError P B.forcing
        B.finiteRankNonlinear j x z := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have ha := P.strainBound_nonneg
  have hF := holderFactor_nonneg j x z
  have hψ : ∀ k {y : ℝ^2}, y ∈ quadrant → 0 ≤ holderWeight k y := fun k y hy ↦
    (holderWeight_pos k (ne_zero_of_mem_quadrant hy)).le
  have hu : ∀ {y : ℝ^2}, y ∈ quadrant → 0 < velocityHolderWeight y := fun hy ↦
    velocityHolderWeight_pos (ne_zero_of_mem_quadrant hy)
  -- nonnegativity of the original factors
  have hvv : ∀ (k : Fin 4) {y : ℝ^2}, y ∈ quadrant →
      0 ≤ NonlinearTableBudget.velocityFactorValue B.forcing B.finiteRankNonlinear j y k := by
    intro k y hy
    have hg := (C.forcing_nonneg y hy).2.2.2.1
    unfold NonlinearTableBudget.velocityFactorValue
    fin_cases k
    · exact mul_nonneg (C.finiteRankVelocity_nonneg 0 hy) (hu hy).le
    · exact mul_nonneg (C.finiteRankVelocity_nonneg 1 hy) (hu hy).le
    · refine mul_nonneg ?_ (hψ 0 hy)
      fin_cases j
      · exact le_rfl
      · exact hg 0
      · exact hg 2
    · refine mul_nonneg ?_ (hψ 0 hy)
      fin_cases j
      · exact le_rfl
      · exact hg 1
      · exact hg 0
  have hsv : ∀ (k : Fin 4) {y : ℝ^2}, y ∈ quadrant →
      0 ≤ NonlinearTableBudget.stateFactorValue B.finiteRankNonlinear j y k := by
    intro k y hy
    have hr := C.range_nonneg
    unfold NonlinearTableBudget.stateFactorValue
    fin_cases k
    · exact mul_nonneg (div_nonneg (hψ j hy) (hu hy).le) ((hr j hy).2 0)
    · exact mul_nonneg (div_nonneg (hψ j hy) (hu hy).le) ((hr j hy).2 1)
    · exact mul_nonneg (div_nonneg (hψ j hy) (hψ 0 hy)) (hr 1 hy).1
    · exact mul_nonneg (mul_nonneg (abs_nonneg _) (div_nonneg (hψ j hy) (hψ 0 hy))) (hr 2 hy).1
  have hdm : ∀ k n, 0 ≤ B.nonlinearTables.derivativeMax k n x z := fun k n ↦
    (mul_nonneg energyThreshold_nonneg (Finset.sum_nonneg fun m _ ↦ mul_nonneg
      (C.coefficient_nonneg m) (C.spaceTime.derivative_nonneg m k _ x))).trans
      (C.nonlinearTables.derivativeMax_ge k n x hx z hz hxz hne x (left_mem_segment ℝ x z))
  have hsi : ∀ k : Fin 4,
      0 ≤ B.nonlinearTables.stateFactorIncrement B.finiteRankNonlinear j x z k := by
    intro k
    have hr := C.range_nonneg
    have hn := norm_nonneg (x - z)
    unfold NonlinearTableBudget.stateFactorIncrement
    fin_cases k
    · exact productBound_nonneg (abs_nonneg _) (div_nonneg (hψ j hx) (hu hx).le)
        (div_nonneg (hψ j hz) (hu hz).le) (mul_nonneg hn (hdm j 1)) ((hr j hx).2 0)
        ((hr j hz).2 0)
    · exact productBound_nonneg (abs_nonneg _) (div_nonneg (hψ j hx) (hu hx).le)
        (div_nonneg (hψ j hz) (hu hz).le) (mul_nonneg hn (hdm j 1)) ((hr j hx).2 1)
        ((hr j hz).2 1)
    · exact productBound_nonneg (abs_nonneg _) (div_nonneg (hψ j hx) (hψ 0 hx))
        (div_nonneg (hψ j hz) (hψ 0 hz)) (mul_nonneg hn (hdm 1 0)) (hr 1 hx).1 (hr 1 hz).1
    · exact mul_nonneg (abs_nonneg _) (productBound_nonneg (abs_nonneg _)
        (div_nonneg (hψ j hx) (hψ 0 hx)) (div_nonneg (hψ j hz) (hψ 0 hz))
        (mul_nonneg hn (hdm 2 0)) (hr 2 hx).1 (hr 2 hz).1)
  have hterm : ∀ k : Fin 4,
      productBound ((B.nonlinearTables.scale q).velocityFactorIncrement B.velocity B.poissonError
        (P.poissonLegPrice D.approx)
          (B.forcing.relax q) (B.finiteRankNonlinear.scale q) j x z k)
        (NonlinearTableBudget.velocityFactorValue (B.forcing.relax q)
          (B.finiteRankNonlinear.scale q) j x k)
        (NonlinearTableBudget.velocityFactorValue (B.forcing.relax q)
          (B.finiteRankNonlinear.scale q) j z k)
        ((B.nonlinearTables.scale q).stateFactorIncrement (B.finiteRankNonlinear.scale q) j x z k)
        (NonlinearTableBudget.stateFactorValue (B.finiteRankNonlinear.scale q) j x k)
        (NonlinearTableBudget.stateFactorValue (B.finiteRankNonlinear.scale q) j z k) ≤
      q * q * productBound (B.nonlinearTables.velocityFactorIncrement B.velocity B.poissonError
        (P.poissonLegPrice D.approx)
          B.forcing B.finiteRankNonlinear j x z k)
        (NonlinearTableBudget.velocityFactorValue B.forcing B.finiteRankNonlinear j x k)
        (NonlinearTableBudget.velocityFactorValue B.forcing B.finiteRankNonlinear j z k)
        (B.nonlinearTables.stateFactorIncrement B.finiteRankNonlinear j x z k)
        (NonlinearTableBudget.stateFactorValue B.finiteRankNonlinear j x k)
        (NonlinearTableBudget.stateFactorValue B.finiteRankNonlinear j z k) := by
    intro k
    obtain ⟨hI0, hI⟩ := C.velocityFactorIncrement_relax_le hq j hx hz hxz hne k
    rw [NonlinearTableBudget.velocityFactorValue_relax,
      NonlinearTableBudget.velocityFactorValue_relax,
      B.nonlinearTables.stateFactorIncrement_scale B.finiteRankNonlinear hq0,
      NonlinearTableBudget.stateFactorValue_scale, NonlinearTableBudget.stateFactorValue_scale]
    exact productBound_le_mul_mul hq0 hq0 hI0 (mul_nonneg hq0 (hvv k hx))
      (mul_nonneg hq0 (hvv k hz)) (mul_nonneg hq0 (hsi k)) (mul_nonneg hq0 (hsv k hx))
      (mul_nonneg hq0 (hsv k hz)) hI le_rfl le_rfl le_rfl le_rfl le_rfl
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  rw [← Finset.mul_sum] at hsum
  have hS : 0 ≤ B.nonlinearTables.strainFlowIncrement j x z := ENNReal.toReal_nonneg
  simp only [NonlinearTableBudget.finiteRankEnvelope,
    NonlinearTableBudget.scale_strainFlowIncrement]
  have hq2 : q * q = q ^ 2 := by ring
  rw [hq2] at hsum
  have e : P.strainBound * (q * B.nonlinearTables.strainFlowIncrement j x z) ≤
      q ^ 2 * (P.strainBound * B.nonlinearTables.strainFlowIncrement j x z) := by
    have := mul_le_mul_of_nonneg_right (le_sq_of_one_le hq) (mul_nonneg ha hS)
    nlinarith
  calc _ ≤ holderFactor j x z * (q ^ 2 * (∑ k, productBound
          (B.nonlinearTables.velocityFactorIncrement B.velocity B.poissonError
            (P.poissonLegPrice D.approx) B.forcing
            B.finiteRankNonlinear j x z k)
          (NonlinearTableBudget.velocityFactorValue B.forcing B.finiteRankNonlinear j x k)
          (NonlinearTableBudget.velocityFactorValue B.forcing B.finiteRankNonlinear j z k)
          (B.nonlinearTables.stateFactorIncrement B.finiteRankNonlinear j x z k)
          (NonlinearTableBudget.stateFactorValue B.finiteRankNonlinear j x k)
          (NonlinearTableBudget.stateFactorValue B.finiteRankNonlinear j z k)) +
        q ^ 2 * (P.strainBound * B.nonlinearTables.strainFlowIncrement j x z)) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum e) hF
    _ = _ := by ring

/-! ### The certificates for the relaxed budgets -/

/-- **The certificates of the nonlinear tables for coefficients `q` times their group bounds**:
with the space-time budget of the bundle, the tables of the finite-mode velocity, of the segment
maxima, of the inputs of `N_{Ŵ₂}` and the state tables of the forcing budget multiplied by `q`, the
finite-rank tables of the forcing and Hölder budgets by `q²`, the formulas are still within the
stored tables. The space-time budget enters only through the coefficient-weighted time
integrals of the modes, whose relaxed bounds are larger. The bootstrap of 3D Euler uses it for
its split. Proof: field by field; a table multiplied by `q ≥ 1` still dominates what it
dominated, and each envelope with relaxed inputs is at most `q` or `q²` times the original. -/
theorem nonlinearTables_relax (C : Certificates P D B) (hq : 1 ≤ q) :
    NonlinearTableCertificates P D B.velocity B.poissonError B.spaceTime (B.forcing.relax q)
      (B.finiteRankNonlinear.scale q) ((B.nonlinearHolder P).relax q) (B.nonlinearTables.scale q)
        := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have L := C.nonlinearTables
  have hup : ∀ {a : ENNReal} {b : ℝ}, a ≤ ENNReal.ofReal b → 0 ≤ b →
      a ≤ ENNReal.ofReal (q * b) ∧ 0 ≤ q * b := fun h hb ↦
    ⟨h.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hb hq)), mul_nonneg hq0 hb⟩
  refine ⟨⟨⟨fun j x hx ↦ ?_, fun k x hx z hz hxz hne y hy ↦ ?_,
    fun j n x hx z hz hxz hne y hy ↦ ?_⟩, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun k x hx ↦ ?_, fun l x hx ↦ ?_⟩, fun x hx z hz hxz hne l ↦ ?_,
    fun j x hx z hz hxz hne ↦ ?_, fun j x hx z hz hxz hne ↦ ?_, fun j x hx z hz hxz hne ↦ ?_⟩
  · obtain ⟨h, h0⟩ := L.strainFlow_ge j x hx
    exact hup h h0
  -- the segment maxima of the gradient tables and of the derivatives of `Ŵ₂`
  · rw [ForcingBudget.relax_strainFreeGradient, NonlinearTableBudget.scale_gradientMax]
    exact mul_le_mul_of_nonneg_left (L.gradientMax_ge k x hx z hz hxz hne y hy) hq0
  · rw [NonlinearTableBudget.scale_derivativeMax]
    have h := L.derivativeMax_ge j n x hx z hz hxz hne y hy
    have h0 : 0 ≤ energyThreshold * ∑ m, B.spaceTime.coefficient m *
        B.spaceTime.derivative m j (![1, 2] n) y :=
      mul_nonneg energyThreshold_nonneg (Finset.sum_nonneg fun m _ ↦
        mul_nonneg (C.coefficient_nonneg m) (C.spaceTime.derivative_nonneg m j _ y))
    exact h.trans (le_mul_of_one_le_left (h0.trans h) hq)
  · intro axis
    simp only [ForcingBudget.relax_transportRatio, ForcingBudget.relax_strainFreeGradient,
      FiniteRankNonlinearBudget.scale_velocity, mul_div_assoc]
    exact (L.transportRatio_ge x hx axis).scale (zero_lt_one.trans_le hq)
      (add_mul_le_mul_add P.strainBound_nonneg hq)
      (fun _ _ ↦ add_mul_le_mul_add P.strainBound_nonneg hq)
  · intro axis
    simp only [ForcingBudget.relax_strainFreeRatio, ForcingBudget.relax_strainFreeGradient,
      FiniteRankNonlinearBudget.scale_velocity, mul_div_assoc]
    exact (L.strainFreeRatio_ge x hx axis).scale (zero_lt_one.trans_le hq) le_rfl
      (fun _ _ ↦ le_rfl)
  -- the velocity envelope against the gradient and velocity tables
  · rw [ForcingBudget.relax_strainFreeGradient]
    exact (C.velocityEnvelope_relax_le hq _ hx).trans
      (mul_le_mul_of_nonneg_left (L.strainFreeGradient_ge k x hx) hq0)
  · rw [FiniteRankNonlinearBudget.scale_velocity]
    exact (C.velocityEnvelope_relax_le hq _ hx).trans
      (mul_le_mul_of_nonneg_left (L.velocity_ge l x hx) hq0)
  -- the four Hölder pieces: velocity increments, stretching, transport and finite rank
  · rw [NonlinearHolderBudget.relax_velocityIncrement, PiLp.smul_apply, smul_eq_mul]
    exact (B.nonlinearTables.velocityIncrementEnvelope_scale_le P B.finiteRankNonlinear hq l x
      z).trans (mul_le_mul_of_nonneg_left (L.velocityIncrement_ge x hx z hz hxz hne l) hq0)
  · rw [NonlinearHolderBudget.relax_stretch]
    exact (C.stretchEnvelope_relax_le hq j hx hz hxz hne).trans
      (mul_le_mul_of_nonneg_left (L.holderStretch_ge j x hx z hz hxz hne) hq0)
  · rw [NonlinearHolderBudget.relax_transport]
    exact (C.transportEnvelope_relax_le hq j hx hz hxz hne).trans
      (mul_le_mul_of_nonneg_left (L.holderTransport_ge j x hx z hz hxz hne) hq0)
  · rw [NonlinearHolderBudget.relax_finiteRank]
    exact (C.finiteRankEnvelope_relax_le hq j hx hz hxz hne).trans
      (mul_le_mul_of_nonneg_left (L.holderFiniteRank_ge j x hx z hz hxz hne) (sq_nonneg q))

/-- **The nonlinear Hölder link for coefficients `q` times their group bounds**: the relaxed
Hölder budget is dominated by the nonlinear Hölder tables multiplied by `q²`. Proof: each piece
of the relaxed budget is at most `q²` times the piece of the bundle, because `q ≤ q²` and the
pieces are nonnegative. -/
theorem nonlinearHolder_relax (C : Certificates P D B) (hq : 1 ≤ q) :
    NonlinearHolderCertificates ((B.nonlinearHolder P).relax q)
      (B.stability.scaleNonlinear (q ^ 2)) := by
  refine ⟨fun j x hx z hz hxz hne ↦ ?_⟩
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hq2 : q ≤ q ^ 2 := le_sq_of_one_le hq
  have L := C.nonlinearTables
  have hT := (C.transportEnvelope_nonneg j hx hz hxz hne).trans
    (L.holderTransport_ge j x hx z hz hxz hne)
  have hS := (C.stretchEnvelope_nonneg j hx hz hxz hne).trans
    (L.holderStretch_ge j x hx z hz hxz hne)
  have hF := (C.finiteRankEnvelope_nonneg j hx hz hxz hne).trans
    (L.holderFiniteRank_ge j x hx z hz hxz hne)
  have hR : 0 ≤ (B.nonlinearHolder P).residualPair j x z :=
    (C.holderResidualEdge j x hx z hz hxz hne).nonneg C.coefficient_nonneg
  have hK := mul_nonneg (holderGapRateModulus_nonneg j (x - z) ((B.nonlinearHolder
    P).velocityIncrement
    x z)) energyThreshold_nonneg
  have hb := C.nonlinearHolder.nonlinearHolder j x hx z hz hxz hne
  have e : ((B.nonlinearHolder P).relax q).bound j x z ≤
      q ^ 2 * (B.nonlinearHolder P).bound j x z := by
    simp only [NonlinearHolderBudget.bound, NonlinearHolderBudget.relax_transport,
      NonlinearHolderBudget.relax_stretch, NonlinearHolderBudget.relax_finiteRank,
      NonlinearHolderBudget.relax_residualPair,
      NonlinearHolderBudget.relax_velocityIncrement, holderGapRateModulus_smul j _ _ hq0]
    have h1 := mul_le_mul_of_nonneg_right hq2 hT
    have h2 := mul_le_mul_of_nonneg_right hq2 hK
    have h3 := mul_le_mul_of_nonneg_right hq2 hS
    have h5 := mul_le_mul_of_nonneg_right hq2 hR
    nlinarith
  exact e.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg q))

end Certificates

/-- A bound `0 ≤ a ≤ s T` with `s > 0` holds with every larger `s`. -/
private theorem le_mul_of_le_mul_of_le {a s s' T : ℝ} (h : a ≤ s * T) (ha : 0 ≤ a) (hs : 0 < s)
    (hss : s ≤ s') : a ≤ s' * T := by
  have hT : 0 ≤ T := le_of_mul_le_mul_left (by rw [mul_zero]; linarith) hs
  exact h.trans (mul_le_mul_of_nonneg_right hss hT)

/-- **Domination by the relaxed forcing budget gives domination by the scaled forcing budget**:
the relaxed budget multiplies the state tables by `q` or `q²`, both at most `s` for `q ≥ 1` and
`q² ≤ s`, and the tables are nonnegative (the strain-free ratios because they bound absolute
values). -/
theorem ForcingBudget.Dominates.scaleState_of_relax {bf : ForcingBudget} (hn : bf.Nonneg)
    {P : FrozenProfile} {A : VelocityApproximation} {W₂ R : PerturbationState} {ψ : ℝ^2 → ℝ}
    {x : ℝ^2} (hx : x ∈ quadrant) {q s : ℝ} (hq : 1 ≤ q) (hs : q ^ 2 ≤ s)
    (h : (bf.relax q).Dominates P A W₂ R ψ x) : (bf.scaleState s).Dominates P A W₂ R ψ x := by
  obtain ⟨-, -, htr, hsg, hfr⟩ := hn x hx
  have hqs : q ≤ s := (le_sq_of_one_le hq).trans hs
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have up : ∀ {v b : ℝ}, 0 ≤ b → v ≤ q * b → v ≤ s * b := fun hb h ↦
    h.trans (mul_le_mul_of_nonneg_right hqs hb)
  obtain ⟨hp, ⟨h0, h1⟩, ⟨r0, r1⟩, ⟨g0, g1, g2⟩, hN, hR⟩ := h
  exact ⟨hp, ⟨up (htr 0) h0, up (htr 1) h1⟩,
    ⟨le_mul_of_le_mul_of_le r0 (abs_nonneg _) hq0 hqs,
      le_mul_of_le_mul_of_le r1 (abs_nonneg _) hq0 hqs⟩,
    ⟨up (hsg 0) g0, up (hsg 1) g1, up (hsg 2) g2⟩,
    fun i ↦ (hN i).trans (mul_le_mul_of_nonneg_right hs (hfr i).1),
    fun i ↦ up (hfr i).2 (hR i)⟩

/-- **Domination by the scaled tables is monotone in the scale** `s > 0` at a point of the
quadrant: the scaled tables bound absolute values, so they are nonnegative. -/
theorem ForcingBudget.Dominates.scaleState_mono {bf : ForcingBudget} {P : FrozenProfile}
    {A : VelocityApproximation} {W₂ R : PerturbationState} {ψ : ℝ^2 → ℝ} {x : ℝ^2} {s s' : ℝ}
    (h : (bf.scaleState s).Dominates P A W₂ R ψ x) (hx : x ∈ quadrant) (hs : 0 < s)
    (hss : s ≤ s') :
    (bf.scaleState s').Dominates P A W₂ R ψ x where
  poissonVelocity := h.poissonVelocity
  transportRatio := ⟨le_mul_of_le_mul_of_le h.transportRatio.1 (abs_nonneg _) hs hss,
    le_mul_of_le_mul_of_le h.transportRatio.2 (abs_nonneg _) hs hss⟩
  strainFreeRatio := ⟨le_mul_of_le_mul_of_le h.strainFreeRatio.1 (abs_nonneg _) hs hss,
    le_mul_of_le_mul_of_le h.strainFreeRatio.2 (abs_nonneg _) hs hss⟩
  strainFreeGradient := ⟨le_mul_of_le_mul_of_le h.strainFreeGradient.1 (abs_nonneg _) hs hss,
    le_mul_of_le_mul_of_le h.strainFreeGradient.2.1 (abs_nonneg _) hs hss,
    le_mul_of_le_mul_of_le h.strainFreeGradient.2.2 (abs_nonneg _) hs hss⟩
  finiteRankNonlinear i := le_mul_of_le_mul_of_le (h.finiteRankNonlinear i)
    (mul_nonneg (abs_nonneg _) (decayWeight_pos i hx).le) hs hss
  residualOperator i := le_mul_of_le_mul_of_le (h.residualOperator i)
    (mul_nonneg (abs_nonneg _) (decayWeight_pos i hx).le) hs hss

/-! ### The strain budgets for the relaxed forcing budget -/

/-- The transport bound of the relaxed forcing budget is `q` times that of the budget: it is
positively homogeneous in all the ratio tables together. -/
theorem ForcingBudget.strainTransportBound_relax (bf : ForcingBudget) {q : ℝ} (hq : 0 ≤ q)
    (k : Fin 4) (y : ℝ^2) :
    (bf.relax q).strainTransportBound k y = q * bf.strainTransportBound k y := by
  unfold ForcingBudget.strainTransportBound
  split_ifs <;> simp only [ForcingBudget.relax_transportRatio, ForcingBudget.relax_strainFreeRatio]
  · ring
  · rw [← mul_add, PDE.Analysis.boxStripSupport_scale hq]

/-- **The nonlinear strain integrand of the relaxed forcing budget** is at most `q²` times the
integrand of the budget: it is linear in the transport, gradient and residual-operator tables
(multiplied by `q`) and in the finite-rank table (multiplied by `q²`), and the local residual
budget and the strain-free ratio tables are nonnegative. -/
theorem strainNonlinearIntegrand_relax_le {P : FrozenProfile} {A : VelocityApproximation}
    {r : ResidualBudget} (hR : ResidualCertificates P A r) {bf : ForcingBudget}
    (hn : bf.Nonneg) (hs : ∀ y ∈ quadrant, ∀ j, 0 ≤ bf.strainFreeRatio j y) {q : ℝ} (hq : 1 ≤ q)
    (k : Fin 4) {y : ℝ^2} (hy : y ∈ quadrant) :
    strainNonlinearIntegrand r (bf.relax q) k y ≤ q ^ 2 * strainNonlinearIntegrand r bf k y := by
  obtain ⟨-, -, htr, hsg, hfr⟩ := hn y hy
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hq2 : q ≤ q ^ 2 := le_sq_of_one_le hq
  have h1q2 : 1 ≤ q ^ 2 := one_le_pow₀ hq
  set j := strainComponent k
  have hrd : 0 ≤ r.decay (Fin.castSucc j) y :=
    (mul_nonneg (abs_nonneg _) (decayWeight_pos _ hy).le).trans (hR.decay _ y hy)
  have hE : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hφ := (decayWeight_pos (Fin.castSucc j) hy).le
  have hφM := fun i ↦ (strainWeight_pos i hy).le
  set w := |strainCutoff k y * strainKernel y|
  have hw : 0 ≤ w := abs_nonneg _
  have hT : 0 ≤ bf.strainTransportBound k y :=
    ForcingBudget.strainTransportBound_nonneg htr (hs y hy)
  have hpi : (0 : ℝ) ≤ 4 / Real.pi := by positivity
  have key : ∀ {u v : ℝ}, 0 ≤ v → u ≤ q * v → u ≤ q ^ 2 * v := fun hv h ↦
    h.trans (mul_le_mul_of_nonneg_right hq2 hv)
  have t1 : energyThreshold * (q * bf.strainTransportBound k y) /
      strainWeight (Fin.castSucc j) y ≤ q ^ 2 * (energyThreshold * bf.strainTransportBound k y /
        strainWeight (Fin.castSucc j) y) := by
    refine key (div_nonneg (mul_nonneg hE hT) (hφM _)) (le_of_eq ?_)
    ring
  have t2 : w * ((r.decay (Fin.castSucc j) y + q ^ 2 * bf.finiteRankNonlinear (Fin.castSucc j) y +
      q * bf.residualOperator (Fin.castSucc j) y) / decayWeight (Fin.castSucc j) y) ≤
      q ^ 2 * (w * ((r.decay (Fin.castSucc j) y + bf.finiteRankNonlinear (Fin.castSucc j) y +
        bf.residualOperator (Fin.castSucc j) y) / decayWeight (Fin.castSucc j) y)) := by
    have hnum : r.decay (Fin.castSucc j) y + q ^ 2 * bf.finiteRankNonlinear (Fin.castSucc j) y +
        q * bf.residualOperator (Fin.castSucc j) y ≤ q ^ 2 * (r.decay (Fin.castSucc j) y +
          bf.finiteRankNonlinear (Fin.castSucc j) y + bf.residualOperator (Fin.castSucc j) y) := by
      have := mul_le_mul_of_nonneg_right hq2 (hfr (Fin.castSucc j)).2
      have := mul_le_mul_of_nonneg_right h1q2 hrd
      nlinarith
    calc _ ≤ w * (q ^ 2 * (r.decay (Fin.castSucc j) y +
            bf.finiteRankNonlinear (Fin.castSucc j) y + bf.residualOperator (Fin.castSucc j) y) /
            decayWeight (Fin.castSucc j) y) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hφ) hw
      _ = _ := by ring
  have t3 : w * (energyThreshold * (q * bf.strainFreeGradient 0 y) / strainWeight 1 y +
      energyThreshold * (q * bf.strainFreeGradient 1 y) / strainWeight 2 y) ≤
      q ^ 2 * (w * (energyThreshold * bf.strainFreeGradient 0 y / strainWeight 1 y +
        energyThreshold * bf.strainFreeGradient 1 y / strainWeight 2 y)) := by
    refine key (mul_nonneg hw (add_nonneg (div_nonneg (mul_nonneg hE (hsg 0)) (hφM 1))
      (div_nonneg (mul_nonneg hE (hsg 1)) (hφM 2)))) (le_of_eq ?_)
    ring
  unfold strainNonlinearIntegrand
  simp only [ForcingBudget.strainTransportBound_relax _ hq0,
    ForcingBudget.relax_finiteRankNonlinear, ForcingBudget.relax_residualOperator,
    ForcingBudget.relax_strainFreeGradient]
  split_ifs with hj
  · rw [add_zero, add_zero]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add t1 t2) hpi]
  · nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add t1 t2) t3) hpi]

/-- Scaling the nonlinear tables by `q` costs at most `q²` times the joint price, including
the origin multiplier; the linear density uses the unchanged remainder tables. -/
theorem StrainBounds.joint_relax_le {P : FrozenProfile} {D : FiniteRankData}
    {lbar : ℝ} {bs : ScalarBudget} {br : ResidualBudget} {bt : SpaceTimeBudget D}
    {bf : ForcingBudget} (hS : StrainBounds P D lbar bs br bt bf)
    (hR : ResidualCertificates P D.approx br) (hn : bf.Nonneg)
    (hs : ∀ y ∈ quadrant, ∀ j, 0 ≤ bf.strainFreeRatio j y) {q : ℝ} (hq : 1 ≤ q) (k : Fin 4) :
    (∫⁻ y in quadrant, ENNReal.ofReal (P.strainLinearIntegrand (bf.relax q) k y +
      strainNonlinearIntegrand br (bf.relax q) k y)) + ENNReal.ofReal (strainEnergyScale k *
      (scalarScale 2 * energyThreshold + |P.poissonStrain|) * energyThreshold) ≤
      ENNReal.ofReal (q ^ 2 * (bs.strainLinear k + bs.strainNonlinear k)) := by
  apply PDE.Analysis.lintegral_joint_relax_le (one_le_pow₀ hq) _ (hS.joint_le k)
  filter_upwards [ae_restrict_mem (μ := volume) isOpen_quadrant.measurableSet] with y hy
  exact strainNonlinearIntegrand_relax_le hR hn hs hq k hy

end Boussinesq.BoundaryBlowup
