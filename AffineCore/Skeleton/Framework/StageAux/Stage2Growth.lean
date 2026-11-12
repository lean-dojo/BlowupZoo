/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Design.Statement.Protocol.StageField
public import AffineCore.Design.Statement.Protocol.Protocol
import AffineCore.Framework.ODE.Linear
import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.PlantFacts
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
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The growth of the second stage

With two layers the growth control is identically zero (`growthControl_two_eq_zero`), so during the
growth of the second stage the stirring angle and the first layer stand still and the second layer
grows on a frozen background. We write the stage field with two layers in coordinates: the strain
and gradient below the second layer (`Dbelow_two`, `Gbelow_two`) and the components of `growthField`
and `fieldWith`.

`QuietRun` is a solution of the field with a control that stays zero, started with the first layer
landed and still. Along it the angle, the first layer, the second flow map and the coefficients of
the second layer are all constant, and `QuietRun.acoef_one_val` evaluates the coefficient `a` of the
second layer explicitly. `GrowthRun` is a growth solution started the same way, and
`GrowthRun.quietRun` shows it is quiet.
-/

public section

noncomputable section

open Set Filter Topology
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage2Growth

/-- The feedback through layer index `0` is zero. -/
theorem feedbackIdx_eq_zero_of_val_eq_zero {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (x : StageState m) (i : Fin m) (hi : i.val = 0) : Readings.feedbackIdx eta P t x i = 0 := by
  unfold Readings.feedbackIdx
  rw [Finset.sum_eq_zero, neg_zero, zero_div]
  intro k _
  rw [ite_eq_right]
  intro hk
  exact Nat.not_lt_zero _ (hi ▸ (Fin.lt_def.1 hk))

/-- For any number of layers, the feedback below the first layer is zero. -/
theorem feedback_one_eq_zero_allStages {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (x : StageState m) :
    Readings.feedback eta P t x 1 = 0 := by
  unfold Readings.feedback
  split_ifs with h
  · exact feedbackIdx_eq_zero_of_val_eq_zero eta P t x _ rfl
  · rfl

/-- With two layers the growth control is identically zero. -/
theorem growthControl_two_eq_zero (pr : SteerProfiles) (P : Planting 2) (t : ℝ) (x : StageState 2) :
    StageField.growthControl pr P t x = 0 :=
  feedback_one_eq_zero_allStages pr.eta P t x

/-- The strain below the first layer is the pure rotation `psidot · rotGen` of the base. -/
theorem Dbelow_one_allStages {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (x : StageState m) (psidot : ℝ) :
    Readings.Dbelow eta P t x psidot 1 = psidot • Mat2.rotGen := by
  unfold Readings.Dbelow
  rw [Finset.sum_eq_zero, add_zero]
  intro i _
  rw [ite_eq_right]
  omega

/-- The strain below the second layer: the base rotation `psidot · rotGen` plus the shear of the
first layer, `ramp_0 · Omega_0` times the outer product of `ê_0^⊥` and `ê_0`. -/
theorem Dbelow_two (eta : ℝ → ℝ) (P : Planting 2) (t : ℝ) (x : StageState 2) (psidot : ℝ) :
    Readings.Dbelow eta P t x psidot 2 = psidot • Mat2.rotGen +
      (Readings.ramp eta P t 0 * x.Omega 0) •
        Mat2.outer (Mat2.perp (Readings.ehat P x 0)) (Readings.ehat P x 0) := by
  unfold Readings.Dbelow
  rw [Fin.sum_univ_two]
  simp

/-- The temperature gradient below the second layer: `-A0` times the base direction plus
`ramp_0 · Theta_0 · N_0 · ζ_0` from the first layer. -/
theorem Gbelow_two (eta : ℝ → ℝ) (P : Planting 2) (t : ℝ) (x : StageState 2) :
    Readings.Gbelow eta P t x 2 = -(P.A0 • Readings.baseDir x) +
      (Readings.ramp eta P t 0 * x.Theta 0 * P.Nlay 0) • Readings.zeta P x 0 := by
  unfold Readings.Gbelow
  rw [Fin.sum_univ_two]
  simp

/-- With two layers the growth field does not move the stirring angle. -/
theorem growthField_psi (pr : SteerProfiles) (P : Planting 2) (t : ℝ) (x : StageState 2) :
    (StageField.growthField pr P t x).psi = 0 := by
  rw [StageField.growthField, StageField.fieldWith_psi, growthControl_two_eq_zero]

/-- With two layers the growth field does not move the first flow map. -/
theorem growthField_M_zero (pr : SteerProfiles) (P : Planting 2) (t : ℝ) (x : StageState 2) :
    (StageField.growthField pr P t x).M 0 = 0 := by
  rw [StageField.growthField, StageField.fieldWith_M, growthControl_two_eq_zero,
      Fin.val_zero, zero_add,
    Dbelow_one_allStages, show (0 : ℝ) • Mat2.rotGen = 0 from zero_smul ℝ (_ : Mat2),
      ContinuousLinearMap.zero_comp]

/-- In the growth field, `Omega_i' = b_i Theta_i`. -/
theorem growthField_Omega (pr : SteerProfiles) (P : Planting 2) (t : ℝ) (x : StageState 2)
    (i : Fin 2) : (StageField.growthField pr P t x).Omega i =
      Readings.bcoef P x i * x.Theta i := by rfl

/-- In the growth field, `Theta_i' = a_i Omega_i`. -/
theorem growthField_Theta (pr : SteerProfiles) (P : Planting 2) (t : ℝ) (x : StageState 2)
    (i : Fin 2) :
    (StageField.growthField pr P t x).Theta i = Readings.acoef pr.eta P t x i * x.Omega i := by rfl

/-- In the growth field with two layers the second flow map is sheared by the first layer:
`M_1' = (ramp_0 · Omega_0 · outer(ê_0^⊥, ê_0)) M_1`. -/
theorem growthField_M_one (pr : SteerProfiles) (P : Planting 2) (t : ℝ) (x : StageState 2) :
    (StageField.growthField pr P t x).M 1 =
      ((Readings.ramp pr.eta P t 0 * x.Omega 0) •
        Mat2.outer (Mat2.perp (Readings.ehat P x 0)) (Readings.ehat P x 0)).comp (x.M 1) := by
  rw [StageField.growthField, StageField.fieldWith_M, growthControl_two_eq_zero]
  have h : (1 : Fin 2).val + 1 = 2 := rfl
  rw [h, Dbelow_two, show (0 : ℝ) • Mat2.rotGen = 0 from zero_smul ℝ (_ : Mat2), zero_add]

/-- With control `ctl`, the first flow map rotates: `M_0' = (ctl · rotGen) M_0`. -/
theorem fieldWith_M_zero (eta : ℝ → ℝ) (P : Planting 2) (ctl : ℝ → StageState 2 → ℝ) (t : ℝ)
    (x : StageState 2) :
    (StageField.fieldWith eta P ctl t x).M 0 = (ctl t x • Mat2.rotGen).comp (x.M 0) := by
  rw [StageField.fieldWith_M, Fin.val_zero, zero_add, Dbelow_one_allStages]

/-- With control `ctl`, the second flow map follows the rotation `ctl · rotGen` plus the shear of
the first layer. -/
private theorem fieldWith_M_one (eta : ℝ → ℝ) (P : Planting 2) (ctl : ℝ → StageState 2 → ℝ) (t : ℝ)
    (x : StageState 2) :
    (StageField.fieldWith eta P ctl t x).M 1 =
      (ctl t x • Mat2.rotGen + (Readings.ramp eta P t 0 * x.Omega 0) •
        Mat2.outer (Mat2.perp (Readings.ehat P x 0)) (Readings.ehat P x 0)).comp (x.M 1) := by
  rw [StageField.fieldWith_M]
  have h : (1 : Fin 2).val + 1 = 2 := rfl
  rw [h, Dbelow_two]

/-- A plane vector with first coordinate zero and positive second coordinate has length equal to its
second coordinate. -/
private theorem norm_eq_snd_of_fst_eq_zero {v : R2} (h0 : v 0 = 0) (h1 : 0 < v 1) : ‖v‖ = v 1 := by
  have hsq : ‖v‖ ^ 2 = (v 1) ^ 2 := by
    rw [normSq_coord, h0]
    ring
  have hnn : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith [hsq, hnn, h1]

/-- A quiet run on `[a, b]`: a solution in `U` of the stage field with control `ctl`, along which
the control is zero, starting with `(ζ_0)_0 = 0` and `Omega_0 = 0`. -/
structure QuietRun (eta : ℝ → ℝ) (P : Planting 2) (ctl : ℝ → StageState 2 → ℝ)
    (U : Set (StageState 2)) (a b : ℝ) (x : ℝ → StageState 2) : Prop where
  /-- The trajectory solves the field with control `ctl` in `U` on `[a, b]`. -/
  solves : ODE.SolvesOn (StageField.fieldWith eta P ctl) U a b x
  /-- The control vanishes along the trajectory. -/
  quiet : ∀ t ∈ Icc a b, ctl t (x t) = 0
  /-- The first covector is vertical at the start. -/
  landed : (Readings.zeta P (x a) 0) 0 = 0
  /-- The vorticity amplitude of the first layer starts at zero. -/
  Omega_init : (x a).Omega 0 = 0

namespace QuietRun

/-- Along a quiet run the stirring angle is constant. -/
theorem psi_eq {eta : ℝ → ℝ} {P : Planting 2} {ctl : ℝ → StageState 2 → ℝ} {U : Set (StageState 2)}
    {a b : ℝ} {x : ℝ → StageState 2} (h : QuietRun eta P ctl U a b x) :
    ∀ t ∈ Icc a b, (x t).psi = (x a).psi := by
  refine ODE.eq_of_hasDerivAt_zero (f := fun s ↦ (x s).psi)
    (StageState.continuous_psi.comp_continuousOn h.solves.cont) ?_
  intro t ht
  have := StageState.hasDerivAt_psi (h.solves.derivAt t ht)
  rwa [StageField.fieldWith_psi, h.quiet t (Ioo_subset_Icc_self ht)] at this

/-- Along a quiet run the first flow map is constant. -/
private theorem M_zero_eq {eta : ℝ → ℝ} {P : Planting 2} {ctl : ℝ → StageState 2 → ℝ}
    {U : Set (StageState 2)}
    {a b : ℝ} {x : ℝ → StageState 2} (h : QuietRun eta P ctl U a b x) :
    ∀ t ∈ Icc a b, (x t).M 0 = (x a).M 0 := by
  refine Stage1Basics.mat_eq_of_hasDerivAt_zero
      ((StageState.continuous_M 0).comp_continuousOn h.solves.cont) ?_
  intro t ht
  have := StageState.hasDerivAt_M (h.solves.derivAt t ht) 0
  rwa [fieldWith_M_zero, h.quiet t (Ioo_subset_Icc_self ht), show (0 : ℝ) • Mat2.rotGen =
      0 from zero_smul ℝ (_ : Mat2),
    ContinuousLinearMap.zero_comp] at this

/-- Along a quiet run the first covector is constant. -/
theorem zeta_zero_eq {eta : ℝ → ℝ} {P : Planting 2} {ctl : ℝ → StageState 2 → ℝ}
    {U : Set (StageState 2)}
    {a b : ℝ} {x : ℝ → StageState 2} (h : QuietRun eta P ctl U a b x) :
    ∀ t ∈ Icc a b, Readings.zeta P (x t) 0 = Readings.zeta P (x a) 0 := by
  intro t ht
  unfold Readings.zeta
  rw [h.M_zero_eq t ht]

/-- Along a quiet run the first covector stays vertical, `(ζ_0)_0 = 0`. -/
theorem zeta_zero_fst_eq_zero {eta : ℝ → ℝ} {P : Planting 2} {ctl : ℝ → StageState 2 → ℝ}
    {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2} (h : QuietRun eta P ctl U a b x) :
    ∀ t ∈ Icc a b, (Readings.zeta P (x t) 0) 0 = 0 := by
  intro t ht
  rw [h.zeta_zero_eq t ht, h.landed]

/-- Along a quiet run the coefficient `b_0 = N_0 (ζ_0)_0` of the first layer is zero. -/
private theorem bcoef_zero_eq_zero {eta : ℝ → ℝ} {P : Planting 2} {ctl : ℝ → StageState 2 → ℝ}
    {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2} (h : QuietRun eta P ctl U a b x) :
    ∀ t ∈ Icc a b, Readings.bcoef P (x t) 0 = 0 := by
  intro t ht
  unfold Readings.bcoef
  rw [h.zeta_zero_fst_eq_zero t ht, mul_zero]

/-- Along a quiet run `Omega_0` stays zero, since its derivative `b_0 Theta_0` vanishes. -/
theorem Omega_zero_eq_zero {eta : ℝ → ℝ} {P : Planting 2} {ctl : ℝ → StageState 2 → ℝ}
    {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2} (h : QuietRun eta P ctl U a b x) :
    ∀ t ∈ Icc a b, (x t).Omega 0 = 0 := by
  have key : ∀ t ∈ Icc a b, (x t).Omega 0 = (x a).Omega 0 := by
    refine ODE.eq_of_hasDerivAt_zero (f := fun s ↦ (x s).Omega 0)
      ((StageState.continuous_Omega 0).comp_continuousOn h.solves.cont) ?_
    intro t ht
    have := StageState.hasDerivAt_Omega (h.solves.derivAt t ht) 0
    rwa [StageField.fieldWith_Omega,
        h.bcoef_zero_eq_zero t (Ioo_subset_Icc_self ht), zero_mul] at this
  intro t ht
  rw [key t ht, h.Omega_init]

/-- Along a quiet run `Theta_0` is constant, since its derivative `a_0 Omega_0` vanishes. -/
private theorem Theta_zero_eq {eta : ℝ → ℝ} {P : Planting 2} {ctl : ℝ → StageState 2 → ℝ}
    {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2} (h : QuietRun eta P ctl U a b x) :
    ∀ t ∈ Icc a b, (x t).Theta 0 = (x a).Theta 0 := by
  refine ODE.eq_of_hasDerivAt_zero (f := fun s ↦ (x s).Theta 0)
    ((StageState.continuous_Theta 0).comp_continuousOn h.solves.cont) ?_
  intro t ht
  have := StageState.hasDerivAt_Theta (h.solves.derivAt t ht) 0
  rwa [StageField.fieldWith_Theta,
      h.Omega_zero_eq_zero t (Ioo_subset_Icc_self ht), mul_zero] at this

/-- Along a quiet run the second flow map is constant: no rotation and no shear from the still first
layer. -/
theorem M_one_eq {eta : ℝ → ℝ} {P : Planting 2} {ctl : ℝ → StageState 2 → ℝ}
    {U : Set (StageState 2)}
    {a b : ℝ} {x : ℝ → StageState 2} (h : QuietRun eta P ctl U a b x) :
    ∀ t ∈ Icc a b, (x t).M 1 = (x a).M 1 := by
  refine Stage1Basics.mat_eq_of_hasDerivAt_zero
      ((StageState.continuous_M 1).comp_continuousOn h.solves.cont) ?_
  intro t ht
  have := StageState.hasDerivAt_M (h.solves.derivAt t ht) 1
  rwa [fieldWith_M_one, h.quiet t (Ioo_subset_Icc_self ht),
      h.Omega_zero_eq_zero t (Ioo_subset_Icc_self ht), mul_zero,
    show (0 : ℝ) • Mat2.rotGen = 0 from zero_smul ℝ (_ : Mat2), zero_add,
    show (0 : ℝ) • Mat2.outer (Mat2.perp (Readings.ehat P (x t) 0)) (Readings.ehat P (x t) 0) = 0
      from zero_smul ℝ (_ : Mat2), ContinuousLinearMap.zero_comp] at this

/-- Along a quiet run the second covector is constant. -/
theorem zeta_one_eq {eta : ℝ → ℝ} {P : Planting 2} {ctl : ℝ → StageState 2 → ℝ}
    {U : Set (StageState 2)}
    {a b : ℝ} {x : ℝ → StageState 2} (h : QuietRun eta P ctl U a b x) :
    ∀ t ∈ Icc a b, Readings.zeta P (x t) 1 = Readings.zeta P (x a) 1 := by
  intro t ht
  unfold Readings.zeta
  rw [h.M_one_eq t ht]

/-- Along a quiet run the coefficient `b_1` of the second layer is constant. -/
theorem bcoef_one_eq {eta : ℝ → ℝ} {P : Planting 2} {ctl : ℝ → StageState 2 → ℝ}
    {U : Set (StageState 2)}
    {a b : ℝ} {x : ℝ → StageState 2} (h : QuietRun eta P ctl U a b x) :
    ∀ t ∈ Icc a b, Readings.bcoef P (x t) 1 = Readings.bcoef P (x a) 1 := by
  intro t ht
  unfold Readings.bcoef
  rw [h.zeta_one_eq t ht]

/-- Along a quiet run the base direction is constant. -/
private theorem baseDir_const {eta : ℝ → ℝ} {P : Planting 2} {ctl : ℝ → StageState 2 → ℝ}
    {U : Set (StageState 2)}
    {a b : ℝ} {x : ℝ → StageState 2} (h : QuietRun eta P ctl U a b x) :
    ∀ t ∈ Icc a b, Readings.baseDir (x t) = Readings.baseDir (x a) := by
  intro t ht
  unfold Readings.baseDir
  rw [h.psi_eq t ht]

/-- Along a quiet run on which the first layer's ramp equals `1`, the gradient below the second
layer is constant. -/
private theorem Gbelow_two_const {eta : ℝ → ℝ} {P : Planting 2} {ctl : ℝ → StageState 2 → ℝ}
    {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2} (h : QuietRun eta P ctl U a b x)
    (hw : ∀ t ∈ Icc a b, Readings.ramp eta P t 0 = 1) :
    ∀ t ∈ Icc a b, Readings.Gbelow eta P t (x t) 2 = Readings.Gbelow eta P a (x a) 2 := by
  intro t ht
  rw [Gbelow_two, Gbelow_two, hw t ht, hw a ⟨le_rfl, ht.1.trans ht.2⟩, h.Theta_zero_eq t ht,
    h.zeta_zero_eq t ht, h.baseDir_const t ht]

/-- Along a quiet run on which the first layer's ramp equals `1`, the coefficient `a_1` of the
second layer is constant. -/
theorem acoef_one_eq {eta : ℝ → ℝ} {P : Planting 2} {ctl : ℝ → StageState 2 → ℝ}
    {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2} (h : QuietRun eta P ctl U a b x)
    (hw : ∀ t ∈ Icc a b, Readings.ramp eta P t 0 = 1) :
    ∀ t ∈ Icc a b, Readings.acoef eta P t (x t) 1 = Readings.acoef eta P a (x a) 1 := by
  intro t ht
  unfold Readings.acoef
  have h2 : (1 : Fin 2).val + 1 = 2 := rfl
  rw [h2, h.Gbelow_two_const hw t ht, h.zeta_one_eq t ht]

/-- If the second flow map starts at the identity and the second planting covector is `unitAt s₂`,
the second covector is `unitAt s₂` along the whole quiet run. -/
private theorem zeta_one_val {eta : ℝ → ℝ} {P : Planting 2} {ctl : ℝ → StageState 2 → ℝ}
    {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2} (h : QuietRun eta P ctl U a b x)
    {s₂ : ℝ} (hM2 : (x a).M 1 = ContinuousLinearMap.id ℝ R2) (hp2 : P.p 1 = Mat2.unitAt s₂) :
    ∀ t ∈ Icc a b, Readings.zeta P (x t) 1 = Mat2.unitAt s₂ := by
  intro t ht
  rw [h.zeta_one_eq t ht]
  unfold Readings.zeta
  rw [hM2, hp2, Mat2.cotrans_id_apply]

/-- If `(ζ_0)_1 > 0` at the start of a quiet run, then `‖ζ_0‖` equals that starting value along the
run. -/
private theorem norm_zeta_zero_val {eta : ℝ → ℝ} {P : Planting 2} {ctl : ℝ → StageState 2 → ℝ}
    {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2} (h : QuietRun eta P ctl U a b x)
    (hz1 : 0 < (Readings.zeta P (x a) 0) 1) :
    ∀ t ∈ Icc a b, ‖Readings.zeta P (x t) 0‖ = (Readings.zeta P (x a) 0) 1 := by
  intro t ht
  rw [h.zeta_zero_eq t ht]
  exact norm_eq_snd_of_fst_eq_zero h.landed hz1

/-- The coefficient of the second layer along a quiet run with ramp `1`, second flow map starting at
the identity, second planting covector `unitAt s₂`, `(ζ_0)_1 > 0` and angle `sStar` at the start:
`a_1 = (A0 sin(s₂ + sStar) + Aamp_0 sin s₂) / N_1`. -/
theorem acoef_one_val {eta : ℝ → ℝ} {P : Planting 2} {ctl : ℝ → StageState 2 → ℝ}
    {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2} (h : QuietRun eta P ctl U a b x)
    {s₂ sStar : ℝ} (hw : ∀ t ∈ Icc a b, Readings.ramp eta P t 0 = 1)
    (hM2 : (x a).M 1 = ContinuousLinearMap.id ℝ R2) (hp2 : P.p 1 = Mat2.unitAt s₂)
    (hz1 : 0 < (Readings.zeta P (x a) 0) 1) (hpsi : (x a).psi = sStar) :
    ∀ t ∈ Icc a b, Readings.acoef eta P t (x t) 1 =
      (P.A0 * Real.sin (s₂ + sStar) + Readings.Aamp P (x a) 0 * Real.sin s₂) / P.Nlay 1 := by
  intro t ht
  have h0 : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  rw [h.acoef_one_eq hw t ht]
  unfold Readings.acoef
  have h2 : (1 : Fin 2).val + 1 = 2 := rfl
  have hz2 : Readings.zeta P (x a) 1 = Mat2.unitAt s₂ := h.zeta_one_val hM2 hp2 a h0
  have hn : ‖Readings.zeta P (x a) 0‖ = (Readings.zeta P (x a) 0) 1 := h.norm_zeta_zero_val hz1 a h0
  rw [h2, Gbelow_two, hw a h0, hz2, Stage1Basics.norm_unitAt, Readings.baseDir_eq, hpsi]
  unfold Readings.Aamp Readings.Pamp
  rw [hn, inner_coord, (Mat2.perp_coord _).1, (Mat2.perp_coord _).2, (Mat2.unitAt_coord s₂).1,
    (Mat2.unitAt_coord s₂).2]
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  rw [(Mat2.unitAt_coord (-sStar)).1, (Mat2.unitAt_coord (-sStar)).2, h.landed, Real.sin_neg,
    Real.cos_neg, Real.sin_add]
  ring

end QuietRun

/-- A growth run on `[t₀, c]`: a solution in `U` of the growth field starting with the first layer
landed, `(ζ_0)_0 = 0`, and `Omega_0 = 0`. -/
structure GrowthRun (pr : SteerProfiles) (P : Planting 2) (U : Set (StageState 2)) (t₀ c : ℝ)
    (x : ℝ → StageState 2) : Prop where
  /-- The trajectory solves the growth field in `U` on `[t₀, c]`. -/
  solves : ODE.SolvesOn (StageField.growthField pr P) U t₀ c x
  /-- The first covector is vertical at the start. -/
  landed : (Readings.zeta P (x t₀) 0) 0 = 0
  /-- The vorticity amplitude of the first layer starts at zero. -/
  Omega_init : (x t₀).Omega 0 = 0

namespace GrowthRun

/-- A growth run of the second stage is a quiet run of the growth control, which is zero. -/
theorem quietRun {pr : SteerProfiles} {P : Planting 2} {U : Set (StageState 2)} {t₀ c : ℝ}
    {x : ℝ → StageState 2} (h : GrowthRun pr P U t₀ c x) :
    QuietRun pr.eta P (StageField.growthControl pr P) U t₀ c x where
  solves := h.solves
  quiet := fun t _ ↦ growthControl_two_eq_zero pr P t (x t)
  landed := h.landed
  Omega_init := h.Omega_init

/-- The explicit coefficient `a_1 = (A0 sin(s₂ + sStar) + Aamp_0 sin s₂) / N_1` along a growth run
with ramp `1`, under the same starting conditions as `QuietRun.acoef_one_val`. -/
theorem acoef_one_val {pr : SteerProfiles} {P : Planting 2} {U : Set (StageState 2)} {t₀ c : ℝ}
    {x : ℝ → StageState 2} (h : GrowthRun pr P U t₀ c x) {s₂ sStar : ℝ}
    (hw : ∀ t ∈ Icc t₀ c, Readings.ramp pr.eta P t 0 = 1)
    (hM2 : (x t₀).M 1 = ContinuousLinearMap.id ℝ R2) (hp2 : P.p 1 = Mat2.unitAt s₂)
    (hz1 : 0 < (Readings.zeta P (x t₀) 0) 1) (hpsi : (x t₀).psi = sStar) :
    ∀ t ∈ Icc t₀ c, Readings.acoef pr.eta P t (x t) 1 =
      (P.A0 * Real.sin (s₂ + sStar) + Readings.Aamp P (x t₀) 0 * Real.sin s₂) / P.Nlay 1 :=
  h.quietRun.acoef_one_val hw hM2 hp2 hz1 hpsi

end GrowthRun

end Stage2Growth
end StageAux
end Skeleton
end AffineCore
