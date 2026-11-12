/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Design.Statement.Protocol.StageField
import AffineCore.Framework.ODE.Linear
import AffineCore.Framework.ODE.Gronwall
import AffineCore.Framework.ODE.Stage1Basics
public import AffineCore.Skeleton.Framework.StageAux.Stage2Growth
import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.Stage1Controls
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The quiet blend of the second stage

On the blend of the second stage (two layers, stage index `1`) the steering curve is constant, so
the control reduces to the feedback `(1 - omega1) · ramp · Omega_0 · Rfb` of the first layer.
`BlendRun` packages a blend solution that starts with the first layer landed, `(ζ_0)_0 = 0` and
`Omega_0 = 0`. The pair `((ζ_0)_0, Omega_0)` then solves a linear system with bounded coefficient
`blendCoef`, and `pair_eq_zero_of_abs_deriv_le` (a Grönwall argument on `u^2 + v^2`) keeps it at
zero.

The result is `BlendRun.quietRun`: the control vanishes along the whole blend, which makes the run a
`QuietRun` of `Stage2Growth`. `quietRun_of_nonvanishing` and `quietRun_of_Uopen` supply the bound on
`blendCoef` from continuity when the covectors and determinants stay away from zero, for instance
inside the open set `StageField.Uopen`.
-/

public section

noncomputable section

open Set Filter Topology
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage2Blend

/-- The coordinates of the cotransport `M^{-T} p` of a covector by a 2 by 2 matrix: the inverse
determinant times the adjugate applied to `p`. -/
private theorem cotrans_apply_coord (M : Mat2) (p : R2) :
    Mat2.cotrans M p 0 =
        (Mat2.det M)⁻¹ * (Mat2.entry M 1 1 * p 0 + -(Mat2.entry M 1 0) * p 1) ∧
      Mat2.cotrans M p 1 =
        (Mat2.det M)⁻¹ * (-(Mat2.entry M 0 1) * p 0 + Mat2.entry M 0 0 * p 1) := by
  obtain ⟨h0, h1⟩ := Mat2.ofEntries_apply (Mat2.entry M 1 1) (-(Mat2.entry M 1 0))
    (-(Mat2.entry M 0 1)) (Mat2.entry M 0 0) p
  rw [← h0, ← h1]
  exact ⟨rfl, rfl⟩

/-- The feedback factor of the second layer, `-(ê_0)_0 ⟨ê_0^⊥, ζ_1⟩ / (ζ_1)_1`, where `ê_0` is the
unit covector of the first layer and `ζ_1` the covector of the second. -/
def Rfb (P : Planting 2) (x : StageState 2) : ℝ :=
  -((Readings.ehat P x 0) 0 * inner ℝ (Mat2.perp (Readings.ehat P x 0)) (Readings.zeta P x 1)) /
    (Readings.zeta P x 1) 1

/-- The feedback contributed through layer index `1` is `ramp_0 · Omega_0 · Rfb`. -/
theorem feedbackIdx_one (eta : ℝ → ℝ) (P : Planting 2) (t : ℝ) (x : StageState 2) :
    Readings.feedbackIdx eta P t x 1 = Readings.ramp eta P t 0 * x.Omega 0 * Rfb P x := by
  unfold Readings.feedbackIdx Rfb
  rw [Fin.sum_univ_two]
  simp
  ring

/-- With two layers the total feedback is the one through layer index `1`. -/
private theorem feedback_two (eta : ℝ → ℝ) (P : Planting 2) (t : ℝ) (x : StageState 2) :
    Readings.feedback eta P t x 2 = Readings.feedbackIdx eta P t x 1 := by rfl

/-- The stage control with two layers in coordinates: the blended feedback
`(1 - omega1)(ramp_0 · Omega_0 · Rfb)` minus `Zdot / topZeta2`. -/
theorem control_two (pr : SteerProfiles) (P : Planting 2) (c : StageClock) (F : StageFrozen) (t : ℝ)
    (x : StageState 2) :
    StageField.control pr P c F t x =
      (1 - StageField.omega1 pr c F t) * (Readings.ramp pr.eta P t 0 * x.Omega 0 * Rfb P x) -
        StageField.Zdot pr c F t / StageField.topZeta2 P x := by
  unfold StageField.control
  have h21 : (2 : ℕ) - 1 = 1 := rfl
  rw [h21, Stage2Growth.feedback_one_eq_zero_allStages, feedback_two, feedbackIdx_one]
  ring

/-- Two continuous functions on `[a, b]` with `|u'| ≤ K |v|` and `|v'| ≤ K |u|` inside and
`u a = v a = 0` vanish on all of `[a, b]`. The proof is Grönwall's inequality for `u^2 + v^2`. -/
private theorem pair_eq_zero_of_abs_deriv_le {u v u' v' : ℝ → ℝ} {K a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hdu : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t) (hdv : ∀ t ∈ Ioo a b, HasDerivAt v (v' t) t)
    (hbu : ∀ t ∈ Ioo a b, |u' t| ≤ K * |v t|) (hbv : ∀ t ∈ Ioo a b, |v' t| ≤ K * |u t|)
    (hua : u a = 0) (hva : v a = 0) : ∀ t ∈ Icc a b, u t = 0 ∧ v t = 0 := by
  set L : ℝ := max K 0
  have hL0 : 0 ≤ L := le_max_right _ _
  have hKL : K ≤ L := le_max_left _ _
  have hle : ∀ t ∈ Ioo a b, u' t * u t + u t * u' t + (v' t * v t + v t * v' t) ≤
      2 * L * (u t * u t + v t * v t) := by
    intro t ht
    have h1 : u t * u' t ≤ |u t| * (L * |v t|) := by
      calc u t * u' t ≤ |u t * u' t| := le_abs_self _
        _ = |u t| * |u' t| := abs_mul _ _
        _ ≤ |u t| * (L * |v t|) := mul_le_mul_of_nonneg_left
            ((hbu t ht).trans (mul_le_mul_of_nonneg_right hKL (abs_nonneg _))) (abs_nonneg _)
    have h2 : v t * v' t ≤ |v t| * (L * |u t|) := by
      calc v t * v' t ≤ |v t * v' t| := le_abs_self _
        _ = |v t| * |v' t| := abs_mul _ _
        _ ≤ |v t| * (L * |u t|) := mul_le_mul_of_nonneg_left
            ((hbv t ht).trans (mul_le_mul_of_nonneg_right hKL (abs_nonneg _))) (abs_nonneg _)
    have h3 : 2 * (|u t| * |v t|) ≤ u t * u t + v t * v t := by
      nlinarith [sq_nonneg (|u t| - |v t|), abs_mul_abs_self (u t), abs_mul_abs_self (v t)]
    nlinarith
  intro t ht
  have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo le_rfl ht.2
  have hd := fun s (hs : s ∈ Ioo a t) ↦
    ((hdu s (hsub hs)).mul (hdu s (hsub hs))).add ((hdv s (hsub hs)).mul (hdv s (hsub hs)))
  have hg := ODE.scalar_gronwall (k := fun _ ↦ 2 * L) ht.1
    (((hu.mul hu).add (hv.mul hv)).mono (Icc_subset_Icc le_rfl ht.2)) hd continuousOn_const
    fun s hs ↦ hle s (hsub hs)
  simp only [Pi.add_apply, Pi.mul_apply, hua, hva, mul_zero, add_zero] at hg
  exact mul_self_add_mul_self_eq_zero.1
    (le_antisymm hg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))

/-- The coefficient `(1 - omega1) · ramp_0 · Rfb · (ζ_0)_1` that couples `(ζ_0)_0` to `Omega_0`
during the blend. -/
def blendCoef (pr : SteerProfiles) (P : Planting 2) (c : StageClock) (F : StageFrozen) (t : ℝ)
    (x : StageState 2) : ℝ :=
  (1 - StageField.omega1 pr c F t) * Readings.ramp pr.eta P t 0 * Rfb P x * (Readings.zeta P x 0) 1

/-- A blend run of the second stage on `[a, b]`: a solution of the stage field in `U` along which
`Zdot = 0`, starting with the first layer landed (`(ζ_0)_0 = 0`), `Omega_0 = 0` and `M_0`
invertible. -/
structure BlendRun (pr : SteerProfiles) (P : Planting 2) (c : StageClock) (F : StageFrozen)
    (U : Set (StageState 2)) (a b : ℝ) (x : ℝ → StageState 2) : Prop where
  /-- The trajectory solves the stage field in `U` on `[a, b]`. -/
  solves : ODE.SolvesOn (StageField.field pr P c F) U a b x
  /-- The steering curve is constant on `[a, b]`. -/
  Zdot_zero : ∀ t ∈ Icc a b, StageField.Zdot pr c F t = 0
  /-- The first covector is vertical at the start, `(ζ_0)_0 = 0`. -/
  landed : (Readings.zeta P (x a) 0) 0 = 0
  /-- The vorticity amplitude of the first layer starts at zero. -/
  Omega_init : (x a).Omega 0 = 0
  /-- The first flow map starts invertible. -/
  det_init : Mat2.det ((x a).M 0) ≠ 0

namespace BlendRun

/-- A solution of the pre-steer field of a two-layer stage setup that starts landed, with
`Omega_0 = 0` and `M_0` invertible, is a blend run for the frozen data `frozenWith 0 0 0`. -/
theorem of_preField (pr : SteerProfiles) (th : StageField.Thresholds) (S : Protocol.StageSetup 1)
    {a b : ℝ} {x : ℝ → StageState 2}
    (hs : ODE.SolvesOn (S.preField pr th) (S.U th) a b x)
    (hl : (Readings.zeta S.P (x a) 0) 0 = 0) (hO : (x a).Omega 0 = 0)
    (hd : Mat2.det ((x a).M 0) ≠ 0) :
    BlendRun pr S.P S.clock (S.frozenWith pr th 0 0 0) (S.U th) a b x :=
  ⟨hs, fun t _ ↦ Stage1Controls.Zdot_eq_zero pr S.clock (S.frozenWith pr th 0 0 0)
    rfl rfl t, hl, hO, hd⟩

/-- Along a blend run the control is the blended feedback `(1 - omega1)(ramp_0 · Omega_0 · Rfb)`. -/
private theorem control_eq {pr : SteerProfiles} {P : Planting 2} {c : StageClock} {F : StageFrozen}
    {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2} (h : BlendRun pr P c F U a b x) :
    ∀ t ∈ Icc a b, StageField.control pr P c F t (x t) =
      (1 - StageField.omega1 pr c F t) *
        (Readings.ramp pr.eta P t 0 * (x t).Omega 0 * Rfb P (x t)) := by
  intro t ht
  rw [control_two, h.Zdot_zero t ht, zero_div, sub_zero]

/-- Along a blend run the first flow map rotates: `M_0' = (control · rotGen) M_0`. -/
private theorem hasDerivAt_M_zero {pr : SteerProfiles} {P : Planting 2} {c : StageClock}
    {F : StageFrozen}
    {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2} (h : BlendRun pr P c F U a b x) :
    ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (x s).M 0)
      ((StageField.control pr P c F t (x t) • Mat2.rotGen).comp ((x t).M 0)) t := by
  intro t ht
  have := StageState.hasDerivAt_M (h.solves.derivAt t ht) 0
  rwa [StageField.field, Stage2Growth.fieldWith_M_zero] at this

/-- The determinant of the first flow map is constant along a blend run. -/
private theorem det_M_zero_eq {pr : SteerProfiles} {P : Planting 2} {c : StageClock}
    {F : StageFrozen}
    {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2} (h : BlendRun pr P c F U a b x) :
    ∀ t ∈ Icc a b, Mat2.det ((x t).M 0) = Mat2.det ((x a).M 0) :=
  ODE.det_const_of_traceFree (D := fun t ↦ StageField.control pr P c F t (x t) • Mat2.rotGen)
    ((StageState.continuous_M 0).comp_continuousOn h.solves.cont) h.hasDerivAt_M_zero
    (fun t _ ↦ by rw [Mat2.tr_smul, Mat2.tr_rotGen, mul_zero])

/-- The first flow map stays invertible along a blend run. -/
private theorem det_M_zero_ne {pr : SteerProfiles} {P : Planting 2} {c : StageClock}
    {F : StageFrozen}
    {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2} (h : BlendRun pr P c F U a b x) :
    ∀ t ∈ Icc a b, Mat2.det ((x t).M 0) ≠ 0 := by
  intro t ht
  rw [h.det_M_zero_eq t ht]
  exact h.det_init

/-- Along a blend run the first coordinate of `ζ_0` has derivative `-control · (ζ_0)_1`. -/
private theorem hasDerivAt_zeta_zero_fst {pr : SteerProfiles} {P : Planting 2} {c : StageClock}
    {F : StageFrozen} {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2}
    (h : BlendRun pr P c F U a b x) :
    ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (Readings.zeta P (x s) 0) 0)
      (-(StageField.control pr P c F t (x t) * (Readings.zeta P (x t) 0) 1)) t := by
  intro t ht
  have hc := Mat2.hasDerivAt_cotrans_apply (h.hasDerivAt_M_zero t ht)
    (h.det_M_zero_ne t (Ioo_subset_Icc_self ht)) (P.p 0)
  have h0 := Stage1Basics.hasDerivAt_coord hc 0
  unfold Readings.zeta
  refine h0.congr_deriv ?_
  rw [PiLp.neg_apply, Mat2.apply_coord, Mat2.entry_transpose, Mat2.entry_transpose, Mat2.entry_smul,
    Mat2.entry_smul, Mat2.entry_rotGen.1, Mat2.entry_rotGen.2.2.1]
  ring

/-- Along a blend run `Omega_0' = N_0 · Theta_0 · (ζ_0)_0`. -/
private theorem hasDerivAt_Omega_zero {pr : SteerProfiles} {P : Planting 2} {c : StageClock}
    {F : StageFrozen} {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2}
    (h : BlendRun pr P c F U a b x) :
    ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ (x s).Omega 0)
      (P.Nlay 0 * (x t).Theta 0 * (Readings.zeta P (x t) 0) 0) t := by
  intro t ht
  have := StageState.hasDerivAt_Omega (h.solves.derivAt t ht) 0
  rw [StageField.field, StageField.fieldWith_Omega] at this
  unfold Readings.bcoef at this
  refine this.congr_deriv ?_
  ring

/-- The first coordinate of `ζ_0` is continuous on `[a, b]` along a blend run. -/
private theorem continuousOn_zeta_zero_fst {pr : SteerProfiles} {P : Planting 2} {c : StageClock}
    {F : StageFrozen} {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2}
    (h : BlendRun pr P c F U a b x) :
    ContinuousOn (fun s ↦ (Readings.zeta P (x s) 0) 0) (Icc a b) := by
  have hM : ContinuousOn (fun s ↦ (x s).M 0) (Icc a b) :=
    (StageState.continuous_M 0).comp_continuousOn h.solves.cont
  have hE : ∀ i k, ContinuousOn (fun s ↦ Mat2.entry ((x s).M 0) i k) (Icc a b) := fun i k ↦
    (Stage1Basics.continuous_entry i k).comp_continuousOn hM
  have hdet : ContinuousOn (fun s ↦ Mat2.det ((x s).M 0)) (Icc a b) := by
    unfold Mat2.det
    exact ((hE 0 0).mul (hE 1 1)).sub ((hE 0 1).mul (hE 1 0))
  have hform : ∀ s, (Readings.zeta P (x s) 0) 0 = (Mat2.det ((x s).M 0))⁻¹ *
      (Mat2.entry ((x s).M 0) 1 1 * P.p 0 0 + -(Mat2.entry ((x s).M 0) 1 0) * P.p 0 1) :=
    fun s ↦ (cotrans_apply_coord ((x s).M 0) (P.p 0)).1
  simp_rw [hform]
  exact (hdet.inv₀ (fun s hs ↦ h.det_M_zero_ne s hs)).mul
    (((hE 1 1).mul continuousOn_const).add ((hE 1 0).neg.mul continuousOn_const))

/-- If `|blendCoef| ≤ K` inside `(a, b)`, then `(ζ_0)_0` and `Omega_0` stay zero on all of `[a, b]`.
The pair solves a linear system with coefficients bounded by `K` and `N_0 |Theta_0|`, and
`pair_eq_zero_of_abs_deriv_le` applies. -/
private theorem zeta_zero_fst_and_Omega_zero_eq_zero {pr : SteerProfiles} {P : Planting 2}
    {c : StageClock} {F : StageFrozen} {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2}
    (h : BlendRun pr P c F U a b x) {K : ℝ}
    (hK : ∀ t ∈ Ioo a b, |blendCoef pr P c F t (x t)| ≤ K) :
    ∀ t ∈ Icc a b, (Readings.zeta P (x t) 0) 0 = 0 ∧ (x t).Omega 0 = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((StageState.continuous_Theta 0).comp_continuousOn h.solves.cont (s := Icc a b))
  refine pair_eq_zero_of_abs_deriv_le (K := max K (|P.Nlay 0| * C)) h.continuousOn_zeta_zero_fst
    ((StageState.continuous_Omega 0).comp_continuousOn h.solves.cont) h.hasDerivAt_zeta_zero_fst
    h.hasDerivAt_Omega_zero ?_ ?_ h.landed h.Omega_init
  · intro t ht
    rw [h.control_eq t (Ioo_subset_Icc_self ht)]
    have hcoef : (1 - StageField.omega1 pr c F t) *
        (Readings.ramp pr.eta P t 0 * (x t).Omega 0 * Rfb P (x t)) * (Readings.zeta P (x t) 0) 1 =
          blendCoef pr P c F t (x t) * (x t).Omega 0 := by cas
    rw [abs_neg, hcoef, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hK t ht).trans (le_max_left _ _)) (abs_nonneg _)
  · intro t ht
    have hΘ : |(x t).Theta 0| ≤ C := by
      have := hC t (Ioo_subset_Icc_self ht)
      rwa [Real.norm_eq_abs] at this
    rw [abs_mul, abs_mul]
    calc |P.Nlay 0| * |(x t).Theta 0| * |(Readings.zeta P (x t) 0) 0|
        ≤ |P.Nlay 0| * C * |(Readings.zeta P (x t) 0) 0| := by gcongr
      _ ≤ max K (|P.Nlay 0| * C) * |(Readings.zeta P (x t) 0) 0| :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-- With `blendCoef` bounded, `Omega_0` vanishes on `[a, b]`. -/
theorem Omega_zero_eq_zero {pr : SteerProfiles} {P : Planting 2} {c : StageClock}
    {F : StageFrozen} {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2}
    (h : BlendRun pr P c F U a b x) {K : ℝ}
    (hK : ∀ t ∈ Ioo a b, |blendCoef pr P c F t (x t)| ≤ K) :
    ∀ t ∈ Icc a b, (x t).Omega 0 = 0 :=
  fun t ht ↦ (h.zeta_zero_fst_and_Omega_zero_eq_zero hK t ht).2

/-- With `blendCoef` bounded, the control vanishes on `[a, b]`. -/
private theorem control_eq_zero {pr : SteerProfiles} {P : Planting 2} {c : StageClock}
    {F : StageFrozen} {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2}
    (h : BlendRun pr P c F U a b x) {K : ℝ}
    (hK : ∀ t ∈ Ioo a b, |blendCoef pr P c F t (x t)| ≤ K) :
    ∀ t ∈ Icc a b, StageField.control pr P c F t (x t) = 0 := by
  intro t ht
  rw [h.control_eq t ht, h.Omega_zero_eq_zero hK t ht, mul_zero, zero_mul, mul_zero]

/-- A blend run with bounded `blendCoef` is a quiet run of the stage control. -/
private theorem quietRun {pr : SteerProfiles} {P : Planting 2} {c : StageClock}
    {F : StageFrozen} {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2}
    (h : BlendRun pr P c F U a b x) {K : ℝ}
    (hK : ∀ t ∈ Ioo a b, |blendCoef pr P c F t (x t)| ≤ K) :
    Stage2Growth.QuietRun pr.eta P (StageField.control pr P c F) U a b x where
  solves := h.solves
  quiet := h.control_eq_zero hK
  landed := h.landed
  Omega_init := h.Omega_init

end BlendRun

/-- `Rfb` in coordinates, with the unit covector `ê_0` written as `ζ_0 / ‖ζ_0‖`. -/
private theorem Rfb_eq_coord (P : Planting 2) (x : StageState 2) :
    Rfb P x = -((1 / ‖Readings.zeta P x 0‖ * (Readings.zeta P x 0) 0) *
        (-(1 / ‖Readings.zeta P x 0‖ * (Readings.zeta P x 0) 1) * (Readings.zeta P x 1) 0 +
          1 / ‖Readings.zeta P x 0‖ * (Readings.zeta P x 0) 0 * (Readings.zeta P x 1) 1)) /
      (Readings.zeta P x 1) 1 := by
  unfold Rfb Readings.ehat Mat2.unitVec
  rw [inner_coord, (Mat2.perp_coord _).1, (Mat2.perp_coord _).2]
  simp only [PiLp.smul_apply, smul_eq_mul]

/-- Both coordinates of the covector `ζ_i` are continuous on `s` along a continuous trajectory whose
flow map `M i` stays invertible on `s`. -/
private theorem continuousOn_zeta_coord {x : ℝ → StageState 2} {s : Set ℝ} (hx : ContinuousOn x s)
    (P : Planting 2) (i : Fin 2) (hdet : ∀ t ∈ s, Mat2.det ((x t).M i) ≠ 0) :
    ContinuousOn (fun t ↦ (Readings.zeta P (x t) i) 0) s ∧
      ContinuousOn (fun t ↦ (Readings.zeta P (x t) i) 1) s := by
  have hM : ContinuousOn (fun t ↦ (x t).M i) s := (StageState.continuous_M i).comp_continuousOn hx
  have hE : ∀ j k, ContinuousOn (fun t ↦ Mat2.entry ((x t).M i) j k) s := fun j k ↦
    (Stage1Basics.continuous_entry j k).comp_continuousOn hM
  have hD : ContinuousOn (fun t ↦ Mat2.det ((x t).M i)) s := by
    unfold Mat2.det
    exact ((hE 0 0).mul (hE 1 1)).sub ((hE 0 1).mul (hE 1 0))
  have hDi : ContinuousOn (fun t ↦ (Mat2.det ((x t).M i))⁻¹) s := hD.inv₀ hdet
  constructor
  · have hform : ∀ t, (Readings.zeta P (x t) i) 0 = (Mat2.det ((x t).M i))⁻¹ *
        (Mat2.entry ((x t).M i) 1 1 * P.p i 0 + -(Mat2.entry ((x t).M i) 1 0) * P.p i 1) :=
      fun t ↦ (cotrans_apply_coord ((x t).M i) (P.p i)).1
    simp_rw [hform]
    exact hDi.mul (((hE 1 1).mul continuousOn_const).add ((hE 1 0).neg.mul continuousOn_const))
  · have hform : ∀ t, (Readings.zeta P (x t) i) 1 = (Mat2.det ((x t).M i))⁻¹ *
        (-(Mat2.entry ((x t).M i) 0 1) * P.p i 0 + Mat2.entry ((x t).M i) 0 0 * P.p i 1) :=
      fun t ↦ (cotrans_apply_coord ((x t).M i) (P.p i)).2
    simp_rw [hform]
    exact hDi.mul (((hE 0 1).neg.mul continuousOn_const).add ((hE 0 0).mul continuousOn_const))

/-- The length `‖ζ_i‖` is continuous on `s` along a continuous trajectory with `M i` invertible on
`s`. -/
theorem continuousOn_norm_zeta {x : ℝ → StageState 2} {s : Set ℝ} (hx : ContinuousOn x s)
    (P : Planting 2) (i : Fin 2) (hdet : ∀ t ∈ s, Mat2.det ((x t).M i) ≠ 0) :
    ContinuousOn (fun t ↦ ‖Readings.zeta P (x t) i‖) s := by
  obtain ⟨h0, h1⟩ := continuousOn_zeta_coord hx P i hdet
  have hform : ∀ t, ‖Readings.zeta P (x t) i‖ =
      Real.sqrt ((Readings.zeta P (x t) i) 0 ^ 2 + (Readings.zeta P (x t) i) 1 ^ 2) := fun t ↦ by
    rw [← normSq_coord, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hform]
  exact Real.continuous_sqrt.comp_continuousOn ((h0.pow 2).add (h1.pow 2))

namespace BlendRun

/-- For a continuous ramp profile `eta`, `blendCoef` is continuous on `[a, b]` along a blend run on
which `ζ_0 ≠ 0`, `M_1` is invertible and `(ζ_1)_1 ≠ 0`. -/
private theorem continuousOn_blendCoef {pr : SteerProfiles} {P : Planting 2} {c : StageClock}
    {F : StageFrozen} {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2}
    (h : BlendRun pr P c F U a b x) (heta : Continuous pr.eta)
    (hz1 : ∀ t ∈ Icc a b, Readings.zeta P (x t) 0 ≠ 0)
    (hdet2 : ∀ t ∈ Icc a b, Mat2.det ((x t).M 1) ≠ 0)
    (hz22 : ∀ t ∈ Icc a b, (Readings.zeta P (x t) 1) 1 ≠ 0) :
    ContinuousOn (fun t ↦ blendCoef pr P c F t (x t)) (Icc a b) := by
  obtain ⟨c0, c1⟩ := continuousOn_zeta_coord h.solves.cont P 0 h.det_M_zero_ne
  obtain ⟨d0, d1⟩ := continuousOn_zeta_coord h.solves.cont P 1 hdet2
  have hn : ContinuousOn (fun t ↦ ‖Readings.zeta P (x t) 0‖) (Icc a b) :=
    continuousOn_norm_zeta h.solves.cont P 0 h.det_M_zero_ne
  have hn0 : ∀ t ∈ Icc a b, ‖Readings.zeta P (x t) 0‖ ≠ 0 :=
    fun t ht ↦ norm_ne_zero_iff.2 (hz1 t ht)
  have hq : ContinuousOn (fun t ↦ 1 / ‖Readings.zeta P (x t) 0‖) (Icc a b) :=
    continuousOn_const.div hn hn0
  have hR : ContinuousOn (fun t ↦ Rfb P (x t)) (Icc a b) := by
    have hform : ∀ t, Rfb P (x t) =
        -((1 / ‖Readings.zeta P (x t) 0‖ * (Readings.zeta P (x t) 0) 0) *
        (-(1 / ‖Readings.zeta P (x t) 0‖ * (Readings.zeta P (x t) 0) 1) *
          (Readings.zeta P (x t) 1) 0 +
          1 / ‖Readings.zeta P (x t) 0‖ * (Readings.zeta P (x t) 0) 0 *
            (Readings.zeta P (x t) 1) 1)) /
        (Readings.zeta P (x t) 1) 1 := fun t ↦ Rfb_eq_coord P (x t)
    simp_rw [hform]
    exact (((hq.mul c0).mul ((((hq.mul c1).neg).mul d0).add ((hq.mul c0).mul d1))).neg).div d1 hz22
  have hω : Continuous fun t : ℝ ↦ 1 - (1 - pr.eta (c.Gam * (t - F.ta))) :=
    continuous_const.sub (continuous_const.sub (heta.comp (continuous_const.mul
      (continuous_id.sub continuous_const))))
  have hw : Continuous fun t : ℝ ↦ pr.eta (P.Gam 0 * (t - P.tin 0)) :=
    heta.comp (continuous_const.mul (continuous_id.sub continuous_const))
  unfold blendCoef StageField.omega1 Readings.ramp
  exact ((hω.continuousOn.mul hw.continuousOn).mul hR).mul c1

/-- Under the same nonvanishing hypotheses `blendCoef` is bounded on `(a, b)`. -/
private theorem blendCoef_bounded {pr : SteerProfiles} {P : Planting 2} {c : StageClock}
    {F : StageFrozen} {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2}
    (h : BlendRun pr P c F U a b x) (heta : Continuous pr.eta)
    (hz1 : ∀ t ∈ Icc a b, Readings.zeta P (x t) 0 ≠ 0)
    (hdet2 : ∀ t ∈ Icc a b, Mat2.det ((x t).M 1) ≠ 0)
    (hz22 : ∀ t ∈ Icc a b, (Readings.zeta P (x t) 1) 1 ≠ 0) :
    ∃ K : ℝ, ∀ t ∈ Ioo a b, |blendCoef pr P c F t (x t)| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.continuousOn_blendCoef heta hz1 hdet2 hz22)
  refine ⟨K, fun t ht ↦ ?_⟩
  have := hK t (Ioo_subset_Icc_self ht)
  rwa [Real.norm_eq_abs] at this

/-- A blend run on which `ζ_0 ≠ 0`, `M_1` is invertible and `(ζ_1)_1 ≠ 0`, with a continuous `eta`,
is a quiet run. -/
private theorem quietRun_of_nonvanishing {pr : SteerProfiles} {P : Planting 2} {c : StageClock}
    {F : StageFrozen} {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2}
    (h : BlendRun pr P c F U a b x) (heta : Continuous pr.eta)
    (hz1 : ∀ t ∈ Icc a b, Readings.zeta P (x t) 0 ≠ 0)
    (hdet2 : ∀ t ∈ Icc a b, Mat2.det ((x t).M 1) ≠ 0)
    (hz22 : ∀ t ∈ Icc a b, (Readings.zeta P (x t) 1) 1 ≠ 0) :
    Stage2Growth.QuietRun pr.eta P (StageField.control pr P c F) U a b x := by
  obtain ⟨K, hK⟩ := h.blendCoef_bounded heta hz1 hdet2 hz22
  exact h.quietRun hK

/-- A blend run inside the open set `StageField.Uopen th P`, with nonnegative thresholds `detLo`,
`lenLo` and `z2Lo`, is a quiet run. -/
theorem quietRun_of_Uopen {pr : SteerProfiles} {P : Planting 2} {c : StageClock}
    {F : StageFrozen} {U : Set (StageState 2)} {a b : ℝ} {x : ℝ → StageState 2}
    (h : BlendRun pr P c F U a b x) (heta : Continuous pr.eta) {th : StageField.Thresholds}
    (hU : U ⊆ StageField.Uopen th P) (hdet : 0 ≤ th.detLo) (hlen : 0 ≤ th.lenLo)
    (hz2 : 0 ≤ th.z2Lo) :
    Stage2Growth.QuietRun pr.eta P (StageField.control pr P c F) U a b x := by
  have hmem : ∀ t ∈ Icc a b, x t ∈ StageField.Uopen th P := fun t ht ↦ hU (h.solves.mem t ht)
  refine h.quietRun_of_nonvanishing heta ?_ ?_ ?_
  · intro t ht
    have := ((hmem t ht) 0).2.1
    exact norm_pos_iff.1 (hlen.trans_lt this)
  · intro t ht
    have := ((hmem t ht) 1).1
    exact (hdet.trans_lt this).ne'
  · intro t ht
    have := ((hmem t ht) 1).2.2 (by simp)
    exact (hz2.trans_lt this).ne'

end BlendRun

end Stage2Blend
end StageAux
end Skeleton
end AffineCore
