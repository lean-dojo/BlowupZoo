/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantFacts
import AffineCore.Skeleton.Framework.Regularity
public import AffineCore.Skeleton.Framework.InstanceFacts
import AffineCore.Skeleton.Framework.StageAux.SteerAlong
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
# The junction of two stages

After the steer the stage field reduces to the hold field: once the blend weight has reached zero
and the steer prescription is constant, the steering control equals the hold control
(`field_eq_holdField`, `field_eq_holdField_after`). And the growth field of the next stage,
restricted to the old layers, is the hold field of the previous planting
(`restrict_growthField_plant`). Together these let the stage trajectories be glued across the
planting time. The restriction of states is the linear map `restrictL`.
-/

public section

noncomputable section

open Set
open scoped ContDiff
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Junction

/-- A continuous linear map that intertwines two fields maps solutions of one to solutions of the
other. -/
theorem solvesOn_map {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {v : ℝ → E → E} {w : ℝ → E' → E'} {U : Set E}
    {U' : Set E'} {a b : ℝ} {x : ℝ → E} (L : E →L[ℝ] E') (h : ODE.SolvesOn v U a b x)
    (hvw : ∀ t ∈ Ioo a b, ∀ z ∈ U, L (v t z) = w t (L z)) (hU : ∀ z ∈ U, L z ∈ U') :
    ODE.SolvesOn w U' a b (fun t ↦ L (x t)) where
  cont := L.continuous.comp_continuousOn h.cont
  derivAt t ht := by
    have hd := L.hasFDerivAt.comp_hasDerivAt t (h.derivAt t ht)
    rw [hvw t ht (x t) (h.mem t (Ioo_subset_Icc_self ht))] at hd
    exact hd
  mem t ht := hU (x t) (h.mem t ht)

/-- The restriction of a stage state to its first `n` layers, as a continuous linear map. -/
@[expose] def restrictL {m : ℕ} (n : ℕ) (h : n ≤ m) : StageState m →L[ℝ] StageState n :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin m → Layer)).prod
    ((ContinuousLinearMap.pi fun i : Fin n ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ Layer) (Fin.castLE h i)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin m → Layer)))

/-- `restrictL` applied to a state is `StageState.restrict`. -/
theorem restrictL_apply {m : ℕ} (n : ℕ) (h : n ≤ m) (x : StageState m) :
    restrictL n h x = StageState.restrict n h x := by rfl

/-- Restricting the stage field to the first `n` layers gives the stage field of the restricted
planting, when the controls agree. -/
private theorem restrict_fieldWith {m : ℕ} (n : ℕ) (h : n ≤ m) (eta : ℝ → ℝ) (P : Planting m)
    (u : ℝ → StageState m → ℝ) (u' : ℝ → StageState n → ℝ) (t : ℝ) (x : StageState m)
    (hu : u' t (StageState.restrict n h x) = u t x) :
    StageState.restrict n h (StageField.fieldWith eta P u t x) =
      StageField.fieldWith eta (P.restrictTo n h) u' t (StageState.restrict n h x) := by
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · change u t x = u' t (StageState.restrict n h x)
    rw [hu]
  · change Layer.mk ((Readings.Dbelow eta P t x (u t x) ((Fin.castLE h i).val + 1)).comp
        (x.M (Fin.castLE h i)))
        (Readings.acoef eta P t x (Fin.castLE h i) * x.Omega (Fin.castLE h i))
        (Readings.bcoef P x (Fin.castLE h i) * x.Theta (Fin.castLE h i)) =
      Layer.mk ((Readings.Dbelow eta (P.restrictTo n h) t (StageState.restrict n h x)
        (u' t (StageState.restrict n h x)) (i.val + 1)).comp ((StageState.restrict n h x).M i))
        (Readings.acoef eta (P.restrictTo n h) t (StageState.restrict n h x) i *
          (StageState.restrict n h x).Omega i)
        (Readings.bcoef (P.restrictTo n h) (StageState.restrict n h x) i *
          (StageState.restrict n h x).Theta i)
    rw [hu, Readings.Dbelow_restrict (j := i.val + 1) (by omega), Readings.acoef_restrict,
      Readings.bcoef_restrict, StageState.M_restrict, StageState.Omega_restrict,
      StageState.Theta_restrict, Fin.val_castLE]

/-- The growth field restricted to the old layers is the hold field of the restricted planting. -/
private theorem restrict_growthField {m : ℕ} (pr : SteerProfiles) (P : Planting (m + 1)) (t : ℝ)
    (x : StageState (m + 1)) :
    StageState.restrict m (Nat.le_succ m) (StageField.growthField pr P t x) =
      StageField.holdField pr (P.restrictTo m (Nat.le_succ m)) t
        (StageState.restrict m (Nat.le_succ m) x) := by
  refine restrict_fieldWith m (Nat.le_succ m) pr.eta P _ _ t x ?_
  change Readings.feedback pr.eta (P.restrictTo m (Nat.le_succ m)) t
      (StageState.restrict m (Nat.le_succ m) x) m = Readings.feedback pr.eta P t x (m + 1 - 1)
  rw [Readings.feedback_restrict le_rfl, Nat.add_sub_cancel]

/-- The growth field of a newly planted stage, restricted to the old layers, is the hold field of
the previous planting. -/
theorem restrict_growthField_plant {m : ℕ} (pr : SteerProfiles) (P : Planting m) (p : R2)
    (N tin Gam : ℝ) (t : ℝ) (x : StageState (m + 1)) :
    StageState.restrict m (Nat.le_succ m) (StageField.growthField pr (P.plant p N tin Gam) t x) =
      StageField.holdField pr P t (StageState.restrict m (Nat.le_succ m) x) := by
  rw [restrict_growthField, Planting.restrictTo_plant]

/-- After the blend and where `Zdot = 0`, the steering control is the hold control. -/
private theorem control_eq_holdControl {m : ℕ} {pr : SteerProfiles}
    (hη1 : ∀ y : ℝ, 1 ≤ y → pr.eta y = 1)
    (P : Planting m) {c : StageClock} (hΓ : 0 < c.Gam) (F : StageFrozen) {t : ℝ}
    (ht : F.ta + 1 / c.Gam ≤ t) (hZ : StageField.Zdot pr c F t = 0) (x : StageState m) :
    StageField.control pr P c F t x = StageField.holdControl pr P t x := by
  change Readings.feedback pr.eta P t x m + StageField.omega1 pr c F t *
      (Readings.feedback pr.eta P t x (m - 1) - Readings.feedback pr.eta P t x m) -
      StageField.Zdot pr c F t / StageField.topZeta2 P x = Readings.feedback pr.eta P t x m
  rw [SteerAlong.omega1_eq_zero_steer hη1 hΓ ht, hZ, zero_mul, add_zero, zero_div, sub_zero]

/-- After the blend and where `Zdot = 0`, the steering field is the hold field. -/
private theorem field_eq_holdField {m : ℕ} {pr : SteerProfiles}
    (hη1 : ∀ y : ℝ, 1 ≤ y → pr.eta y = 1)
    (P : Planting m) {c : StageClock} (hΓ : 0 < c.Gam) (F : StageFrozen) {t : ℝ}
    (ht : F.ta + 1 / c.Gam ≤ t) (hZ : StageField.Zdot pr c F t = 0) (x : StageState m) :
    StageField.field pr P c F t x = StageField.holdField pr P t x := by
  change StageField.fieldWith pr.eta P (StageField.control pr P c F) t x =
    StageField.fieldWith pr.eta P (StageField.holdControl pr P) t x
  exact Regularity.fieldWith_congr pr.eta P (control_eq_holdControl hη1 P hΓ F ht hZ x)

/-- If `Zsteer` vanishes near `t`, then `Zdot` vanishes at `t`. -/
private theorem Zdot_eq_zero_of_eventually {pr : SteerProfiles} {c : StageClock} {F : StageFrozen}
    {t : ℝ}
    (h : ∀ᶠ s in nhds t, StageField.Zsteer pr c F s = 0) : StageField.Zdot pr c F t = 0 := by
  change deriv (StageField.Zsteer pr c F) t = 0
  rw [Filter.EventuallyEq.deriv_eq (show ∀ᶠ s in nhds t,
    StageField.Zsteer pr c F s = (fun _ : ℝ ↦ (0 : ℝ)) s from h)]
  exact deriv_const t 0

/-- The profile facts used at the end of the steer: `η = 1` from `1` on and `η2` vanishes near the
right end of its support. -/
structure RightProfileFacts (pr : SteerProfiles) : Prop where
  /-- The time step equals one on the closed half-line [1, ∞). -/
  eta_one : ∀ y : ℝ, 1 ≤ y → pr.eta y = 1
  /-- The kick bump vanishes on [1-δ, ∞) for some δ > 0, leaving a gap before the endpoint. -/
  eta2_right : ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, 1 - δ ≤ y → pr.eta2 y = 0

/-- A function with support in `(0, 1)` vanishes on `[1 - δ, ∞)` for some `δ > 0`. -/
theorem eta2_right_vanish_of_tsupport {g : ℝ → ℝ} (hsupp : tsupport g ⊆ Ioo 0 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, 1 - δ ≤ y → g y = 0 := by
  have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
  have h1 : (1 : ℝ) ∉ tsupport g := fun h ↦ absurd (hsupp h).2 (lt_irrefl 1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 1 h1
  refine ⟨ε / 2, by positivity, fun y hy ↦ ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  by_cases hy1 : 1 ≤ y
  · exact fun h ↦ absurd (hsupp h).2 (not_lt.2 hy1)
  · push Not at hy1
    have : y ∈ Metric.ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    exact hball this

/-- An admissible design has `RightProfileFacts`. -/
theorem rightProfileFacts_of_admissible {P : DesignParams} (hP : P.Admissible) :
    RightProfileFacts (⟨P.eta, P.eta2⟩ : SteerProfiles) :=
  ⟨hP.eta_one, eta2_right_vanish_of_tsupport hP.eta2_support⟩

/-- After the kick, from `t1 + (1 + (1 - δ)/Λ)/Γ` on, the steer prescription is zero. -/
theorem Zsteer_eq_zero_after_dip {pr : SteerProfiles} (hpr : RightProfileFacts pr)
    {c : StageClock} (hΓ : 0 < c.Gam) (hΛ : 0 < c.Lam) (F : StageFrozen) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ s : ℝ, F.t1 + (1 + (1 - δ) / c.Lam) / c.Gam ≤ s → StageField.Zsteer pr c F s = 0 := by
  obtain ⟨δ₀, hδ₀, hvan⟩ := hpr.eta2_right
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, min_le_right _ _, fun s hs ↦ ?_⟩
  have hd0 : 0 ≤ (1 - min δ₀ 1) / c.Lam := div_nonneg (by linarith [min_le_right δ₀ 1]) hΛ.le
  have h1 : 1 + (1 - min δ₀ 1) / c.Lam ≤ c.Gam * (s - F.t1) := by
    have : (1 + (1 - min δ₀ 1) / c.Lam) / c.Gam ≤ s - F.t1 := by linarith
    have := mul_le_mul_of_nonneg_left this hΓ.le
    rwa [mul_div_cancel₀ _ hΓ.ne'] at this
  have hA : 1 ≤ c.Gam * (s - F.t1) := by linarith
  have hB : 1 - δ₀ ≤ c.Lam * (c.Gam * (s - F.t1) - 1) := by
    have h2 : (1 - min δ₀ 1) / c.Lam ≤ c.Gam * (s - F.t1) - 1 := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hΛ.le
    rw [mul_div_cancel₀ _ hΛ.ne'] at h3
    linarith [min_le_left δ₀ 1]
  change F.z1 * (1 - pr.eta (c.Gam * (s - F.t1))) -
      F.lam * F.chi1 * pr.eta2 (c.Lam * (c.Gam * (s - F.t1) - 1)) = 0
  rw [hpr.eta_one _ hA, hvan _ hB, sub_self, mul_zero, mul_zero, sub_self]

/-- After the blend and after `Zsteer` has reached zero, the steering field is the hold field. -/
theorem field_eq_holdField_after {m : ℕ} {pr : SteerProfiles} (hη1 : ∀ y : ℝ, 1 ≤ y → pr.eta y = 1)
    (P : Planting m) {c : StageClock} (hΓ : 0 < c.Gam) (F : StageFrozen) {T t : ℝ}
    (hZ : ∀ s : ℝ, T ≤ s → StageField.Zsteer pr c F s = 0) (hT : T < t)
    (ht : F.ta + 1 / c.Gam ≤ t) (x : StageState m) :
    StageField.field pr P c F t x = StageField.holdField pr P t x :=
  field_eq_holdField hη1 P hΓ F ht
    (Zdot_eq_zero_of_eventually ((eventually_gt_nhds hT).mono fun s hs ↦ hZ s hs.le)) x

end Junction
end StageAux
end Skeleton
end AffineCore
