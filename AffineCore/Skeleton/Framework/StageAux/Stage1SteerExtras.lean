/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Framework.ODE.FieldData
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
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
import Mathlib.Topology.Sheaves.Init

/-!
# The steer near its end and before the kick

Facts about the steer of a stage at its two ends. Because the kick bump vanishes near `1`, the
prescribed horizontal covector `Zsteer` and its rate vanish on a final stretch of the steer
(`Zsteer_Zdot_zero_left_of_tb`). Before the kick starts, one clock unit after `t1`, the control and
the stage field do not depend on the kick strength, so all runs with different kicks agree there
(`family_eq_upto_td'`).
-/

public section

noncomputable section

open Set Filter Topology


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1SteerExtras

open Protocol Protocol.StageSetup

/-- A function supported in `(0, 1)` vanishes on `[1 - δ, ∞)` for some `0 < δ ≤ 1`. -/
private theorem exists_right_vanish {g : ℝ → ℝ} (hsupp : tsupport g ⊆ Ioo 0 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ y : ℝ, 1 - δ ≤ y → g y = 0 := by
  have hclosed : IsClosed (tsupport g) := isClosed_tsupport g
  have h1 : (1 : ℝ) ∉ tsupport g := fun h ↦ absurd (hsupp h).2 (lt_irrefl 1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl 1 h1
  refine ⟨min (ε / 2) 1, lt_min (by positivity) one_pos, min_le_right _ _, fun y hy ↦ ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  by_cases hy1 : 1 ≤ y
  · exact fun h ↦ absurd (hsupp h).2 (not_lt.2 hy1)
  · push Not at hy1
    have hmin : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
    have : y ∈ Metric.ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith
    exact hball this

/-- `Zsteer` vanishes where the turning step is complete and the kick bump has ended. -/
private theorem Zsteer_eq_zero_of_args {pr : SteerProfiles} {δ : ℝ}
    (hη1 : ∀ y : ℝ, 1 ≤ y → pr.eta y = 1)
    (hη2 : ∀ y : ℝ, 1 - δ ≤ y → pr.eta2 y = 0) (c : StageClock) (F : StageFrozen) {t : ℝ}
    (h1 : 1 ≤ c.Gam * (t - F.t1)) (h2 : 1 - δ ≤ c.Lam * (c.Gam * (t - F.t1) - 1)) :
    StageField.Zsteer pr c F t = 0 := by
  unfold StageField.Zsteer
  rw [hη1 _ h1, hη2 _ h2]
  ring

/-- `Zsteer` vanishes from `t1 + (1 + (1 - δ)/Lam)/Gam` on. -/
private theorem Zsteer_eq_zero_of_ge {pr : SteerProfiles} {δ : ℝ}
    (hη1 : ∀ y : ℝ, 1 ≤ y → pr.eta y = 1)
    (hη2 : ∀ y : ℝ, 1 - δ ≤ y → pr.eta2 y = 0) (hδ1 : δ ≤ 1) {c : StageClock} (hΓ : 0 < c.Gam)
    (hΛ : 0 < c.Lam) (F : StageFrozen) {t : ℝ}
    (ht : F.t1 + (1 + (1 - δ) / c.Lam) / c.Gam ≤ t) : StageField.Zsteer pr c F t = 0 := by
  have hA : 1 + (1 - δ) / c.Lam ≤ c.Gam * (t - F.t1) := by
    rw [← div_le_iff₀' hΓ]
    linarith
  have hB : 0 ≤ (1 - δ) / c.Lam := div_nonneg (by linarith) hΛ.le
  refine Zsteer_eq_zero_of_args hη1 hη2 c F (by linarith) ?_
  have : (1 - δ) / c.Lam ≤ c.Gam * (t - F.t1) - 1 := by linarith
  have := mul_le_mul_of_nonneg_left this hΛ.le
  rwa [mul_div_cancel₀ _ hΛ.ne'] at this

/-- `Zdot` vanishes after `t1 + (1 + (1 - δ)/Lam)/Gam`. -/
private theorem Zdot_eq_zero_of_gt {pr : SteerProfiles} {δ : ℝ}
    (hη1 : ∀ y : ℝ, 1 ≤ y → pr.eta y = 1)
    (hη2 : ∀ y : ℝ, 1 - δ ≤ y → pr.eta2 y = 0) (hδ1 : δ ≤ 1) {c : StageClock} (hΓ : 0 < c.Gam)
    (hΛ : 0 < c.Lam) (F : StageFrozen) {t : ℝ}
    (ht : F.t1 + (1 + (1 - δ) / c.Lam) / c.Gam < t) : StageField.Zdot pr c F t = 0 := by
  unfold StageField.Zdot
  have h : StageField.Zsteer pr c F =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact Zsteer_eq_zero_of_ge hη1 hη2 hδ1 hΓ hΛ F (le_of_lt hy)
  rw [h.deriv_eq, deriv_const]

/-- For a stage with steer length `1 + 1/Lam`, `Zsteer` and `Zdot` vanish on `[tb - δ, ∞)` for some
`δ > 0`, for every kick. -/
theorem Zsteer_Zdot_zero_left_of_tb {pr : SteerProfiles} (hη1 : ∀ y : ℝ, 1 ≤ y → pr.eta y = 1)
    (hη2 : tsupport pr.eta2 ⊆ Ioo 0 1) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m)
    (hΓ : 0 < S.inp.Gam) (hΛ : 0 < S.inp.Lam) (hlen : S.inp.steerLen = 1 + 1 / S.inp.Lam) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (l t : ℝ), S.tb pr th - δ ≤ t →
      StageField.Zsteer pr S.clock (S.frozenAt pr th l) t = 0 ∧
        StageField.Zdot pr S.clock (S.frozenAt pr th l) t = 0 := by
  obtain ⟨δ₀, hδ₀, hδ₀1, hvan⟩ := exists_right_vanish hη2
  refine ⟨δ₀ / (S.inp.Lam * S.inp.Gam) / 2, by positivity, fun l t ht ↦ ?_⟩
  have htb : S.tb pr th = S.t1 pr th + (1 + 1 / S.inp.Lam) / S.inp.Gam := by
    change S.t1 pr th + S.inp.steerLen / S.inp.Gam = _
    rw [hlen]
  have hT0 : S.t1 pr th + (1 + (1 - δ₀) / S.inp.Lam) / S.inp.Gam =
      S.tb pr th - δ₀ / (S.inp.Lam * S.inp.Gam) := by grind
  have hpos : 0 < δ₀ / (S.inp.Lam * S.inp.Gam) := by positivity
  have hlt : (S.frozenAt pr th l).t1 + (1 + (1 - δ₀) / S.clock.Lam) / S.clock.Gam < t := by
    change S.t1 pr th + (1 + (1 - δ₀) / S.inp.Lam) / S.inp.Gam < t
    rw [hT0]
    linarith
  exact ⟨Zsteer_eq_zero_of_ge hη1 hvan hδ₀1 hΓ hΛ _ hlt.le,
      Zdot_eq_zero_of_gt hη1 hvan hδ₀1 hΓ hΛ _ hlt⟩

/-- The derivative of the kick bump vanishes on `(-∞, 0]`. -/
private theorem deriv_eta2_eq_zero_of_nonpos {pr : SteerProfiles} (hpr : Regularity.ProfileFacts pr)
    {y : ℝ} (hy : y ≤ 0) : deriv pr.eta2 y = 0 := by
  obtain ⟨δ, hδ, h0⟩ := hpr.eta2_left
  have h : pr.eta2 =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds (show y < δ by linarith)] with z hz
    exact h0 z hz.le
  rw [h.deriv_eq, deriv_const]

/-- Before the kick, `Zdot` depends on the frozen data only through `t1` and `z1`. -/
private theorem Zdot_eq_of_frozen {pr : SteerProfiles} (hpr : Regularity.ProfileFacts pr)
    {c : StageClock}
    (hΛ : 0 ≤ c.Lam) {F G : StageFrozen} (ht1 : F.t1 = G.t1) (hz1 : F.z1 = G.z1) {t : ℝ}
    (ht : c.Gam * (t - F.t1) ≤ 1) :
    StageField.Zdot pr c F t = StageField.Zdot pr c G t := by
  have harg : c.Lam * (c.Gam * (t - F.t1) - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hΛ (by linarith)
  rw [Regularity.Zdot_eq hpr c F t, Regularity.Zdot_eq hpr c G t, ← ht1, ← hz1,
    deriv_eta2_eq_zero_of_nonpos hpr harg]
  ring

/-- Before the kick, the control depends on the frozen data only through `ta`, `t1` and `z1`. -/
private theorem control_eq_of_frozen {m : ℕ} {pr : SteerProfiles} (hpr : Regularity.ProfileFacts pr)
    {P : Planting m} {c : StageClock} (hΛ : 0 ≤ c.Lam) {F G : StageFrozen} (hta : F.ta = G.ta)
    (ht1 : F.t1 = G.t1) (hz1 : F.z1 = G.z1) {t : ℝ} (ht : c.Gam * (t - F.t1) ≤ 1)
    (x : StageState m) :
    StageField.control pr P c F t x = StageField.control pr P c G t x := by
  unfold StageField.control
  rw [Zdot_eq_of_frozen hpr hΛ ht1 hz1 ht]
  unfold StageField.omega1
  rw [hta]

/-- Before the kick, the stage field depends on the frozen data only through `ta`, `t1` and `z1`. -/
private theorem field_eq_of_frozen {m : ℕ} {pr : SteerProfiles} (hpr : Regularity.ProfileFacts pr)
    {P : Planting m} {c : StageClock} (hΛ : 0 ≤ c.Lam) {F G : StageFrozen} (hta : F.ta = G.ta)
    (ht1 : F.t1 = G.t1) (hz1 : F.z1 = G.z1) {t : ℝ} (ht : c.Gam * (t - F.t1) ≤ 1)
    (x : StageState m) :
    StageField.field pr P c F t x = StageField.field pr P c G t x := by
  unfold StageField.field
  exact Regularity.fieldWith_congr pr.eta P (control_eq_of_frozen hpr hΛ hta ht1 hz1 ht x)

/-- Up to one clock unit after `t1`, the stage fields with any two kicks agree. -/
theorem fieldAt_eq_of_le_td {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (hΓ : 0 < S.inp.Gam) (l l' : ℝ) {t : ℝ}
    (ht : t ≤ S.t1 pr th + 1 / S.inp.Gam) (x : StageState (m + 1)) :
    S.fieldAt pr th l t x = S.fieldAt pr th l' t x := by
  unfold Protocol.StageSetup.fieldAt
  refine field_eq_of_frozen H.profiles (c := S.clock) (F := S.frozenAt pr th l)
    (G := S.frozenAt pr th l') H.Lam_nonneg rfl rfl rfl ?_ x
  change S.inp.Gam * (t - S.t1 pr th) ≤ 1
  have : t - S.t1 pr th ≤ 1 / S.inp.Gam := by linarith
  calc S.inp.Gam * (t - S.t1 pr th) ≤ S.inp.Gam * (1 / S.inp.Gam) :=
      mul_le_mul_of_nonneg_left this hΓ.le
    _ = 1 := mul_one_div_cancel hΓ.ne'

/-- Up to one clock unit after `t1`, the run with kick `l` equals any run with kick `l'` that solves
its field there. -/
private theorem family_eq_upto_td {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (hΓ : 0 < S.inp.Gam) (l : ℝ) {l' T : ℝ}
    (hT : T ≤ S.t1 pr th + 1 / S.inp.Gam)
    (hsol : ODE.SolvesOn (S.fieldAt pr th l') (S.U th) S.tin T (S.family pr th l')) :
    EqOn (S.family pr th l) (S.family pr th l') (Icc S.tin T) := by
  have hu : ODE.UniqueSolutions (S.fieldAt pr th l) (S.U th) S.tin T :=
    ODE.uniqueSolutions_of_contDiffOn (isOpen_univ.prod (isOpen_U H)) (smooth_fieldAt H l)
      (isOpen_U H) (Set.prod_mono (subset_univ _) le_rfl)
  have hx : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) S.tin T (S.family pr th l') :=
    hsol.congr_field (fun t ht ↦ fieldAt_eq_of_le_td H hΓ l' l (ht.2.le.trans hT) _)
  have h0 : S.family pr th l' S.tin = S.x0 := ODE.flow_self
  exact ODE.flow_eqOn hu hx h0

/-- With steer length at least `1`, all runs with different kicks agree up to one clock unit after
`t1`. -/
theorem family_eq_upto_td' {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} (H : RegularInputs pr th S) (hΓ : 0 < S.inp.Gam)
    (hlen : 1 ≤ S.inp.steerLen) {l l' : ℝ}
    (hsol : ODE.SolvesOn (S.fieldAt pr th l') (S.U th) S.tin (S.tb pr th) (S.family pr th l')) :
    EqOn (S.family pr th l) (S.family pr th l') (Icc S.tin (S.t1 pr th + 1 / S.inp.Gam)) := by
  have htd : S.t1 pr th + 1 / S.inp.Gam ≤ S.tb pr th := by
    change S.t1 pr th + 1 / S.inp.Gam ≤ S.t1 pr th + S.inp.steerLen / S.inp.Gam
    have := div_le_div_of_nonneg_right hlen hΓ.le
    linarith
  exact family_eq_upto_td H hΓ l le_rfl (hsol.mono le_rfl htd)

end Stage1SteerExtras
end StageAux
end Skeleton
end AffineCore
