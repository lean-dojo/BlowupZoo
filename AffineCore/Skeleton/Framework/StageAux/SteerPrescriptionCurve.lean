/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Steps
import AffineCore.Skeleton.Framework.StageAux.RecoverSPamp
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
public import AffineCore.Skeleton.Framework.InstanceFacts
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
# The steering curve on the readout

On the steer of a family member the horizontal component of the newest covector equals the steering
curve `ZsteerAt` (`zeta1_eq_ZsteerAt`). In the clock `tau = Γ (t - tOne)` the curve is
`kappa(tOne)(1 + e4)(1 - eta tau)` during the first unit of time (`ZsteerAt_first`) and
`-l chiOne eta2(Lam (tau - 1))` on the dip, where it is at most `cLam H2 Lam sin s chiOne` in size
(`ZsteerAt_dip`).
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.SteerPrescriptionCurve

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.StageAnalysis

/-- For an admissible design and a kick in range, the horizontal component of the newest covector of
the family readout follows `ZsteerAt` on `[tOne, tB]`. -/
theorem zeta1_eq_ZsteerAt (W : StageWindows) {P : DesignParams} (hP : P.Admissible) (N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) {l : ℝ}
    (H : RegularInputs (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) n))
    (hnd : NoDefaultRuns (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) n))
    (hΓ : 0 < (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.Gam)
    (hord : Readout.tIn (protocolData W.CS P N1 k) n ≤ Readout.tOne (protocolData W.CS P N1 k) n ∧
      Readout.tOne (protocolData W.CS P N1 k) n ≤ Readout.tB (protocolData W.CS P N1 k) n)
    (hl : l ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.lamMax) :
    ∀ t ∈ Icc (Readout.tOne (protocolData W.CS P N1 k) n) (Readout.tB (protocolData W.CS P N1 k) n),
      ((familyReadout W P N1 k (n + 1) l).zeta (n + 1) t) 0 =
        (familyReadout W P N1 k (n + 1) l).ZsteerAt P N1 k (n + 1) l t := by
  have hbl : 1 ≤ (Readout.stageSetup (protocolData W.CS P N1 k) n).inp.blendLen := by rfl
  set pd := protocolData W.CS P N1 k
  set S := Readout.stageSetup pd n
  have hpr : Regularity.ProfileFacts pd.pr := profileFacts_of_admissible hP
  have hpf : Stage1SteerMass.ProfileFacts pd.pr := Stage1SteerMass.ProfileFacts.of_admissible hP
  have ht1 : Readout.tOne pd n = S.t1 pd.pr pd.th := (Bridge.stage_times_eq pd n).2.2.1
  have htin : Readout.tIn pd n = S.tin := (Bridge.stage_times_eq pd n).1
  have htb : Readout.tB pd n = S.tb pd.pr pd.th := (Bridge.stage_times_eq pd n).2.2.2.1
  have hsol : ODE.SolvesOn (S.fieldAt pd.pr pd.th l) (S.U pd.th) S.tin (S.tb pd.pr pd.th)
      (S.family pd.pr pd.th l) :=
    ODE.flow_solvesOn (RunGlue.uniqueSolutions_fieldAt H l _ _) (hnd.2.2.2 l hl)
  have h1b : S.t1 pd.pr pd.th ≤ S.tb pd.pr pd.th := by rw [← ht1, ← htb]; exact hord.2
  have hfam : ODE.SolvesOn (S.preField pd.pr pd.th) (S.U pd.th) S.tin (S.t1 pd.pr pd.th)
      (S.family pd.pr pd.th l) :=
    (hsol.mono le_rfl h1b).congr_field (fun t ht ↦ agree_free_of H l t _ ht.2.le)
  have h0 : S.family pd.pr pd.th l S.tin = S.x0 := ODE.flow_self
  have hpre : S.family pd.pr pd.th l (Readout.tOne pd n) =
      S.preSteer pd.pr pd.th (Readout.tOne pd n) := by
    rw [ht1]
    have htin1 : S.tin ≤ S.t1 pd.pr pd.th := by rw [← ht1, ← htin]; exact hord.1
    exact (ODE.flow_eqOn (RunGlue.uniqueSolutions_preField H S.tin (S.t1 pd.pr pd.th)) hfam h0
      ⟨htin1, le_rfl⟩).symm
  have hordS : S.tin ≤ Readout.tOne pd n := by rw [← htin]; exact hord.1
  exact RecoverSPamp.familyReadout_zeta1_eq_ZsteerAt W P N1 k l hpr hpf hΓ H.Lam_nonneg hbl
      H.thresholds.z2
    hordS hsol hpre

/-- For `tau ≤ 1`, `ZsteerAt = kappa(tOne)(1 + e4)(1 - eta tau)`. -/
theorem ZsteerAt_first {P : DesignParams} (hP : P.Admissible) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout)
    (m : ℕ) (l t : ℝ) (hΓ : 0 < S.Gam P N1 k m) (hΛ : 0 ≤ SkeletonReadout.Lam P N1 k m)
    (hκ : kappa S m (S.tOne m) ≠ 0) (hτ : tau P N1 k S m t ≤ 1) :
    S.ZsteerAt P N1 k m l t =
      kappa S m (S.tOne m) * (1 + e4 S m) * (1 - P.eta (tau P N1 k S m t)) := by
  have hpf : Stage1SteerMass.ProfileFacts (⟨P.eta, P.eta2⟩ : SteerProfiles) :=
    Stage1SteerMass.ProfileFacts.of_admissible hP
  unfold tau at hτ ⊢
  unfold SkeletonReadout.ZsteerAt
  have harg : SkeletonReadout.Lam P N1 k m * S.Gam P N1 k m * (t - S.tOne m - (S.Gam P N1 k m)⁻¹) =
      SkeletonReadout.Lam P N1 k m * (S.Gam P N1 k m * (t - S.tOne m) - 1) := by grind
  have hη2 :
      P.eta2 (SkeletonReadout.Lam P N1 k m * S.Gam P N1 k m *
        (t - S.tOne m - (S.Gam P N1 k m)⁻¹)) = 0 := by
    rw [harg]
    exact hpf.eta2_eq_zero (fun hm ↦
        absurd hm.1 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hΛ (by linarith))))
  rw [hη2, mul_zero, sub_zero]
  have hk : kappa S m (S.tOne m) * (1 + e4 S m) = (S.zeta m (S.tOne m)) 0 := by
    unfold e4; field_simp; ring
  rw [hk]

/-- For `tau ≥ 1` and a kick in `[0, lamMax]`, `ZsteerAt = -l chiOne eta2(Lam (tau - 1))`, and its
size is at most `cLam H2 Lam sin s chiOne`. -/
theorem ZsteerAt_dip {P : DesignParams} (hP : P.Admissible) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout)
    (m : ℕ) (hm : 2 ≤ m) {l : ℝ} (hl : l ∈ Icc 0 (S.lamMax P N1 k m)) (t : ℝ)
    (hΓ : 0 < S.Gam P N1 k m)
    (hτ : 1 ≤ tau P N1 k S m t) :
    S.ZsteerAt P N1 k m l t =
      -(l * chiOne S m * P.eta2 (SkeletonReadout.Lam P N1 k m * (tau P N1 k S m t - 1))) ∧
      |S.ZsteerAt P N1 k m l t| ≤ P.cLam * P.H2 * SkeletonReadout.Lam P N1 k m *
          sinTilt P N1 k S m * chiOne S m := by
  have hpf : Stage1SteerMass.ProfileFacts (⟨P.eta, P.eta2⟩ : SteerProfiles) :=
    Stage1SteerMass.ProfileFacts.of_admissible hP
  have harg : SkeletonReadout.Lam P N1 k m * S.Gam P N1 k m * (t - S.tOne m - (S.Gam P N1 k m)⁻¹) =
      SkeletonReadout.Lam P N1 k m * (tau P N1 k S m t - 1) := by
    unfold tau; field_simp
  have hη : P.eta (S.Gam P N1 k m * (t - S.tOne m)) = 1 :=
    hpf.eta_one _ (by unfold tau at hτ; exact hτ)
  have heq : S.ZsteerAt P N1 k m l t =
      -(l * chiOne S m * P.eta2 (SkeletonReadout.Lam P N1 k m * (tau P N1 k S m t - 1))) := by
    unfold SkeletonReadout.ZsteerAt chiOne
    rw [hη, harg]; ring
  refine ⟨heq, ?_⟩
  rw [heq, abs_neg, abs_mul, abs_mul, abs_of_nonneg hl.1,
      abs_of_nonneg (show (0 : ℝ) ≤ chiOne S m from norm_nonneg _)]
  have hmax : S.lamMax P N1 k m = P.cLam * SkeletonReadout.Lam P N1 k m * sinTilt P N1 k S m := by
    unfold SkeletonReadout.lamMax SkeletonReadout.Lam sinTilt SkeletonReadout.sTilt steerRange
    rw [ite_eq_right (by omega), ScheduleAux.steerRate_eq P m hm]
  have hη2 : |P.eta2 (SkeletonReadout.Lam P N1 k m * (tau P N1 k S m t - 1))| ≤ P.H2 :=
    hP.eta2_bound _
  have hχ : 0 ≤ chiOne S m := norm_nonneg _
  calc l * chiOne S m * |P.eta2 (SkeletonReadout.Lam P N1 k m * (tau P N1 k S m t - 1))|
      ≤ S.lamMax P N1 k m * chiOne S m * P.H2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hl.2 hχ) hη2 (abs_nonneg _)
          (mul_nonneg (hl.1.trans hl.2) hχ)
    _ = P.cLam * P.H2 * SkeletonReadout.Lam P N1 k m * sinTilt P N1 k S m * chiOne S m := by
      rw [hmax]; ring

end AffineCore.Skeleton.StageAux.SteerPrescriptionCurve

end
