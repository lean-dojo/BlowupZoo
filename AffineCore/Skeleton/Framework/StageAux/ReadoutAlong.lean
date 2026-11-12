/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
public import AffineCore.Framework.ODE.Flow
import AffineCore.Framework.ODE.FieldData
import AffineCore.Skeleton.Framework.Regularity
public import AffineCore.Skeleton.Framework.InstanceFacts
import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Design.Statement.Readout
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
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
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
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The readout along solutions of the stage field

We transfer the stage equations to readouts. On a readout, the covector `zeta = M^{-T} p` moves by
`-Dbelow^T zeta` when `M' = Dbelow M`, the quadratic form of `Dbelow^T` is a sum over the layers
below of `ramp · Omega · sin · cos` of the angles, and the slope `Omega / Theta` obeys the Riccati
equation `slope' = bcoef - acoef slope^2`.

The family readout of stage `m` with kick `l` has the layers, unit covectors, gradient, strain and
coefficients of the run of the stage field, so along that run its flow maps, amplitudes and
covectors have the derivatives of the stage equations and are continuous on the window
`[tIn m, tB m]`. We also package the regular inputs and the uniqueness of solutions for the protocol
instance.
-/

public section

noncomputable section

open Set
open scoped ContDiff
open BoussinesqBlowup

namespace AffineCore.Skeleton.StageAux.ReadoutAlong

open SkeletonReadout

/-- On a readout whose covector is `cotrans M p`, if `M' = Dbelow M` at `t` and `M` is invertible,
then `zeta' = -Dbelow^T zeta`. -/
theorem readout_hasDerivAt_zeta {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {j : ℕ}
    {t : ℝ} (hcoh : ∀ s, S.zeta j s = Mat2.cotrans (S.M j s) (S.p j))
    (hM : HasDerivAt (S.M j) ((S.Dbelow P N1 k j t).comp (S.M j t)) t)
    (hdet : Mat2.det (S.M j t) ≠ 0) :
    HasDerivAt (S.zeta j) (-(Mat2.transpose (S.Dbelow P N1 k j t) (S.zeta j t))) t := by
  have hfun : S.zeta j = fun s ↦ Mat2.cotrans (S.M j s) (S.p j) := funext hcoh
  rw [hfun]
  exact Mat2.hasDerivAt_cotrans_apply hM hdet (S.p j)

/-- `⟨ζ, Dbelow^T ζ⟩` is the sum over the layers below `m` of
`ramp · Omega · ⟨ehat, ζ⟩ ⟨perp ehat, ζ⟩`. -/
private theorem readout_inner_transpose_Dbelow (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) (t : ℝ) (ζ : R2) :
    inner ℝ ζ (Mat2.transpose (S.Dbelow P N1 k m t) ζ) =
      ∑ i ∈ Finset.Ico 1 m, S.ramp P N1 k i t * S.Omega i t *
        (inner ℝ (S.ehat i t) ζ * inner ℝ (Mat2.perp (S.ehat i t)) ζ) := by
  rw [Mat2.inner_transpose]
  simp only [SkeletonReadout.Dbelow, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    Mat2.rotGen_apply, Mat2.outer_apply, inner_add_left, inner_smul_left, Mat2.inner_perp_self,
    mul_zero, zero_add, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.conj_to_real]

/-- `⟨unitAt a, unitAt b⟩ = cos (a - b)`. -/
theorem inner_unitAt_unitAt_eq_cos (a b : ℝ) :
    inner ℝ (Mat2.unitAt a) (Mat2.unitAt b) = Real.cos (a - b) := by
  rw [inner_coord, (Mat2.unitAt_coord a).1, (Mat2.unitAt_coord a).2, (Mat2.unitAt_coord b).1,
    (Mat2.unitAt_coord b).2, Real.cos_sub]
  ring

/-- `⟨perp (unitAt a), unitAt b⟩ = sin (a - b)`. -/
theorem inner_perp_unitAt_unitAt_eq_sin (a b : ℝ) :
    inner ℝ (Mat2.perp (Mat2.unitAt a)) (Mat2.unitAt b) = Real.sin (a - b) := by
  rw [inner_coord, (Mat2.perp_coord _).1, (Mat2.perp_coord _).2, (Mat2.unitAt_coord a).1,
    (Mat2.unitAt_coord a).2, (Mat2.unitAt_coord b).1, (Mat2.unitAt_coord b).2, Real.sin_sub]
  ring

/-- For `ζ_m = ‖ζ_m‖ unitAt (phi m)`, the pairing `⟨perp ζ_m, Gbelow⟩` is `-‖ζ_m‖ calG`. -/
theorem readout_inner_perp_Gbelow (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (t : ℝ) (hζ : S.zeta m t = ‖S.zeta m t‖ • Mat2.unitAt (S.phi m t)) :
    inner ℝ (Mat2.perp (S.zeta m t)) (S.Gbelow P N1 k m t) =
      -(‖S.zeta m t‖ * S.calG P N1 k m t) := by
  -- At `m = 0` both sides are empty sums.
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [SkeletonReadout.Gbelow, SkeletonReadout.calG]
  have hφ : S.phi m t = S.tilt m t := by
    unfold SkeletonReadout.tilt
    rw [ite_eq_right (by omega)]
  have hp : Mat2.perp (S.zeta m t) = ‖S.zeta m t‖ • Mat2.perp (Mat2.unitAt (S.phi m t)) := by
    nth_rewrite 1 [hζ]
    exact Mat2.perp_smul _ _
  unfold SkeletonReadout.Gbelow SkeletonReadout.calG
  rw [hp, inner_neg_right, inner_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [inner_smul_right, inner_smul_left, SkeletonReadout.ehat_eq_unitAt_tilt,
    inner_perp_unitAt_unitAt_eq_sin, hφ]
  unfold SkeletonReadout.thetaPair
  simp only [conj_trivial]
  ring

/-- For `ζ = ‖ζ‖ unitAt φ`, `⟨ζ, Dbelow^T ζ⟩ = -‖ζ‖^2` times the sum of
`ramp · Omega · sin (φ - phi i) cos (φ - phi i)` over the layers below. -/
theorem readout_inner_transpose_Dbelow_angles (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) (t : ℝ) (ζ : R2) (φ : ℝ) (hζ : ζ = ‖ζ‖ • Mat2.unitAt φ) :
    inner ℝ ζ (Mat2.transpose (S.Dbelow P N1 k m t) ζ) =
      -(‖ζ‖ ^ 2 * ∑ i ∈ Finset.Ico 1 m, S.ramp P N1 k i t * S.Omega i t *
        (Real.sin (φ - S.phi i t) * Real.cos (φ - S.phi i t))) := by
  rw [readout_inner_transpose_Dbelow, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi0 : i ≠ 0 := by grind
  have he : S.ehat i t = Mat2.unitAt (S.phi i t) := by simp [SkeletonReadout.ehat, hi0]
  rw [he, hζ, inner_smul_right, inner_smul_right, inner_unitAt_unitAt_eq_cos,
    inner_perp_unitAt_unitAt_eq_sin]
  have h1 : Real.cos (S.phi i t - φ) = Real.cos (φ - S.phi i t) := by rw [← Real.cos_neg]; ring_nf
  have h2 : Real.sin (S.phi i t - φ) = -Real.sin (φ - S.phi i t) := by
    rw [← Real.sin_neg]; ring_nf
  rw [h1, h2, norm_smul, Real.norm_eq_abs, abs_norm, Stage1Basics.norm_unitAt]
  ring

/-- For `m ≥ 2`, the relative tilt is `vartheta m = phi m - phi (m - 1)`. -/
theorem readout_vartheta_eq_phi_sub (S : SkeletonReadout) {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    S.vartheta m t = S.phi m t - S.phi (m - 1) t := by
  have h1 : m - 1 ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  simp [SkeletonReadout.vartheta, SkeletonReadout.tilt, h1, hm0]

/-- For `ζ = ‖ζ‖ unitAt φ`, the horizontal component is `‖ζ‖ sin φ`. -/
theorem readout_zeta_one_of_tilt {ζ : R2} {φ : ℝ} (h : ζ = ‖ζ‖ • Mat2.unitAt φ) :
    ζ 0 = ‖ζ‖ * Real.sin φ := by
  rw [h]
  simp [(Mat2.unitAt_coord φ).1, norm_smul, Stage1Basics.norm_unitAt]

/-- If `Theta' = acoef Omega` and `Omega' = bcoef Theta` with `Theta ≠ 0`, the slope `Omega / Theta`
has derivative `bcoef - acoef slope^2`. -/
theorem readout_hasDerivAt_slope {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {j : ℕ} {t : ℝ} (hΘ : HasDerivAt (S.Theta j) (S.acoef P N1 k j t * S.Omega j t) t)
    (hΩ : HasDerivAt (S.Omega j) (S.bcoef P N1 j t * S.Theta j t) t) (hΘne : S.Theta j t ≠ 0) :
    HasDerivAt (S.slope j) (S.bcoef P N1 j t - S.acoef P N1 k j t * S.slope j t ^ 2) t := by
  have h := hΩ.div hΘ hΘne
  have hfun : S.slope j = fun s ↦ S.Omega j s / S.Theta j s := rfl
  rw [hfun]
  refine h.congr_deriv ?_
  field_simp

/-- A function equal to `g` on `[a, b]` has the derivative of `g` at interior points. -/
theorem hasDerivAt_of_eqOn_Icc {f g : ℝ → ℝ} {a b t f' : ℝ} (heq : ∀ s ∈ Icc a b, f s = g s)
    (ht : t ∈ Ioo a b) (hg : HasDerivAt g f' t) : HasDerivAt f f' t := by
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact heq s hs

/-- The frequency of layer `j` in stage `m` is `N P N1 (j + 1)`. -/
theorem stageSetup_P_Nlay (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    (j : Fin (m + 1)) :
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P.Nlay j =
      N P N1 (j.val + 1) := by
  obtain ⟨jv, hj⟩ := j
  obtain ⟨n, rfl⟩ : ∃ n, m = jv + n := ⟨m - jv, by omega⟩
  exact Bridge.stageOut_P_Nlay_eq W P N1 k jv n hj

/-- For an admissible design, the profiles of the protocol instance satisfy `ProfileFacts`. -/
theorem profileFacts_protocolData {CS : ℝ} {P : DesignParams} (hP : P.Admissible) (N1 : ℝ)
    (k : ℕ → ℕ) : Regularity.ProfileFacts (Protocol.protocolData CS P N1 k).pr := by
  rw [Protocol.protocolData_pr]
  exact Protocol.profileFacts_of_admissible hP

/-- The thresholds of the protocol instance are nonnegative. -/
theorem thresholds_protocolData (CS : ℝ) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    (Protocol.protocolData CS P N1 k).th.Nonneg := by
  rw [Protocol.protocolData_th]
  exact Protocol.thresholdsOfRecord_nonneg

/-- For an admissible design with nonzero frequencies and nonnegative inputs, every stage of the
protocol has regular inputs. -/
theorem regularInputs_protocolData (W : LemmaSWindows) {P : DesignParams} (hP : P.Admissible)
    (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (hN : ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0)
    (hΓ : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).inp.Gam)
    (hΛ : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).inp.Lam)
    (hbl : 0 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).inp.blendLen /
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).inp.Gam) :
    Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m) where
  profiles := profileFacts_protocolData hP N1 k
  thresholds := thresholds_protocolData W.CS P N1 k
  freq := fun i ↦ by
    rw [stageSetup_P_Nlay]
    exact hN _ (Nat.succ_le_succ (Nat.zero_le _))
  Gam_nonneg := hΓ
  Lam_nonneg := hΛ
  blend_nonneg := hbl

/-- For smooth profiles and nonzero frequencies, solutions of the stage field in the admissible
states are unique. -/
private theorem uniqueSolutions_field_of_smooth {m : ℕ} {pr : SteerProfiles}
    {th : StageField.Thresholds}
    {P : Planting m} (c : StageClock) (F : StageFrozen) (hth : th.Nonneg)
    (hη : ContDiff ℝ ∞ pr.eta) (hη2 : ContDiff ℝ ∞ pr.eta2) (hN : ∀ i, P.Nlay i ≠ 0) (t0 T : ℝ) :
    ODE.UniqueSolutions (StageField.field pr P c F) (StageField.Uopen th P) t0 T := by
  have hsm : ContDiffOn ℝ 1 (fun p : ℝ × StageState m ↦ StageField.field pr P c F p.1 p.2)
      ((univ : Set ℝ) ×ˢ StageField.Uopen th P) :=
    (Regularity.contDiffOn_field c F hth hη hη2 hN).of_le (by simp)
  exact ODE.uniqueSolutions_of_contDiffOn (isOpen_univ.prod (Regularity.isOpen_Uopen hth)) hsm
    (Regularity.isOpen_Uopen hth) (Set.prod_mono (subset_univ _) le_rfl)

/-- For every kick strength, solutions of the field of a stage with smooth profiles and nonzero
frequencies are unique. -/
theorem uniqueSolutions_fieldAt_of_smooth {m : ℕ} {pr : SteerProfiles}
    {th : StageField.Thresholds} (S : Protocol.StageSetup m) (hth : th.Nonneg)
    (hη : ContDiff ℝ ∞ pr.eta) (hη2 : ContDiff ℝ ∞ pr.eta2) (hN : ∀ i, S.P.Nlay i ≠ 0)
    (l t0 T : ℝ) : ODE.UniqueSolutions (S.fieldAt pr th l) (S.U th) t0 T :=
  uniqueSolutions_field_of_smooth S.clock (S.frozenAt pr th l) hth hη hη2 hN t0 T

/-- For an admissible design with nonzero frequencies, solutions of every stage field of the
protocol are unique. -/
theorem uniqueSolutions_protocolData (W : LemmaSWindows) {P : DesignParams} (hP : P.Admissible)
    (N1 : ℝ) (k : ℕ → ℕ) (hN : ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0) (n : ℕ) (l t0 T : ℝ) :
    ODE.UniqueSolutions
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th) t0 T := by
  have hpr := profileFacts_protocolData (CS := W.CS) hP N1 k
  refine uniqueSolutions_fieldAt_of_smooth _ (thresholds_protocolData W.CS P N1 k) hpr.eta_smooth
    hpr.eta2_smooth (fun i ↦ ?_) l t0 T
  rw [stageSetup_P_Nlay]
  exact hN _ (Nat.succ_le_succ (Nat.zero_le _))

/-- In the family readout, every covector is `cotrans M p`. -/
theorem familyReadout_zeta_coherent (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (l : ℝ) (j : ℕ) (s : ℝ) :
    (Protocol.familyReadout W P N1 k m l).zeta j s =
      Mat2.cotrans ((Protocol.familyReadout W P N1 k m l).M j s)
        ((Protocol.familyReadout W P N1 k m l).p j) := by rfl

/-- In the family readout, an upward covector is its length times `unitAt` of its tilt. -/
theorem familyReadout_zeta_chart (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (l : ℝ) (j : ℕ) (s : ℝ) (h2 : 0 < (Protocol.familyReadout W P N1 k m l).zeta j s 1) :
    (Protocol.familyReadout W P N1 k m l).zeta j s =
      ‖(Protocol.familyReadout W P N1 k m l).zeta j s‖ •
        Mat2.unitAt ((Protocol.familyReadout W P N1 k m l).phi j s) := by
  change (Protocol.familyReadout W P N1 k m l).zeta j s =
      ‖(Protocol.familyReadout W P N1 k m l).zeta j s‖ •
        Mat2.unitAt
          (Real.arcsin ((Mat2.unitVec ((Protocol.familyReadout W P N1 k m l).zeta j s)) 0))
  rw [ReadoutDict.unitAt_arcsin_unitVec h2, ReadoutDict.norm_smul_unitVec]

/-- Along the run with kick `l`, the vorticity of layer `j + 1` in the family readout has derivative
`bcoef · Theta` inside the window. -/
theorem familyReadout_hasDerivAt_Omega (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {m : ℕ} (l : ℝ)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (j : Fin (m + 1)) {s : ℝ}
    (hs : s ∈ Ioo (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)) :
    HasDerivAt (fun τ ↦ (Protocol.familyReadout W P N1 k (m + 1) l).Omega (j.val + 1) τ)
      ((Protocol.familyReadout W P N1 k (m + 1) l).bcoef P N1 (j.val + 1) s *
        (Protocol.familyReadout W P N1 k (m + 1) l).Theta (j.val + 1) s) s := by
  set pd := Protocol.protocolData W.CS P N1 k
  set Sset := Protocol.Readout.stageSetup pd m
  have hs' : s ∈ Ioo Sset.tin (Sset.tb pd.pr pd.th) := hs
  have h1 := Along.hasDerivAt_Omega hsol hs' j
  have hwin : ∀ τ ∈ Icc (Protocol.Readout.tIn pd m) (Protocol.Readout.tB pd m),
      (Protocol.familyReadout W P N1 k (m + 1) l).Omega (j.val + 1) τ =
        (Sset.family pd.pr pd.th l τ).Omega j :=
    fun τ hτ ↦ Bridge.familyReadout_Omega_eq W P N1 k l hτ j
  have h2 := hasDerivAt_of_eqOn_Icc hwin hs h1
  refine h2.congr_deriv ?_
  have hsI : s ∈ Icc (Protocol.Readout.tIn pd m) (Protocol.Readout.tB pd m) :=
    Ioo_subset_Icc_self hs
  unfold SkeletonReadout.bcoef Readings.bcoef
  rw [Bridge.familyReadout_Theta_eq W P N1 k l hsI j, Bridge.familyReadout_zeta_eq W P N1 k l hsI j,
    ← stageSetup_P_Nlay W P N1 k m j]
  rfl

/-- Along the run with kick `l`, the vorticity and temperature amplitudes of the family readout are
continuous on the window. -/
theorem familyReadout_continuousOn_Omega (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {m : ℕ} (l : ℝ)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (j : Fin (m + 1)) :
    ContinuousOn (fun τ ↦ (Protocol.familyReadout W P N1 k (m + 1) l).Omega (j.val + 1) τ)
      (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)) ∧
    ContinuousOn (fun τ ↦ (Protocol.familyReadout W P N1 k (m + 1) l).Theta (j.val + 1) τ)
      (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)) := by
  have hc := hsol.cont
  constructor
  · refine ((StageState.continuous_Omega j).comp_continuousOn hc).congr ?_
    intro τ hτ
    exact Bridge.familyReadout_Omega_eq W P N1 k l hτ j
  · refine ((StageState.continuous_Theta j).comp_continuousOn hc).congr ?_
    intro τ hτ
    exact Bridge.familyReadout_Theta_eq W P N1 k l hτ j

/-- Along the run with kick `l`, the covectors, flow maps and angle of the family readout are
continuous on the window. -/
theorem familyReadout_continuousOn_zeta (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {m : ℕ} (l : ℝ)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (j : Fin (m + 1)) :
    ContinuousOn (fun τ ↦ (Protocol.familyReadout W P N1 k (m + 1) l).zeta (j.val + 1) τ)
      (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)) ∧
    ContinuousOn (fun τ ↦ (Protocol.familyReadout W P N1 k (m + 1) l).M (j.val + 1) τ)
      (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)) ∧
    ContinuousOn (fun τ ↦ (Protocol.familyReadout W P N1 k (m + 1) l).psi τ)
      (Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)) := by
  set pd := Protocol.protocolData W.CS P N1 k
  set Sset := Protocol.Readout.stageSetup pd m
  have hc := hsol.cont
  have hM : ContinuousOn (fun τ ↦ (Sset.family pd.pr pd.th l τ).M j)
      (Icc (Protocol.Readout.tIn pd m) (Protocol.Readout.tB pd m)) :=
    (Regularity.contDiff_M j).continuous.comp_continuousOn (continuousOn_id.prodMk hc)
  refine ⟨?_, ?_, ?_⟩
  · have hpair : ContinuousOn (fun τ ↦ ((Sset.family pd.pr pd.th l τ).M j, Sset.P.p j))
        (Icc (Protocol.Readout.tIn pd m) (Protocol.Readout.tB pd m)) :=
      hM.prodMk continuousOn_const
    have hmaps : MapsTo (fun τ ↦ ((Sset.family pd.pr pd.th l τ).M j, Sset.P.p j))
        (Icc (Protocol.Readout.tIn pd m) (Protocol.Readout.tB pd m))
        {q : Mat2 × R2 | Mat2.det q.1 ≠ 0} := by
      intro τ hτ
      have hU := (hsol.mem τ hτ) j
      have hth : (0 : ℝ) ≤ pd.th.detLo := (thresholds_protocolData W.CS P N1 k).det
      have h' : Mat2.det ((Sset.family pd.pr pd.th l τ).M j) ≠ 0 :=
        ne_of_gt (lt_of_le_of_lt hth hU.1)
      exact h'
    have hz := Mat2.continuousOn_cotrans.comp hpair hmaps
    refine hz.congr ?_
    intro τ hτ
    exact Bridge.familyReadout_zeta_eq W P N1 k l hτ j
  · refine hM.congr ?_
    intro τ hτ
    exact Bridge.familyReadout_M_eq W P N1 k l hτ j
  · refine (StageState.continuous_psi.comp_continuousOn hc).congr ?_
    intro τ hτ
    exact Bridge.familyReadout_psi_eq W P N1 k l hτ

/-- A sum over `[1, jj)` is the restricted sum over `Fin (m + 1)` shifted by one. -/
theorem sum_Ico_one_eq_sum_fin {M : Type*} [AddCommMonoid M] (F : ℕ → M) {m jj : ℕ}
    (hjj : jj ≤ m + 2) :
    ∑ i ∈ Finset.Ico 1 jj, F i =
      ∑ i : Fin (m + 1), if i.val + 1 < jj then F (i.val + 1) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ if n + 1 < jj then F (n + 1) else 0) (m + 1),
    ← Finset.sum_filter, Finset.sum_Ico_eq_sum_range]
  have hf : (Finset.range (m + 1)).filter (fun n ↦ n + 1 < jj) = Finset.range (jj - 1) := by grind
  rw [hf]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [add_comm]

/-- `-(w (N ‖ζ‖ (-Θ))) ehat = (w Θ N) ζ` for a nonzero covector. -/
private theorem neg_ramp_Aamp_smul_ehat {m : ℕ} {P : Planting m} {x : StageState m} {i : Fin m}
    (hne : Readings.zeta P x i ≠ 0) (w Θ N : ℝ) :
    -((w * (N * ‖Readings.zeta P x i‖ * -Θ)) • Readings.ehat P x i) =
      (w * Θ * N) • Readings.zeta P x i := by
  have hn : ‖Readings.zeta P x i‖ ≠ 0 := norm_ne_zero_iff.2 hne
  unfold Readings.ehat Mat2.unitVec
  rw [smul_smul, ← neg_smul]
  congr 1
  field_simp

/-- The family readout has the rates of the protocol readout. -/
theorem familyReadout_Gam (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (l : ℝ) (n : ℕ) :
    (Protocol.familyReadout W P N1 k m l).Gam P N1 k n = (Protocol.readout W P N1 k).Gam P N1 k n :=
  by rfl

/-- In the family readout, layer `n + 1` is planted at the planting time of stage `n`. -/
theorem familyReadout_tIn_succ (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) (l : ℝ) (n : ℕ) :
    (Protocol.familyReadout W P N1 k m l).tIn (n + 1) =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n := by rfl

/-- The ramps of the family readout are those of the planting of stage `m`. -/
theorem familyReadout_ramp_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (l : ℝ) (i : Fin (m + 1)) (t : ℝ) :
    (Protocol.familyReadout W P N1 k (m + 1) l).ramp P N1 k (i.val + 1) t =
      Readings.ramp (Protocol.protocolData W.CS P N1 k).pr.eta
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P t i := by
  unfold SkeletonReadout.ramp Readings.ramp
  rw [ite_eq_right (Nat.succ_ne_zero _), familyReadout_Gam, familyReadout_tIn_succ,
    ReadoutDict.readout_Gam_succ]
  have hG := ReadoutDict.stageOut_P_Gam_eq (Protocol.protocolData W.CS P N1 k) m i.val i.isLt
  have hT := ReadoutDict.stageOut_P_tin_eq (Protocol.protocolData W.CS P N1 k) m i.val i.isLt
  have hP : (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P := rfl
  rw [hP] at hG hT
  have hi : (⟨i.val, i.isLt⟩ : Fin (m + 1)) = i := rfl
  rw [hi] at hG hT
  rw [hG, hT, Protocol.protocolData_pr]

/-- On the window, an upward unit covector of the family readout is the unit covector of the run. -/
theorem familyReadout_ehat_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (l : ℝ) {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)
    (i : Fin (m + 1)) (h2 : 0 < (Protocol.familyReadout W P N1 k (m + 1) l).zeta (i.val + 1) t 1) :
    (Protocol.familyReadout W P N1 k (m + 1) l).ehat (i.val + 1) t =
      Readings.ehat (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) i := by
  unfold SkeletonReadout.ehat
  rw [ite_eq_right (Nat.succ_ne_zero _), Bridge.familyReadout_phi_eq W P N1 k l hw i]
  rw [Bridge.familyReadout_zeta_eq W P N1 k l hw i] at h2
  exact ReadoutDict.unitAt_arcsin_unitVec h2

/-- On the window, with upward covectors, the strain below of the family readout is the strain
reading of the run. -/
private theorem familyReadout_Dbelow_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (l : ℝ) {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)
    {jj : ℕ} (hjj : jj ≤ m + 2)
    (hchart : ∀ i : Fin (m + 1), i.val + 1 < jj →
      0 < (Protocol.familyReadout W P N1 k (m + 1) l).zeta (i.val + 1) t 1) :
    (Protocol.familyReadout W P N1 k (m + 1) l).Dbelow P N1 k jj t =
      Readings.Dbelow (Protocol.protocolData W.CS P N1 k).pr.eta
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P t
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
        ((Protocol.familyReadout W P N1 k (m + 1) l).psidot t) jj := by
  unfold SkeletonReadout.Dbelow Readings.Dbelow
  congr 1
  rw [sum_Ico_one_eq_sum_fin _ hjj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.val + 1 < jj
  · rw [ite_eq_left hi, ite_eq_left hi, familyReadout_ramp_eq,
      familyReadout_ehat_eq W P N1 k l hw i (hchart i hi),
      Bridge.familyReadout_Omega_eq W P N1 k l hw i]
  · rw [ite_eq_right hi, ite_eq_right hi]

/-- On the window, the base direction of the family readout is the base direction of the run. -/
private theorem familyReadout_ehat_zero_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {m : ℕ} (l : ℝ) {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) :
    (Protocol.familyReadout W P N1 k (m + 1) l).ehat 0 t =
      Readings.baseDir
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) := by
  unfold SkeletonReadout.ehat
  rw [ite_eq_left rfl, Readings.baseDir_eq, Bridge.familyReadout_psi_eq W P N1 k l hw]

/-- On the window, with upward covectors, the gradient below of the family readout is the gradient
reading of the run. -/
private theorem familyReadout_Gbelow_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (l : ℝ) {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)
    {jj : ℕ} (hjj1 : 1 ≤ jj) (hjj : jj ≤ m + 2)
    (hchart : ∀ i : Fin (m + 1), i.val + 1 < jj →
      0 < (Protocol.familyReadout W P N1 k (m + 1) l).zeta (i.val + 1) t 1) :
    (Protocol.familyReadout W P N1 k (m + 1) l).Gbelow P N1 k jj t =
      Readings.Gbelow (Protocol.protocolData W.CS P N1 k).pr.eta
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P t
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
        jj := by
  unfold SkeletonReadout.Gbelow Readings.Gbelow
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_of_lt_of_le Nat.zero_lt_one hjj1),
    neg_add, sum_Ico_one_eq_sum_fin _ hjj, ← Finset.sum_neg_distrib]
  congr 1
  · unfold SkeletonReadout.ramp SkeletonReadout.Aamp
    rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, familyReadout_ehat_zero_eq W P N1 k l hw,
      ← ReadoutDict.stageOut_P_A0_eq W P N1 k m]
    rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.val + 1 < jj
    · rw [ite_eq_left hi, ite_eq_left hi]
      have h2 := hchart i hi
      have hz := Bridge.familyReadout_zeta_eq W P N1 k l hw i
      rw [hz] at h2
      have hne : Readings.zeta (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) m).P
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) i ≠
          0 := by
        intro h0
        rw [h0] at h2
        simp at h2
      unfold SkeletonReadout.Aamp SkeletonReadout.Pamp
      rw [ite_eq_right (Nat.succ_ne_zero _), familyReadout_ramp_eq,
        familyReadout_ehat_eq W P N1 k l hw i (hchart i hi), hz,
        Bridge.familyReadout_Theta_eq W P N1 k l hw i, ← stageSetup_P_Nlay W P N1 k m i]
      exact neg_ramp_Aamp_smul_ehat hne _ _ _
    · rw [ite_eq_right hi, ite_eq_right hi, neg_zero]

/-- On the window, with upward covectors, `acoef` of the family readout is `acoef` of the run. -/
theorem familyReadout_acoef_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (l : ℝ) {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)
    (i : Fin (m + 1))
    (hchart : ∀ i' : Fin (m + 1), i'.val + 1 < i.val + 1 →
      0 < (Protocol.familyReadout W P N1 k (m + 1) l).zeta (i'.val + 1) t 1) :
    (Protocol.familyReadout W P N1 k (m + 1) l).acoef P N1 k (i.val + 1) t =
      Readings.acoef (Protocol.protocolData W.CS P N1 k).pr.eta
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P t
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) i := by
  unfold SkeletonReadout.acoef Readings.acoef
  rw [familyReadout_Gbelow_eq W P N1 k l hw (Nat.succ_le_succ (Nat.zero_le _))
      (by have := i.isLt; omega) hchart,
    Bridge.familyReadout_zeta_eq W P N1 k l hw i, ← stageSetup_P_Nlay W P N1 k m i]
  rfl

/-- On the window, `bcoef` of the family readout is `bcoef` of the run. -/
theorem familyReadout_bcoef_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (l : ℝ) {t : ℝ}
    (hw : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m ≤ t ∧
      t ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m)
    (i : Fin (m + 1)) :
    (Protocol.familyReadout W P N1 k (m + 1) l).bcoef P N1 (i.val + 1) t =
      Readings.bcoef (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) i := by
  unfold SkeletonReadout.bcoef Readings.bcoef
  rw [Bridge.familyReadout_zeta_eq W P N1 k l hw i, ← stageSetup_P_Nlay W P N1 k m i]
  rfl

/-- A vector-valued function equal to `g` on `[a, b]` has the derivative of `g` at interior
points. -/
private theorem hasDerivAt_of_eqOn_Icc_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b t : ℝ} {f' : E} (heq : ∀ s ∈ Icc a b, f s = g s) (ht : t ∈ Ioo a b)
    (hg : HasDerivAt g f' t) : HasDerivAt f f' t := by
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact heq s hs

/-- Along the run, the flow map of layer `i + 1` in the family readout has derivative `Dbelow M`. -/
theorem familyReadout_hasDerivAt_M (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (l : ℝ)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (i : Fin (m + 1)) {t : ℝ}
    (ht : t ∈ Ioo (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m))
    (hchart : ∀ i' : Fin (m + 1), i'.val + 1 < i.val + 1 →
      0 < (Protocol.familyReadout W P N1 k (m + 1) l).zeta (i'.val + 1) t 1) :
    HasDerivAt (fun τ ↦ (Protocol.familyReadout W P N1 k (m + 1) l).M (i.val + 1) τ)
      (((Protocol.familyReadout W P N1 k (m + 1) l).Dbelow P N1 k (i.val + 1) t).comp
        ((Protocol.familyReadout W P N1 k (m + 1) l).M (i.val + 1) t)) t := by
  have htI : t ∈ Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) := Ioo_subset_Icc_self ht
  have h1 := Along.hasDerivAt_M hsol ht i
  have h2 := hasDerivAt_of_eqOn_Icc_vec
    (fun s hs ↦ Bridge.familyReadout_M_eq W P N1 k l hs i) ht h1
  rw [familyReadout_Dbelow_eq W P N1 k l htI (by have := i.isLt; omega) hchart,
    Bridge.familyReadout_M_eq W P N1 k l htI i, Bridge.familyReadout_psidot_eq W P N1 k l htI]
  exact h2

/-- Along the run, the temperature amplitude of layer `i + 1` in the family readout has derivative
`acoef · Omega`. -/
theorem familyReadout_hasDerivAt_Theta (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {m : ℕ} (l : ℝ)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (i : Fin (m + 1)) {t : ℝ}
    (ht : t ∈ Ioo (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m))
    (hchart : ∀ i' : Fin (m + 1), i'.val + 1 < i.val + 1 →
      0 < (Protocol.familyReadout W P N1 k (m + 1) l).zeta (i'.val + 1) t 1) :
    HasDerivAt (fun τ ↦ (Protocol.familyReadout W P N1 k (m + 1) l).Theta (i.val + 1) τ)
      ((Protocol.familyReadout W P N1 k (m + 1) l).acoef P N1 k (i.val + 1) t *
        (Protocol.familyReadout W P N1 k (m + 1) l).Omega (i.val + 1) t) t := by
  have htI : t ∈ Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) m)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) m) := Ioo_subset_Icc_self ht
  have h1 := Along.hasDerivAt_Theta hsol ht i
  have h2 := hasDerivAt_of_eqOn_Icc
    (fun s hs ↦ Bridge.familyReadout_Theta_eq W P N1 k l hs i) ht h1
  rw [familyReadout_acoef_eq W P N1 k l htI i hchart,
    Bridge.familyReadout_Omega_eq W P N1 k l htI i]
  exact h2

end AffineCore.Skeleton.StageAux.ReadoutAlong
