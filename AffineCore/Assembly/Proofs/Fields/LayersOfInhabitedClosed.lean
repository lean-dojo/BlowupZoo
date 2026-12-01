/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Main
public import AffineCore.Assembly.Statement.Fields
import AffineCore.Cascade.Statement.Induction
import AffineCore.Cascade.Statement.Levels
import AffineCore.Cascade.Statement.Hypotheses
import AffineCore.Cascade.Statement.LayerFields
import AffineCore.Gauge.Statement.StdHyp
import AffineCore.Design.Statement.Readout
import AffineCore.Design.Statement.StageAnalysis
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Cascade.Construction.HypFacets
import AffineCore.Design.Statement.CascadeClasses
import AffineCore.Cascade.Construction.HattedFrame
import AffineCore.Cascade.Construction.LayerHypsOfAux
import AffineCore.Interface.Statement.Threshold
import AffineCore.Interface.Construction.LargenessFacets
import AffineCore.Cascade.Construction.CascadeIForcesRegAux
import CAS.CEGA
import AffineCore.Gauge.Framework.Ladder.ReadoutRun.Schedule
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Ring.IsFormallyReal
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
# Layer fields exist for every readout

Every readout in full standing has layer fields satisfying `LayersOf`: for every stage `m ≥ 1` there
are layer scales, coefficients pinned to the readout, amplitude at most `θ*_m` and levels in a level
setting, whose level sums are the layer temperature and stream function
(`LayersOfInhabitedClosed.proof`). The scales and coefficients are read off the stage, the
amplitude law comes from the loop equations of Lemma S, and the levels exist by Proposition 5.7
(ii).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace
open scoped ContDiff

namespace AffineCore.Fields

open BoussinesqBlowup Planar Cascade CascadeClasses AffineCore.StageAnalysis

namespace LayersOfInhabitedClosed

/-- The coefficient part of a layer datum: `N ≠ 0`, `σ ≠ 0`, `|p| = 1` and smoothness of `M⁻¹`, `κ`,
`1/κ` and the other coefficients on the frame. -/
def lic_CoeffOK (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (Sc : CascadeClasses.Scales) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ) : Prop :=
  L.N ≠ 0 ∧ L.sigma ≠ 0 ∧ ‖L.p‖ = 1 ∧
  ContDiffOn ℝ ∞ Minv Sc.toFrame.cdom ∧ ContDiffOn ℝ ∞ L.kap Sc.toFrame.cdom ∧
    ContDiffOn ℝ ∞ L.kinv Sc.toFrame.cdom ∧
  (∀ k', ContDiffOn ℝ ∞ (L.cp k') Sc.toFrame.cdom ∧ ContDiffOn ℝ ∞ (L.Gt k') Sc.toFrame.cdom ∧
    ContDiffOn ℝ ∞ (L.e1t k') Sc.toFrame.cdom ∧ ∀ l, ContDiffOn ℝ ∞ (L.Cm k' l) Sc.toFrame.cdom) ∧
  ContDiffOn ℝ ∞ L.c1 Sc.toFrame.cdom ∧ ContDiffOn ℝ ∞ L.c2 Sc.toFrame.cdom ∧
  ContDiffOn ℝ ∞ ah Sc.toFrame.cdom ∧ ContDiffOn ℝ ∞ bh Sc.toFrame.cdom ∧
  (∀ t ∈ Sc.toFrame.cdom, L.kap t * L.kinv t = 1) ∧
  (∀ t ∈ Sc.toFrame.I,
    S.zeta m t = TwoScale.covec (Minv t) L.p ∧ L.kap t = ‖S.zeta m t‖ ^ 2 ∧
    (∀ k', L.cp k' t = (TwoScale.metricC (Minv t) L.p) k' ∧
      L.Gt k' t = (TwoScale.gTilde (S.M m t) (S.Gbelow P N1 k m t)) k' ∧
      L.e1t k' t = (TwoScale.eTilde (Minv t) 0) k' ∧
      ∀ l, L.Cm k' l t = (TwoScale.metricC (Minv t) (e l)) k') ∧
    L.c1 t = inner ℝ (Jrot (S.zeta m t)) (S.Gbelow P N1 k m t) ∧ L.c2 t = (S.zeta m t) 0 ∧
    ah t * (L.kap t * L.sigma) = -L.c1 t ∧ bh t = L.sigma * L.c2 t)

/-- The amplitude part of a layer datum: the ramped amplitudes `ρ Θ`, `ρ Ω̂` and the ramp are
smooth, the ramped amplitudes vanish up to planting, and `(Θ, Ω̂)` solves `Θ' = â Ω̂`, `Ω̂' = b̂ Θ`
on the window. -/
def lic_AmpOK (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (Sc : CascadeClasses.Scales) (ah bh : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun t ↦ S.ramp P N1 k m t * S.Theta m t) Sc.toFrame.cdom ∧
  ContDiffOn ℝ ∞ (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) Sc.toFrame.cdom ∧
  ContDiff ℝ ∞ (S.ramp P N1 k m) ∧
  (∀ t : ℝ, t ≤ Sc.toFrame.tin →
    S.ramp P N1 k m t * S.Theta m t = 0 ∧ S.ramp P N1 k m t * S.OmegaHat P N1 m t = 0) ∧
  (∀ t ∈ Sc.toFrame.I,
    HasDerivWithinAt (S.Theta m) (ah t * S.OmegaHat P N1 m t) Sc.toFrame.I t ∧
    HasDerivWithinAt (S.OmegaHat P N1 m) (bh t * S.Theta m t) Sc.toFrame.I t)

/-- The profile part of a layer datum: `F` smooth, odd and `2π`-periodic, and the bump smooth, even,
equal to `1` on `|a| < 1/2` and zero on `|a| > 1`. -/
def lic_ProfOK (P : DesignParams) : Prop :=
  ContDiff ℝ ∞ P.F ∧ (∀ s : ℝ, P.F (-s) = -P.F s) ∧ Function.Periodic P.F (2 * π) ∧
  ContDiff ℝ ∞ P.fBump ∧ (∀ a : R2, P.fBump (-a) = P.fBump a) ∧
    (∀ a : R2, ‖a‖ < 1 / 2 → P.fBump a = 1) ∧
  (∀ a : R2, 1 < ‖a‖ → P.fBump a = 0)

/-- The top pair is nonzero where `Θ_m` is. -/
private theorem lic_ytop_ne_zero {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ} {m : ℕ} {t : ℝ}
    (h : S.Theta m t ≠ 0) : S.Ytop P N1 m t ≠ 0 := by
  intro h0
  have : (S.Ytop P N1 m t) 0 = 0 := by rw [h0]; rfl
  simp only [Fin.isValue, SkeletonReadout.Ytop, e, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_eq_same, smul_eq_mul, mul_one, ne_eq, zero_ne_one, not_false_eq_true,
      PiLp.single_eq_of_ne, mul_zero, add_zero] at this
  exact h this

/-- From the base cascade hypotheses and `Θ_m ≠ 0` on the window: layer scales exist with
`Ystar = θ*_m`. -/
private theorem lic_scales_of {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Kmaster : ℕ → ℝ} (hb : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    (hΘ : ∀ t ∈ S.Iwin m, S.Theta m t ≠ 0) :
    ∃ Sc : Scales, IsLayerScales P N1 S m Sc ∧ Sc.Ystar = thetaStar P N1 W.CTheta m := by
  have htin : 0 < S.tIn m := hb.tIn_pos
  have hTs : S.tIn m < S.Tstar := hb.tIn_lt_Tstar
  have hmem : S.tIn m ∈ S.Iwin m := ⟨le_rfl, hTs⟩
  have h5 := hb.h5
  have hY0 : S.Ytop P N1 m (S.tIn m) ≠ 0 := lic_ytop_ne_zero (hΘ _ hmem)
  have hpos : 0 < thetaStar P N1 W.CTheta m :=
    lt_of_lt_of_le (norm_pos_iff.mpr hY0) (h5 _ hmem).1
  let Sc : Scales :=
    { t0 := 0
      tin := S.tIn m
      Tstar := S.Tstar
      ell := ell P N1 m
      piL := gaugePi P N1 m
      wt := fun t ↦ ‖S.Ytop P N1 m t‖ / thetaStar P N1 W.CTheta m
      t0_lt_tin := htin
      tin_lt_Tstar := hTs
      ell_pos := hb.ell_pos
      one_le_piL := le_trans hb.one_le_sigma hb.sigma_le
      ellInv_le_piL := hb.ellInv_le
      length_le_piL := hb.length_le
      wt_pos := fun t ht ↦ div_pos (norm_pos_iff.mpr (lic_ytop_ne_zero (hΘ t ht))) hpos
      wt_le_one := fun t ht ↦ (div_le_one hpos).mpr (h5 t ht).1
      N := N P N1 m
      sigma := S.sigma (m - 1)
      Q := (Q P m : ℝ)
      Ystar := thetaStar P N1 W.CTheta m
      p := S.p m
      norm_p := hb.norm_p hmem
      one_lt_N := hb.one_lt_N
      one_le_sigma := hb.one_le_sigma
      sigma_le_piL := hb.sigma_le
      piL_le_N_rpow := hb.h0p.gauge_le
      Q_ge := by exact_mod_cast hb.h0p.q_ge
      Ystar_pos := hpos
      ell_N := hb.ellN_le }
  refine ⟨Sc, ?_, rfl⟩
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, fun t ↦ rfl⟩, rfl, rfl, rfl, rfl⟩

/-- Under the facts of Lemma S, `Θ_m` does not vanish on the window of stage `m ≥ 1`. -/
private theorem lic_theta_ne_zero {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    ∀ t ∈ S.Iwin m, S.Theta m t ≠ 0 :=
  fun _ ht ↦ (hS.theta_neg hm ht).ne

/-- An admissible design satisfies the profile part `lic_ProfOK`. -/
private theorem lic_prof_ok {P : DesignParams} (hP : P.Admissible) :
    ContDiff ℝ ∞ P.F ∧ (∀ s : ℝ, P.F (-s) = -P.F s) ∧ Function.Periodic P.F (2 * π) ∧
    ContDiff ℝ ∞ P.fBump ∧ (∀ a : R2, P.fBump (-a) = P.fBump a) ∧
    (∀ a : R2, ‖a‖ < 1 / 2 → P.fBump a = 1) ∧ (∀ a : R2, 1 < ‖a‖ → P.fBump a = 0) := by
  refine ⟨hP.F_smooth, hP.F_odd, hP.F_periodic, hP.fBump_smooth,
    fun a ↦ hP.fBump_radial (-a) a (norm_neg a), hP.fBump_core, fun a ha ↦ ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have h := hP.fBump_support hmem
  rw [Metric.mem_ball, dist_zero_right] at h
  linarith

/-- The amplitude law in hatted form: `acoef Ω = â Ω̂` and `(σ/N) bcoef Θ = b̂ Θ`. -/
private theorem lic_acoef_rescale {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} (hN : N P N1 m ≠ 0) (hσ : S.sigma (m - 1) ≠ 0) (t : ℝ) :
    S.acoef P N1 k m t * S.Omega m t = aHat P N1 k S m t * S.OmegaHat P N1 m t ∧
    S.sigma (m - 1) / N P N1 m * (S.bcoef P N1 m t * S.Theta m t) = S.bhat m t * S.Theta m t := by
  constructor
  · simp only [SkeletonReadout.acoef, aHat, cOne, kap, SkeletonReadout.OmegaHat]
    by_cases hκ : ‖S.zeta m t‖ ^ 2 = 0
    · simp [hκ]
    · field_simp
  · simp only [SkeletonReadout.bcoef, SkeletonReadout.bhat]
    field_simp

/-- Under the facts of Lemma S, `Θ_m` and `Ω̂_m` solve `Θ' = â Ω̂`, `Ω̂' = b̂ Θ` on the window. -/
private theorem lic_amp_law {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m)
    (hN : N P N1 m ≠ 0) :
    ∀ t ∈ S.Iwin m,
      HasDerivWithinAt (S.Theta m) (aHat P N1 k S m t * S.OmegaHat P N1 m t) (S.Iwin m) t ∧
      HasDerivWithinAt (S.OmegaHat P N1 m) (S.bhat m t * S.Theta m t) (S.Iwin m) t := by
  intro t ht
  have hσ : S.sigma (m - 1) ≠ 0 := (hS.sigma_pos (m - 1)).ne'
  obtain ⟨hΘ, hΩ⟩ := hS.amplitude_law hm ht
  obtain ⟨h1, h2⟩ := lic_acoef_rescale (k := k) (S := S) hN hσ t
  refine ⟨hΘ.congr_deriv h1, ?_⟩
  have hfun : S.OmegaHat P N1 m = fun τ ↦ S.sigma (m - 1) / N P N1 m * S.Omega m τ := by
    funext τ
    simp only [SkeletonReadout.OmegaHat]
    ring
  rw [hfun]
  exact (hΩ.const_mul (S.sigma (m - 1) / N P N1 m)).congr_deriv h2

/-- For layer scales, the frame domain is `(0, T*)`, the interval is the stage window and the
planting time is `t_in(m)`. -/
private theorem lic_scales_sets {P : DesignParams} {N1 : ℝ} {S : SkeletonReadout} {m : ℕ}
    {Sc : CascadeClasses.Scales} (hSc : IsLayerScales P N1 S m Sc) :
    Sc.toFrame.cdom = Ioo 0 S.Tstar ∧ Sc.toFrame.I = S.Iwin m ∧ Sc.toFrame.tin = S.tIn m := by
  obtain ⟨⟨h0, htin, hT, -⟩, -⟩ := hSc
  refine ⟨?_, ?_, htin⟩
  · change Ioo Sc.toFrame.t0 Sc.toFrame.Tstar = Ioo 0 S.Tstar
    rw [h0, hT]
  · change Ico Sc.toFrame.tin Sc.toFrame.Tstar = Ico (S.tIn m) S.Tstar
    rw [htin, hT]

/-- The amplitude part `lic_AmpOK` holds for the layer scales and pins of stage `m`. -/
private theorem lic_amp_ok {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Kmaster : ℕ → ℝ} (hS : ReadoutFacts W P ε N1 k S) (hm : 1 ≤ m)
    (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    {Sc : CascadeClasses.Scales} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (hSc : IsLayerScales P N1 S m Sc) (hpins : LayerPins P N1 k S m L Minv ah bh) :
    lic_AmpOK P N1 k S m Sc ah bh := by
  obtain ⟨hcdom, hI, htin⟩ := lic_scales_sets hSc
  obtain ⟨hramp, hr0, -, -, hΘs, hΩs, -⟩ := hbase.ramp_facts
  have hN : N P N1 m ≠ 0 := by cas
  refine ⟨by rw [hcdom]; exact hΘs, by rw [hcdom]; exact hΩs, hramp, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [htin] at ht
    simp only [hr0 t ht, zero_mul, and_self]
  · rw [hI] at ht ⊢
    obtain ⟨-, hah, hbh⟩ := hpins.2.2.2 t ht
    rw [hah, hbh]
    exact lic_amp_law hS hm hN t ht

section
open TwoScale AffineCore.Construction.Cascade AffineCore.Construction.Cascade.HattedFrame

/-- Coordinate formula for `Mᵀ v` in terms of the columns of `M`. -/
private theorem lic_transpose_apply (M : Mat2) (v : R2) :
    Mat2.transpose M v = inner ℝ v (M (e 0)) • e 0 + inner ℝ v (M (e 1)) • e 1 := by
  have h : ∀ i : Fin 2, (Mat2.transpose M v) i = inner ℝ v (M (e i)) := by
    intro i
    have : (Mat2.transpose M v) i = inner ℝ (e i) (Mat2.transpose M v) := by
      simp [e, EuclideanSpace.inner_single_left]
    rw [this, Mat2.transpose, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  conv_lhs => rw [BoussinesqBlowup.eq_smul_e_add_smul_e (Mat2.transpose M v)]
  rw [h 0, h 1]

/-- `t ↦ M(t)ᵀ v(t)` is smooth where `M` and `v` are. -/
private theorem lic_transpose_smooth {s : Set ℝ} {M : ℝ → Mat2} {v : ℝ → R2}
    (hM : ContDiffOn ℝ ∞ M s)
    (hv : ContDiffOn ℝ ∞ v s) : ContDiffOn ℝ ∞ (fun t ↦ Mat2.transpose (M t) (v t)) s := by
  have : (fun t ↦ Mat2.transpose (M t) (v t)) =
      fun t ↦ inner ℝ (v t) (M t (e 0)) • e 0 + inner ℝ (v t) (M t (e 1)) • e 1 := by
    funext t; exact lic_transpose_apply _ _
  rw [this]
  exact ((hv.inner ℝ (hM.clm_apply contDiffOn_const)).smul contDiffOn_const).add
    ((hv.inner ℝ (hM.clm_apply contDiffOn_const)).smul contDiffOn_const)

/-- The rotation `Jrot` is `Mat2.perp`. -/
private theorem lic_Jrot_eq_perp (v : R2) : Jrot v = Mat2.perp v := by rfl

/-- `t ↦ Jrot (v t)` is smooth where `v` is. -/
private theorem lic_Jrot_smooth {s : Set ℝ} {v : ℝ → R2} (hv : ContDiffOn ℝ ∞ v s) :
    ContDiffOn ℝ ∞ (fun t ↦ Jrot (v t)) s := by
  unfold Jrot
  exact (((CascadeIForcesRegAux.cd_proj hv 1).neg).smul contDiffOn_const).add
    ((CascadeIForcesRegAux.cd_proj hv 0).smul contDiffOn_const)

/-- For layer scales of stage `m`, layer coefficients, an inverse flow map and hatted coefficients
exist that are pinned to the readout and satisfy `lic_CoeffOK`. -/
private theorem lic_coeffs_exist {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {m : ℕ}
    (hm : 1 ≤ m) {Sc : Scales} (hSc : IsLayerScales P N1 S m Sc) :
    ∃ (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ),
      LayerPins P N1 k S m L Minv ah bh ∧ lic_CoeffOK P N1 k S m Sc L Minv ah bh := by
  have hF : FrameInputs Sc.toFrame S P N1 k m := FrameInputs.of_layer hSc hS hm
  have hMsm : ContDiffOn ℝ ∞ (S.M m) (S.Iwin m) := (hS.junctions.1 m hm).1
  have hMd : ∀ t ∈ S.Iwin m, HasDerivWithinAt (S.M m) ((S.Dbelow P N1 k m t).comp (S.M m t))
      (S.Iwin m) t := fun t ht ↦ hS.frame_law hm ht
  have hinv : ∀ t ∈ S.Iwin m, (S.M m t).comp (S.Minv m t) = ContinuousLinearMap.id ℝ R2 ∧
      (S.Minv m t).comp (S.M m t) = ContinuousLinearMap.id ℝ R2 := fun t ht ↦ hS.minv_inverse hm ht
  obtain ⟨hMx, hMix, hinvx, -, -, hagree⟩ := package hF hMsm.continuousOn hMd hinv
  obtain ⟨h0, htin, hT, -, -, -, hN, _, hp⟩ := LayerHypsOfAux.scales_split hSc
  have hcdom : Sc.toFrame.cdom = Ioo 0 S.Tstar := by
    change Ioo Sc.t0 Sc.Tstar = Ioo 0 S.Tstar; rw [h0, hT]
  have hI : Sc.toFrame.I = S.Iwin m := by
    change Ico Sc.tin Sc.Tstar = Ico (S.tIn m) S.Tstar; rw [htin, hT]
  have hσ : S.sigma (m - 1) ≠ 0 := (hS.sigma_pos _).ne'
  have hNm : N P N1 m ≠ 0 := by rw [← hN]; exact (lt_trans one_pos Sc.one_lt_N).ne'
  have hpn : ‖S.p m‖ = 1 := by rw [← hp]; exact Sc.norm_p
  set G : ℝ → R2 := fun t ↦ S.Gbelow P N1 k m t
  have hGsm : ContDiffOn ℝ ∞ G (Ioo 0 S.Tstar) := (hS.background_smooth hm).2
  set ζx : ℝ → R2 := fun t ↦ covec (MhatInv hF t) (S.p m)
  have hζsm : ContDiffOn ℝ ∞ ζx (Ioo 0 S.Tstar) := lic_transpose_smooth hMix contDiffOn_const
  have hζne : ∀ t ∈ Ioo 0 S.Tstar, ζx t ≠ 0 := by
    intro t ht h0'
    have h1 : inner ℝ (ζx t) (Mhat hF t (S.p m)) = 1 := by
      change inner ℝ (Mat2.transpose (MhatInv hF t) (S.p m)) (Mhat hF t (S.p m)) = 1
      rw [Mat2.transpose, ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
        (hinvx t ht).2, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hpn, one_pow]
    rw [h0', inner_zero_left] at h1
    exact zero_ne_one h1
  have hkap_sm : ContDiffOn ℝ ∞ (fun t ↦ ‖ζx t‖ ^ 2) (Ioo 0 S.Tstar) := hζsm.norm_sq ℝ
  have hkap_ne : ∀ t ∈ Ioo 0 S.Tstar, ‖ζx t‖ ^ 2 ≠ 0 := fun t ht ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (hζne t ht))
  let c1 : ℝ → ℝ := fun t ↦ inner ℝ (Jrot (ζx t)) (G t)
  let c2 : ℝ → ℝ := fun t ↦ (ζx t) 0
  let L : LayerCoeffs :=
    { N := N P N1 m, sigma := S.sigma (m - 1), p := S.p m,
      kap := fun t ↦ ‖ζx t‖ ^ 2, kinv := fun t ↦ (‖ζx t‖ ^ 2)⁻¹,
      cp := fun j t ↦ (metricC (MhatInv hF t) (S.p m)) j,
      Cm := fun j l t ↦ (metricC (MhatInv hF t) (e l)) j,
      Gt := fun j t ↦ (gTilde (Mhat hF t) (G t)) j,
      e1t := fun j t ↦ (eTilde (MhatInv hF t) 0) j,
      c1 := c1, c2 := c2 }
  let ah : ℝ → ℝ := fun t ↦ -c1 t / (‖ζx t‖ ^ 2 * S.sigma (m - 1))
  let bh : ℝ → ℝ := fun t ↦ S.sigma (m - 1) * c2 t
  have hc1 : ContDiffOn ℝ ∞ c1 (Ioo 0 S.Tstar) := (lic_Jrot_smooth hζsm).inner ℝ hGsm
  have hc2 : ContDiffOn ℝ ∞ c2 (Ioo 0 S.Tstar) := CascadeIForcesRegAux.cd_proj hζsm 0
  have hζI : ∀ t ∈ S.Iwin m, ζx t = S.zeta m t := by
    intro t ht
    change covec (MhatInv hF t) (S.p m) = S.zeta m t
    rw [(hagree t ht).2, hS.zeta_eq hm ht]; rfl
  refine ⟨L, MhatInv hF, ah, bh, ⟨rfl, rfl, rfl, fun t ht ↦ ⟨(hagree t ht).2, ?_, ?_⟩⟩, ?_⟩
  · change -c1 t / (‖ζx t‖ ^ 2 * S.sigma (m - 1)) = aHat P N1 k S m t
    unfold aHat cOne kap
    rw [show c1 t = inner ℝ (Jrot (ζx t)) (G t) from rfl, hζI t ht, lic_Jrot_eq_perp, neg_div]
  · change S.sigma (m - 1) * (ζx t) 0 = S.bhat m t
    unfold SkeletonReadout.bhat; rw [hζI t ht]
  refine ⟨hNm, hσ, hpn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcdom]; exact hMix
  · rw [hcdom]; exact hkap_sm
  · rw [hcdom]; exact hkap_sm.inv hkap_ne
  · intro j
    refine ⟨?_, ?_, ?_, fun l ↦ ?_⟩
    · rw [hcdom]
      change ContDiffOn ℝ ∞ (fun t ↦ (MhatInv hF t (Mat2.transpose (MhatInv hF t) (S.p m))) j) _
      exact CascadeIForcesRegAux.cd_proj (hMix.clm_apply hζsm) j
    · rw [hcdom]
      change ContDiffOn ℝ ∞ (fun t ↦ (Mat2.transpose (Mhat hF t) (G t)) j) _
      exact CascadeIForcesRegAux.cd_proj (lic_transpose_smooth hMx hGsm) j
    · rw [hcdom]
      change ContDiffOn ℝ ∞ (fun t ↦ (MhatInv hF t (e 0)) j) _
      exact CascadeIForcesRegAux.cd_proj (hMix.clm_apply contDiffOn_const) j
    · rw [hcdom]
      change ContDiffOn ℝ ∞ (fun t ↦ (MhatInv hF t (Mat2.transpose (MhatInv hF t) (e l))) j) _
      exact CascadeIForcesRegAux.cd_proj
          (hMix.clm_apply (lic_transpose_smooth hMix contDiffOn_const)) j
  · rw [hcdom]; exact hc1
  · rw [hcdom]; exact hc2
  · rw [hcdom]
    exact (hc1.neg).div (hkap_sm.mul contDiffOn_const)
      (fun t ht ↦ mul_ne_zero (hkap_ne t ht) hσ)
  · rw [hcdom]; exact contDiffOn_const.mul hc2
  · intro t ht
    rw [hcdom] at ht
    change ‖ζx t‖ ^ 2 * (‖ζx t‖ ^ 2)⁻¹ = 1
    exact mul_inv_cancel₀ (hkap_ne t ht)
  · intro t ht
    rw [hI] at ht
    refine ⟨?_, ?_, fun j ↦ ⟨rfl, ?_, rfl, fun l ↦ rfl⟩, ?_, ?_, ?_, rfl⟩
    · change S.zeta m t = covec (MhatInv hF t) (S.p m)
      exact (hζI t ht).symm
    · change ‖ζx t‖ ^ 2 = ‖S.zeta m t‖ ^ 2
      rw [hζI t ht]
    · change (gTilde (Mhat hF t) (G t)) j = (gTilde (S.M m t) (S.Gbelow P N1 k m t)) j
      rw [(hagree t ht).1]
    · change c1 t = inner ℝ (Jrot (S.zeta m t)) (S.Gbelow P N1 k m t)
      change inner ℝ (Jrot (ζx t)) (G t) = _
      rw [hζI t ht]
    · change (ζx t) 0 = (S.zeta m t) 0
      rw [hζI t ht]
    · change -c1 t / (‖ζx t‖ ^ 2 * S.sigma (m - 1)) * (‖ζx t‖ ^ 2 * S.sigma (m - 1)) = -c1 t
      have htc : t ∈ Ioo 0 S.Tstar :=
        ⟨lt_of_lt_of_le (by linarith [MasterRun.readout_one_le_tIn hS hm]) ht.1, ht.2⟩
      exact div_mul_cancel₀ _ (mul_ne_zero (hkap_ne t htc) hσ)

end

/-- The coefficient, amplitude and profile parts together give `LevelDataOK`. -/
private theorem lic_levelDataOK_of {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {Sc : CascadeClasses.Scales} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (hC : lic_CoeffOK P N1 k S m Sc L Minv ah bh) (hA : lic_AmpOK P N1 k S m Sc ah bh)
    (hF : lic_ProfOK P) :
    LevelDataOK Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh := by
  obtain ⟨hN, hσ, hp, hMinv, hkap, hkinv, hvec, hc1, hc2, hah, hbh, hone, hI⟩ := hC
  obtain ⟨hPΘ, hPΩ, hw, hvan, hlaw⟩ := hA
  obtain ⟨hF1, hF2, hF3, hf1, hf2, hf3, hf4⟩ := hF
  refine ⟨hN, hσ, hp, hMinv, hkap, hkinv, hvec, hc1, hc2, hah, hbh, hPΘ, hPΩ, hw, hone, hvan, ?_,
    hF1, hF2, hF3, hf1, hf2, hf3, hf4⟩
  intro t ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI t ht
  obtain ⟨h8, h9⟩ := hlaw t ht
  exact ⟨h1, h2, h3, h4, h5, h6, h7, rfl, rfl, h8, h9⟩

/-- Assembling a layer datum: scales with `Ystar = θ*_m`, coefficients for them, the amplitude part
and the profile part give scales, pins, the amplitude bound and `LevelDataOK`. -/
private theorem lic_layer_datum_of {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ}
    (hE : ∃ Sc : CascadeClasses.Scales, IsLayerScales P N1 S m Sc ∧
      Sc.Ystar = thetaStar P N1 W.CTheta m)
    (hA : ∀ Sc : CascadeClasses.Scales, IsLayerScales P N1 S m Sc →
      ∃ (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ),
        LayerPins P N1 k S m L Minv ah bh ∧ lic_CoeffOK P N1 k S m Sc L Minv ah bh)
    (hB : ∀ (Sc : CascadeClasses.Scales) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ),
      IsLayerScales P N1 S m Sc → LayerPins P N1 k S m L Minv ah bh → lic_AmpOK P N1 k S m Sc ah bh)
    (hF : lic_ProfOK P) :
    ∃ (Sc : CascadeClasses.Scales) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ),
      IsLayerScales P N1 S m Sc ∧ LayerPins P N1 k S m L Minv ah bh ∧
      Sc.Ystar ≤ thetaStar P N1 W.CTheta m ∧
      LevelDataOK Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
        (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
        (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh := by
  obtain ⟨Sc, hSc, hY⟩ := hE
  obtain ⟨L, Minv, ah, bh, hpins, hC⟩ := hA Sc hSc
  exact ⟨Sc, L, Minv, ah, bh, hSc, hpins, hY.le,
      lic_levelDataOK_of hC (hB Sc L Minv ah bh hSc hpins) hF⟩

/-- With the base hypotheses at every stage, the existence of levels (Proposition 5.7 (ii)) and a
layer datum at every stage, layer fields in `LayersOf` exist. -/
private theorem lic_layers_exist_of {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {Cb Cprime cj CRc : ℕ → ℝ} {Kf : ℕ → ℝ} {Kmaster : ℕ → ℝ}
    (hbase : ∀ m : ℕ, 1 ≤ m → CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc (Kf m) Kmaster)
    (h57 : ∀ m : ℕ, 1 ≤ m → ∀ (K : ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
      (Sc : CascadeClasses.Scales),
      StageLevelsExist W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster L Minv ah bh Sc)
    (hdatum : ∀ m : ℕ, 1 ≤ m →
      ∃ (Sc : CascadeClasses.Scales) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ),
        IsLayerScales P N1 S m Sc ∧ LayerPins P N1 k S m L Minv ah bh ∧
        Sc.Ystar ≤ thetaStar P N1 W.CTheta m ∧
        LevelDataOK Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
          (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
          (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh) :
    ∃ θL ψL : ℕ → ℝ → R2 → ℝ, Fields.LayersOf W P ε N1 k S θL ψL := by
  classical
  have hex : ∀ m : ℕ, 1 ≤ m →
      ∃ w : LayerCoeffs × (ℝ → Mat2) × (ℝ → ℝ) × (ℝ → ℝ) × CascadeClasses.Scales × (ℕ → LevelPair),
        IsLayerScales P N1 S m w.2.2.2.2.1 ∧ LayerPins P N1 k S m w.1 w.2.1 w.2.2.1 w.2.2.2.1 ∧
        w.2.2.2.2.1.Ystar ≤ thetaStar P N1 W.CTheta m ∧
        LevelSetting w.2.2.2.2.1.toFrame w.1 (S.M m) w.2.1 (S.zeta m) (S.Gbelow P N1 k m)
          (S.ramp P N1 k m) (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦
            S.ramp P N1 k m t * S.Theta m t)
          (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump w.2.2.1 w.2.2.2.1 (J k m)
          w.2.2.2.2.2 := by
    intro m hm
    obtain ⟨Sc, L, Minv, ah, bh, hSc, hpins, hY, hD⟩ := hdatum m hm
    obtain ⟨Y, hYf⟩ := h57 m hm (Kf m) L Minv ah bh Sc (hbase m hm) hSc hpins hY hD
    exact ⟨(L, Minv, ah, bh, Sc, Y), hSc, hpins, hY, hD, hYf⟩
  have hex' : ∀ m : ℕ,
      ∃ w : LayerCoeffs × (ℝ → Mat2) × (ℝ → ℝ) × (ℝ → ℝ) × CascadeClasses.Scales × (ℕ → LevelPair),
        1 ≤ m →
        IsLayerScales P N1 S m w.2.2.2.2.1 ∧ LayerPins P N1 k S m w.1 w.2.1 w.2.2.1 w.2.2.2.1 ∧
        w.2.2.2.2.1.Ystar ≤ thetaStar P N1 W.CTheta m ∧
        LevelSetting w.2.2.2.2.1.toFrame w.1 (S.M m) w.2.1 (S.zeta m) (S.Gbelow P N1 k m)
          (S.ramp P N1 k m) (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦
            S.ramp P N1 k m t * S.Theta m t)
          (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump w.2.2.1 w.2.2.2.1 (J k m)
          w.2.2.2.2.2 := by
    intro m
    by_cases hm : 1 ≤ m
    · obtain ⟨w, hw⟩ := hex m hm
      exact ⟨w, fun _ ↦ hw⟩
    · obtain ⟨w, -⟩ := hex 1 le_rfl
      exact ⟨w, fun h ↦ absurd h hm⟩
  choose w hw using hex'
  refine ⟨fun m ↦ if 1 ≤ m then layerTheta P N1 k S m (w m).2.2.2.2.2 else 0,
    fun m ↦ if 1 ≤ m then layerPsi P N1 k S m (w m).1 (w m).2.2.2.2.2 else 0, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro m hm
    obtain ⟨h1, h2, h3, h4⟩ := hw m hm
    refine ⟨(w m).1, (w m).2.1, (w m).2.2.1, (w m).2.2.2.1, (w m).2.2.2.2.1, (w m).2.2.2.2.2,
      h1, h2, h3, h4, ?_, ?_⟩
    · simp only [ite_eq_left hm]; rfl
    · simp only [ite_eq_left hm]; rfl

/-- A layer datum exists at every stage `m ≥ 1` under the base cascade hypotheses. -/
private theorem lic_layer_datum {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ} (hP : P.Admissible)
    (hS : ReadoutFacts W P ε N1 k S) (hm : 1 ≤ m)
    (hb : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
    ∃ (Sc : CascadeClasses.Scales) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ),
      IsLayerScales P N1 S m Sc ∧ LayerPins P N1 k S m L Minv ah bh ∧
      Sc.Ystar ≤ thetaStar P N1 W.CTheta m ∧
      LevelDataOK Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
        (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
        (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh :=
  lic_layer_datum_of (lic_scales_of hb (lic_theta_ne_zero hS hm))
    (fun _ hSc ↦ lic_coeffs_exist hS hm hSc)
    (fun _ _ _ _ _ hSc hpins ↦ lic_amp_ok hS hm hb hSc hpins) (lic_prof_ok hP)

/-- Layer fields in `LayersOf` exist under the base hypotheses at every stage and Proposition 5.7
(ii). -/
private theorem lic_layers_exist {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {Cb Cprime cj CRc : ℕ → ℝ} {Kf : ℕ → ℝ} {Kmaster : ℕ → ℝ} (hP : P.Admissible)
    (hS : ReadoutFacts W P ε N1 k S)
    (hbase : ∀ m : ℕ, 1 ≤ m → CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc (Kf m) Kmaster)
    (h57 : ∀ m : ℕ, 1 ≤ m → ∀ (K : ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
      (Sc : CascadeClasses.Scales),
      StageLevelsExist W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster L Minv ah bh Sc) :
    ∃ θL ψL : ℕ → ℝ → R2 → ℝ, Fields.LayersOf W P ε N1 k S θL ψL :=
  lic_layers_exist_of hbase h57 (fun m hm ↦ lic_layer_datum hP hS hm (hbase m hm))

section
open Interface

/-- At every stage, Proposition 6.1 and `Largeness` give `r* < Q_m`, the base cascade hypotheses,
the nesting of the cores and the smallness of the level gain. -/
theorem lic_stage_base {W : StageWindows} {Lc : CascadeLetters} {C : ℕ → ℝ} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {Cprime cj : ℕ → ℝ}
    {LC : LevelTableCoeffs} {rfrak : ℕ → ℝ}
    (h61 : DeliveredHyps W Lc C P B ε N1 k S Cprime cj (masterK Lc.cK (CRcOf P) (Cbar C) rfrak LC))
    (hlarge : Largeness W P ε N1 (masterK Lc.cK (CRcOf P) (Cbar C) rfrak LC)) {m : ℕ} (hm : 1 ≤ m) :
    OrderBound P k m ∧
      CascadeHypBase W Lc P B ε N1 k S m C Cprime cj (CRcOf P) (frameBound W P N1 k S m)
        (masterK Lc.cK (CRcOf P) (Cbar C) rfrak LC) ∧
      CascadeHypH6Nesting P N1 S m (frameBound W P N1 k S m) ∧
      7 * masterK Lc.cK (CRcOf P) (Cbar C) rfrak LC 0 * levelGain P N1 m ≤ P.s0 / 2 := by
  obtain ⟨hob, hbase, hnest⟩ := h61 m hm
  exact ⟨hob, hbase, hnest, hlarge.n8.master_levelGain hm⟩

end

/-- Layer fields exist for a readout under the facts of Lemma S, Proposition 6.1, `Largeness` and
Proposition 5.7 (ii). -/
private theorem lic_main {W : StageWindows} {C : ℕ → ℝ} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hP : P.Admissible)
    (hS : ReadoutFacts W P ε N1 k S) {Lc : CascadeLetters} {Cprime cj : ℕ → ℝ}
    {LC : LevelTableCoeffs} {rfrak : ℕ → ℝ}
    (h61 : Interface.DeliveredHyps W Lc C P B ε N1 k S Cprime cj
      (Cascade.masterK Lc.cK (Interface.CRcOf P) (Cascade.Cbar C) rfrak LC))
    (hlarge : Interface.Largeness W P ε N1
      (Cascade.masterK Lc.cK (Interface.CRcOf P) (Cascade.Cbar C) rfrak LC))
    (h57 : ∀ m : ℕ, 1 ≤ m → ∀ (K : ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
      (Sc : CascadeClasses.Scales),
      StageLevelsExist W Lc P B ε N1 k S m C Cprime cj (Interface.CRcOf P) K
        (Cascade.masterK Lc.cK (Interface.CRcOf P) (Cascade.Cbar C) rfrak LC) L Minv ah bh Sc) :
    Fields.LayersOfInhabited W P ε N1 k S :=
  lic_layers_exist hP hS (fun _ hm ↦ (lic_stage_base h61 hlarge hm).2.1) h57

end LayersOfInhabitedClosed

open Fields.LayersOfInhabitedClosed AffineCore.StageAnalysis Cascade in
/-- `LayersOfInhabitedClosed`: every readout in full standing has layer fields in `LayersOf`. -/
theorem LayersOfInhabitedClosed.proof : LayersOfInhabitedClosed := by
  intro W A C P B ε N1 k S hH
  obtain ⟨Lc, Cprime, cj, LC, rfrak, h61, _, hlarge, _, _, _, _, _, h57⟩ := hH.cascadeTier
  exact lic_main hH.budg.skel.admissible hH.budg.skel.facts h61 hlarge
    (fun m hm K L Minv ah bh Sc ↦ h57 m hm K _ L Minv ah bh Sc)

end AffineCore.Fields
