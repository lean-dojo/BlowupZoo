/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Construction.BaseCalculus

public import AffineCore.Assembly.Statement.LayerFacts
import AffineCore.Interface.Statement.StdHypFull
import AffineCore.Gauge.Statement.StdHyp
import AffineCore.Interface.Statement.Threshold
import AffineCore.Interface.Statement.Hypotheses
import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Proofs.CascadeHypH6AffineOfBelowClosed
import AffineCore.Assembly.Construction.BaseFacts
import AffineCore.Cascade.Statement.Hypotheses
import BoussinesqBlowup.Main
import AffineCore.Assembly.Statement.Fields
import AffineCore.Cascade.Statement.LayerFields
import AffineCore.Design.Statement.Readout
import AffineCore.Design.Statement.StageAnalysis
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Interface.Proofs.DeliveredCoreNesting
import AffineCore.Assembly.Proofs.Fields.LayersOfInhabitedClosed
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The cascade facts hold for every layer of the assembly

For every readout in full standing and layer fields in `LayersOf`, every layer `m ≥ 1` satisfies
`Cascade.CascadeFacts` on the background `thetaBelow`, `PsiBelow` made of the base and the layers
below it (`CascadeFactsClosed.proof`). The proof is an induction on `m`: the conclusions of the
cascade lemma for the layers `j < m` make their background affine on the core of layer `m`
(hypothesis H6), Proposition 6.1 supplies the other hypotheses, and the cascade lemma then applies
to layer `m`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Laplacian InnerProductSpace
open scoped ContDiff

namespace AffineCore.Assembly

open BoussinesqBlowup Cascade CascadeClasses Interface AffineCore.Fields AffineCore.StageAnalysis
  BaseCalculus BaseFacts

namespace CascadeFactsClosed

/-- From the nesting of the cores and `t_in(m) ≥ 1`: on the core ball of layer `m` the base
temperature is `-A₀ ⟨ê₀(t), x⟫`, the base velocity is `ψ' R x` with vorticity `2ψ'`, and the base
stream function is `C^3` near the ball. -/
private theorem base_affine {P : DesignParams} (hP : P.Admissible)
    {S : SkeletonReadout} {N1 : ℝ}
    {m : ℕ} (htin : 1 ≤ S.tIn m) {K : ℝ} (hnest : Cascade.CascadeHypH6Nesting P N1 S m K) :
    ∀ t ∈ S.Iwin m, ∃ O : Set R2, IsOpen O ∧ Metric.closedBall (0 : R2) (K * ell P N1 m) ⊆ O ∧
      ContDiffOn ℝ 3 (basePsi P S t) O ∧ DifferentiableOn ℝ (baseTheta P S t) O ∧
      ∀ x ∈ Metric.closedBall (0 : R2) (K * ell P N1 m),
        baseTheta P S t x = -(P.A0 * inner ℝ (S.ehat 0 t) x) ∧
          perpGrad (basePsi P S t) x = (S.psidot t • Mat2.rotGen) x ∧
            Laplacian.laplacian (basePsi P S t) x = 2 * S.psidot t := by
  intro t ht
  obtain ⟨-, -, -, hK14, hKs0, -, -, h14, -⟩ := hnest t ht
  have ht1 : 1 ≤ t := le_trans htin ht.1
  refine ⟨Metric.ball (0 : R2) 2 ∩ Metric.ball (0 : R2) (P.R0 + 1),
    Metric.isOpen_ball.inter Metric.isOpen_ball,
    (Metric.closedBall_subset_closedBall hK14).trans h14, ?_, ?_, fun x hx ↦ ?_⟩
  · exact (contDiff_const.mul
        (hP.H_smooth.of_le (by exact WithTop.coe_le_coe.mpr le_top))).contDiffOn
  · exact fun x _ ↦ (baseTheta_differentiableAt hP S t x).differentiableWithinAt
  have hx14 : x ∈ Metric.closedBall (0 : R2) (1 / 4) := Metric.closedBall_subset_closedBall hK14 hx
  obtain ⟨hx2, hxR⟩ := h14 hx14
  rw [Metric.mem_ball, dist_zero_right] at hx2 hxR
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hcell : |P.N0 * inner ℝ (S.ehat 0 t) x| < P.s0 := by
    have hN0 : 0 ≤ P.N0 := (N0_pos hP).le
    have hin : |inner ℝ (S.ehat 0 t) x| ≤ ‖x‖ := by
      have := abs_real_inner_le_norm (S.ehat 0 t) x
      rwa [Interface.DeliveredCoreNestingStatement.h6_norm_ehat_zero, one_mul] at this
    calc |P.N0 * inner ℝ (S.ehat 0 t) x| = P.N0 * |inner ℝ (S.ehat 0 t) x| := by cas
      _ ≤ P.N0 * (K * ell P N1 m) := by gcongr; exact hin.trans hx
      _ < P.s0 := hKs0
  refine ⟨baseTheta_linear_cell hP S ht1 hx2 hcell, ?_, baseOmega_eq hP S t hxR⟩
  have hu := baseU_eq_rotGen hP S t hxR
  rw [baseU] at hu
  exact hu

/-- The witnesses of one layer of `LayersOf`: layer scales, pins, amplitude at most `θ*_j`, a level
setting, and the identification of `θL j`, `ψL j` with the level sums. -/
def CascadeFactsClosedLayerWit (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout)
    (θL ψL : ℕ → ℝ → R2 → ℝ) (j : ℕ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
    (Sc : CascadeClasses.Scales) (Y : ℕ → LevelPair) : Prop :=
  IsLayerScales P N1 S j Sc ∧ LayerPins P N1 k S j L Minv ah bh ∧
    Sc.Ystar ≤ thetaStar P N1 W.CTheta j ∧
    LevelSetting Sc.toFrame L (S.M j) Minv (S.zeta j) (S.Gbelow P N1 k j) (S.ramp P N1 k j)
      (S.Theta j) (S.OmegaHat P N1 j) (fun t ↦ S.ramp P N1 k j t * S.Theta j t)
      (fun t ↦ S.ramp P N1 k j t * S.OmegaHat P N1 j t) P.F P.fBump ah bh (J k j) Y ∧
    θL j = layerTheta P N1 k S j Y ∧ ψL j = layerPsi P N1 k S j L Y

/-- From `LayersOf`, a choice of coefficients, scales and levels for every layer `j ≥ 1`. -/
private theorem lower_witnesses {W : StageWindows} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {θL ψL : ℕ → ℝ → R2 → ℝ} (hL : Fields.LayersOf W P ε N1 k S θL ψL) :
    ∃ (Ls : ℕ → LayerCoeffs) (Minvs : ℕ → ℝ → Mat2) (ahs bhs : ℕ → ℝ → ℝ)
      (Scs : ℕ → CascadeClasses.Scales) (Ys : ℕ → ℕ → LevelPair),
      ∀ j : ℕ, 1 ≤ j →
        CascadeFactsClosedLayerWit W P N1 k S θL ψL j (Ls j) (Minvs j) (ahs j) (bhs j)
          (Scs j) (Ys j) := by
  classical
  have hex : ∀ j : ℕ, 1 ≤ j →
      ∃ w : LayerCoeffs × (ℝ → Mat2) × (ℝ → ℝ) × (ℝ → ℝ) × CascadeClasses.Scales × (ℕ → LevelPair),
        CascadeFactsClosedLayerWit W P N1 k S θL ψL j w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1
          w.2.2.2.2.2 := by
    intro j hj
    obtain ⟨L, Minv, ah, bh, Sc, Y, h1, h2, h3, h4, h5, h6⟩ := hL.2.2 j hj
    exact ⟨(L, Minv, ah, bh, Sc, Y), h1, h2, h3, h4, h5, h6⟩
  have hex' : ∀ j : ℕ,
      ∃ w : LayerCoeffs × (ℝ → Mat2) × (ℝ → ℝ) × (ℝ → ℝ) × CascadeClasses.Scales × (ℕ → LevelPair),
        1 ≤ j → CascadeFactsClosedLayerWit W P N1 k S θL ψL j w.1 w.2.1 w.2.2.1 w.2.2.2.1
          w.2.2.2.2.1 w.2.2.2.2.2 := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨w, hw⟩ := hex j hj
      exact ⟨w, fun _ ↦ hw⟩
    · obtain ⟨w, -⟩ := hex 1 le_rfl
      exact ⟨w, fun h ↦ absurd h hj⟩
  choose w hw using hex'
  exact ⟨fun j ↦ (w j).1, fun j ↦ (w j).2.1, fun j ↦ (w j).2.2.1, fun j ↦ (w j).2.2.2.1,
    fun j ↦ (w j).2.2.2.2.1, fun j ↦ (w j).2.2.2.2.2, fun j hj ↦ hw j hj⟩

/-- With these witnesses, the temperature below layer `m` is the base temperature plus the layer
temperatures `layerTheta` of `1 ≤ j < m`. -/
private theorem thetaBelow_eq {W : StageWindows} {P : DesignParams}
    {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {θL ψL : ℕ → ℝ → R2 → ℝ} {Ls : ℕ → LayerCoeffs} {Minvs : ℕ → ℝ → Mat2}
    {ahs bhs : ℕ → ℝ → ℝ} {Scs : ℕ → CascadeClasses.Scales} {Ys : ℕ → ℕ → LevelPair}
    (hw : ∀ j : ℕ, 1 ≤ j → CascadeFactsClosedLayerWit W P N1 k S θL ψL j (Ls j) (Minvs j) (ahs j)
      (bhs j) (Scs j) (Ys j))
    (m : ℕ) :
    Fields.thetaBelow P S θL m =
      fun t x ↦ Fields.baseTheta P S t x + ∑ j ∈ Finset.Ico 1 m,
        layerTheta P N1 k S j (Ys j) t x := by
  funext t x
  unfold Fields.thetaBelow Fields.layerBelow
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  rw [(hw j hj.1).2.2.2.2.1]

/-- With these witnesses, the stream function below layer `m` is the base plus the layer stream
functions of `1 ≤ j < m`. -/
private theorem PsiBelow_eq {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {θL ψL : ℕ → ℝ → R2 → ℝ} {Ls : ℕ → LayerCoeffs} {Minvs : ℕ → ℝ → Mat2}
    {ahs bhs : ℕ → ℝ → ℝ} {Scs : ℕ → CascadeClasses.Scales} {Ys : ℕ → ℕ → LevelPair}
    (hw : ∀ j : ℕ, 1 ≤ j → CascadeFactsClosedLayerWit W P N1 k S θL ψL j (Ls j) (Minvs j) (ahs j)
      (bhs j) (Scs j) (Ys j))
    (m : ℕ) :
    Fields.PsiBelow P S ψL m =
      fun t x ↦ Fields.basePsi P S t x + ∑ j ∈ Finset.Ico 1 m,
        layerPsi P N1 k S j (Ls j) (Ys j) t x := by
  funext t x
  unfold Fields.PsiBelow Fields.layerBelow
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  rw [(hw j hj.1).2.2.2.2.2]

/-- From the induction hypothesis, every layer `j < m` has the regularity of part (i) and the
exactness of part (ii) of the cascade lemma. -/
private theorem lower_reg_ii {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {θL ψL : ℕ → ℝ → R2 → ℝ} {Ls : ℕ → LayerCoeffs} {Minvs : ℕ → ℝ → Mat2}
    {ahs bhs : ℕ → ℝ → ℝ} {Scs : ℕ → CascadeClasses.Scales} {Ys : ℕ → ℕ → LevelPair}
    (hw : ∀ j : ℕ, 1 ≤ j → CascadeFactsClosedLayerWit W P N1 k S θL ψL j (Ls j) (Minvs j) (ahs j)
      (bhs j) (Scs j) (Ys j))
    {m : ℕ}
    (IH : ∀ j : ℕ, 1 ≤ j → j < m → ∀ (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
      (Sc : CascadeClasses.Scales) (Y : ℕ → LevelPair),
      CascadeFacts W P N1 k S j (Fields.thetaBelow P S θL j) (Fields.PsiBelow P S ψL j) L
        Minv ah bh Sc Y) :
    ∀ j : ℕ, 1 ≤ j → j < m →
      cascadeLemma_i_reg P N1 k S j (Ls j) (Ys j) ∧ CascadeLemmaIi P N1 k S j (Ls j) (Ys j) := by
  intro j hj hjm
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hw j hj
  have h := IH j hj hjm (Ls j) (Minvs j) (ahs j) (bhs j) (Scs j) (Ys j) h1 h2 h3 h4
  exact ⟨h.1.1, h.2.1⟩

/-- Under the facts of Lemma S, earlier layers are planted earlier and `t_in(m) ≥ 1`. -/
private theorem times {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    (∀ j : ℕ, 1 ≤ j → j < m → S.tIn j ≤ S.tIn m) ∧ 1 ≤ S.tIn m := by
  have hstep : ∀ n : ℕ, 1 ≤ n → S.tIn n < S.tIn (n + 1) := by
    intro n hn
    obtain ⟨h1, h2, h3, h4, -⟩ := hS.times_chain hn
    linarith
  have hmono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → S.tIn i ≤ S.tIn j := by
    intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ n hin ih => exact ih.trans (le_of_lt (hstep n (hi.trans hin)))
  exact ⟨fun j hj hjm ↦ hmono j m hj hjm.le, hS.tIn_one.symm.le.trans (hmono 1 m le_rfl hm)⟩

/-- Under the facts of Lemma S with `ε < 1`, the covectors of the earlier layers are nonzero and in
polar form `ζ_j = |ζ_j| ê_j` during the window of layer `m`. -/
private theorem polar {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hε : ε < 1) {m : ℕ} (hm : 1 ≤ m) :
    ∀ j : ℕ, 1 ≤ j → j < m → ∀ t ∈ S.Iwin m,
      0 < ‖S.zeta j t‖ ∧ S.zeta j t = ‖S.zeta j t‖ • S.ehat j t := by
  intro j hj hjm t ht
  have htj : t ∈ S.Iwin j := ⟨((times hS hm).1 j hj hjm).trans ht.1, ht.2⟩
  have hj0 : j ≠ 0 := by omega
  refine ⟨by have := (hS.zeta_window_eps hj htj).1; linarith, ?_⟩
  unfold SkeletonReadout.ehat
  rw [ite_eq_right hj0]
  exact (hS.zeta_polar hj htj).1

/-- Hypothesis H6 for layer `m` in the assembly: the background made of the base and the layers
below `m` is affine on the core of layer `m`, given the base on the core and the induction
hypothesis. -/
private theorem H6_affine {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S)
    (hε : ε < 1) {θL ψL : ℕ → ℝ → R2 → ℝ} (hL : Fields.LayersOf W P ε N1 k S θL ψL) {m : ℕ}
    (hm : 1 ≤ m) {K : ℝ} (hnest : CascadeHypH6Nesting P N1 S m K)
    (hbase : ∀ t ∈ S.Iwin m, ∃ O : Set R2, IsOpen O ∧
      Metric.closedBall (0 : R2) (K * ell P N1 m) ⊆ O ∧
      ContDiffOn ℝ 3 (Fields.basePsi P S t) O ∧ DifferentiableOn ℝ (Fields.baseTheta P S t) O ∧
      ∀ x ∈ Metric.closedBall (0 : R2) (K * ell P N1 m),
        Fields.baseTheta P S t x = -(P.A0 * inner ℝ (S.ehat 0 t) x) ∧
          perpGrad (Fields.basePsi P S t) x = (S.psidot t • Mat2.rotGen) x ∧
            Laplacian.laplacian (Fields.basePsi P S t) x = 2 * S.psidot t)
    (IH : ∀ j : ℕ, 1 ≤ j → j < m → ∀ (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
      (Sc : CascadeClasses.Scales) (Y : ℕ → LevelPair),
      CascadeFacts W P N1 k S j (Fields.thetaBelow P S θL j) (Fields.PsiBelow P S ψL j) L
        Minv ah bh Sc Y) :
    CascadeHypH6Affine P N1 k S m K (Fields.thetaBelow P S θL m) (Fields.PsiBelow P S ψL m) := by
  obtain ⟨Ls, Minvs, ahs, bhs, Scs, Ys, hw⟩ := lower_witnesses hL
  rw [thetaBelow_eq hw m, PsiBelow_eq hw m]
  exact CascadeHypH6AffineOfBelowClosed.proof P N1 k S m K (Fields.baseTheta P S)
    (Fields.basePsi P S) Ls Ys hnest hbase
    (lower_reg_ii hw IH) (polar hS hε hm)
      (times hS hm).1 (times hS hm).2

/-- The cascade lemma at stage `m` (`CascadeLemmaWith`), its hypotheses and the smallness of the
level gain give `CascadeFacts` at stage `m`. -/
private theorem cascadeFacts_of_with {W : StageWindows} {Lc : CascadeLetters}
    {A : TimeRegularity.Letters}
    {Cb Cprime cj CRc : ℕ → ℝ} {LC : LevelTableCoeffs} {rfrak : ℕ → ℝ} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (hwith : CascadeLemmaWith W Lc A Cb Cprime cj CRc LC rfrak P B ε N1 k S)
    {m : ℕ} (hm : 1 ≤ m) {K : ℝ} {Θb Ψb : ℝ → R2 → ℝ}
    (hhyp : CascadeHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K
      (masterK Lc.cK CRc (Cbar Cb) rfrak LC) Θb Ψb)
    (hsmall : 7 * masterK Lc.cK CRc (Cbar Cb) rfrak LC 0 * levelGain P N1 m ≤ P.s0 / 2)
    (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ) (Sc : Scales) (Y : ℕ → LevelPair) :
    CascadeFacts W P N1 k S m Θb Ψb L Minv ah bh Sc Y :=
  fun hSc hpins hYstar hLS ↦
    hwith m hm K Θb Ψb L Minv ah bh Sc Y ⟨hhyp, hsmall, hSc, hpins, hYstar, hLS⟩

/-- The induction scheme: if the base hypotheses hold at every stage and H6 follows from the facts
of the earlier layers, then `CascadeFacts` holds at every stage `m ≥ 1`. -/
private theorem cascade_induction_core {W : StageWindows} {Lc : CascadeLetters}
    {A : TimeRegularity.Letters}
    {Cb Cprime cj CRc : ℕ → ℝ} {LC : LevelTableCoeffs} {rfrak : ℕ → ℝ} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (hwith : CascadeLemmaWith W Lc A Cb Cprime cj CRc LC rfrak P B ε N1 k S)
    (Kf : ℕ → ℝ)
    (hbase : ∀ m : ℕ, 1 ≤ m →
      CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc (Kf m)
          (masterK Lc.cK CRc (Cbar Cb) rfrak LC) ∧
        7 * masterK Lc.cK CRc (Cbar Cb) rfrak LC 0 * levelGain P N1 m ≤ P.s0 / 2)
    {θL ψL : ℕ → ℝ → R2 → ℝ}
    (hstep : ∀ m : ℕ, 1 ≤ m →
      (∀ j : ℕ, 1 ≤ j → j < m → ∀ (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
          (Sc : Scales) (Y : ℕ → LevelPair),
          CascadeFacts W P N1 k S j (Fields.thetaBelow P S θL j) (Fields.PsiBelow P S ψL j)
            L Minv ah bh Sc Y) →
      CascadeHypH6 W Lc P B ε N1 k S m (Kf m) (Fields.thetaBelow P S θL m)
        (Fields.PsiBelow P S ψL m)) :
    ∀ m : ℕ, 1 ≤ m → ∀ (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ) (Sc : Scales)
      (Y : ℕ → LevelPair),
      CascadeFacts W P N1 k S m (Fields.thetaBelow P S θL m) (Fields.PsiBelow P S ψL m)
        L Minv ah bh Sc Y := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm L Minv ah bh Sc Y
    have hH6 := hstep m hm (fun j hj hjm ↦ ih j hjm hj)
    obtain ⟨hb, hsmall⟩ := hbase m hm
    exact cascadeFacts_of_with hwith hm ⟨hb, hH6⟩ hsmall L Minv ah bh Sc Y

/-- The induction run on the assembly: under the standing hypotheses, Proposition 6.1 and the
cascade lemma, every layer of `LayersOf` has `CascadeFacts` on its background. -/
private theorem cascade_induction {W : StageWindows} {A : TimeRegularity.Letters} {C : ℕ → ℝ}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (h : StdHyp W A C P B ε N1 k S)
    {Lc : CascadeLetters} {Cprime cj : ℕ → ℝ} {LC : LevelTableCoeffs} {rfrak : ℕ → ℝ}
    (h61 : DeliveredHyps W Lc C P B ε N1 k S Cprime cj (masterK Lc.cK (CRcOf P) (Cbar C) rfrak LC))
    (hcw : CascadeLemmaWith W Lc A C Cprime cj (CRcOf P) LC rfrak P B ε N1 k S)
    (hlarge : Largeness W P ε N1 (masterK Lc.cK (CRcOf P) (Cbar C) rfrak LC))
    {θL ψL : ℕ → ℝ → R2 → ℝ} (hL : Fields.LayersOf W P ε N1 k S θL ψL) :
    ∀ m : ℕ, 1 ≤ m → ∀ (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ) (Sc : Scales)
      (Y : ℕ → LevelPair),
      CascadeFacts W P N1 k S m (Fields.thetaBelow P S θL m) (Fields.PsiBelow P S ψL m)
        L Minv ah bh Sc Y := by
  have hS : ReadoutFacts W P ε N1 k S := h.budg.skel.facts
  have hP : P.Admissible := h.budg.skel.admissible
  have hε1 : ε < 1 :=
    lt_of_le_of_lt (le_trans h.budg.skel.eps_le (le_trans (min_le_left _ _) (min_le_left _ _)))
      (by norm_num)
  refine cascade_induction_core hcw (fun m ↦ frameBound W P N1 k S m)
    (fun m hm ↦ ⟨(Fields.LayersOfInhabitedClosed.lic_stage_base h61 hlarge hm).2.1,
      (Fields.LayersOfInhabitedClosed.lic_stage_base h61 hlarge hm).2.2.2⟩)
    (fun m hm IH ↦ ?_)
  have hnest := (Fields.LayersOfInhabitedClosed.lic_stage_base h61 hlarge hm).2.2.1
  exact ⟨hnest, H6_affine hS hε1 hL hm hnest
      (base_affine hP (times hS hm).2 hnest) IH⟩

end CascadeFactsClosed

/-- For every readout in full standing and layer fields in `LayersOf`, every layer `m ≥ 1` has
`Cascade.CascadeFacts` on the background made of the base and the layers below it. -/
theorem CascadeFactsClosed.proof : CascadeFactsClosed := by
  intro W A C P B ε N1 k S h θL ψL hL m hm L Minv ah bh Sc Y
  obtain ⟨Lc, Cprime, cj, LC, rfrak, h61, hcw, hlarge, -⟩ := h.cascadeTier
  exact Assembly.CascadeFactsClosed.cascade_induction h.toStdHyp h61 hcw hlarge hL
    m hm L Minv ah bh Sc Y

end AffineCore.Assembly
