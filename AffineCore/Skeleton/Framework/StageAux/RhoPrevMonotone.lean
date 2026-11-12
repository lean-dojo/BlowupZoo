/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.OldStrainState
import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import AffineCore.Skeleton.Framework.StageAux.SteerCharts
public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.StageAux.RecoverPsiGlue
import BoussinesqBlowup.ReducedSystem.Prufer
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Tactic.Basify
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
import Mathlib.Topology.Sheaves.Init

/-!
# The covector of the layer below the newest only grows

Along a solution of a stage field, if every older vorticity is nonnegative and every angle from an
older layer to the layer below the newest lies in `[0, π/2]`, then `rho` of that layer is
nondecreasing (`rpm_rho_monotoneOn`). `RpmFacts` collects the pointwise hypotheses, and the
`rpm_facts_of_*` lemmas derive them from the recovered growth, blend or steer boxes. In standing the
tilt budget that keeps the angles below `π/2` holds (`rpm_tiltBudget_of_standing`).
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.RhoPrevMonotone

open AffineCore.Protocol AffineCore.Protocol.StageSetup

/-- Along a solution with upward covectors, nonnegative older vorticities and angles in `[0, π/2]`,
`rho` of layer `i` is nondecreasing. -/
private theorem rpm_rho_monotoneOn {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hz : ∀ s ∈ Icc a b, Readings.zeta P (x s) i ≠ 0)
    (hch : ∀ s ∈ Ioo a b, ∀ k : Fin m, k ≤ i → 0 < Readings.zeta P (x s) k 1)
    (hw : ∀ s ∈ Ioo a b, ∀ k : Fin m, k < i → 0 ≤ Readings.ramp eta P s k)
    (hΩ : ∀ s ∈ Ioo a b, ∀ k : Fin m, k < i → 0 ≤ (x s).Omega k)
    (hθ : ∀ s ∈ Ioo a b, ∀ k : Fin m, k < i →
      0 ≤ OldStrainState.thetaIdx P (x s) k i ∧ OldStrainState.thetaIdx P (x s) k i ≤ Real.pi / 2) :
    MonotoneOn (fun s ↦ Readings.rho P (x s) i) (Icc a b) :=
  BoussinesqBlowup.ReducedSystem.monotoneOn_of_hasDerivAt_nonneg (Along.continuousOn_rho hx i hz)
    (fun t ht ↦ Along.hasDerivAt_rho_ehat hx ht i (hz t (Ioo_subset_Icc_self ht)))
    (fun t ht ↦ OldStrainState.rhoSum_nonneg eta P t (x t) i (hch t ht i le_rfl)
      (fun k hk ↦ hch t ht k hk.le) (hw t ht) (hΩ t ht) (hθ t ht))

/-- Under the same hypotheses, `rho` of layer `i` never falls below its initial value. -/
theorem rpm_rho_sub_nonneg {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hz : ∀ s ∈ Icc a b, Readings.zeta P (x s) i ≠ 0)
    (hch : ∀ s ∈ Ioo a b, ∀ k : Fin m, k ≤ i → 0 < Readings.zeta P (x s) k 1)
    (hw : ∀ s ∈ Ioo a b, ∀ k : Fin m, k < i → 0 ≤ Readings.ramp eta P s k)
    (hΩ : ∀ s ∈ Ioo a b, ∀ k : Fin m, k < i → 0 ≤ (x s).Omega k)
    (hθ : ∀ s ∈ Ioo a b, ∀ k : Fin m, k < i →
      0 ≤ OldStrainState.thetaIdx P (x s) k i ∧ OldStrainState.thetaIdx P (x s) k i ≤ Real.pi / 2) :
    ∀ t ∈ Icc a b, 0 ≤ Readings.rho P (x t) i - Readings.rho P (x a) i := fun _ ht ↦
  sub_nonneg.2 (rpm_rho_monotoneOn hx i hz hch hw hΩ hθ ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

/-- Pointwise hypotheses of the monotonicity: upward covectors up to the layer below the newest,
nonnegative older vorticities, and angles to that layer in `[0, π/2]`. -/
structure RpmFacts {n : ℕ} (P : Planting (n + 1)) (y : StageState (n + 1)) : Prop where
  /-- The covectors up to the layer below the newest point upward. -/
  chart : ∀ k : Fin (n + 1), k ≤ BoxesGeneric.prevIdx n → 0 < Readings.zeta P y k 1
  /-- The older vorticities are nonnegative. -/
  omega : ∀ k : Fin (n + 1), k < BoxesGeneric.prevIdx n → 0 ≤ y.Omega k
  /-- The angles from the older layers to the layer below the newest lie in `[0, π/2]`. -/
  theta : ∀ k : Fin (n + 1), k < BoxesGeneric.prevIdx n →
    0 ≤ OldStrainState.thetaIdx P y k (BoxesGeneric.prevIdx n) ∧
      OldStrainState.thetaIdx P y k (BoxesGeneric.prevIdx n) ≤ Real.pi / 2

/-- Relative tilts in nonnegative bands whose sums stay below `π/2` give angles in `[0, π/2]`. -/
private theorem rpm_theta_of_relTilt {n : ℕ} (P : Planting (n + 1)) (y : StageState (n + 1))
    {lo hi : Fin (n + 1) → ℝ} (hlo : ∀ l, 0 ≤ lo l)
    (hwin : ∀ l : Fin (n + 1), 0 < l.val → l ≤ BoxesGeneric.prevIdx n →
      lo l ≤ BoxesGrowth.relTilt P y l ∧ BoxesGrowth.relTilt P y l ≤ hi l)
    (hbud : ∀ k : Fin (n + 1), k < BoxesGeneric.prevIdx n →
      (∑ l : Fin (n + 1), if k < l ∧ l ≤ BoxesGeneric.prevIdx n then hi l else 0) ≤ Real.pi / 2)
    (k : Fin (n + 1)) (hk : k < BoxesGeneric.prevIdx n) :
    0 ≤ OldStrainState.thetaIdx P y k (BoxesGeneric.prevIdx n) ∧
      OldStrainState.thetaIdx P y k (BoxesGeneric.prevIdx n) ≤ Real.pi / 2 := by
  have h := OldStrainState.thetaIdx_window P y k (BoxesGeneric.prevIdx n) hk.le (lo := lo)
    (hi := hi)
    (fun l hkl hlp ↦ hwin l (lt_of_le_of_lt (Nat.zero_le _) hkl) hlp)
  have h0 : 0 ≤ ∑ l : Fin (n + 1), if k < l ∧ l ≤ BoxesGeneric.prevIdx n then lo l else 0 :=
    Finset.sum_nonneg fun l _ ↦ by split_ifs; exacts [hlo l, le_rfl]
  exact ⟨h0.trans h.1, h.2.trans (hbud k hk)⟩

/-- A state in the recovered growth boxes with the tilt budget satisfies `RpmFacts`. -/
theorem rpm_facts_of_growthRecovered {n : ℕ} {c : BoxesGrowth.Consts} {P : Planting (n + 1)}
    {F : BoxesGrowth.Frozen n} {y : StageState (n + 1)}
    (h : (BoxesGrowth.growthBoxes c P F).InRecovered y)
    (hOm : 0 ≤ c.OmOldLoR) (hsig : ∀ i : Fin (n + 1), i.val + 2 ≤ n → 0 ≤ F.sig i)
    (hvlo : 0 ≤ c.vthOldLoR) (hs : ∀ i, 0 ≤ F.s i)
    (htilt : ∀ k : Fin (n + 1), k < BoxesGeneric.prevIdx n →
      (∑ l : Fin (n + 1), if k < l ∧ l ≤ BoxesGeneric.prevIdx n then c.vthOldHiR * F.s l else 0)
        ≤ Real.pi / 2) :
    RpmFacts P y := by
  obtain ⟨hC, -, -, -, -, -, -, -, -, -, hold, hvth⟩ := (BoxesGrowth.inRecovered_iff c P F y).1 h
  refine ⟨fun k _ ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · obtain ⟨hdet, -, -, -, hz2, -, -⟩ := hC.2 k
    have hz : Readings.zeta P y k = BoxesGrowth.adjT (y.M k) (P.p k) := by
      unfold Readings.zeta; rw [BoxesGrowth.cotrans_eq_adjT hdet]
    rw [hz]; exact (by norm_num : (0 : ℝ) < 1 / 8).trans_le hz2.1
  · have hk' : k.val + 2 ≤ n := by
      have := hk; simp [Fin.lt_def, BoxesGeneric.prevIdx] at this; omega
    exact (mul_nonneg hOm (hsig k hk')).trans (hold k hk').1.1
  · refine rpm_theta_of_relTilt P y (lo := fun l ↦ c.vthOldLoR * F.s l)
      (hi := fun l ↦ c.vthOldHiR * F.s l) (fun l ↦ mul_nonneg hvlo (hs l)) (fun l _ hlp ↦ ?_)
      htilt
    have hl : l.val + 1 ≤ n := by
      have := hlp; simp [Fin.le_def, BoxesGeneric.prevIdx] at this; omega
    exact hvth l hl

/-- A state in the recovered carried bands with the tilt budget satisfies `RpmFacts`. -/
private theorem rpm_facts_of_carriedRecovered {j : ℕ} {cr : BoxesGeneric.CarriedConsts}
    {cc : BoxesGeneric.ConfineConsts} {pd : ProtocolData} {L : List (Boxes.BoxSpec j)}
    {y : StageState (j + 1)} (h : (Boxes.ofList L (BoxesGeneric.confine cc pd j)).InRecovered y)
    (hmemO : ∀ i : Fin (j - 1), BoxesGeneric.spec_OmegaOld cr pd j i ∈ L)
    (hmemV : ∀ i : Fin j, BoxesGeneric.specVarthetaAll cr pd j i ∈ L)
    (hOm : 0 ≤ cr.omOldLoR)
    (hsig : ∀ i : ℕ, i + 1 < j → 0 ≤ BoxesGeneric.sigAt pd i) (hvlo : 0 ≤ cr.vthOldLoR)
    (hs : ∀ i : ℕ, i ≤ j → 0 ≤ BoxesGeneric.tiltScaleAt pd i)
    (htilt : ∀ k : Fin (j + 1), k < BoxesGeneric.prevIdx j →
      (∑ l : Fin (j + 1), if k < l ∧ l ≤ BoxesGeneric.prevIdx j then
        cr.vthOldHiR * BoxesGeneric.tiltScaleAt pd l else 0) ≤ Real.pi / 2) :
    RpmFacts (BoxesGeneric.setupAt pd j).P y := by
  rw [Boxes.ofList_inRecovered] at h
  obtain ⟨hC, hb⟩ := h
  refine ⟨fun k _ ↦ (by norm_num : (0 : ℝ) < 1 / 8).trans_le (hC.2 k).2.2.2.2.2.2.1,
    fun k hk ↦ ?_, ?_⟩
  · have hk' : k.val < j - 1 := by
      have := hk; simp [Fin.lt_def, BoxesGeneric.prevIdx] at this; omega
    have hbk := hb _ (hmemO ⟨k.val, hk'⟩)
    simp only [BoxesGeneric.spec_OmegaOld] at hbk
    have hkk : (⟨(⟨k.val, hk'⟩ : Fin (j - 1)).val, by omega⟩ : Fin (j + 1)) = k := Fin.ext rfl
    rw [hkk] at hbk
    exact (mul_nonneg hOm (hsig k.val (by omega))).trans hbk.1
  · refine rpm_theta_of_relTilt _ y
      (lo := fun l ↦ cr.vthOldLoR * BoxesGeneric.tiltScaleAt pd l)
      (hi := fun l ↦ cr.vthOldHiR * BoxesGeneric.tiltScaleAt pd l)
      (fun l ↦ mul_nonneg hvlo (hs l.val (by omega))) (fun l hl0 hlp ↦ ?_) htilt
    have hlj : l.val < j := by
      have := hlp; simp [Fin.le_def, BoxesGeneric.prevIdx] at this; omega
    have hbl := hb _ (hmemV ⟨l.val, hlj⟩)
    have hcast : (⟨l.val, hlj⟩ : Fin j).castSucc = l := Fin.ext rfl
    simp only [BoxesGeneric.specVarthetaAll, hcast] at hbl
    rwa [← SteerCharts.relTilt_eq_varthetaIdx _ y l hl0] at hbl

/-- A state in the recovered blend boxes with the tilt budget satisfies `RpmFacts`. -/
theorem rpm_facts_of_blendRecovered {j : ℕ} {c : BoxesGeneric.BlendBoxConsts} {pd : ProtocolData}
    {y : StageState (j + 1)} (h : (BoxesGeneric.blendBoxes c pd j).InRecovered y)
    (hOm : 0 ≤ c.carried.omOldLoR)
    (hsig : ∀ i : ℕ, i + 1 < j → 0 ≤ BoxesGeneric.sigAt pd i) (hvlo : 0 ≤ c.carried.vthOldLoR)
    (hs : ∀ i : ℕ, i ≤ j → 0 ≤ BoxesGeneric.tiltScaleAt pd i)
    (htilt : ∀ k : Fin (j + 1), k < BoxesGeneric.prevIdx j →
      (∑ l : Fin (j + 1), if k < l ∧ l ≤ BoxesGeneric.prevIdx j then
        c.carried.vthOldHiR * BoxesGeneric.tiltScaleAt pd l else 0) ≤ Real.pi / 2) :
    RpmFacts (BoxesGeneric.setupAt pd j).P y :=
  rpm_facts_of_carriedRecovered h (BoxesGeneric.spec_OmegaOld_mem_blend c pd j)
    (BoxesGeneric.spec_varthetaAll_mem_blend c pd j) hOm hsig hvlo hs htilt

/-- A state in the recovered steer boxes with the tilt budget satisfies `RpmFacts`. -/
theorem rpm_facts_of_steerRecovered {j : ℕ} {c : BoxesGeneric.SteerBoxConsts} {pd : ProtocolData}
    {y : StageState (j + 1)} (h : (BoxesGeneric.steerBoxes c pd j).InRecovered y)
    (hOm : 0 ≤ c.carried.omOldLoR)
    (hsig : ∀ i : ℕ, i + 1 < j → 0 ≤ BoxesGeneric.sigAt pd i) (hvlo : 0 ≤ c.carried.vthOldLoR)
    (hs : ∀ i : ℕ, i ≤ j → 0 ≤ BoxesGeneric.tiltScaleAt pd i)
    (htilt : ∀ k : Fin (j + 1), k < BoxesGeneric.prevIdx j →
      (∑ l : Fin (j + 1), if k < l ∧ l ≤ BoxesGeneric.prevIdx j then
        c.carried.vthOldHiR * BoxesGeneric.tiltScaleAt pd l else 0) ≤ Real.pi / 2) :
    RpmFacts (BoxesGeneric.setupAt pd j).P y :=
  rpm_facts_of_carriedRecovered h (BoxesGeneric.spec_OmegaOld_mem_steer c pd j)
    (BoxesGeneric.spec_varthetaAll_mem_steer c pd j) hOm hsig hvlo hs htilt

/-- For a later stage, the blend boxes of the record are `blendBoxes`. -/
theorem rpm_recordOf_bBoxes_eq (d : Leaves.LeafData) (pd : ProtocolData) {n : ℕ}
    (hn : d.j = n + 1) :
    (Leaves.recordOf d).bBoxes pd d.j = BoxesGeneric.blendBoxes d.cB pd d.j := by
  rw [hn]; rfl

/-- For a later stage, the steer boxes of the record are `steerBoxes`. -/
theorem rpm_recordOf_sBoxes_eq (d : Leaves.LeafData) (pd : ProtocolData) {n : ℕ}
    (hn : d.j = n + 1) :
    (Leaves.recordOf d).sBoxes pd d.j = BoxesGeneric.steerBoxes d.cS pd d.j := by
  rw [hn]; rfl

/-- In standing, the vertical component floors are positive and the lower older vorticity and tilt
bands are nonnegative in all three phases. -/
theorem rpm_signs_of_standing (d : Leaves.LeafData) (hst : Leaves.GenStanding d) :
    0 < d.cG.box.z2C ∧ 0 < d.cB.conf.z2Lo ∧ 0 < d.cS.conf.z2Lo ∧
    0 ≤ d.cG.box.OmOldLoR ∧ 0 ≤ d.cB.carried.omOldLoR ∧ 0 ≤ d.cS.carried.omOldLoR ∧
    0 ≤ d.cG.box.vthOldLoR ∧ 0 ≤ d.cB.carried.vthOldLoR ∧ 0 ≤ d.cS.carried.vthOldLoR := by
  have hW := hst.hW
  have hz := hst.thNonneg.z2
  have h1 : 0 < d.cG.box.z2C := lt_of_le_of_lt hz hst.growthFacts.thZ2Lo_lt
  have h2 : 0 < d.cB.conf.z2Lo := lt_of_le_of_lt hz hst.boxFacts.insideB.z2
  have h3 : 0 < d.cS.conf.z2Lo := lt_of_le_of_lt hz hst.boxFacts.insideS.z2
  refine ⟨h1, h2, h3, ?_⟩
  rw [hst.hcGeq, hst.hcBeq, hst.hcSeq]
  simp only [BoxesGrowth.GrowthBoxConsts.ofLetters, BoxesGrowth.Consts.ofLetters,
    BoxesGeneric.BlendBoxConsts.ofLetters, BoxesGeneric.SteerBoxConsts.ofLetters,
    BoxesGeneric.CarriedConsts.ofLetters, BoxesGeneric.CarriedConsts.ofLettersSteer,
    BoxesGeneric.CarriedConsts.ofTols]
  exact ⟨hW.cW_pos.le, hW.cW_pos.le, hW.cW_pos.le, hW.cvth_pos.le, hW.cvth_pos.le, hW.cvth_pos.le⟩

/-- In standing, the recovered upper older tilt band is `Cvth` in all three phases. -/
theorem rpm_vthOldHiR_eq (d : Leaves.LeafData) (hst : Leaves.GenStanding d) :
    d.cG.box.vthOldHiR = d.W.Cvth ∧ d.cB.carried.vthOldHiR = d.W.Cvth ∧
      d.cS.carried.vthOldHiR = d.W.Cvth := by
  rw [hst.hcGeq, hst.hcBeq, hst.hcSeq]
  simp only [BoxesGrowth.GrowthBoxConsts.ofLetters, BoxesGrowth.Consts.ofLetters,
    BoxesGeneric.BlendBoxConsts.ofLetters, BoxesGeneric.SteerBoxConsts.ofLetters,
    BoxesGeneric.CarriedConsts.ofLetters, BoxesGeneric.CarriedConsts.ofLettersSteer,
    BoxesGeneric.CarriedConsts.ofTols, and_self]

/-- In standing, `Cvth` times the sum of the tilt scales between an older layer and the one below
the newest is at most `π/2`. -/
theorem rpm_tiltBudget_of_standing (d : Leaves.LeafData) (hst : Leaves.GenStanding d)
    (k : Fin (d.j + 1)) (hk : k < BoxesGeneric.prevIdx d.j) :
    (∑ l : Fin (d.j + 1), if k < l ∧ l ≤ BoxesGeneric.prevIdx d.j then
        d.W.Cvth * BoxesGeneric.tiltScaleAt d.pd l else 0) ≤ Real.pi / 2 := by
  have hsum := RecoverPsiGlue.tilt_sum_le d hst
  have hεh : d.epsS ≤ 1 / 2 := hst.hsmall.epss_le_half
  have hs8 : d.P.sStar ≤ 1 / 8 := hst.hPW.sStar_le
  have hεs : 0 < d.epsS := hst.hεs
  have hC : 1 < d.W.Cvth := hst.hW.Cvth_gt
  have hsc := hst.boxFacts.scales
  have h1 : (∑ l : Fin (d.j + 1), if k < l ∧ l ≤ BoxesGeneric.prevIdx d.j then
        d.W.Cvth * BoxesGeneric.tiltScaleAt d.pd l else 0) ≤
      ∑ l : Fin (d.j + 1), if (l : ℕ) ∈ Finset.Ico 1 d.j then
        d.W.Cvth * BoxesGeneric.tiltScaleAt d.pd l else 0 := by
    apply Finset.sum_le_sum
    intro l _
    split_ifs with ha hb hb
    · exact le_rfl
    · exfalso; apply hb
      have h1 : (k : ℕ) < l := ha.1
      have h2 : (l : ℕ) ≤ d.j - 1 := ha.2
      rw [Finset.mem_Ico]; omega
    · exact mul_nonneg (by linarith) (hsc.tilt l (by rw [Finset.mem_Ico] at hb; omega)).le
    · exact le_rfl
  have h2 : (∑ l : Fin (d.j + 1), if (l : ℕ) ∈ Finset.Ico 1 d.j then
        d.W.Cvth * BoxesGeneric.tiltScaleAt d.pd l else 0)
      = d.W.Cvth * ∑ i ∈ Finset.Ico 1 d.j, BoxesGeneric.tiltScaleAt d.pd i := by
    rw [Fin.sum_univ_eq_sum_range (f := fun i : ℕ ↦
        if i ∈ Finset.Ico 1 d.j then d.W.Cvth * BoxesGeneric.tiltScaleAt d.pd i else 0),
      Finset.sum_ite_mem, Finset.mul_sum]
    congr 1
    ext i; simp [Finset.mem_Ico]; omega
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h3 : d.W.Cvth * ∑ i ∈ Finset.Ico 1 d.j, BoxesGeneric.tiltScaleAt d.pd i ≤
      3 / 4 * (d.epsS * d.P.sStar) := by linarith
  have h4 : d.epsS * d.P.sStar ≤ 1 / 2 * (1 / 8) :=
    mul_le_mul hεh hs8 hst.hP.sStar_pos.le (by norm_num)
  linarith [h1, h2.le, h3, h4]

end AffineCore.Skeleton.StageAux.RhoPrevMonotone
