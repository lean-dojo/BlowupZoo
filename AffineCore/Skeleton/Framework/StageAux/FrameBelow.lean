/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Mat2Mathlib
import AffineCore.Interface.Proofs.DeliveredFrameRelations
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import Mathlib.Analysis.Calculus.FDeriv.Extend

public import AffineCore.Skeleton.Framework.StageAux.FrameSlotTop
public import AffineCore.Skeleton.Leaves.FramesUpTo
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The frame hypotheses of Lemma 4.4 below the top

`FramesUpTo S P N1 k n T` asks the frame hypotheses `IsStrainFlow` of Lemma 4.4 (continuous strain
of trace zero and `M' = D M`) for every layer `j ≤ n` on `[tIn j, T]`. The two forms are
equivalent (`isStrainFlow_of_framesUpTo`, `framesUpTo_of_isStrainFlow`). Frame hypotheses glue
across a junction time (`frame_glue`, with the one-sided derivative lemmas before it) and hold on
one stage window (`slot_of`), and for leaf data in standing `FramesUpTo` extends from `tIn (j + 1)`
to `tB (j + 1)` (`framesUpTo_extend`).
-/

public section

noncomputable section

open Set Filter Topology
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace FrameBelow

open Protocol Protocol.StageSetup Leaves StageAnalysis

/-- `FramesUpTo` gives the frame hypotheses of Lemma 4.4 for each layer `1 ≤ j ≤ n`. -/
theorem isStrainFlow_of_framesUpTo {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {n : ℕ} {T : ℝ} (h : FramesUpTo S P N1 k n T) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    IsStrainFlow (S.tIn j) T (S.Dbelow P N1 k j) (S.M j) := by
  obtain ⟨hjT, hD, hM, hderiv, h0⟩ := h j hj hjn
  refine ⟨hjT, hD, fun t _ ↦ ?_, hM, hderiv, h0⟩
  rw [← Mat2.tr_eq_trace]
  exact Interface.DeliveredFrameRelationsStatement.s2_tr_Dbelow P N1 k S j t

/-- The frame hypotheses of Lemma 4.4 for each layer `1 ≤ j ≤ n` give `FramesUpTo`. -/
private theorem framesUpTo_of_isStrainFlow {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} {T : ℝ}
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → IsStrainFlow (S.tIn j) T (S.Dbelow P N1 k j) (S.M j)) :
    FramesUpTo S P N1 k n T := fun j hj hjn ↦
  let ⟨hjT, hD, _, hM, hderiv, h0⟩ := h j hj hjn
  ⟨hjT, hD, hM, hderiv, h0⟩

/-- A function differentiable on `(b, c)` with continuous derivative up to `b` has the right
derivative `g b` at `b`. -/
theorem hasDerivWithinAt_Ici_of_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {b c : ℝ} (hbc : b < c) (hf : ContinuousWithinAt f (Ioo b c) b)
    (hg : ContinuousWithinAt g (Ioo b c) b) (hd : ∀ t ∈ Ioo b c, HasDerivAt f (g t) t) :
    HasDerivWithinAt f (g b) (Ici b) b := by
  have diff : DifferentiableOn ℝ f (Ioo b c) :=
    fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt
  refine hasDerivWithinAt_Ici_of_tendsto_deriv diff hf (Ioo_mem_nhdsGT hbc) ?_
  have hg' : Tendsto g (𝓝[>] b) (𝓝 (g b)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hbc]; exact hg
  refine hg'.congr' ?_
  rw [← nhdsWithin_Ioo_eq_nhdsGT hbc]
  exact mem_of_superset self_mem_nhdsWithin fun y hy ↦ (hd y hy).deriv.symm

/-- A function differentiable on `(a, b)` with continuous derivative up to `b` has the left
derivative `g b` at `b`. -/
private theorem hasDerivWithinAt_Iic_of_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b : ℝ} (hab : a < b) (hf : ContinuousWithinAt f (Ioo a b) b)
    (hg : ContinuousWithinAt g (Ioo a b) b) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) :
    HasDerivWithinAt f (g b) (Iic b) b := by
  have diff : DifferentiableOn ℝ f (Ioo a b) :=
    fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt
  refine hasDerivWithinAt_Iic_of_tendsto_deriv diff hf (Ioo_mem_nhdsLT hab) ?_
  have hg' : Tendsto g (𝓝[<] b) (𝓝 (g b)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hab]; exact hg
  refine hg'.congr' ?_
  rw [← nhdsWithin_Ioo_eq_nhdsLT hab]
  exact mem_of_superset self_mem_nhdsWithin fun y hy ↦ (hd y hy).deriv.symm

/-- A function differentiable on both sides of `b`, with function and derivative continuous at `b`
from both sides, is differentiable at `b`. -/
private theorem hasDerivAt_junction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hfl : ContinuousWithinAt f (Ioo a b) b) (hfr : ContinuousWithinAt f (Ioo b c) b)
    (hgl : ContinuousWithinAt g (Ioo a b) b) (hgr : ContinuousWithinAt g (Ioo b c) b)
    (hdl : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) (hdr : ∀ t ∈ Ioo b c, HasDerivAt f (g t) t) :
    HasDerivAt f (g b) b := by
  have A := hasDerivWithinAt_Ici_of_Ioo hbc hfr hgr hdr
  have B := hasDerivWithinAt_Iic_of_Ioo hab hfl hgl hdl
  simpa using B.union A

/-- A function continuous on `[a, b]` and on `[b, c]` is continuous on `[a, c]`. -/
private theorem continuousOn_Icc_glue {E : Type*} [TopologicalSpace E] {f : ℝ → E} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (h1 : ContinuousOn f (Icc a b)) (h2 : ContinuousOn f (Icc b c)) :
    ContinuousOn f (Icc a c) := by
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  intro x _
  rw [continuousWithinAt_union]
  constructor
  · by_cases h : x ∈ Icc a b
    · exact h1 x h
    · refine continuousWithinAt_of_notMem_closure ?_
      rwa [closure_Icc]
  · by_cases h : x ∈ Icc b c
    · exact h2 x h
    · refine continuousWithinAt_of_notMem_closure ?_
      rwa [closure_Icc]

/-- The frame hypotheses of Lemma 4.4 on `[a, b]` extend to `[a, c]` when the strain is continuous
of trace zero and `M' = D M` on `(b, c)`. -/
private theorem frame_glue {D M : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))}
    {a b c : ℝ} (h1 : StageAnalysis.IsStrainFlow a b D M) (hbc : b ≤ c)
    (hD : ContinuousOn D (Icc b c))
    (htr : ∀ t ∈ Icc b c,
      LinearMap.trace ℝ _ (D t : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 0)
    (hM : ContinuousOn M (Icc b c)) (hderiv : ∀ t ∈ Ioo b c, HasDerivAt M ((D t).comp (M t)) t) :
    StageAnalysis.IsStrainFlow a c D M := by
  obtain ⟨hab, hD1, htr1, hM1, hder1, hinit⟩ := h1
  refine ⟨hab.trans hbc, continuousOn_Icc_glue hab hbc hD1 hD, fun t ht ↦ ?_,
    continuousOn_Icc_glue hab hbc hM1 hM, fun t ht ↦ ?_, hinit⟩
  · rcases le_or_gt t b with htb | htb
    · exact htr1 t ⟨ht.1, htb⟩
    · exact htr t ⟨htb.le, ht.2⟩
  · rcases lt_trichotomy t b with htb | rfl | htb
    · exact hder1 t ⟨ht.1, htb⟩
    · have hab' : a < t := ht.1
      have hbc' : t < c := ht.2
      have hg1 : ContinuousOn (fun s ↦ (D s).comp (M s)) (Icc a t) := hD1.clm_comp hM1
      have hg2 : ContinuousOn (fun s ↦ (D s).comp (M s)) (Icc t c) := hD.clm_comp hM
      exact hasDerivAt_junction hab' hbc'
        ((hM1 t ⟨hab, le_rfl⟩).mono Ioo_subset_Icc_self)
        ((hM t ⟨le_rfl, hbc⟩).mono Ioo_subset_Icc_self)
        ((hg1 t ⟨hab, le_rfl⟩).mono Ioo_subset_Icc_self)
        ((hg2 t ⟨le_rfl, hbc⟩).mono Ioo_subset_Icc_self) hder1 hderiv
    · exact hderiv t ⟨htb, ht.2⟩

/-- On the window of stage `n + 1`, the readout strain is continuous and the readout flow map of a
layer `jj` satisfies `M' = D M`, for the family at kick `l` agreeing with the readout. -/
private theorem slot_of (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {n : ℕ} (l : ℝ)
    (hη : Continuous P.eta)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    {jj : ℕ} (hjj : 1 ≤ jj) (hjn : jj ≤ n + 1)
    (hchart : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1))
      ((Protocol.readout W P N1 k).tB (n + 1)),
      ∀ i' : Fin (n + 1), i'.val + 1 < jj →
        0 < (Protocol.familyReadout W P N1 k (n + 1) l).zeta (i'.val + 1) t 1)
    (hMeq : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1))
      ((Protocol.readout W P N1 k).tB (n + 1)),
      (Protocol.familyReadout W P N1 k (n + 1) l).M jj t = (Protocol.readout W P N1 k).M jj t)
    (hOmegaEq : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1))
      ((Protocol.readout W P N1 k).tB (n + 1)),
      ∀ i : ℕ, 1 ≤ i → i < jj →
        (Protocol.familyReadout W P N1 k (n + 1) l).Omega i t =
          (Protocol.readout W P N1 k).Omega i t)
    (hehatEq : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1))
      ((Protocol.readout W P N1 k).tB (n + 1)),
      ∀ i : ℕ, 1 ≤ i → i < jj →
        (Protocol.familyReadout W P N1 k (n + 1) l).ehat i t = (Protocol.readout W P N1 k).ehat i t)
    (hpsidotEq : ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn (n + 1))
      ((Protocol.readout W P N1 k).tB (n + 1)),
      (Protocol.familyReadout W P N1 k (n + 1) l).psidot t = (Protocol.readout W P N1 k).psidot t)
    (hpsidot : ContinuousOn (Protocol.readout W P N1 k).psidot
      (Icc ((Protocol.readout W P N1 k).tIn (n + 1)) ((Protocol.readout W P N1 k).tB (n + 1)))) :
    ContinuousOn (fun t ↦ (Protocol.readout W P N1 k).Dbelow P N1 k jj t)
        (Icc ((Protocol.readout W P N1 k).tIn (n + 1)) ((Protocol.readout W P N1 k).tB (n + 1))) ∧
      ContinuousOn ((Protocol.readout W P N1 k).M jj)
        (Icc ((Protocol.readout W P N1 k).tIn (n + 1)) ((Protocol.readout W P N1 k).tB (n + 1))) ∧
      ∀ t ∈ Ioo ((Protocol.readout W P N1 k).tIn (n + 1)) ((Protocol.readout W P N1 k).tB (n + 1)),
        HasDerivAt ((Protocol.readout W P N1 k).M jj)
          (((Protocol.readout W P N1 k).Dbelow P N1 k jj t).comp
            ((Protocol.readout W P N1 k).M jj t)) t := by
  have htin : (Protocol.readout W P N1 k).tIn (n + 1) =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n :=
    Bridge.readout_tIn_succ W P N1 k n
  have htb : (Protocol.readout W P N1 k).tB (n + 1) =
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n :=
    Bridge.readout_tB_succ W P N1 k n
  set i : Fin (n + 1) := ⟨jj - 1, by omega⟩ with hi
  have hiv : i.val + 1 = jj := by simp [hi]; omega
  have hDeq :
      ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn (n + 1)) ((Protocol.readout W P N1 k).tB (n + 1)),
      (Protocol.familyReadout W P N1 k (n + 1) l).Dbelow P N1 k jj t =
        (Protocol.readout W P N1 k).Dbelow P N1 k jj t := by
    intro t ht
    have ht' : t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1))
        ((Protocol.readout W P N1 k).tB (n + 1)) :=
      ⟨ht.1, ht.2.le⟩
    unfold SkeletonReadout.Dbelow
    rw [hpsidotEq t ht]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi1, hij⟩ := Finset.mem_Ico.mp hi
    rw [CloseInstancesC.atLam_ramp_eq, hOmegaEq t ht' i hi1 hij, hehatEq t ht' i hi1 hij]
  refine ⟨?_, ?_, ?_⟩
  · have hramp : ∀ i : ℕ, 1 ≤ i → ContinuousOn ((Protocol.readout W P N1 k).ramp P N1 k i)
        (Icc ((Protocol.readout W P N1 k).tIn (n + 1))
          ((Protocol.readout W P N1 k).tB (n + 1))) := by
      intro i hi
      have hfun : (Protocol.readout W P N1 k).ramp P N1 k i = fun t ↦
          P.eta ((Protocol.readout W P N1 k).Gam P N1 k i *
            (t - (Protocol.readout W P N1 k).tIn i)) := by
        funext t
        simp [SkeletonReadout.ramp, Nat.pos_iff_ne_zero.mp hi]
      rw [hfun]
      exact (hη.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hOmega : ∀ i : ℕ, 1 ≤ i → i < jj → ContinuousOn ((Protocol.readout W P N1 k).Omega i)
        (Icc ((Protocol.readout W P N1 k).tIn (n + 1))
          ((Protocol.readout W P N1 k).tB (n + 1))) := by
      intro i hi hij
      have h := (ReadoutAlong.familyReadout_continuousOn_Omega W P N1 k _ hsol ⟨i - 1, by omega⟩).1
      rw [show (⟨i - 1, _⟩ : Fin (n + 1)).val + 1 = i from by simp; omega, ← htin, ← htb] at h
      exact h.congr fun t ht ↦ (hOmegaEq t ht i hi hij).symm
    have hehat : ∀ i : ℕ, 1 ≤ i → i < jj → ContinuousOn ((Protocol.readout W P N1 k).ehat i)
        (Icc ((Protocol.readout W P N1 k).tIn (n + 1))
          ((Protocol.readout W P N1 k).tB (n + 1))) := by
      intro i hi hij
      have hζ := (ReadoutAlong.familyReadout_continuousOn_zeta W P N1 k _ hsol ⟨i - 1, by omega⟩).1
      rw [show (⟨i - 1, _⟩ : Fin (n + 1)).val + 1 = i from by simp; omega, ← htin, ← htb] at hζ
      have hne :
          ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1))
          ((Protocol.readout W P N1 k).tB (n + 1)),
          ‖(Protocol.familyReadout W P N1 k (n + 1) l).zeta i t‖ ≠ 0 := by
        intro t ht h0
        have h2 := hchart t ht ⟨i - 1, by omega⟩ (by simp; omega)
        rw [show (⟨i - 1, _⟩ : Fin (n + 1)).val + 1 = i from by simp; omega] at h2
        rw [norm_eq_zero] at h0
        rw [h0] at h2
        simp at h2
      have hpolar :
          ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 1))
          ((Protocol.readout W P N1 k).tB (n + 1)),
          (Protocol.readout W P N1 k).ehat i t =
            ‖(Protocol.familyReadout W P N1 k (n + 1) l).zeta i t‖⁻¹ •
              (Protocol.familyReadout W P N1 k (n + 1) l).zeta i t := by
        intro t ht
        have h2 := hchart t ht ⟨i - 1, by omega⟩ (by simp; omega)
        rw [show (⟨i - 1, _⟩ : Fin (n + 1)).val + 1 = i from by simp; omega] at h2
        have hz := ReadoutAlong.familyReadout_zeta_chart W P N1 k (n + 1) l i t h2
        rw [← hehatEq t ht i hi hij]
        unfold SkeletonReadout.ehat
        rw [ite_eq_right (by omega)]
        symm
        calc _ = ‖(Protocol.familyReadout W P N1 k (n + 1) l).zeta i t‖⁻¹ •
              (‖(Protocol.familyReadout W P N1 k (n + 1) l).zeta i t‖ •
                Mat2.unitAt ((Protocol.familyReadout W P N1 k (n + 1) l).phi i t)) :=
              congrArg (fun w ↦ ‖(Protocol.familyReadout W P N1 k (n + 1) l).zeta i t‖⁻¹ • w) hz
          _ = _ := by rw [smul_smul, inv_mul_cancel₀ (hne t ht), one_smul]
      refine ContinuousOn.congr ?_ hpolar
      exact (hζ.norm.inv₀ hne).smul hζ
    have houter : Continuous fun u : R2 ↦ Mat2.outer (Mat2.perp u) u :=
      Mat2.contDiff_outer.continuous.comp (Mat2.contDiff_perp.continuous.prodMk continuous_id)
    unfold SkeletonReadout.Dbelow
    refine (hpsidot.smul continuousOn_const).add (continuousOn_finsetSum _ fun i hi ↦ ?_)
    obtain ⟨hi1, hij⟩ := Finset.mem_Ico.mp hi
    exact ((hramp i hi1).mul (hOmega i hi1 hij)).smul
      (houter.continuousOn.comp (hehat i hi1 hij) (mapsTo_univ _ _))
  · have h := (ReadoutAlong.familyReadout_continuousOn_zeta W P N1 k _ hsol i).2.1
    rw [hiv, ← htin, ← htb] at h
    exact h.congr fun t ht ↦ (hMeq t ht).symm
  · intro t ht
    have ht' : t ∈ Ioo (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n) := by grind
    have h := ReadoutAlong.familyReadout_hasDerivAt_M W P N1 k _ hsol i ht'
      (fun i' hi' ↦ hchart t ⟨ht.1.le, ht.2.le⟩ i' (by rw [hiv] at hi'; omega))
    rw [hiv] at h
    rw [hDeq t ⟨ht.1.le, ht.2⟩, hMeq t ⟨ht.1.le, ht.2.le⟩] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (hMeq s ⟨hs.1.le, hs.2.le⟩).symm

/-- For leaf data in standing with the stage conclusions, `FramesUpTo` up to `tIn (j + 1)` extends
to `tB (j + 1)` with the new layer included. -/
theorem framesUpTo_extend (d : LeafData) (hst : GenStanding d) {R : LeafData → StageBoxLists}
    (hC : Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th
      (Protocol.Readout.stageSetup d.pd d.j)
      ((R d).runData d.pd d.j))
    (sel : CloseInstancesC.SelectedAt d (d.j + 1))
    (hroot : Root d.W d.L d.P d.epsS d.N1 d.k (d.j + 1))
    (hpsidot : ContinuousOn (Protocol.readout d.W d.P d.N1 d.k).psidot
      (Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))
        ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1))))
    (h : FramesUpTo (Protocol.readout d.W d.P d.N1 d.k) d.P d.N1 d.k d.j
      ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))) :
    FramesUpTo (Protocol.readout d.W d.P d.N1 d.k) d.P d.N1 d.k (d.j + 1)
      ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1)) := by
  obtain ⟨ht1, ht2, ht3⟩ := sel.times
  have hwin : (Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1) ≤
      (Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1) :=
    (ht1.trans (ht2.trans ht3)).le
  refine framesUpTo_of_isStrainFlow fun j hj hjm ↦ ?_
  rcases Nat.lt_or_ge j (d.j + 1) with hlt | hge
  · have hold := isStrainFlow_of_framesUpTo h hj (by omega)
    obtain ⟨hD, hM, hderiv⟩ := FrameSlotTop.slot_at d hst hC sel hroot hpsidot hj hjm
    exact frame_glue hold hwin hD (fun t _ ↦ by
      rw [← Mat2.tr_eq_trace]
      exact Interface.DeliveredFrameRelationsStatement.s2_tr_Dbelow d.P d.N1 d.k _ j t) hM hderiv
  · obtain rfl : j = d.j + 1 := le_antisymm hjm hge
    exact FrameSlotTop.frameSlot_top d hst hC sel hroot hpsidot

/-- `FramesUpTo` for the first layer up to `tB 1`, given that its flow map starts at the
identity. -/
theorem framesUpTo_one_tB (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (l : ℝ)
    (hη : Continuous P.eta)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (hMeq : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tB 1),
      (Protocol.familyReadout W P N1 k 1 l).M 1 t = (Protocol.readout W P N1 k).M 1 t)
    (hpsidotEq : ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tB 1),
      (Protocol.familyReadout W P N1 k 1 l).psidot t = (Protocol.readout W P N1 k).psidot t)
    (hpsidot : ContinuousOn (Protocol.readout W P N1 k).psidot
      (Icc ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tB 1)))
    (hwin : (Protocol.readout W P N1 k).tIn 1 ≤ (Protocol.readout W P N1 k).tB 1)
    (h1 : (Protocol.readout W P N1 k).M 1 ((Protocol.readout W P N1 k).tIn 1) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :
    Leaves.FramesUpTo (Protocol.readout W P N1 k) P N1 k 1 ((Protocol.readout W P N1 k).tB 1) := by
  intro j hj hj1
  obtain rfl : j = 1 := le_antisymm hj1 hj
  obtain ⟨hD, hM, hderiv⟩ := slot_of W P N1 k (n := 0) l hη hsol (jj := 1) le_rfl le_rfl
    (fun _ _ i' hi' ↦ absurd hi' (by omega)) hMeq (fun _ _ i _ hij ↦ absurd hij (by omega))
    (fun _ _ i _ hij ↦ absurd hij (by omega)) hpsidotEq hpsidot
  exact ⟨hwin, hD, hM, hderiv, h1⟩

end FrameBelow
end StageAux
end Skeleton
end AffineCore
