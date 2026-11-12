/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.StageStep.GrowthTailRing.SelectedMember

public import EulerBlowup.StageStep.StepRecordsR.KinRecords
public import EulerBlowup.StageStep.StepRecordsR.PhaseBox
import CAS.CEGA

/-!
# History, laws and denominator floors in the frame of the stage

The history of a partial run is admissible for the frame of the stage (`sfR_histOK_frame`), the
laws are Lipschitz (`sfR_lip`) and the clamps stay inactive (`sfR_clamp`). The denominator floor
`denEpsK_exists` and the rate margin `sigWK_margin_slit32_aux_main` give the constants `sfRcDen`
and `sfRcSig`. We also define `StepConstsUniformR` and prove that the frame of the stage is
admissible, with the slow rate and the insertion times along a partial run.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer
open EulerBlowup.Ring.Evolution

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ)

/-- A family of step constants indexed by the horizon `Te` is uniform: the radii, `γ`, `c` and `r₀`
do not depend on `Te`, the ball radius `r` lies in `(0, 1]`, and for `Te ≥ 0` the phase box has era
`Te` and is admissible. -/
@[expose] def StepConstsUniformR (k : ℕ) (ΓOf : ℝ → Evolution.StepConsts k) : Prop :=
  (∀ Te Te' : ℝ, (ΓOf Te).R = (ΓOf Te').R ∧ (ΓOf Te).γ = (ΓOf Te').γ ∧ (ΓOf Te).c = (ΓOf Te').c ∧
    (ΓOf Te).r₀ = (ΓOf Te').r₀) ∧
  ∀ Te : ℝ, 0 < (ΓOf Te).r ∧ (ΓOf Te).r ≤ 1 ∧ (0 ≤ Te → (ΓOf Te).box.Tera = Te ∧ (ΓOf Te).box.Valid)

/-- Floor `1` used for the rate denominator margin of the step facts. -/
@[expose] noncomputable def sfRSigFloor : ℝ := 1

/-- When the frame fields of the older layers are the tower's layers read at their nodes, the
background the frame builds for layer `n + 1` is the run background `runBgR`: same velocity, swirl,
vorticity and node velocity, with its point at node `n + 1`. -/
private theorem sfR_histOK_frame_s_pr_1_aux_bg {g : RingGeom} {κc : ℝ} {Pr : Profiles} (F : Frame g)
    (Kop : (R2 → ℝ) → R2 → R2)
    (ops : RingRecipeOps g Pr κc) (T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (t₀ : ℝ)
    (h : ℝ → E F) (υh : ℝ → ℝ)
    (n : ℕ) (hn' : n < F.k + 1) (hrb : F.rbase = b) (hGam : T'.GamBar = b.GamBar)
    (ht0 : 0 ≤ F.tIn 1) (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n)
    (hnode : ∀ (j : Fin (F.k + 2)), j.val ≤ n + 1 → ∀ s ∈ Icc 0 t₀, (h s).2.2.2.2.1 j =
      T'.node j.val (max s (F.tIn j.val)))
    (hvSt : ∀ s ∈ Icc 0 t₀, ∀ y, T'.vSt s y = vStAt F h υh s y ∧ T'.omSt s y = omStAt F h υh s y)
    (hfields : ∀ i, i < n + 1 → ∀ s ∈ Icc (F.tIn (n + 1)) t₀,
      ((fieldOf F Kop Pr κc ops h υh i).Gam s = fun x ↦ T'.pl.θL i s (x + T'.nodeRel i s)) ∧
      ((fieldOf F Kop Pr κc ops h υh i).om s = fun x ↦ T'.pl.omL i s (x + T'.nodeRel i s)) ∧
      ((fieldOf F Kop Pr κc ops h υh i).v s = fun x ↦ T'.pl.uL i s (x + T'.nodeRel i s))) :
    ∀ s ∈ Icc (F.tIn (n + 1)) t₀,
      (bg F Kop Pr κc ops h υh (n + 1)).U s = (runBgR Pr T' (n + 1) F.horizon).U s ∧
      (bg F Kop Pr κc ops h υh (n + 1)).Th s = (runBgR Pr T' (n + 1) F.horizon).Th s ∧
      (bg F Kop Pr κc ops h υh (n + 1)).Om s = (runBgR Pr T' (n + 1) F.horizon).Om s ∧
      (bg F Kop Pr κc ops h υh (n + 1)).xc s = T'.node (n + 1) s ∧
      (bg F Kop Pr κc ops h υh (n + 1)).xcdot s = (runBgR Pr T' (n + 1) F.horizon).xcdot s := by
  have hFN := history_fields_succ_aux F Kop Pr ops h υh n hn'
  obtain ⟨_, hTh, hU, hOm, hxcb, hxcd, _, _, _⟩ := hFN
  have hnodes : ∀ j, j ≤ n + 1 → ∀ s ∈ Icc (F.tIn (n + 1)) t₀, nodeN F h j s = T'.node j s := by
    intro j hj s hs
    have hs0 : 0 ≤ s := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs.1)
    have hj' : j < F.k + 2 := by omega
    unfold nodeN
    rw [dite_eq_left hj']
    unfold nodeOf
    rw [hnode ⟨j, hj'⟩ (by change j ≤ n + 1; omega) s ⟨hs0, hs.2⟩]
    change T'.node j (max s (F.tIn j)) = T'.node j s
    rw [max_eq_left ((hmono j (n + 1) hj).trans hs.1)]
  have hbg : ∀ s ∈ Icc (F.tIn (n + 1)) t₀,
      (bg F Kop Pr κc ops h υh (n + 1)).U s = (runBgR Pr T' (n + 1) F.horizon).U s ∧
      (bg F Kop Pr κc ops h υh (n + 1)).Th s = (runBgR Pr T' (n + 1) F.horizon).Th s ∧
      (bg F Kop Pr κc ops h υh (n + 1)).Om s = (runBgR Pr T' (n + 1) F.horizon).Om s ∧
      (bg F Kop Pr κc ops h υh (n + 1)).xc s = T'.node (n + 1) s ∧
      (bg F Kop Pr κc ops h υh (n + 1)).xcdot s = (runBgR Pr T' (n + 1) F.horizon).xcdot s := by
    intro s hs
    have hs0 : 0 ≤ s := ht0.trans ((hmono 1 (n + 1) (by omega)).trans hs.1)
    have hN := hnodes (n + 1) le_rfl s hs
    have hvS : ∀ y, vStAt F h υh s y = T'.vSt s y := fun y ↦ ((hvSt s ⟨hs0, hs.2⟩ y).1).symm
    have hoS : ∀ y, omStAt F h υh s y = T'.omSt s y := fun y ↦ ((hvSt s ⟨hs0, hs.2⟩ y).2).symm
    have hsumΓ : ∀ z : R2, ∑ i ∈ Finset.range (n + 1),
        (fieldOf F Kop Pr κc ops h υh i).Gam s (T'.node (n + 1) s + z - nodeN F h i s) =
        ∑ i ∈ Finset.range (n + 1), T'.pl.θL i s (z + T'.nodeRel (n + 1) s) := by
      intro z
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [(hfields i hi' s hs).1, hnodes i (by omega) s hs]
      change T'.pl.θL i s (T'.node (n + 1) s + z - T'.node i s + T'.nodeRel i s) = _
      congr 1
      unfold Tower.TowerData.nodeRel
      abel
    have hsumω : ∀ z : R2, ∑ i ∈ Finset.range (n + 1),
        (fieldOf F Kop Pr κc ops h υh i).om s (T'.node (n + 1) s + z - nodeN F h i s) =
        ∑ i ∈ Finset.range (n + 1), T'.pl.omL i s (z + T'.nodeRel (n + 1) s) := by
      intro z
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [(hfields i hi' s hs).2.1, hnodes i (by omega) s hs]
      change T'.pl.omL i s (T'.node (n + 1) s + z - T'.node i s + T'.nodeRel i s) = _
      congr 1
      unfold Tower.TowerData.nodeRel
      abel
    have hsumv : ∀ z : R2, ∑ i ∈ Finset.range (n + 1),
        (fieldOf F Kop Pr κc ops h υh i).v s (T'.node (n + 1) s + z - nodeN F h i s) =
        ∑ i ∈ Finset.range (n + 1), T'.pl.uL i s (z + T'.nodeRel (n + 1) s) := by
      intro z
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [(hfields i hi' s hs).2.2, hnodes i (by omega) s hs]
      change T'.pl.uL i s (T'.node (n + 1) s + z - T'.node i s + T'.nodeRel i s) = _
      congr 1
      unfold Tower.TowerData.nodeRel
      abel
    have hsumv0 : ∑ i ∈ Finset.range (n + 1),
        (fieldOf F Kop Pr κc ops h υh i).v s (T'.node (n + 1) s - nodeN F h i s) =
        ∑ i ∈ Finset.range (n + 1), T'.pl.uL i s (T'.nodeRel (n + 1) s) := by
      have := hsumv 0
      simp only [add_zero, zero_add] at this
      exact this
    have hcen : ∀ z : R2, T'.xc s + (z + T'.nodeRel (n + 1) s) = T'.node (n + 1) s + z := by
      intro z; unfold Tower.TowerData.nodeRel; abel
    have hcen0 : T'.xc s + T'.nodeRel (n + 1) s = T'.node (n + 1) s := by simpa using hcen 0
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · funext x
      rw [hU s x, hN, hvS, hvS, hsumv, hsumv0]
      change _ = T'.Vlt (n + 1) s (x + T'.nodeRel (n + 1) s) -
          T'.Vlt (n + 1) s (T'.nodeRel (n + 1) s)
      unfold Tower.TowerData.Vlt Tower.TowerData.vStS
      rw [hcen, hcen0]
    · funext x
      rw [hTh s x, hN, hsumΓ]
      change _ = T'.GamFlat (n + 1) s (x + T'.nodeRel (n + 1) s)
      unfold Tower.TowerData.GamFlat Tower.TowerData.GamBarS
      rw [hcen, hGam, hrb]
    · funext x
      rw [hOm s x, hN, hoS, hsumω]
      change _ = T'.Wlt (n + 1) s (x + T'.nodeRel (n + 1) s)
      unfold Tower.TowerData.Wlt Tower.TowerData.omStS
      rw [hcen]
    · rw [hxcb s, hN]
    · rw [hxcd s, hN, hvS, hsumv0]
      change _ = T'.Vlt (n + 1) s (T'.nodeRel (n + 1) s)
      unfold Tower.TowerData.Vlt Tower.TowerData.vStS
      rw [hcen0]
  exact hbg

/-- Along a run the frame fields built from the history of the run are the tower's layers read at
their nodes, and the frame backgrounds are the run backgrounds, for every layer of the frame. -/
private theorem sfR_histOK_frame_s_pr_1_aux_fields {g : RingGeom} {κc : ℝ}
    {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (Te t₀ : ℝ) (hA : T.AgreesUpTo T' k) (hB' : T'.BaseOKRing Cg b)
    (hreg : T'.RunRegular k t₀) (hkt : T.pl.t k ≤ t₀)
    (hcocy : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₀, ∀ t' ∈ Icc (T'.pl.tIn m) t₀,
      IsUnit (T'.pl.Phi m s (T'.pl.tIn m)) ∧
      T'.pl.Phi m t' s = (T'.pl.Phi m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Phi m s (T'.pl.tIn m))) ∧
      IsUnit (T'.pl.Rhat m s (T'.pl.tIn m)) ∧
      T'.pl.Rhat m t' s = (T'.pl.Rhat m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Rhat m s (T'.pl.tIn m))))
    (L : ℕ) (hLk : L ≤ k)
    (hvSt : ∀ s ∈ Icc 0 t₀, ∀ y, T'.vSt s y =
      vStAt (frameOf T b k pn Te) (historyOf T T' b k pn Te) (rateHist T') s y ∧
      T'.omSt s y = omStAt (frameOf T b k pn Te) (historyOf T T' b k pn Te) (rateHist T') s y)
    (hRR : ∀ m, 1 ≤ m → m ≤ L → RunRealised Kop Pr (recipeOps g Pr κc χ₀ hχ) T' m t₀ Te) :
    ∀ n, n + 1 ≤ L →
      (∀ s ∈ Icc ((frameOf T b k pn Te).tIn (n + 1)) t₀,
        (bg (frameOf T b k pn Te) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) (historyOf T T' b k pn Te)
          (rateHist T') (n + 1)).U s =
          (runBgR Pr T' (n + 1) Te).U s ∧
        (bg (frameOf T b k pn Te) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) (historyOf T T' b k pn Te)
          (rateHist T') (n + 1)).Th s =
          (runBgR Pr T' (n + 1) Te).Th s ∧
        (bg (frameOf T b k pn Te) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) (historyOf T T' b k pn Te)
          (rateHist T') (n + 1)).Om s =
          (runBgR Pr T' (n + 1) Te).Om s ∧
        (bg (frameOf T b k pn Te) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) (historyOf T T' b k pn Te)
          (rateHist T') (n + 1)).xc s =
          T'.node (n + 1) s ∧
        (bg (frameOf T b k pn Te) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) (historyOf T T' b k pn Te)
          (rateHist T') (n + 1)).xcdot s =
          (runBgR Pr T' (n + 1) Te).xcdot s) ∧
      (∀ s ∈ Icc ((frameOf T b k pn Te).tIn (n + 1)) t₀,
        ((fieldOf (frameOf T b k pn Te) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Te) (rateHist T') (n + 1)).Gam s =
            fun x ↦ T'.pl.θL (n + 1) s (x + T'.nodeRel (n + 1) s)) ∧
        ((fieldOf (frameOf T b k pn Te) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Te) (rateHist T') (n + 1)).om s =
            fun x ↦ T'.pl.omL (n + 1) s (x + T'.nodeRel (n + 1) s)) ∧
        ((fieldOf (frameOf T b k pn Te) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Te) (rateHist T') (n + 1)).v s =
            fun x ↦ T'.pl.uL (n + 1) s (x + T'.nodeRel (n + 1) s))) := by
  have hL : L ≤ k + 1 := hLk.trans (Nat.le_succ k)
  set F := frameOf T b k pn Te
  set Z : ℝ → E F := historyOf T T' b k pn Te
  have htimes : ∀ m, m ≤ k → T'.pl.t m = T.pl.t m := fun m hm ↦ (hA.pl.times m hm).1
  have hFtIn : ∀ m, m ≤ k + 1 → F.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T.pl.tIn (min m (k + 1)) = T.pl.tIn m; rw [min_eq_left hm]
  have htIn' : ∀ m, m ≤ k + 1 → T'.pl.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T'.pl.t (m - 1) = T.pl.t (m - 1); exact htimes (m - 1) (by omega)
  have hP : ∀ m, 1 ≤ m → m ≤ L → F.P m = T'.pl.P m := by
    intro m _ hmL
    change (if m ≤ k then T.pl.P m else pn) = T'.pl.P m
    split_ifs with hmk
    · exact ((hA.pl.params m hmk).1).symm
    · exfalso; omega
  have htIn : ∀ m, m ≤ L → F.tIn m = T'.pl.tIn m := fun m hm ↦ by grind
  have hfr : ∀ m, 1 ≤ m → m ≤ L → F.frame m = T'.pl.frameAt m := by
    intro m _ hmL
    have hmk : m ≤ k + 1 := hmL.trans hL
    change T.pl.frameAt (min m (k + 1)) = T'.pl.frameAt m
    rw [min_eq_left hmk]
    unfold Tower.TowerData.frameAt
    by_cases hm : m ≤ 1
    · simp [hm]
    · rw [ite_eq_right hm, ite_eq_right hm]
      have hle : T.pl.tIn m ≤ T.pl.t k := by
        rw [← htIn' m hmk, ← htimes k le_rfl]; exact hreg.tIn_mono m (k + 1) hmk le_rfl
      have hX := ((hA.pl.fields (m - 1) (by omega) (T.pl.tIn m) hle).2.2.2).symm
      rw [htIn' m hmk, hX]
  have ht0 : 0 ≤ F.tIn 1 := by
    rw [hFtIn 1 (by omega), ← htIn' 1 (by omega)]; exact hreg.tIn_nonneg 1 (by omega)
  have hFmono : ∀ i j, i ≤ j → F.tIn i ≤ F.tIn j := by
    intro i j hij
    change T.pl.tIn (min i (k + 1)) ≤ T.pl.tIn (min j (k + 1))
    rw [← htIn' _ (min_le_right _ _), ← htIn' _ (min_le_right _ _)]
    exact hreg.tIn_mono _ _ (min_le_min_right _ hij) (min_le_right _ _)
  have hle : ∀ m, m ≤ L → F.tIn m ≤ t₀ := fun m hm ↦ by
    have h1 := hFmono m (k + 1) (hm.trans hL)
    rw [hFtIn (k + 1) le_rfl] at h1
    exact h1.trans (show T.pl.t (k + 1 - 1) ≤ t₀ by rw [Nat.add_sub_cancel]; exact hkt)
  have hreads := fun s ↦ historyOf_reads_fields Pr T T' b k pn Te s
  refine history_fields F Kop Pr (recipeOps g Pr κc χ₀ hχ) T' b t₀ Z (rateHist T') L hL
    hA.pl.base.symm rfl hB'.GamBar_eq hP htIn hfr ht0 hFmono hle
    (fun j _ s _ ↦ by rw [hFtIn j.val (by omega)]; exact (hreads s).2.2.2.2.1 j)
    (fun i _ s _ ↦ by rw [hFtIn (i.val + 1) (by omega)]; rfl) (fun i _ s _ ↦ by
      rw [hFtIn (i.val + 1) (by omega)]; rfl)
    (fun i _ s _ ↦ by rw [hFtIn (i.val + 1) (by omega)]; rfl)
    hvSt ?_ hRR (fun m hm1 hmL ↦ hcocy m hm1 (hmL.trans hL))
  intro s hs
  have ht00 : T.pl.tIn 0 = 0 := by
    change T.pl.t (0 - 1) = 0
    rw [show (0 : ℕ) - 1 = 0 from rfl, ← htimes 0 (Nat.zero_le _)]; exact hB'.t_zero
  exact baseLF_eq_base F Kop Pr (recipeOps g Pr κc χ₀ hχ) T' b Cg hB' Z (rateHist T')
      hA.pl.base.symm rfl s hs.1
    rfl rfl rfl rfl
      (by change T'.node 0 (max s (T.pl.tIn 0)) = T'.node 0 s; rw [ht00, max_eq_left hs.1])

/-- The history of a regular run is continuous on `[0, t₁]`. -/
private theorem sfR_histOK_frame_s_pr_1_aux_cont {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (b : Tower.RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ Te Λ' : ℝ)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ ηc b) K T' k
      c pn.β Λ' pn.aPrev t₁)
    (hM : (T'.pl.P (k + 1)).M = pn.M) (hreg : T'.RunRegular k t₁) :
    ContinuousOn (historyOf T T' b k pn Te) (Icc 0 t₁) := by
  obtain ⟨hA, -, -, hkt, -, -, -, -, -, -, -, -, hcd, -, hkin, -, -, hreal, hNK, -⟩ := id hrun
  have htimes : ∀ m, m ≤ k → T'.pl.t m = T.pl.t m := fun m hm ↦ (hA.pl.times m hm).1
  have htIn' : ∀ m, m ≤ k + 1 → T'.pl.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T'.pl.t (m - 1) = T.pl.t (m - 1); exact htimes (m - 1) (by omega)
  have h0k : 0 ≤ T.pl.t k := by
    rw [← htimes k le_rfl]; have := hreg.tIn_nonneg (k + 1) le_rfl
    rwa [show T'.pl.tIn (k + 1) = T'.pl.t (k + 1 - 1) from rfl, Nat.add_sub_cancel] at this
  have h0t : 0 ≤ t₁ := h0k.trans hkt
  have htIn0 : ∀ m, m ≤ k + 1 → 0 ≤ T.pl.tIn m := fun m hm ↦ by
    rw [← htIn' m hm]; exact hreg.tIn_nonneg m hm
  have htInle : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ t₁ := fun m hm ↦ by
    rw [← htIn' m hm]
    have h1 := hreg.tIn_mono m (k + 1) hm le_rfl
    rw [show T'.pl.tIn (k + 1) = T'.pl.t (k + 1 - 1) from rfl,
        Nat.add_sub_cancel, htimes k le_rfl] at h1
    exact h1.trans hkt
  have hPM : ∀ m, 1 ≤ m → m ≤ k + 1 → ((frameOf T b k pn Te).P m).M = (T'.pl.P m).M := by
    intro m hm1 hm2
    change (if m ≤ k then T.pl.P m else pn).M = (T'.pl.P m).M
    split_ifs with hmk
    · rw [(hA.pl.params m hmk).1]
    · have : m = k + 1 := by omega
      subst this; exact hM.symm
  have hclamp : ∀ a : ℝ, a ≤ t₁ → ContinuousOn (fun s : ℝ ↦ max s a) (Icc 0 t₁) ∧
      MapsTo (fun s : ℝ ↦ max s a) (Icc 0 t₁) (Icc a t₁) :=
    fun a ha ↦ ⟨(continuous_id.max continuous_const).continuousOn, fun s hs ↦
      ⟨le_max_right _ _, max_le hs.2 ha⟩⟩
  have hψ : ContinuousOn T'.pl.ψ (Icc 0 t₁) := hcd.continuousOn
  have hsin : ContinuousOn (fun τ ↦ Real.sin (T'.pl.ψ τ)) (Icc 0 t₁) :=
    Real.continuous_sin.comp_continuousOn hψ
  have hOm : ContinuousOn T'.pl.Om0 (Icc 0 t₁) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
        (a := (0 : ℝ)) (b := t₁)
      (f := fun τ ↦ Real.sin (T'.pl.ψ τ)) (by rw [uIcc_of_le h0t]; exact hsin.integrableOn_Icc)
    rw [uIcc_of_le h0t] at h
    unfold Tower.TowerData.Om0
    exact continuousOn_const.mul h
  have hc0 : ContinuousOn T'.basePhaseOff (Icc 0 t₁) := by
    have hint : ContinuousOn (fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) (Icc 0 t₁) := by
      have e : (fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) = fun s ↦
          inner ℝ (frameE2 (T'.pl.ψ s)) (T'.xcDot s) := by
        rfl
      rw [e]
      exact (BoussinesqBlowup.Evolution.Tower.lawU_smooth_aux_frameE2.continuous.comp_continuousOn
          hψ).inner
          hNK.centre_cont
    have h := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
        (a := (0 : ℝ)) (b := t₁)
      (f := fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s))
        (by rw [uIcc_of_le h0t]; exact hint.integrableOn_Icc)
    rw [uIcc_of_le h0t] at h
    exact h
  have hxc : ContinuousOn T'.xc (Icc 0 t₁) := fun t ht ↦ (hNK.centre t ht).continuousWithinAt
  have hnode : ∀ j : Fin (k + 2), ContinuousOn (fun s ↦ T'.node j.val (max s (T.pl.tIn j.val)))
      (Icc 0 t₁) := by
    intro j
    have hj : j.val ≤ k + 1 := by have := j.isLt; omega
    have hn : ContinuousOn (T'.node j.val) (Icc (T.pl.tIn j.val) t₁) := fun t ht ↦
      (hNK.nodes j.val hj t (by rw [htIn' _ hj]; exact ht)
        ((htIn0 _ hj).trans ht.1)).continuousWithinAt.mono (by rw [htIn' _ hj])
    exact hn.comp (hclamp _ (htInle _ hj)).1 (hclamp _ (htInle _ hj)).2
  have hlayer : ∀ i : Fin (k + 1),
      ContinuousOn (fun s ↦
        (Analysis.jet ((frameOf T b k pn Te).P (i.val + 1)).M
          (T'.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1)))),
        T'.pl.Phi (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)),
        T'.pl.Rhat (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1))))
          (Icc 0 t₁) := by
    intro i
    have hi : i.val + 1 ≤ k + 1 := by have := i.isLt; omega
    set a := T.pl.tIn (i.val + 1)
    have haT' : T'.pl.tIn (i.val + 1) = a := htIn' _ hi
    have hale : a ≤ t₁ := htInle _ hi
    obtain ⟨R, hKin, -⟩ := hreal (i.val + 1) (by omega) hi
    have hMi : (T'.pl.P (i.val + 1)).M = ((frameOf T b k pn Te).P (i.val + 1)).M :=
      (hPM _ (by omega) hi).symm
    have hXt : ContinuousOn R.Xt (Icc a t₁) := fun t ht ↦ by
      have h := R.phase.solves t (by change t ∈ Icc (T'.pl.tIn (i.val + 1)) t₁; rw [haT']; exact ht)
      exact h.continuousWithinAt.mono
          (by change Icc a t₁ ⊆ Icc (T'.pl.tIn (i.val + 1)) t₁; rw [haT'])
    have hjet : ∀ {M' : ℕ} (hM' : (T'.pl.P (i.val + 1)).M = M'),
        ContinuousOn (fun s ↦ Analysis.jet M' (T'.pl.X (i.val + 1) s)) (Icc a t₁) := by
      intro M' hM'
      subst hM'
      refine hXt.congr fun s hs ↦ ?_
      have hX : T'.pl.X (i.val + 1) s = Analysis.Poly.eval (R.Xt s) := by
        funext x; exact (hKin.X_eq s (by rw [haT']; exact hs) x).symm
      change Analysis.jet (T'.pl.P (i.val + 1)).M (T'.pl.X (i.val + 1) s) = R.Xt s
      rw [hX, Analysis.D3_1_jet_eval]
    obtain ⟨hPhic, hRhatc, -⟩ := hkin (i.val + 1) (by omega) hi
    rw [haT'] at hPhic hRhatc
    have hamem : a ∈ Icc a t₁ := ⟨le_rfl, hale⟩
    have hpair : ContinuousOn (fun s : ℝ ↦ (s, a)) (Icc a t₁) :=
      continuousOn_id.prodMk continuousOn_const
    have hmaps : MapsTo (fun s : ℝ ↦ (s, a)) (Icc a t₁) (Icc a t₁ ×ˢ Icc a t₁) :=
      fun s hs ↦ ⟨hs, hamem⟩
    have hPhi : ContinuousOn (fun s ↦ T'.pl.Phi (i.val + 1) s a) (Icc a t₁) :=
      hPhic.comp hpair hmaps
    have hRh : ContinuousOn (fun s ↦ T'.pl.Rhat (i.val + 1) s a) (Icc a t₁) :=
      hRhatc.comp hpair hmaps
    exact (((hjet hMi).comp (hclamp a hale).1 (hclamp a hale).2).prodMk
      ((hPhi.comp (hclamp a hale).1 (hclamp a hale).2).prodMk
        (hRh.comp (hclamp a hale).1 (hclamp a hale).2)))
  unfold historyOf
  exact hψ.prodMk (hOm.prodMk
      (hc0.prodMk (hxc.prodMk ((continuousOn_pi.2 hnode).prodMk (continuousOn_pi.2 hlayer)))))

/-- The history of a regular partial run is continuous and admissible for the frame of the stage
(`HistOK`), given a continuous rate history bounded by `R`. -/
theorem sfR_histOK_frame {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : Tower.RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (T T' : Tower.TowerData g κc Pr) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme)
    (t₁ Te R Λ' : ℝ)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ ηc b) K T' k
      c pn.β Λ' pn.aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) (hM : (T'.pl.P (k + 1)).M = pn.M) (hreg : T'.RunRegular k t₁)
    (hTe : t₁ ≤ Te)
    (hAfl : ∀ n, 1 ≤ n → n ≤ k + 1 → 1 ≤ (T'.nbg n t₁).Aflat ∧ (T'.nbg n t₁).Aflat ≤ R)
    (hrate_c : ContinuousOn (rateHist T') (Icc 0 t₁))
    (hrate : ∀ s ∈ Icc 0 t₁, |rateHist T' s| ≤ R) :
    ContinuousOn (historyOf T T' b k pn Te) (Icc 0 t₁) ∧
    HistOK (frameOf T b k pn Te) K Pr κc (recipeOps g Pr κc χ₀ hχ) (historyOf T T' b k pn Te)
      (rateHist T') t₁ R := by
  refine ⟨sfR_histOK_frame_s_pr_1_aux_cont b K hK χ₀ hχ ηc T T' k pn c t₁ Te Λ' hrun hM hreg, ?_⟩
  obtain ⟨hA, -, -, hkt, -, -, -, -, -, -, -, -, _, _, hkin, -, hsteer, hreal, hNK, -⟩ := id hrun
  set F := frameOf T b k pn Te
  set Z : ℝ → E F := historyOf T T' b k pn Te
  have htimes : ∀ m, m ≤ k → T'.pl.t m = T.pl.t m := fun m hm ↦ (hA.pl.times m hm).1
  have htIn' : ∀ m, m ≤ k + 1 → T'.pl.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T'.pl.t (m - 1) = T.pl.t (m - 1); exact htimes (m - 1) (by omega)
  have hFtIn : ∀ m, m ≤ k + 1 → F.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T.pl.tIn (min m (k + 1)) = T.pl.tIn m; rw [min_eq_left hm]
  have htInle' : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ t₁ := fun m hm ↦ by
    have h1 := hreg.tIn_mono m (k + 1) hm le_rfl
    rw [show T'.pl.tIn (k + 1) = T'.pl.t (k + 1 - 1) from rfl,
        Nat.add_sub_cancel, htimes k le_rfl] at h1
    exact h1.trans hkt
  have hRR : ∀ m, 1 ≤ m → m ≤ k + 1 → RunRealised K Pr (recipeOps g Pr κc χ₀ hχ) T' m t₁ Te := by
    intro m hm1 hm2
    have h0 : 0 ≤ T'.pl.tIn m := hreg.tIn_nonneg m hm2
    obtain ⟨hκ27, -, hrad27, hvc27⟩ :=
      runRealised_of_realisedAtRing_aux_inputs_reg Pr Cg b T' hB' k t₁ t₁ hNK hreg m hm2
        t₁ le_rfl le_rfl
    exact (runRealised_of_realisedAtRing K Pr χ₀ hχ T' m t₁ Te (htInle' m hm2) hTe
      (fun s hs ↦ hNK.nodes m hm2 s hs (h0.trans hs.1)) hκ27 h0 hrad27 hvc27 (hreal m hm1 hm2)).1
  have hreads := fun s ↦ historyOf_reads_fields Pr T T' b k pn Te s
  have hvSt : ∀ s ∈ Icc 0 t₁, ∀ y, T'.vSt s y = vStAt F Z (rateHist T') s y ∧
      T'.omSt s y = omStAt F Z (rateHist T') s y :=
    fun s hs y ↦ run_solvesStagePre_aux_vSt ηc T' b hηb t₁ hsteer F rfl Z (rateHist T') s hs
      (hreads s).2.2.2.1 rfl y
  have hW := sfR_histOK_frame_s_pr_1_aux_fields Cg K χ₀ hχ T T' b k pn Te t₁ hA hB' hreg hkt
    (fun m hm1 hm2 ↦ (hkin m hm1 hm2).2.2) k le_rfl hvSt (fun m hm1 hm2 ↦
      hRR m hm1 (hm2.trans (Nat.le_succ k)))
  have ht0F : 0 ≤ F.tIn 1 := by
    rw [hFtIn 1 (by omega), ← htIn' 1 (by omega)]; exact hreg.tIn_nonneg 1 (by omega)
  have hFmono : ∀ i j : ℕ, i ≤ j → F.tIn i ≤ F.tIn j := by
    intro i j hij
    change T.pl.tIn (min i (k + 1)) ≤ T.pl.tIn (min j (k + 1))
    rw [← htIn' _ (min_le_right _ _), ← htIn' _ (min_le_right _ _)]
    exact hreg.tIn_mono _ _ (min_le_min_right _ hij) (min_le_right _ _)
  have hbase0 : ∀ s ∈ Icc 0 t₁,
      ((fieldOf F K Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') 0).Gam s = fun x ↦
        T'.pl.θL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf F K Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') 0).om s = fun x ↦
        T'.pl.omL 0 s (x + T'.nodeRel 0 s)) ∧
      ((fieldOf F K Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') 0).v s = fun x ↦
        T'.pl.uL 0 s (x + T'.nodeRel 0 s)) := by
    intro s hs
    have ht00 : T.pl.tIn 0 = 0 := by
      change T.pl.t (0 - 1) = 0
      rw [show (0 : ℕ) - 1 = 0 from rfl, ← htimes 0 (Nat.zero_le _)]; exact hB'.t_zero
    exact baseLF_eq_base F K Pr (recipeOps g Pr κc χ₀ hχ) T' b Cg hB' Z (rateHist T')
        hA.pl.base.symm rfl s hs.1
      rfl rfl rfl rfl
        (by change T'.node 0 (max s (T.pl.tIn 0)) = T'.node 0 s; rw [ht00, max_eq_left hs.1])
  have hbgN : ∀ n', n' + 1 ≤ k + 1 → ∀ s ∈ Icc (F.tIn (n' + 1)) t₁,
      (bg F K Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (n' + 1)).U s =
        (runBgR Pr T' (n' + 1) Te).U s ∧
      (bg F K Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (n' + 1)).Th s =
        (runBgR Pr T' (n' + 1) Te).Th s ∧
      (bg F K Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (n' + 1)).Om s =
        (runBgR Pr T' (n' + 1) Te).Om s ∧
      (bg F K Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (n' + 1)).xc s = T'.node (n' + 1) s ∧
      (bg F K Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (n' + 1)).xcdot s =
        (runBgR Pr T' (n' + 1) Te).xcdot s := by
    intro n' hn'
    by_cases hnk : n' + 1 ≤ k
    · exact (hW n' hnk).1
    · have hfields' : ∀ i, i < n' + 1 → ∀ s ∈ Icc (F.tIn (n' + 1)) t₁,
          ((fieldOf F K Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') i).Gam s = fun x ↦
            T'.pl.θL i s (x + T'.nodeRel i s)) ∧
          ((fieldOf F K Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') i).om s = fun x ↦
            T'.pl.omL i s (x + T'.nodeRel i s)) ∧
          ((fieldOf F K Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') i).v s = fun x ↦
            T'.pl.uL i s (x + T'.nodeRel i s)) := by
        intro i hi s hs
        have hs0 : 0 ≤ s := ht0F.trans ((hFmono 1 (n' + 1) (by omega)).trans hs.1)
        rcases i with _ | j
        · exact hbase0 s ⟨hs0, hs.2⟩
        · exact (hW j (by omega)).2 s ⟨(hFmono (j + 1) (n' + 1) (by omega)).trans hs.1, hs.2⟩
      exact sfR_histOK_frame_s_pr_1_aux_bg F K (recipeOps g Pr κc χ₀ hχ) T' b t₁ Z (rateHist T') n'
          (by change n' < k + 1; omega)
        rfl hB'.GamBar_eq ht0F hFmono (fun j _ s _ ↦ by
          rw [hFtIn j.val (by omega)]; exact (hreads s).2.2.2.2.1 j) hvSt hfields'
  refine ⟨fun n hn ↦ ?_, fun n hn1 hn2 ↦ ?_, hrate_c, hrate⟩
  · have hn' : n ≤ k + 1 := hn
    rw [hFtIn n hn', ← htIn' n hn']; exact htInle' n hn'
  · have hn2' : n ≤ k + 1 := hn2
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have htin : T'.pl.tIn (n' + 1) ∈ Icc (T'.pl.tIn (n' + 1)) t₁ := ⟨le_rfl, htInle' _ hn2'⟩
    obtain ⟨hκ27, h027, hrad27, hvc27⟩ :=
      runRealised_of_realisedAtRing_aux_inputs_reg Pr Cg b T' hB' k t₁ t₁ hNK hreg (n' + 1) hn2'
        t₁ le_rfl le_rfl
    have hRRn := runRealised_of_realisedAtRing K Pr χ₀ hχ T' (n' + 1) t₁ Te (htInle' _ hn2') hTe
      (fun s hs ↦ hNK.nodes (n' + 1) hn2' s hs ((hreg.tIn_nonneg _ hn2').trans hs.1)) hκ27 h027
        hrad27 hvc27 (hreal _ hn1 hn2')
    obtain ⟨-, -, -, -, -, -, htb, -, -⟩ :=
      history_fields_succ_aux F K Pr (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') n'
      (by change n' < k + 1; omega)
    have hAeq :
        (bg F K Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (n' + 1)).toBackground.Aflat =
        (T'.nbg (n' + 1) t₁).Aflat := by
      unfold Layer.Background.Aflat Layer.Background.G
      have e1 : (T'.nbg (n' + 1) t₁).toBackground.tIn = T'.pl.tIn (n' + 1) := rfl
      have e2 : (bg F K Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (n' + 1)).toBackground.tIn =
          T'.pl.tIn (n' + 1) := by
        cas
      have hTh : (bg F K Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (n' + 1)).toBackground.Th
          (T'.pl.tIn (n' + 1)) =
          (T'.nbg (n' + 1) t₁).toBackground.Th (T'.pl.tIn (n' + 1)) := by
        show (bg F K Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (n' + 1)).Th _ =
            (T'.nbg (n' + 1) t₁).Th (T'.pl.tIn (n' + 1))
        rw [((hRRn.2) _ htin).2.1,
            ← (hbgN n' hn2' _ (by rw [hFtIn _ hn2', ← htIn' _ hn2']; exact htin)).2.1]
      rw [e1, e2, hTh]
    rw [hAeq]; exact hAfl (n' + 1) hn1 hn2'

/-- When every layer's phase jet, kinematic propagator and inverse are within half the region
bounds, with gradients bounded below by `2c`, the history state lies inside the half-size part of
the frame region at every time of `S`. -/
theorem sfR_region_slit32_aux_half {g : RingGeom} {Pr : Profiles} {b : RingBaseParams g}
    (T T' : TowerData g b.kapC Pr)
    (k : ℕ) (pn : LayerParams) (Te R c : ℝ) (r₀ : Fin (k + 1) → ℝ) (S : Set ℝ)
    (hsc : ∀ s ∈ S, |T'.pl.ψ s| ≤ R / 2 ∧ |T'.pl.Om0 s| ≤ R / 2 ∧ |T'.basePhaseOff s| ≤ R / 2 ∧
      ‖T'.xc s‖ ≤ g.R₀ / 4)
    (hnode : ∀ s ∈ S, ∀ j : ℕ, j ≤ k + 1 → ‖T'.node j (max s (T.pl.tIn j))‖ ≤ g.R₀ / 4)
    (hlay : ∀ s ∈ S, ∀ i : Fin (k + 1),
      ‖Analysis.jet ((if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).M)
        (T'.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1))))‖ ≤ R / 2 ∧
      IsUnit (T'.pl.Phi (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1))) ∧
      ‖T'.pl.Phi (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1))‖ ≤
        Evolution.γL (Evolution.frameOf T b k pn Te) r₀ i / 2 ∧
      ‖Ring.inverse (T'.pl.Phi (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)))‖ ≤
        Evolution.γL (Evolution.frameOf T b k pn Te) r₀ i / 2 ∧
      IsUnit (T'.pl.Rhat (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1))) ∧
      ‖T'.pl.Rhat (i.val + 1) (max s (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1))‖ ≤ R / 2 ∧
      ‖Ring.inverse (T'.pl.Rhat (i.val + 1) (max s (T.pl.tIn (i.val + 1)))
        (T.pl.tIn (i.val + 1)))‖ ≤ R / 2 ∧
      (∀ x ∈ ball (0 : R2) (r₀ i), 2 * c ≤ gradSq (Analysis.Poly.eval
        (Analysis.jet ((if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).M)
          (T'.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1)))))) x) ∧
      2 * c ≤ ‖Analysis.Poly.linVec
        (Analysis.jet ((if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).M)
          (T'.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1)))))‖) :
    ∀ s ∈ S, let z₀ := Evolution.historyOf T T' b k pn Te s
      |z₀.1| ≤ R / 2 ∧ |z₀.2.1| ≤ R / 2 ∧ |z₀.2.2.1| ≤ R / 2 ∧ ‖z₀.2.2.2.1‖ ≤ g.R₀ / 4 ∧
        (∀ j : Fin (k + 2), ‖z₀.2.2.2.2.1 j‖ ≤ g.R₀ / 4) ∧
        ∀ i : Fin (k + 1),
          ‖(z₀.2.2.2.2.2 i).1‖ ≤ R / 2 ∧ IsUnit (z₀.2.2.2.2.2 i).2.1 ∧
          ‖(z₀.2.2.2.2.2 i).2.1‖ ≤ Evolution.γL (Evolution.frameOf T b k pn Te) r₀ i / 2 ∧
          ‖Ring.inverse (z₀.2.2.2.2.2 i).2.1‖ ≤
            Evolution.γL (Evolution.frameOf T b k pn Te) r₀ i / 2 ∧
          IsUnit (z₀.2.2.2.2.2 i).2.2 ∧ ‖(z₀.2.2.2.2.2 i).2.2‖ ≤ R / 2 ∧
          ‖Ring.inverse (z₀.2.2.2.2.2 i).2.2‖ ≤ R / 2 ∧
          (∀ x ∈ ball (0 : R2) (r₀ i), 2 * c ≤ gradSq (Analysis.Poly.eval (z₀.2.2.2.2.2 i).1) x) ∧
          2 * c ≤ ‖Analysis.Poly.linVec (z₀.2.2.2.2.2 i).1‖ := by
  intro s hs
  obtain ⟨hψ, hΩ, hc0, hxc⟩ := hsc s hs
  refine ⟨hψ, hΩ, hc0, hxc, fun j ↦ hnode s hs j.val (by omega), fun i ↦ ?_⟩
  exact hlay s hs i

/-- A kinematic recipe witness with half-size bounds gives the same half-size bounds for the tower's
phase jet, propagator `Φ` and amplitude propagator `R̂` of layer `i + 1` at time `max s t_in`. -/
theorem sfR_region_slit32_aux_half_of_witness {g : RingGeom} {Pr : Profiles}
    {b : RingBaseParams g}
    (T T' : TowerData g b.kapC Pr)
    (k : ℕ) (pn : LayerParams) (Te R c : ℝ) (r₀ : Fin (k + 1) → ℝ) (i : Fin (k + 1)) (t₁ : ℝ)
    (hM : (T'.pl.P (i.val + 1)).M = ((if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn)).M)
    (htin : T'.pl.tIn (i.val + 1) = T.pl.tIn (i.val + 1))
    (Rw : Layer.NodeRecipeKin b.kapC (T'.pl.P (i.val + 1)).M (T'.nbg (i.val + 1) t₁))
    (hRw : T'.IsKinOnRing (i.val + 1) t₁ Rw)
    (hkin : ∀ t ∈ Icc (T.pl.tIn (i.val + 1)) t₁, ‖Rw.Xt t‖ ≤ R / 2 ∧
      (IsUnit (Rw.Phi t (T.pl.tIn (i.val + 1))) ∧ ‖Rw.Phi t (T.pl.tIn (i.val + 1))‖ ≤
        Evolution.γL (Evolution.frameOf T b k pn Te) r₀ i / 2 ∧
        ‖Ring.inverse (Rw.Phi t (T.pl.tIn (i.val + 1)))‖ ≤
          Evolution.γL (Evolution.frameOf T b k pn Te) r₀ i / 2) ∧
      (IsUnit (Rw.Rtil t (T.pl.tIn (i.val + 1))) ∧ ‖Rw.Rtil t (T.pl.tIn (i.val + 1))‖ ≤ R / 2 ∧
        ‖Ring.inverse (Rw.Rtil t (T.pl.tIn (i.val + 1)))‖ ≤ R / 2) ∧
      (∀ x ∈ ball (0 : R2) (r₀ i), 2 * c ≤ gradSq (Rw.X t) x) ∧
      2 * c ≤ ‖Analysis.Poly.linVec (Rw.Xt t)‖)
    (s : ℝ) (hs : max s (T.pl.tIn (i.val + 1)) ≤ t₁) :
    let s' := max s (T.pl.tIn (i.val + 1))
    ‖Analysis.jet ((if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).M)
      (T'.pl.X (i.val + 1) s')‖ ≤ R / 2 ∧
      IsUnit (T'.pl.Phi (i.val + 1) s' (T.pl.tIn (i.val + 1))) ∧
      ‖T'.pl.Phi (i.val + 1) s' (T.pl.tIn (i.val + 1))‖ ≤
        Evolution.γL (Evolution.frameOf T b k pn Te) r₀ i / 2 ∧
      ‖Ring.inverse (T'.pl.Phi (i.val + 1) s' (T.pl.tIn (i.val + 1)))‖ ≤
        Evolution.γL (Evolution.frameOf T b k pn Te) r₀ i / 2 ∧
      IsUnit (T'.pl.Rhat (i.val + 1) s' (T.pl.tIn (i.val + 1))) ∧
      ‖T'.pl.Rhat (i.val + 1) s' (T.pl.tIn (i.val + 1))‖ ≤ R / 2 ∧
      ‖Ring.inverse (T'.pl.Rhat (i.val + 1) s' (T.pl.tIn (i.val + 1)))‖ ≤ R / 2 ∧
      (∀ x ∈ ball (0 : R2) (r₀ i), 2 * c ≤ gradSq (Analysis.Poly.eval
        (Analysis.jet ((if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).M)
          (T'.pl.X (i.val + 1) s'))) x) ∧
      2 * c ≤ ‖Analysis.Poly.linVec
        (Analysis.jet ((if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).M)
        (T'.pl.X (i.val + 1) s'))‖ := by
  intro s'
  have hs'I : s' ∈ Icc (T.pl.tIn (i.val + 1)) t₁ := ⟨le_max_right _ _, hs⟩
  have hs'I' : s' ∈ Icc (T'.pl.tIn (i.val + 1)) t₁ := by rw [htin]; exact hs'I
  have h0' : T'.pl.tIn (i.val + 1) ∈ Icc (T'.pl.tIn (i.val + 1)) t₁ :=
    ⟨le_rfl, hs'I'.1.trans hs'I'.2⟩
  obtain ⟨hXt, ⟨hPu, hPb, hPi⟩, ⟨hRu, hRb, hRi⟩, hgs, hlv⟩ := hkin s' hs'I
  have hXe : T'.pl.X (i.val + 1) s' = Analysis.Poly.eval (Rw.Xt s') :=
    funext fun x ↦ (hRw.X_eq s' hs'I' x).symm
  have hPhie : T'.pl.Phi (i.val + 1) s' (T.pl.tIn (i.val + 1)) =
      Rw.Phi s' (T.pl.tIn (i.val + 1)) := by
    have h := hRw.Phi_eq (T'.pl.tIn (i.val + 1)) h0' s' hs'I'
    rw [htin] at h; exact h.symm
  have hRte : T'.pl.Rhat (i.val + 1) s' (T.pl.tIn (i.val + 1)) =
      Rw.Rtil s' (T.pl.tIn (i.val + 1)) := by
    have h := hRw.Rtil_eq (T'.pl.tIn (i.val + 1)) h0' s' hs'I'
    rw [htin] at h; exact h.symm
  have hgen : ∀ (M : ℕ) (_ : (T'.pl.P (i.val + 1)).M = M),
      ‖Analysis.jet M (T'.pl.X (i.val + 1) s')‖ ≤ R / 2 ∧
      (∀ x ∈ ball (0 : R2) (r₀ i), 2 * c ≤
        gradSq (Analysis.Poly.eval (Analysis.jet M (T'.pl.X (i.val + 1) s'))) x) ∧
      2 * c ≤ ‖Analysis.Poly.linVec (Analysis.jet M (T'.pl.X (i.val + 1) s'))‖ := by
    intro M hMM
    subst hMM
    rw [hXe, Analysis.D3_1_jet_eval]
    exact ⟨hXt, hgs, hlv⟩
  obtain ⟨j1, j2, j3⟩ := hgen _ hM
  rw [hPhie, hRte]
  exact ⟨j1, hPu, hPb, hPi, hRu, hRb, hRi, j2, j3⟩

/-- The frame laws are Lipschitz on the region: there are `L_φ`, a radius `r_lip` and `ρ_J` with
`|lawU w - lawU w'| ≤ L_φ ‖w - w'‖` for phase data in the box with crossing after slow time 1, and
`L_φ (r + 3ρ_J) ≤ 1` for `r ≤ r_lip`. -/
theorem sfR_lip {g : RingGeom} (F : Evolution.Frame g) (box : Evolution.Tower.PhaseBox)
    (hbox : box.Valid) (R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ)
    (hR : 0 ≤ R) (hc : 0 < c) {RJ : ℝ} (hRJ : 0 ≤ RJ) :
    ∃ Lφ rlip ρJ : ℝ, 0 ≤ Lφ ∧ 0 < rlip ∧ 0 < ρJ ∧
      (∀ pd : Evolution.Tower.PhaseData, pd.InBox box → 1 ≤ Evolution.Tower.svOf pd →
        ∀ w ∈ Icc 0 box.Tera ×ˢ Evolution.Region F R γ c r₀ ×ˢ (univ : Set
          (Fin (F.k + 1) → (R2 →L[ℝ] R2))) ×ˢ (univ : Set (Fin (F.k + 1) → (R2 →L[ℝ] R2))),
        ∀ w' ∈ Icc 0 box.Tera ×ˢ Evolution.Region F R γ c r₀ ×ˢ (univ : Set
          (Fin (F.k + 1) → (R2 →L[ℝ] R2))) ×ˢ (univ : Set (Fin (F.k + 1) → (R2 →L[ℝ] R2))),
          |Evolution.lawU F pd RJ w.1 w.2.1 w.2.2.1 w.2.2.2 -
              Evolution.lawU F pd RJ w'.1 w'.2.1 w'.2.2.1 w'.2.2.2| ≤ Lφ * ‖w - w'‖) ∧
      ∀ r : ℝ, r ≤ rlip → Lφ * (r + 3 * ρJ) ≤ 1 := by
  obtain ⟨L, hL0, hL⟩ := Evolution.lawU_reg_aux_jointLip F box hbox R γ c r₀ hR hc hRJ
  refine ⟨L, 1 / (4 * (L + 1)), 1 / (12 * (L + 1)), hL0, by positivity,
      by positivity, hL, fun r hr ↦ ?_⟩
  have h2 : L * (1 / (4 * (L + 1)) + 3 * (1 / (12 * (L + 1)))) ≤ 1 := by
    rw [show 1 / (4 * (L + 1)) + 3 * (1 / (12 * (L + 1))) = 1 / (2 * (L + 1)) by field_simp; ring]
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]; linarith
  exact (mul_le_mul_of_nonneg_left (by linarith) hL0).trans h2

/-- The clamps of the frame stay inactive: there are `RJ` and a margin `ρ' > 0` such that along any
admissible history in the region and any Volterra-admissible extension, the site and node gradients
stay strictly below `RJ`. -/
theorem sfR_clamp {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (Te R γ c Mυ : ℝ) (r₀ : Fin (k + 1) → ℝ)
    (hF : Evolution.FrameOK (Evolution.frameOf T b k pn Te) κc Te R γ c r₀) :
    ∃ RJ ρ' : ℝ, 0 < ρ' ∧ 0 ≤ RJ - ρ' ∧
    ∀ (T' : Tower.TowerData g κc Pr) (t₁ : ℝ), 0 ≤ T.pl.t k → T.pl.t k ≤ t₁ → t₁ ≤ Te →
      (∀ n, n ≤ k + 1 → (Evolution.frameOf T b k pn Te).tIn n ≤ T.pl.t k) →
      ContinuousOn (Evolution.historyOf T T' b k pn Te) (Icc 0 t₁) →
      (∀ s ∈ Icc 0 t₁, Evolution.historyOf T T' b k pn Te s ∈
        Evolution.Region (Evolution.frameOf T b k pn Te) R γ c r₀) →
      Evolution.HistOK (Evolution.frameOf T b k pn Te) K Pr κc (Evolution.recipeOps g Pr κc χ₀ hχ)
        (Evolution.historyOf T T' b k pn Te) (Evolution.rateHist T') t₁ R →
      ContinuousOn (Evolution.rateHist T') (Icc 0 t₁) →
      (∀ s ∈ Icc 0 t₁, |Evolution.rateHist T' s| ≤ Mυ) →
      (∀ s ∈ Icc (T.pl.t k) t₁, ∀ i : Fin (k + 1),
        ‖Evolution.siteGrads (Evolution.frameOf T b k pn Te) K Pr κc
          (Evolution.recipeOps g Pr κc χ₀ hχ)
          (Evolution.historyOf T T' b k pn Te) (Evolution.rateHist T') s i‖ ≤ RJ - ρ' ∧
        ‖Evolution.nodeGrads (Evolution.frameOf T b k pn Te) K Pr κc
          (Evolution.recipeOps g Pr κc χ₀ hχ)
          (Evolution.historyOf T T' b k pn Te) (Evolution.rateHist T') s i‖ ≤ RJ - ρ') ∧
      (∀ (s₀ T₁ : ℝ) (h Z : ℝ → Evolution.E (Evolution.frameOf T b k pn Te)) (υh υ : ℝ → ℝ),
        0 ≤ s₀ →
        s₀ ≤ T₁ → T₁ ≤ Te →
        ContinuousOn h (Icc 0 s₀) →
        (∀ s ∈ Icc 0 s₀, h s ∈ Evolution.Region (Evolution.frameOf T b k pn Te) R γ c r₀) →
        Evolution.HistOK (Evolution.frameOf T b k pn Te) K Pr κc
          (Evolution.recipeOps g Pr κc χ₀ hχ) h υh s₀ R →
        Kit.VolterraAdm 0 s₀ T₁ h (Evolution.Region (Evolution.frameOf T b k pn Te) R γ c r₀) Z →
        ContinuousOn υ (Icc 0 T₁) → (∀ s ∈ Icc 0 s₀, υ s = υh s) → (∀ s ∈ Icc 0 T₁, |υ s| ≤ Mυ) →
        ∀ i : Fin (k + 1), ∀ t ∈ Icc s₀ T₁,
          ‖Evolution.siteGrads (Evolution.frameOf T b k pn Te) K Pr κc
            (Evolution.recipeOps g Pr κc χ₀ hχ)
            Z υ t i‖ < RJ ∧
          ‖Evolution.nodeGrads (Evolution.frameOf T b k pn Te) K Pr κc
            (Evolution.recipeOps g Pr κc χ₀ hχ) Z υ t i‖ <
            RJ) := by
  obtain ⟨Rb, hRb0, hRb⟩ :=
    Evolution.tower_layers_reg (Evolution.frameOf T b k pn Te) K Pr κc
      (Evolution.recipeOps g Pr κc χ₀ hχ) hK
        Te R γ c r₀ hF Mυ
  refine ⟨Rb + 1, 1, one_pos, by linarith, ?_⟩
  intro T' t₁ ht0 htk ht₁ htIn hhc hhR hH hυc hυb
  constructor
  · intro s hs i
    have hH' : Evolution.HistOK (Evolution.frameOf T b k pn Te) K Pr κc
        (Evolution.recipeOps g Pr κc χ₀ hχ)
        (Evolution.historyOf T T' b k pn Te) (Evolution.rateHist T')
        (T.pl.t k) R :=
      ⟨htIn, hH.Aflat, hH.rate_cont.mono (Icc_subset_Icc_right htk), fun s hs ↦
        hH.rate_bd s ⟨hs.1, hs.2.trans htk⟩⟩
    have hVA : Kit.VolterraAdm 0 (T.pl.t k) t₁ (Evolution.historyOf T T' b k pn Te)
        (Evolution.Region (Evolution.frameOf T b k pn Te) R γ c r₀)
          (Evolution.historyOf T T' b k pn Te) :=
      ⟨fun s _ ↦ rfl, hhc, fun s hs ↦ hhR s ⟨ht0.trans hs.1, hs.2⟩⟩
    obtain ⟨-, -, -, hS, -, hN, -, -⟩ :=
      hRb (T.pl.t k) t₁ _ _ _ _ ht0 htk ht₁ (hhc.mono (Icc_subset_Icc_right htk))
      (fun s hs ↦ hhR s ⟨hs.1, hs.2.trans htk⟩) hH' hVA hυc (fun s _ ↦ rfl) hυb
    have e : Rb + 1 - 1 = Rb := by ring
    rw [e]
    exact ⟨hS i s hs, hN i s hs⟩
  · intro s₀ T₁ h Z υh υ hs₀ hsT hT₁ hhc' hhR' hH' hVA hυc' hυe hυb' i t ht
    obtain ⟨-, -, -, hS, -, hN, -, -⟩ :=
      hRb s₀ T₁ h Z υh υ hs₀ hsT hT₁ hhc' hhR' hH' hVA hυc' hυe hυb'
    exact ⟨lt_of_le_of_lt (hS i t ht) (by linarith), lt_of_le_of_lt (hN i t ht) (by linarith)⟩

/-- Bound on the background term `CdotBG` of the crossing coefficient by the distance of the two
steering gradients from the rotation `Jop`, times `|ψ₀| X_c X_p (λ + X_c X_p)/λ²`. -/
private theorem denEpsK_exists_slit32_aux_cdot2 {g : RingGeom} (F : Evolution.Frame g)
    (ψ₀ lam Xc Xp : ℝ)
    (hlam : 0 < lam) (hXc : 0 ≤ Xc) (hXp : 0 ≤ Xp)
    (z : Evolution.E F) (hξ : ‖Evolution.childXi F z‖ ≤ Xc) (hη : ‖Evolution.parentXi F z‖ ≤ Xp)
    (S₀ S₁ : R2 →L[ℝ] R2) :
    |Evolution.CdotBG F ψ₀ lam z S₀ S₁| ≤
        |ψ₀| * (Xc * Xp * (‖S₁ - Evolution.Jop‖ + ‖S₀ - Evolution.Jop‖) *
            (lam + Xc * Xp) / lam ^ 2) := by
  unfold Evolution.CdotBG
  simp only
  set ξ := Evolution.childXi F z
  set η := Evolution.parentXi F z
  set Lv := max (Evolution.level F z) lam
  set E := ‖S₁ - Evolution.Jop‖ + ‖S₀ - Evolution.Jop‖ with hE
  have hLv : lam ≤ Lv := le_max_right _ _
  have hLv0 : 0 < Lv := hlam.trans_le hLv
  have hrig := BoussinesqBlowup.Evolution.Tower.Cdot_rigid 1 ξ η (S₁ - Evolution.Jop)
      (S₀ - Evolution.Jop)
  have eS : ∀ (S : R2 →L[ℝ] R2) (v : R2), S v = (1 : ℝ) • perp v + (S - Evolution.Jop) v :=
    fun S v ↦ by
    rw [one_smul, sub_apply, Cof_deriv_along_aux_Jop_apply]; abel
  have hNd : -inner ℝ ξ (S₁ η) - inner ℝ (S₀ ξ) η = -inner ℝ ξ ((S₁ - Evolution.Jop) η) -
      inner ℝ ((S₀ - Evolution.Jop) ξ) η := by
    rw [eS S₁ η, eS S₀ ξ, hrig.1]
  have hLd : inner ℝ ξ (S₁ (perp η)) - inner ℝ (S₀ (perp ξ)) η =
      inner ℝ ξ ((S₁ - Evolution.Jop) (perp η)) - inner ℝ ((S₀ - Evolution.Jop) (perp ξ)) η := by
    rw [eS S₁ (perp η), eS S₀ (perp ξ), hrig.2]
  rw [hNd, hLd]
  have hpη : ‖perp η‖ = ‖η‖ := Tower.frame2D_facts_aux_norm_perp η
  have hpξ : ‖perp ξ‖ = ‖ξ‖ := Tower.frame2D_facts_aux_norm_perp ξ
  have hb1 : ∀ v w : R2, ‖v‖ ≤ Xc → ‖w‖ ≤ Xp → ∀ (E' : R2 →L[ℝ] R2), |inner ℝ v (E' w)| ≤
      Xc * Xp * ‖E'‖ := by
    intro v w hv hw E'
    calc _ ≤ ‖v‖ * ‖E' w‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖E'‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ Xc * (‖E'‖ * Xp) := mul_le_mul hv (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
          (by positivity) hXc
      _ = Xc * Xp * ‖E'‖ := by ring
  have hb2 : ∀ v w : R2, ‖v‖ ≤ Xc → ‖w‖ ≤ Xp → ∀ (E' : R2 →L[ℝ] R2), |inner ℝ (E' v) w| ≤
      Xc * Xp * ‖E'‖ := by
    intro v w hv hw E'
    calc _ ≤ ‖E' v‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖E'‖ * ‖v‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (‖E'‖ * Xc) * Xp := mul_le_mul (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) hw
          (norm_nonneg _) (by positivity)
      _ = Xc * Xp * ‖E'‖ := by ring
  have hNdb : |-inner ℝ ξ ((S₁ - Evolution.Jop) η) - inner ℝ ((S₀ - Evolution.Jop) ξ) η| ≤
      Xc * Xp * E := by
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, hE, mul_add]
    exact add_le_add (hb1 ξ η hξ hη _) (hb2 ξ η hξ hη _)
  have hLdb : |inner ℝ ξ ((S₁ - Evolution.Jop) (perp η)) -
      inner ℝ ((S₀ - Evolution.Jop) (perp ξ)) η| ≤
      Xc * Xp * E := by
    refine (abs_sub _ _).trans ?_
    rw [hE, mul_add]
    exact add_le_add (hb1 ξ (perp η) hξ (by rw [hpη]; exact hη) _)
        (hb2 (perp ξ) η (by rw [hpξ]; exact hξ) hη _)
  have h3 : |inner ℝ ξ η| ≤ Xc * Xp := by
    calc _ ≤ ‖ξ‖ * ‖η‖ := abs_real_inner_le_norm _ _
      _ ≤ Xc * Xp := mul_le_mul hξ hη (norm_nonneg _) hXc
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_div, abs_of_pos (pow_pos hLv0 2), div_le_div_iff₀ (pow_pos hLv0 2) (pow_pos hlam 2)]
  set Nd := -inner ℝ ξ ((S₁ - Evolution.Jop) η) - inner ℝ ((S₀ - Evolution.Jop) ξ) η
  set Ld := inner ℝ ξ ((S₁ - Evolution.Jop) (perp η)) - inner ℝ ((S₀ - Evolution.Jop) (perp ξ)) η
  have hnum : |Nd * Lv - inner ℝ ξ η * Ld| ≤ Xc * Xp * E * Lv + Xc * Xp * (Xc * Xp * E) := by
    calc _ ≤ |Nd * Lv| + |inner ℝ ξ η * Ld| := abs_sub _ _
      _ ≤ Xc * Xp * E * Lv + Xc * Xp * (Xc * Xp * E) := by
          rw [abs_mul, abs_mul, abs_of_pos hLv0]
          exact add_le_add (mul_le_mul_of_nonneg_right hNdb hLv0.le)
              (mul_le_mul h3 hLdb (abs_nonneg _) (by positivity))
  have hSJ : 0 ≤ Xc * Xp * E := by positivity
  calc |Nd * Lv - inner ℝ ξ η * Ld| * lam ^ 2
      ≤ (Xc * Xp * E * Lv + Xc * Xp * (Xc * Xp * E)) * lam ^ 2 :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
    _ ≤ Xc * Xp * E * (lam + Xc * Xp) * Lv ^ 2 := by
        have e1 : Xc * Xp * E * (lam + Xc * Xp) * Lv ^ 2 =
            Xc * Xp * E * Lv * (lam * Lv) + Xc * Xp * (Xc * Xp * E) * Lv ^ 2 := by ring
        rw [e1, show (Xc * Xp * E * Lv + Xc * Xp * (Xc * Xp * E)) * lam ^ 2 =
          Xc * Xp * E * Lv * (lam * lam) + Xc * Xp * (Xc * Xp * E) * lam ^ 2 by ring]
        have hll : lam * lam ≤ lam * Lv := mul_le_mul_of_nonneg_left hLv hlam.le
        have hll2 : lam ^ 2 ≤ Lv ^ 2 := pow_le_pow_left₀ hlam.le hLv 2
        exact add_le_add (mul_le_mul_of_nonneg_left hll (mul_nonneg hSJ hLv0.le))
          (mul_le_mul_of_nonneg_left hll2 (by positivity))

/-- Arithmetic of the denominator floor: `ρ = c min(λ, 1)² / (P²(1 + λ)(1 + B))` is at most `c` and
its product with `B P (λ + P) M / λ²` is at most `c M`. -/
private theorem denEpsK_exists_slit32_aux_floor (c M lam P B : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hlam : 0 < lam)
    (hP : 1 ≤ P) (hB : 0 ≤ B) :
    c * min lam 1 ^ 2 / (P ^ 2 * (1 + lam) * (1 + B)) ≤ c ∧
    c * min lam 1 ^ 2 / (P ^ 2 * (1 + lam) * (1 + B)) * (B * (P * (lam + P) * M / lam ^ 2)) ≤
      c * M := by
  have hm0 : 0 ≤ min lam 1 := le_min hlam.le zero_le_one
  have hm1 : min lam 1 ≤ 1 := min_le_right _ _
  have hml : min lam 1 ≤ lam := min_le_left _ _
  have hden : 0 < P ^ 2 * (1 + lam) * (1 + B) := by positivity
  have hden1 : 1 ≤ P ^ 2 * (1 + lam) * (1 + B) := by
    have h1 : 1 ≤ P ^ 2 := one_le_pow₀ hP
    have h2 : (1 : ℝ) ≤ 1 + lam := by linarith
    have h3 : (1 : ℝ) ≤ 1 + B := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ P ^ 2 * (1 + lam) * (1 + B) :=
        mul_le_mul (mul_le_mul h1 h2 zero_le_one (by positivity)) h3 zero_le_one (by positivity)
  constructor
  · rw [div_le_iff₀ hden]
    have hm2 : min lam 1 ^ 2 ≤ 1 := by nlinarith
    calc c * min lam 1 ^ 2 ≤ c * 1 := mul_le_mul_of_nonneg_left hm2 hc
      _ ≤ c * (P ^ 2 * (1 + lam) * (1 + B)) := mul_le_mul_of_nonneg_left hden1 hc
  · have key : c * min lam 1 ^ 2 * (B * (P * (lam + P) * M)) ≤
        c * M * (P ^ 2 * (1 + lam) * (1 + B) * lam ^ 2) := by
      have h1 : min lam 1 ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hm0 hml 2
      have h2 : B ≤ 1 + B := by linarith
      have h3 : P * (lam + P) ≤ P ^ 2 * (1 + lam) := by
        nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans hP) hlam.le) (sub_nonneg.2 hP)]
      have h4 : min lam 1 ^ 2 * (B * (P * (lam + P))) ≤ lam ^ 2 * ((1 + B) * (P ^ 2 * (1 + lam))) :=
        mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity)) (by positivity)
          (by positivity)
      calc c * min lam 1 ^ 2 * (B * (P * (lam + P) * M)) =
            c * M * (min lam 1 ^ 2 * (B * (P * (lam + P)))) := by ring
        _ ≤ c * M * (lam ^ 2 * ((1 + B) * (P ^ 2 * (1 + lam)))) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = c * M * (P ^ 2 * (1 + lam) * (1 + B) * lam ^ 2) := by ring
    rw [← mul_div_assoc B, div_mul_div_comm, div_le_iff₀ (by positivity)]
    exact key

set_option maxHeartbeats 400000 in
-- 275466 heartbeats: 15 `linarith`, 7 `positivity`; 131-line proof, 17-line statement
/-- Denominator floor of the step facts: there is `c_b > 0`, depending only on the base, such that
when the nodes stay within a radius `ρ` of the centre, of size `c_b min(lev, 1)²` over the reads,
every state within `r` of the history satisfies `|∂_C Ψ · Ċ₁| ≤ 1/4` for all phase data in the
box. -/
theorem denEpsK_exists (g : RingGeom) (b : RingBaseParams g) :
    ∃ c_b : ℝ, 0 < c_b ∧ ∀ (k : ℕ) (lev : ℝ), 0 < lev → ∀ (Bd Xc Xp : ℝ), 0 ≤ Xc → 0 ≤ Xp →
      ∀ (F : Evolution.Frame g), F.k = k → F.rbase = b →
      ∀ (box : Evolution.Tower.PhaseBox), box.Valid → box.psiHi ≤ 1 → box.levFloor = lev →
        (∀ pd : Evolution.Tower.PhaseData, pd.InBox box → ∀ u : ℝ, ∀ C ∈ Icc box.Cfloor box.Chi,
          |Evolution.Tower.dPsiC pd u C| ≤ Bd) →
      ∀ (h : ℝ → Evolution.E F) (S : Set ℝ) (ρ r : ℝ),
        ρ ≤ c_b * min lev 1 ^ 2 / ((1 + Xc) ^ 2 * (1 + Xp) ^ 2 * (1 + lev) * (1 + max Bd 0)) →
        r ≤ c_b * min lev 1 ^ 2 / ((1 + Xc) ^ 2 * (1 + Xp) ^ 2 * (1 + lev) * (1 + max Bd 0)) →
        (∀ s ∈ S, ‖(h s).2.2.2.2.1 (Fin.last (F.k + 1)) - (h s).2.2.2.1‖ ≤ ρ ∧
                  ‖(h s).2.2.2.2.1 (Fin.last F.k).castSucc - (h s).2.2.2.1‖ ≤ ρ ∧
                  ‖(h s).2.2.2.1‖ ≤ g.R₀ / 4 ∧ ‖Evolution.childXi F (h s)‖ ≤ Xc ∧
                  ‖Evolution.parentXi F (h s)‖ ≤ Xp) →
        ∀ s ∈ S, ∀ z ∈ Metric.closedBall (h s) r, ∀ pd : Evolution.Tower.PhaseData,
              pd.InBox box → ∀ u : ℝ,
          |Evolution.Tower.dPsiC pd u (Evolution.clampC F pd z) * Evolution.Cdot1 F pd.psi0
              pd.levFloor z| ≤ 1 / 4 := by
  classical
  have hr0 := g.r₀_pos
  have hR0 := g.R₀_pos
  have hR0le := g.R₀_le
  obtain ⟨M, hM0, hM⟩ := denEpsK_exists_slit32_aux_vStGrad_lipU g b
  refine ⟨min (min (1 / 4) (g.r₀ / 64)) (1 / (24 * (M + 1))),
      lt_min (lt_min (by norm_num) (by positivity)) (by positivity), ?_⟩
  intro k lev hlev Bd Xc Xp hXc hXp F _ hb box hbox hψhi elev hBd h S ρ r hρ hr hread s
      hs z hz pd hpd u
  set cb : ℝ := min (min (1 / 4) (g.r₀ / 64)) (1 / (24 * (M + 1))) with hcb
  have hcb0 : 0 ≤ cb := by rw [hcb]; positivity
  have hcb1 : cb ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hcb2 : cb ≤ g.r₀ / 64 := (min_le_left _ _).trans (min_le_right _ _)
  have hcb3 : cb ≤ 1 / (24 * (M + 1)) := min_le_right _ _
  obtain ⟨Bd', hBd'⟩ : ∃ x : ℝ, x = max Bd 0 := ⟨_, rfl⟩
  have hBd'0 : 0 ≤ Bd' := by rw [hBd']; exact le_max_right _ _
  have hBdle : Bd ≤ Bd' := by rw [hBd']; exact le_max_left _ _
  set P : ℝ := (1 + Xc) * (1 + Xp) with hP
  have hP1 : 1 ≤ P := by rw [hP]; nlinarith
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  set A : ℝ := P * (lev + P) * M / lev ^ 2 with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hfl := denEpsK_exists_slit32_aux_floor cb M lev P Bd' hcb0 hM0 hlev hP1 hBd'0
  have hfloorEq : cb * min lev 1 ^ 2 / ((1 + Xc) ^ 2 * (1 + Xp) ^ 2 * (1 + lev) * (1 + max Bd 0)) =
      cb * min lev 1 ^ 2 / (P ^ 2 * (1 + lev) * (1 + Bd')) := by rw [hP, hBd']; ring
  rw [hfloorEq] at hρ hr
  have hρA : Bd' * A * ρ ≤ cb * M := by
    have := mul_le_mul_of_nonneg_left hρ (mul_nonneg hBd'0 hA0)
    calc Bd' * A * ρ ≤ Bd' * A * (cb * min lev 1 ^ 2 / (P ^ 2 * (1 + lev) * (1 + Bd'))) := this
      _ = cb * min lev 1 ^ 2 / (P ^ 2 * (1 + lev) * (1 + Bd')) *
          (Bd' * (P * (lev + P) * M / lev ^ 2)) := by rw [hA]; ring
      _ ≤ cb * M := hfl.2
  have hrA : Bd' * A * r ≤ cb * M := by
    have := mul_le_mul_of_nonneg_left hr (mul_nonneg hBd'0 hA0)
    calc Bd' * A * r ≤ Bd' * A * (cb * min lev 1 ^ 2 / (P ^ 2 * (1 + lev) * (1 + Bd'))) := this
      _ = cb * min lev 1 ^ 2 / (P ^ 2 * (1 + lev) * (1 + Bd')) *
          (Bd' * (P * (lev + P) * M / lev ^ 2)) := by rw [hA]; ring
      _ ≤ cb * M := hfl.2
  have hrnn : 0 ≤ r := le_trans dist_nonneg (mem_closedBall.1 hz)
  obtain ⟨hδ₁, hδ₀, hxc₀, hXc₀, hXp₀⟩ := hread s hs
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hδ₁
  have hzw : ‖z - h s‖ ≤ r := by rw [← dist_eq_norm]; exact mem_closedBall.1 hz
  have hcl := fun j ↦ denEpsK_exists_slit32_aux_coord_lip F z (h s) j
  have hnode : ∀ j : Fin (F.k + 2), ‖(h s).2.2.2.2.1 j - (h s).2.2.2.1‖ ≤ ρ →
      ‖z.2.2.2.2.1 j - z.2.2.2.1‖ ≤ ρ + 2 * r := by
    intro j hj
    have e1 : z.2.2.2.2.1 j - z.2.2.2.1 = ((h s).2.2.2.2.1 j - (h s).2.2.2.1) +
        ((z.2.2.2.2.1 j - (h s).2.2.2.2.1 j) - (z.2.2.2.1 - (h s).2.2.2.1)) := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have h2 := norm_sub_le (z.2.2.2.2.1 j - (h s).2.2.2.2.1 j) (z.2.2.2.1 - (h s).2.2.2.1)
    linarith [(hcl j).1, (hcl j).2]
  have hδ1 := hnode (Fin.last (F.k + 1)) hδ₁
  have hδ0 := hnode (Fin.last F.k).castSucc hδ₀
  have hxcn : ‖z.2.2.2.1‖ ≤ g.R₀ / 4 + r := by
    have e1 : z.2.2.2.1 = (h s).2.2.2.1 + (z.2.2.2.1 - (h s).2.2.2.1) := by abel
    rw [e1]
    exact (norm_add_le _ _).trans (by linarith [(hcl (Fin.last F.k).castSucc).1])
  have hrad : g.rad z.2.2.2.1 = g.r₀ + (z.2.2.2.1) 1 := by simp [RingGeom.rad, Ring3D.rr]
  have hxc1 : |(z.2.2.2.1) 1| ≤ g.R₀ / 4 + r := by
    have := PiLp.norm_apply_le z.2.2.2.1 1
    rw [Real.norm_eq_abs] at this
    exact this.trans hxcn
  have hrcI : g.rad z.2.2.2.1 ∈ Icc (g.r₀ / 2) (2 * g.r₀) := by
    rw [hrad]; constructor <;> linarith [abs_le.1 hxc1]
  have hrc0 : g.rad z.2.2.2.1 ≠ 0 := (show 0 < g.rad z.2.2.2.1 by linarith [hrcI.1]).ne'
  have hS1 : ‖Evolution.steerS1 F z - Evolution.Jop‖ ≤ M * (ρ + 2 * r) := by
    change ‖Evolution.vStGrad F (g.rad z.2.2.2.1) (z.2.2.2.2.1 (Fin.last (F.k + 1)) - z.2.2.2.1) -
        Evolution.Jop‖ ≤ _
    rw [← denEpsK_exists_slit32_aux_vStGrad_zero F _ hrc0]
    exact (hM F hb _ hrcI _ (hδ1.trans (by linarith))).trans (mul_le_mul_of_nonneg_left hδ1 hM0)
  have hS0 : ‖Evolution.steerS0 F z - Evolution.Jop‖ ≤ M * (ρ + 2 * r) := by
    unfold Evolution.steerS0
    split_ifs with hk0
    · rw [sub_self, norm_zero]; positivity
    · have e : (⟨F.k, by omega⟩ : Fin (F.k + 2)) = (Fin.last F.k).castSucc := Fin.ext rfl
      rw [e, ← denEpsK_exists_slit32_aux_vStGrad_zero F _ hrc0]
      exact (hM F hb _ hrcI _ (hδ0.trans (by linarith))).trans (mul_le_mul_of_nonneg_left hδ0 hM0)
  obtain ⟨hξL, hηL⟩ := sfR_reads_s_tr_1_aux_reads_lip F z (h s)
  have hξX : ‖Evolution.childXi F z‖ ≤ 1 + Xc := by
    have e1 : Evolution.childXi F z = Evolution.childXi F (h s) +
        (Evolution.childXi F z - Evolution.childXi F (h s)) := by abel
    rw [e1]; exact (norm_add_le _ _).trans (by linarith)
  have hηX : ‖Evolution.parentXi F z‖ ≤ 1 + Xp := by
    have e1 : Evolution.parentXi F z = Evolution.parentXi F (h s) +
        (Evolution.parentXi F z - Evolution.parentXi F (h s)) := by abel
    rw [e1]; exact (norm_add_le _ _).trans (by linarith)
  have hψ1 : |pd.psi0| ≤ 1 := by
    rw [abs_of_nonneg (hbox.psi.le.trans hpd.psi.1)]; exact hpd.psi.2.trans hψhi
  have hlamEq : pd.levFloor = lev := by rw [← elev]; exact hpd.lev
  have hC1 : |Evolution.Cdot1 F pd.psi0 pd.levFloor z| ≤ A * (2 * (ρ + 2 * r)) := by
    unfold Evolution.Cdot1
    rw [hlamEq]
    refine (denEpsK_exists_slit32_aux_cdot2 F pd.psi0 lev (1 + Xc) (1 + Xp) hlev (by linarith)
        (by linarith) _ hξX hηX _ _).trans ?_
    have hE : ‖Evolution.steerS1 F z - Evolution.Jop‖ + ‖Evolution.steerS0 F z - Evolution.Jop‖ ≤
        M * (2 * (ρ + 2 * r)) := by
      linarith
    have hXX : 0 ≤ (1 + Xc) * (1 + Xp) * (lev + (1 + Xc) * (1 + Xp)) / lev ^ 2 := by positivity
    calc |pd.psi0| * ((1 + Xc) * (1 + Xp) *
        (‖Evolution.steerS1 F z - Evolution.Jop‖ + ‖Evolution.steerS0 F z - Evolution.Jop‖) *
          (lev + (1 + Xc) * (1 + Xp)) / lev ^ 2)
        = |pd.psi0| * ((1 + Xc) * (1 + Xp) * (lev + (1 + Xc) * (1 + Xp)) / lev ^ 2 *
            (‖Evolution.steerS1 F z - Evolution.Jop‖ +
              ‖Evolution.steerS0 F z - Evolution.Jop‖)) := by ring
      _ ≤ 1 * ((1 + Xc) * (1 + Xp) * (lev + (1 + Xc) * (1 + Xp)) / lev ^ 2 *
          (M * (2 * (ρ + 2 * r)))) :=
          mul_le_mul hψ1 (mul_le_mul_of_nonneg_left hE hXX) (by positivity) zero_le_one
      _ = A * (2 * (ρ + 2 * r)) := by rw [hA, hP]; ring
  have hclamp : Evolution.clampC F pd z ∈ Icc box.Cfloor box.Chi := by
    unfold Evolution.clampC
    rw [hpd.Cfloor, hpd.Chi]
    exact ⟨le_min (le_max_right _ _) hbox.CC, min_le_right _ _⟩
  have hd : |Evolution.Tower.dPsiC pd u (Evolution.clampC F pd z)| ≤ Bd' :=
    (hBd pd hpd u _ hclamp).trans hBdle
  rw [abs_mul]
  have hprod : |Evolution.Tower.dPsiC pd u (Evolution.clampC F pd z)| * |Evolution.Cdot1 F pd.psi0
      pd.levFloor z| ≤
      Bd' * (A * (2 * (ρ + 2 * r))) :=
    mul_le_mul hd hC1 (abs_nonneg _) hBd'0
  have hcM : cb * M ≤ 1 / 24 := by
    have hM1 : 0 < M + 1 := by linarith
    have h1 : cb * (M + 1) ≤ 1 / 24 := by
      calc cb * (M + 1) ≤ 1 / (24 * (M + 1)) * (M + 1) := mul_le_mul_of_nonneg_right hcb3 hM1.le
        _ = 1 / 24 := by field_simp
    nlinarith [mul_nonneg hcb0 hM0]
  calc _ ≤ Bd' * (A * (2 * (ρ + 2 * r))) := hprod
    _ = 2 * (Bd' * A * ρ) + 4 * (Bd' * A * r) := by ring
    _ ≤ 2 * (cb * M) + 4 * (cb * M) := add_le_add (by linarith) (by linarith)
    _ ≤ 1 / 4 := by linarith

/-- Rate margin of the step facts: there is `c_σ > 0`, depending only on the base, such that near a
history whose last node stays within `ρ ≤ c_σ` of the centre and whose parent wave vector is at
least `c_P`, every state within `min(c_σ, c_P/4)` has rate weight `sigW > 3/4`. -/
theorem sigWK_margin_slit32_aux_main (g : RingGeom) (b : RingBaseParams g) :
    ∃ c_σ : ℝ, 0 < c_σ ∧ ∀ (k : ℕ) (cP : ℝ), 0 < cP → ∀ (F : Evolution.Frame g), F.k =
      k → F.rbase = b →
      ∀ (h : ℝ → Evolution.E F) (S : Set ℝ) (ρ r : ℝ), ρ ≤ c_σ → r ≤ min c_σ (cP / 4) →
        (∀ s ∈ S, ‖(h s).2.2.2.2.1 (Fin.last F.k).castSucc - (h s).2.2.2.1‖ ≤ ρ ∧
          ‖(h s).2.2.2.1‖ ≤ g.R₀ / 4 ∧
          cP ≤ ‖Evolution.parentXi F (h s)‖) →
        ∀ s ∈ S, ∀ z ∈ Metric.closedBall (h s) r, 3 / 4 < Evolution.sigW F z := by
  classical
  have hr0 := g.r₀_pos
  have hR0 := g.R₀_pos
  have hR0le := g.R₀_le
  obtain ⟨M, hM0, hM⟩ := denEpsK_exists_slit32_aux_vStGrad_lipU g b
  refine ⟨min (g.r₀ / 64) (1 / (16 * (M + 1))), lt_min (by positivity) (by positivity), ?_⟩
  intro k cP hcP F _ hb h S ρ r hρ hr hread s hs z hz
  have hρ1 : ρ ≤ g.r₀ / 64 := hρ.trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 / (16 * (M + 1)) := hρ.trans (min_le_right _ _)
  have hr1 : r ≤ g.r₀ / 64 := hr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : r ≤ 1 / (16 * (M + 1)) := hr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : r ≤ cP / 4 := hr.trans (min_le_right _ _)
  have hrnn : 0 ≤ r := le_trans dist_nonneg (mem_closedBall.1 hz)
  obtain ⟨hδ₀, hxc₀, hP₀⟩ := hread s hs
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hδ₀
  have hzw : ‖z - h s‖ ≤ r := by rw [← dist_eq_norm]; exact mem_closedBall.1 hz
  have hcl := denEpsK_exists_slit32_aux_coord_lip F z (h s) (Fin.last F.k).castSucc
  have hδ0 : ‖z.2.2.2.2.1 (Fin.last F.k).castSucc - z.2.2.2.1‖ ≤ ρ + 2 * r := by
    have e1 : z.2.2.2.2.1 (Fin.last F.k).castSucc - z.2.2.2.1 =
        ((h s).2.2.2.2.1 (Fin.last F.k).castSucc - (h s).2.2.2.1) +
        ((z.2.2.2.2.1 (Fin.last F.k).castSucc - (h s).2.2.2.2.1 (Fin.last F.k).castSucc) -
          (z.2.2.2.1 - (h s).2.2.2.1)) := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have h2 :=
      norm_sub_le (z.2.2.2.2.1 (Fin.last F.k).castSucc - (h s).2.2.2.2.1 (Fin.last F.k).castSucc)
          (z.2.2.2.1 - (h s).2.2.2.1)
    linarith [hcl.1, hcl.2]
  have hxcn : ‖z.2.2.2.1‖ ≤ g.R₀ / 4 + r := by
    have e1 : z.2.2.2.1 = (h s).2.2.2.1 + (z.2.2.2.1 - (h s).2.2.2.1) := by abel
    rw [e1]
    exact (norm_add_le _ _).trans (by linarith [hcl.1])
  have hrad : g.rad z.2.2.2.1 = g.r₀ + (z.2.2.2.1) 1 := by simp [RingGeom.rad, Ring3D.rr]
  have hxc1 : |(z.2.2.2.1) 1| ≤ g.R₀ / 4 + r := by
    have := PiLp.norm_apply_le z.2.2.2.1 1
    rw [Real.norm_eq_abs] at this
    exact this.trans hxcn
  have hrcI : g.rad z.2.2.2.1 ∈ Icc (g.r₀ / 2) (2 * g.r₀) := by
    rw [hrad]; constructor <;> linarith [abs_le.1 hxc1]
  have hrc0 : g.rad z.2.2.2.1 ≠ 0 := (show 0 < g.rad z.2.2.2.1 by linarith [hrcI.1]).ne'
  have hS0 : ‖Evolution.steerS0 F z - Evolution.Jop‖ ≤ M * (ρ + 2 * r) := by
    unfold Evolution.steerS0
    split_ifs with hk0
    · rw [sub_self, norm_zero]; positivity
    · have e : (⟨F.k, by omega⟩ : Fin (F.k + 2)) = (Fin.last F.k).castSucc := Fin.ext rfl
      rw [e, ← denEpsK_exists_slit32_aux_vStGrad_zero F _ hrc0]
      exact (hM F hb _ hrcI _ (hδ0.trans (by linarith))).trans (mul_le_mul_of_nonneg_left hδ0 hM0)
  have hE : ‖Evolution.steerS0 F z - Evolution.Jop‖ ≤ 3 / 16 := by
    refine hS0.trans ?_
    have hM1 : 0 < M + 1 := by linarith
    have h3 : ρ + 2 * r ≤ 3 * (1 / (16 * (M + 1))) := by linarith
    calc M * (ρ + 2 * r) ≤ M * (3 * (1 / (16 * (M + 1)))) := mul_le_mul_of_nonneg_left h3 hM0
      _ = 3 / 16 * (M / (M + 1)) := by field_simp
      _ ≤ 3 / 16 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hM1).2 (by linarith)) (by norm_num)
      _ = 3 / 16 := by ring
  set n := Evolution.parentXi F z
  obtain ⟨-, hηL⟩ := sfR_reads_s_tr_1_aux_reads_lip F z (h s)
  have hnpos : 0 < ‖n‖ := by
    have h1 : ‖Evolution.parentXi F (h s)‖ ≤ ‖n‖ + ‖n - Evolution.parentXi F (h s)‖ :=
      calc ‖Evolution.parentXi F (h s)‖ =
            ‖n - (n - Evolution.parentXi F (h s))‖ := by rw [sub_sub_cancel]
        _ ≤ ‖n‖ + ‖n - Evolution.parentXi F (h s)‖ := norm_sub_le _ _
    have : cP ≤ ‖n‖ + 2 * r := hP₀.trans (h1.trans (by linarith))
    linarith
  have hJ : Evolution.Jop (perp n) = -n := by
    rw [Cof_deriv_along_aux_Jop_apply, Layer.perp_perp]
  have e : Evolution.steerS0 F z (perp n) =
      -n + (Evolution.steerS0 F z - Evolution.Jop) (perp n) := by cas
  have hq : |inner ℝ n ((Evolution.steerS0 F z - Evolution.Jop) (perp n))| ≤ 3 / 16 * ‖n‖ ^ 2 := by
    calc _ ≤ ‖n‖ * ‖(Evolution.steerS0 F z - Evolution.Jop) (perp n)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖n‖ * (‖Evolution.steerS0 F z - Evolution.Jop‖ * ‖perp n‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖Evolution.steerS0 F z - Evolution.Jop‖ * ‖n‖ ^ 2 := by
        rw [Tower.frame2D_facts_aux_norm_perp]; ring
      _ ≤ 3 / 16 * ‖n‖ ^ 2 := mul_le_mul_of_nonneg_right hE (by positivity)
  change 3 / 4 < -inner ℝ n (Evolution.steerS0 F z (perp n)) / ‖n‖ ^ 2
  rw [e, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq, lt_div_iff₀ (by positivity)]
  nlinarith [abs_le.1 hq, pow_pos hnpos 2]

/-- The constant `c_b` of `denEpsK_exists`. -/
@[expose] noncomputable def sfRcDen (g : RingGeom) (b : RingBaseParams g) : ℝ :=
  Classical.choose (denEpsK_exists g b)

/-- The denominator constant `sfRcDen` is positive. -/
theorem sfR_cden_pos (g : RingGeom) (b : RingBaseParams g) : 0 < sfRcDen g b :=
  (Classical.choose_spec (denEpsK_exists g b)).1

/-- The constant `c_σ` of `sigWK_margin_slit32_aux_main`. -/
@[expose] noncomputable def sfRcSig (g : RingGeom) (b : RingBaseParams g) : ℝ :=
  Classical.choose (sigWK_margin_slit32_aux_main g b)

/-- The rate constant `sfRcSig` is positive. -/
theorem sfR_csig_pos (g : RingGeom) (b : RingBaseParams g) : 0 < sfRcSig g b :=
  (Classical.choose_spec (sigWK_margin_slit32_aux_main g b)).1

/-- The frame of the stage is admissible (`FrameOK`) and its propagator bounds are `γ_L i = 2 γ*` of
the corresponding layer, when the support scales `2 γ* ℓ` fit in `R₀/2`. -/
theorem stepFacts_suppliers_frame_ring_s_pr_1_aux_frameOK {g : RingGeom} {Pr : Profiles}
    {Cn : ℝ → ℝ} (b : RingBaseParams g)
    (T : TowerData g b.kapC Pr) (k : ℕ) (pn : LayerParams) (hSR : T.StateRed Cn k) (hκ : 0 < b.kapC)
    (Te R γ c : ℝ) (hR : 0 ≤ R) (hc : 0 < c) (htTe : T.pl.t k ≤ Te)
    (hγn : 2 * pn.gammaStar ≤ γ) (hγk : ∀ m, 1 ≤ m → m ≤ k → 2 * (T.pl.P m).gammaStar ≤ γ)
    (hγ1n : 1 ≤ 2 * pn.gammaStar) (hγ1k : ∀ m, 1 ≤ m → m ≤ k → 1 ≤ 2 * (T.pl.P m).gammaStar)
    (hψn : 0 < pn.psi0) (hψk : ∀ m, 1 ≤ m → m ≤ k → 0 < (T.pl.P m).psi0)
    (hr1n : 8 * pn.gammaStar ^ 2 * pn.ell ≤ 1)
    (hr1k : ∀ m, 1 ≤ m → m ≤ k → 8 * (T.pl.P m).gammaStar ^ 2 * (T.pl.P m).ell ≤ 1)
    (hT2n : (2 * pn.gammaStar) * pn.ell ≤ g.R₀ / 2)
    (hT2k : ∀ m, 1 ≤ m → m ≤ k → (2 * (T.pl.P m).gammaStar) * (T.pl.P m).ell ≤ g.R₀ / 2) :
    (∀ i : Fin (k + 1), Evolution.γL (Evolution.frameOf T b k pn Te) (sfRr0 T k pn) i =
      2 * (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).gammaStar) ∧
    Evolution.FrameOK (Evolution.frameOf T b k pn Te) b.kapC Te R γ c (sfRr0 T k pn) := by
  have hγ1 : 1 ≤ γ := by linarith
  have hγpos : ∀ i : Fin (k + 1), 0 <
      (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).gammaStar := by
    intro i; split_ifs with h
    · unfold LayerParams.gammaStar; exact div_pos (by norm_num) (hψk _ (by omega) h)
    · unfold LayerParams.gammaStar; exact div_pos (by norm_num) hψn
  have hellpos : ∀ p : LayerParams, 0 < p.ell := fun p ↦ p.ell_pos
  have hγL : ∀ i : Fin (k + 1), Evolution.γL (Evolution.frameOf T b k pn Te) (sfRr0 T k pn) i =
      2 * (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).gammaStar := by
    intro i
    have hg := hγpos i
    set p := (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn)
    change Real.sqrt (8 * p.gammaStar ^ 2 * p.ell / (2 * p.ell)) = 2 * p.gammaStar
    rw [show 8 * p.gammaStar ^ 2 * p.ell / (2 * p.ell) = (2 * p.gammaStar) ^ 2 from by grind]
    exact Real.sqrt_sq (by linarith)
  refine ⟨hγL, ?_⟩
  have htIn : ∀ m, (Evolution.frameOf T b k pn Te).tIn m = T.pl.t (min m (k + 1) - 1) := fun m ↦ rfl
  have hone : ∀ i : Fin (k + 1), 1 ≤
      2 * (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).gammaStar := by
    grind
  have hle : ∀ i : Fin (k + 1),
      2 * (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).gammaStar ≤ γ := by
    grind
  have hsupp : ∀ i : Fin (k + 1),
      (2 * (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).gammaStar) *
      (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).ell ≤ g.R₀ / 2 := by grind
  have hr1 : ∀ i : Fin (k + 1),
      8 * (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).gammaStar ^ 2 *
      (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).ell ≤ 1 := by grind
  exact
    { tIn_mem := fun m _ ↦ by
        rw [htIn]
        exact ⟨sfR_book_aux_t_nonneg hSR _ (by omega),
            (sfR_book_aux_t_mono hSR _ k (by omega) le_rfl).trans htTe⟩
      tIn_mono := fun j n hjn ↦ by
        rw [htIn, htIn]
        exact sfR_book_aux_t_mono hSR _ _ (by omega) (by omega)
      κ_pos := hκ
      R_nonneg := hR
      γ_one := hγ1
      c_pos := hc
      radii := fun i ↦ by
        change 0 < 8 * (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).gammaStar ^ 2 *
          (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).ell
        exact mul_pos (mul_pos (by norm_num) (pow_pos (hγpos i) 2)) (hellpos _)
      γL_one := fun i ↦ by rw [hγL i]; exact hone i
      γL_le := fun i ↦ by rw [hγL i]; exact hle i
      N0_pos := T.pl.base.N0_pos
      layer_supp := fun i ↦ by
        rw [hγL i]
        exact hsupp i
      r₀_le := fun i ↦ by
        change 8 * (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).gammaStar ^ 2 *
          (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).ell ≤ g.R₀
        exact (hr1 i).trans g.one_le_R₀
      base_supp := b.ell0_le }

/-- Along a partial run with units in the amplitude window, the angle `ψ₀` of layer `k + 1` lies
between `steerSched (κ_c e^(0.123) A_flat)^(-1/3)` and `steerSched (κ_c e^(-10⁻⁶) A_flat)^(-1/3)`,
and is at most `1/100`. -/
theorem stepFacts_suppliers_frame_ring_s_nr_2_aux_psi_box {g : RingGeom} {κc : ℝ}
    {Pr : Profiles}
    (pde : PDEIface g κc Pr) (K : KOp)
    {T T' : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hSR : T.StateRed Cn k) (hκ : 0 < κc)
    {c : Tower.ControlMember Tower.flatScheme} (pn : LayerParams) {t₁ Λ' : ℝ}
    (hrun : T.IsPartialRun pde K T' k c pn.β Λ' pn.aPrev t₁)
    (hP : T'.pl.P (k + 1) = { pn with Λ := Λ' })
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (Dlo Dhi σH lev Cfloor Chi Te : ℝ) :
    ((sfRBox T k Dlo Dhi σH lev Cfloor Chi Te).psiLo ≤ T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤
      (sfRBox T k Dlo Dhi σH lev Cfloor Chi Te).psiHi) ∧
    (T.pl.steerSched (k + 1) * (κc * (Real.exp 0.123 * T.pl.Aflat k)) ^ (-(1 / 3 : ℝ)) ≤
      T'.pl.psi0 (k + 1) ∧
      T'.pl.psi0 (k + 1) ≤ T.pl.steerSched (k + 1) *
        (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k)) ^ (-(1 / 3 : ℝ))) ∧
    T'.pl.psi0 (k + 1) ≤ 1 / 100 := by
  have hst : (T'.pl.P (k + 1)).steer = T.pl.steerSched (k + 1) := hrun.2.2.1
  have haP : (T'.pl.P (k + 1)).aPrev = pn.aPrev := by rw [hP]
  have hθ : 0 < T.pl.steerSched (k + 1) :=
    sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  have hA : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  set aLo : ℝ := κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) with haLo
  set aHi : ℝ := κc * (Real.exp 0.123 * T.pl.Aflat k)
  have haLo0 : 0 < aLo := by positivity
  have hψ : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * pn.aPrev ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0; rw [hst, haP]
  have h1 : T.pl.steerSched (k + 1) * aHi ^ (-(1 / 3 : ℝ)) ≤ T'.pl.psi0 (k + 1) := by
    rw [hψ]; exact mul_le_mul_of_nonneg_left (sfR_book_aux_rpow_anti pn.aPrev_pos hpa.2) hθ.le
  have h2 : T'.pl.psi0 (k + 1) ≤ T.pl.steerSched (k + 1) * aLo ^ (-(1 / 3 : ℝ)) := by
    rw [hψ]; exact mul_le_mul_of_nonneg_left (sfR_book_aux_rpow_anti haLo0 hpa.1) hθ.le
  have h3 : T.pl.steerSched (k + 1) * (2 * aHi) ^ (-(1 / 3 : ℝ)) ≤
      T.pl.steerSched (k + 1) * aHi ^ (-(1 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (sfR_book_aux_rpow_anti (by positivity)
        (by linarith [haLo0.trans_le (le_trans hpa.1 hpa.2)])) hθ.le
  have h4 : T.pl.steerSched (k + 1) * aLo ^ (-(1 / 3 : ℝ)) ≤ T.pl.steerSched (k + 1) * (0.9 * aLo) ^
      (-(1 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_left (sfR_book_aux_rpow_anti (by positivity) (by linarith)) hθ.le
  have hcap : T.pl.steerSched (k + 1) * (0.9 * aLo) ^ (-(1 / 3 : ℝ)) ≤ 1 / 100 := by
    rw [haLo]; exact sfR_book_aux_psiHi_09 hk hSR hκ
  exact ⟨⟨h3.trans h1, h2.trans h4⟩, ⟨h1, h2⟩, (h2.trans h4).trans hcap⟩

/-- Along a partial run the slow rate `ϖ_k` is nonnegative, and once the manoeuvre has started it is
positive and lies in the slow-rate range of the phase box. -/
theorem stepFacts_suppliers_frame_ring_s_nr_2_aux_varpi {g : RingGeom} {κc : ℝ}
    {Pr : Profiles}
    (pde : PDEIface g κc Pr) (K : KOp)
    {T T' : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hSR : T.StateRed Cn k) (hκ : 0 < κc)
    {c : Tower.ControlMember Tower.flatScheme} (pn : LayerParams) {t₁ Λ' : ℝ}
    (hrun : T.IsPartialRun pde K T' k c pn.β Λ' pn.aPrev t₁)
    (hP : T'.pl.P (k + 1) = { pn with Λ := Λ' })
    (hvarpi : T'.pl.manStart (k + 1) ≤ t₁ → sfRVarpiLo T k pn ≤ T'.pl.varpiS k ∧
      T'.pl.varpiS k ≤ sfRVarpiHi T k pn)
    (Dlo Dhi σH lev Cfloor Chi Te : ℝ) :
    (T'.pl.manStart (k + 1) ≤ t₁ →
      (sfRBox T k Dlo Dhi σH lev Cfloor Chi Te).varpiLo ≤ T'.pl.varpiS k ∧
      T'.pl.varpiS k ≤ (sfRBox T k Dlo Dhi σH lev Cfloor Chi Te).varpiHi) ∧
    0 ≤ T'.pl.varpiS k ∧ (T'.pl.manStart (k + 1) ≤ t₁ → 0 < T'.pl.varpiS k) := by
  have hst : (T'.pl.P (k + 1)).steer = T.pl.steerSched (k + 1) := hrun.2.2.1
  have hpst : pn.steer = (T'.pl.P (k + 1)).steer := by rw [hP]
  have hpns : pn.steer = T.pl.steerSched (k + 1) := hpst.trans hst
  have hθ : 0 < T.pl.steerSched (k + 1) :=
    sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  have hA : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have eLo : sfRVarpiLo T k pn = (sfRBox T k Dlo Dhi σH lev Cfloor Chi Te).varpiLo := by
    unfold sfRVarpiLo; rw [hpns]; rfl
  have eHi : sfRVarpiHi T k pn = (sfRBox T k Dlo Dhi σH lev Cfloor Chi Te).varpiHi := by
    unfold sfRVarpiHi; rw [hpns]; rfl
  have hlo0 : 0 < sfRVarpiLo T k pn := by unfold sfRVarpiLo; rw [hpns]; positivity
  refine ⟨fun hms ↦ ?_, (sfR_book_aux_psi0_pos hSR hκ hk pde K hrun).2, fun hms ↦
      hlo0.trans_le (hvarpi hms).1⟩
  obtain ⟨h1, h2⟩ := hvarpi hms
  exact ⟨eLo ▸ h1, eHi ▸ h2⟩

/-- With `|ψ'| ≤ 1/2` on the stage, the rate history of the run is at most 1 in size and
continuous. -/
theorem stepFacts_suppliers_frame_ring_s_nr_2_aux_rate_pair {g : RingGeom} {κc : ℝ}
    {Pr : Profiles}
    (pde : PDEIface g κc Pr) (K : KOp)
    {T T' : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hSR : T.StateRed Cn k)
    {c : Tower.ControlMember Tower.flatScheme} (pn : LayerParams) {t₁ Λ' : ℝ}
    (hrun : T.IsPartialRun pde K T' k c pn.β Λ' pn.aPrev t₁)
    (hstage : ∀ u ∈ Icc (T.pl.t k) t₁, |deriv T'.pl.ψ u| ≤ 1 / 2) :
    (∀ s ∈ Icc 0 t₁, |Evolution.rateHist T' s| ≤ 1) ∧
    ContinuousOn (Evolution.rateHist T') (Icc 0 t₁) := by
  obtain ⟨hag, -, -, htk, -, -, -, -, -, -, -, -, hCinf, ⟨-, hdt₁, -⟩, -⟩ := id hrun
  have ht0 : T.pl.t 0 = 0 := hSR.t_zero
  have htkpos : 0 < T.pl.t k := by
    rw [← ht0]; exact hSR.t_mono (show 0 ∈ {i | i ≤ k} from Nat.zero_le k) (show k ∈
        {i | i ≤ k} from le_refl k) (by omega)
  have hctl : ∀ t' ≤ T.pl.t k, T'.pl.ψ t' = T.pl.ψ t' := hag.pl.control
  have hb : ∀ s ∈ Icc 0 t₁, |Evolution.rateHist T' s| ≤ 1 :=
    sfR_book_aux_hist_rate htkpos hctl hSR.S9_vel hstage
  have ht1pos : 0 < t₁ := htkpos.trans_le htk
  have hdiff : ∀ s ∈ Ioc 0 t₁, DifferentiableAt ℝ T'.pl.ψ s := fun s hs ↦ by
    rcases lt_or_eq_of_le hs.2 with h1 | h1
    · exact (hCinf.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds hs.1 h1)
    · rw [h1]; exact hdt₁
  refine ⟨hb, ?_⟩
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) t₁) := uniqueDiffOn_Icc ht1pos
  have hcd : ContinuousOn (derivWithin T'.pl.ψ (Icc 0 t₁)) (Icc 0 t₁) :=
    hCinf.continuousOn_derivWithin hU (by norm_num)
  refine hcd.congr fun s hs ↦ ?_
  change deriv T'.pl.ψ s = derivWithin T'.pl.ψ (Icc 0 t₁) s
  rcases eq_or_lt_of_le hs.1 with h0 | hpos
  · subst h0
    have hset : derivWithin T'.pl.ψ (Icc 0 t₁) 0 = derivWithin T'.pl.ψ (Icc 0 (T.pl.t k)) 0 := by
      apply derivWithin_congr_set
      have h1 : Iio (min t₁ (T.pl.t k)) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (lt_min ht1pos htkpos)
      filter_upwards [h1] with u hu
      simp only [mem_Iio, lt_min_iff] at hu
      simp only [eq_iff_iff]
      exact ⟨fun h ↦ ⟨h.1, hu.2.le⟩, fun h ↦ ⟨h.1, hu.1.le⟩⟩
    have hfun : derivWithin T'.pl.ψ (Icc 0 (T.pl.t k)) 0 =
        derivWithin T.pl.ψ (Icc 0 (T.pl.t k)) 0 :=
      derivWithin_congr (fun u hu ↦ hctl u hu.2) (hctl 0 htkpos.le)
    have hw0 : derivWithin T'.pl.ψ (Icc 0 t₁) 0 = 0 := by rw [hset, hfun]; exact hSR.S9_rest.2
    by_cases hd : DifferentiableAt ℝ T'.pl.ψ 0
    · exact (hd.hasDerivAt.hasDerivWithinAt.derivWithin (hU 0 hs)).symm
    · rw [deriv_zero_of_not_differentiableAt hd, hw0]
  · exact ((hdiff s ⟨hpos, hs.2⟩).hasDerivAt.hasDerivWithinAt.derivWithin (hU s hs)).symm

/-- All insertion times of the frame of the stage are at most `t_k`. -/
theorem stepFacts_suppliers_frame_ring_s_nr_2_aux_tIn_le {g : RingGeom} {κc : ℝ}
    {Pr : Profiles}
    {T : TowerData g κc Pr} (b : RingBaseParams g)
    {k : ℕ} (pn : LayerParams) (Te : ℝ) (htIn : ∀ m, m ≤ k + 1 → T.pl.tIn (min m k) ≤ T.pl.t k) :
    ∀ n, n ≤ k + 1 → (Evolution.frameOf T b k pn Te).tIn n ≤ T.pl.t k := by
  intro n hn
  change T.pl.tIn (min n (k + 1)) ≤ T.pl.t k
  rw [min_eq_left hn]
  rcases Nat.lt_or_ge n (k + 1) with h | h
  · have := htIn n hn; rwa [min_eq_left (by omega)] at this
  · have hn' : n = k + 1 := le_antisymm hn h
    subst hn'; exact le_rfl

/-- For a landed layer `m ≤ k`, `γ*_m > 0`, and `2 γ*_m ≥ 1` once `ψ₀ ≤ 20`. -/
theorem stepFacts_suppliers_frame_ring_s_nr_2_aux_gammaStar_prefix {g : RingGeom} {κc : ℝ}
    {Pr : Profiles} {T : TowerData g κc Pr}
    {Cn : ℝ → ℝ} {k : ℕ} (hSR : T.StateRed Cn k) (hκ : 0 < κc) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    0 < (T.pl.P m).gammaStar ∧ 0 ≤ (T.pl.P m).gammaStar ∧
    ((T.pl.P m).psi0 ≤ 20 → 1 ≤ 2 * (T.pl.P m).gammaStar) := by
  have hψ : 0 < (T.pl.P m).psi0 := sfR_book_aux_psi0_prefix_pos hSR hκ m hm1 hmk
  have hγ : 0 < (T.pl.P m).gammaStar := by unfold LayerParams.gammaStar; positivity
  refine ⟨hγ, hγ.le, fun hcap ↦ ?_⟩
  unfold LayerParams.gammaStar
  rw [mul_div_assoc', le_div_iff₀ hψ]; linarith

/-- For the child layer with units in the amplitude window, `0 < ψ₀ ≤ 1/100`, `γ* > 0` and
`2 γ* ≥ 1`. -/
theorem stepFacts_suppliers_frame_ring_s_nr_2_aux_gammaStar_child {g : RingGeom} {κc : ℝ}
    {Pr : Profiles} {T : TowerData g κc Pr}
    {Cn : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hSR : T.StateRed Cn k) (hκ : 0 < κc) (pn : LayerParams)
    (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k)) :
    0 < pn.psi0 ∧ pn.psi0 ≤ 1 / 100 ∧ 0 < pn.gammaStar ∧ 1 ≤ 2 * pn.gammaStar := by
  have hθ : 0 < T.pl.steerSched (k + 1) :=
    sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  have hA : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have haLo0 : 0 < κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) := by positivity
  have hψeq : pn.psi0 = T.pl.steerSched (k + 1) * pn.aPrev ^ (-(1 / 3 : ℝ)) := by
    unfold LayerParams.psi0; rw [hpns]
  have hψpos : 0 < pn.psi0 := by rw [hψeq]; exact mul_pos hθ (Real.rpow_pos_of_pos pn.aPrev_pos _)
  have hψle : pn.psi0 ≤ 1 / 100 := by
    rw [hψeq]
    exact (mul_le_mul_of_nonneg_left (sfR_book_aux_rpow_anti haLo0 hpa.1) hθ.le).trans
        (sfR_book_aux_psiHi_exp hk hSR hκ)
  have hγ : 0 < pn.gammaStar := by unfold LayerParams.gammaStar; positivity
  refine ⟨hψpos, hψle, hγ, ?_⟩
  unfold LayerParams.gammaStar
  rw [mul_div_assoc', le_div_iff₀ hψpos]; linarith

end Chain
end Tower
end EulerBlowup.Ring
