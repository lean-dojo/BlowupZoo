/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Evolution.MemberRuns.OverTilt
import CAS.CEGA
import BoussinesqBlowup.StageStep.NextStage.StageFamily.Uniqueness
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
# The recorded run solves the tower system

The recorded partial run of a ring stage solves the tower system on its history
(`local_step_aux_histRows`): the phase jets, the Jacobians and the amplitude propagators have the
derivatives the system prescribes. Before its entry time every piece of a raw ring layer vanishes,
and the fields, nodes and weighted velocities built from the history are the recorded ones. On the
stage interval the derivative of ψ is the rate `rateMap` of the steering law
(`local_step_aux_lawIdent`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer BoussinesqBlowup.ReducedSystem
open BoussinesqBlowup.Evolution.Tower (PhaseData PhaseBox slowOf svOf)

/-- If ψ is smooth on `[0, t₀]`, differentiable at `t₀` and zero near 0, its derivative is a
derivative within `[0, t₀]` at every point. -/
private theorem local_step_aux_histRows_s_pot_7_aux_psi {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : Tower.TowerData g κc Pr)
    (t₀ : ℝ) (ht₀ : 0 < t₀) (hcd : ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 t₀))
    (hend : DifferentiableAt ℝ T'.pl.ψ t₀)
    (w : ℝ) (hw : 0 < w) (hzero : ∀ s ∈ Icc 0 w, T'.pl.ψ s = 0) :
    ∀ t ∈ Icc 0 t₀, HasDerivWithinAt T'.pl.ψ (deriv T'.pl.ψ t) (Icc 0 t₀) t := by
  intro t ht
  have hU : UniqueDiffOn ℝ (Icc 0 t₀) := uniqueDiffOn_Icc ht₀
  have hdw : HasDerivWithinAt T'.pl.ψ (derivWithin T'.pl.ψ (Icc 0 t₀) t) (Icc 0 t₀) t :=
    ((hcd.differentiableOn (by simp)) t ht).hasDerivWithinAt
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    have hzero' : ∀ s ∈ Icc 0 (min t₀ w), T'.pl.ψ s = 0 :=
      fun s hs ↦ hzero s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
    have hev : T'.pl.ψ =ᶠ[𝓝[Icc 0 t₀] 0] fun _ ↦ (0 : ℝ) := by
      have hmem : Icc 0 (min t₀ w) ∈ 𝓝[Icc 0 t₀] (0 : ℝ) :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Icc 0 t₀) (Iio_mem_nhds (lt_min ht₀ hw)))
          fun y hy ↦ ⟨hy.1.1, (le_min hy.1.2 (le_of_lt (lt_of_lt_of_le hy.2 (min_le_right _ _))))⟩
      exact Filter.eventually_of_mem hmem fun s hs ↦ hzero' s hs
    have h00 : HasDerivWithinAt T'.pl.ψ 0 (Icc 0 t₀) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Icc 0 t₀) (0 : ℝ)).congr_of_eventuallyEq hev
        (hzero' 0 ⟨le_rfl, le_min ht₀.le hw.le⟩)
    have hd0 : deriv T'.pl.ψ 0 = 0 := by
      by_cases hd : DifferentiableAt ℝ T'.pl.ψ 0
      · exact (hU.uniqueDiffWithinAt (x := 0) ⟨le_rfl, ht₀.le⟩).eq_deriv _
            hd.hasDerivAt.hasDerivWithinAt h00
      · exact deriv_zero_of_not_differentiableAt hd
    rw [hd0]; exact h00
  · rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst h1
      rw [← hend.derivWithin (hU.uniqueDiffWithinAt ht)]; exact hdw
    · have hda : DifferentiableAt ℝ T'.pl.ψ t :=
        (hcd.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds h0 h1)
      rw [← hda.derivWithin (hU.uniqueDiffWithinAt ht)]; exact hdw

/-- The fundamental theorem of calculus within `[0, b]` for a continuous integrand. -/
private theorem local_step_aux_histRows_s_pot_7_aux_ftc {f : ℝ → ℝ} {b t : ℝ}
    (hf : ContinuousOn f (Icc 0 b)) (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (f t) (Icc 0 b) t := by
  have : Fact (t ∈ Icc 0 b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := t)
    ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (s := Icc 0 b) (t := Icc 0 b)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf.continuousWithinAt ht)

/-- The solution operator started from a presentation whose `(l, q)` coefficients vanish at time `s`
keeps those coefficients zero. -/
private theorem local_step_aux_histRows_s_pot_7_aux_solOp0 {M : ℕ} (Bp : Layer.Background) (κ N : ℝ)
    (D : Evolution.KinData M) (s t : ℝ)
    (P : Layer.Pres2) (l : ℕ) (q : Fin 2) (hθ : ∀ y, P.th.g l q s y = 0)
    (hω : ∀ y, P.om.g l q s y = 0) (x : R2) :
    (Evolution.Raw.solOp Bp κ D N s P).th.g l q t x = 0 ∧
    (Evolution.Raw.solOp Bp κ D N s P).om.g l q t x = 0 := by
  have hc1 : ∀ y, P.th.coef l q s y = 0 := fun y ↦ by
    unfold Analysis.Pres.coef; split_ifs <;> simp [hθ y]
  have hc2 : ∀ y, P.om.coef l q s y = 0 := fun y ↦ by
    unfold Analysis.Pres.coef; split_ifs <;> simp [hω y]
  simp [Evolution.Raw.solOp, Evolution.Raw.solOpPair, hc1, hc2]

/-- Before the entry time every piece of a raw ring layer vanishes, provided the passed-on errors
vanish whenever the pieces do. -/
private theorem local_step_aux_histRows_s_pot_7_aux_piecesLe (Pr : Profiles) (p : LayerParams)
    {g : RingGeom} (B : BgR g) (κc : ℝ)
    (D : Evolution.KinData p.M) (Nprev : ℝ) (hN : 0 ≤ Nprev)
    (hFt : ∀ (Z : ℕ → Layer.Pres2) (j : ℕ) (s : ℝ),
      (∀ (i : ℕ) (l : ℕ) (q : Fin 2) (x : R2), (Z i).th.g l q s x = 0 ∧ (Z i).om.g l q s x = 0) →
      ∀ (l : ℕ) (q : Fin 2) (x : R2), (Raw.Def46r.Ft B κc D p.N Z j).th.g l q s x = 0 ∧
        (Raw.Def46r.Ft B κc D p.N Z j).om.g l q s x = 0) :
    ∀ (j i : ℕ) (t : ℝ), t ≤ B.tIn → ∀ (l : ℕ) (q : Fin 2) (x : R2),
      (Raw.pieceFam Pr p B κc D Nprev j i).th.g l q t x = 0 ∧
      (Raw.pieceFam Pr p B κc D Nprev j i).om.g l q t x = 0 := by
  intro j
  induction j with
  | zero => intro i t _ l q x; exact ⟨rfl, rfl⟩
  | succ j ih =>
    intro i t ht l q x
    simp only [Raw.pieceFam]
    split_ifs with h1 h2 h3
    · exact ih i t ht l q x
    · have hr : Raw.ramp Pr B Nprev t = 0 := by
        change Pr.wb (Nprev * (t - B.toBackground.tIn)) = 0
        exact Pr.hw.zero _ (mul_nonpos_of_nonneg_of_nonpos hN (by change t - B.tIn ≤ 0; linarith))
      constructor
      · change Raw.ramp Pr B Nprev t * _ = 0
        rw [hr, zero_mul]
      · change Raw.ramp Pr B Nprev t * _ = 0
        rw [hr, zero_mul]
    · have hint : ∀ s ∈ uIcc B.toBackground.tIn t,
          (Evolution.Raw.solOp B.toBackground κc D p.N s
              (Layer.Pres2.neg (Raw.Def46r.Ft B κc D p.N
                (Raw.pieceFam Pr p B κc D Nprev j) j))).th.g l
                q t x = 0 ∧
          (Evolution.Raw.solOp B.toBackground κc D p.N s
              (Layer.Pres2.neg (Raw.Def46r.Ft B κc D p.N
                (Raw.pieceFam Pr p B κc D Nprev j) j))).om.g l
                q t x = 0 := by
        intro s hs
        have hs' : s ≤ B.tIn := by
          rw [uIcc_of_ge (show t ≤ B.toBackground.tIn from ht)] at hs; exact hs.2
        have hZ := fun i l' q' y ↦ ih i s hs' l' q' y
        have hF := hFt (Raw.pieceFam Pr p B κc D Nprev j) j s hZ
        refine local_step_aux_histRows_s_pot_7_aux_solOp0 B.toBackground κc p.N D s t _ l q
            (fun y ↦ ?_) (fun y ↦ ?_) x
        · change -(Raw.Def46r.Ft B κc D p.N (Raw.pieceFam Pr p B κc D Nprev j) j).th.g l q s y = 0
          rw [(hF l q y).1, neg_zero]
        · change -(Raw.Def46r.Ft B κc D p.N (Raw.pieceFam Pr p B κc D Nprev j) j).om.g l q s y = 0
          rw [(hF l q y).2, neg_zero]
      constructor
      · change (∫ s in B.toBackground.tIn..t, (Evolution.Raw.solOp B.toBackground κc D p.N s
            (Layer.Pres2.neg (Raw.Def46r.Ft B κc D p.N
              (Raw.pieceFam Pr p B κc D Nprev j) j))).th.g l q
              t x) = 0
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun s hs ↦ (hint s hs).1)]
        exact intervalIntegral.integral_zero
      · change (∫ s in B.toBackground.tIn..t, (Evolution.Raw.solOp B.toBackground κc D p.N s
            (Layer.Pres2.neg (Raw.Def46r.Ft B κc D p.N
              (Raw.pieceFam Pr p B κc D Nprev j) j))).om.g l q
              t x) = 0
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun s hs ↦ (hint s hs).2)]
        exact intervalIntegral.integral_zero
    · exact ⟨rfl, rfl⟩

/-- Before the entry time the raw layer swirl, vorticity pieces, mean correction and corrected
vorticity are zero. -/
private theorem local_step_aux_histRows_s_pot_7_aux_layerLe (Pr : Profiles) (p : LayerParams)
    {g : RingGeom} (χ₀ : R2 → ℝ)
    (B : BgR g) (κc : ℝ) (D : Evolution.KinData p.M) (Nprev : ℝ) (hN : 0 ≤ Nprev)
    (hFt : ∀ (Z : ℕ → Layer.Pres2) (j : ℕ) (s : ℝ),
      (∀ (i : ℕ) (l : ℕ) (q : Fin 2) (x : R2), (Z i).th.g l q s x = 0 ∧ (Z i).om.g l q s x = 0) →
      ∀ (l : ℕ) (q : Fin 2) (x : R2), (Raw.Def46r.Ft B κc D p.N Z j).th.g l q s x = 0 ∧
        (Raw.Def46r.Ft B κc D p.N Z j).om.g l q s x = 0)
    (t : ℝ) (ht : t ≤ B.tIn) :
    Raw.GamLayer Pr p B κc D Nprev t = 0 ∧ Raw.omPieces Pr p B κc D Nprev t = 0 ∧
    Raw.corrCoeff Pr p B κc D Nprev t = 0 ∧
      Raw.omLayer Pr p χ₀ B κc D Nprev t = 0 := by
  have hP := fun i ↦ local_step_aux_histRows_s_pot_7_aux_piecesLe Pr p B κc D Nprev hN hFt i i t ht
  have h1 : Raw.GamLayer Pr p B κc D Nprev t = 0 := by
    funext x
    change (∑ j ∈ Finset.range (p.M + 1),
        Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B κc D Nprev j) t x) = 0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    unfold Layer.Pres2.realTh
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    rw [show Raw.piece Pr p B κc D Nprev j = Raw.pieceFam Pr p B κc D Nprev j j from rfl,
        (hP j l q x).1, zero_mul]
  have h2 : Raw.omPieces Pr p B κc D Nprev t = 0 := by
    funext x
    change (∑ j ∈ Finset.range (p.M + 1),
        Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j) t x) = 0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    unfold Layer.Pres2.realOm
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    rw [show Raw.piece Pr p B κc D Nprev j = Raw.pieceFam Pr p B κc D Nprev j j from rfl,
        (hP j l q x).2, zero_mul]
  have h3 : Raw.corrCoeff Pr p B κc D Nprev t = 0 := by
    change -(∫ x, Raw.omPieces Pr p B κc D Nprev t x) = 0
    rw [h2]; simp
  refine ⟨h1, h2, h3, ?_⟩
  funext x
  change Raw.omPieces Pr p B κc D Nprev t x + Raw.corrCoeff Pr p B κc D Nprev t * χ₀ x = 0
  rw [h2, h3]; simp

/-- The fields built from the history at layer `n + 1` are the recorded layer fields shifted to the
recorded node. -/
private theorem local_step_aux_histRows_s_pot_7_aux_fields {g : RingGeom} {κc : ℝ}
    {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ : ℝ)
    (hA : T.AgreesUpTo T' k) (hB' : T'.BaseOKRing Cg b)
    (hSF : StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ)
    (hcocy : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₀, ∀ t' ∈ Icc (T'.pl.tIn m) t₀,
      IsUnit (T'.pl.Phi m s (T'.pl.tIn m)) ∧
      T'.pl.Phi m t' s = (T'.pl.Phi m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Phi m s (T'.pl.tIn m))) ∧
      IsUnit (T'.pl.Rhat m s (T'.pl.tIn m)) ∧
      T'.pl.Rhat m t' s = (T'.pl.Rhat m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Rhat m s (T'.pl.tIn m))))
    (L : ℕ) (hL : L ≤ k + 1)
    (hvSt : ∀ s ∈ Icc 0 t₀, ∀ y, T'.vSt s y =
      vStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') s y ∧
      T'.omSt s y = omStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera)
        (rateHist T') s y)
    (hRR : ∀ m, 1 ≤ m → m ≤ L → RunRealised Kop Pr (recipeOps g Pr κc χ₀ hχ) T' m t₀ Γ.box.Tera) :
    ∀ n, n + 1 ≤ L →
      (∀ s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn (n + 1)) t₀,
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (n + 1)).U s =
          (runBgR Pr T' (n + 1) Γ.box.Tera).U s ∧
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (n + 1)).Th s =
          (runBgR Pr T' (n + 1) Γ.box.Tera).Th s ∧
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (n + 1)).Om s =
          (runBgR Pr T' (n + 1) Γ.box.Tera).Om s ∧
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (n + 1)).xc s =
          T'.node (n + 1) s ∧
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (n + 1)).xcdot s =
          (runBgR Pr T' (n + 1) Γ.box.Tera).xcdot s) ∧
      (∀ s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn (n + 1)) t₀,
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (n + 1)).Gam s =
            fun x ↦ T'.pl.θL (n + 1) s (x + T'.nodeRel (n + 1) s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (n + 1)).om s =
            fun x ↦ T'.pl.omL (n + 1) s (x + T'.nodeRel (n + 1) s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (n + 1)).v s =
            fun x ↦ T'.pl.uL (n + 1) s (x + T'.nodeRel (n + 1) s))) := by
  set F := frameOf T b k pn Γ.box.Tera
  set Z : ℝ → E F := historyOf T T' b k pn Γ.box.Tera
  have hFOK := hSF.frameOK
  have htimes : ∀ m, m ≤ k → T'.pl.t m = T.pl.t m := fun m hm ↦ (hA.pl.times m hm).1
  have hFtIn : ∀ m, m ≤ k + 1 → F.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T.pl.tIn (min m (k + 1)) = T.pl.tIn m; rw [min_eq_left hm]
  have htIn' : ∀ m, m ≤ k + 1 → T'.pl.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T'.pl.t (m - 1) = T.pl.t (m - 1); exact htimes (m - 1) (by omega)
  have hP : ∀ m, 1 ≤ m → m ≤ L → F.P m = T'.pl.P m := by
    intro m hm1 hmL
    change (if m ≤ k then T.pl.P m else pn) = T'.pl.P m
    split_ifs with hmk
    · exact ((hA.pl.params m hmk).1).symm
    · have : m = k + 1 := by omega
      subst this; exact hSF.pn_eq.symm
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
        change T.pl.t (m - 1) ≤ T.pl.t k
        have h1 := hFOK.tIn_mono m (k + 1) hmk
        rw [hFtIn m hmk, hFtIn (k + 1) le_rfl] at h1
        exact h1
      have hX := ((hA.pl.fields (m - 1) (by omega) (T.pl.tIn m) hle).2.2.2).symm
      rw [htIn' m hmk, hX]
  have ht0 : 0 ≤ F.tIn 1 := (hFOK.tIn_mem 1 (by omega)).1
  have hle : ∀ m, m ≤ L → F.tIn m ≤ t₀ := fun m hm ↦ hSF.histOK.tIn_le m (hm.trans hL)
  have hreads := fun s ↦ historyOf_reads_fields Pr T T' b k pn Γ.box.Tera s
  refine history_fields F Kop Pr (recipeOps g Pr κc χ₀ hχ) T' b t₀ Z (rateHist T') L hL
    hA.pl.base.symm rfl hB'.GamBar_eq hP htIn hfr ht0 hFOK.tIn_mono hle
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

/-- The velocity field built from the history is the recorded layer velocity, the history nodes are
the recorded nodes, and the recorded layer velocity vanishes at its entry time. -/
private theorem local_step_aux_histRows_s_pot_7_aux_vfield {g : RingGeom} {κc : ℝ}
    {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ : ℝ)
    (hA : T.AgreesUpTo T' k) (hB' : T'.BaseOKRing Cg b)
    (hSF : StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ)
    (hcocy : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₀, ∀ t' ∈ Icc (T'.pl.tIn m) t₀,
      IsUnit (T'.pl.Phi m s (T'.pl.tIn m)) ∧
      T'.pl.Phi m t' s = (T'.pl.Phi m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Phi m s (T'.pl.tIn m))) ∧
      IsUnit (T'.pl.Rhat m s (T'.pl.tIn m)) ∧
      T'.pl.Rhat m t' s = (T'.pl.Rhat m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Rhat m s (T'.pl.tIn m))))
    (hvSt : ∀ s ∈ Icc 0 t₀, ∀ y, T'.vSt s y =
      vStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') s y ∧
      T'.omSt s y = omStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera)
        (rateHist T') s y)
    (hreal : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.RealisedAtRing Kop χ₀ m t₀) (hNK : T'.NodeKinematics k t₀)
    (hFt : ∀ (p : LayerParams) (B : BgR g) (D : Evolution.KinData p.M) (Z : ℕ → Layer.Pres2)
      (j : ℕ) (s : ℝ),
      (∀ (i : ℕ) (l : ℕ) (q : Fin 2) (x : R2), (Z i).th.g l q s x = 0 ∧ (Z i).om.g l q s x = 0) →
      ∀ (l : ℕ) (q : Fin 2) (x : R2), (Raw.Def46r.Ft B κc D p.N Z j).th.g l q s x = 0 ∧
        (Raw.Def46r.Ft B κc D p.N Z j).om.g l q s x = 0)
    (n : ℕ) (hn : n < k + 1) (t : ℝ) (ht : t ∈ Icc 0 t₀) :
    (t ≤ T.pl.tIn (n + 1) →
      (fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera)
        (rateHist T') (n + 1)).v t = fun _ ↦ 0) ∧
    (T.pl.tIn (n + 1) < t →
      (fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') (n + 1)).v t = fun x ↦ T'.pl.uL (n + 1) t (x + T'.nodeRel (n + 1) t)) ∧
    (T.pl.tIn (n + 1) ≤ t → nodeN (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera)
      (n + 1) t = T'.node (n + 1) t) ∧
    (T.pl.tIn (n + 1) ≤ t₀ → ∀ x, T'.pl.uL (n + 1) (T.pl.tIn (n + 1)) x = 0) := by
  set F := frameOf T b k pn Γ.box.Tera
  set Z : ℝ → E F := historyOf T T' b k pn Γ.box.Tera
  have hFk : F.k = k := rfl
  have hnF : n < F.k + 1 := by rw [hFk]; exact hn
  have hFOK := hSF.frameOK
  have htimes : ∀ m, m ≤ k → T'.pl.t m = T.pl.t m := fun m hm ↦ (hA.pl.times m hm).1
  have hFtIn : ∀ m, m ≤ k + 1 → F.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T.pl.tIn (min m (k + 1)) = T.pl.tIn m; rw [min_eq_left hm]
  have htIn' : ∀ m, m ≤ k + 1 → T'.pl.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T'.pl.t (m - 1) = T.pl.t (m - 1); exact htimes (m - 1) (by omega)
  have hτ : t₀ ≤ Γ.box.Tera := by linarith [hSF.room, hSF.r_pos]
  obtain ⟨hf1, -, -, -, -, -, htInb, -, -⟩ :=
    history_fields_succ_aux F Kop Pr (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') n hnF
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_, fun hle ↦ ?_, fun hle x ↦ ?_⟩
  · have hN : 0 ≤ F.Nof n := by
      unfold Frame.Nof
      split_ifs
      · exact hFOK.N0_pos.le
      · unfold LayerParams.N; exact (Real.exp_pos _).le
    have htB : t ≤ (bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (n + 1)).tIn := by
      grind
    have hom := (local_step_aux_histRows_s_pot_7_aux_layerLe Pr (F.P (n + 1)) χ₀
      (bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (n + 1)) κc
        (kinOf F Z ⟨n, hnF⟩) (F.Nof n) hN
      (hFt (F.P (n + 1)) _ _) t htB).2.2.2
    rw [hf1]
    funext x
    change KN Kop (nodeN F Z (n + 1) t) (Raw.omLayer Pr (F.P (n + 1)) χ₀
      (bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (n + 1)) κc (kinOf F Z ⟨n, hnF⟩)
        (F.Nof n) t) x = 0
    rw [hom]
    change Kop (fun y ↦ (0 : R2 → ℝ) (y - nodeN F Z (n + 1) t)) (nodeN F Z (n + 1) t + x) = 0
    rw [show (fun y ↦ (0 : R2 → ℝ) (y - nodeN F Z (n + 1) t)) = (0 : R2 → ℝ) from rfl,
      Layer.layer_vanishes_at_insertion_ring_s_cyl_8_aux_K0 hK]
    rfl
  · have hstrict : ∀ m, 1 ≤ m → m ≤ n + 1 → T'.pl.tIn m < t₀ := by
      intro m _ hm2
      have h1 := hFOK.tIn_mono m (n + 1) hm2
      rw [hFtIn m (by omega), hFtIn (n + 1) (by omega)] at h1
      rw [htIn' m (by omega)]
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hlt ht.2)
    have hRR : ∀ m, 1 ≤ m → m ≤ n + 1 →
        RunRealised Kop Pr (recipeOps g Pr κc χ₀ hχ) T' m t₀ Γ.box.Tera := by
      intro m hm1 hm2
      have hmk : m ≤ k + 1 := le_trans hm2 (Nat.succ_le_of_lt hn)
      have h0 : 0 ≤ T'.pl.tIn m := by
        rw [htIn' m hmk, ← hFtIn m hmk]; exact (hFOK.tIn_mem m (by rw [hFk]; exact hmk)).1
      have hok : ∀ s ∈ Icc (T'.pl.tIn m) t₀, g.NodeOK (T'.node m s) := fun s hs ↦ by
        have h :=
          (hSF.mem s ⟨h0.trans hs.1, hs.2⟩ (Metric.mem_closedBall_self hSF.r_pos.le)).2.2.2.2.1 ⟨m,
              by change m < k + 2; omega⟩
        have e := (historyOf_reads_fields Pr T T' b k pn Γ.box.Tera s).2.2.2.2.1 ⟨m,
            by show m < k + 2; omega⟩
        have h' : g.NodeOK (T'.node m (max s (T.pl.tIn m))) := (congrArg g.NodeOK e).mp h
        rwa [max_eq_left (show T.pl.tIn m ≤ s by rw [← htIn' m hmk]; exact hs.1)] at h'
      obtain ⟨hκ27, hrad27, hvc27⟩ :=
        runRealised_of_realisedAtRing_aux_inputs Pr Cg b T' hB' k t₀ hNK m hmk t₀ le_rfl hok
      exact (runRealised_of_realisedAtRing Kop Pr χ₀ hχ T' m t₀ Γ.box.Tera (hstrict m hm1 hm2).le hτ
        (fun s hs ↦ hNK.nodes m hmk s hs (h0.trans hs.1)) hκ27 h0 hrad27 hvc27 (hreal m hm1 hmk)).1
    have hW :=
      (local_step_aux_histRows_s_pot_7_aux_fields Cg Kop χ₀ hχ T T' b k pn c Γ t₀ hA hB'
          hSF hcocy (n + 1)
      (by omega) hvSt hRR n le_rfl).2 t ⟨by rw [hFtIn (n + 1) (by omega)]; exact hlt.le, ht.2⟩
    exact hW.2.2
  · unfold nodeN
    rw [dite_eq_left (by rw [hFk]; omega)]
    change T'.node (n + 1) (max t (T.pl.tIn (n + 1))) = T'.node (n + 1) t
    rw [max_eq_left hle]
  · obtain ⟨R, -, -, -, hu, -⟩ := hreal (n + 1) (by omega) (by omega)
    have htin : T'.pl.tIn (n + 1) ∈ Icc (T'.pl.tIn (n + 1)) t₀ :=
      ⟨le_rfl, by rw [htIn' (n + 1) (by omega)]; exact hle⟩
    have hv :=
      (Layer.layer_vanishes_at_insertion_ring Kop hK Pr (T'.pl.P (n + 1)) R
          (T'.pl.N (n + 1 - 1)) χ₀).2.2.2.2
    rw [← htIn' (n + 1) (by omega), hu _ htin x]
    change Layer.vLayer Kop Pr (T'.pl.P (n + 1)) R (T'.pl.N (n + 1 - 1)) χ₀ (T'.nbg (n + 1) t₀).tIn
      (x - T'.nodeRel (n + 1) (T'.pl.tIn (n + 1))) = 0
    rw [hv]; rfl

/-- The weighted layer velocity at the centre built from the history is the sum of the recorded
layer velocities at the centre times the centre weights `cwt`. -/
private theorem local_step_aux_histRows_s_pot_7_aux_sumW {g : RingGeom} {κc : ℝ}
    {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ : ℝ)
    (hA : T.AgreesUpTo T' k) (hB' : T'.BaseOKRing Cg b)
    (hSF : StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ)
    (hcocy : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₀, ∀ t' ∈ Icc (T'.pl.tIn m) t₀,
      IsUnit (T'.pl.Phi m s (T'.pl.tIn m)) ∧
      T'.pl.Phi m t' s = (T'.pl.Phi m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Phi m s (T'.pl.tIn m))) ∧
      IsUnit (T'.pl.Rhat m s (T'.pl.tIn m)) ∧
      T'.pl.Rhat m t' s = (T'.pl.Rhat m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Rhat m s (T'.pl.tIn m))))
    (hvSt : ∀ s ∈ Icc 0 t₀, ∀ y, T'.vSt s y =
      vStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') s y ∧
      T'.omSt s y = omStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera)
        (rateHist T') s y)
    (hreal : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.RealisedAtRing Kop χ₀ m t₀) (hNK : T'.NodeKinematics k t₀)
    (hFt : ∀ (p : LayerParams) (B : BgR g) (D : Evolution.KinData p.M) (Z : ℕ → Layer.Pres2)
      (j : ℕ) (s : ℝ),
      (∀ (i : ℕ) (l : ℕ) (q : Fin 2) (x : R2), (Z i).th.g l q s x = 0 ∧ (Z i).om.g l q s x = 0) →
      ∀ (l : ℕ) (q : Fin 2) (x : R2), (Raw.Def46r.Ft B κc D p.N Z j).th.g l q s x = 0 ∧
        (Raw.Def46r.Ft B κc D p.N Z j).om.g l q s x = 0)
    (t : ℝ) (ht : t ∈ Icc 0 t₀) :
    UltAtW (frameOf T b k pn Γ.box.Tera) (Tower.TowerData.cwt T') (historyOf T T' b k pn Γ.box.Tera)
      (rateHist T') ((frameOf T b k pn Γ.box.Tera).k + 2)
        (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') ((frameOf T b k pn Γ.box.Tera).k + 2)) t (xcOf (frameOf T b k pn Γ.box.Tera)
            (historyOf T T' b k pn Γ.box.Tera) t) =
      ∑ m ∈ Finset.range (k + 2), (if T'.pl.tIn m ≤ t then T'.cwt m t • T'.pl.uL m t 0 else 0) := by
  set F := frameOf T b k pn Γ.box.Tera
  set Z : ℝ → E F := historyOf T T' b k pn Γ.box.Tera
  have hFk : F.k = k := rfl
  have htimes : ∀ m, m ≤ k → T'.pl.t m = T.pl.t m := fun m hm ↦ (hA.pl.times m hm).1
  have htIn' : ∀ m, m ≤ k + 1 → T'.pl.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T'.pl.t (m - 1) = T.pl.t (m - 1); exact htimes (m - 1) (by omega)
  have ht00 : T.pl.tIn 0 = 0 := by
    change T.pl.t (0 - 1) = 0
    rw [show (0 : ℕ) - 1 = 0 from rfl, ← htimes 0 (Nat.zero_le _)]; exact hB'.t_zero
  have hxc : xcOf F Z t = T'.xc t := rfl
  have hV := fun n hn ↦ local_step_aux_histRows_s_pot_7_aux_vfield Cg Kop hK χ₀ hχ T T' b k pn c Γ
      t₀ hA hB' hSF hcocy
    hvSt hreal hNK hFt n hn t ht
  unfold UltAtW
  rw [vStAt_centre, zero_add, hFk, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fieldsUpTo_apply]
  change T'.cwt i.val t • (fieldOf F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') i.val).v t
      (xcOf F Z t - nodeN F Z i.val t) =
    if T'.pl.tIn i.val ≤ t then T'.cwt i.val t • T'.pl.uL i.val t 0 else 0
  rcases Nat.eq_zero_or_eq_succ_pred i.val with h0 | hs
  · rw [h0, ite_eq_left (by rw [htIn' 0 (by omega), ht00]; exact ht.1)]
    have hb :=
      (baseLF_eq_base F Kop Pr (recipeOps g Pr κc χ₀ hχ) T' b Cg hB' Z (rateHist T')
          hA.pl.base.symm rfl t ht.1
      rfl rfl rfl rfl
        (by change T'.node 0 (max t (T.pl.tIn 0)) = T'.node 0 t; rw [ht00, max_eq_left ht.1])).2.2
    rw [hb]
    have hnd : nodeN F Z 0 t = T'.node 0 t := by
      unfold nodeN; rw [dite_eq_left (by omega)]
      change T'.node 0 (max t (T.pl.tIn 0)) = T'.node 0 t; rw [ht00, max_eq_left ht.1]
    change T'.cwt 0 t • T'.pl.uL 0 t (xcOf F Z t - nodeN F Z 0 t + T'.nodeRel 0 t) =
        T'.cwt 0 t • T'.pl.uL 0 t 0
    rw [hnd, hxc]; unfold Tower.TowerData.nodeRel; congr 2; abel
  · set n := i.val.pred
    have hnk : n < k + 1 := by have := i.isLt; omega
    rw [hs]
    obtain ⟨hbefore, hafter, hnode, hins⟩ := hV n hnk
    rcases lt_trichotomy t (T.pl.tIn (n + 1)) with hlt | heq | hgt
    · rw [hbefore hlt.le, smul_zero,
          ite_eq_right (by rw [htIn' (n + 1) (by omega)]; exact not_le.mpr hlt)]
    · rw [hbefore heq.le, smul_zero, ite_eq_left (by rw [htIn' (n + 1) (by omega)]; exact heq.ge)]
      change (0 : R2) = T'.cwt (n + 1) t • T'.pl.uL (n + 1) t 0
      rw [heq, hins (heq ▸ ht.2) 0, smul_zero]
    · rw [hafter hgt, ite_eq_left (by rw [htIn' (n + 1) (by omega)]; exact hgt.le)]
      change T'.cwt (n + 1) t • T'.pl.uL (n + 1) t (xcOf F Z t - nodeN F Z (n + 1) t +
          T'.nodeRel (n + 1) t) = T'.cwt (n + 1) t • T'.pl.uL (n + 1) t 0
      rw [hnode hgt.le, hxc]; unfold Tower.TowerData.nodeRel; congr 2; abel

/-- The flow of the older layers at node `j`, built from the history, is the recorded velocity `Vlt`
at that node. -/
private theorem local_step_aux_histRows_s_pot_7_aux_sumNode {g : RingGeom} {κc : ℝ}
    {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ : ℝ)
    (hA : T.AgreesUpTo T' k) (hB' : T'.BaseOKRing Cg b)
    (hSF : StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ)
    (hcocy : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn m) t₀, ∀ t' ∈ Icc (T'.pl.tIn m) t₀,
      IsUnit (T'.pl.Phi m s (T'.pl.tIn m)) ∧
      T'.pl.Phi m t' s = (T'.pl.Phi m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Phi m s (T'.pl.tIn m))) ∧
      IsUnit (T'.pl.Rhat m s (T'.pl.tIn m)) ∧
      T'.pl.Rhat m t' s = (T'.pl.Rhat m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Rhat m s (T'.pl.tIn m))))
    (hvSt : ∀ s ∈ Icc 0 t₀, ∀ y, T'.vSt s y =
      vStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') s y ∧
      T'.omSt s y = omStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera)
        (rateHist T') s y)
    (hreal : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.RealisedAtRing Kop χ₀ m t₀) (hNK : T'.NodeKinematics k t₀)
    (hFt : ∀ (p : LayerParams) (B : BgR g) (D : Evolution.KinData p.M) (Z : ℕ → Layer.Pres2)
      (j : ℕ) (s : ℝ),
      (∀ (i : ℕ) (l : ℕ) (q : Fin 2) (x : R2), (Z i).th.g l q s x = 0 ∧ (Z i).om.g l q s x = 0) →
      ∀ (l : ℕ) (q : Fin 2) (x : R2), (Raw.Def46r.Ft B κc D p.N Z j).th.g l q s x = 0 ∧
        (Raw.Def46r.Ft B κc D p.N Z j).om.g l q s x = 0)
    (j : ℕ) (hj : j ≤ k + 1) (t : ℝ) (ht : t ∈ Icc 0 t₀) (htj : T.pl.tIn j ≤ t) :
    UltAt (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) (rateHist T') j
        (fieldsUpTo (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera)
          (rateHist T') j) t (nodeN (frameOf T b k pn Γ.box.Tera)
            (historyOf T T' b k pn Γ.box.Tera) j t) =
      T'.Vlt j t (T'.nodeRel j t) := by
  set F := frameOf T b k pn Γ.box.Tera
  set Z : ℝ → E F := historyOf T T' b k pn Γ.box.Tera
  have hFk : F.k = k := rfl
  have hFOK := hSF.frameOK
  have htimes : ∀ m, m ≤ k → T'.pl.t m = T.pl.t m := fun m hm ↦ (hA.pl.times m hm).1
  have hFtIn : ∀ m, m ≤ k + 1 → F.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T.pl.tIn (min m (k + 1)) = T.pl.tIn m; rw [min_eq_left hm]
  have ht00 : T.pl.tIn 0 = 0 := by
    change T.pl.t (0 - 1) = 0
    rw [show (0 : ℕ) - 1 = 0 from rfl, ← htimes 0 (Nat.zero_le _)]; exact hB'.t_zero
  have hV := fun n hn ↦ local_step_aux_histRows_s_pot_7_aux_vfield Cg Kop hK χ₀ hχ T T' b k pn c Γ
      t₀ hA hB' hSF hcocy
    hvSt hreal hNK hFt n hn t ht
  have hnj : nodeN F Z j t = T'.node j t := by
    unfold nodeN; rw [dite_eq_left (by rw [hFk]; omega)]
    change T'.node j (max t (T.pl.tIn j)) = T'.node j t; rw [max_eq_left htj]
  unfold UltAt Tower.TowerData.Vlt Tower.TowerData.vStS
  rw [hnj, ← (hvSt t ht _).1, Finset.sum_range (fun i ↦ T'.pl.uL i t (T'.nodeRel j t))]
  have exc : T'.xc t + T'.nodeRel j t = T'.node j t := by unfold Tower.TowerData.nodeRel; abel
  rw [exc]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fieldsUpTo_apply]
  change (fieldOf F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') i.val).v t
      (T'.node j t - nodeN F Z i.val t) =
    T'.pl.uL i.val t (T'.nodeRel j t)
  have hij : i.val < j := i.isLt
  have htIni : T.pl.tIn i.val ≤ t := by
    have h1 := hFOK.tIn_mono i.val j hij.le
    rw [hFtIn i.val (by omega), hFtIn j (by omega)] at h1
    exact h1.trans htj
  rcases Nat.eq_zero_or_eq_succ_pred i.val with h0 | hs
  · rw [h0]
    have hb :=
      (baseLF_eq_base F Kop Pr (recipeOps g Pr κc χ₀ hχ) T' b Cg hB' Z (rateHist T')
          hA.pl.base.symm rfl t ht.1
      rfl rfl rfl rfl
        (by change T'.node 0 (max t (T.pl.tIn 0)) = T'.node 0 t; rw [ht00, max_eq_left ht.1])).2.2
    rw [hb]
    have hnd : nodeN F Z 0 t = T'.node 0 t := by
      unfold nodeN; rw [dite_eq_left (by omega)]
      change T'.node 0 (max t (T.pl.tIn 0)) = T'.node 0 t; rw [ht00, max_eq_left ht.1]
    change T'.pl.uL 0 t (T'.node j t - nodeN F Z 0 t + T'.nodeRel 0 t) =
        T'.pl.uL 0 t (T'.nodeRel j t)
    rw [hnd]; unfold Tower.TowerData.nodeRel; congr 1; abel
  · set n := i.val.pred with hn
    have hnk : n < k + 1 := by omega
    rw [hs] at htIni ⊢
    obtain ⟨hbefore, hafter, hnode, hins⟩ := hV n hnk
    rcases eq_or_lt_of_le htIni with heq | hgt
    · rw [hbefore heq.ge]
      change (0 : R2) = T'.pl.uL (n + 1) t (T'.nodeRel j t)
      rw [← heq, hins (heq ▸ ht.2)]
    · rw [hafter hgt]
      change T'.pl.uL (n + 1) t (T'.node j t - nodeN F Z (n + 1) t + T'.nodeRel (n + 1) t) =
          T'.pl.uL (n + 1) t (T'.nodeRel j t)
      rw [hnode hgt.le]; unfold Tower.TowerData.nodeRel; congr 1; abel

/-- The node background follows the recorded node, and its derivative is the given node velocity. -/
private theorem local_step_aux_histRows_s_pot_7_aux_nbgVel {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : Tower.TowerData g κc Pr) (m : ℕ)
    (τ' : ℝ) (h0 : 0 ≤ T'.pl.tIn m) (hlt : T'.pl.tIn m < τ') (v : ℝ → R2)
    (hdiff : ∀ s ∈ Icc (T'.pl.tIn m) τ',
      HasDerivWithinAt (T'.node m) (v s) (Icc (T'.pl.tIn m) τ') s) :
    ∀ t ∈ Icc (T'.pl.tIn m) τ', (T'.nbg m τ').xc t = T'.node m t ∧
    derivWithin (T'.nbg m τ').xc (Ici 0) t = v t := by
  intro t ht
  set a := T'.pl.tIn m
  have hU := uniqueDiffOn_Icc hlt
  have hdv : ∀ s ∈ Icc a τ', derivWithin (T'.node m) (Icc a τ') s = v s :=
    fun s hs ↦ (hdiff s hs).derivWithin (hU s hs)
  have hX : ∀ s, (T'.nbg m τ').xc s = T'.node m (max (min s τ') a) +
      (s - max (min s τ') a) • derivWithin (T'.node m) (Icc a τ') (max (min s τ') a) := fun s ↦ rfl
  have hcl : ∀ s ∈ Icc a τ', max (min s τ') a = s := fun s hs ↦ by
    rw [min_eq_left hs.2, max_eq_left hs.1]
  have hXera : ∀ s ∈ Icc a τ', (T'.nbg m τ').xc s = T'.node m s := fun s hs ↦ by cas
  refine ⟨hXera t ht, ?_⟩
  have hAt : HasDerivAt (T'.nbg m τ').xc (v t) t := by
    have hL : HasDerivWithinAt (T'.nbg m τ').xc (v t) (Iic t) t := by
      rcases eq_or_lt_of_le ht.1 with hta | hta
      · have haff : ∀ s ∈ Iic t, (T'.nbg m τ').xc s = T'.node m t + (s - t) • v t := by grind
        have hlin : HasDerivWithinAt (fun s ↦ T'.node m t + (s - t) • v t) (v t) (Iic t) t := by
          have := ((hasDerivAt_id t).sub_const t).smul_const (v t)
          simpa using (this.const_add (T'.node m t)).hasDerivWithinAt
        exact hlin.congr (fun s hs ↦ haff s hs) (haff t self_mem_Iic)
      · have hsub : HasDerivWithinAt (T'.node m) (v t) (Iic t) t :=
          (hdiff t ht).mono_of_mem_nhdsWithin (by
            rw [mem_nhdsWithin]
            exact ⟨Ioi a, isOpen_Ioi, hta, fun s hs ↦ ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩⟩)
        have hev : (T'.nbg m τ').xc =ᶠ[𝓝[Iic t] t] T'.node m := by
          filter_upwards [inter_mem_nhdsWithin (Iic t) (Ioi_mem_nhds hta)] with s hs
          exact hXera s ⟨le_of_lt hs.2, le_trans hs.1 ht.2⟩
        exact hsub.congr_of_eventuallyEq hev (hXera t ht)
    have hR : HasDerivWithinAt (T'.nbg m τ').xc (v t) (Ici t) t := by
      rcases eq_or_lt_of_le ht.2 with htb | htb
      · have haff : ∀ s ∈ Ici t, (T'.nbg m τ').xc s = T'.node m t + (s - t) • v t := by grind
        have hlin : HasDerivWithinAt (fun s ↦ T'.node m t + (s - t) • v t) (v t) (Ici t) t := by
          have := ((hasDerivAt_id t).sub_const t).smul_const (v t)
          simpa using (this.const_add (T'.node m t)).hasDerivWithinAt
        exact hlin.congr (fun s hs ↦ haff s hs) (haff t self_mem_Ici)
      · have hsub : HasDerivWithinAt (T'.node m) (v t) (Ici t) t :=
          (hdiff t ht).mono_of_mem_nhdsWithin (by
            rw [mem_nhdsWithin]
            exact ⟨Iio τ', isOpen_Iio, htb, fun s hs ↦ ⟨le_trans ht.1 hs.2, le_of_lt hs.1⟩⟩)
        have hev : (T'.nbg m τ').xc =ᶠ[𝓝[Ici t] t] T'.node m := by
          filter_upwards [inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds htb)] with s hs
          exact hXera s ⟨le_trans ht.1 hs.1, le_of_lt hs.2⟩
        exact hsub.congr_of_eventuallyEq hev (hXera t ht)
    have := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    exact this
  exact hAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t (h0.trans ht.1))

/-- The amplitude propagator `Rtil` of a node recipe solves its linear equation with the generator
`ampGenRing` scaled by the conjugation factor `c = exp (imu)`. -/
private theorem local_step_aux_histRows_s_pot_7_aux_RtilW {g : RingGeom} {κ : ℝ} {M : ℕ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (t c : ℝ) (htin : B.tIn ∈ Icc B.tIn B.τ)
    (ht : t ∈ Icc B.tIn B.τ)
    (himu : HasDerivWithinAt B.imu (B.mu t) (Icc B.tIn B.τ) t) (hc : Real.exp (B.imu t) = c) :
    HasDerivWithinAt (fun s ↦ R.Rtil s B.tIn)
      ((Layer.ampGenRing (B.sigma κ * R.ad t * c) (B.sigma κ * R.bd t * c⁻¹) 0).comp
        (R.Rtil t B.tIn))
        (Icc B.tIn B.τ) t := by
  have hc0 : c ≠ 0 := by rw [← hc]; exact (Real.exp_pos _).ne'
  set P0 : R2 →L[ℝ] R2 := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) with hP0
  set Q1 : R2 →L[ℝ] R2 := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1) with hQ1
  set Dp : R2 →L[ℝ] R2 := P0 + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight
      (Real.exp (B.imu B.tIn) • e 1)
  have hRt : ∀ s, R.Rtil s B.tIn =
      (P0 + Real.exp (-B.imu s) • Q1).comp ((R.Rhat s B.tIn).comp Dp) := fun s ↦ by
    change ((EuclideanSpace.proj (0 : Fin 2)).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2)).smulRight (Real.exp (-B.imu s) • e 1)).comp
          ((R.Rhat s B.tIn).comp _) = _
    rw [Layer.Rtil_prop_aux_E1]
  have hN : HasDerivWithinAt (fun s ↦ (R.Rhat s B.tIn).comp Dp)
      (((Layer.ampGenRing (B.sigma κ * R.ad t) (B.sigma κ * R.bd t) (B.mu t)).comp
        (R.Rhat t B.tIn)).comp Dp) (Icc B.tIn B.τ) t := by
    have h := R.prop.eqn B.tIn htin t ht
    exact h.clm_comp (hasDerivWithinAt_const t _ Dp) |>.congr_deriv (by simp)
  have hD : HasDerivWithinAt (fun s ↦ P0 + Real.exp (-B.imu s) • Q1)
      ((-(B.mu t) * Real.exp (-B.imu t)) • Q1) (Icc B.tIn B.τ) t := by
    have h1 : HasDerivWithinAt (fun s ↦ Real.exp (-B.imu s)) (Real.exp (-B.imu t) * -(B.mu t))
        (Icc B.tIn B.τ) t := himu.neg.exp
    have h2 := (h1.smul_const Q1).const_add P0
    exact h2.congr_deriv (by ring_nf)
  have hprod := hD.clm_comp hN
  have heq : (fun s ↦ (P0 + Real.exp (-B.imu s) • Q1).comp ((R.Rhat s B.tIn).comp Dp)) = fun s ↦
      R.Rtil s B.tIn :=
    funext fun s ↦ (hRt s).symm
  rw [heq] at hprod
  refine hprod.congr_deriv ?_
  have hexp : Real.exp (-B.imu t) = c⁻¹ := by rw [Real.exp_neg, hc]
  rw [hRt t, hexp]
  have halg := run_solvesStagePre_aux_conjAlg (B.sigma κ * R.ad t)
      (B.sigma κ * R.bd t) (B.mu t) c hc0
  rw [show (-(B.mu t) * c⁻¹) = -(B.mu t * c⁻¹) by ring]
  calc ((-(B.mu t * c⁻¹)) • Q1).comp ((R.Rhat t B.tIn).comp Dp) +
        (P0 + c⁻¹ • Q1).comp
          (((Layer.ampGenRing (B.sigma κ * R.ad t) (B.sigma κ * R.bd t) (B.mu t)).comp
          (R.Rhat t B.tIn)).comp Dp)
      = ((-(B.mu t * c⁻¹)) • Q1 + (P0 + c⁻¹ • Q1).comp
          (Layer.ampGenRing (B.sigma κ * R.ad t) (B.sigma κ * R.bd t) (B.mu t))).comp
            ((R.Rhat t B.tIn).comp Dp) := by
        rfl
    _ = ((Layer.ampGenRing (B.sigma κ * R.ad t * c) (B.sigma κ * R.bd t * c⁻¹) 0).comp
        (P0 + c⁻¹ • Q1)).comp
          ((R.Rhat t B.tIn).comp Dp) := by rw [hP0, hQ1, halg]
    _ = (Layer.ampGenRing (B.sigma κ * R.ad t * c) (B.sigma κ * R.bd t * c⁻¹) 0).comp
          ((P0 + c⁻¹ • Q1).comp ((R.Rhat t B.tIn).comp Dp)) := by
            rw [ContinuousLinearMap.comp_assoc]

/-- The recorded run solves the tower system on its history: the derivatives of the phase jets, the
Jacobians and the amplitude propagators along `historyOf` are the components of the tower field `G0`
with the base law `lawW`. -/
theorem local_step_aux_histRows {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ : ℝ)
    (ht₀ : T.pl.t k ≤ t₀)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₀) (hB' : T'.BaseOKRing Cg b)
      (hSF : StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ)
    (ht₀0 : 0 < t₀) :
    (∀ t ∈ Icc 0 t₀, HasDerivWithinAt T'.pl.ψ (rateHist T' t) (Icc 0 t₀) t) ∧
    (∀ t ∈ Icc 0 t₀, HasDerivWithinAt
      (Om0Of (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera))
      (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T')).2.1 (Icc 0 t₀) t) ∧
    (∀ t ∈ Icc 0 t₀, HasDerivWithinAt
      (cOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera))
      (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T')).2.2.1 (Icc 0 t₀) t) ∧
    (∀ t ∈ Icc 0 t₀, HasDerivWithinAt
      (xcOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera))
      (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
        (historyOf T T' b k pn Γ.box.Tera) (rateHist T')).2.2.2.1 (Icc 0 t₀) t) ∧
    (∀ j : Fin ((frameOf T b k pn Γ.box.Tera).k + 2),
      ∀ t ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn j.val) t₀,
      HasDerivWithinAt (fun s ↦
        nodeOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) j s)
        ((G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T')).2.2.2.2.1 j)
        (Icc ((frameOf T b k pn Γ.box.Tera).tIn j.val) t₀) t) ∧
    (∀ i : Fin ((frameOf T b k pn Γ.box.Tera).k + 1),
      ∀ t ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1)) t₀,
      HasDerivWithinAt (XtOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) i)
        ((G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T')).2.2.2.2.2 i).1
        (Icc ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1)) t₀) t ∧
      HasDerivWithinAt (YOf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) i)
        ((G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T')).2.2.2.2.2 i).2.1
        (Icc ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1)) t₀) t ∧
      HasDerivWithinAt (YROf (frameOf T b k pn Γ.box.Tera) (historyOf T T' b k pn Γ.box.Tera) i)
        ((G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ) (Tower.TowerData.cwt T') t
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T')).2.2.2.2.2 i).2.2
        (Icc ((frameOf T b k pn Γ.box.Tera).tIn (i.val + 1)) t₀) t) := by
  set F := frameOf T b k pn Γ.box.Tera
  set Z : ℝ → E F := historyOf T T' b k pn Γ.box.Tera
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, hcd, hends, hkin, -,
      hsteer, hreal, hNK, -⟩ := id hrun
  have hFk : F.k = k := rfl
  have hFOK := hSF.frameOK
  have htimes : ∀ m, m ≤ k → T'.pl.t m = T.pl.t m := fun m hm ↦ (hA.pl.times m hm).1
  have hFtIn : ∀ m, m ≤ k + 1 → F.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T.pl.tIn (min m (k + 1)) = T.pl.tIn m; rw [min_eq_left hm]
  have htIn' : ∀ m, m ≤ k + 1 → T'.pl.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T'.pl.t (m - 1) = T.pl.t (m - 1); exact htimes (m - 1) (by omega)
  have hFt : ∀ (p : LayerParams) (B : BgR g) (D : Evolution.KinData p.M) (Z : ℕ → Layer.Pres2)
      (j : ℕ) (s : ℝ),
      (∀ (i : ℕ) (l : ℕ) (q : Fin 2) (x : R2), (Z i).th.g l q s x = 0 ∧ (Z i).om.g l q s x = 0) →
      ∀ (l : ℕ) (q : Fin 2) (x : R2), (Raw.Def46r.Ft B κc D p.N Z j).th.g l q s x = 0 ∧
        (Raw.Def46r.Ft B κc D p.N Z j).om.g l q s x = 0 := by
    exact fun p B D Z j s hZ ↦ Raw.Def46r.Ft_vanish_at B κc D p.N Z j s hZ
  have hσ : 0 < Real.sqrt (κc * T'.pl.base.A0) :=
    Real.sqrt_pos.2 (by rw [hB'.normalisation]; norm_num)
  have hw : 0 < T'.pl.base.firstFreeLength / Real.sqrt (κc * T'.pl.base.A0) :=
    div_pos T'.pl.base.firstFreeLength_pos hσ
  have hψrow := local_step_aux_histRows_s_pot_7_aux_psi T' t₀ ht₀0 hcd hends.2.1 _ hw
      hB'.free_window
  have hvSt : ∀ s ∈ Icc 0 t₀, ∀ y, T'.vSt s y = vStAt F Z (rateHist T') s y ∧
      T'.omSt s y = omStAt F Z (rateHist T') s y :=
    fun s hs y ↦ run_solvesStagePre_aux_vSt ηc T' b hηb t₀ hsteer F rfl Z
      (rateHist T') s hs rfl rfl y
  have hsum := fun t ht ↦ local_step_aux_histRows_s_pot_7_aux_sumW Cg Kop hK χ₀ hχ T T' b k pn c
      Γ t₀ hA hB' hSF
    (fun m hm1 hm2 ↦ (hkin m hm1 hm2).2.2) hvSt hreal hNK hFt t ht
  have hxcDot : ∀ t ∈ Icc 0 t₀, T'.xcDot t = ∑ m ∈ Finset.range (k + 2),
      (if T'.pl.tIn m ≤ t then T'.cwt m t • T'.pl.uL m t 0 else 0) := by
    intro t ht
    unfold Tower.TowerData.xcDot nodeVel
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1]; exact hNK.centre_at.derivWithin (uniqueDiffOn_Ici 0 t₀ ht₀0.le)
    · have hmem : Icc 0 t₀ ∈ 𝓝[Ici 0] t :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds h1)) fun y hy ↦
          ⟨hy.1, hy.2.le⟩
      exact ((hNK.centre t ht).mono_of_mem_nhdsWithin hmem).derivWithin (uniqueDiffOn_Ici 0 t ht.1)
  refine ⟨hψrow, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun j t ht ↦ ?_, fun i t ht ↦ ?_⟩
  · have hbase : T'.pl.base = T.pl.base := hA.pl.base
    change HasDerivWithinAt T'.pl.Om0 (κc * T.pl.base.A0 * Real.sin (T'.pl.ψ t)) (Icc 0 t₀) t
    rw [← hbase]
    unfold Tower.TowerData.Om0
    have hc : ContinuousOn (fun τ ↦ Real.sin (T'.pl.ψ τ)) (Icc 0 t₀) :=
      Real.continuous_sin.comp_continuousOn hcd.continuousOn
    exact (local_step_aux_histRows_s_pot_7_aux_ftc hc ht).const_mul _
  · change HasDerivWithinAt T'.basePhaseOff (inner ℝ (frameE2 (T'.pl.ψ t))
      (UltAtW F (Tower.TowerData.cwt T') Z (rateHist T') (F.k + 2)
        (fieldsUpTo F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (F.k + 2))
        t (xcOf F Z t)))
      (Icc 0 t₀) t
    have hxi : ∀ s, T'.pl.xiN 0 s = frameE2 (T'.pl.ψ s) := fun s ↦ by
      unfold Tower.TowerData.xiN; rw [ite_eq_left rfl]
    have hc : ContinuousOn (fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) (Icc 0 t₀) := by
      have e : (fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) = fun s ↦
          inner ℝ (frameE2 (T'.pl.ψ s)) (T'.xcDot s) := by
        rfl
      rw [e]
      exact (BoussinesqBlowup.Evolution.Tower.lawU_smooth_aux_frameE2.continuous.comp_continuousOn
          hcd.continuousOn).inner hNK.centre_cont
    have h := local_step_aux_histRows_s_pot_7_aux_ftc hc ht
    rw [hxi t, hxcDot t ht, ← hsum t ht] at h
    exact h
  · change HasDerivWithinAt T'.xc
      (UltAtW F (Tower.TowerData.cwt T') Z (rateHist T') (F.k + 2)
        (fieldsUpTo F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (F.k + 2)) t (xcOf F Z t))
      (Icc 0 t₀) t
    rw [hsum t ht]
    exact hNK.centre t ht
  · have hj : j.val ≤ k + 1 := Nat.lt_succ_iff.mp j.isLt
    have hFt_j : F.tIn j.val = T.pl.tIn j.val := hFtIn j.val hj
    have eI : Icc (F.tIn j.val) t₀ = Icc (T.pl.tIn j.val) t₀ := by rw [hFt_j]
    rw [eI] at ht ⊢
    have ht0 : 0 ≤ t := by
      have := (hFOK.tIn_mem j.val (Nat.lt_succ_iff.mp j.isLt)).1
      rw [hFt_j] at this
      exact this.trans ht.1
    have hder := hNK.nodes j.val hj t (by rw [htIn' j.val hj]; exact ht) ht0
    rw [htIn' j.val hj] at hder
    have hval := local_step_aux_histRows_s_pot_7_aux_sumNode Cg Kop hK χ₀ hχ T T' b k pn c
        Γ t₀ hA hB' hSF
      (fun m hm1 hm2 ↦ (hkin m hm1 hm2).2.2) hvSt hreal hNK hFt j.val hj t ⟨ht0, ht.2⟩ ht.1
    change HasDerivWithinAt (fun s ↦ T'.node j.val (max s (T.pl.tIn j.val)))
      (nodeVelOf F Z (rateHist T') j.val
        (fieldsUpTo F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') j.val) t)
      (Icc (T.pl.tIn j.val) t₀) t
    unfold nodeVelOf
    rw [hval]
    exact hder.congr (fun s hs ↦ by
      show T'.node j.val (max s (T.pl.tIn j.val)) = T'.node j.val s; rw [max_eq_left hs.1])
      (by show T'.node j.val (max t (T.pl.tIn j.val)) = T'.node j.val t; rw [max_eq_left ht.1])
  · have hi : i.val + 1 ≤ k + 1 := Nat.succ_le_of_lt i.isLt
    have hFt_i : F.tIn (i.val + 1) = T.pl.tIn (i.val + 1) := hFtIn (i.val + 1) hi
    have htIn_i : T'.pl.tIn (i.val + 1) = T.pl.tIn (i.val + 1) := htIn' (i.val + 1) hi
    have eI : Icc (F.tIn (i.val + 1)) t₀ = Icc (T'.pl.tIn (i.val + 1)) t₀ := by rw [hFt_i, htIn_i]
    rw [eI] at ht ⊢
    have hlt : T'.pl.tIn (i.val + 1) < t₀ ∨ T'.pl.tIn (i.val + 1) = t₀ :=
      lt_or_eq_of_le (ht.1.trans ht.2)
    rcases hlt with hlt | hpt
    swap
    · have hsub : (Icc (T'.pl.tIn (i.val + 1)) t₀).Subsingleton := by
        rw [← hpt]; exact Set.subsingleton_Icc_of_ge le_rfl
      exact ⟨BoussinesqBlowup.Evolution.Tower.initial_partialRun_aux_hasDerivWithinAt _ _ hsub t,
          BoussinesqBlowup.Evolution.Tower.initial_partialRun_aux_hasDerivWithinAt _ _ hsub t,
        BoussinesqBlowup.Evolution.Tower.initial_partialRun_aux_hasDerivWithinAt _ _ hsub t⟩
    obtain ⟨R, hKin, -⟩ := hreal (i.val + 1) (by omega) hi
    have htI : t ∈ Icc (T'.pl.tIn (i.val + 1)) t₀ := ht
    have htin : T'.pl.tIn (i.val + 1) ∈ Icc (T'.pl.tIn (i.val + 1)) t₀ := ⟨le_rfl, ht.1.trans ht.2⟩
    have h0i : 0 ≤ T'.pl.tIn (i.val + 1) := by
      rw [htIn_i, ← hFt_i]; exact (hFOK.tIn_mem (i.val + 1) hi).1
    have hNKi := fun s (hs : s ∈ Icc (T'.pl.tIn (i.val + 1)) t₀) ↦
        hNK.nodes (i.val + 1) hi s hs (h0i.trans hs.1)
    have hτ : t₀ ≤ Γ.box.Tera := by linarith [hSF.room, hSF.r_pos]
    have hoki : ∀ s ∈ Icc (T'.pl.tIn (i.val + 1)) t₀, g.NodeOK (T'.node (i.val + 1) s) :=
      fun s hs ↦ by
      have h :=
        (hSF.mem s ⟨h0i.trans hs.1, hs.2⟩ (Metric.mem_closedBall_self hSF.r_pos.le)).2.2.2.2.1
            ⟨(i.val + 1), by change (i.val + 1) < k + 2; omega⟩
      have e := (historyOf_reads_fields Pr T T' b k pn Γ.box.Tera s).2.2.2.2.1 ⟨(i.val + 1),
          by show (i.val + 1) < k + 2; omega⟩
      have h' : g.NodeOK (T'.node (i.val + 1) (max s (T.pl.tIn (i.val + 1)))) :=
        (congrArg g.NodeOK e).mp h
      rwa [max_eq_left (show T.pl.tIn (i.val + 1) ≤ s by rw [← htIn_i]; exact hs.1)] at h'
    obtain ⟨hκ27, hrad27, hvc27⟩ :=
      runRealised_of_realisedAtRing_aux_inputs Pr Cg b T' hB' k t₀ hNK (i.val + 1) hi t₀ le_rfl hoki
    have hRRn := runRealised_of_realisedAtRing Kop Pr χ₀ hχ T' (i.val + 1) t₀ Γ.box.Tera
        (ht.1.trans ht.2) hτ hNKi
      hκ27 h0i hrad27 hvc27 (hreal (i.val + 1) (by omega) hi)
    have hstrict : ∀ m', 1 ≤ m' → m' ≤ i.val + 1 → T'.pl.tIn m' < t₀ := by
      intro m' hm1 hm2
      have h1 := hFOK.tIn_mono m' (i.val + 1) hm2
      rw [hFtIn m' (by omega), hFt_i] at h1
      rw [htIn' m' (by omega)]; rw [htIn_i] at hlt
      exact lt_of_le_of_lt h1 hlt
    have hRRall : ∀ m', 1 ≤ m' → m' ≤ i.val + 1 →
        RunRealised Kop Pr (recipeOps g Pr κc χ₀ hχ) T' m' t₀ Γ.box.Tera := by
      intro m' hm1 hm2
      have h0 : 0 ≤ T'.pl.tIn m' := by
        rw [htIn' m' (by omega), ← hFtIn m' (by omega)]; exact (hFOK.tIn_mem m' (le_trans hm2 hi)).1
      have hok : ∀ s ∈ Icc (T'.pl.tIn m') t₀, g.NodeOK (T'.node m' s) := fun s hs ↦ by
        have h :=
          (hSF.mem s ⟨h0.trans hs.1, hs.2⟩ (Metric.mem_closedBall_self hSF.r_pos.le)).2.2.2.2.1 ⟨m',
              by change m' < k + 2; omega⟩
        have e := (historyOf_reads_fields Pr T T' b k pn Γ.box.Tera s).2.2.2.2.1 ⟨m',
            by show m' < k + 2; omega⟩
        have h' : g.NodeOK (T'.node m' (max s (T.pl.tIn m'))) := (congrArg g.NodeOK e).mp h
        rwa [max_eq_left (show T.pl.tIn m' ≤ s by rw [← htIn' m' (by omega)]; exact hs.1)] at h'
      obtain ⟨hκ27, hrad27, hvc27⟩ :=
        runRealised_of_realisedAtRing_aux_inputs Pr Cg b T' hB' k t₀ hNK m' (by omega) t₀ le_rfl hok
      exact (runRealised_of_realisedAtRing Kop Pr χ₀ hχ T' m' t₀ Γ.box.Tera
          (hstrict m' hm1 hm2).le hτ
        (fun s hs ↦ hNK.nodes m' (by omega) s hs (h0.trans hs.1)) hκ27 h0 hrad27 hvc27
          (hreal m' hm1 (by omega))).1
    have hW :=
      (local_step_aux_histRows_s_pot_7_aux_fields Cg Kop χ₀ hχ T T' b k pn c Γ t₀ hA hB' hSF
      (fun m hm1 hm2 ↦ (hkin m hm1 hm2).2.2) (i.val + 1) hi hvSt hRRall i.val le_rfl).1
    have hU : ∀ s ∈ Icc (T'.pl.tIn (i.val + 1)) t₀,
        (T'.nbg (i.val + 1) t₀).U s =
          (bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (i.val + 1)).U s := by
      intro s hs
      rw [((hRRn.2) s hs).1 hlt, ← (hW s (by rw [hFt_i, ← htIn_i]; exact hs)).1]
    have hP : F.P (i.val + 1) = T'.pl.P (i.val + 1) := by
      change (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn) = T'.pl.P (i.val + 1)
      split_ifs with hmk
      · exact ((hA.pl.params (i.val + 1) hmk).1).symm
      · have : i.val + 1 = k + 1 := by omega
        rw [this]; exact hSF.pn_eq.symm
    have hM : (T'.pl.P (i.val + 1)).M = (F.P (i.val + 1)).M := by rw [hP]
    have hXeq : ∀ s ∈ Icc (T'.pl.tIn (i.val + 1)) t₀, XtOf F Z i s = hM ▸ R.Xt s := fun s hs ↦ by
      have e1 : XtOf F Z i s = Analysis.jet (F.P (i.val + 1)).M
          (T'.pl.X (i.val + 1) (max s (T.pl.tIn (i.val + 1)))) := rfl
      rw [e1, ← htIn_i, max_eq_left hs.1]
      have hev : T'.pl.X (i.val + 1) s = Analysis.Poly.eval (R.Xt s) :=
        funext fun x ↦ (hKin.X_eq s hs x).symm
      rw [hev, run_solvesStagePre_aux_castJet hM, Analysis.D3_1_jet_eval]
    have hXrow : HasDerivWithinAt (fun s ↦ XtOf F Z i s)
        (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
          (bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (i.val + 1)).U t (XtOf F Z i t))
        (Icc (T'.pl.tIn (i.val + 1)) t₀) t := by
      have h1 :=
        (BoussinesqBlowup.Evolution.Tower.run_solvesStage_aux_castSolves hM _
          _ R.Xt R.phase.solves) t htI
      rw [hXeq t htI, ← BoussinesqBlowup.Evolution.Tower.local_step_repack_core_aux_truncField _
          _ _ _ t _ (hU t htI)]
      exact h1.congr (fun s hs ↦ hXeq s hs) (hXeq t htI)
    have hYeq : ∀ s ∈ Icc (T'.pl.tIn (i.val + 1)) t₀, YOf F Z i s =
        R.Phi s (T'.pl.tIn (i.val + 1)) := fun s hs ↦ by
      have e1 : YOf F Z i s = T'.pl.Phi (i.val + 1) (max s (T.pl.tIn (i.val + 1)))
          (T.pl.tIn (i.val + 1)) := rfl
      rw [e1, ← htIn_i, max_eq_left hs.1, hKin.Phi_eq _ htin s hs]
    have hYrow : HasDerivWithinAt (fun s ↦ YOf F Z i s)
        ((fderiv ℝ ((bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (i.val + 1)).U t)
          0).comp (YOf F Z i t))
        (Icc (T'.pl.tIn (i.val + 1)) t₀) t := by
      have h2 := R.flow.eqn (T'.pl.tIn (i.val + 1)) htin t htI
      rw [hYeq t htI]
      have hval : ((T'.nbg (i.val + 1) t₀).D t).comp (R.Phi t (T'.pl.tIn (i.val + 1))) =
          (fderiv ℝ ((bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (i.val + 1)).U t)
            0).comp (R.Phi t (T'.pl.tIn (i.val + 1))) := by
        unfold Layer.Background.D; rw [hU t htI]
      rw [← hval]
      exact h2.congr (fun s hs ↦ hYeq s hs) (hYeq t htI)
    have hRrow : HasDerivWithinAt (fun s ↦ YROf F Z i s)
        ((Layer.ampGenRing
            ((bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z
              (rateHist T') (i.val + 1)).toBackground.sigma κc *
              (recipeOps g Pr κc χ₀ hχ).ad (F.P (i.val + 1))
                (bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (i.val + 1))
                (kinOf F Z i) t *
                conjFactor F Z (i.val + 1) t)
            ((bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z
              (rateHist T') (i.val + 1)).toBackground.sigma κc *
              (recipeOps g Pr κc χ₀ hχ).bd (F.P (i.val + 1))
                (bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (i.val + 1))
                (kinOf F Z i) t *
                (conjFactor F Z (i.val + 1) t)⁻¹)
            0).comp (YROf F Z i t))
        (Icc (T'.pl.tIn (i.val + 1)) t₀) t := by
      have hYReq : ∀ s ∈ Icc (T'.pl.tIn (i.val + 1)) t₀, YROf F Z i s =
          R.Rtil s (T'.pl.tIn (i.val + 1)) := fun s hs ↦ by
        have e1 : YROf F Z i s = T'.pl.Rhat (i.val + 1) (max s (T.pl.tIn (i.val + 1)))
            (T.pl.tIn (i.val + 1)) := rfl
        rw [e1, ← htIn_i, max_eq_left hs.1, hKin.Rtil_eq _ htin s hs]
      have hvel := local_step_aux_histRows_s_pot_7_aux_nbgVel T' (i.val + 1) t₀ h0i hlt _ hNKi
      have hnodeEq : ∀ u ∈ Icc (T'.pl.tIn (i.val + 1)) t₀, nodeN F Z (i.val + 1) u =
          T'.node (i.val + 1) u := fun u hu ↦
        (local_step_aux_histRows_s_pot_7_aux_vfield Cg Kop hK χ₀ hχ T T' b k pn c Γ t₀ hA hB' hSF
          (fun m hm1 hm2 ↦ (hkin m hm1 hm2).2.2) hvSt hreal hNK hFt i.val (by omega) u
            ⟨h0i.trans hu.1, hu.2⟩).2.2.1
          (by rw [← htIn_i]; exact hu.1)
      have hradpos : ∀ u ∈ Icc (T'.pl.tIn (i.val + 1)) t₀, 0 < g.rad (T'.node (i.val + 1) u) := by
        omega
      have hmuEq : ∀ u ∈ Icc (T'.pl.tIn (i.val + 1)) t₀,
          (T'.nbg (i.val + 1) t₀).mu u = (T'.Vlt (i.val + 1) u (T'.nodeRel (i.val + 1) u)) 1 /
            g.rad (T'.node (i.val + 1) u) := by
        intro u hu
        change (nodeVel (T'.nbg (i.val + 1) t₀).xc u) 1 / g.rad ((T'.nbg (i.val + 1) t₀).xc u) = _
        unfold nodeVel; rw [(hvel u hu).2, (hvel u hu).1]
      have hnodec : ContinuousOn (T'.node (i.val + 1)) (Icc (T'.pl.tIn (i.val + 1)) t₀) :=
        fun u hu ↦ (hNKi u hu).continuousWithinAt
      have hradc : ContinuousOn (fun u ↦ g.rad (T'.node (i.val + 1) u))
          (Icc (T'.pl.tIn (i.val + 1)) t₀) := by
        change ContinuousOn (fun u ↦ g.r₀ + (T'.node (i.val + 1) u) 1) _
        exact continuousOn_const.add
            (((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous).comp_continuousOn hnodec)
      have hμc : ContinuousOn (T'.nbg (i.val + 1) t₀).mu (Icc (T'.pl.tIn (i.val + 1)) t₀) := by
        refine ContinuousOn.congr (f := fun u ↦
            (T'.Vlt (i.val + 1) u (T'.nodeRel (i.val + 1) u)) 1 / g.rad (T'.node (i.val + 1) u))
            ?_ hmuEq
        exact ((((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous).comp_continuousOn
            (hNK.nodes_cont (i.val + 1) hi)).div
          hradc fun u hu ↦ (hradpos u hu).ne')
      have himuAll := fun u (_ : u ∈ Icc (T'.pl.tIn (i.val + 1)) t₀) ↦
          Layer.Rtil_prop_aux_imu (T'.nbg (i.val + 1) t₀) hμc u
      have hlogEq : ∀ u ∈ Icc (T'.pl.tIn (i.val + 1)) t₀, (T'.nbg (i.val + 1) t₀).imu u =
          Real.log (g.rad (T'.node (i.val + 1) u)) -
            Real.log (g.rad (T'.node (i.val + 1) (T'.pl.tIn (i.val + 1)))) := by
        have hg : ∀ u ∈ Icc (T'.pl.tIn (i.val + 1)) t₀, HasDerivWithinAt
            (fun u ↦ Real.log (g.rad (T'.node (i.val + 1) u)) -
              Real.log (g.rad (T'.node (i.val + 1) (T'.pl.tIn (i.val + 1)))))
            ((T'.Vlt (i.val + 1) u (T'.nodeRel (i.val + 1) u)) 1 / g.rad (T'.node (i.val + 1) u))
              (Icc (T'.pl.tIn (i.val + 1)) t₀) u := by
          intro u hu
          have hr : HasDerivWithinAt (fun u ↦ g.rad (T'.node (i.val + 1) u))
              ((T'.Vlt (i.val + 1) u (T'.nodeRel (i.val + 1) u)) 1)
              (Icc (T'.pl.tIn (i.val + 1)) t₀) u := by
            have h1 :=
              ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt u
                  (hNKi u hu))
            exact (h1.const_add g.r₀).congr (fun s _ ↦ rfl) rfl
          exact (hr.log (hradpos u hu).ne').sub_const _
        have hIci : ∀ u ∈ Ico (T'.pl.tIn (i.val + 1)) t₀, Icc (T'.pl.tIn (i.val + 1)) t₀ ∈
            𝓝[Ici u] u := fun u hu ↦
          mem_nhdsWithin.2 ⟨Iio t₀, isOpen_Iio, hu.2, fun s hs ↦ ⟨hu.1.trans hs.2, le_of_lt hs.1⟩⟩
        have hfc : ContinuousOn (T'.nbg (i.val + 1) t₀).imu (Icc (T'.pl.tIn (i.val + 1)) t₀) :=
          fun u hu ↦ (himuAll u hu).continuousWithinAt
        have hgc : ContinuousOn (fun u ↦ Real.log (g.rad (T'.node (i.val + 1) u)) -
            Real.log (g.rad (T'.node (i.val + 1) (T'.pl.tIn (i.val + 1)))))
            (Icc (T'.pl.tIn (i.val + 1)) t₀) := fun u hu ↦ (hg u hu).continuousWithinAt
        refine eq_of_has_deriv_right_eq (fun u hu ↦ ?_) (fun u hu ↦
            (hg u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin (hIci u hu)) hfc hgc ?_
        · have h := (himuAll u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin (hIci u hu)
          rw [hmuEq u ⟨hu.1, hu.2.le⟩] at h; exact h
        · change (∫ s in (T'.nbg (i.val + 1) t₀).toBackground.tIn..T'.pl.tIn (i.val + 1),
              (T'.nbg (i.val + 1) t₀).mu s) = _
          rw [sub_self, show (T'.nbg (i.val + 1) t₀).toBackground.tIn =
              T'.pl.tIn (i.val + 1) from rfl, intervalIntegral.integral_same]
      have hexp : Real.exp ((T'.nbg (i.val + 1) t₀).imu t) = conjFactor F Z (i.val + 1) t := by
        rw [hlogEq t htI, Real.exp_sub, Real.exp_log (hradpos t htI), Real.exp_log (hradpos _ htin)]
        unfold conjFactor
        rw [hnodeEq t htI, hFt_i, ← htIn_i, hnodeEq _ htin]
      have hsig : (T'.nbg (i.val + 1) t₀).sigma κc =
          (bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (i.val + 1)).toBackground.sigma
            κc := by
        obtain ⟨-, -, -, -, -, -, htb, -, -⟩ :=
          history_fields_succ_aux F Kop Pr (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') i.val
          (by show i.val < F.k + 1; exact i.isLt)
        unfold Layer.Background.sigma Layer.Background.Aflat Layer.Background.G
        have e1 : (T'.nbg (i.val + 1) t₀).toBackground.tIn = T'.pl.tIn (i.val + 1) := rfl
        have e2 :
            (bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z
              (rateHist T') (i.val + 1)).toBackground.tIn = T'.pl.tIn (i.val + 1) := by
          linarith
        have hTh : (T'.nbg (i.val + 1) t₀).toBackground.Th (T'.pl.tIn (i.val + 1)) =
            (bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (i.val + 1)).toBackground.Th
              (T'.pl.tIn (i.val + 1)) := by
          show (T'.nbg (i.val + 1) t₀).Th (T'.pl.tIn (i.val + 1)) =
              (bg F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z (rateHist T') (i.val + 1)).Th _
          rw [((hRRn.2) _ htin).2.1, ← (hW _ (by rw [hFt_i, ← htIn_i]; exact htin)).2.1]
        rw [e1, e2, hTh]
      have hcoef := run_solvesStagePre_aux_coef Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c t₀ Γ hrun hB'
          hSF ht₀ i.val hi R hKin t
        ⟨by rw [hFt_i, ← htIn_i]; exact ht.1, ht.2⟩
      have hR3 := local_step_aux_histRows_s_pot_7_aux_RtilW R t (conjFactor F Z (i.val + 1) t) htin
          htI (himuAll t htI) hexp
      refine (hR3.congr (fun s hs ↦ hYReq s hs) (hYReq t htI)).congr_deriv ?_
      rw [hYReq t htI, hsig, hcoef.1, hcoef.2]
      rfl
    exact ⟨hXrow, hYrow, hRrow⟩

/-- On the stage interval, while the history stays in the regime of the phase data, the derivative
of ψ is the rate `rateMap` of the steering law `lawU`. -/
theorem local_step_aux_lawIdent {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η : ℝ)
    (hη : 0 < η) (ht₀ : T.pl.t k ≤ t₀)
    (hroom : t₀ + η ≤ Γ.box.Tera)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₀) (hB' : T'.BaseOKRing Cg b)
    (hSF : StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ) (pd : PhaseData) (hpd : pd.InBox Γ.box)
    (hsv : 1 ≤ svOf pd)
    (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (hpre : SolvesStagePre Kop χ₀ hχ T T' b k pn c t₀ Γ)
    (hpost : SolvesStagePost Kop χ₀ hχ T T' b k pn c t₀ Γ)
    (hclampZ : ClampsInactive (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) pd
      Γ.RJ (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (T.pl.t k) t₀)
    (htrajZ : ∀ t ∈ Icc (T.pl.t k) t₀,
      (slowOf pd t < svOf pd ∧ parentXi (frameOf T b k pn Γ.box.Tera)
        ((historyOf T T' b k pn Γ.box.Tera) t) ≠ 0) ∨
      (pd.levFloor < level (frameOf T b k pn Γ.box.Tera) ((historyOf T T' b k pn Γ.box.Tera) t) ∧
        pd.Cfloor < Cof (frameOf T b k pn Γ.box.Tera) pd.psi0
        ((historyOf T T' b k pn Γ.box.Tera) t) ∧
        Cof (frameOf T b k pn Γ.box.Tera) pd.psi0
        ((historyOf T T' b k pn Γ.box.Tera) t) < pd.Chi)) :
    ∀ t ∈ Icc (T.pl.t k) t₀, deriv T'.pl.ψ t =
      rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ)
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t := by
  classical
  set F := frameOf T b k pn Γ.box.Tera
  set Z := historyOf T T' b k pn Γ.box.Tera
  set ops := recipeOps g Pr κc χ₀ hχ
  have hBOK := hSF.boxOK
  have h0k : 0 ≤ T.pl.t k := hSF.tk_nonneg
  have htkm : T.pl.t k < T'.pl.manStart (k + 1) := hrun.2.2.2.2.1
  have hϖ : 0 < pd.varpi := hBOK.varpi.trans_le hpd.varpi.1
  have hDu : ReducedSystem.u0 ≤ pd.D := by rw [hcons.D]; exact hBOK.Du0.trans hSF.D.1
  have hD0 : 0 < pd.D := (by norm_num [ReducedSystem.u0] : (0 : ℝ) < ReducedSystem.u0).trans_le hDu
  have hrow : ∀ (φ : SteeringLaw F) (t : ℝ),
      HasDerivAt Z (G0 F Kop Pr κc ops φ (Tower.TowerData.cwt T') t Z (rateHist T')) t →
      deriv T'.pl.ψ t = rateMap F Kop Pr κc ops φ Z (rateHist T') t := by
    intro φ t hZ
    have h1 := ((ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt).comp_hasDerivAt t hZ
    exact h1.deriv
  have hman : ∀ t, t < t₀ → t < pd.manStart → t < T'.pl.manStart (k + 1) := by
    intro t ht htm
    rcases le_or_gt (T'.pl.manStart (k + 1)) t₀ with hb | hf
    · rw [← hcons.man_begun hb]; exact htm
    · exact ht.trans hf
  have hbegun : ∀ t, t ≤ t₀ → pd.manStart < t → T'.pl.manStart (k + 1) ≤ t₀ ∧
      pd.manStart = T'.pl.manStart (k + 1) := by
    intro t ht htm
    rcases le_or_gt (T'.pl.manStart (k + 1)) t₀ with hb | hf
    · exact ⟨hb, hcons.man_begun hb⟩
    · exfalso; have := hcons.man_future hf; linarith
  have hψ0 : 0 < T'.pl.psi0 (k + 1) := hBOK.psi.trans_le hSF.psi_box.1
  have hϖ0 : 0 ≤ T'.pl.varpiS k := by
    unfold Tower.TowerData.varpiS; exact mul_nonneg hψ0.le (Real.sqrt_nonneg _)
  have hmsof : ∀ sv : ℝ, 0 ≤ sv → T'.pl.manStart (k + 1) ≤ T'.pl.ofSlow k sv := fun sv hsv ↦ by
    unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hsv hϖ0)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmanR, -⟩ := id hrun
  have hslowof : ∀ s : ℝ, 0 < T'.pl.varpiS k → T'.pl.slow k (T'.pl.ofSlow k s) = s := fun s hϖT ↦ by
    change T'.pl.psi0 (k + 1) * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) *
      (T'.pl.manStart (k + 1) + s / T'.pl.varpiS k - T'.pl.manStart (k + 1)) = s
    rw [show T'.pl.psi0 (k + 1) * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) =
        T'.pl.varpiS k from rfl]
    field_simp; ring
  have hXfacts : ∀ sv : ℝ, Crossed T' k sv → T'.pl.ofSlow k sv ≤ t₀ →
      T'.pl.manStart (k + 1) ≤ t₀ ∧ ∃ σv : ℝ, CrossSlope T' k sv σv := by
    intro sv hXc hle
    have hms : T'.pl.manStart (k + 1) ≤ t₀ := (hmsof sv hXc.1.le).trans hle
    have hϖT : 0 < T'.pl.varpiS k := hBOK.varpi.trans_le (hSF.varpi hms).1
    obtain ⟨ψr, pe, C₁, SD, -, -, hexc, hCψ⟩ := hmanR hms
    obtain ⟨sv', σv, hpos', hlt', heq', hslope', -, -⟩ := hexc
    obtain ⟨-, hS⟩ := Tower.stageRun_unique_aux_slope T'.pl k t₀ hϖT C₁ sv' σv sv hpos'
        hlt' heq' hslope'
      (fun t' ht' ↦ (hCψ t' ht').1) hXc hle
    exact ⟨hms, σv, hS⟩
  have hX1 : pd.tCross ≤ t₀ → T'.pl.manStart (k + 1) ≤ t₀ ∧ ∃ sv σv : ℝ, Crossed T' k sv ∧
      CrossSlope T' k sv σv ∧
      pd.tCross = T'.pl.ofSlow k sv ∧ pd.sigv = σv := by
    intro htc
    have hex : ∃ sv : ℝ, Crossed T' k sv ∧ T'.pl.ofSlow k sv ≤ t₀ := by
      by_contra hne
      push Not at hne
      have := hcons.uncrossed hne
      linarith
    obtain ⟨sv, hXc, hle⟩ := hex
    obtain ⟨hms, σv, hS⟩ := hXfacts sv hXc hle
    obtain ⟨htc', hsig⟩ := hcons.crossed sv σv hXc hle hS
    exact ⟨hms, sv, σv, hXc, hS, htc', hsig⟩
  have hX2 : t₀ < pd.tCross → T'.pl.manStart (k + 1) ≤ t₀ →
      ∀ s ∈ Ico 0 (T'.pl.slow k t₀),
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.childC k (T'.pl.ofSlow k s)) < 1 := by
    intro hux hms s hs
    have hϖT : 0 < T'.pl.varpiS k := hBOK.varpi.trans_le (hSF.varpi hms).1
    obtain ⟨ψr, pe, C₁, SD, -, -, hexc, hCψ⟩ := hmanR hms
    obtain ⟨sv', σv, hpos', hlt', heq', hslope', -, -⟩ := hexc
    have hoft₀ : T'.pl.ofSlow k (T'.pl.slow k t₀) = t₀ := by
      unfold Tower.TowerData.ofSlow Tower.TowerData.slow
      rw [show T'.pl.psi0 (k + 1) * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) =
          T'.pl.varpiS k from rfl]
      field_simp; ring
    have hofmono : StrictMono (T'.pl.ofSlow k) := fun a' b' hab ↦ by
      unfold Tower.TowerData.ofSlow; linarith [div_lt_div_of_pos_right hab hϖT]
    have hC : ∀ s' : ℝ, 0 ≤ s' → s' ≤ T'.pl.slow k t₀ →
        C₁ s' = T'.pl.childC k (T'.pl.ofSlow k s') := by
      intro s' h0 h1
      have hle : T'.pl.ofSlow k s' ≤ t₀ := by
        rcases eq_or_lt_of_le h1 with h | h
        · rw [h, hoft₀]
        · have := hofmono h; rw [hoft₀] at this; exact this.le
      have := (hCψ (T'.pl.ofSlow k s') ⟨hmsof s' h0, hle⟩).1
      rwa [hslowof s' hϖT] at this
    rcases lt_or_ge s sv' with h1 | h1
    · rw [← hC s hs.1 hs.2.le]; exact hlt' s ⟨hs.1, h1⟩
    · exfalso
      have hsv't : T'.pl.ofSlow k sv' < t₀ := by
        have := hofmono (lt_of_le_of_lt h1 hs.2); rwa [hoft₀] at this
      have hsvslow : sv' ≤ T'.pl.slow k t₀ := h1.trans hs.2.le
      have hXsv : Crossed T' k sv' :=
        ⟨hpos', fun s'' hs'' ↦ by
          rw [← hC s'' hs''.1 (hs''.2.le.trans hsvslow)]; exact hlt' s'' hs'',
          by rw [← hC sv' hpos'.le hsvslow]; exact heq'⟩
      obtain ⟨-, σ, hS⟩ := hXfacts sv' hXsv hsv't.le
      obtain ⟨htc', -⟩ := hcons.crossed sv' σ hXsv hsv't.le hS
      rw [htc'] at hux
      linarith
  have hpdX : pd.tCross ≤ t₀ → ∃ sv σv : ℝ, Crossed T' k sv ∧ CrossSlope T' k sv σv ∧
      T'.pl.manStart (k + 1) ≤ t₀ ∧
      pd = phaseDataOf T' k sv σv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor := by
    intro htc
    obtain ⟨hms, sv, σv, hXc, hS, htc', hsig⟩ := hX1 htc
    refine ⟨sv, σv, hXc, hS, hms, ?_⟩
    obtain ⟨hCf, hCh, hlv⟩ := hcons.clamps
    cases pd
    simp only [phaseDataOf, PhaseData.mk.injEq]
    exact ⟨hcons.psi0 hms, hcons.varpi hms, hcons.man_begun hms, htc', hsig, hcons.D, hCf, hCh, hlv⟩
  have hopen : ∀ t ∈ Ioo (T.pl.t k) t₀, t ≠ pd.manStart → t ≠ pd.tCross →
      t ≠ pd.tCross + pd.D / pd.varpi →
      deriv T'.pl.ψ t = rateMap F Kop Pr κc ops (lawU F pd Γ.RJ) Z (rateHist T') t := by
    intro t ht h1 h2 h3
    have hphase := lawU_eq_on_phases F pd Γ.RJ hϖ hsv hDu t (Z t)
        (siteGrads F Kop Pr κc ops Z (rateHist T') t)
      (nodeGrads F Kop Pr κc ops Z (rateHist T') t)
    rcases lt_or_gt_of_ne h1 with hw | ho
    · have hW := hpre.window t ⟨ht.1, lt_min ht.2 (hman t ht.2 hw)⟩
      rw [hrow _ t hW]; unfold rateMap; rw [hphase.1 hw]
    rcases lt_or_gt_of_ne h2 with hoc | hvc
    · obtain ⟨hms, hpm⟩ := hbegun t ht.2.le ho
      set tEnd : ℝ := min t₀ pd.tCross with htEnd
      have hte : tEnd ≤ t₀ := min_le_left _ _
      have hmse : T'.pl.manStart (k + 1) ≤ tEnd := by
        rw [← hpm]; exact le_min (ho.le.trans ht.2.le) (ho.le.trans hoc.le)
      have hnc : ∀ s ∈ Ico 0 (T'.pl.slow k tEnd),
          overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
          (T'.pl.childC k (T'.pl.ofSlow k s)) < 1 := by
        intro s hs
        rcases le_or_gt pd.tCross t₀ with hcx | hux
        · obtain ⟨sv, σv, hXc, -, -, hpdeq⟩ := hpdX hcx
          have htc : pd.tCross = T'.pl.ofSlow k sv := by rw [hpdeq]; rfl
          have hϖT : 0 < T'.pl.varpiS k := by rw [← hcons.varpi hms]; exact hϖ
          have hslow_tc : T'.pl.slow k tEnd ≤ sv := by grind
          exact hXc.2.1 s ⟨hs.1, hs.2.trans_le hslow_tc⟩
        · rw [htEnd, min_eq_left hux.le] at hs; exact hX2 hux hms s hs
      have hO := hpre.openLoop (svOf pd) pd.sigv tEnd hmse hte hnc t
          ⟨by rw [← hpm]; exact ho, lt_min ht.2 hoc⟩
      rw [hrow _ t hO]; unfold rateMap; rw [hphase.2.1 ho hoc]
      change lawO F (phaseDataOf T' k (svOf pd) pd.sigv c.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor)
          Γ.RJ t (Z t) _ _ = lawO F pd Γ.RJ t (Z t) _ _
      unfold lawO phaseDataOf; rw [hcons.psi0 hms, hcons.varpi hms, hpm]
    have htc0 : pd.tCross ≤ t₀ := hvc.le.trans ht.2.le
    obtain ⟨sv, σv, hXc, hS, hms, hpdeq⟩ := hpdX htc0
    have htc : pd.tCross = T'.pl.ofSlow k sv := by rw [hpdeq]; rfl
    have hland : pd.tCross + pd.D / pd.varpi = T'.pl.ofSlow k (sv + c.D) := by
      rw [hpdeq]; unfold phaseDataOf Tower.TowerData.ofSlow; simp only; rw [add_div]; ring
    rcases lt_or_gt_of_ne h3 with hv | hh
    · have hV := hpost.overTilt sv σv hms hXc hS t ⟨by rw [← htc]; exact hvc,
          lt_min ht.2 (by rw [← hland]; exact hv)⟩
      rw [hrow _ t hV]; unfold rateMap; rw [hphase.2.2.1 hvc hv, hpdeq]
    · have hH := hpost.hold sv σv hms hXc hS t ⟨by rw [← hland]; exact hh, ht.2⟩
      rw [hrow _ t hH]; unfold rateMap; rw [hphase.2.2.2 hh, hpdeq]
  have hLc : ContinuousOn (deriv T'.pl.ψ) (Icc (T.pl.t k) t₀) :=
    hSF.histOK.rate_cont.mono (Icc_subset_Icc_left h0k)
  have hT₀ : t₀ ≤ Γ.box.Tera := by linarith [hSF.room, hSF.r_pos]
  have hFOK := hSF.frameOK
  have hFtIn : ∀ j, j ≤ k + 1 → F.tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htInk : ∀ j, j ≤ F.k + 1 → F.tIn j ≤ T.pl.t k := fun j hj ↦ by
    have hFk : F.k = k := rfl
    rw [hFk] at hj
    have := hFOK.tIn_mono j (k + 1) hj
    rw [hFtIn (k + 1) le_rfl] at this
    simpa [Tower.TowerData.tIn] using this
  have hHk : HistOK F Kop Pr κc ops Z (rateHist T') (T.pl.t k) Γ.R :=
    ⟨htInk, hSF.histOK.Aflat, hSF.histOK.rate_cont.mono (Icc_subset_Icc_right ht₀), fun s hs ↦
      hSF.histOK.rate_bd s ⟨hs.1, hs.2.trans ht₀⟩⟩
  have hZadm : Kit.VolterraAdm 0 (T.pl.t k) t₀ Z (Region F Γ.R Γ.γ Γ.c Γ.r₀) Z :=
    ⟨fun _ _ ↦ rfl, hSF.cont, fun s hs ↦
      hSF.mem s ⟨h0k.trans hs.1, hs.2⟩ (mem_closedBall_self hSF.r_pos.le)⟩
  have hυc : ContinuousOn (rateHist T') (Icc 0 t₀) := hSF.histOK.rate_cont
  obtain ⟨Bυ, hBυ⟩ := (isCompact_Icc : IsCompact (Icc 0 t₀)).exists_bound_of_continuousOn hυc
  have hυb : ∀ s ∈ Icc 0 t₀, |rateHist T' s| ≤ Bυ := fun s hs ↦ by
    have := hBυ s hs; rwa [Real.norm_eq_abs] at this
  obtain ⟨Rb, -, hRb⟩ := tower_layers_reg F Kop Pr κc ops hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFOK Bυ
  obtain ⟨-, -, -, -, hJc, -, hDc, -⟩ :=
    hRb (T.pl.t k) t₀ Z Z (rateHist T') (rateHist T') h0k ht₀ hT₀
    (hSF.cont.mono (Icc_subset_Icc_right ht₀)) (fun s hs ↦
      hSF.mem s ⟨hs.1, hs.2.trans ht₀⟩ (mem_closedBall_self hSF.r_pos.le))
    hHk hZadm hυc (fun _ _ ↦ rfl) hυb
  obtain ⟨L, hL0, hLip, -⟩ := hSF.lipSmall
  set S : Set (ℝ × E F × (Fin (k + 1) → (R2 →L[ℝ] R2)) × (Fin (k + 1) → (R2 →L[ℝ] R2))) :=
    Icc 0 Γ.box.Tera ×ˢ Region F Γ.R Γ.γ Γ.c Γ.r₀ ×ˢ univ ×ˢ univ
  have hlawc :
      ContinuousOn (fun w : ℝ × E F × (Fin (k + 1) → (R2 →L[ℝ] R2)) × (Fin (k + 1) →
        (R2 →L[ℝ] R2)) ↦
      lawU F pd Γ.RJ w.1 w.2.1 w.2.2.1 w.2.2.2) S := by
    rw [Metric.continuousOn_iff]
    intro w hw ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun w' hw' hd ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : |lawU F pd Γ.RJ w'.1 w'.2.1 w'.2.2.1 w'.2.2.2 -
        lawU F pd Γ.RJ w.1 w.2.1 w.2.2.1 w.2.2.2| ≤ L * dist w' w :=
      by
      rw [dist_eq_norm]; exact hLip pd hpd hsv w' hw' w hw
    have h3 : L * dist w' w ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hd.le hL0
    have h4 : L * (ε / (L + 1)) < ε := by
      rw [mul_div_assoc']; rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  have hmap : ContinuousOn (fun t ↦
      ((t, Z t, siteGrads F Kop Pr κc ops Z (rateHist T') t,
        nodeGrads F Kop Pr κc ops Z (rateHist T') t) :
      ℝ × E F × (Fin (k + 1) → (R2 →L[ℝ] R2)) × (Fin (k + 1) → (R2 →L[ℝ] R2)))) (Icc
        (T.pl.t k) t₀) :=
    continuousOn_id.prodMk ((hSF.cont.mono (Icc_subset_Icc_left h0k)).prodMk
      ((continuousOn_pi.2 hJc).prodMk (continuousOn_pi.2 hDc)))
  have hmem : Set.MapsTo (fun t ↦
      ((t, Z t, siteGrads F Kop Pr κc ops Z (rateHist T') t,
        nodeGrads F Kop Pr κc ops Z (rateHist T') t) :
      ℝ × E F × (Fin (k + 1) → (R2 →L[ℝ] R2)) × (Fin (k + 1) → (R2 →L[ℝ] R2)))) (Icc (T.pl.t k) t₀)
        S := fun t ht ↦
    ⟨⟨h0k.trans ht.1, ht.2.trans hT₀⟩,
      hSF.mem t ⟨h0k.trans ht.1, ht.2⟩ (mem_closedBall_self hSF.r_pos.le),
      Set.mem_univ _, Set.mem_univ _⟩
  have hcomp := hlawc.comp hmap hmem
  have hRc : ContinuousOn (fun t ↦ rateMap F Kop Pr κc ops (lawU F pd Γ.RJ) Z (rateHist T') t)
      (Icc (T.pl.t k) t₀) :=
    hcomp.congr fun t _ ↦ by simp only [Function.comp_apply, rateMap]
  rcases eq_or_lt_of_le ht₀ with hdeg | htk0
  · intro t ht
    have htt : t = T.pl.t k := le_antisymm (hdeg ▸ ht.2) ht.1
    rw [htt]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, -, hpin⟩, -⟩ := id hrun
    have hJ : ∀ t ∈ Icc (T.pl.t k) t₀, ∀ i : Fin (k + 1),
        ‖nodeGrads F Kop Pr κc ops Z (rateHist T') t i‖ < Γ.RJ :=
      fun t ht i ↦ ((hclampZ t ht).1 i).2
    have hwin := run_solvesStagePre_aux_winId Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c t₀ Γ hrun hB' hSF
        hJ (T.pl.t k) ⟨le_rfl, ht₀⟩ 0
      (by rw [add_zero]; exact hpin)
    rw [add_zero] at hwin
    have htkm' : T.pl.t k < pd.manStart := by
      rcases le_or_gt (T'.pl.manStart (k + 1)) t₀ with hb | hf
      · rw [hcons.man_begun hb]; exact htkm
      · have := hcons.man_future hf; linarith
    rw [hwin]; unfold rateMap
    rw [(lawU_eq_on_phases F pd Γ.RJ hϖ hsv hDu (T.pl.t k) (Z (T.pl.t k))
        (siteGrads F Kop Pr κc ops Z (rateHist T') (T.pl.t k))
      (nodeGrads F Kop Pr κc ops Z (rateHist T') (T.pl.t k))).1 htkm']
    rfl
  set Ex : Set ℝ := {pd.manStart, pd.tCross, pd.tCross + pd.D / pd.varpi} with hEx
  have hExfin : Ex.Finite := by rw [hEx]; exact (Set.finite_singleton _).insert _ |>.insert _
  set G : Set ℝ := Ioo (T.pl.t k) t₀ \ Ex
  have hEqG : Set.EqOn (deriv T'.pl.ψ) (fun t ↦
      rateMap F Kop Pr κc ops (lawU F pd Γ.RJ) Z (rateHist T') t) G := by
    intro t ht
    have hnot : t ∉ Ex := ht.2
    rw [hEx] at hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    exact hopen t ht.1 hnot.1 hnot.2.1 hnot.2.2
  have hGsub : G ⊆ Icc (T.pl.t k) t₀ := fun t ht ↦ ⟨ht.1.1.le, ht.1.2.le⟩
  have hcl : Icc (T.pl.t k) t₀ ⊆ closure G := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    set lo := max (T.pl.t k) (x - ε)
    set hi := min t₀ (x + ε)
    have hlohi : lo < hi := max_lt (lt_min htk0 (by linarith [hx.1]))
        (lt_min (by linarith [hx.2]) (by linarith))
    obtain ⟨y, hyI, hyE⟩ := ((Set.Ioo_infinite hlohi).sdiff hExfin).nonempty
    refine ⟨y, ⟨⟨(le_max_left _ _).trans_lt hyI.1, hyI.2.trans_le (min_le_left _ _)⟩, hyE⟩, ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [(le_max_right _ _).trans_lt hyI.1, hyI.2.trans_le (min_le_right _ _)]
  exact hEqG.of_subset_closure hLc hRc hGsub hcl

end Evolution
end Ring
end EulerBlowup
