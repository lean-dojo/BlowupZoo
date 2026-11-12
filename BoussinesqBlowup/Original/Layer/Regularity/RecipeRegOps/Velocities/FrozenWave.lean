/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Analysis.PolyFam
import BoussinesqBlowup.Original.Layer.Regularity.KinematicsLip

public import BoussinesqBlowup.Original.Layer.Regularity.RecipeReg
import BoussinesqBlowup.Original.Analysis.Family
import BoussinesqBlowup.Original.Layer.Strain
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Regularity of the background scalars and the frozen wave velocity

Under `RegData` the background quantities read by the passed on error are continuous in time,
bounded in `C^n` on the ball of radius `r₀` and Lipschitz in the data (`reg_bgScalars_fam`,
`reg_bgScalars_size`, `reg_bgScalars_lip`). The gradient packet `presGrad` and the frozen
plane-wave velocity `uFrPres` of a packaged presentation are packaged, of size `C β` and Lipschitz
(`reg_presGrad_pkg`, `reg_presGrad_size`, `reg_presGrad_lip`, `reg_uFrPres_pkg`,
`reg_uFrPres_size`, `reg_uFrPres_lip`). The terms `parT`, `parA`, `parAK`, `uMenvC` and `uMpacket`
of the model velocity vanish where their sources vanish on an open set.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution

open Layer

/-- On an open set, a function equal to a continuous family of smooth functions is such a family. -/
theorem reg_bgScalars_fam_aux_congr {α : Type*} [TopologicalSpace α] {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {f g : α → R2 → ℝ} (h : SmoothFam Q S f) (hfg : ∀ p ∈ Q, ∀ x ∈ S, f p x = g p x) :
      SmoothFam Q S g := by
  refine ⟨fun p hp ↦ (h.smooth p hp).congr fun x hx ↦ (hfg p hp x hx).symm, fun w ↦ ?_⟩
  refine (h.joint w).congr fun q hq ↦ ?_
  exact (iterPartial_congr hS (fun x hx ↦ hfg q.1 hq.1 x hx) w hq.2).symm

/-- The background gradient `G` at the origin is the pair of first temperature jets
`(jTh 1 0, jTh 0 1)`. -/
theorem reg_bgScalars_fam_aux_G (B : Background) (t : ℝ) :
    B.G t 0 = B.jTh 1 0 t ∧ B.G t 1 = B.jTh 0 1 t := by
  have h0 : B.G t 0 = pd 0 (B.Th t) 0 := by simp [Background.G, e]
  have h1 : B.G t 1 = pd 1 (B.Th t) 0 := by simp [Background.G, e]
  exact ⟨h0.trans rfl, h1.trans rfl⟩

/-- Under `RegData` the Taylor polynomials `PMTh`, `PMU` and `PMOm` of the background, of orders `M`
and `1`, are continuous families of smooth functions. -/
theorem reg_bgScalars_fam_aux_taylor {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) :
    SmoothFam (Icc B.tIn τ) univ (fun t x ↦ B.PMTh p.M t x) ∧
    SmoothFam (Icc B.tIn τ) univ (fun t x ↦ B.PMTh 1 t x) ∧
    (∀ i : Fin 2, SmoothFam (Icc B.tIn τ) univ (fun t x ↦ B.PMU p.M t x i) ∧
      SmoothFam (Icc B.tIn τ) univ (fun t x ↦ B.PMU 1 t x i)) ∧
    SmoothFam (Icc B.tIn τ) univ (fun t x ↦ B.PMOm p.M t x) := by
  have hM := reg_solOp_size_aux_M p
  refine ⟨?_, ?_, fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · exact smoothFam_taylorTrunc (Icc B.tIn τ) p.M (fun t ↦ B.Th t)
        (fun a b hab ↦ h.jTh_cont a b hab)
  · exact smoothFam_taylorTrunc (Icc B.tIn τ) 1 (fun t ↦ B.Th t) (fun a b hab ↦
        h.jTh_cont a b (hab.trans hM))
  · exact reg_bgScalars_fam_aux_congr isOpen_univ
      (smoothFam_taylorTrunc (Icc B.tIn τ) p.M (fun t y ↦ B.U t y i)
        (fun a b hab ↦ h.jU_cont i a b hab))
      (fun t _ x _ ↦ (PMU_apply_eq_taylorTrunc B p.M t x i).symm)
  · exact reg_bgScalars_fam_aux_congr isOpen_univ
      (smoothFam_taylorTrunc (Icc B.tIn τ) 1 (fun t y ↦ B.U t y i) (fun a b hab ↦
        h.jU_cont i a b (hab.trans hM)))
      (fun t _ x _ ↦ (PMU_apply_eq_taylorTrunc B 1 t x i).symm)
  · exact smoothFam_taylorTrunc (Icc B.tIn τ) p.M (fun t ↦ B.Om t)
        (fun a b hab ↦ h.jOm_cont a b hab)

/-- Under `RegData` the background quantities that the passed on error reads are continuous in time:
`∂ᵢ(PMTh M - PMTh 1)`, `PMU M - PMU 1` and `∂ᵢ PMOm M` as families, and `G` as a function. -/
theorem reg_bgScalars_fam {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (i : Fin 2) :
    SmoothFam (Icc B.tIn τ) univ (fun t x ↦ pd i (B.PMTh p.M t) x - pd i (B.PMTh 1 t) x) ∧
    SmoothFam (Icc B.tIn τ) univ (fun t x ↦ B.PMU p.M t x i - B.PMU 1 t x i) ∧
    SmoothFam (Icc B.tIn τ) univ (fun t x ↦ pd i (B.PMOm p.M t) x) ∧
    ContinuousOn (fun t ↦ B.G t i) (Icc B.tIn τ) := by
  have hM := reg_solOp_size_aux_M p
  obtain ⟨hTM, hT1, hU, hOm⟩ := reg_bgScalars_fam_aux_taylor h
  obtain ⟨hUM, hU1⟩ := hU i
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact smoothFam_sub isOpen_univ (smoothFam_localOp_aux_pd isOpen_univ hTM i)
        (smoothFam_localOp_aux_pd isOpen_univ hT1 i)
  · exact smoothFam_sub isOpen_univ hUM hU1
  · exact smoothFam_localOp_aux_pd isOpen_univ hOm i
  · have hG : (fun t ↦ B.G t i) = fun t ↦
        B.jTh (if i = 0 then 1 else 0) (if i = 0 then 0 else 1) t := by
      funext t
      obtain ⟨g0, g1⟩ := reg_bgScalars_fam_aux_G B t
      fin_cases i
      · simpa using g0
      · simpa using g1
    rw [hG]
    exact h.jTh_cont _ _ (by split_ifs <;> simp [hM])

/-- A `C^{m+1}` bound on `f` is a `C^m` bound on `∂ᵢ f`. -/
theorem reg_bgScalars_size_aux_pd_le {S : Set R2} (m : ℕ) (f : R2 → ℝ) (i : Fin 2) {b : ℝ}
    (h : Analysis.cnormOn S (m + 1) f ≤ ENNReal.ofReal b) : Analysis.cnormOn S m (pd i f) ≤
      ENNReal.ofReal b :=
  (cnormOn_partialDeriv_le m f i).trans h

/-- On the ball of radius `r₀`, the Taylor polynomials of the background are smooth with `C^{n+1}`
norms at most `CT |R|` under `RegData`. -/
theorem reg_bgScalars_size_aux_taylor (p : LayerParams) (R r₀ : ℝ) (n : ℕ) : ∃ CT : ℝ, 0 ≤ CT ∧
    ∀ {Pr : Profiles} {κ : ℝ} {B : Background} {D : KinData p.M} {τ γ c : ℝ},
      RegData Pr p κ B D τ R γ c r₀ →
      ∀ t ∈ Icc B.tIn τ,
        (ContDiffOn ℝ ∞ (B.PMTh p.M t) (ball (0 : R2) r₀) ∧
          Analysis.cnormOn (ball (0 : R2) r₀) (n + 1) (B.PMTh p.M t) ≤ ENNReal.ofReal (CT * |R|)) ∧
        (ContDiffOn ℝ ∞ (B.PMTh 1 t) (ball (0 : R2) r₀) ∧
          Analysis.cnormOn (ball (0 : R2) r₀) (n + 1) (B.PMTh 1 t) ≤ ENNReal.ofReal (CT * |R|)) ∧
        (∀ i : Fin 2, (ContDiffOn ℝ ∞ (fun x ↦ B.PMU p.M t x i) (ball (0 : R2) r₀) ∧
          Analysis.cnormOn (ball (0 : R2) r₀) (n + 1) (fun x ↦ B.PMU p.M t x i) ≤
            ENNReal.ofReal (CT * |R|)) ∧
          (ContDiffOn ℝ ∞ (fun x ↦ B.PMU 1 t x i) (ball (0 : R2) r₀) ∧
          Analysis.cnormOn (ball (0 : R2) r₀) (n + 1) (fun x ↦ B.PMU 1 t x i) ≤
            ENNReal.ofReal (CT * |R|))) ∧
        (ContDiffOn ℝ ∞ (B.PMOm p.M t) (ball (0 : R2) r₀) ∧
          Analysis.cnormOn (ball (0 : R2) r₀) (n + 1) (B.PMOm p.M t) ≤
            ENNReal.ofReal (CT * |R|)) := by
  obtain ⟨C1, hC10, hC1⟩ := cnormOn_taylorTrunc_le p.M (n + 1) r₀
  obtain ⟨C2, hC20, hC2⟩ := cnormOn_taylorTrunc_le 1 (n + 1) r₀
  have hM := reg_solOp_size_aux_M p
  refine ⟨C1 + C2, by positivity, fun {Pr κ B D τ γ c} h t ht ↦ ?_⟩
  obtain ⟨hTM, hT1, hU, hOm⟩ := reg_bgScalars_fam_aux_taylor h
  have hR : R ≤ |R| := le_abs_self R
  have hR0 : 0 ≤ |R| := abs_nonneg R
  have hjb := h.jets_bd t ht
  have mono1 : ENNReal.ofReal (C1 * |R|) ≤ ENNReal.ofReal ((C1 + C2) * |R|) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  have mono2 : ENNReal.ofReal (C2 * |R|) ≤ ENNReal.ofReal ((C1 + C2) * |R|) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  have sm : ∀ {f : ℝ → R2 → ℝ}, SmoothFam (Icc B.tIn τ) univ f →
      ContDiffOn ℝ ∞ (f t) (ball (0 : R2) r₀) :=
    fun hf ↦ (hf.smooth t ht).mono (subset_univ _)
  refine ⟨⟨sm hTM, ?_⟩, ⟨sm hT1, ?_⟩, fun i ↦ ⟨⟨sm (hU i).1, ?_⟩, ⟨sm (hU i).2, ?_⟩⟩, ⟨sm hOm, ?_⟩⟩
  · exact (hC1 (B.Th t) |R| hR0 (fun a b hab ↦ ((hjb a b hab).1).trans hR)).trans mono1
  · exact (hC2 (B.Th t) |R| hR0 (fun a b hab ↦ ((hjb a b (hab.trans hM)).1).trans hR)).trans mono2
  · have heq : (fun x ↦ B.PMU p.M t x i) = Analysis.taylorTrunc p.M (fun y ↦ B.U t y i) :=
      funext fun x ↦ PMU_apply_eq_taylorTrunc B p.M t x i
    rw [heq]
    exact (hC1 (fun y ↦ B.U t y i) |R| hR0 (fun a b hab ↦
        ((hjb a b hab).2.1 i).trans hR)).trans mono1
  · have heq : (fun x ↦ B.PMU 1 t x i) = Analysis.taylorTrunc 1 (fun y ↦ B.U t y i) :=
      funext fun x ↦ PMU_apply_eq_taylorTrunc B 1 t x i
    rw [heq]
    exact (hC2 (fun y ↦ B.U t y i) |R| hR0 (fun a b hab ↦
        ((hjb a b (hab.trans hM)).2.1 i).trans hR)).trans mono2
  · exact (hC1 (B.Om t) |R| hR0 (fun a b hab ↦ ((hjb a b hab).2.2).trans hR)).trans mono1

/-- The background quantities read by the passed on error are bounded by a constant `C` in `C^n` on
the ball of radius `r₀`, and `|G| ≤ C`, under `RegData` on intervals of length at most `T`. -/
theorem reg_bgScalars_size (Pr : Profiles) (p : LayerParams) (κ T R γ c r₀ : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T → RegData Pr p κ B D τ R γ c r₀ →
      ∀ (i : Fin 2), ∀ t ∈ Icc B.tIn τ,
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
          pd i (B.PMTh p.M t) x - pd i (B.PMTh 1 t) x) ≤
          ENNReal.ofReal C ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ B.PMU p.M t x i - B.PMU 1 t x i) ≤
          ENNReal.ofReal C ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ pd i (B.PMOm p.M t) x) ≤ ENNReal.ofReal C ∧
        |B.G t i| ≤ C := by
  obtain ⟨CT, hCT0, hCT⟩ := reg_bgScalars_size_aux_taylor p R r₀ n
  have hM := reg_solOp_size_aux_M p
  refine ⟨CT * |R| + CT * |R| + |R|, by positivity, fun B D τ _ h i t ht ↦ ?_⟩
  obtain ⟨⟨sTM, bTM⟩, ⟨sT1, bT1⟩, hU, ⟨_, bOm⟩⟩ := hCT h t ht
  obtain ⟨⟨sUM, bUM⟩, ⟨sU1, bU1⟩⟩ := hU i
  have hsmall : ENNReal.ofReal (CT * |R|) ≤ ENNReal.ofReal (CT * |R| + CT * |R| + |R|) :=
    ENNReal.ofReal_le_ofReal (by nlinarith [abs_nonneg R])
  have hmid : ENNReal.ofReal (CT * |R| + CT * |R|) ≤ ENNReal.ofReal (CT * |R| + CT * |R| + |R|) :=
    ENNReal.ofReal_le_ofReal (by nlinarith [abs_nonneg R])
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (cnormOn_sub_le isOpen_ball (cnormOn_add_le_aux_smooth isOpen_ball sTM [i])
      (cnormOn_add_le_aux_smooth isOpen_ball sT1 [i]) (by positivity) (by positivity)
      (reg_bgScalars_size_aux_pd_le n _ i bTM) (reg_bgScalars_size_aux_pd_le n _ i bT1)).trans hmid
  · exact (cnormOn_sub_le isOpen_ball sUM sU1 (by positivity) (by positivity)
      ((cnormOn_mono_order (Nat.le_succ n) _).trans bUM)
        ((cnormOn_mono_order (Nat.le_succ n) _).trans bU1)).trans hmid
  · exact (reg_bgScalars_size_aux_pd_le n _ i bOm).trans hsmall
  · obtain ⟨g0, g1⟩ := reg_bgScalars_fam_aux_G B t
    have hjb := h.jets_bd t ht
    have hGi : |B.G t i| ≤ R := by
      fin_cases i
      · simpa [g0] using (hjb 1 0 (by simpa using hM)).1
      · simpa [g1] using (hjb 0 1 (by simpa using hM)).1
    nlinarith [le_abs_self R, abs_nonneg R, hCT0]

/-- On an open set, the partial derivative of a difference of smooth functions is the difference of
the partial derivatives. -/
theorem reg_bgScalars_lip_aux_pd_sub {S : Set R2} (hS : IsOpen S) {f g : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) (i : Fin 2) :
    EqOn (pd i (fun y ↦ f y - g y)) (fun x ↦ pd i f x - pd i g x) S :=
  cnormOn_sub_le_aux_eq hS hf hg [i]

/-- For `δ`-close backgrounds the Taylor polynomials differ by at most `CS δ` in `C^{n+1}` on the
ball of radius `r₀`. -/
theorem reg_bgScalars_lip_aux_taylor (p : LayerParams) (r₀ : ℝ) (n : ℕ) : ∃ CS : ℝ, 0 ≤ CS ∧
    ∀ {B₁ B₂ : Background} {D₁ D₂ : KinData p.M} {τ δ : ℝ}, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnormOn (ball (0 : R2) r₀) (n + 1) (fun x ↦ B₁.PMTh p.M t x - B₂.PMTh p.M t x) ≤
          ENNReal.ofReal (CS * δ) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) (n + 1) (fun x ↦ B₁.PMTh 1 t x - B₂.PMTh 1 t x) ≤
          ENNReal.ofReal (CS * δ) ∧
        (∀ i : Fin 2,
          Analysis.cnormOn (ball (0 : R2) r₀) (n + 1) (fun x ↦
            B₁.PMU p.M t x i - B₂.PMU p.M t x i) ≤
            ENNReal.ofReal (CS * δ) ∧
          Analysis.cnormOn (ball (0 : R2) r₀) (n + 1) (fun x ↦ B₁.PMU 1 t x i - B₂.PMU 1 t x i) ≤
            ENNReal.ofReal (CS * δ)) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) (n + 1) (fun x ↦ B₁.PMOm p.M t x - B₂.PMOm p.M t x) ≤
          ENNReal.ofReal (CS * δ) := by
  obtain ⟨C1, hC10, hC1⟩ := cnormOn_taylorTrunc_sub_le p.M (n + 1) r₀
  obtain ⟨C2, hC20, hC2⟩ := cnormOn_taylorTrunc_sub_le 1 (n + 1) r₀
  have hM := reg_solOp_size_aux_M p
  refine ⟨C1 + C2, by positivity, fun {B₁ B₂ D₁ D₂ τ δ} hδ hc t ht ↦ ?_⟩
  have mono1 : ENNReal.ofReal (C1 * δ) ≤ ENNReal.ofReal ((C1 + C2) * δ) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  have mono2 : ENNReal.ofReal (C2 * δ) ≤ ENNReal.ofReal ((C1 + C2) * δ) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  refine ⟨?_, ?_, fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · exact (hC1 (B₁.Th t) (B₂.Th t) δ hδ (fun a b hab ↦ hc.jTh t ht a b hab)).trans mono1
  · exact (hC2 (B₁.Th t) (B₂.Th t) δ hδ (fun a b hab ↦ hc.jTh t ht a b (hab.trans hM))).trans mono2
  · have heq : (fun x ↦ B₁.PMU p.M t x i - B₂.PMU p.M t x i) =
        fun x ↦ Analysis.taylorTrunc p.M (fun y ↦ B₁.U t y i) x -
          Analysis.taylorTrunc p.M (fun y ↦ B₂.U t y i) x := by
      funext x; rw [PMU_apply_eq_taylorTrunc, PMU_apply_eq_taylorTrunc]
    rw [heq]
    exact (hC1 _ _ δ hδ (fun a b hab ↦ hc.jU t ht i a b hab)).trans mono1
  · have heq : (fun x ↦ B₁.PMU 1 t x i - B₂.PMU 1 t x i) =
        fun x ↦ Analysis.taylorTrunc 1 (fun y ↦ B₁.U t y i) x -
          Analysis.taylorTrunc 1 (fun y ↦ B₂.U t y i) x := by
      funext x; rw [PMU_apply_eq_taylorTrunc, PMU_apply_eq_taylorTrunc]
    rw [heq]
    exact (hC2 _ _ δ hδ (fun a b hab ↦ hc.jU t ht i a b (hab.trans hM))).trans mono2
  · exact (hC1 (B₁.Om t) (B₂.Om t) δ hδ (fun a b hab ↦ hc.jOm t ht a b hab)).trans mono1

/-- The background quantities read by the passed on error are Lipschitz in the data: for `δ`-close
data they differ by at most `C δ` in `C^n` on the ball, and `|G₁ - G₂| ≤ C δ`. -/
theorem reg_bgScalars_lip (Pr : Profiles) (p : LayerParams) (κ T R γ c r₀ : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T → B₁.tIn = B₂.tIn →
    B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ → ∀ (i : Fin 2), ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
          (pd i (B₁.PMTh p.M t) x - pd i (B₁.PMTh 1 t) x)
          - (pd i (B₂.PMTh p.M t) x - pd i (B₂.PMTh 1 t) x)) ≤ ENNReal.ofReal (C * δ) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ (B₁.PMU p.M t x i - B₁.PMU 1 t x i)
          - (B₂.PMU p.M t x i - B₂.PMU 1 t x i)) ≤ ENNReal.ofReal (C * δ) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
          pd i (B₁.PMOm p.M t) x - pd i (B₂.PMOm p.M t) x) ≤
          ENNReal.ofReal (C * δ) ∧
        |B₁.G t i - B₂.G t i| ≤ C * δ := by
  obtain ⟨CS, hCS0, hCS⟩ := reg_bgScalars_lip_aux_taylor p r₀ n
  obtain ⟨CT, _, hCT⟩ := reg_bgScalars_size_aux_taylor p R r₀ n
  have hM := reg_solOp_size_aux_M p
  refine ⟨CS + CS + 1, by positivity, fun B₁ B₂ D₁ D₂ τ _ htIn _ h₁ h₂ δ hδ hclose i t ht ↦ ?_⟩
  have ht2 : t ∈ Icc B₂.tIn τ := by rw [← htIn]; exact ht
  obtain ⟨dTM, dT1, dU, dOm⟩ := hCS hδ hclose t ht
  obtain ⟨dUM, dU1⟩ := dU i
  obtain ⟨⟨s1TM, -⟩, ⟨s1T1, -⟩, s1U, ⟨s1Om, -⟩⟩ := hCT h₁ t ht
  obtain ⟨⟨s2TM, -⟩, ⟨s2T1, -⟩, s2U, ⟨s2Om, -⟩⟩ := hCT h₂ t ht2
  obtain ⟨⟨s1UM, -⟩, ⟨s1U1, -⟩⟩ := s1U i
  obtain ⟨⟨s2UM, -⟩, ⟨s2U1, -⟩⟩ := s2U i
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  have hmid : ENNReal.ofReal (CS * δ + CS * δ) ≤ ENNReal.ofReal ((CS + CS + 1) * δ) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  have hsmall : ENNReal.ofReal (CS * δ) ≤ ENNReal.ofReal ((CS + CS + 1) * δ) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : EqOn (fun x ↦ (pd i (B₁.PMTh p.M t) x - pd i (B₁.PMTh 1 t) x) -
        (pd i (B₂.PMTh p.M t) x - pd i (B₂.PMTh 1 t) x))
        (fun x ↦ pd i (fun y ↦ B₁.PMTh p.M t y - B₂.PMTh p.M t y) x -
          pd i (fun y ↦ B₁.PMTh 1 t y - B₂.PMTh 1 t y) x)
        (ball (0 : R2) r₀) := fun x hx ↦ by
      have e1 := reg_bgScalars_lip_aux_pd_sub hS s1TM s2TM i hx
      have e2 := reg_bgScalars_lip_aux_pd_sub hS s1T1 s2T1 i hx
      simp only [] at e1 e2 ⊢
      rw [e1, e2]; ring
    rw [cnormOn_congr hS heq n]
    exact (cnormOn_sub_le hS (cnormOn_add_le_aux_smooth hS (s1TM.sub s2TM) [i])
      (cnormOn_add_le_aux_smooth hS (s1T1.sub s2T1) [i]) (by positivity) (by positivity)
      (reg_bgScalars_size_aux_pd_le n _ i dTM) (reg_bgScalars_size_aux_pd_le n _ i dT1)).trans hmid
  · have heq : EqOn (fun x ↦
        (B₁.PMU p.M t x i - B₁.PMU 1 t x i) - (B₂.PMU p.M t x i - B₂.PMU 1 t x i))
        (fun x ↦ (B₁.PMU p.M t x i - B₂.PMU p.M t x i) - (B₁.PMU 1 t x i - B₂.PMU 1 t x i))
          (ball (0 : R2) r₀) :=
      fun x _ ↦ by ring
    rw [cnormOn_congr hS heq n]
    exact (cnormOn_sub_le hS (s1UM.sub s2UM) (s1U1.sub s2U1) (by positivity) (by positivity)
      ((cnormOn_mono_order (Nat.le_succ n) _).trans dUM)
        ((cnormOn_mono_order (Nat.le_succ n) _).trans dU1)).trans hmid
  · have heq : EqOn (fun x ↦ pd i (B₁.PMOm p.M t) x - pd i (B₂.PMOm p.M t) x)
        (pd i (fun y ↦ B₁.PMOm p.M t y - B₂.PMOm p.M t y)) (ball (0 : R2) r₀) := fun x hx ↦
      (reg_bgScalars_lip_aux_pd_sub hS s1Om s2Om i hx).symm
    rw [cnormOn_congr hS heq n]
    exact (reg_bgScalars_size_aux_pd_le n _ i dOm).trans hsmall
  · obtain ⟨g10, g11⟩ := reg_bgScalars_fam_aux_G B₁ t
    obtain ⟨g20, g21⟩ := reg_bgScalars_fam_aux_G B₂ t
    have hGi : |B₁.G t i - B₂.G t i| ≤ δ := by
      fin_cases i
      · simpa [g10, g20] using hclose.jTh t ht 1 0 (by simpa using hM)
      · simpa [g11, g21] using hclose.jTh t ht 0 1 (by simpa using hM)
    nlinarith [hCS0]

/-- Each slot of `presGrad X N i P` is a continuous family of smooth functions when the phase and
the coefficients are. -/
private theorem reg_presGrad_pkg_aux_fam {I : Set ℝ} {X : ℝ → R2 → ℝ} (hX : SmoothFam I univ X)
    (N : ℝ) (i : Fin 2)
    {P : Analysis.Pres} (hfam : ∀ (l : ℕ) (q : Fin 2), SmoothFam I univ (P.g l q))
    (l : ℕ) (s : Fin 2) :
    SmoothFam I univ ((presGrad X N i P).g l s) := by
  have hg0 : SmoothFam I univ (fun t x ↦ pd i (P.g l 0 t) x) :=
    smoothFam_localOp_aux_pd isOpen_univ (hfam l 0) i
  have hg1 : SmoothFam I univ (fun t x ↦ pd i (P.g l 1 t) x) :=
    smoothFam_localOp_aux_pd isOpen_univ (hfam l 1) i
  have hφ : SmoothFam I univ (fun t x ↦ N * l * pd i (X t) x) :=
    smoothFam_mul isOpen_univ (smoothFam_const univ (c := fun _ : ℝ ↦ N * l) continuousOn_const)
      (smoothFam_localOp_aux_pd isOpen_univ hX i)
  by_cases hs : s = 0
  · subst hs
    exact reg_bgScalars_fam_aux_congr isOpen_univ
        (smoothFam_sub isOpen_univ hg0 (smoothFam_mul isOpen_univ (hfam l 1) hφ))
      (fun t _ x _ ↦ by simp [presGrad])
  · have hs1 : s = 1 := by fin_cases s <;> simp_all
    subst hs1
    exact reg_bgScalars_fam_aux_congr isOpen_univ
        (smoothFam_add isOpen_univ hg1 (smoothFam_mul isOpen_univ (hfam l 0) hφ))
      (fun t _ x _ ↦ by simp [presGrad])

/-- Where all coefficients of harmonic `l` vanish on an open set, so do both slots of
`presGrad X N i P`. -/
private theorem reg_presGrad_pkg_aux_zero (X : ℝ → R2 → ℝ) (N : ℝ) (i : Fin 2)
    (P : Analysis.Pres) (l : ℕ)
    (s : Fin 2) (t : ℝ)
    {U : Set R2} (hU : IsOpen U) (hg : ∀ q : Fin 2, ∀ x ∈ U, P.g l q t x = 0) :
    ∀ x ∈ U, (presGrad X N i P).g l s t x = 0 := by
  intro x hx
  have h0 := Layer.pd_eq_zero_of_eqOn_zero hU (hg 0) i x hx
  have h1 := Layer.pd_eq_zero_of_eqOn_zero hU (hg 1) i x hx
  change (if s = 0 then pd i (P.g l 0 t) x - P.g l 1 t x * (N * l * pd i (X t) x)
    else pd i (P.g l 1 t) x + P.g l 0 t x * (N * l * pd i (X t) x)) = 0
  split_ifs <;> simp [h0, h1, hg 0 x hx, hg 1 x hx]

/-- Under `RegData` the gradient presentation `presGrad D.X N i P` of a packaged presentation is
packaged. -/
theorem reg_presGrad_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) (i : Fin 2) (P : Analysis.Pres)
    (hP : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) P) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (presGrad D.X N i P) := by
  have hX : SmoothFam (Icc B.tIn τ) univ (fun t x ↦ D.X t x) :=
    smoothFam_polyEval (Icc B.tIn τ) D.Xt h.Xt_cont
  refine ⟨fun l s ↦ reg_presGrad_pkg_aux_fam hX N i hP.fam l s, fun l s t ht ↦
      ?_, fun l hl s t ht x ↦ ?_⟩
  · have hcl : IsClosed (tsupport (P.g l 0 t) ∪ tsupport (P.g l 1 t)) :=
      (isClosed_tsupport _).union (isClosed_tsupport _)
    refine (closure_minimal (fun x hx ↦ ?_) hcl).trans
        (union_subset (hP.supp l 0 t ht) (hP.supp l 1 t ht))
    by_contra hx'
    refine hx (reg_presGrad_pkg_aux_zero D.X N i P l s t hcl.isOpen_compl (fun q y hy ↦
      image_eq_zero_of_notMem_tsupport fun h' ↦ hy ?_) x hx')
    fin_cases q
    · exact Or.inl h'
    · exact Or.inr h'
  · exact reg_presGrad_pkg_aux_zero D.X N i P l s t isOpen_univ (fun q y _ ↦
        hP.clean l hl q t ht y) x (mem_univ x)

/-- A `C^{m'}` bound on the plane is a `C^m` bound on any set for `m ≤ m'`. -/
theorem reg_presGrad_size_aux_le_of_cnorm (S : Set R2) {m m' : ℕ} (hm : m ≤ m') (g : R2 → ℝ) {b : ℝ}
    (h : Analysis.cnorm m' g ≤ ENNReal.ofReal b) : Analysis.cnormOn S m g ≤ ENNReal.ofReal b :=
  (cnormOn_mono_order hm g).trans (((Analysis.cnormOn_mono_set (subset_univ S) m' g).trans
    (Analysis.cnormOn_univ m' g).le).trans h)

/-- The two slots of `presGrad X N i P`: `∂ᵢ g₀ - g₁ N l ∂ᵢX` and `∂ᵢ g₁ + g₀ N l ∂ᵢX`. -/
private theorem reg_presGrad_size_aux_slots (X : ℝ → R2 → ℝ) (N : ℝ) (i : Fin 2) (P : Analysis.Pres)
    (l : ℕ) (t : ℝ) :
    (presGrad X N i P).g l 0 t =
      (fun x ↦ pd i (P.g l 0 t) x - P.g l 1 t x * (N * l * pd i (X t) x)) ∧
    (presGrad X N i P).g l 1 t =
      (fun x ↦ pd i (P.g l 1 t) x + P.g l 0 t x * (N * l * pd i (X t) x)) := by
  constructor <;> funext x <;> simp [presGrad]

/-- The phase derivative `N l ∂ᵢX` of a polynomial phase with `‖Xt‖ ≤ R` is smooth on the ball, with
`C^n` norm at most a constant `Φ`. -/
private theorem reg_presGrad_size_aux_phase (Mdeg : ℕ) (N R r₀ : ℝ) (l n : ℕ) : ∃ Φ : ℝ, 0 ≤ Φ ∧
    ∀ Xt : Analysis.Poly Mdeg, ‖Xt‖ ≤ R → ∀ i : Fin 2,
      ContDiffOn ℝ ∞ (fun x ↦ N * l * pd i (Analysis.Poly.eval Xt) x) (ball (0 : R2) r₀) ∧
      Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ N * l * pd i (Analysis.Poly.eval Xt) x) ≤
        ENNReal.ofReal Φ := by
  obtain ⟨CX, hCX0, hCX⟩ := cnormOn_polyEval_le Mdeg (n + 1) r₀
  refine ⟨|N * l| * (CX * |R|), by positivity, fun Xt hXt i ↦ ⟨?_, ?_⟩⟩
  · exact contDiffOn_const.mul
        (cnormOn_add_le_aux_smooth isOpen_ball (Analysis.D3_2_equiv_aux2 Xt).contDiffOn [i])
  · have h1 : Analysis.cnormOn (ball (0 : R2) r₀) n (pd i (Analysis.Poly.eval Xt)) ≤
        ENNReal.ofReal (CX * |R|) :=
      (cnormOn_partialDeriv_le n _ i).trans ((hCX Xt).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hXt.trans (le_abs_self R)) hCX0)))
    exact cnormOn_const_mul_le (N * l) h1

/-- The gradient presentation of a packaged presentation of size `β` in `C^{n+1}` has `C^n` norm at
most `C β`, uniformly over data with `RegData` on intervals of length at most `T`. -/
theorem reg_presGrad_size (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (l n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (i : Fin 2) (P : Analysis.Pres) (β : ℝ), 0 ≤ β →
      PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) P → PresSize (Icc B.tIn τ) (n + 1) β P →
      ∀ (s : Fin 2), ∀ t ∈ Icc B.tIn τ,
        Analysis.cnorm n ((presGrad D.X N i P).g l s t) ≤ ENNReal.ofReal (C * β) := by
  obtain ⟨Φ, hΦ0, hΦ⟩ := reg_presGrad_size_aux_phase p.M N R r₀ l n
  refine ⟨1 + 2 ^ n * Φ, by positivity, fun B D τ _ h i P β hβ hP hPs s t ht ↦ ?_⟩
  have hρr : γ * p.ell < r₀ := h.radii
  have hsub : Raw.seedSupp Pr p B D t ⊆ closedBall (0 : R2) (γ * p.ell) := seedSupp_subset h t ht
  obtain ⟨hφs, hφb⟩ := hΦ (D.Xt t) (h.Xt_bd t ht) i
  have hvan : ∀ x : R2, γ * p.ell < ‖x‖ → (presGrad D.X N i P).g l s t x = 0 := by
    intro x hx
    have hUo : IsOpen (closedBall (0 : R2) (γ * p.ell))ᶜ := isClosed_closedBall.isOpen_compl
    refine reg_presGrad_pkg_aux_zero D.X N i P l s t hUo (fun q y hy ↦
      image_eq_zero_of_notMem_tsupport fun h' ↦ hy ((hP.supp l q t ht).trans hsub h')) x ?_
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; exact hx
  rw [cnorm_eq_cnormOn_ball_of_vanish hρr hvan n]
  have hg : ∀ q, ContDiffOn ℝ ∞ (P.g l q t) (ball (0 : R2) r₀) := fun q ↦
    ((hP.fam l q).smooth t ht).mono (subset_univ _)
  have hgpd : ∀ q, ContDiffOn ℝ ∞ (pd i (P.g l q t)) (ball (0 : R2) r₀) := fun q ↦
    cnormOn_add_le_aux_smooth isOpen_ball (hg q) [i]
  have bpd : ∀ q, Analysis.cnormOn (ball (0 : R2) r₀) n (pd i (P.g l q t)) ≤
      ENNReal.ofReal β := fun q ↦
    (cnormOn_partialDeriv_le n _ i).trans
      (reg_presGrad_size_aux_le_of_cnorm _ le_rfl _ (hPs l q t ht))
  have bg : ∀ q, Analysis.cnormOn (ball (0 : R2) r₀) n (P.g l q t) ≤ ENNReal.ofReal β := fun q ↦
    reg_presGrad_size_aux_le_of_cnorm _ (Nat.le_succ n) _ (hPs l q t ht)
  have hprs : ∀ q, ContDiffOn ℝ ∞ (fun x ↦ P.g l q t x * (N * l * pd i (D.X t) x))
      (ball (0 : R2) r₀) := fun q ↦
    (hg q).mul hφs
  have bprod : ∀ q, Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
      P.g l q t x * (N * l * pd i (D.X t) x)) ≤
      ENNReal.ofReal (2 ^ n * β * Φ) :=
        fun q ↦ cnormOn_mul_le isOpen_ball (hg q) hφs hβ hΦ0 (bg q) hφb
  have hfin : β + 2 ^ n * β * Φ = (1 + 2 ^ n * Φ) * β := by ring
  obtain ⟨e0, e1⟩ := reg_presGrad_size_aux_slots D.X N i P l t
  have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  rcases hs01 with rfl | rfl
  · rw [e0]
    exact (cnormOn_sub_le isOpen_ball (hgpd 0) (hprs 1) hβ (by positivity) (bpd 0) (bprod 1)).trans
      (ENNReal.ofReal_le_ofReal hfin.le)
  · rw [e1]
    exact (cnormOn_add_le isOpen_ball (hgpd 1) (hprs 0) hβ (by positivity) (bpd 1) (bprod 0)).trans
      (ENNReal.ofReal_le_ofReal hfin.le)

/-- The phase derivatives of two polynomial phases within `δ` differ by at most `CΦ δ` in `C^n` on
the ball. -/
private theorem reg_presGrad_lip_aux_phase_sub (Mdeg : ℕ) (N r₀ : ℝ) (l n : ℕ) : ∃ CΦ : ℝ, 0 ≤ CΦ ∧
    ∀ (Xt₁ Xt₂ : Analysis.Poly Mdeg) (δ : ℝ), ‖Xt₁ - Xt₂‖ ≤ δ → ∀ i : Fin 2,
      Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦ N * l * pd i (Analysis.Poly.eval Xt₁) x
        - N * l * pd i (Analysis.Poly.eval Xt₂) x) ≤ ENNReal.ofReal (CΦ * δ) := by
  obtain ⟨CX, hCX0, hCX⟩ := cnormOn_polyEval_le Mdeg (n + 1) r₀
  refine ⟨|N * l| * CX, by positivity, fun Xt₁ Xt₂ δ hδ i ↦ ?_⟩
  have hpd : ∀ x, pd i (Analysis.Poly.eval Xt₁) x - pd i (Analysis.Poly.eval Xt₂) x =
      pd i (Analysis.Poly.eval (Xt₁ - Xt₂)) x := by
    intro x
    have h1 : DifferentiableAt ℝ (Analysis.Poly.eval Xt₁) x :=
      ((Analysis.D3_2_equiv_aux2 Xt₁).differentiable (by simp)).differentiableAt
    have h2 : DifferentiableAt ℝ (Analysis.Poly.eval Xt₂) x :=
      ((Analysis.D3_2_equiv_aux2 Xt₂).differentiable (by simp)).differentiableAt
    have he : Analysis.Poly.eval (Xt₁ - Xt₂) = fun y ↦
        Analysis.Poly.eval Xt₁ y - Analysis.Poly.eval Xt₂ y := by
      funext y; rw [polyEval_sub]
    unfold pd
    rw [he, fderiv_fun_sub h1 h2]
    rfl
  have heq : (fun x ↦ N * l * pd i (Analysis.Poly.eval Xt₁) x -
      N * l * pd i (Analysis.Poly.eval Xt₂) x) =
      fun x ↦ (N * l) * pd i (Analysis.Poly.eval (Xt₁ - Xt₂)) x := by grind
  rw [heq]
  have h1 : Analysis.cnormOn (ball (0 : R2) r₀) n (pd i (Analysis.Poly.eval (Xt₁ - Xt₂))) ≤
      ENNReal.ofReal (CX * δ) :=
    (cnormOn_partialDeriv_le n _ i).trans ((hCX _).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hδ hCX0)))
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  exact (cnormOn_const_mul_le (N * l) h1).trans (le_of_eq (by ring_nf))

/-- The gradient presentation is Lipschitz: for `δ`-close data and presentations of size `β'` in
`C^{n+1}` that differ by `βd` there, the outputs differ by at most `L (βd + β' δ)` in `C^n`. -/
theorem reg_presGrad_lip (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (l n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ (δ : ℝ), 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ (i : Fin 2) (P₁ P₂ : Analysis.Pres) (β' βd : ℝ), 0 ≤ β' → 0 ≤ βd →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) P₁ →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) P₂ →
      PresSize (Icc B₁.tIn τ) (n + 1) β' P₁ → PresSize (Icc B₁.tIn τ) (n + 1) β' P₂ →
      PresDiff (Icc B₁.tIn τ) (n + 1) βd P₁ P₂ →
      ∀ (s : Fin 2), ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n (fun x ↦
          (presGrad D₁.X N i P₁).g l s t x - (presGrad D₂.X N i P₂).g l s t x) ≤
          ENNReal.ofReal (L * (βd + β' * δ)) := by
  obtain ⟨Φ, hΦ0, hΦ⟩ := reg_presGrad_size_aux_phase p.M N R r₀ l n
  obtain ⟨CΦ, hCΦ0, hCΦ⟩ := reg_presGrad_lip_aux_phase_sub p.M N r₀ l n
  refine ⟨1 + 2 ^ n * Φ + 2 ^ n * CΦ, by positivity,
    fun B₁ B₂ D₁ D₂ τ _ htIn _ h₁ h₂ δ hδ hclose i P₁ P₂ β' βd hβ' hβd hP₁ hP₂ _ hs₂ hd s t ht ↦ ?_⟩
  have ht2 : t ∈ Icc B₂.tIn τ := by rw [← htIn]; exact ht
  have hρr : γ * p.ell < r₀ := h₁.radii
  have hsub1 : Raw.seedSupp Pr p B₁ D₁ t ⊆ closedBall (0 : R2) (γ * p.ell) :=
    seedSupp_subset h₁ t ht
  have hsub2 : Raw.seedSupp Pr p B₂ D₂ t ⊆ closedBall (0 : R2) (γ * p.ell) :=
    seedSupp_subset h₂ t ht2
  obtain ⟨hφ1s, hφ1b⟩ := hΦ (D₁.Xt t) (h₁.Xt_bd t ht) i
  obtain ⟨hφ2s, _⟩ := hΦ (D₂.Xt t) (h₂.Xt_bd t ht2) i
  have hψb := hCΦ (D₁.Xt t) (D₂.Xt t) δ (hclose.Xt t ht) i
  have hvan : ∀ x : R2, γ * p.ell < ‖x‖ →
      (presGrad D₁.X N i P₁).g l s t x - (presGrad D₂.X N i P₂).g l s t x = 0 := by
    intro x hx
    have hUo : IsOpen (closedBall (0 : R2) (γ * p.ell))ᶜ := isClosed_closedBall.isOpen_compl
    have hxU : x ∈ (closedBall (0 : R2) (γ * p.ell))ᶜ := by
      rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; exact hx
    rw [reg_presGrad_pkg_aux_zero D₁.X N i P₁ l s t hUo (fun q y hy ↦
        image_eq_zero_of_notMem_tsupport fun h' ↦ hy ((hP₁.supp l q t ht).trans hsub1 h')) x hxU,
      reg_presGrad_pkg_aux_zero D₂.X N i P₂ l s t hUo (fun q y hy ↦
        image_eq_zero_of_notMem_tsupport fun h' ↦
          hy ((hP₂.supp l q t ht).trans hsub2 h')) x hxU, sub_zero]
  rw [cnorm_eq_cnormOn_ball_of_vanish hρr hvan n]
  have hg1 : ∀ q, ContDiffOn ℝ ∞ (P₁.g l q t) (ball (0 : R2) r₀) :=
    fun q ↦ ((hP₁.fam l q).smooth t ht).mono (subset_univ _)
  have hg2 : ∀ q, ContDiffOn ℝ ∞ (P₂.g l q t) (ball (0 : R2) r₀) :=
    fun q ↦ ((hP₂.fam l q).smooth t ht).mono (subset_univ _)
  have hgd : ∀ q, ContDiffOn ℝ ∞ (fun y ↦ P₁.g l q t y - P₂.g l q t y) (ball (0 : R2) r₀) :=
    fun q ↦ (hg1 q).sub (hg2 q)
  have bd : ∀ q, Analysis.cnormOn (ball (0 : R2) r₀) n (fun y ↦ P₁.g l q t y - P₂.g l q t y) ≤
      ENNReal.ofReal βd := fun q ↦
    reg_presGrad_size_aux_le_of_cnorm _ (Nat.le_succ n) _ (hd.2 l q t ht)
  have bdpd : ∀ q, Analysis.cnormOn (ball (0 : R2) r₀) n
      (pd i (fun y ↦ P₁.g l q t y - P₂.g l q t y)) ≤
      ENNReal.ofReal βd :=
    fun q ↦ (cnormOn_partialDeriv_le n _ i).trans
      (reg_presGrad_size_aux_le_of_cnorm _ le_rfl _ (hd.2 l q t ht))
  have b2 : ∀ q, Analysis.cnormOn (ball (0 : R2) r₀) n (P₂.g l q t) ≤ ENNReal.ofReal β' := fun q ↦
    reg_presGrad_size_aux_le_of_cnorm _ (Nat.le_succ n) _ (hs₂ l q t ht)
  have hψs : ContDiffOn ℝ ∞ (fun x ↦ N * l * pd i (D₁.X t) x - N * l * pd i (D₂.X t) x)
      (ball (0 : R2) r₀) :=
    hφ1s.sub hφ2s
  have key : ∀ (q q' : Fin 2) (σ : ℝ), |σ| = 1 →
      Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
        (pd i (P₁.g l q t) x + σ * (P₁.g l q' t x * (N * l * pd i (D₁.X t) x)))
          - (pd i (P₂.g l q t) x + σ * (P₂.g l q' t x * (N * l * pd i (D₂.X t) x))))
        ≤ ENNReal.ofReal ((1 + 2 ^ n * Φ + 2 ^ n * CΦ) * (βd + β' * δ)) := by
    intro q q' σ hσ
    have heq : EqOn (fun x ↦ (pd i (P₁.g l q t) x + σ * (P₁.g l q' t x * (N * l * pd i (D₁.X t) x)))
          - (pd i (P₂.g l q t) x + σ * (P₂.g l q' t x * (N * l * pd i (D₂.X t) x))))
        (fun x ↦ pd i (fun y ↦ P₁.g l q t y - P₂.g l q t y) x + σ *
          ((P₁.g l q' t x - P₂.g l q' t x) * (N * l * pd i (D₁.X t) x)
            + P₂.g l q' t x * (N * l * pd i (D₁.X t) x - N * l * pd i (D₂.X t) x))) (ball (0 :
              R2) r₀) := fun x hx ↦ by
      have := reg_bgScalars_lip_aux_pd_sub isOpen_ball (hg1 q) (hg2 q) i hx
      simp only [] at this ⊢
      rw [this]; ring
    rw [cnormOn_congr isOpen_ball heq n]
    have t2a := cnormOn_mul_le isOpen_ball (hgd q') hφ1s hβd hΦ0 (bd q') hφ1b
    have t2b := cnormOn_mul_le isOpen_ball (hg2 q') hψs hβ' (by positivity) (b2 q') hψb
    have t2 := cnormOn_const_mul_le σ
      (cnormOn_add_le isOpen_ball ((hgd q').mul hφ1s) ((hg2 q').mul hψs) (by positivity)
        (by positivity) t2a t2b)
    refine (cnormOn_add_le isOpen_ball (cnormOn_add_le_aux_smooth isOpen_ball (hgd q) [i])
      (contDiffOn_const.mul (((hgd q').mul hφ1s).add ((hg2 q').mul hψs))) hβd (by positivity)
        (bdpd q) t2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hσ, one_mul]
    have h2n : (0 : ℝ) ≤ 2 ^ n := by positivity
    nlinarith [mul_nonneg h2n (mul_nonneg hΦ0 (mul_nonneg hβ' hδ)),
        mul_nonneg h2n (mul_nonneg hCΦ0 hβd),
      mul_nonneg hβ' hδ, mul_nonneg h2n (mul_nonneg hΦ0 hβd),
        mul_nonneg h2n (mul_nonneg hCΦ0 (mul_nonneg hβ' hδ))]
  obtain ⟨e10, e11⟩ := reg_presGrad_size_aux_slots D₁.X N i P₁ l t
  obtain ⟨e20, e21⟩ := reg_presGrad_size_aux_slots D₂.X N i P₂ l t
  have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  rcases hs01 with rfl | rfl
  · have := key 0 1 (-1) (by norm_num)
    rw [e10, e20]
    refine le_trans (le_of_eq (cnormOn_congr isOpen_ball (fun x _ ↦ ?_) n)) this
    ring
  · have := key 1 0 1 (by norm_num)
    rw [e11, e21]
    refine le_trans (le_of_eq (cnormOn_congr isOpen_ball (fun x _ ↦ ?_) n)) this
    ring

/-- `requad q 0 0 s = 0`. -/
theorem reg_uFrPres_pkg_aux_requad_zero (q s : Fin 2) : requad q 0 0 s = 0 := by
  unfold requad
  split_ifs <;> simp

/-- The slot coefficient `requad q a b s` of two continuous families of smooth functions on an open
set is such a family. -/
theorem reg_uFrPres_pkg_aux_requad {α : Type*} [TopologicalSpace α] {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {a b : α → R2 → ℝ} (ha : SmoothFam Q S a) (hb : SmoothFam Q S b) (q s : Fin 2) :
    SmoothFam Q S (fun p x ↦ requad q (a p x) (b p x) s) := by
  have hb' : SmoothFam Q S (fun p x ↦ -b p x) :=
    reg_bgScalars_fam_aux_congr hS
      (smoothFam_sub hS (smoothFam_const S (c := fun _ ↦ (0 : ℝ)) continuousOn_const) hb)
      (fun p _ x _ ↦ by simp)
  fin_cases q <;> fin_cases s
  · exact reg_bgScalars_fam_aux_congr hS ha (fun _ _ _ _ ↦ by simp [requad])
  · exact reg_bgScalars_fam_aux_congr hS hb (fun _ _ _ _ ↦ by simp [requad])
  · exact reg_bgScalars_fam_aux_congr hS hb' (fun _ _ _ _ ↦ by simp [requad])
  · exact reg_bgScalars_fam_aux_congr hS ha (fun _ _ _ _ ↦ by simp [requad])

/-- The linear part of a polynomial depends continuously on the polynomial. -/
theorem reg_uFrPres_pkg_aux_linVec_cont (M : ℕ) :
    Continuous (Analysis.Poly.linVec : Analysis.Poly M → R2) := by
  apply LipschitzWith.continuous (K := 2)
  refine LipschitzWith.of_dist_le_mul fun G G' ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have := (linVec_sub_le G G').1
  exact_mod_cast this

/-- Under `RegData` the wave vector `ξ` and the frozen velocity coefficient `(l ξ)^⊥_m / |l ξ|^2`
are continuous in time. The coefficient vanishes when `l N = 0` and `|l ξ| ≥ |l N| c` otherwise. -/
theorem reg_uFrPres_pkg_aux_coef_cont {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) (m : Fin 2) (l : ℕ) :
    ContinuousOn (fun t ↦ D.xi N t) (Icc B.tIn τ) ∧
    ContinuousOn (fun t ↦ perp ((l : ℝ) • D.xi N t) m / ‖(l : ℝ) • D.xi N t‖ ^ 2) (Icc B.tIn τ) ∧
    ((l : ℝ) * N = 0 → ∀ t, perp ((l : ℝ) • D.xi N t) m / ‖(l : ℝ) • D.xi N t‖ ^ 2 = 0) ∧
    ((l : ℝ) * N ≠ 0 → ∀ t ∈ Icc B.tIn τ, |(l : ℝ) * N| * c ≤ ‖(l : ℝ) • D.xi N t‖) := by
  have hξ : ContinuousOn (fun t ↦ D.xi N t) (Icc B.tIn τ) := by
    change ContinuousOn (fun t ↦ N • Analysis.Poly.linVec (D.Xt t)) (Icc B.tIn τ)
    exact ((reg_uFrPres_pkg_aux_linVec_cont p.M).comp_continuousOn h.Xt_cont).const_smul N
  have hsm : ∀ t, (l : ℝ) • D.xi N t = ((l : ℝ) * N) • D.xiN t := fun t ↦ by
    change (l : ℝ) • (N • D.xiN t) = _
    rw [smul_smul]
  have hzero : (l : ℝ) * N = 0 → ∀ t, perp ((l : ℝ) • D.xi N t) m / ‖(l : ℝ) • D.xi N t‖ ^ 2 =
      0 := fun h0 t ↦ by
    cas
  have hlow : (l : ℝ) * N ≠ 0 → ∀ t ∈ Icc B.tIn τ, |(l : ℝ) * N| * c ≤ ‖(l : ℝ) • D.xi N t‖ :=
    fun _ t ht ↦ by
    rw [hsm t, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.xiN_bd t ht) (abs_nonneg _)
  refine ⟨hξ, ?_, hzero, hlow⟩
  by_cases h0 : (l : ℝ) * N = 0
  · have : (fun t ↦ perp ((l : ℝ) • D.xi N t) m / ‖(l : ℝ) • D.xi N t‖ ^ 2) = fun _ ↦
        0 := funext (hzero h0)
    rw [this]; exact continuousOn_const
  · have hv : ContinuousOn (fun t ↦ (l : ℝ) • D.xi N t)
        (Icc B.tIn τ) := (continuous_const_smul (l : ℝ)).comp_continuousOn hξ
    refine ContinuousOn.div ?_ ((continuous_norm.comp_continuousOn hv).pow 2) fun t ht ↦ ?_
    · exact (EuclideanSpace.proj m : R2 →L[ℝ] ℝ).continuous.comp_continuousOn
        (Tower.frame2D_facts_aux_perp_continuous.comp_continuousOn hv)
    · have hpos : 0 < |(l : ℝ) * N| * c := mul_pos (abs_pos.2 h0) h.c_pos
      exact pow_ne_zero 2 (ne_of_gt (hpos.trans_le (hlow h0 t ht)))

/-- Where all coefficients of harmonic `l` vanish, so do the slots of the frozen velocity
presentation. -/
private theorem reg_uFrPres_pkg_aux_out_zero (ξ : ℝ → R2) (P : Analysis.Pres) (m : Fin 2)
    (l : ℕ) (s : Fin 2)
    (t : ℝ) (x : R2)
    (hg : ∀ q : Fin 2, P.g l q t x = 0) : (uFrPres ξ P m).g l s t x = 0 := by
  change ∑ q : Fin 2, requad q (P.g l q t x * perp ((l : ℝ) • ξ t) m / ‖(l : ℝ) • ξ t‖ ^ 2) 0 s = 0
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [hg q, zero_mul, zero_div, reg_uFrPres_pkg_aux_requad_zero]

/-- Under `RegData` the frozen plane-wave velocity presentation of a packaged presentation is
packaged. -/
theorem reg_uFrPres_pkg {Pr : Profiles} {p : LayerParams} {κ : ℝ} {B : Background} {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) (P : Analysis.Pres)
    (hP : PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) P) (m : Fin 2) :
    PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) (uFrPres (D.xi N) P m) := by
  obtain ⟨_, -, -, -⟩ := reg_uFrPres_pkg_aux_coef_cont h N m 0
  refine ⟨fun l s ↦ ?_, fun l s t ht ↦ ?_, fun l hl s t ht x ↦ ?_⟩
  · obtain ⟨-, hc, -, -⟩ := reg_uFrPres_pkg_aux_coef_cont h N m l
    have hfam : SmoothFam (Icc B.tIn τ) univ (fun t x ↦ ∑ q : Fin 2,
        requad q (P.g l q t x * (perp ((l : ℝ) • D.xi N t) m / ‖(l : ℝ) • D.xi N t‖ ^ 2)) 0 s) :=
      smoothFam_sum isOpen_univ Finset.univ _ fun q _ ↦
        reg_uFrPres_pkg_aux_requad isOpen_univ
          (smoothFam_mul isOpen_univ (hP.fam l q) (smoothFam_const univ hc))
          (smoothFam_const univ (c := fun _ : ℝ ↦ (0 : ℝ)) continuousOn_const) q s
    refine reg_bgScalars_fam_aux_congr isOpen_univ hfam fun t _ x _ ↦ ?_
    change _ = ∑ q : Fin 2, requad q (P.g l q t x * perp ((l : ℝ) • D.xi N t) m /
        ‖(l : ℝ) • D.xi N t‖ ^ 2) 0 s
    simp only [mul_div_assoc]
  · have hcl : IsClosed (tsupport (P.g l 0 t) ∪ tsupport (P.g l 1 t)) :=
      (isClosed_tsupport _).union (isClosed_tsupport _)
    refine (closure_minimal (fun x hx ↦ ?_) hcl).trans
        (union_subset (hP.supp l 0 t ht) (hP.supp l 1 t ht))
    by_contra hx'
    refine hx (reg_uFrPres_pkg_aux_out_zero _ P m l s t x fun q ↦
        image_eq_zero_of_notMem_tsupport fun h' ↦ hx' ?_)
    fin_cases q
    · exact Or.inl h'
    · exact Or.inr h'
  · exact reg_uFrPres_pkg_aux_out_zero _ P m l s t x fun q ↦ hP.clean l hl q t ht x

/-- Under `RegData` the frozen velocity coefficient is bounded by `|N|⁻¹ |c|⁻¹`. -/
private theorem reg_uFrPres_size_aux_coef_bd {Pr : Profiles} {p : LayerParams} {κ : ℝ}
    {B : Background}
    {D : KinData p.M}
    {τ R γ c r₀ : ℝ} (h : RegData Pr p κ B D τ R γ c r₀) (N : ℝ) (m : Fin 2) (l : ℕ) :
    ∀ t ∈ Icc B.tIn τ, |perp ((l : ℝ) • D.xi N t) m / ‖(l : ℝ) • D.xi N t‖ ^ 2| ≤
      |N|⁻¹ * |c|⁻¹ := by
  intro t ht
  obtain ⟨-, -, hz, hlow⟩ := reg_uFrPres_pkg_aux_coef_cont h N m l
  by_cases h0 : (l : ℝ) * N = 0
  · rw [hz h0 t, abs_zero]; positivity
  · have hlN : |N| ≤ |(l : ℝ) * N| := by
      rw [abs_mul, Nat.abs_cast]
      have hl : (1 : ℝ) ≤ l := by
        have : l ≠ 0 := fun hl ↦ h0 (by simp [hl])
        exact_mod_cast Nat.one_le_iff_ne_zero.2 this
      nlinarith [abs_nonneg N]
    have hNc : 0 < |N| * c := mul_pos (abs_pos.2 fun hN ↦ h0 (by simp [hN])) h.c_pos
    have hv : |N| * c ≤ ‖(l : ℝ) • D.xi N t‖ :=
      (mul_le_mul_of_nonneg_right hlN h.c_pos.le).trans (hlow h0 t ht)
    have hvpos : 0 < ‖(l : ℝ) • D.xi N t‖ := hNc.trans_le hv
    rw [abs_div, abs_pow, abs_norm]
    have hnum : |perp ((l : ℝ) • D.xi N t) m| ≤ ‖(l : ℝ) • D.xi N t‖ := by
      rw [← Tower.frame2D_facts_aux_norm_perp]; exact (coord_sub_le _ 0 m).2
    calc |perp ((l : ℝ) • D.xi N t) m| / ‖(l : ℝ) • D.xi N t‖ ^ 2
        ≤ ‖(l : ℝ) • D.xi N t‖ / ‖(l : ℝ) • D.xi N t‖ ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = ‖(l : ℝ) • D.xi N t‖⁻¹ := by field_simp
      _ ≤ (|N| * c)⁻¹ := (inv_le_inv₀ hvpos hNc).2 hv
      _ = |N|⁻¹ * |c|⁻¹ := by rw [mul_inv, abs_of_pos h.c_pos]

/-- Negation keeps smoothness and a `C^n` bound on a set. -/
theorem reg_uFrPres_size_aux_neg {S : Set R2} {n : ℕ} {f : R2 → ℝ} {b : ℝ}
    (h : ContDiffOn ℝ ∞ f S ∧ Analysis.cnormOn S n f ≤ ENNReal.ofReal b) :
    ContDiffOn ℝ ∞ (fun x ↦ -f x) S ∧ Analysis.cnormOn S n (fun x ↦ -f x) ≤ ENNReal.ofReal b := by
  refine ⟨h.1.neg, ?_⟩
  have h1 := cnormOn_const_mul_le (-1 : ℝ) h.2
  have heq : (fun x ↦ (-1 : ℝ) * f x) = fun x ↦ -f x := by funext x; ring
  rw [heq] at h1
  simpa using h1

/-- `requad q a b s` of two smooth functions bounded by `E` in `C^n` is smooth and bounded by `E`.
-/
theorem reg_uFrPres_size_aux_requad {S : Set R2} {n : ℕ} {a b : R2 → ℝ} {E : ℝ}
    (ha : ContDiffOn ℝ ∞ a S ∧ Analysis.cnormOn S n a ≤ ENNReal.ofReal E)
    (hb : ContDiffOn ℝ ∞ b S ∧ Analysis.cnormOn S n b ≤ ENNReal.ofReal E) (q s : Fin 2) :
    ContDiffOn ℝ ∞ (fun x ↦ requad q (a x) (b x) s) S ∧
      Analysis.cnormOn S n (fun x ↦ requad q (a x) (b x) s) ≤ ENNReal.ofReal E := by
  have hb' := reg_uFrPres_size_aux_neg hb
  fin_cases q <;> fin_cases s <;> simp only [requad] <;>
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, one_ne_zero] <;>
      first | exact ha | exact hb | exact hb'

/-- The slot sum `∑_q requad q (G_q κ₀) 0 s` is smooth with `C^n` norm at most `2 K β` when
`|κ₀| ≤ K` and each `G_q` is bounded by `β`. -/
private theorem reg_uFrPres_size_aux_out {n : ℕ} (G : Fin 2 → R2 → ℝ) (κ₀ K β : ℝ)
    (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hκ : |κ₀| ≤ K) (hG : ∀ q, ContDiff ℝ ∞ (G q))
    (hGb : ∀ q, Analysis.cnorm n (G q) ≤ ENNReal.ofReal β) (s : Fin 2) :
    ContDiff ℝ ∞ (fun x ↦ ∑ q : Fin 2, requad q (G q x * κ₀) 0 s) ∧
    Analysis.cnorm n (fun x ↦ ∑ q : Fin 2, requad q (G q x * κ₀) 0 s) ≤
      ENNReal.ofReal ((K + K) * β) := by
  have ha : ∀ q, ContDiffOn ℝ ∞ (fun x ↦ G q x * κ₀) univ ∧
      Analysis.cnormOn univ n (fun x ↦ G q x * κ₀) ≤ ENNReal.ofReal (K * β) := fun q ↦ by
    refine ⟨((hG q).mul contDiff_const).contDiffOn, ?_⟩
    have heq : (fun x ↦ G q x * κ₀) = fun x ↦ κ₀ * G q x := by funext x; ring
    rw [heq]
    have h1 := cnormOn_const_mul_le κ₀ ((Analysis.cnormOn_univ n (G q)).le.trans (hGb q))
    exact h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hκ hβ))
  have hb : ContDiffOn ℝ ∞ (fun _ : R2 ↦ (0 : ℝ)) univ ∧
      Analysis.cnormOn univ n (fun _ : R2 ↦ (0 : ℝ)) ≤ ENNReal.ofReal (K * β) :=
    ⟨contDiffOn_const, (cnormOn_const_le _ n 0).trans
      (ENNReal.ofReal_le_ofReal (by rw [abs_zero]; positivity))⟩
  have hterm := fun q ↦ reg_uFrPres_size_aux_requad (ha q) hb q s
  constructor
  · exact contDiffOn_univ.1 (ContDiffOn.sum fun q _ ↦ (hterm q).1)
  · rw [← Analysis.cnormOn_univ]
    have := cnormOn_sum_le isOpen_univ Finset.univ (fun q x ↦ requad q (G q x * κ₀) 0 s)
        (fun q _ ↦ (hterm q).1)
      (fun _ ↦ K * β) (fun _ _ ↦ by positivity) (fun q _ ↦ (hterm q).2)
    have h2 : (∑ _q : Fin 2, K * β) = (K + K) * β := by rw [Fin.sum_univ_two]; ring
    rw [h2] at this
    exact this

/-- The frozen plane-wave velocity presentation of a packaged presentation of size `β` has `C^n`
norm at most `C β`, uniformly over data with `RegData` on intervals of length at most `T`. -/
theorem reg_uFrPres_size (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegData Pr p κ B D τ R γ c r₀ → ∀ (P : Analysis.Pres) (β : ℝ), 0 ≤ β →
      PresPkg (Icc B.tIn τ) (Raw.seedSupp Pr p B D) P → PresSize (Icc B.tIn τ) n β P →
      ∀ (l : ℕ) (m s : Fin 2), ∀ t ∈ Icc B.tIn τ,
        Analysis.cnorm n ((uFrPres (D.xi N) P m).g l s t) ≤ ENNReal.ofReal (C * β) := by
  refine ⟨|N|⁻¹ * |c|⁻¹ + |N|⁻¹ * |c|⁻¹, by positivity, fun B D τ _ h P β hβ hP hPs l m s t ht ↦ ?_⟩
  have hκ := reg_uFrPres_size_aux_coef_bd h N m l t ht
  have hG : ∀ q, ContDiff ℝ ∞ (P.g l q t) := fun q ↦ contDiffOn_univ.1 ((hP.fam l q).smooth t ht)
  have hout := reg_uFrPres_size_aux_out (fun q ↦ P.g l q t) _ _ β (by positivity) hβ hκ hG
      (fun q ↦ hPs l q t ht) s
  have heq : (uFrPres (D.xi N) P m).g l s t = fun x ↦ ∑ q : Fin 2,
      requad q (P.g l q t x * (perp ((l : ℝ) • D.xi N t) m / ‖(l : ℝ) • D.xi N t‖ ^ 2)) 0 s := by
    funext x
    change ∑ q : Fin 2, requad q (P.g l q t x * perp ((l : ℝ) • D.xi N t) m /
        ‖(l : ℝ) • D.xi N t‖ ^ 2) 0 s = _
    simp only [mul_div_assoc]
  rw [heq]
  exact hout.2

/-- Rotation by a right angle is linear: `v^⊥ - w^⊥ = (v - w)^⊥`. -/
theorem reg_uFrPres_lip_aux_perp_sub (v w : R2) : perp v - perp w = perp (v - w) := by
  ext i
  fin_cases i <;> simp [perp, e]; ring

/-- The map `v ↦ v^⊥_m / |v|^2` is `3 / ρ₀^2`-Lipschitz on vectors of length at least `ρ₀`. -/
private theorem reg_uFrPres_lip_aux_kappa_sub (m : Fin 2) {ρ₀ : ℝ} (hρ : 0 < ρ₀) (v w : R2)
    (hv : ρ₀ ≤ ‖v‖)
    (hw : ρ₀ ≤ ‖w‖) :
    |perp v m / ‖v‖ ^ 2 - perp w m / ‖w‖ ^ 2| ≤ 3 / ρ₀ ^ 2 * ‖v - w‖ := by
  have hv0 : 0 < ‖v‖ := hρ.trans_le hv
  have hw0 : 0 < ‖w‖ := hρ.trans_le hw
  have hpm : ∀ u : R2, |perp u m| ≤ ‖u‖ := fun u ↦ by
    rw [← Tower.frame2D_facts_aux_norm_perp]; exact (coord_sub_le _ 0 m).2
  have hdiff : |perp v m - perp w m| ≤ ‖v - w‖ := by
    have : perp v m - perp w m = perp (v - w) m := by
      rw [← reg_uFrPres_lip_aux_perp_sub]; simp
    rw [this]; exact hpm _
  have hnn : |‖v‖ - ‖w‖| ≤ ‖v - w‖ := abs_norm_sub_norm_le v w
  have hsplit : perp v m / ‖v‖ ^ 2 - perp w m / ‖w‖ ^ 2 =
      (perp v m - perp w m) / ‖v‖ ^ 2 + perp w m * ((‖w‖ - ‖v‖) * (‖w‖ + ‖v‖)) /
        (‖v‖ ^ 2 * ‖w‖ ^ 2) := by
    cas
  rw [hsplit]
  have t1 : |(perp v m - perp w m) / ‖v‖ ^ 2| ≤ ‖v - w‖ / ρ₀ ^ 2 := by
    rw [abs_div, abs_pow, abs_norm]
    exact div_le_div₀ (norm_nonneg _) hdiff (by positivity) (pow_le_pow_left₀ hρ.le hv 2)
  have t2 : |perp w m * ((‖w‖ - ‖v‖) * (‖w‖ + ‖v‖)) / (‖v‖ ^ 2 * ‖w‖ ^ 2)| ≤
      2 * ‖v - w‖ / ρ₀ ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ‖v‖ ^ 2 * ‖w‖ ^ 2),
      abs_of_pos (by positivity : 0 < ‖w‖ + ‖v‖)]
    have hnum : |perp w m| * (|‖w‖ - ‖v‖| * (‖w‖ + ‖v‖)) ≤ ‖w‖ * (‖v - w‖ * (‖w‖ + ‖v‖)) := by
      have h1 : |‖w‖ - ‖v‖| ≤ ‖v - w‖ := by rw [abs_sub_comm]; exact hnn
      gcongr
      exact hpm w
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
    have e1 : ‖w‖ * (‖v - w‖ * (‖w‖ + ‖v‖)) / (‖v‖ ^ 2 * ‖w‖ ^ 2) =
        ‖v - w‖ * (1 / ‖v‖ ^ 2 + 1 / (‖v‖ * ‖w‖)) := by grind
    rw [e1]
    have i1 : 1 / ‖v‖ ^ 2 ≤ 1 / ρ₀ ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hρ.le hv 2)
    have i2 : 1 / (‖v‖ * ‖w‖) ≤ 1 / ρ₀ ^ 2 := by
      rw [sq]; exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul hv hw hρ.le (norm_nonneg _))
    have := mul_le_mul_of_nonneg_left (add_le_add i1 i2) (norm_nonneg (v - w))
    refine this.trans (le_of_eq ?_)
    ring
  calc |(perp v m - perp w m) / ‖v‖ ^ 2 + perp w m * ((‖w‖ - ‖v‖) * (‖w‖ + ‖v‖)) /
        (‖v‖ ^ 2 * ‖w‖ ^ 2)|
      ≤ ‖v - w‖ / ρ₀ ^ 2 + 2 * ‖v - w‖ / ρ₀ ^ 2 := (abs_add_le _ _).trans (add_le_add t1 t2)
    _ = 3 / ρ₀ ^ 2 * ‖v - w‖ := by ring

/-- For `δ`-close data with `RegData` the frozen velocity coefficients differ by at most
`6 |N|⁻¹ |c|⁻² δ`. -/
private theorem reg_uFrPres_lip_aux_coef_sub {Pr : Profiles} {p : LayerParams} {κ : ℝ}
    {B₁ B₂ : Background}
    {D₁ D₂ : KinData p.M} {τ R γ c r₀ : ℝ} (h₁ : RegData Pr p κ B₁ D₁ τ R γ c r₀)
    (h₂ : RegData Pr p κ B₂ D₂ τ R γ c r₀)
    (htIn : B₁.tIn = B₂.tIn) (N : ℝ) (m : Fin 2) (l : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : DataClose B₁ B₂ D₁ D₂ τ δ) :
    ∀ t ∈ Icc B₁.tIn τ, |perp ((l : ℝ) • D₁.xi N t) m / ‖(l : ℝ) • D₁.xi N t‖ ^ 2
      - perp ((l : ℝ) • D₂.xi N t) m / ‖(l : ℝ) • D₂.xi N t‖ ^ 2| ≤
        6 * |N|⁻¹ * (|c|⁻¹) ^ 2 * δ := by
  intro t ht
  have ht2 : t ∈ Icc B₂.tIn τ := by rw [← htIn]; exact ht
  obtain ⟨-, -, hz1, hlow1⟩ := reg_uFrPres_pkg_aux_coef_cont h₁ N m l
  obtain ⟨-, -, hz2, hlow2⟩ := reg_uFrPres_pkg_aux_coef_cont h₂ N m l
  by_cases h0 : (l : ℝ) * N = 0
  · rw [hz1 h0 t, hz2 h0 t, sub_zero, abs_zero]; positivity
  · have hl1 : (1 : ℝ) ≤ l := by
      have : l ≠ 0 := fun hl ↦ h0 (by simp [hl])
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    have hN : N ≠ 0 := fun hN ↦ h0 (by simp [hN])
    have hc : 0 < c := h₁.c_pos
    set ρ₀ : ℝ := |(l : ℝ) * N| * c with hρ₀
    have hρ : 0 < ρ₀ := mul_pos (abs_pos.2 h0) hc
    have hk := reg_uFrPres_lip_aux_kappa_sub m hρ _ _ (hlow1 h0 t ht) (hlow2 h0 t ht2)
    have hvw : ‖(l : ℝ) • D₁.xi N t - (l : ℝ) • D₂.xi N t‖ ≤ |(l : ℝ) * N| * (2 * δ) := by
      have e : (l : ℝ) • D₁.xi N t - (l : ℝ) • D₂.xi N t =
          ((l : ℝ) * N) • (Analysis.Poly.linVec (D₁.Xt t) - Analysis.Poly.linVec (D₂.Xt t)) := by
        change (l : ℝ) • (N • Analysis.Poly.linVec (D₁.Xt t)) -
            (l : ℝ) • (N • Analysis.Poly.linVec (D₂.Xt t)) = _
        rw [smul_sub, smul_smul, smul_smul]
      rw [e, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact ((linVec_sub_le _ _).1).trans (by linarith [hclose.Xt t ht])
    refine hk.trans ?_
    rw [hρ₀]
    have habs : |(l : ℝ) * N| = (l : ℝ) * |N| := by rw [abs_mul, Nat.abs_cast]
    rw [habs] at hvw ⊢
    have hNpos : 0 < |N| := abs_pos.2 hN
    calc 3 / ((l : ℝ) * |N| * c) ^ 2 * ‖(l : ℝ) • D₁.xi N t - (l : ℝ) • D₂.xi N t‖
        ≤ 3 / ((l : ℝ) * |N| * c) ^ 2 * ((l : ℝ) * |N| * (2 * δ)) :=
          mul_le_mul_of_nonneg_left hvw (by positivity)
      _ = 6 * δ / ((l : ℝ) * |N| * c ^ 2) := by field_simp; ring
      _ ≤ 6 * δ / (1 * |N| * c ^ 2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl1 hNpos.le) (sq_nonneg _)
      _ = 6 * |N|⁻¹ * (|c|⁻¹) ^ 2 * δ := by rw [abs_of_pos hc]; field_simp

/-- The difference of two slot sums `∑_q requad q (G_q κ) 0 s` is at most `2 (K βd + Kd β')` in
`C^n`. -/
private theorem reg_uFrPres_lip_aux_out {n : ℕ} (G₁ G₂ : Fin 2 → R2 → ℝ) (κ₁ κ₂ K Kd β' βd : ℝ)
    (hK : 0 ≤ K) (hKd : 0 ≤ Kd)
    (hβ' : 0 ≤ β') (hβd : 0 ≤ βd) (hκ : |κ₁| ≤ K) (hκd : |κ₁ - κ₂| ≤ Kd)
    (hG₁ : ∀ q, ContDiff ℝ ∞ (G₁ q)) (hG₂ : ∀ q, ContDiff ℝ ∞ (G₂ q))
    (hb : ∀ q, Analysis.cnorm n (G₂ q) ≤ ENNReal.ofReal β')
    (hd : ∀ q, Analysis.cnorm n (fun x ↦ G₁ q x - G₂ q x) ≤ ENNReal.ofReal βd) (s : Fin 2) :
    Analysis.cnorm n (fun x ↦ (∑ q : Fin 2, requad q (G₁ q x * κ₁) 0 s) - ∑ q : Fin 2,
      requad q (G₂ q x * κ₂) 0 s)
      ≤ ENNReal.ofReal ((K * βd + Kd * β') + (K * βd + Kd * β')) := by
  have heq : (fun x ↦ (∑ q : Fin 2, requad q (G₁ q x * κ₁) 0 s) - ∑ q : Fin 2,
      requad q (G₂ q x * κ₂) 0 s) =
      fun x ↦ ∑ q : Fin 2, requad q (κ₁ * (G₁ q x - G₂ q x) + (κ₁ - κ₂) * G₂ q x) 0 s := by
    funext x
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have e : κ₁ * (G₁ q x - G₂ q x) + (κ₁ - κ₂) * G₂ q x = G₁ q x * κ₁ - G₂ q x * κ₂ := by ring
    rw [e]
    unfold requad
    split_ifs <;> ring
  rw [heq, ← Analysis.cnormOn_univ]
  have ha : ∀ q, ContDiffOn ℝ ∞ (fun x ↦ κ₁ * (G₁ q x - G₂ q x) + (κ₁ - κ₂) * G₂ q x) univ ∧
      Analysis.cnormOn univ n (fun x ↦ κ₁ * (G₁ q x - G₂ q x) + (κ₁ - κ₂) * G₂ q x) ≤
        ENNReal.ofReal (K * βd + Kd * β') := by
    intro q
    have hs1 : ContDiffOn ℝ ∞ (fun x ↦ G₁ q x - G₂ q x) univ := ((hG₁ q).sub (hG₂ q)).contDiffOn
    have hs2 : ContDiffOn ℝ ∞ (G₂ q) univ := (hG₂ q).contDiffOn
    have b1 := cnormOn_const_mul_le κ₁ ((Analysis.cnormOn_univ n _).le.trans (hd q))
    have b2 := cnormOn_const_mul_le (κ₁ - κ₂) ((Analysis.cnormOn_univ n _).le.trans (hb q))
    refine ⟨(contDiffOn_const.mul hs1).add (contDiffOn_const.mul hs2), ?_⟩
    refine (cnormOn_add_le isOpen_univ (contDiffOn_const.mul hs1) (contDiffOn_const.mul hs2)
        (by positivity)
      (by positivity) b1 b2).trans (ENNReal.ofReal_le_ofReal ?_)
    exact add_le_add (mul_le_mul_of_nonneg_right hκ hβd) (mul_le_mul_of_nonneg_right hκd hβ')
  have hb0 : ContDiffOn ℝ ∞ (fun _ : R2 ↦ (0 : ℝ)) univ ∧
      Analysis.cnormOn univ n (fun _ : R2 ↦ (0 : ℝ)) ≤ ENNReal.ofReal (K * βd + Kd * β') :=
    ⟨contDiffOn_const, (cnormOn_const_le _ n 0).trans
      (ENNReal.ofReal_le_ofReal (by rw [abs_zero]; positivity))⟩
  have hterm := fun q ↦ reg_uFrPres_size_aux_requad (ha q) hb0 q s
  have := cnormOn_sum_le isOpen_univ Finset.univ (fun q x ↦
      requad q (κ₁ * (G₁ q x - G₂ q x) + (κ₁ - κ₂) * G₂ q x) 0 s)
    (fun q _ ↦ (hterm q).1) (fun _ ↦ K * βd + Kd * β') (fun _ _ ↦ by positivity)
      (fun q _ ↦ (hterm q).2)
  have h2 : (∑ _q : Fin 2, (K * βd + Kd * β')) = (K * βd + Kd * β') + (K * βd + Kd * β') := by
    rw [Fin.sum_univ_two]
  rw [h2] at this
  exact this

/-- The frozen plane-wave velocity presentation is Lipschitz: for `δ`-close data and presentations
of size `β'` that differ by `βd`, the outputs differ by at most `L (βd + β' δ)` in `C^n`. -/
theorem reg_uFrPres_lip (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ (δ : ℝ), 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ (P₁ P₂ : Analysis.Pres) (β' βd : ℝ), 0 ≤ β' → 0 ≤ βd →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) P₁ →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) P₂ →
      PresSize (Icc B₁.tIn τ) n β' P₁ → PresSize (Icc B₁.tIn τ) n β' P₂ →
      PresDiff (Icc B₁.tIn τ) n βd P₁ P₂ →
      ∀ (l : ℕ) (m s : Fin 2), ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n (fun x ↦ (uFrPres (D₁.xi N) P₁ m).g l s t x -
          (uFrPres (D₂.xi N) P₂ m).g l s t x) ≤
          ENNReal.ofReal (L * (βd + β' * δ)) := by
  refine ⟨2 * (|N|⁻¹ * |c|⁻¹ + 6 * |N|⁻¹ * (|c|⁻¹) ^ 2), by positivity,
    fun B₁ B₂ D₁ D₂ τ _ htIn _ h₁ h₂ δ hδ hclose P₁ P₂ β' βd hβ' hβd hP₁ hP₂ _ hs₂ hd
      l m s t ht ↦ ?_⟩
  have hκ := reg_uFrPres_size_aux_coef_bd h₁ N m l t ht
  have hκd := reg_uFrPres_lip_aux_coef_sub h₁ h₂ htIn N m l hδ hclose t ht
  have hG₁ : ∀ q, ContDiff ℝ ∞ (P₁.g l q t) := fun q ↦ contDiffOn_univ.1 ((hP₁.fam l q).smooth t ht)
  have hG₂ : ∀ q, ContDiff ℝ ∞ (P₂.g l q t) := fun q ↦ contDiffOn_univ.1 ((hP₂.fam l q).smooth t ht)
  have hout := reg_uFrPres_lip_aux_out (fun q ↦ P₁.g l q t) (fun q ↦ P₂.g l q t) _ _ _ _ β' βd
      (by positivity)
    (by positivity) hβ' hβd hκ hκd hG₁ hG₂ (fun q ↦ hs₂ l q t ht) (fun q ↦ hd.2 l q t ht) s
  have heq : (fun x ↦ (uFrPres (D₁.xi N) P₁ m).g l s t x - (uFrPres (D₂.xi N) P₂ m).g l s t x) =
      fun x ↦
        (∑ q : Fin 2,
          requad q (P₁.g l q t x * (perp ((l : ℝ) • D₁.xi N t) m / ‖(l : ℝ) • D₁.xi N t‖ ^ 2)) 0 s)
        - ∑ q : Fin 2,
          requad q (P₂.g l q t x * (perp ((l : ℝ) • D₂.xi N t) m / ‖(l : ℝ) • D₂.xi N t‖ ^ 2))
          0 s := by
    funext x
    change (∑ q : Fin 2, requad q (P₁.g l q t x * perp ((l : ℝ) • D₁.xi N t) m /
        ‖(l : ℝ) • D₁.xi N t‖ ^ 2) 0 s)
      - (∑ q : Fin 2, requad q (P₂.g l q t x * perp ((l : ℝ) • D₂.xi N t) m /
        ‖(l : ℝ) • D₂.xi N t‖ ^ 2) 0 s) = _
    simp only [mul_div_assoc]
  rw [heq]
  refine hout.trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ |N|⁻¹ * |c|⁻¹) (mul_nonneg hβ' hδ),
    mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * |N|⁻¹ * (|c|⁻¹) ^ 2) hβd, hβd, mul_nonneg hβ' hδ]

/-- A complex function that vanishes on an open set has vanishing partial derivatives there. -/
theorem reg_uMpres_pkg_aux_pdC_zero (a : R2 → ℂ) {U : Set R2} (hU : IsOpen U)
    (ha : ∀ x ∈ U, a x = 0)
    (i : Fin 2) : ∀ x ∈ U, pdC i a x = 0 := by
  intro x hx
  have h : a =ᶠ[𝓝 x] (fun _ ↦ (0 : ℂ)) := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) ha
  unfold pdC
  rw [h.fderiv_eq]
  simp

/-- `parT N φ a` vanishes where `a` vanishes on an open set. -/
theorem reg_uMpres_pkg_aux_parT_zero (N : ℝ) (φl : R2 → ℝ) (a : R2 → ℂ) {U : Set R2} (hU : IsOpen U)
    (ha : ∀ x ∈ U, a x = 0) : ∀ x ∈ U, parT N φl a x = 0 := by
  intro x hx
  have h1 := reg_uMpres_pkg_aux_pdC_zero a hU ha
  have h2 : ∀ i j, ∀ y ∈ U, pdC i (pdC j a) y = 0 :=
    fun i j ↦ reg_uMpres_pkg_aux_pdC_zero _ hU (h1 j) i
  unfold parT lapC
  rw [h1 0 x hx, h1 1 x hx, h2 0 0 x hx, h2 1 1 x hx, ha x hx]
  simp

/-- Every term `parA N φ g k` vanishes where `g` vanishes on an open set. -/
private theorem reg_uMpres_pkg_aux_parA_zero (N : ℝ) (φl : R2 → ℝ) (g : R2 → ℝ) {U : Set R2}
    (hU : IsOpen U)
    (hg : ∀ x ∈ U, g x = 0) : ∀ k : ℕ, ∀ x ∈ U, parA N φl g k x = 0 := by
  intro k
  induction k with
  | zero => intro x hx; simp [parA, hg x hx]
  | succ k ih =>
    intro x hx
    change parT N φl (parA N φl g k) x / (((N ^ 2 * gradSq φl x : ℝ)) : ℂ) = 0
    rw [reg_uMpres_pkg_aux_parT_zero N φl _ hU ih x hx, zero_div]

/-- Every term `parA N φ g k` is zero when the denominator `N^2 |∇φ|^2` vanishes everywhere. -/
private theorem reg_uMpres_pkg_aux_parA_deg (N : ℝ) (φl : R2 → ℝ) (g : R2 → ℝ)
    (hden : ∀ x, N ^ 2 * gradSq φl x = 0) : ∀ k : ℕ, ∀ x, parA N φl g k x = 0 := by
  intro k
  induction k with
  | zero => intro x; simp [parA, hden x]
  | succ k _ =>
    intro x
    change parT N φl (parA N φl g k) x / (((N ^ 2 * gradSq φl x : ℝ)) : ℂ) = 0
    rw [hden x, Complex.ofReal_zero, div_zero]

/-- The partial sum `parAK N φ g K` vanishes where `g` vanishes on an open set. -/
theorem reg_uMpres_pkg_aux_parAK_zero (N : ℝ) (φl : R2 → ℝ) (g : R2 → ℝ) {U : Set R2}
    (hU : IsOpen U)
    (hg : ∀ x ∈ U, g x = 0) (K : ℕ) : ∀ x ∈ U, parAK N φl g K x = 0 := by
  intro x hx
  unfold parAK
  exact Finset.sum_eq_zero fun k _ ↦ reg_uMpres_pkg_aux_parA_zero N φl g hU hg k x hx

/-- The partial sum `parAK N φ g K` is zero when the denominator `N^2 |∇φ|^2` vanishes everywhere.
-/
theorem reg_uMpres_pkg_aux_parAK_deg (N : ℝ) (φl : R2 → ℝ) (g : R2 → ℝ)
    (hden : ∀ x, N ^ 2 * gradSq φl x = 0) (K : ℕ) : ∀ x ∈ (univ : Set R2),
      parAK N φl g K x = 0 := by
  intro x _
  unfold parAK
  exact Finset.sum_eq_zero fun k _ ↦ reg_uMpres_pkg_aux_parA_deg N φl g hden k x

/-- The complex velocity envelope `uMenvC` vanishes where `parAK` vanishes on an open set. -/
private theorem reg_uMpres_pkg_aux_uMenvC_zero (M : ℕ) (N : ℝ) (φl : R2 → ℝ)
    (g : R2 → ℝ) {U : Set R2}
    (hU : IsOpen U)
    (hAK : ∀ x ∈ U, parAK N φl g M x = 0) (i : Fin 2) : ∀ x ∈ U, uMenvC M N φl g i x = 0 := by
  intro x hx
  unfold uMenvC
  rw [reg_uMpres_pkg_aux_pdC_zero _ hU hAK i x hx, hAK x hx]
  simp

/-- Both coefficients of `uMpacket` vanish where `parAK` vanishes on an open set. -/
private theorem reg_uMpres_pkg_aux_packet_zero (M : ℕ) (N : ℝ) (φl : R2 → ℝ)
    (g : R2 → ℝ) {U : Set R2}
    (hU : IsOpen U)
    (hAK : ∀ x ∈ U, parAK N φl g M x = 0) (m : Fin 2) :
    ∀ x ∈ U, (uMpacket M N φl g m x).1 = 0 ∧ (uMpacket M N φl g m x).2 = 0 := by
  intro x hx
  have h := fun i ↦ reg_uMpres_pkg_aux_uMenvC_zero M N φl g hU hAK i x hx
  unfold uMpacket
  split_ifs <;> simp [h]

/-- The slots of `uMpres` for harmonic `l` vanish where `parAK` vanishes for both slot coefficients.
-/
theorem reg_uMpres_pkg_aux_out_zero (M : ℕ) (X : ℝ → R2 → ℝ) (N : ℝ) (P : Analysis.Pres)
    (m : Fin 2) (l : ℕ)
    (s : Fin 2) (t : ℝ) {U : Set R2} (hU : IsOpen U)
    (hAK : ∀ q : Fin 2, ∀ x ∈ U, parAK N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) M x = 0) :
    ∀ x ∈ U, (uMpres M X N P m).g l s t x = 0 := by
  intro x hx
  change ∑ q : Fin 2, requad q (uMpacket M N (fun y ↦ l * X t y) (P.g l q t) m x).1
      (uMpacket M N (fun y ↦ l * X t y) (P.g l q t) m x).2 s = 0
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  obtain ⟨h1, h2⟩ := reg_uMpres_pkg_aux_packet_zero M N (fun y ↦ (l : ℝ) * X t y) (P.g l q t)
      hU (hAK q) m x hx
  rw [h1, h2, reg_uFrPres_pkg_aux_requad_zero]

/-- The negation of a continuous family of smooth functions on an open set is such a family. -/
theorem reg_uMpres_pkg_aux_rneg {α : Type*} [TopologicalSpace α] {Q : Set α} {S : Set R2}
    (hS : IsOpen S)
    {f : α → R2 → ℝ} (h : SmoothFam Q S f) : SmoothFam Q S (fun p x ↦ -f p x) :=
  reg_bgScalars_fam_aux_congr hS
    (smoothFam_sub hS (smoothFam_const S (c := fun _ ↦ (0 : ℝ)) continuousOn_const) h)
    (fun p _ x _ ↦ by simp)

end Evolution
end BoussinesqBlowup
