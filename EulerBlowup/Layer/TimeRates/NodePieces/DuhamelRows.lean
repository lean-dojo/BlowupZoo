/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import EulerBlowup.Layer.Recipe.Tables

public import EulerBlowup.Layer.TimeRates.Kinematics
import EulerBlowup.Layer.TimeRates.NodeForceO
import BoussinesqBlowup.Layer.TimeRates.NodesB.PieceRows
import CAS.CEGA

/-!
# Node rows of the Duhamel step and the induction over the pieces

Node time rows of a source give node time rows of its Duhamel step (`nodeRows_duhamel_ring`). The
main piece keeps only the mode `(1, 0)` at order 0 (`nodeRows_mainPiece_ring`), and node rows of
the force of a piece give those of the next piece (`nodeRows_nextPiece_ring`). By induction every
piece has node time rows with constant `c (log N) ^ c envScale`
(`nodeRows_piece_ring_s_pot_0_aux_all`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {g : RingGeom}

/-- Node rows of the Duhamel step: node time rows of a source `H` give node time rows of the Duhamel
envelopes, bounded through the inhomogeneous ODE bound `Layer.odeBoundInhom` with rates from `σ`,
`μ` and `D`. -/
private theorem nodeRows_duhamel_ring {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (hD : ContDiffOn ℝ ∞ (fun s ↦ B.D s) (Icc B.tIn B.τ))
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Phi p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Rhat p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (hAB : ContDiffOn ℝ ∞ (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ))
    (hμ : ContDiffOn ℝ ∞ B.mu (Icc B.tIn B.τ))
    (N : ℝ) (H : Layer.Pres2)
    (hth : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.g l sl z.1 z.2) (Icc B.tIn B.τ ×ˢ univ))
    (hom : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.g l sl z.1 z.2) (Icc B.tIn B.τ ×ˢ univ))
    (l : ℕ) (q : Fin 2) {t₁ τ' : ℝ} (ht₁ : B.tIn ≤ t₁) (ht₁' : t₁ < τ') (hτ' : τ' ≤ B.τ) (jm mt : ℕ)
    (αB αD αμ : ℕ → ℝ)
    (Aθ Aω : ℕ → ℕ → ℝ → ℝ) (Mv : ℕ → ℝ → ℝ) (hα0 : ∀ n, 0 ≤ αB n ∧ 0 ≤ αD n ∧ 0 ≤ αμ n)
    (hαB : ∀ n ≤ jm, ∀ t ∈ Icc t₁ τ',
      ‖iteratedDerivWithin n (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ τ') t‖ ≤ αB n)
    (hαD : ∀ n ≤ jm, ∀ t ∈ Icc t₁ τ', ‖iteratedDerivWithin n (fun s ↦ B.D s) (Icc t₁ τ') t‖ ≤ αD n)
    (hαμ : ∀ n ≤ jm, ∀ t ∈ Icc t₁ τ', |iteratedDerivWithin n B.mu (Icc t₁ τ') t| ≤ αμ n)
    (hHθ : Layer.NodeTimeRows (Icc t₁ τ') (fun s x ↦ H.th.coef l q s x) jm mt Aθ)
    (hHω : Layer.NodeTimeRows (Icc t₁ τ') (fun s x ↦ H.om.coef l q s x) jm mt Aω)
    (hMv : ∀ v : List (Fin 2), v.length ≤ mt → ∀ t ∈ Icc t₁ τ',
      ‖R.layerKin.duhamelNodeVec (B.nu κ N * l) H l q v t‖ ≤ Mv v.length t) :
    Layer.NodeTimeRows (Icc t₁ τ') ((duhamel R N H).th.g l q) (jm + 1) mt
        (fun j m t ↦ Layer.odeBoundInhom (fun n ↦ 4 * (|B.sigma κ| * αB n + αμ n + (m : ℝ) * αD n))
          (fun n ↦ Aθ n m t + |B.nu κ N * l|⁻¹ * Aω n m t) (Mv m t) j) ∧
      Layer.NodeTimeRows (Icc t₁ τ') ((duhamel R N H).om.g l q) (jm + 1) mt
        (fun j m t ↦ |B.nu κ N * l| * Layer.odeBoundInhom (fun n ↦
          4 * (|B.sigma κ| * αB n + αμ n + (m : ℝ) * αD n))
          (fun n ↦ Aθ n m t + |B.nu κ N * l|⁻¹ * Aω n m t) (Mv m t) j) := by
  have hτ : B.tIn < B.τ := by linarith
  have hU : UniqueDiffOn ℝ (Icc t₁ τ') := uniqueDiffOn_Icc ht₁'
  have hIJ : Icc t₁ τ' ⊆ Icc B.tIn B.τ := Icc_subset_Icc ht₁ hτ'
  set E11 : R2 →L[ℝ] R2 := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1) with hE11
  have hSBeq : R.layerKin.A = fun t ↦ B.sigma κ • Layer.ampGen (R.a t) (R.b t) + B.mu t • E11 := by
    change (fun t ↦ ampGenRing (B.sigma κ * R.ad t) (B.sigma κ * R.bd t) (B.mu t)) = _
    funext t
    rw [hE11]
    ext v i
    simp only [ampGenRing, Layer.ampGen, NodeRecipeKin.a, NodeRecipeKin.b, add_apply,
      ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hA : ContDiffOn ℝ ∞ R.layerKin.A (Icc B.tIn B.τ) := by
    rw [hSBeq]; exact (hAB.const_smul (B.sigma κ)).add (hμ.smul contDiffOn_const)
  have hE11n : ‖E11‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [hE11, ContinuousLinearMap.smulRight_apply, norm_smul, one_mul]
    have he1 : ‖(e 1 : R2)‖ = 1 := by simp [e]
    rw [he1, mul_one]
    have := PiLp.norm_apply_le v 1
    simpa using this
  refine R.layerKin.nodeTimeRows_duhamel hτ hD hΦ hRh hA N H hth hom l q ht₁ ht₁' hτ' jm mt
    (fun n ↦ |B.sigma κ| * αB n + αμ n) αD Aθ Aω Mv
    (fun n ↦ ⟨by have := (hα0 n).1; have := (hα0 n).2.2; positivity, (hα0 n).2.1⟩)
      (fun n hn t ht ↦ ?_)
    hαD hHθ hHω hMv
  have hABt : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ τ') t :=
    ((hAB.mono hIJ) t ht).of_le (by exact_mod_cast le_top)
  have hμt : ContDiffWithinAt ℝ (n : ℕ) B.mu (Icc t₁ τ') t :=
    ((hμ.mono hIJ) t ht).of_le (by exact_mod_cast le_top)
  have hσA : ContDiffWithinAt ℝ (n : ℕ) (fun t ↦ B.sigma κ • Layer.ampGen (R.a t) (R.b t))
      (Icc t₁ τ') t :=
    hABt.const_smul (B.sigma κ)
  have hμE : ContDiffWithinAt ℝ (n : ℕ) (fun t ↦ B.mu t • E11) (Icc t₁ τ') t :=
    hμt.smul contDiffWithinAt_const
  rw [hSBeq, iteratedDerivWithin_fun_add ht hU hσA hμE,
    iteratedDerivWithin_fun_const_smul ht hU (B.sigma κ) hABt,
      iteratedDerivWithin_smul_const ht hU hμt E11]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hαB n hn t ht) (abs_nonneg _)
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hαμ n hn t ht) hE11n (norm_nonneg _) (hα0 n).2.2).trans_eq (mul_one _)

/-- Node rows of the main piece: only the mode `(1, 0)` and order 0 survive, with bound
`|θ_seed| ρR`, times `|ν l|` for the vorticity. -/
private theorem nodeRows_mainPiece_ring (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ}
    {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (hτ : B.tIn < B.τ) (Nprev : ℝ) (hNprev : 0 < Nprev)
    (hΦ : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ R.Phi z.1 z.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ R.Rhat z.1 z.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    {t₁ τ' : ℝ} (ht₁ : B.tIn + Nprev⁻¹ ≤ t₁) (ht₁' : t₁ < τ') (hτ' : τ' ≤ B.τ) (jm mt : ℕ)
    (ρR : ℕ → ℝ → ℝ)
    (hρR : ∀ j ≤ jm, ∀ t ∈ Icc t₁ τ',
      ‖iteratedDerivWithin j (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc t₁ τ') t‖ ≤ ρR j t)
    (l : ℕ) (q : Fin 2) :
    Layer.NodeTimeRows (Icc t₁ τ') ((mainPiece Pr p R Nprev).th.g l q) jm mt
        (fun j m t ↦ if m = 0 ∧ l = 1 ∧ q = 0 then |p.thetaSeed| * ρR j t else 0) ∧
      Layer.NodeTimeRows (Icc t₁ τ') ((mainPiece Pr p R Nprev).om.g l q) jm mt
        (fun j m t ↦ if m = 0 ∧ l = 1 ∧
          q = 0 then |B.nu κ p.N * l| * (|p.thetaSeed| * ρR j t) else 0) :=
  R.layerKin.nodeTimeRows_mainPiece Pr p hτ Nprev hNprev hΦ hRh ht₁ ht₁' hτ' jm mt ρR hρR l q

/-- Node rows of the next piece: from node rows of the force of the previous pieces, the Duhamel
envelopes have node rows with the stated explicit constant and rate `(4 (mt + 1) + 1) Θ`. -/
theorem nodeRows_nextPiece_ring {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (p : Layer.LayerParams)
    (R : NodeRecipeKin κ p.M B)
    (K : Layer.S4Const) {Nprev Cg : ℝ} (hS : RecipeHyp p R K Nprev Cg) (hA : AmpBound p R)
    {i : ℕ} {L : ℝ}
    (hBT : BgTimeDataRing κ p B K i L)
    (hAB : ContDiffOn ℝ ∞ (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ))
    {t₁ bbar : ℝ} (ht₁ : B.tIn ≤ t₁) (ht₁τ : t₁ < B.τ) (hbbar : 0 ≤ bbar)
    (hB : ∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤ bbar * L ^ a)
    (N : ℝ) (H : Layer.Pres2)
    (hth : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.g l sl z.1 z.2) (Icc B.tIn B.τ ×ˢ univ))
    (hom : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.g l sl z.1 z.2) (Icc B.tIn B.τ ×ˢ univ))
    (l : ℕ) (q : Fin 2) (mt : ℕ) {c Λ Θ : ℝ} (hc : 2 ≤ c) (hΛ : 0 ≤ Λ)
    (hΘ : L + bbar * |B.sigma κ| + K.P ≤ Θ) (hΘ1 : 1 ≤ Θ)
    {aH aHω : ℝ → ℝ} (haH : ∀ t, 0 ≤ aH t) (haHω : ∀ t, 0 ≤ aHω t)
    (hHθ : Layer.NodeTimeRows (Icc t₁ B.τ) (H.th.g l q) i mt (fun n m t ↦
      aH t * Λ ^ m * (Layer.rowG c n * Θ ^ n)))
    (hHω : Layer.NodeTimeRows (Icc t₁ B.τ) (H.om.g l q) i mt (fun n m t ↦
      aHω t * Λ ^ m * (Layer.rowG c n * Θ ^ n)))
    {S Sω : ℕ → ℝ} (hS0 : ∀ m, 0 ≤ S m) (hSω0 : ∀ m, 0 ≤ Sω m)
    (hSθ : ∀ s ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ mt →
      |iteratedPartialDeriv v (H.th.coef l q s) 0| ≤ R.growth s * S v.length)
    (hSω : ∀ s ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ mt →
      |iteratedPartialDeriv v (H.om.coef l q s) 0| ≤ R.growth s * Sω v.length) :
    Layer.NodeTimeRows (Icc t₁ B.τ) ((duhamel R N H).th.g l q) (i + 1) mt
        (fun n m t ↦
          (K.Tera * (|K.CR'| * R.growth t * (2 * p.gammaStar) ^ m *
            (S m + |B.nu κ N * l|⁻¹ * Sω m)) +
            (aH t + |B.nu κ N * l|⁻¹ * aHω t) * Λ ^ m) * Layer.rowG c n *
              ((4 * ((mt : ℝ) + 1) + 1) * Θ) ^ n) ∧
      Layer.NodeTimeRows (Icc t₁ B.τ) ((duhamel R N H).om.g l q) (i + 1) mt
        (fun n m t ↦ |B.nu κ N * l| *
          ((K.Tera * (|K.CR'| * R.growth t * (2 * p.gammaStar) ^ m *
            (S m + |B.nu κ N * l|⁻¹ * Sω m)) +
            (aH t + |B.nu κ N * l|⁻¹ * aHω t) * Λ ^ m) * Layer.rowG c n *
              ((4 * ((mt : ℝ) + 1) + 1) * Θ) ^ n)) := by
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁
  have hU := uniqueDiffOn_Icc ht₁τ
  have hUe := uniqueDiffOn_Icc hab
  have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hbs0 : 0 ≤ bbar * |B.sigma κ| := by positivity
  have hLΘ : L ≤ Θ := by linarith [hΘ]
  have hΘ0 : 0 ≤ Θ := by linarith
  have hγ1 : 1 ≤ p.gammaStar := by
    have h1 := hS.deform B.tIn ⟨le_rfl, hab.le⟩ B.tIn ⟨le_rfl, hab.le⟩
    rwa [R.flow.init B.tIn ⟨le_rfl, hab.le⟩, ContinuousLinearMap.norm_id] at h1
  have hγ0 : 0 ≤ p.gammaStar := by linarith
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  obtain ⟨hΦc, hRc⟩ := pjw_s_pot_6_auxdProps R hwf hS.coefSmooth.1 hS.coefSmooth.2.1 hBT.smoothMu
  have hαD : ∀ n ≤ i, ∀ t ∈ Icc t₁ B.τ, ‖iteratedDerivWithin n (fun s ↦ B.D s) (Icc t₁ B.τ) t‖ ≤
      L ^ (n + 1) := by
    intro n hn t ht
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset hera hU hUe (hBT.planar.smoothD.of_le (hle n)) ht,
        ← iteratedDerivWithin_eq_iteratedFDerivWithin]
    exact hBT.planar.dtD n hn t (hera ht)
  have hslθ : ∀ s ∈ Icc B.tIn B.τ, ContDiff ℝ ∞ (H.th.coef l q s) := by
    intro s hs
    by_cases hl : l ≤ H.th.L
    · have h := Layer.nodeRows_bgSplit_aux_slice (g := fun s x ↦ H.th.g l q s x) (hth l q) hs
      have hfun : H.th.coef l q s = H.th.g l q s := by funext x; simp [Analysis.Pres.coef, hl]
      rw [hfun]; exact contDiffOn_univ.1 h
    · have hfun : H.th.coef l q s = fun _ ↦ 0 := by funext x; simp [Analysis.Pres.coef, hl]
      rw [hfun]; exact contDiff_const
  have hslω : ∀ s ∈ Icc B.tIn B.τ, ContDiff ℝ ∞ (H.om.coef l q s) := by
    intro s hs
    by_cases hl : l ≤ H.om.L
    · have h := Layer.nodeRows_bgSplit_aux_slice (g := fun s x ↦ H.om.g l q s x) (hom l q) hs
      have hfun : H.om.coef l q s = H.om.g l q s := by funext x; simp [Analysis.Pres.coef, hl]
      rw [hfun]; exact contDiffOn_univ.1 h
    · have hfun : H.om.coef l q s = fun _ ↦ 0 := by funext x; simp [Analysis.Pres.coef, hl]
      rw [hfun]; exact contDiff_const
  have hprop : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, s ≤ t → ‖R.Rhat t s‖ * R.growth s ≤
      |K.CR'| * R.growth t :=
    fun s hs t ht hst ↦ (hS.propagator s hs t ht hst).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (hA t ht).1)
  set Mv : ℕ → ℝ → ℝ := fun m t ↦
      K.Tera * (|K.CR'| * R.growth t * (2 * p.gammaStar) ^ m *
        (S m + |B.nu κ N * l|⁻¹ * Sω m)) with hMv
  have hMvb : ∀ v : List (Fin 2), v.length ≤ mt →
      ∀ t ∈ Icc t₁ B.τ, ‖R.layerKin.duhamelNodeVec (B.nu κ N * l) H l q v t‖ ≤ Mv v.length t := by
    intro v hv t ht
    have ht' := hera ht
    have h := R.layerKin.norm_duhamelNodeVec_le R.growth hprop hγ0
        (fun s hs t ht ↦ hS.deform t ht s hs) (fun s hs ↦ (hA s hs).1)
      (B.nu κ N * l) H l q v hslθ hslω (hS0 v.length) (hSω0 v.length)
      (fun s hs c' ↦ by simpa [List.length_ofFn] using hSθ s hs (List.ofFn c') (by simp [hv]))
      (fun s hs c' ↦ by simpa [List.length_ofFn] using hSω s hs (List.ofFn c') (by simp [hv])) t ht'
    refine h.trans ?_
    have hT : t - B.tIn ≤ K.Tera := by linarith [hS.eraLength, ht'.2]
    have h0 : 0 ≤ |K.CR'| * R.growth t * (2 * p.gammaStar) ^ v.length *
        (S v.length + |B.nu κ N * l|⁻¹ * Sω v.length) := by
      have := (hA t ht').1; have := hS0 v.length; have := hSω0 v.length; positivity
    exact mul_le_mul_of_nonneg_right hT h0
  have hMv0 : ∀ m t, t ∈ Icc t₁ B.τ → 0 ≤ Mv m t := fun m t ht ↦ by
    have := (hA t (hera ht)).1; have := hS0 m; have := hSω0 m
    have hT : 0 ≤ K.Tera := by linarith [hS.eraLength, hab]
    simp only [hMv]; positivity
  have hαμ : ∀ n ≤ i, ∀ t ∈ Icc t₁ B.τ, |iteratedDerivWithin n B.mu (Icc t₁ B.τ) t| ≤
      K.P * L ^ n := by
    intro n hn t ht
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset hera hU hUe (hBT.smoothMu.of_le (hle n)) ht,
        ← iteratedDerivWithin_eq_iteratedFDerivWithin]
    exact hBT.dtMu n hn t (hera ht)
  have hα0 : ∀ n, 0 ≤ bbar * L ^ n ∧ 0 ≤ L ^ (n + 1) ∧ 0 ≤ K.P * L ^ n :=
    fun n ↦ ⟨by positivity, by positivity, by positivity⟩
  have hduh := nodeRows_duhamel_ring R hBT.planar.smoothD hΦc hRc hAB hBT.smoothMu N H hth hom l
      q ht₁ ht₁τ le_rfl i mt
    (fun n ↦ bbar * L ^ n) (fun n ↦ L ^ (n + 1)) (fun n ↦ K.P * L ^ n) (fun n m t ↦
      aH t * Λ ^ m * (Layer.rowG c n * Θ ^ n))
    (fun n m t ↦ aHω t * Λ ^ m * (Layer.rowG c n * Θ ^ n)) Mv hα0 hB hαD hαμ
    (Layer.nodeRows_coef _ l q hHθ) (Layer.nodeRows_coef _ l q hHω) hMvb
  have hode : ∀ m ≤ mt, ∀ t ∈ Icc t₁ B.τ, ∀ j,
      Layer.odeBoundInhom (fun n ↦
        4 * (|B.sigma κ| * (bbar * L ^ n) + K.P * L ^ n + (m : ℝ) * L ^ (n + 1)))
        (fun n ↦ aH t * Λ ^ m * (Layer.rowG c n * Θ ^ n) +
          |B.nu κ N * l|⁻¹ * (aHω t * Λ ^ m * (Layer.rowG c n * Θ ^ n)))
        (Mv m t) j ≤ (Mv m t + (aH t + |B.nu κ N * l|⁻¹ * aHω t) * Λ ^ m) * Layer.rowG c j *
          ((4 * ((mt : ℝ) + 1) + 1) * Θ) ^ j := by
    intro m hm t ht j
    have hmt : (m : ℝ) ≤ mt := by exact_mod_cast hm
    refine Layer.odeBoundInhom_rowG _ _ (Mv m t) ((aH t + |B.nu κ N * l|⁻¹ * aHω t) * Λ ^ m)
        (4 * ((mt : ℝ) + 1)) Θ c (hMv0 m t ht)
      (by have := haH t; have := haHω t; positivity) (by positivity) hΘ1 hc
        (fun n ↦ ⟨by positivity, ?_⟩) (fun n ↦ ⟨?_, ?_⟩) j
    · have hLn : L ^ n ≤ Θ ^ n := pow_le_pow_left₀ hL0 hLΘ n
      have hΘn : 0 ≤ Θ ^ n := pow_nonneg hΘ0 n
      have h13 : |B.sigma κ| * (bbar * L ^ n) + K.P * L ^ n ≤ Θ ^ (n + 1) - L * Θ ^ n := by
        have hc1 : 0 ≤ bbar * |B.sigma κ| + K.P := by positivity
        calc |B.sigma κ| * (bbar * L ^ n) + K.P * L ^ n =
              (bbar * |B.sigma κ| + K.P) * L ^ n := by ring
          _ ≤ (bbar * |B.sigma κ| + K.P) * Θ ^ n := mul_le_mul_of_nonneg_left hLn hc1
          _ ≤ (Θ - L) * Θ ^ n := mul_le_mul_of_nonneg_right (by linarith [hΘ]) hΘn
          _ = Θ ^ (n + 1) - L * Θ ^ n := by ring
      have h2 : (m : ℝ) * L ^ (n + 1) ≤ (mt : ℝ) * (L * Θ ^ n) := by
        rw [pow_succ]
        calc (m : ℝ) * (L ^ n * L) = (m : ℝ) * (L * L ^ n) := by ring
          _ ≤ (mt : ℝ) * (L * Θ ^ n) :=
            mul_le_mul hmt (mul_le_mul_of_nonneg_left hLn hL0) (by positivity) (by positivity)
      have hLT : L * Θ ^ n ≤ Θ ^ (n + 1) := by
        rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hLΘ hΘn
      have hmt0 : (0 : ℝ) ≤ mt := Nat.cast_nonneg _
      have hprod : (mt : ℝ) * (L * Θ ^ n) ≤ (mt : ℝ) * Θ ^ (n + 1) :=
        mul_le_mul_of_nonneg_left hLT hmt0
      have hLΘn0 : 0 ≤ L * Θ ^ n := by positivity
      linarith
    · have := haH t; have := haHω t; have hr : 0 ≤ Layer.rowG c n := by
        unfold Layer.rowG; positivity
      positivity
    · exact le_of_eq (by ring)
  refine ⟨Layer.nodeRows_mono hduh.1 le_rfl le_rfl fun j _ m hm t ht ↦ hode m hm t ht j,
    Layer.nodeRows_mono hduh.2 le_rfl le_rfl fun j _ m hm t ht ↦ ?_⟩
  exact mul_le_mul_of_nonneg_left (hode m hm t ht j) (abs_nonneg _)

/-- The linear flow and the propagator are jointly smooth in their two times. -/
private theorem nodeRows_piece_ring_s_pot_0_aux_props {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (p : Layer.LayerParams)
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) {Nprev Cg : ℝ} (hH : RecipeHyp p R K Nprev Cg) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ R.Phi z.1 z.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ R.Rhat z.1 z.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) := by
  have hwf := hH.wf
  obtain ⟨hopen, h0⟩ := isOpen_halfPlane_zero_mem g
  have hsub : Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    fun z hz ↦ ⟨hz.1, halfPlane_subset_halfPlaneN (hwf.node_ok z.1 hz.1) hz.2⟩
  have hUprod : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact hwf.smoothU.mono hsub
  have hD : ContDiffOn ℝ ∞ (fun t ↦ B.D t) (Icc B.tIn B.τ) :=
    (Kit.fderiv_slice_contDiffOn_open B.U B.tIn B.τ hwf.tIn_lt _ hopen hUprod).2.comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦ mk_mem_prod ht h0)
  obtain ⟨had, hbd, hmu⟩ := hH.coefSmooth
  have hsr : ∀ (φ : R2 →L[ℝ] ℝ) (v : R2) (μ : ℝ), φ.smulRight (μ • v) = μ • φ.smulRight v := by
    intro φ v μ; ext1 w
    simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_smul, mul_comm]
  have hgen : ContDiffOn ℝ ∞ (fun t ↦ ampGenRing (B.sigma κ * R.ad t) (B.sigma κ * R.bd t) (B.mu t))
      (Icc B.tIn B.τ) := by
    have hfun : (fun t ↦ ampGenRing (B.sigma κ * R.ad t) (B.sigma κ * R.bd t) (B.mu t)) = fun t ↦
        (B.sigma κ * R.ad t) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0 : R2) +
        (B.sigma κ * R.bd t) • (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1 : R2) +
        B.mu t • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1 : R2) := by
      funext t; simp only [ampGenRing, Layer.ampGen, hsr]
    rw [hfun]
    exact (((contDiffOn_const.mul had).smul contDiffOn_const).add
        ((contDiffOn_const.mul hbd).smul contDiffOn_const)).add
      (hmu.smul contDiffOn_const)
  exact ⟨Kit.linPropagator_contDiffOn_joint _ _ _ hD R.Phi R.flow,
    Kit.linPropagator_contDiffOn_joint _ _ _ hgen R.Rhat R.prop⟩

/-- Time rows after `t₁` of the swirl and vorticity amplitudes `Θ` and `Ω` of the layer. -/
theorem nodeRows_piece_ring_s_pot_0_aux_siteAmps (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      (ContDiffOn ℝ ∞ (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc t₁ B.τ)) ∧
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) t‖ ≤
          Layer.rowG c j' * Real.log p.N ^ c * L ^ j' * ‖R.xi p.N t‖ ∧
        ‖iteratedDerivWithin j' (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc t₁ B.τ) t‖ ≤
          Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
            ‖R.Rhat t B.tIn (e 0)‖ ∧
        |iteratedDerivWithin j' (fun s ↦ R.Theta (ramp Pr B Nprev) p.thetaSeed s) (Icc t₁ B.τ) t| ≤
          Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
            (‖R.Rhat t B.tIn (e 0)‖ * p.thetaSeed) ∧
        |iteratedDerivWithin j' (fun s ↦ R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s)
            (Icc t₁ B.τ) t| ≤
          Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
            (B.nu κ p.N * (‖R.Rhat t B.tIn (e 0)‖ * p.thetaSeed)) := by
  obtain ⟨𝓛, h𝓛, h𝓛n⟩ := Layer.timeRows_xi_aux_adj
  set F : R2 →L[ℝ] R2 := (EuclideanSpace.proj (1 : Fin 2)).smulRight (e 1 : R2) with hFdef
  set c : ℝ := 9 + 3 * (2 + ‖F‖) with hcdef
  have hF0 : 0 ≤ ‖F‖ := norm_nonneg _
  have hc9 : 9 ≤ c := by rw [hcdef]; nlinarith
  have hc1 : 1 ≤ c := by linarith
  refine ⟨c, hc1, 0, ?_⟩
  intro p _ _ κ B R K Nprev hRH _ i L hBT hPL t₁ bbar ht₁ ht₁τ hB
  have ht₁mem : t₁ ∈ Icc t₁ B.τ := ⟨le_rfl, ht₁τ.le⟩
  have hNp : 0 < Nprev := zero_lt_one.trans_le hRH.gauge.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hU := uniqueDiffOn_Icc ht₁τ
  have hL1 : 1 ≤ L := K.P_one.trans hPL
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hUera := uniqueDiffOn_Icc hRH.wf.tIn_lt
  have hM : 1 ≤ p.M := by
    change 1 ≤ Nat.ceil (1 / p.β ^ 2)
    exact Nat.one_le_iff_ne_zero.2
        (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by have := p.β_pos; positivity)))
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hRH.gauge.one_le_log_N
  have hlogc : 1 ≤ Real.log p.N ^ c := Real.one_le_rpow hlog (by linarith)
  have hrowc : ∀ n, 0 ≤ Layer.rowG c n := fun n ↦ by unfold Layer.rowG; positivity
  have hrow9c : ∀ n, Layer.rowG 9 n ≤ Layer.rowG c n := fun n ↦ by
    unfold Layer.rowG; exact pow_le_pow_left₀ (by norm_num) hc9 _
  set A : ℝ → (R2 →L[ℝ] R2) := fun s ↦ -(𝓛 (B.D s)) with hAdef
  have hξode : ∀ s ∈ Icc t₁ B.τ,
      HasDerivWithinAt (fun s ↦ R.xiN s) (A s (R.xiN s)) (Icc t₁ B.τ) s := by
    intro s hs
    have h := (hasDerivWithinAt_xiN B hRH.wf p.M hM R.Xt R.phase s (hera hs)).mono hera
    have hval : -(ContinuousLinearMap.adjoint (B.D s) (Layer.xiN R.Xt s)) = A s (R.xiN s) := by
      rw [hAdef]; simp only [neg_apply, h𝓛]; rfl
    rw [← hval]; exact h
  have hAC : ContDiffOn ℝ ∞ A (Icc t₁ B.τ) :=
    (𝓛.contDiff.comp_contDiffOn (hBT.planar.smoothD.mono hera)).neg
  have hαA : ∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ, ‖iteratedDerivWithin a A (Icc t₁ B.τ) s‖ ≤
      2 * L ^ (a + 1) := by
    intro a ha s hs
    have hDs : ContDiffOn ℝ ∞ (fun s ↦ B.D s) (Icc t₁ B.τ) := hBT.planar.smoothD.mono hera
    have h1 : iteratedDerivWithin a A (Icc t₁ B.τ) s =
        -(𝓛 (iteratedDerivWithin a (fun s ↦ B.D s) (Icc t₁ B.τ) s)) := by
      rw [hAdef, show (fun s ↦ -(𝓛 (B.D s))) = -(fun s ↦ 𝓛 (B.D s)) from rfl,
          iteratedDerivWithin_neg]
      congr 1
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
        show (fun s ↦ 𝓛 (B.D s)) = 𝓛 ∘ (fun s ↦ B.D s) from rfl,
        ContinuousLinearMap.iteratedFDerivWithin_comp_left 𝓛
          ((hDs s hs).of_le (hle a)) hU hs le_rfl]
      rfl
    rw [h1, norm_neg]
    refine (𝓛.le_opNorm _).trans ?_
    have h2 := hBT.planar.dtD a ha s (hera hs)
    have h3 : ‖iteratedDerivWithin a (fun s ↦ B.D s) (Icc t₁ B.τ) s‖ ≤ L ^ (a + 1) := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_subset hera hU hUera (hBT.planar.smoothD.of_le (hle a)) hs,
        ← iteratedDerivWithin_eq_iteratedFDerivWithin]
      exact h2
    exact mul_le_mul h𝓛n h3 (norm_nonneg _) (by norm_num)
  obtain ⟨hξC, hξrows⟩ := Layer.ode_timeRows ht₁τ (fun s ↦ R.xiN s) A hAC hξode i
      (fun a ↦ 2 * L ^ (a + 1))
    (fun a ↦ by positivity) hαA
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hRH.wf.tIn_lt.le⟩
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) t₁ ht₁mem
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  set gen : ℝ → (R2 →L[ℝ] R2) := fun s ↦ Layer.ampGen (R.a s) (R.b s) with hgen
  set Ag : ℝ → (R2 →L[ℝ] R2) :=
    fun s ↦ B.sigma κ • gen s + ContinuousLinearMap.toSpanSingleton ℝ F (B.mu s) with hAg
  have hAgEq : ∀ s, ampGenRing (B.sigma κ * R.ad s) (B.sigma κ * R.bd s) (B.mu s) = Ag s := by
    intro s
    rw [hAg, hgen]
    apply ContinuousLinearMap.ext
    intro v
    unfold NodeRecipeKin.a NodeRecipeKin.b
    simp only [ampGenRing, Layer.ampGen, hFdef, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_smul, smul_add]
    module
  have hyode : ∀ s ∈ Icc t₁ B.τ, HasDerivWithinAt (fun s ↦ R.Rhat s B.tIn (e 0))
      (Ag s (R.Rhat s B.tIn (e 0))) (Icc t₁ B.τ) s := by
    intro s hs
    have h := ((R.prop.eqn B.tIn htIn s (hera hs)).mono hera).clm_apply
      (hasDerivWithinAt_const s (Icc t₁ B.τ) (e 0 : R2))
    simp only [ContinuousLinearMap.comp_apply, map_zero, add_zero, hAgEq] at h
    exact h
  obtain ⟨haC, hbC, _⟩ := hRH.coefSmooth
  have hgenC : ContDiffOn ℝ ∞ gen (Icc t₁ B.τ) := by
    rw [hgen]; unfold Layer.ampGen
    exact (contDiffOn_const.smulRight ((haC.mono hera).smul contDiffOn_const)).add
      (contDiffOn_const.smulRight ((hbC.mono hera).smul contDiffOn_const))
  have hμC' : ContDiffOn ℝ ∞ B.mu (Icc t₁ B.τ) := hBT.smoothMu.mono hera
  have hAgC : ContDiffOn ℝ ∞ Ag (Icc t₁ B.τ) :=
    (hgenC.const_smul (B.sigma κ)).add
      ((ContinuousLinearMap.toSpanSingleton ℝ F).contDiff.comp_contDiffOn hμC')
  have hαAg : ∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ, ‖iteratedDerivWithin a Ag (Icc t₁ B.τ) s‖ ≤
      (B.sigma κ * bbar + ‖F‖ * L) * L ^ a := by
    intro a ha s hs
    have hg' : ContDiffWithinAt ℝ a gen (Icc t₁ B.τ) s := (hgenC s hs).of_le (hle a)
    have hμ' : ContDiffWithinAt ℝ a B.mu (Icc t₁ B.τ) s := (hμC' s hs).of_le (hle a)
    have hA1 : ContDiffWithinAt ℝ a (fun s ↦ B.sigma κ • gen s) (Icc t₁ B.τ) s := hg'.const_smul _
    have hA2 : ContDiffWithinAt ℝ a (fun s ↦ ContinuousLinearMap.toSpanSingleton ℝ F (B.mu s))
        (Icc t₁ B.τ) s :=
      ((ContinuousLinearMap.toSpanSingleton ℝ F).contDiff.contDiffAt.comp_contDiffWithinAt s
        (hμC' s hs)).of_le (hle a)
    have h1 : iteratedDerivWithin a Ag (Icc t₁ B.τ) s =
        B.sigma κ • iteratedDerivWithin a gen (Icc t₁ B.τ) s +
          iteratedDerivWithin a B.mu (Icc t₁ B.τ) s • F := by
      rw [hAg, iteratedDerivWithin_fun_add hs hU hA1 hA2,
          iteratedDerivWithin_fun_const_smul hs hU (B.sigma κ) hg',
        Layer.timeRows_Xt_aux_clm (ContinuousLinearMap.toSpanSingleton ℝ F) hμ' hU hs,
        ContinuousLinearMap.toSpanSingleton_apply]
    have hμrow : |iteratedDerivWithin a B.mu (Icc t₁ B.τ) s| ≤ K.P * L ^ a := by
      have h2 := hBT.dtMu a ha s (hera hs)
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_subset hera hU hUera (hBT.smoothMu.of_le (hle a)) hs,
        ← iteratedDerivWithin_eq_iteratedFDerivWithin]
      exact h2
    rw [h1]
    calc ‖B.sigma κ • iteratedDerivWithin a gen (Icc t₁ B.τ) s +
          iteratedDerivWithin a B.mu (Icc t₁ B.τ) s • F‖
        ≤ ‖B.sigma κ • iteratedDerivWithin a gen (Icc t₁ B.τ) s‖ +
          ‖iteratedDerivWithin a B.mu (Icc t₁ B.τ) s • F‖ :=
          norm_add_le _ _
      _ = B.sigma κ * ‖iteratedDerivWithin a gen (Icc t₁ B.τ) s‖ +
          |iteratedDerivWithin a B.mu (Icc t₁ B.τ) s| * ‖F‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hσ]
      _ ≤ B.sigma κ * (bbar * L ^ a) + K.P * L ^ a * ‖F‖ := by
          gcongr
          exact hB a ha s hs
      _ ≤ B.sigma κ * (bbar * L ^ a) + L * L ^ a * ‖F‖ := by gcongr
      _ = (B.sigma κ * bbar + ‖F‖ * L) * L ^ a := by ring
  obtain ⟨hyC, hyrows⟩ := Layer.ode_timeRows ht₁τ (fun s ↦ R.Rhat s B.tIn (e 0)) Ag hAgC hyode i
    (fun a ↦ (B.sigma κ * bbar + ‖F‖ * L) * L ^ a) (fun a ↦ by positivity) hαAg
  refine ⟨⟨?_, hyC⟩, ?_⟩
  · have hxi_fun' : (fun s ↦ R.xi p.N s) = fun s ↦ p.N • R.xiN s := rfl
    rw [hxi_fun']; exact hξC.const_smul p.N
  intro j' hj' t ht
  have hξgeo := Layer.odeBound_geometric (fun a ↦ 2 * L ^ (a + 1)) ‖R.xiN t‖ 2 L (norm_nonneg _)
      (by norm_num) hL1
    (fun a ↦ ⟨by positivity, le_of_eq rfl⟩) j'
  have hξ1 : ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t‖ ≤
      ‖R.xiN t‖ * (j'.factorial : ℝ) * (9 * L) ^ j' := by
    refine ((hξrows j' hj' t ht).trans hξgeo).trans (le_of_eq ?_)
    norm_num
  have hxi_fun : (fun s ↦ R.xi p.N s) = fun s ↦ p.N • R.xiN s := rfl
  have hfact := Layer.timeRows_props_aux_fact j'
  have hξfin : ‖iteratedDerivWithin j' (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) t‖ ≤
      Layer.rowG c j' * Real.log p.N ^ c * L ^ j' * ‖R.xi p.N t‖ := by
    rw [hxi_fun, iteratedDerivWithin_fun_const_smul ht hU p.N ((hξC t ht).of_le (hle j')),
        norm_smul,
      show R.xi p.N t = p.N • R.xiN t from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
    calc p.N * ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t‖
        ≤ p.N * (‖R.xiN t‖ * (j'.factorial : ℝ) * (9 * L) ^ j') := by gcongr
      _ = ((j'.factorial : ℝ) * 9 ^ j') * 1 * L ^ j' * (p.N * ‖R.xiN t‖) := by rw [mul_pow]; ring
      _ ≤ Layer.rowG c j' * Real.log p.N ^ c * L ^ j' * (p.N * ‖R.xiN t‖) := by
          have h1 : ((j'.factorial : ℝ) * 9 ^ j') * 1 ≤ Layer.rowG c j' * Real.log p.N ^ c :=
            mul_le_mul (hfact.trans (hrow9c j')) hlogc zero_le_one (hrowc j')
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (pow_nonneg hL0 _))
              (by positivity)
  have hygeo := Layer.odeBound_geometric (fun a ↦ (B.sigma κ * bbar + ‖F‖ * L) * L ^ a)
      ‖R.Rhat t B.tIn (e 0)‖
    ((B.sigma κ * bbar + ‖F‖ * L) / L) L
    (norm_nonneg _) (by positivity) hL1 (fun a ↦
      ⟨by positivity, le_of_eq (by rw [pow_succ]; field_simp)⟩) j'
  have hfact2 : (j'.factorial : ℝ) * (3 * (2 + ‖F‖)) ^ j' ≤ Layer.rowG c j' := by
    have h1 := Layer.timeRows_Xt_aux_fact (3 * (2 + ‖F‖)) (by nlinarith) j'
    refine h1.trans ?_
    unfold Layer.rowG; exact pow_le_pow_left₀ (by positivity) (by rw [hcdef]; linarith) _
  have hy : ‖iteratedDerivWithin j' (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc t₁ B.τ) t‖ ≤
      Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
        ‖R.Rhat t B.tIn (e 0)‖ := by
    refine ((hyrows j' hj' t ht).trans hygeo).trans ?_
    have hrate : 3 * ((B.sigma κ * bbar + ‖F‖ * L) / L + 1) * L =
        3 * ((1 + ‖F‖) * L + bbar * B.sigma κ) := by
      cas
    have hLb : 0 ≤ L + bbar * B.sigma κ := by positivity
    have hrate2 : 3 * ((1 + ‖F‖) * L + bbar * B.sigma κ) ≤
        (3 * (2 + ‖F‖)) * (L + bbar * B.sigma κ) := by
      have hd : 0 ≤ 3 * L + 3 * (1 + ‖F‖) * (bbar * B.sigma κ) := by positivity
      linarith
    have hr0 : 0 ≤ 3 * ((1 + ‖F‖) * L + bbar * B.sigma κ) := by
      have := mul_nonneg hbbar hσ; positivity
    have hpow : (3 * ((1 + ‖F‖) * L + bbar * B.sigma κ)) ^ j' ≤
        ((3 * (2 + ‖F‖)) * (L + bbar * B.sigma κ)) ^ j' :=
      pow_le_pow_left₀ hr0 hrate2 j'
    rw [hrate]
    calc ‖R.Rhat t B.tIn (e 0)‖ * (j'.factorial : ℝ) * (3 * ((1 + ‖F‖) * L + bbar * B.sigma κ)) ^ j'
        ≤ ‖R.Rhat t B.tIn (e 0)‖ * (j'.factorial : ℝ) *
          ((3 * (2 + ‖F‖)) * (L + bbar * B.sigma κ)) ^ j' :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((j'.factorial : ℝ) * (3 * (2 + ‖F‖)) ^ j') * 1 * (L + bbar * B.sigma κ) ^ j' *
          ‖R.Rhat t B.tIn (e 0)‖ := by
          rw [mul_pow]; ring
      _ ≤ Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
          ‖R.Rhat t B.tIn (e 0)‖ := by
          have h1 : ((j'.factorial : ℝ) * (3 * (2 + ‖F‖)) ^ j') * 1 ≤
              Layer.rowG c j' * Real.log p.N ^ c :=
            mul_le_mul hfact2 hlogc zero_le_one (hrowc j')
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (pow_nonneg hLb _))
              (norm_nonneg _)
  have hramp : ∀ s ∈ Icc t₁ B.τ, ramp Pr B Nprev s = 1 := fun s hs ↦
    (Layer.ramp_flat Pr B.toBackground Nprev hNp s).2 (ht₁.trans hs.1)
  have hcomp : ∀ (q : Fin 2),
      |iteratedDerivWithin j' (fun s ↦ R.Rhat s B.tIn (e 0) q) (Icc t₁ B.τ) t| ≤
      Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
          ‖R.Rhat t B.tIn (e 0)‖ := by
    intro q
    have h := Layer.timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) q)
        ((hyC t ht).of_le (hle j')) hU ht
    have h' : iteratedDerivWithin j' (fun s ↦ R.Rhat s B.tIn (e 0) q) (Icc t₁ B.τ) t =
        (iteratedDerivWithin j' (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc t₁ B.τ) t) q := h
    rw [h']
    exact (abs_apply_le_norm _ q).trans hy
  have hTheta : Set.EqOn (fun s ↦ R.Theta (ramp Pr B Nprev) p.thetaSeed s) (fun s ↦
      p.thetaSeed * R.Rhat s B.tIn (e 0) 0)
      (Icc t₁ B.τ) := fun s hs ↦ by
    change ramp Pr B Nprev s * p.thetaSeed * R.growth s =
        _; rw [hramp s hs]; unfold NodeRecipeKin.growth; ring
  have hOmega : Set.EqOn (fun s ↦ R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s)
      (fun s ↦ (B.nu κ p.N * p.thetaSeed) * R.Rhat s B.tIn (e 0) 1) (Icc t₁ B.τ) := fun s hs ↦ by
    change B.nu κ p.N * (ramp Pr B Nprev s * p.thetaSeed * R.whatD s) =
        _; rw [hramp s hs]; unfold NodeRecipeKin.whatD; ring
  have hseed : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hν : 0 ≤ B.nu κ p.N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hq : ∀ (q : Fin 2), ContDiffWithinAt ℝ j' (fun s ↦ R.Rhat s B.tIn (e 0) q) (Icc t₁ B.τ) t :=
    fun q ↦ by
    have h : ContDiffWithinAt ℝ j' (fun s ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) q) (R.Rhat s B.tIn (e 0))) (Icc t₁ B.τ) t :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) q).contDiff.comp_contDiffOn hyC) t ht).of_le
        (hle j')
    exact h
  refine ⟨hξfin, hy, ?_, ?_⟩
  · rw [iteratedDerivWithin_congr hTheta ht,
        iteratedDerivWithin_const_mul ht hU p.thetaSeed (hq 0), abs_mul,
      abs_of_nonneg hseed]
    calc p.thetaSeed * |iteratedDerivWithin j' (fun s ↦ R.Rhat s B.tIn (e 0) 0) (Icc t₁ B.τ) t|
        ≤ p.thetaSeed * (Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
          ‖R.Rhat t B.tIn (e 0)‖) := by
          gcongr; exact hcomp 0
      _ = Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
          (‖R.Rhat t B.tIn (e 0)‖ * p.thetaSeed) := by ring
  · rw [iteratedDerivWithin_congr hOmega ht,
        iteratedDerivWithin_const_mul ht hU (B.nu κ p.N * p.thetaSeed) (hq 1), abs_mul,
      abs_of_nonneg (mul_nonneg hν hseed)]
    calc B.nu κ p.N * p.thetaSeed * |iteratedDerivWithin j' (fun s ↦ R.Rhat s B.tIn (e 0) 1)
          (Icc t₁ B.τ) t|
        ≤ B.nu κ p.N * p.thetaSeed * (Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^
          j' * ‖R.Rhat t B.tIn (e 0)‖) := by
          gcongr; exact hcomp 1
      _ = Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
          (B.nu κ p.N * (‖R.Rhat t B.tIn (e 0)‖ * p.thetaSeed)) := by
          linarith

/-- `envScale 1 = growth θ_seed`. -/
private theorem nodeRows_piece_ring_s_pot_0_aux_env1 {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g}
    (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B) (t : ℝ) : envScale p R 1 t = R.growth t * p.thetaSeed := by
  simp [envScale]

/-- The first piece is the main piece. -/
private theorem nodeRows_piece_ring_s_pot_0_aux_piece1 (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {M : ℕ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ M B) (Nprev : ℝ) : piece Pr p R Nprev 1 =
      mainPiece Pr p R Nprev := by
  rfl

/-- Node time rows of the first piece:
`c (log N) ^ c envScale 1 (c (log N) ^ c λ) ^ m rowG c j (c (L + b σ)) ^ j`, times `|ν l|` for the
vorticity. -/
private theorem nodeRows_piece_ring_s_pot_0_aux_base (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (l : ℕ) (q : Fin 2) (mt : ℕ),
        Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev 1).th.g l q) (i + 1) mt
            (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R 1 t) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
          Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev 1).om.g l q) (i + 1) mt
            (fun j m t ↦ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * envScale p R 1 t) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
                (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j))) := by
  obtain ⟨c₁, hc₁, N₁, hS1⟩ := nodeRows_piece_ring_s_pot_0_aux_siteAmps g Pr β Cg
  refine ⟨max (c₁ + Cg) 2, le_max_right _ _, N₁, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB l q mt
  set c := max (c₁ + Cg) 2
  have hc1c : c₁ ≤ c := by have := le_max_left (c₁ + Cg) 2; linarith
  have hCgc : c₁ + Cg ≤ c := le_max_left _ _
  have hc2 : (2 : ℝ) ≤ c := le_max_right _ _
  have hc1 : (1 : ℝ) ≤ c := by linarith
  obtain ⟨⟨-, -⟩, hSrows⟩ := hS1 p hpβ hpN R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB
  have hG := hH.gauge
  have hwf := hH.wf
  have hab := hwf.tIn_lt
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hL1 : 1 ≤ L := K.P_one.trans hPL
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hΘ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have hlam : 0 ≤ Layer.lamPow p 1 := (Layer.lamPow_pos p 1).le
  have hLc : 0 ≤ Real.log p.N ^ c := Real.rpow_nonneg (by linarith) _
  obtain ⟨hΦc, hRc⟩ := nodeRows_piece_ring_s_pot_0_aux_props p R K hH
  have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hab.le⟩
  have hg1 : R.growth B.tIn = 1 := by
    change (R.Rhat B.tIn B.tIn (e 0)) 0 = 1
    rw [R.prop.init B.tIn htIn]; simp [e]
  have hRe : ∀ t ∈ Icc t₁ B.τ, ‖R.Rhat t B.tIn (e 0)‖ ≤ K.CR' * R.growth t := by
    intro t ht
    have h := hH.propagator B.tIn htIn t (hera ht) (hera ht).1
    rw [hg1, mul_one] at h
    calc ‖R.Rhat t B.tIn (e 0)‖ ≤
          ‖R.Rhat t B.tIn‖ * ‖(e 0 : R2)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖R.Rhat t B.tIn‖ := by simp [e]
      _ ≤ K.CR' * R.growth t := h
  set ρR : ℕ → ℝ → ℝ := fun j t ↦ Layer.rowG c₁ j * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j *
      ‖R.Rhat t B.tIn (e 0)‖
    with hρR
  have hρ : ∀ j ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin j (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc t₁ B.τ) t‖ ≤ ρR j t :=
    fun j hj t ht ↦ (hSrows j hj t ht).2.1
  have hmain := nodeRows_mainPiece_ring Pr p R hab Nprev hNp hΦc hRc ht₁ ht₁τ le_rfl
      (i + 1) mt ρR hρ l q
  rw [nodeRows_piece_ring_s_pot_0_aux_piece1]
  have hshape0 : ∀ (j m : ℕ) (t : ℝ), t ∈ Icc t₁ B.τ →
      0 ≤ (c * Real.log p.N ^ c * envScale p R 1 t) *
      (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
        (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j) := by
    intro j m t ht
    have henv : 0 ≤ envScale p R 1 t := by
      rw [nodeRows_piece_ring_s_pot_0_aux_env1]; exact mul_nonneg
          (hH.growth_pos t (hera ht)).le hth.le
    have : 0 ≤ Layer.rowG c j := by unfold Layer.rowG; positivity
    positivity
  have hkey : ∀ (j : ℕ), ∀ t ∈ Icc t₁ B.τ, |p.thetaSeed| * ρR j t ≤
      (c * Real.log p.N ^ c * envScale p R 1 t) * (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ 0 *
        (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j) := by
    intro j t ht
    rw [pow_zero, mul_one, abs_of_pos hth, hρR, nodeRows_piece_ring_s_pot_0_aux_env1 p R t]
    have hgr : 0 ≤ R.growth t := (hH.growth_pos t (hera ht)).le
    have hCR : Real.log p.N ^ c₁ * K.CR' ≤ c * Real.log p.N ^ c := by
      have h0 : K.CR' ≤ Real.log p.N ^ Cg := hG.CR'
      have h1 : Real.log p.N ^ c₁ * Real.log p.N ^ Cg = Real.log p.N ^ (c₁ + Cg) :=
        (Real.rpow_add (by linarith) _ _).symm
      have h2 : Real.log p.N ^ (c₁ + Cg) ≤ Real.log p.N ^ c :=
        Real.rpow_le_rpow_of_exponent_le hlog hCgc
      have h3 : 0 ≤ Real.log p.N ^ c₁ := Real.rpow_nonneg (by linarith) _
      calc Real.log p.N ^ c₁ * K.CR' ≤
            Real.log p.N ^ c₁ * Real.log p.N ^ Cg := mul_le_mul_of_nonneg_left h0 h3
        _ = Real.log p.N ^ (c₁ + Cg) := h1
        _ ≤ Real.log p.N ^ c := h2
        _ ≤ c * Real.log p.N ^ c := le_mul_of_one_le_left hLc hc1
    have hr : Layer.rowG c₁ j ≤ Layer.rowG c j := pow_le_pow_left₀ (by linarith) hc1c _
    have hr0 : 0 ≤ Layer.rowG c j := by unfold Layer.rowG; positivity
    have hΘj : (L + bbar * B.sigma κ) ^ j ≤ (c * (L + bbar * B.sigma κ)) ^ j :=
      pow_le_pow_left₀ hΘ0 (le_mul_of_one_le_left hΘ0 hc1) j
    have h1 : Layer.rowG c₁ j * (L + bbar * B.sigma κ) ^ j ≤
        Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j :=
      mul_le_mul hr hΘj (by positivity) hr0
    have h2 : Real.log p.N ^ c₁ * ‖R.Rhat t B.tIn (e 0)‖ ≤ (c * Real.log p.N ^ c) * R.growth t := by
      have h3 : 0 ≤ Real.log p.N ^ c₁ := Real.rpow_nonneg (by linarith) _
      calc Real.log p.N ^ c₁ * ‖R.Rhat t B.tIn (e 0)‖ ≤ Real.log p.N ^ c₁ * (K.CR' * R.growth t) :=
            mul_le_mul_of_nonneg_left (hRe t ht) h3
        _ = (Real.log p.N ^ c₁ * K.CR') * R.growth t := by ring
        _ ≤ (c * Real.log p.N ^ c) * R.growth t := mul_le_mul_of_nonneg_right hCR hgr
    calc p.thetaSeed * (Layer.rowG c₁ j * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j *
        ‖R.Rhat t B.tIn (e 0)‖)
        = p.thetaSeed * ((Layer.rowG c₁ j * (L + bbar * B.sigma κ) ^ j) *
          (Real.log p.N ^ c₁ * ‖R.Rhat t B.tIn (e 0)‖)) := by
          linarith
      _ ≤ p.thetaSeed * ((Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j) *
          ((c * Real.log p.N ^ c) * R.growth t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) hth.le
      _ = _ := by ring
  constructor
  · refine Layer.nodeRows_mono hmain.1 le_rfl le_rfl fun j _ m _ t ht ↦ ?_
    split_ifs with hcond
    · obtain ⟨hm0, -, -⟩ := hcond
      subst hm0
      exact hkey j t ht
    · exact hshape0 j m t ht
  · refine Layer.nodeRows_mono hmain.2 le_rfl le_rfl fun j _ m _ t ht ↦ ?_
    split_ifs with hcond
    · obtain ⟨hm0, -, -⟩ := hcond
      subst hm0
      exact mul_le_mul_of_nonneg_left (hkey j t ht) (abs_nonneg _)
    · exact mul_nonneg (abs_nonneg _) (hshape0 j m t ht)

/-- `envScale (n + 1) = envScale n N ^ (-β)`. -/
private theorem nodeRows_piece_ring_s_pot_0_aux_envSucc {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g} (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B) (t : ℝ) (hN : 0 < p.N) (n : ℕ) :
    envScale p R (n + 1) t = envScale p R n t * p.N ^ (-p.β) := by
  unfold envScale
  rw [show (-(p.β * (((n + 1 : ℕ) : ℝ) - 1))) = -(p.β * ((n : ℝ) - 1)) + (-p.β) by push_cast; ring,
    Real.rpow_add hN]
  ring

/-- Piece `n + 1` is the Duhamel integral of minus the force left by piece `n`. -/
theorem nodeRows_piece_ring_s_pot_0_aux_pieceSucc (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {M : ℕ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ M B) (Nprev : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    piece Pr p R Nprev (n + 1) = duhamel R p.N (Layer.Pres2.neg (Ftilde Pr p R Nprev n)) := by
  have hn0 : n ≠ 0 := by omega
  simp [piece, pieceFam, Ftilde, Def46r.nextPiece, hn0]

/-- Induction step of the node rows of the pieces: rows for piece `n'` give rows for piece `n' + 1`.
-/
private theorem nodeRows_piece_ring_s_pot_0_aux_step (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) (n : ℕ)
    (hn : 1 ≤ n) (cn : ℝ) (hcn2 : 2 ≤ cn) (Nn : ℝ)
    (hIH : ∀ (p : Layer.LayerParams), p.β = β → Nn ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      n ≤ p.M → ∀ n', 1 ≤ n' → n' ≤ n → ∀ (l : ℕ) (q : Fin 2) (mt : ℕ), mt ≤
        2 * p.M + 3 + (p.M - n') * (2 * p.M + 2) →
        Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').th.g l q) (i + 1) mt
            (fun j m t ↦ (cn * Real.log p.N ^ cn * envScale p R n' t) *
              (cn * Real.log p.N ^ cn * Layer.lamPow p 1) ^ m *
              (Layer.rowG cn j * (cn * (L + bbar * B.sigma κ)) ^ j)) ∧
          Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').om.g l q) (i + 1) mt
            (fun j m t ↦ |B.nu κ p.N * l| * ((cn * Real.log p.N ^ cn * envScale p R n' t) *
              (cn * Real.log p.N ^ cn * Layer.lamPow p 1) ^ m *
                (Layer.rowG cn j * (cn * (L + bbar * B.sigma κ)) ^ j)))) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      n + 1 ≤ p.M → ∀ n', 1 ≤ n' → n' ≤ n + 1 → ∀ (l : ℕ) (q : Fin 2) (mt : ℕ), mt ≤
        2 * p.M + 3 + (p.M - n') * (2 * p.M + 2) →
        Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').th.g l q) (i + 1) mt
            (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R n' t) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
          Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').om.g l q) (i + 1) mt
            (fun j m t ↦ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * envScale p R n' t) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
                (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨2, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  by_cases hβ80 : β ≤ 1 / 80
  swap
  · exact ⟨2, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_le) hβ80⟩
  obtain ⟨k₀, hk₀, c₀, _, N₀, hFt⟩ := nodeRowsFt_all_ring g Pr β Cg
  have hJS := piece_jointSmooth_ring Pr β Cg
  obtain ⟨Cx, Cb, -, -, Nab, hABr⟩ := timeRows_kin_ring g β Cg hCg
  obtain ⟨Ns, hsrc⟩ := srcBound_recipe_ring g Pr β Cg hCg
  have hsrcC : ∀ m : ℕ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Ns ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → n ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, SrcBoundAt (recipeH Pr p R Nprev) p κ B R C n m t := by
    intro m
    obtain ⟨C, hC⟩ := hsrc m n hn
    exact ⟨C, fun p hpβ hpN κ B R K Nprev hH hA hnM t ht ↦
        (hC p hpβ hpN R K Nprev hH hA hnM t ht).2⟩
  choose Cs hCs using hsrcC
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2)
  set mtop : ℕ := 2 * M₀ + 3 + M₀ * (2 * M₀ + 2) with hmtop
  set Cg' : ℝ := max Cg 0
  have hCg'0 : 0 ≤ Cg' := le_max_right _ _
  have hCgCg' : Cg ≤ Cg' := le_max_left _ _
  set Cst : ℝ := (∑ m ∈ Finset.range (mtop + 1), |Cs m|) + 1 + Cg' with hCst
  have hsum0 : 0 ≤ ∑ m ∈ Finset.range (mtop + 1), |Cs m| := Finset.sum_nonneg fun m _ ↦
      abs_nonneg (Cs m)
  have hCst1 : 1 ≤ Cst := by rw [hCst]; linarith
  have hCsle : ∀ m ≤ mtop, |Cs m| + Cg' ≤ Cst := by
    intro m hm
    have h := Finset.single_le_sum (f := fun m ↦ |Cs m|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    rw [hCst]; linarith
  set c : ℝ := max cn c₀
  have hcnc : cn ≤ c := le_max_left _ _
  have hc0c : c₀ ≤ c := le_max_right _ _
  have hc1 : 1 ≤ c := by linarith
  set c' : ℝ := c ^ k₀ with hc'
  have hc'1 : 1 ≤ c' := one_le_pow₀ hc1
  have hcc' : c ≤ c' := by rw [hc']; exact le_self_pow₀ hc1 (by omega)
  have hc'2 : 2 ≤ c' := le_trans (hcn2.trans hcnc) hcc'
  set cnext : ℝ := (4 * (mtop : ℝ) + 5) * (6 * c' + 4 * Cst + 4 * Cg' + 8 + cn) with hcnext
  have hinner : 6 * c' + 4 * Cst + 4 * Cg' + 8 + cn ≤ cnext := by nlinarith
  have hcn_next : cn ≤ cnext := by linarith
  have hcnext2 : 2 ≤ cnext := by linarith
  obtain ⟨Nc, hNc⟩ := Layer.nodeRows_piece_aux_polylog c β hc1 hβ hβ80
  refine ⟨cnext, hcnext2, max (max (max Nn N₀) (max Nab Ns)) Nc, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB hnM n' hn1' hn'' l q mt hmt
  have hpN' : max (max Nn N₀) (max Nab Ns) ≤ p.N := (le_max_left _ _).trans hpN
  have hNcN : Nc ≤ p.N := (le_max_right _ _).trans hpN
  have hNn : Nn ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN'
  have hN0 : N₀ ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN'
  have hNab : Nab ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hpN'
  have hNs : Ns ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hpN'
  have hG := hH.gauge
  have hwf := hH.wf
  have hab := hwf.tIn_lt
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ), hG.N_ge]
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 < Real.log p.N := by linarith
  have hL1 : 1 ≤ L := K.P_one.trans hPL
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hΘ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have hlam : 0 ≤ Layer.lamPow p 1 := (Layer.lamPow_pos p 1).le
  have henv0 : ∀ k t, t ∈ Icc t₁ B.τ → 0 ≤ envScale p R k t := by
    intro k t ht; unfold envScale
    exact mul_nonneg (mul_nonneg (hH.growth_pos t (hera ht)).le hth.le)
        (Real.rpow_nonneg hNpos.le _)
  have hM : p.M = M₀ := by
    change Nat.ceil (1 / p.β ^ 2) = M₀
    rw [hpβ]
  by_cases hle : n' ≤ n
  · have h := hIH p hpβ hNn R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB (by omega) n'
        hn1' hle l q mt hmt
    refine ⟨Layer.nodeRows_mono h.1 le_rfl le_rfl fun j _ m _ t ht ↦
        ?_, Layer.nodeRows_mono h.2 le_rfl le_rfl fun j _ m _ t ht ↦ ?_⟩
    · exact Layer.nodeRows_piece_aux_mono (by linarith) hcn_next hlog (henv0 n' t ht) hlam hΘ0 j m
    · exact mul_le_mul_of_nonneg_left
          (Layer.nodeRows_piece_aux_mono (by linarith) hcn_next hlog (henv0 n' t ht) hlam hΘ0 j m)
        (abs_nonneg _)
  have hn'eq : n' = n + 1 := by omega
  subst hn'eq
  have hmt' : mt ≤ mtop := by
    refine hmt.trans ?_
    rw [hM, hmtop]
    have : (M₀ - (n + 1)) * (2 * M₀ + 2) ≤ M₀ * (2 * M₀ + 2) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  have hbud : ∀ n'', n'' ≤ n → mt + 2 * p.M + 2 ≤ 2 * p.M + 3 + (p.M - n'') * (2 * p.M + 2) := by
    intro n'' hn''
    have h1 : p.M - (n + 1) + 1 = p.M - n := by omega
    have h3 : (p.M - n) * (2 * p.M + 2) ≤ (p.M - n'') * (2 * p.M + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : (p.M - (n + 1)) * (2 * p.M + 2) + (2 * p.M + 2) = (p.M - n) * (2 * p.M + 2) := by
      rw [← h1, add_mul, one_mul]
    omega
  have hZ : ∀ n'', 1 ≤ n'' → n'' ≤ n → ∀ (l' : ℕ) (q' : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n'').th.g l' q') i (mt + 2 * p.M + 2)
          (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R n'' t) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n'').om.g l' q') i (mt + 2 * p.M + 2)
          (fun j m t ↦ |B.nu κ p.N * l'| * ((c * Real.log p.N ^ c * envScale p R n'' t) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j))) := by
    intro n'' h1 h2 l' q'
    have h := hIH p hpβ hNn R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB (by omega) n'' h1 h2 l'
        q' (mt + 2 * p.M + 2)
      (hbud n'' h2)
    refine ⟨Layer.nodeRows_mono h.1 (Nat.le_succ i) le_rfl fun j _ m _ t ht ↦ ?_,
      Layer.nodeRows_mono h.2 (Nat.le_succ i) le_rfl fun j _ m _ t ht ↦ ?_⟩
    · exact Layer.nodeRows_piece_aux_mono (by linarith) hcnc hlog (henv0 n'' t ht) hlam hΘ0 j m
    · exact mul_le_mul_of_nonneg_left
          (Layer.nodeRows_piece_aux_mono (by linarith) hcnc hlog (henv0 n'' t ht) hlam hΘ0 j m)
        (abs_nonneg _)
  have hΛN : c * Real.log p.N ^ c * Layer.lamPow p 1 ≤ p.N := by
    have h := hNc p.N hNcN
    unfold Layer.lamPow; rwa [hpβ, show 2 * β * ((1 : ℕ) : ℝ) = 2 * β by simp]
  have hmtM : mt ≤ 2 * p.M + 3 + p.M * (2 * p.M + 2) := by rw [hM]; exact hmt'
  have hsrcRows :=
    (hFt p hpβ hN0 R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB c hc0c hΛN n hn
        (by omega) mt hmtM
    hZ l q).1
  have hpiece := nodeRows_piece_ring_s_pot_0_aux_pieceSucc Pr p R Nprev n hn
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = c' * Real.log p.N ^ c' * Layer.lamPow p 1 := ⟨_, rfl⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ, A₀ = c' * Real.log p.N ^ c' := ⟨_, rfl⟩
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; positivity
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have haHeq : ∀ t ∈ Icc t₁ B.τ, A₀ * max (envScale p R (n + 1) t) 0 =
      A₀ * envScale p R (n + 1) t :=
    fun t ht ↦ by rw [max_eq_left (henv0 (n + 1) t ht)]
  have hHθ : Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Layer.Pres2.neg (Ftilde Pr p R Nprev n)).th.g l q) i mt
      (fun j m t ↦ (A₀ * max (envScale p R (n + 1) t) 0) * Λ ^ m *
        (Layer.rowG c' j * (c' * (L + bbar * B.sigma κ)) ^ j)) := by
    have h := Layer.nodeRows_presNeg ht₁τ (Ftilde Pr p R Nprev n).th l q hsrcRows.1
    refine Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t ht ↦ le_of_eq ?_
    rw [haHeq t ht, hA₀, hΛ]
  have hHω : Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Layer.Pres2.neg (Ftilde Pr p R Nprev n)).om.g l q) i mt
      (fun j m t ↦ ((|B.nu κ p.N * l| + p.N) * (A₀ * max (envScale p R (n + 1) t) 0)) * Λ ^ m *
        (Layer.rowG c' j * (c' * (L + bbar * B.sigma κ)) ^ j)) := by
    have h := Layer.nodeRows_presNeg ht₁τ (Ftilde Pr p R Nprev n).om l q hsrcRows.2
    refine Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t ht ↦ le_of_eq ?_
    rw [haHeq t ht, hA₀, hΛ]; ring
  have hJ := fun l' q' ↦ hJS p hpβ R K Nprev hH n hn l' q'
  have hthH : ∀ (l' : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (Layer.Pres2.neg (Ftilde Pr p R Nprev n)).th.g l' sl z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) := fun l' sl ↦ (hJ l' sl).2.2.1.neg
  have homH : ∀ (l' : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (Layer.Pres2.neg (Ftilde Pr p R Nprev n)).om.g l' sl z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) := fun l' sl ↦ (hJ l' sl).2.2.2.neg
  have hABs := (hABr p hpβ hNab R K Nprev hH hA i L hBT).2.1
  have hσG : B.sigma κ ≤ Real.log p.N ^ Cg' := by
    have hA := hG.Aflat; have hκ := hG.kappa
    have hG1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
    have h1 : κ * B.Aflat ≤ p.gauge Cg ^ 2 := by
      rw [sq]; exact mul_le_mul hκ.2.1 hA.2 (by linarith [hA.1]) (by linarith [hG1])
    have h2 : B.sigma κ ≤ p.gauge Cg := by
      unfold Layer.Background.sigma
      calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg ^ 2) := Real.sqrt_le_sqrt h1
        _ = p.gauge Cg := Real.sqrt_sq (by linarith)
    refine h2.trans ?_
    unfold Layer.LayerParams.gauge
    exact Real.rpow_le_rpow_of_exponent_le hlog hCgCg'
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ → ℝ, S = fun m ↦ Cst * Real.log p.N ^ Cst * p.thetaSeed *
      p.N ^ (-(p.β * ((n : ℝ) - 1))) * Layer.lamPow p m * p.N ^ (-(3 * p.β / 2)) := ⟨_, rfl⟩
  have hlamm0 : ∀ m, 0 ≤ Layer.lamPow p m := fun m ↦ (Layer.lamPow_pos p m).le
  have hS0 : ∀ m, 0 ≤ S m := fun m ↦ by rw [hSdef]; have := hlamm0 m; positivity
  have hsrcPt : ∀ s ∈ Icc B.tIn B.τ, ∀ m ≤ mt,
      Cs m * Real.log p.N ^ Cs m * B.sigma κ * envScale p R n s * Layer.lamPow p m * p.N ^
        (-(3 * p.β / 2)) ≤
        R.growth s * S m := by
    intro s hs m hm
    have hgr : 0 ≤ R.growth s := (hH.growth_pos s hs).le
    have hkey : Cs m * Real.log p.N ^ Cs m * B.sigma κ ≤ Cst * Real.log p.N ^ Cst := by
      have h1 : Cs m * Real.log p.N ^ Cs m ≤ |Cs m| * Real.log p.N ^ |Cs m| :=
        Layer.nodeRows_piece_aux_CLC hlog le_rfl
      have h2 : |Cs m| * Real.log p.N ^ |Cs m| * Real.log p.N ^ Cg' =
          |Cs m| * Real.log p.N ^ (|Cs m| + Cg') := by
        rw [mul_assoc, ← Real.rpow_add hlog0]
      have h3 : |Cs m| * Real.log p.N ^ (|Cs m| + Cg') ≤ Cst * Real.log p.N ^ Cst :=
        mul_le_mul (by linarith [hCsle m (hm.trans hmt'), abs_nonneg (Cs m)])
          (Real.rpow_le_rpow_of_exponent_le hlog (hCsle m (hm.trans hmt')))
          (Real.rpow_nonneg hlog0.le _) (by linarith)
      have h0 : 0 ≤ |Cs m| * Real.log p.N ^ |Cs m| :=
        mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hlog0.le _)
      calc Cs m * Real.log p.N ^ Cs m * B.sigma κ ≤
            (|Cs m| * Real.log p.N ^ |Cs m|) * Real.log p.N ^ Cg' :=
            mul_le_mul h1 hσG hσ h0
        _ = |Cs m| * Real.log p.N ^ (|Cs m| + Cg') := h2
        _ ≤ Cst * Real.log p.N ^ Cst := h3
    have h0 : 0 ≤ R.growth s * p.thetaSeed * p.N ^ (-(p.β * ((n : ℝ) - 1))) *
        Layer.lamPow p m * p.N ^
        (-(3 * p.β / 2)) := by
      have := hlamm0 m; positivity
    unfold envScale
    rw [hSdef]
    calc Cs m * Real.log p.N ^ Cs m * B.sigma κ *
          (R.growth s * p.thetaSeed * p.N ^ (-(p.β * ((n : ℝ) - 1)))) *
          Layer.lamPow p m * p.N ^ (-(3 * p.β / 2))
        = (Cs m * Real.log p.N ^ Cs m * B.sigma κ) *
          (R.growth s * p.thetaSeed * p.N ^ (-(p.β * ((n : ℝ) - 1))) *
          Layer.lamPow p m * p.N ^ (-(3 * p.β / 2))) := by ring
      _ ≤ (Cst * Real.log p.N ^ Cst) * (R.growth s * p.thetaSeed * p.N ^ (-(p.β * ((n : ℝ) - 1))) *
          Layer.lamPow p m *
          p.N ^ (-(3 * p.β / 2))) := mul_le_mul_of_nonneg_right hkey h0
      _ = _ := by ring
  have hSθ : ∀ s ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ mt →
      |iteratedPartialDeriv v ((Layer.Pres2.neg (Ftilde Pr p R Nprev n)).th.coef l q s) 0| ≤
          R.growth s * S v.length := by
    intro s hs v hv
    have hsb := (hCs v.length p hpβ hNs R K Nprev hH hA (by omega) s hs l q).1
    have h := duhamelStep_ring_margin_s_for_3_auxCoef
        (Layer.Pres2.neg (Ftilde Pr p R Nprev n)).th l q
        s v.length hsb v le_rfl 0
    exact h.trans (max_le (hsrcPt s hs v.length hv) (mul_nonneg (hH.growth_pos s hs).le (hS0 _)))
  have hSω : ∀ s ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ mt →
      |iteratedPartialDeriv v ((Layer.Pres2.neg (Ftilde Pr p R Nprev n)).om.coef l q s) 0| ≤
        R.growth s * (|B.nu κ p.N * l| * S v.length) := by
    intro s hs v hv
    have hsb := (hCs v.length p hpβ hNs R K Nprev hH hA (by omega) s hs l q).2
    have h := duhamelStep_ring_margin_s_for_3_auxCoef
        (Layer.Pres2.neg (Ftilde Pr p R Nprev n)).om l q
        s v.length hsb v le_rfl 0
    refine h.trans (max_le ?_
        (by have := (hH.growth_pos s hs).le; have := hS0 v.length; positivity))
    have h1 := hsrcPt s hs v.length hv
    have hν : B.nu κ p.N * l ≤ |B.nu κ p.N * l| := le_abs_self _
    have hν0 : 0 ≤ B.nu κ p.N * l := by
      have : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
      positivity
    have hgS : 0 ≤ R.growth s * S v.length := mul_nonneg (hH.growth_pos s hs).le (hS0 v.length)
    calc B.nu κ p.N * l * (Cs v.length * Real.log p.N ^ Cs v.length * B.sigma κ * envScale p R n s *
          Layer.lamPow p v.length * p.N ^ (-(3 * p.β / 2)))
        ≤ B.nu κ p.N * l * (R.growth s * S v.length) := mul_le_mul_of_nonneg_left h1 hν0
      _ ≤ |B.nu κ p.N * l| * (R.growth s * S v.length) := mul_le_mul_of_nonneg_right hν hgS
      _ = _ := by ring
  have hσabs : |B.sigma κ| = B.sigma κ := abs_of_nonneg hσ
  have hΘle : L + bbar * |B.sigma κ| + K.P ≤ c' * (L + bbar * B.sigma κ) := by
    rw [hσabs]
    have h2 : 2 * (L + bbar * B.sigma κ) ≤ c' * (L + bbar * B.sigma κ) :=
      mul_le_mul_of_nonneg_right hc'2 hΘ0
    have h3 : 0 ≤ bbar * B.sigma κ := mul_nonneg hbbar hσ
    linarith
  have hΘ1' : 1 ≤ L + bbar * B.sigma κ :=
    le_trans hL1 (le_add_of_nonneg_right (mul_nonneg hbbar hσ))
  have hΘ1 : 1 ≤ c' * (L + bbar * B.sigma κ) := one_le_mul_of_one_le_of_one_le hc'1 hΘ1'
  have haH'0 : ∀ t, 0 ≤ A₀ * max (envScale p R (n + 1) t) 0 := fun t ↦ by positivity
  have haHω0 : ∀ t, 0 ≤ (|B.nu κ p.N * l| + p.N) * (A₀ * max (envScale p R (n + 1) t) 0) :=
    fun t ↦ by positivity
  have hSω0 : ∀ m, 0 ≤ |B.nu κ p.N * l| * S m := fun m ↦ by have := hS0 m; positivity
  have hNP := nodeRows_nextPiece_ring p R K hH hA hBT hABs ht₁' ht₁τ hbbar hB p.N
      (Layer.Pres2.neg (Ftilde Pr p R Nprev n))
    hthH homH l q mt hc'2 hΛ0 hΘle hΘ1 haH'0 haHω0 hHθ hHω hS0 hSω0 hSθ hSω
  rw [hpiece]
  have hG1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hG0 : 0 ≤ p.gauge Cg := zero_le_one.trans hG1
  have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hab.le⟩
  have hg1 : R.growth B.tIn = 1 := by
    change (R.Rhat B.tIn B.tIn (e 0)) 0 = 1
    rw [R.prop.init B.tIn htIn]; simp [e]
  have hCR1 : 1 ≤ K.CR' := by
    have h := hH.propagator B.tIn htIn B.tIn htIn le_rfl
    rw [hg1, mul_one, mul_one, R.prop.init B.tIn htIn, ContinuousLinearMap.norm_id] at h
    exact h
  have hCRabs : |K.CR'| ≤ p.gauge Cg := by rw [abs_of_pos (by linarith)]; exact hG.CR'
  have hγ0' : 0 ≤ p.gammaStar := by
    unfold Layer.LayerParams.gammaStar; exact div_nonneg (by norm_num) hG.psi0_pos.le
  have hνG : B.nu κ p.N * l ≠ 0 → p.N ≤ p.gauge Cg * |B.nu κ p.N * l| := by
    intro hl
    have hl1 : (1 : ℝ) ≤ l := by
      have : l ≠ 0 := by rintro rfl; simp at hl
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    have hA1 := hG.Aflat.1
    have hAG := hG.Aflat.2
    have hκG := hG.kappa.2.2
    have hκ0 := hG.kappa.1
    have hsq : (p.gauge Cg)⁻¹ ≤ Real.sqrt (κ / B.Aflat) := by
      have h1 : ((p.gauge Cg) ^ 2)⁻¹ ≤ κ / B.Aflat := by
        rw [le_div_iff₀ (by linarith)]
        calc (p.gauge Cg ^ 2)⁻¹ * B.Aflat ≤
              (p.gauge Cg ^ 2)⁻¹ * p.gauge Cg := mul_le_mul_of_nonneg_left hAG (by positivity)
          _ = (p.gauge Cg)⁻¹ := by field_simp
          _ ≤ κ := hκG
      calc (p.gauge Cg)⁻¹ = Real.sqrt (((p.gauge Cg) ^ 2)⁻¹) := by rw [Real.sqrt_inv,
          Real.sqrt_sq hG0]
        _ ≤ Real.sqrt (κ / B.Aflat) := Real.sqrt_le_sqrt h1
    have hν : p.N * (p.gauge Cg)⁻¹ ≤ B.nu κ p.N := by
      change p.N * (p.gauge Cg)⁻¹ ≤ p.N * Real.sqrt (κ / B.Aflat)
      exact mul_le_mul_of_nonneg_left hsq hNpos.le
    have hν0 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
    rw [abs_of_nonneg (by positivity)]
    calc p.N = (p.N * (p.gauge Cg)⁻¹) * p.gauge Cg * 1 := by field_simp
      _ ≤ B.nu κ p.N * p.gauge Cg * l := by gcongr
      _ = p.gauge Cg * (B.nu κ p.N * l) := by ring
  have henvS : ∀ t ∈ Icc t₁ B.τ, envScale p R n t * p.N ^ (-(3 * p.β / 2)) ≤
      envScale p R (n + 1) t := by
    intro t ht
    rw [nodeRows_piece_ring_s_pot_0_aux_envSucc p R t hNpos n]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_pos]))
        (henv0 n t ht)
  have hSm : ∀ (m : ℕ) (t : ℝ), R.growth t * S m =
      Cst * Real.log p.N ^ Cst * (envScale p R n t * p.N ^ (-(3 * p.β / 2))) *
      Layer.lamPow p 1 ^ m := by
    intro m t
    have hlm : Layer.lamPow p m = Layer.lamPow p 1 ^ m := by
      unfold Layer.lamPow; rw [← Real.rpow_mul_natCast hNpos.le]; ring_nf
    rw [hSdef]; unfold envScale; simp only; rw [hlm]; ring
  have hfinal : ∀ (j m : ℕ), m ≤ mt → ∀ t ∈ Icc t₁ B.τ,
      (K.Tera * (|K.CR'| * R.growth t * (2 * p.gammaStar) ^ m *
        (S m + |B.nu κ p.N * l|⁻¹ * (|B.nu κ p.N * l| * S m))) +
          (A₀ * max (envScale p R (n + 1) t) 0 + |B.nu κ p.N * l|⁻¹ * ((|B.nu κ p.N * l| + p.N) *
            (A₀ * max (envScale p R (n + 1) t) 0))) * Λ ^ m) *
        Layer.rowG c' j * ((4 * ((mt : ℝ) + 1) + 1) * (c' * (L + bbar * B.sigma κ))) ^ j ≤
      (cnext * Real.log p.N ^ cnext * envScale p R (n + 1) t) *
        (cnext * Real.log p.N ^ cnext * Layer.lamPow p 1) ^ m *
        (Layer.rowG cnext j * (cnext * (L + bbar * B.sigma κ)) ^ j) := by
    intro j m _ t ht
    rw [haHeq t ht, hA₀, hΛ]
    exact Layer.nodeRows_piece_aux_final (Cg := Cg)
        (mtop := mtop) hlog rfl hG1 hG.Tera hCRabs hγ0' hG.gammaStar
      (hH.growth_pos t (hera ht)).le (henv0 (n + 1) t ht) (henvS t ht) (hSm m t) (hS0 m) hlam hνG
      hc'1 hCst1 hCgCg' hCg'0 (by linarith)
        (by rw [hcnext]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hmt' hΘ0
  refine ⟨Layer.nodeRows_mono hNP.1 le_rfl le_rfl fun j _ m hm t ht ↦ hfinal j m hm t ht,
    Layer.nodeRows_mono hNP.2 le_rfl le_rfl fun j _ m hm t ht ↦ ?_⟩
  exact mul_le_mul_of_nonneg_left (hfinal j m hm t ht) (abs_nonneg _)

/-- Node time rows of every piece `n'` with constant `c (log N) ^ c envScale n'`. -/
theorem nodeRows_piece_ring_s_pot_0_aux_all (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∀ n : ℕ, 1 ≤ n → ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      n ≤ p.M → ∀ n', 1 ≤ n' → n' ≤ n → ∀ (l : ℕ) (q : Fin 2) (mt : ℕ), mt ≤
        2 * p.M + 3 + (p.M - n') * (2 * p.M + 2) →
        Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').th.g l q) (i + 1) mt
            (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R n' t) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
          Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').om.g l q) (i + 1) mt
            (fun j m t ↦ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * envScale p R n' t) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
                (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j))) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨c, hc, N, h⟩ := nodeRows_piece_ring_s_pot_0_aux_base g Pr β Cg hCg
    refine ⟨c, hc, N, ?_⟩
    intro p hpβ hpN κ B R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB _ n' hn1 hn' l q mt _
    have hn'1 : n' = 1 := le_antisymm hn' hn1
    subst hn'1
    exact h p hpβ hpN R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB l q mt
  | succ n hn ih =>
    obtain ⟨cn, hcn2, Nn, hIH⟩ := ih
    exact nodeRows_piece_ring_s_pot_0_aux_step g Pr β Cg hCg n hn cn hcn2 Nn hIH

end Layer
end Ring
end EulerBlowup
