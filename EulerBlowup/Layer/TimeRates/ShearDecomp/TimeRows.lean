/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.TimeRates.Shear.StructuredShear
import EulerBlowup.Layer.Stage.NodeVorticity.Gradient
import EulerBlowup.Layer.TimeRates.MovingNode
import EulerBlowup.Layer.TimeRates.NodePieces
import EulerBlowup.Layer.TimeRates.NonlocalShear

public import EulerBlowup.Layer.TimeRates.ShearDecomp.NodeRows

/-!
# Time rows of the shear decomposition

At the node, `∇v_layer(0) + (Ω - δ) shear(ξ)` equals the sum over pieces and harmonics `l ≥ 1` of
the local velocity gradient minus the plane wave shear, plus the velocity law of the remainder and
the corrector term (`timeRows_shearDecomp_ring_s_asm_4_aux_dec`). With time rows of the shear
correction `δ` and of the corrector velocity gradient, this gives the time rows of the shear
decomposition on the ring (`timeRows_shearDecomp_ring_s_asm_4_aux_main`). We also define the
structured shear rows `StructuredShearTimeRowsRing` of a ring layer and show that the frequency `ξ`
does not vanish and the vorticity amplitude `Ω` is smooth on the stage.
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

/-- The first piece has one harmonic: its slot `(1, 0)` value at the node times `cos ϑ_0` is `-Ω`,
and every other harmonic and slot vanishes. -/
private theorem timeRows_shearDecomp_ring_s_asm_5_aux_C5a (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) :
    ∀ s ∈ Icc B.tIn B.τ,
      (piece Pr p R Nprev 1).om.L = 1 ∧
      (piece Pr p R Nprev 1).om.g 1 0 s 0 * Real.cos (Analysis.slotPhase 0) =
        -R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s ∧
      ∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) → (piece Pr p R Nprev 1).om.g l q s =
        fun _ ↦ 0 := by
  intro s _
  have hp : piece Pr p R Nprev 1 = mainPiece Pr p R Nprev := by rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hp]
    simp [mainPiece, Layer.Pres2.smulTime, Analysis.Pres.smulFun, Layer.solOp,
        BoussinesqBlowup.Layer.seedMode, Analysis.Pres.zero]
  · rw [piece_one_om_coef]
    have hb : R.backLabel s B.tIn 0 = 0 := by simp [NodeRecipeKin.backLabel]
    have hf : Pr.f (0 : R2) = 1 := Pr.hf.eq_one _ (by simp)
    have hc : (BoussinesqBlowup.Layer.seedMode Pr p).th.coef 1 0 B.tIn 0 = -p.thetaSeed := by
      simp [BoussinesqBlowup.Layer.seedMode, Analysis.Pres.coef, hf]
    rw [hb, hc]
    simp only [Analysis.slotPhase, Fin.val_zero, Nat.cast_zero, zero_mul, Real.cos_zero,
        mul_one, Nat.cast_one]
    unfold NodeRecipeKin.Omega NodeRecipeKin.whatD
    ring
  · intro l q hlq
    funext x
    rw [piece_one_om_coef]
    have hc : (BoussinesqBlowup.Layer.seedMode Pr p).th.coef l q B.tIn
        (R.backLabel s B.tIn x) = 0 := by
      dsimp only [BoussinesqBlowup.Layer.seedMode, Analysis.Pres.coef]
      split_ifs with h1 h2
      · exact absurd (Prod.ext h2.1 h2.2) hlq
      · rfl
      · rfl
    rw [hc, mul_zero]

/-- For a piece `j ≥ 1`, each vorticity packet is smooth, supported in the closed ball of radius
`R₀ / 2`, and equal to the envelope times the cosine of its phase. -/
private theorem timeRows_shearDecomp_ring_s_asm_5_aux_pkt (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) (j : ℕ) (hj : 1 ≤ j) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ)
    (l : ℕ) (q : Fin 2) :
    ContDiff ℝ ∞ (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
      ((piece Pr p R Nprev j).om.g l q t)) ∧
      tsupport (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
        ((piece Pr p R Nprev j).om.g l q t)) ⊆
        Metric.closedBall (0 : R2) (g.R₀ / 2) ∧
      (fun x ↦ (piece Pr p R Nprev j).om.g l q t x * Real.cos (Layer.Pres2.phase R.X p.N l q t x)) =
        Layer.packet p.N l (R.X t) (Analysis.slotPhase q) ((piece Pr p R Nprev j).om.g l q t) := by
  have hph := hH.phase t ht
  have hXs : ContDiff ℝ ∞ (R.X t) := contDiff_of_phaseHypRing _ _ _ _ _ hph.hx
  have hℓ : p.gammaStar * p.ell ≤ g.R₀ / 2 :=
    hph.ℓ'_le.trans (by unfold ell0Ring; exact (min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hsup, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  obtain ⟨-, ⟨hs, -⟩, -, -⟩ := piece_smooth_ring Pr p.β Cg p rfl R K Nprev hH j hj t ht l q
  have hzero : ∀ y, y ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
      (piece Pr p R Nprev j).om.g l q t y = 0 :=
    fun y hy ↦ image_eq_zero_of_notMem_tsupport fun hh ↦ hy (hseed ((hsup j hj l q).2.1 hh))
  refine ⟨?_, ?_, ?_⟩
  · unfold Layer.packet Layer.phaseΦ Layer.phiL
    exact hs.mul (Real.contDiff_cos.comp
        ((contDiff_const.mul (contDiff_const.mul hXs)).add contDiff_const))
  · have hz : ∀ y, y ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
        Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
          ((piece Pr p R Nprev j).om.g l q t) y = 0 := by
      intro y hy; unfold Layer.packet; rw [hzero y hy, zero_mul]
    have hsub :
        tsupport (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
          ((piece Pr p R Nprev j).om.g l q t)) ⊆
        Metric.closedBall (0 : R2) (p.gammaStar * p.ell) :=
      closure_minimal (fun y (hy : _ ≠ 0) ↦ by_contra fun hn ↦
        hy (hz y fun hb ↦ hn (Metric.ball_subset_closedBall hb))) Metric.isClosed_closedBall
    exact hsub.trans (Metric.closedBall_subset_closedBall hℓ)
  · funext x
    simp only [Layer.packet, Layer.phaseΦ, Layer.phiL, Layer.Pres2.phase]
    ring_nf

/-- The layer velocity is the velocity law applied to the packets of the pieces plus the corrector
velocity times `corrCoeffN`. Each term is differentiable at the node, so the velocity gradient at
the node splits the same way. -/
theorem timeRows_shearDecomp_ring_s_asm_5_aux_C5b (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B)
    (K : Layer.S4Const) (Nprev Cg : ℝ) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀)
    (hH : RecipeHyp p R K Nprev Cg) :
    ∀ s ∈ Icc B.tIn B.τ,
      (vLayer Kop Pr p R Nprev χ₀ s = fun x ↦
        (∑ n ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1),
          ∑ q : Fin 2,
          KN Kop (B.xc s) (Layer.packet p.N l (R.X s) (Analysis.slotPhase q)
            ((piece Pr p R Nprev (n + 1)).om.g l q s)) x) +
        corrCoeffN Pr p R Nprev s • corrVelR Kop B χ₀ s x) ∧
      (∀ n ∈ Finset.range p.M, ∀ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1),
        ∀ q : Fin 2,
        DifferentiableAt ℝ
          (KN Kop (B.xc s) (Layer.packet p.N l (R.X s) (Analysis.slotPhase q)
            ((piece Pr p R Nprev (n + 1)).om.g l q s))) 0) ∧
      DifferentiableAt ℝ (corrVelR Kop B χ₀ s) 0 ∧
      fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0 =
        (∑ n ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1),
          ∑ q : Fin 2,
          fderiv ℝ (KN Kop (B.xc s)
            (Layer.packet p.N l (R.X s) (Analysis.slotPhase q)
              ((piece Pr p R Nprev (n + 1)).om.g l q s))) 0) +
        corrCoeffN Pr p R Nprev s • fderiv ℝ (corrVelR Kop B χ₀ s) 0 := by
  intro s hs
  have hB := hH.wf
  have hxc : g.NodeOK (B.xc s) := hB.node_ok s hs
  have hadm : ∀ n ∈ Finset.range p.M, ∀ (l : ℕ) (q : Fin 2),
      Ring3D.AdmSrc g.r₀ (fun y ↦ Layer.packet p.N l (R.X s) (Analysis.slotPhase q)
        ((piece Pr p R Nprev (n + 1)).om.g l q s) (y - B.xc s)) := by
    intro n _ l q
    obtain ⟨h1, h2, -⟩ := timeRows_shearDecomp_ring_s_asm_5_aux_pkt g Pr p R K Nprev Cg hH (n + 1)
        (by omega) s hs l q
    exact admSrc_comp_sub_node g (B.xc s) hxc h1 h2
  have hadmχ : Ring3D.AdmSrc g.r₀ (fun y ↦ χ₀ (y - B.xc s)) :=
    admSrc_comp_sub_node g (B.xc s) hxc hχ.smooth
      (hχ.supp.trans Metric.ball_subset_closedBall)
  have hsrc : (fun y ↦ omegaLayerR Pr p R Nprev χ₀ s (y - B.xc s)) =
      (∑ n ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1),
        ∑ q : Fin 2,
        fun y ↦ Layer.packet p.N l (R.X s) (Analysis.slotPhase q)
          ((piece Pr p R Nprev (n + 1)).om.g l q s)
          (y - B.xc s)) +
      corrCoeffN Pr p R Nprev s • fun y ↦ χ₀ (y - B.xc s) := by
    funext y
    simp only [omegaLayerR, omegaCorrected, corrCoeffN, omegaPiecesR, omUpTo,
        Layer.Pres2.realOm, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← (timeRows_shearDecomp_ring_s_asm_5_aux_pkt g Pr p R K Nprev Cg hH
        (n + 1) (by omega) s hs l q).2.2]
  have hinner : ∀ n ∈ Finset.range p.M, ∀ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1),
      Kop (∑ q : Fin 2, fun y ↦ Layer.packet p.N l (R.X s) (Analysis.slotPhase q)
          ((piece Pr p R Nprev (n + 1)).om.g l q s) (y - B.xc s)) =
        ∑ q : Fin 2, Kop (fun y ↦ Layer.packet p.N l (R.X s) (Analysis.slotPhase q)
          ((piece Pr p R Nprev (n + 1)).om.g l q s) (y - B.xc s)) ∧
      Ring3D.AdmSrc g.r₀ (∑ q : Fin 2, fun y ↦ Layer.packet p.N l (R.X s) (Analysis.slotPhase q)
          ((piece Pr p R Nprev (n + 1)).om.g l q s) (y - B.xc s)) :=
    fun n hn l _ ↦ velocity_law_finset_sum hK _ _ (fun q _ ↦ hadm n hn l q)
  have hmid : ∀ n ∈ Finset.range p.M,
      Kop (∑ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1), ∑ q : Fin 2,
          fun y ↦ Layer.packet p.N l (R.X s) (Analysis.slotPhase q)
            ((piece Pr p R Nprev (n + 1)).om.g l q s) (y - B.xc s)) =
        ∑ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1), Kop (∑ q : Fin 2,
          fun y ↦ Layer.packet p.N l (R.X s) (Analysis.slotPhase q)
            ((piece Pr p R Nprev (n + 1)).om.g l q s) (y - B.xc s)) ∧
      Ring3D.AdmSrc g.r₀ (∑ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1), ∑ q : Fin 2,
          fun y ↦ Layer.packet p.N l (R.X s) (Analysis.slotPhase q)
            ((piece Pr p R Nprev (n + 1)).om.g l q s) (y - B.xc s)) :=
    fun n hn ↦ velocity_law_finset_sum hK _ _ (fun l hl ↦ (hinner n hn l hl).2)
  obtain ⟨hout, hadmS⟩ := velocity_law_finset_sum hK (Finset.range p.M) _
      (fun n hn ↦ (hmid n hn).2)
  have hlin := hK.linear _ _ 1 (corrCoeffN Pr p R Nprev s) hadmS hadmχ
  simp only [one_smul] at hlin
  have hfun : vLayer Kop Pr p R Nprev χ₀ s = fun x ↦
      (∑ n ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1),
        ∑ q : Fin 2,
        KN Kop (B.xc s) (Layer.packet p.N l (R.X s) (Analysis.slotPhase q)
          ((piece Pr p R Nprev (n + 1)).om.g l q s)) x) +
      corrCoeffN Pr p R Nprev s • corrVelR Kop B χ₀ s x := by
    funext x
    unfold vLayer velFormRing corrVelR KN
    rw [hsrc, hlin]
    simp only [Pi.add_apply, Pi.smul_apply]
    congr 1
    rw [hout, Finset.sum_apply]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [(hmid n hn).1, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [(hinner n hn l hl).1, Finset.sum_apply]
  have hhalf : B.xc s ∈ Ring3D.halfPlane g.r₀ := by
    change -g.r₀ < B.xc s 1
    have h1 : |B.xc s 1| ≤ ‖B.xc s‖ := by have := PiLp.norm_apply_le (B.xc s) 1; simpa using this
    have h2 : ‖B.xc s‖ ≤ g.R₀ / 2 := hxc
    have := g.R₀_le; have := g.r₀_pos; have := (abs_le.mp h1).1
    linarith
  have hdiffK : ∀ f : R2 → ℝ, Ring3D.AdmSrc g.r₀ (fun y ↦ f (y - B.xc s)) →
      DifferentiableAt ℝ (KN Kop (B.xc s) f) 0 := by
    intro f hf
    have hcd := hK.smooth _ hf
    have hopen : IsOpen (Ring3D.halfPlane g.r₀) := by
      have : Ring3D.halfPlane g.r₀ = (fun x : R2 ↦ x 1) ⁻¹' Set.Ioi (-g.r₀) := by rfl
      rw [this]
      exact isOpen_Ioi.preimage (by fun_prop)
    have hat : DifferentiableAt ℝ (Kop fun y ↦ f (y - B.xc s)) (B.xc s + 0) := by
      rw [add_zero]
      exact (hcd.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hhalf)
    unfold KN
    exact hat.comp 0 ((differentiableAt_const _).add differentiableAt_id)
  have hdpk : ∀ n ∈ Finset.range p.M, ∀ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1),
      ∀ q : Fin 2,
      DifferentiableAt ℝ
        (KN Kop (B.xc s) (Layer.packet p.N l (R.X s) (Analysis.slotPhase q)
          ((piece Pr p R Nprev (n + 1)).om.g l q s))) 0 :=
    fun n hn l _ q ↦ hdiffK _ (hadm n hn l q)
  have hdχ : DifferentiableAt ℝ (corrVelR Kop B χ₀ s) 0 := by
    unfold corrVelR velFormRing; exact hdiffK _ hadmχ
  refine ⟨hfun, hdpk, hdχ, ?_⟩
  rw [hfun]
  have h1 : HasFDerivAt (fun x ↦ ∑ n ∈ Finset.range p.M,
      ∑ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1), ∑ q : Fin 2,
        KN Kop (B.xc s) (Layer.packet p.N l (R.X s) (Analysis.slotPhase q)
          ((piece Pr p R Nprev (n + 1)).om.g l q s)) x)
      (∑ n ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1),
        ∑ q : Fin 2,
        fderiv ℝ (KN Kop (B.xc s)
          (Layer.packet p.N l (R.X s) (Analysis.slotPhase q)
            ((piece Pr p R Nprev (n + 1)).om.g l q s))) 0) 0 :=
    HasFDerivAt.fun_sum fun n hn ↦ HasFDerivAt.fun_sum fun l hl ↦ HasFDerivAt.fun_sum fun q _ ↦
      (hdpk n hn l hl q).hasFDerivAt
  have h2 : HasFDerivAt (fun x ↦ corrCoeffN Pr p R Nprev s • corrVelR Kop B χ₀ s x)
      (corrCoeffN Pr p R Nprev s • fderiv ℝ (corrVelR Kop B χ₀ s) 0) 0 :=
    hdχ.hasFDerivAt.fun_const_smul _
  exact (h1.add h2).fderiv

/-- Time rows of the shear correction `δ`, the sum over pieces `n ≥ 2` and harmonics `l ≥ 1` of the
node value times `cos ϑ_q`. From time rows of those node values with the factor `N ^ (-2β)`, the sum
is smooth with `j'`-th derivative at most
`Cd j' (L + bbar σ) ^ j' N ^ (-(7/4) β) ν growth(t) θ_seed`. -/
private theorem timeRows_shearDecomp_ring_s_lit3_1_aux_deltaRows' (g : RingGeom)
    (Pr : Layer.Profiles)
    (β Cg : ℝ) (c : ℝ)
    (hc : 1 ≤ c) :
    ∃ Cd : ℕ → ℝ, (∀ n, 0 ≤ Cd n) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      (∀ (n : ℕ), 2 ≤ n → n ≤ p.M → ∀ (l : ℕ) (q : Fin 2), ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦ (piece Pr p R Nprev n).om.g l q s 0) (Icc t₁ B.τ) t| ≤
          B.nu κ p.N * l * (Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
            (envScale p R (n - 1) t * p.N ^ (-(2 * p.β))))) →
      (∀ (n : ℕ), 2 ≤ n → n ≤ p.M → ∀ (l : ℕ) (q : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ (piece Pr p R Nprev n).om.g l q s 0) (Icc t₁ B.τ)) →
      ContDiffOn ℝ ∞ (fun s ↦ ∑ j ∈ Finset.range (p.M - 1),
          ∑ lq ∈ Finset.range ((piece Pr p R Nprev (j + 1 + 1)).om.L +
            1) ×ˢ (Finset.univ : Finset (Fin 2)),
            (if 1 ≤
              lq.1 then
              (piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 s 0 *
               Real.cos (Analysis.slotPhase lq.2) else 0)) (Icc t₁ B.τ) ∧
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦ ∑ j ∈ Finset.range (p.M - 1),
          ∑ lq ∈ Finset.range ((piece Pr p R Nprev (j + 1 + 1)).om.L +
            1) ×ˢ (Finset.univ : Finset (Fin 2)),
            (if 1 ≤
              lq.1 then
              (piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 s 0 *
               Real.cos (Analysis.slotPhase lq.2) else 0)) (Icc t₁ B.τ) t| ≤
          Cd j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, 0, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Kβ : ℝ := (Mβ + 1) * ((2 : ℝ) ^ Mβ + 1) * 2 * 2 with hKβ
  obtain ⟨Na, hNa⟩ := Layer.polylog_absorb (Kβ / 2 * 2 ^ Mβ) c (β / 4) (by positivity)
  refine ⟨fun n ↦ Layer.rowG c n, fun n ↦ by unfold Layer.rowG; positivity, max Na (Real.exp 1), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L _ hPL t₁ bbar ht₁ ht₁τ hamp hNJ hsl
  have hG := hH.gauge
  have hNa' : Na ≤ p.N := (le_max_left _ _).trans hpN
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hNp1 : 0 < Nprev⁻¹ := inv_pos.2 (lt_of_lt_of_le one_pos hG.Nprev.1)
  have htIn : B.tIn ≤ t₁ := by linarith
  have hsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  have hU : UniqueDiffOn ℝ (Icc t₁ B.τ) := uniqueDiffOn_Icc ht₁τ
  have hnu : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hL0 : 0 ≤ L := by linarith [K.P_one, hPL]
  have hbbar : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have habs : Kβ / 2 * 2 ^ Mβ * Real.log p.N ^ c ≤ p.N ^ (p.β / 4) := by
    rw [hpβ]; exact hNa p.N hNa'
  set sj : ℕ → Finset (ℕ × Fin 2) := fun j ↦
    Finset.range ((piece Pr p R Nprev (j + 2)).om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)) with hsj
  set F : ℕ → ℕ × Fin 2 → ℝ → ℝ := fun j lq s ↦
    if 1 ≤
      lq.1 then
      (piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 s 0 *
       Real.cos (Analysis.slotPhase lq.2) else 0 with hF
  have hδ : (fun s ↦ ∑ j ∈ Finset.range (p.M - 1),
          ∑ lq ∈ Finset.range ((piece Pr p R Nprev (j + 1 + 1)).om.L +
            1) ×ˢ (Finset.univ : Finset (Fin 2)),
            (if 1 ≤
              lq.1 then
              (piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 s 0 *
               Real.cos (Analysis.slotPhase lq.2) else 0)) =
      fun s ↦ ∑ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj j, F j lq s := by rfl
  have hslice : ∀ j ∈ Finset.range (p.M - 1), ∀ (lq : ℕ × Fin 2),
      ContDiffOn ℝ ∞ (fun s ↦ (piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 s 0) (Icc t₁ B.τ) := by
    intro j hj lq
    have hj2 : j + 2 ≤ p.M := by have := Finset.mem_range.1 hj; omega
    exact hsl (j + 2) (by omega) hj2 lq.1 lq.2
  have hFs : ∀ j ∈ Finset.range (p.M - 1), ∀ (lq : ℕ × Fin 2),
      ContDiffOn ℝ ∞ (F j lq) (Icc t₁ B.τ) := by
    intro j hj lq
    by_cases h1 : 1 ≤ lq.1
    · simp only [hF, ite_eq_left h1]; exact (hslice j hj lq).mul contDiffOn_const
    · simp only [hF, ite_eq_right h1]; exact contDiffOn_const
  have hinner : ∀ j ∈ Finset.range (p.M - 1),
      ContDiffOn ℝ ∞ (fun s ↦ ∑ lq ∈ sj j, F j lq s) (Icc t₁ B.τ) :=
    fun j hj ↦ ContDiffOn.sum fun lq _ ↦ hFs j hj lq
  refine ⟨by rw [hδ]; exact ContDiffOn.sum fun j hj ↦ hinner j hj, fun j' hj' t ht ↦ ?_⟩
  set GT : ℝ := R.growth t * p.thetaSeed with hGT
  have hGT0 : 0 ≤ GT := mul_nonneg (hA t (hsub ht)).1 (Real.rpow_pos_of_pos hNpos _).le
  set Tn : ℝ := B.nu κ p.N * 2 ^ Mβ *
      (Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
    (GT * p.N ^ (-(2 * p.β)))) with hTn
  have hrow0 : 0 ≤ Layer.rowG c j' := by unfold Layer.rowG; positivity
  have hTn0 : 0 ≤ Tn := by positivity
  have hterm : ∀ j ∈ Finset.range (p.M - 1), ∀ lq ∈ sj j,
      |iteratedDerivWithin j' (F j lq) (Icc t₁ B.τ) t| ≤ Tn := by
    intro j hj lq hlq
    have hj2 : j + 2 ≤ p.M := by have := Finset.mem_range.1 hj; omega
    have hpos : 1 ≤ j + 2 := by omega
    obtain ⟨-, hLb, -⟩ := piece_bands_ring Pr p R Nprev (j + 2) hpos
    have hl : lq.1 ≤ 2 ^ Mβ := by
      have h1 : lq.1 < (piece Pr p R Nprev (j + 2)).om.L + 1 := by grind
      have h2 : (piece Pr p R Nprev (j + 2)).om.L ≤ 2 ^ Mβ :=
        hLb.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    by_cases h1 : 1 ≤ lq.1
    swap
    · have : F j lq = fun _ ↦ 0 := by funext s; simp only [hF, ite_eq_right h1]
      rw [this, iteratedDerivWithin_const]
      simp only [ite_self, abs_zero]
      exact hTn0
    have hFj : F j lq = fun s ↦
        Real.cos (Analysis.slotPhase lq.2) * (piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 s 0 := by
      grind
    rw [hFj, iteratedDerivWithin_const_mul ht hU _
        (((hslice j hj lq) t ht).of_le (by exact_mod_cast le_top)), abs_mul]
    have hb := hNJ (j + 2) (by omega) hj2 lq.1 lq.2 j' hj' t ht
    have hes0 : 0 ≤ envScale p R (j + 2 - 1) t := by
      unfold envScale; rw [← hGT]; exact mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)
    have hes : envScale p R (j + 2 - 1) t * p.N ^ (-(2 * p.β)) ≤ GT * p.N ^ (-(2 * p.β)) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _)
      unfold envScale; rw [← hGT]
      refine mul_le_of_le_one_right hGT0 ?_
      refine Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_
      have hj1 : (0 : ℝ) ≤ (((j + 2 - 1 : ℕ) : ℝ) - 1) := by norm_num
      nlinarith only [hj1, p.β_pos]
    have hl' : (lq.1 : ℝ) ≤ 2 ^ Mβ := by exact_mod_cast hl
    have hR0 : 0 ≤ Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' := by positivity
    have hX0 : 0 ≤ envScale p R (j + 2 - 1) t * p.N ^ (-(2 * p.β)) :=
      mul_nonneg hes0 (Real.rpow_nonneg hNpos.le _)
    calc |Real.cos (Analysis.slotPhase lq.2)| * |iteratedDerivWithin j' (fun s ↦
          (piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 s 0) (Icc t₁ B.τ) t|
        ≤ 1 * (B.nu κ p.N * lq.1 *
          (Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
            (envScale p R (j + 2 - 1) t * p.N ^ (-(2 * p.β))))) :=
          mul_le_mul (Real.abs_cos_le_one _) hb (abs_nonneg _) zero_le_one
      _ = B.nu κ p.N * lq.1 * (Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
            (envScale p R (j + 2 - 1) t * p.N ^ (-(2 * p.β)))) := one_mul _
      _ ≤ B.nu κ p.N * 2 ^ Mβ * (Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
          (GT * p.N ^ (-(2 * p.β)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl' hnu) (mul_le_mul_of_nonneg_left hes hR0)
            (mul_nonneg hR0 hX0)
            (mul_nonneg hnu (by positivity))
      _ = Tn := by rw [hTn]
  have hcard : ∀ j ∈ Finset.range (p.M - 1), ((sj j).card : ℝ) ≤ (2 ^ Mβ + 1) * 2 := by
    intro j hj
    have hj2 : j + 2 ≤ p.M := by have := Finset.mem_range.1 hj; omega
    obtain ⟨-, hLb, -⟩ := piece_bands_ring Pr p R Nprev (j + 2) (by omega)
    simp only [hsj]
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
    have : (piece Pr p R Nprev (j + 2)).om.L + 1 ≤ 2 ^ Mβ + 1 := by
      have := hLb.trans (Nat.pow_le_pow_right (by norm_num) (by omega : j + 2 ≤ Mβ)); omega
    exact_mod_cast Nat.mul_le_mul_right 2 this
  have hcount : ((Finset.range (p.M - 1)).card : ℝ) ≤ Mβ + 1 := by
    rw [Finset.card_range]
    have : p.M - 1 ≤ Mβ + 1 := by omega
    exact_mod_cast this
  have hsum2 : ∀ {f : ℕ → ℕ × Fin 2 → ℝ} {T : ℝ}, 0 ≤ T →
      (∀ j ∈ Finset.range (p.M - 1), ∀ lq ∈ sj j, f j lq ≤ T) →
      ∑ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj j, f j lq ≤ Kβ / 2 * T := by
    intro f T hT hf
    have hper : ∀ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj j, f j lq ≤ ((2 : ℝ) ^ Mβ + 1) * 2 * T := by
      intro j hj
      calc ∑ lq ∈ sj j, f j lq ≤ ∑ _ ∈ sj j, T := Finset.sum_le_sum (hf j hj)
        _ = (sj j).card * T := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ Mβ + 1) * 2 * T := mul_le_mul_of_nonneg_right (hcard j hj) hT
    calc ∑ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj j, f j lq
        ≤ ∑ j ∈ Finset.range (p.M - 1), ((2 : ℝ) ^ Mβ + 1) * 2 * T := Finset.sum_le_sum hper
      _ = (Finset.range (p.M - 1)).card * (((2 : ℝ) ^ Mβ + 1) * 2 * T) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Mβ + 1) * (((2 : ℝ) ^ Mβ + 1) * 2 * T) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = Kβ / 2 * T := by rw [hKβ]; ring
  have hd1 : iteratedDerivWithin j' (fun s ↦ ∑ j ∈ Finset.range (p.M - 1),
          ∑ lq ∈ Finset.range ((piece Pr p R Nprev (j + 1 + 1)).om.L +
            1) ×ˢ (Finset.univ : Finset (Fin 2)),
            (if 1 ≤
              lq.1 then
              (piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 s 0 *
               Real.cos (Analysis.slotPhase lq.2) else 0))
        (Icc t₁ B.τ) t =
      ∑ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj j,
        iteratedDerivWithin j' (F j lq) (Icc t₁ B.τ) t := by
    rw [hδ, iteratedDerivWithin_fun_sum ht hU
      (fun j hj ↦ ((hinner j hj) t ht).of_le (by exact_mod_cast le_top))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact iteratedDerivWithin_fun_sum ht hU (fun lq _ ↦
        ((hFs j hj lq) t ht).of_le (by exact_mod_cast le_top))
  rw [hd1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
      (((Finset.sum_le_sum fun j hj ↦ Finset.abs_sum_le_sum_abs _ _)).trans ?_)
  refine (hsum2 hTn0 hterm).trans ?_
  have hpow2 : p.N ^ (p.β / 4) * p.N ^ (-(2 * p.β)) = p.N ^ (-(7 / 4 * p.β)) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  have hX0 : 0 ≤ Layer.rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(2 * p.β)) *
      (B.nu κ p.N * GT) := by positivity
  calc Kβ / 2 * Tn = (Kβ / 2 * 2 ^ Mβ * Real.log p.N ^ c) *
        (Layer.rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^
          (-(2 * p.β)) * (B.nu κ p.N * GT)) := by
          rw [hTn]; ring
    _ ≤ p.N ^ (p.β / 4) * (Layer.rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^
        (-(2 * p.β)) * (B.nu κ p.N * GT)) :=
        mul_le_mul_of_nonneg_right habs hX0
    _ = Layer.rowG c j' * (L + bbar * B.sigma κ) ^ j' * (p.N ^ (p.β / 4) * p.N ^ (-(2 * p.β))) *
        (B.nu κ p.N * GT) := by ring
    _ = _ := by rw [hpow2]

/-- Time rows of the corrector velocity gradient at the node. Given time rows for `∇(KN h)(0)` along
any smooth admissible node path and any smooth family `h` supported in a small ball, `∇v_corr(0)` is
smooth on `[t₁, τ]` with `j'`-th derivative at most `Cχ j' L ^ j'`. -/
private theorem timeRows_shearDecomp_ring_s_lit3_1_aux_corrVel (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀)
    (hKN : ∀ nt : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ s ∈ Icc a b, g.NodeOK (xc s)) →
      ContDiffOn ℝ ∞ xc (Icc a b) →
      ∀ (h : ℝ → R2 → ℝ) (ℓ' : ℝ), 0 < ℓ' → ℓ' ≤ g.R₀ / 2 →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ h z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ s ∈ Icc a b, tsupport (h s) ⊆ Metric.ball (0 : R2) ℓ') →
      ∀ (A Θ Λ Ξc : ℝ), 0 ≤ A → 0 ≤ Θ → 1 ≤ Λ → 0 ≤ Ξc →
      (∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + 2 → ∀ s ∈ Icc a b, ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun σ ↦ h σ x) (Icc a b) s) y| ≤
          A * Θ ^ n * Λ ^ w.length) →
      (∀ n, 1 ≤ n → n ≤ nt → ∀ s ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) s‖ ≤ Ξc * Θ ^ n) →
      ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (fun x ↦ KN Kop (xc s) (h s) x) 0) (Icc a b) ∧
      ∀ n ≤ nt, ∀ s ∈ Icc a b,
      ‖iteratedDerivWithin n (fun σ ↦ fderiv ℝ (fun x ↦ KN Kop (xc σ) (h σ) x) 0) (Icc a b) s‖ ≤
      C * A * Λ * ((1 + Ξc * Λ) ^ 2 * Θ) ^ n) :
    ∃ Cχ : ℕ → ℝ, (∀ n, 0 ≤ Cχ n) ∧
          ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev Cg : ℝ), RecipeHyp p R K Nprev Cg →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ : ℝ), B.tIn ≤ t₁ → t₁ < B.τ →
        ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (corrVelR Kop B χ₀ s) 0) (Icc t₁ B.τ) ∧
        ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (corrVelR Kop B χ₀ s) 0) (Icc t₁ B.τ) t‖ ≤
            Cχ j' * L ^ j' := by
  classical
  choose Ck hCk0 hCk using hKN
  have hχc : HasCompactSupport χ₀ :=
    (isCompact_closedBall (0 : R2) (g.R₀ / 2)).of_isClosed_subset (isClosed_tsupport _)
      (hχ.supp.trans Metric.ball_subset_closedBall)
  have htop : ∀ k, Analysis.cnorm k χ₀ ≠ ⊤ := fun k ↦
    (Analysis.cnorm_lt_top (hχ.smooth.of_le (by exact_mod_cast le_top)) hχc).ne
  set Aχ : ℕ → ℝ := fun n ↦ Analysis.cn (n + 2) χ₀
  have hA0 : ∀ n, 0 ≤ Aχ n := fun n ↦ Analysis.cn_nonneg _ _
  refine ⟨fun n ↦ Ck n * Aχ n * 4 ^ n, fun n ↦ by have := hCk0 n; have := hA0 n; positivity, ?_⟩
  intro p κ B R K Nprev Cg hH i L hBg hPL t₁ ht₁ ht₁τ
  have hwf := hH.wf
  have hsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc ht₁ le_rfl
  have hL1 : 1 ≤ L := K.P_one.trans hPL
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hxcN : ∀ s ∈ Icc t₁ B.τ, g.NodeOK (B.xc s) := fun s hs ↦ hwf.node_ok s (hsub hs)
  obtain ⟨hxcS, hxcEq, -⟩ := Layer.funTimeRows_restrict ht₁τ ht₁ le_rfl B.xc hBg.smoothXc
  have hxcR : ∀ nt, nt ≤ i + 1 → ∀ n, 1 ≤ n → n ≤ nt → ∀ s ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin n B.xc (Icc t₁ B.τ) s‖ ≤ 1 * L ^ n := by
    intro nt hnt n hn1 hn s hs
    rw [hxcEq n s hs, one_mul]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := hBg.dtXc m (by omega) s (hsub hs)
    calc ‖iteratedDerivWithin (m + 1) B.xc (Icc B.tIn B.τ) s‖ ≤ K.P * L ^ m := h
      _ ≤ L * L ^ m := mul_le_mul_of_nonneg_right hPL (pow_nonneg hL0 _)
      _ = L ^ (m + 1) := by ring
  have hhS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ χ₀ z.2) (Icc t₁ B.τ ×ˢ univ) :=
    (hχ.smooth.comp contDiff_snd).contDiffOn
  have hrows : ∀ nt, ∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + 2 →
      ∀ s ∈ Icc t₁ B.τ, ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun _ : ℝ ↦ χ₀ x) (Icc t₁ B.τ) s) y| ≤
        Aχ nt * L ^ n * (1 : ℝ) ^ w.length := by
    intro nt n hn w hw s _ y
    rw [one_pow, mul_one]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp only [iteratedDerivWithin_zero, pow_zero, mul_one]
      have h1 : |iteratedPartialDeriv w χ₀ y| ≤ Analysis.cn (nt + 2) χ₀ :=
        Analysis.abs_iterPartial_le_cn (htop _) w (by omega) y
      exact h1
    · have hz : (fun x ↦ iteratedDerivWithin n (fun _ : ℝ ↦ χ₀ x) (Icc t₁ B.τ) s) =
          fun x ↦ 0 * χ₀ x := by
        funext x
        rw [iteratedDerivWithin_const]
        simp [Nat.pos_iff_ne_zero.mp hpos]
      rw [hz, Analysis.iterPartial_const_mul 0 χ₀ w]
      simp only [zero_mul, abs_zero]
      exact mul_nonneg (hA0 nt) (pow_nonneg hL0 _)
  have hcv : ∀ s, corrVelR Kop B χ₀ s = fun x ↦ KN Kop (B.xc s) (fun y ↦ χ₀ y) x := fun s ↦ rfl
  have hcore : ∀ nt, nt ≤ i + 1 →
      ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (fun x ↦ KN Kop (B.xc s) (fun y ↦ χ₀ y) x) 0) (Icc t₁ B.τ) ∧
      ∀ n ≤ nt, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin n (fun σ ↦ fderiv ℝ (fun x ↦ KN Kop (B.xc σ) (fun y ↦ χ₀ y) x) 0)
          (Icc t₁ B.τ) s‖ ≤
          Ck nt * Aχ nt * 1 * ((1 + 1 * 1) ^ 2 * L) ^ n := by
    intro nt hnt
    exact hCk nt ht₁τ B.xc hxcN hxcS (fun _ y ↦ χ₀ y) (g.R₀ / 2) (by linarith [g.R₀_pos]) le_rfl hhS
      (fun s _ ↦ hχ.supp) (Aχ nt) L 1 1 (hA0 nt) hL0 le_rfl zero_le_one (hrows nt) (hxcR nt hnt)
  refine ⟨by simpa only [hcv] using (hcore 0 (Nat.zero_le _)).1, fun j' hj' t ht ↦ ?_⟩
  have h := (hcore j' hj').2 j' le_rfl t ht
  simp only [hcv]
  refine h.trans (le_of_eq ?_)
  ring

/-- The arithmetic that merges the node, nonlocal and corrector bounds of the shear decomposition
into `(Cd + A + Bc + Cv + 1) rrj e15 G`. -/
private theorem timeRows_shearDecomp_ring_s_asm_4_aux_arith {Kβ A Bc Cv Cd rrj e1 e2 e15 G : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ Bc) (hCv : 0 ≤ Cv) (hCd : 0 ≤ Cd) (hr : 0 ≤ rrj) (hG : 0 ≤ G)
    (he15 : 0 ≤ e15)
    (h1 : Kβ * e1 ≤ e15) (h2 : e2 ≤ e15) :
    Kβ * ((A + Bc) * rrj * e1 * G) + Cv * rrj * (e2 * G * 1) ≤
      (Cd + A + Bc + Cv + 1) * rrj * e15 * G := by
  have t1 : Kβ * ((A + Bc) * rrj * e1 * G) = (A + Bc) * rrj * G * (Kβ * e1) := by ring
  have t2 : Cv * rrj * (e2 * G * 1) = Cv * rrj * G * e2 := by ring
  rw [t1, t2]
  have u1 : (A + Bc) * rrj * G * (Kβ * e1) ≤ (A + Bc) * rrj * G * e15 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have u2 : Cv * rrj * G * e2 ≤ Cv * rrj * G * e15 := mul_le_mul_of_nonneg_left h2 (by positivity)
  have u3 : 0 ≤ (Cd + 1) * rrj * e15 * G := by positivity
  nlinarith only [u1, u2, u3]

/-- The velocity law applied to the packet of the zero envelope is zero. -/
theorem timeRows_shearDecomp_ring_s_asm_4_aux_KN_zero (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (xc : R2) (N : ℝ) (l : ℕ) (X : R2 → ℝ) (ϑ : ℝ) :
    KN Kop xc (Layer.packet N l X ϑ (fun _ ↦ (0 : ℝ))) = fun _ ↦ 0 := by
  have hpk : Layer.packet N l X ϑ (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    funext x; simp [Layer.packet]
  rw [hpk]
  funext x
  unfold KN
  have h0 : (fun y : R2 ↦ (fun _ : R2 ↦ (0 : ℝ)) (y - xc)) = (0 : R2 → ℝ) := rfl
  have hz : Ring3D.AdmSrc g.r₀ (0 : R2 → ℝ) := by
    refine ⟨contDiff_const, ?_⟩
    · simp [HasCompactSupport, tsupport]
  have hlin := hK.linear 0 0 0 0 hz hz
  simp only [smul_zero, add_zero, zero_smul] at hlin
  rw [h0]
  have : Kop (0 : R2 → ℝ) = 0 := by simpa using hlin
  rw [this]; rfl

/-- The shear decomposition at the node: `∇v_layer(0) + (Ω - δ) shear(ξ)` equals the sum over pieces
and harmonics `l ≥ 1` of the local velocity gradient minus the plane wave shear, plus the gradient
of the velocity law applied to the remainder `rKRing / r`, plus the corrector term. -/
private theorem timeRows_shearDecomp_ring_s_asm_4_aux_dec (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B)
    (K' : Layer.S4Const) (Nprev Cg : ℝ) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀)
    (hH : RecipeHyp p R K' Nprev Cg)
    (Kd : ℕ) : ∀ s ∈ Icc B.tIn B.τ,
    fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0 +
        (R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s +
          -(∑ j ∈ Finset.range (p.M - 1),
            ∑ lq ∈ Finset.range ((piece Pr p R Nprev (j + 1 + 1)).om.L +
              1) ×ˢ (Finset.univ : Finset (Fin 2)),
              (if 1 ≤
                lq.1 then
                (piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 s 0 *
                 Real.cos (Analysis.slotPhase lq.2) else 0))) •
          Layer.shearCLM (R.xi p.N s) =
      (∑ j ∈ Finset.range p.M,
        ∑ lq ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L +
          1) ×ˢ (Finset.univ : Finset (Fin 2)),
        (if 1 ≤ lq.1 then
          (fderiv ℝ (vKRing g (B.xc s) p.N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
              ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s) Kd) 0 -
            ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s 0 * Real.cos (Analysis.slotPhase lq.2)) •
              Layer.shearCLM (R.xi p.N s)) +
          fderiv ℝ (KN Kop (B.xc s) (fun y ↦
            rKRing g (B.xc s) p.N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
              ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s) Kd y /
              g.radN (B.xc s) y)) 0
         else 0)) +
      corrCoeffN Pr p R Nprev s • fderiv ℝ (corrVelR Kop B χ₀ s) 0 := by
  intro s hs
  classical
  set N := p.N with hN
  have hwf := hH.wf
  have hxc : g.NodeOK (B.xc s) := hwf.node_ok s hs
  have hph : PhaseRegimeRing g (R.X s) p.M p.gammaStar K'.CX (p.gammaStar * p.ell) := hH.phase s hs
  have hN1 : 1 ≤ N := by
    have := hH.gauge.N_ge; linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (1 : ℝ)]
  have hM1 : 1 ≤ p.M := by
    unfold Layer.LayerParams.M; exact Nat.lt_ceil.mpr (by have := p.β_pos; push_cast; positivity)
  set g' : ℕ → ℕ × Fin 2 → R2 → ℝ :=
    fun j lq ↦ (piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s with hgdef
  set sj : ℕ → Finset (ℕ × Fin 2) := fun j ↦
    Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)) with hsj
  have hgq : ∀ j, ∀ lq : ℕ × Fin 2, ContDiff ℝ ∞ (g' j lq) ∧ tsupport (g' j lq) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    intro j lq
    have hsm :=
      (piece_smooth_ring Pr (p.β) Cg p rfl R K' Nprev hH (j + 1)
          (Nat.succ_pos j) s hs lq.1 lq.2).2.1
    refine ⟨hsm.1, ?_⟩
    have hsp :=
      ((layer_tsupport_subset_seedSupp_ring Pr p R K' Nprev Cg hH s hs).1 (j + 1)
        (Nat.succ_pos j) lq.1 lq.2).2.1
    exact hsp.trans (layer_tsupport_subset_seedSupp_ring Pr p R K' Nprev Cg hH s hs).2
  obtain ⟨-, _, _, hderiv⟩ :=
    timeRows_shearDecomp_ring_s_asm_5_aux_C5b g Kop hK Pr p R K' Nprev Cg χ₀ hχ hH s hs
  set Sh : R2 →L[ℝ] R2 := Layer.shearCLM (R.xi N s) with hSh
  set F2 : ℕ → ℕ × Fin 2 → (R2 →L[ℝ] R2) := fun j lq ↦
    fderiv ℝ (vKRing g (B.xc s) N (Layer.phiL lq.1 (R.X s))
      (Analysis.slotPhase lq.2) (g' j lq) Kd) 0 -
      (g' j lq 0 * Real.cos (Analysis.slotPhase lq.2)) • Sh with hF2
  set F3 : ℕ → ℕ × Fin 2 → (R2 →L[ℝ] R2) := fun j lq ↦
    fderiv ℝ (KN Kop (B.xc s) (fun y ↦
      rKRing g (B.xc s) N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2) (g' j lq) Kd y /
      g.radN (B.xc s) y)) 0 with hF3
  set BS : ℕ → ℕ × Fin 2 → R2 → R2 := fun j lq ↦
    KN Kop (B.xc s) (Layer.packet N lq.1 (R.X s) (Analysis.slotPhase lq.2) (g' j lq)) with hBS
  have hopen : IsOpen (halfPlaneN g (B.xc s)) := by
    have hc : Continuous (fun x : R2 ↦ g.radN (B.xc s) x) := by
      unfold RingGeom.radN RingGeom.rad Ring3D.rr
      fun_prop
    exact isOpen_lt continuous_const hc
  have h0H : (0 : R2) ∈ halfPlaneN g (B.xc s) :=
    (radN_pos_mem_halfPlane g (B.xc s) hxc).1 0 (Metric.mem_ball_self g.R₀_pos)
  have hpk : ∀ j, ∀ lq : ℕ × Fin 2, fderiv ℝ (BS j lq) 0 =
      if 1 ≤
        lq.1 then
        (F2 j lq + F3 j lq) + (g' j lq 0 * Real.cos (Analysis.slotPhase lq.2)) • Sh else 0 := by
    intro j lq
    by_cases hl : 1 ≤ lq.1
    · rw [ite_eq_left hl]
      obtain ⟨hgc, hgs⟩ := hgq j lq
      have hid := KN_packet_sub_vK_ring g Kop hK (B.xc s) hxc (R.X s) p.M p.gammaStar K'.CX _ hph N
          hN1 lq.1 hl (g' j lq)
        hgc hgs Kd (Analysis.slotPhase lq.2)
      obtain ⟨hKNd', hVd⟩ := differentiableAt_KN_vK_ring g Kop hK (B.xc s) hxc (R.X s) p.M
          p.gammaStar K'.CX _ hph N hN1
        lq.1 hl (g' j lq) hgc hgs Kd (Analysis.slotPhase lq.2)
      have hev :
          (fun y ↦ KN Kop (B.xc s) (fun y ↦
            rKRing g (B.xc s) N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
            (g' j lq) Kd y / g.radN (B.xc s) y) y) =ᶠ[nhds 0]
          fun y ↦ BS j lq y - vKRing g (B.xc s) N (Layer.phiL lq.1 (R.X s))
            (Analysis.slotPhase lq.2)
            (g' j lq) Kd y :=
        Filter.eventually_of_mem (hopen.mem_nhds h0H) fun y hy ↦ by
          simp only [hBS]; exact (hid y hy).symm
      have hF3' : F3 j lq = fderiv ℝ (BS j lq) 0 -
          fderiv ℝ (vKRing g (B.xc s) N (Layer.phiL lq.1 (R.X s))
            (Analysis.slotPhase lq.2) (g' j lq) Kd) 0 := by
        simp only [hF3]
        rw [hev.fderiv_eq, fderiv_fun_sub hKNd' hVd]
      rw [hF3']
      simp only [hF2]
      abel
    · rw [ite_eq_right hl]
      have hl0 : lq.1 = 0 := by omega
      have hg0 : g' j lq = fun _ ↦ 0 := by
        simp only [hgdef, hl0]
        exact (piece_bands_ring Pr p R Nprev (j + 1) (Nat.succ_pos j)).2.2.2.2.2.1 lq.2 s
      simp only [hBS, hg0, timeRows_shearDecomp_ring_s_asm_4_aux_KN_zero g Kop hK]
      exact fderiv_const_apply _
  obtain ⟨hLom, hg10', hgz1'⟩ := timeRows_shearDecomp_ring_s_asm_5_aux_C5a Pr p R Nprev s hs
  have hg10 : g' 0 (1, (0 : Fin 2)) 0 * Real.cos (Analysis.slotPhase 0) =
      -R.Omega N (ramp Pr B Nprev) p.thetaSeed s := by
    linarith
  have hgz1 : ∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) → g' 0 (l, q) 0 = 0 := fun l q h ↦ by
    simp only [hgdef, zero_add]; rw [hgz1' l q h]
  have hite : ∀ (c : Prop) [Decidable c] (a : ℝ), (if c then a • Sh else 0) =
      (if c then a else 0) • Sh := by
    intro c _ a
    by_cases hc : c
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc, zero_smul ℝ Sh]
  have hmain :
      (∑ lq ∈ sj 0,
        (if 1 ≤ lq.1 then (g' 0 lq 0 * Real.cos (Analysis.slotPhase lq.2)) • Sh else 0)) =
      (-R.Omega N (ramp Pr B Nprev) p.thetaSeed s) • Sh := by
    simp only [hsj, zero_add, hLom]
    rw [Finset.sum_product]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_two, zero_add]
    simp only [le_refl, ite_true]
    rw [hgz1 1 1 (by decide), zero_mul, zero_smul ℝ Sh, add_zero, hg10]
    simp
  have hcorr : (∑ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj (j + 1),
      (if 1 ≤ lq.1 then (g' (j + 1) lq 0 * Real.cos (Analysis.slotPhase lq.2)) • Sh else 0)) =
      (∑ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj (j + 1),
        (if 1 ≤ lq.1 then g' (j + 1) lq 0 * Real.cos (Analysis.slotPhase lq.2) else 0)) • Sh := by
    rw [Finset.sum_smul (R := ℝ) (M := R2 →L[ℝ] R2)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_smul (R := ℝ) (M := R2 →L[ℝ] R2)]
    refine Finset.sum_congr rfl fun lq _ ↦ ?_
    rw [hite]
  have hsplit : ∀ j lq,
      (if 1 ≤
        lq.1 then
        (F2 j lq + F3 j lq) + (g' j lq 0 * Real.cos (Analysis.slotPhase lq.2)) •
         Sh else (0 : R2 →L[ℝ] R2)) =
      (if 1 ≤ lq.1 then F2 j lq + F3 j lq else 0) +
        (if 1 ≤ lq.1 then (g' j lq 0 * Real.cos (Analysis.slotPhase lq.2)) • Sh else 0) := by
    intro j lq; split_ifs <;> simp
  have hderiv' : fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0 =
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (BS j lq) 0) + corrCoeffN Pr p R Nprev s •
        fderiv ℝ (corrVelR Kop B χ₀ s) 0 := by
    rw [hderiv]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsj, Finset.sum_product]
  rw [hderiv', Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun lq _ ↦
      (hpk j lq).trans (hsplit j lq)]
  simp only [Finset.sum_add_distrib]
  have hrange : Finset.range p.M = Finset.range (p.M - 1 + 1) := by rw [Nat.sub_add_cancel hM1]
  have hleads : (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j,
      (if 1 ≤ lq.1 then (g' j lq 0 * Real.cos (Analysis.slotPhase lq.2)) • Sh else 0)) =
      (-R.Omega N (ramp Pr B Nprev) p.thetaSeed s +
        ∑ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj (j + 1),
          (if 1 ≤ lq.1 then g' (j + 1) lq 0 * Real.cos (Analysis.slotPhase lq.2) else 0)) • Sh := by
    rw [hrange, Finset.sum_range_succ', hcorr, hmain,
      add_smul (-R.Omega N (ramp Pr B Nprev) p.thetaSeed s) _ Sh, add_comm]
  rw [hleads]
  simp only [hsj, hgdef, hF2, hF3, hSh, hN]
  have key : ∀ (A Cv : R2 →L[ℝ] R2) (a b : ℝ) (S : R2 →L[ℝ] R2), a + b = 0 →
      A + a • S + Cv + b • S = A + Cv := by
    intro A Cv a b S h
    have : a • S + b • S = 0 := by rw [← add_smul a b S, h, zero_smul]
    calc A + a • S + Cv + b • S = A + Cv + (a • S + b • S) := by abel
      _ = A + Cv := by rw [this, add_zero]
  refine key _ _ _ _ _ ?_
  ring

set_option maxHeartbeats 400000 in
-- 208027 heartbeats: 20 `simp`, 5 `nlinarith`, 13 `positivity`; 336-line proof, 26-line statement
/-- Time rows of the shear decomposition on the ring. Above a frequency threshold there is a smooth
correction `δ` with `j'`-th time derivatives at most
`Cs j' (L + (bbar + bbarE) σ) ^ j' N ^ (-(7/4) β) ν growth(t) θ_seed`, and the `j'`-th time
derivatives of `∇v_layer(0) + (Ω + δ) shear(ξ)` are at most the same with `N ^ (-(15/4) β)`, for
`j' ≤ i + 1`. -/
theorem timeRows_shearDecomp_ring_s_asm_4_aux_main (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Cs : ℕ → ℝ, (∀ n, 0 ≤ Cs n) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K' : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K' Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K' i L → i ≤ p.m0 → K'.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (bbarE : ℝ), 0 ≤ bbarE → Nprev ≤ L →
      (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbarE * L ^ a) →
      ∃ δ : ℝ → ℝ, ContDiffOn ℝ ∞ δ (Icc t₁ B.τ) ∧
      ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0) (Icc t₁ B.τ) ∧
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' δ (Icc t₁ B.τ) t| ≤
          Cs j' * (L + (bbar + bbarE) * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) ∧
        ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0 +
            (R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s + δ s) • Layer.shearCLM (R.xi p.N s))
              (Icc t₁ B.τ) t‖ ≤
          Cs j' * (L + (bbar + bbarE) * B.sigma κ) ^ j' * p.N ^ (-(15 / 4 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, 0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Kmax : ℕ := 2 * (m0β + 1) + 3 with hKmax
  choose Cn hCn0 Nn hN2 using fun K ↦ shearDecomp_node_rows_ring g Pr β Cg hCg K
  choose Cnl hCnl0 Nnl hN3 using fun K ↦
      shearDecomp_nonlocal_rows_ring_s_pot_1_aux_main g Kop hK Pr β Cg hCg K
  obtain ⟨Cc, hCc0, N5, hC5⟩ := corrCoeff_timeRows_ring_s_asm_5_aux_main g Pr β Cg hCg 2
  obtain ⟨cJ, hcJ1, NJ, -, hNJ⟩ := timeRows_nodeJets_ring g Pr β Cg hCg
  obtain ⟨Cd, hCd0, N6, hC6⟩ := timeRows_shearDecomp_ring_s_lit3_1_aux_deltaRows' g Pr β Cg cJ hcJ1
  obtain ⟨Cp, _, Np, hTP⟩ := timeRows_pieces_ring g Pr β Cg hCg
  obtain ⟨cS, _, NS1, hS1⟩ := nodeRows_piece_ring_s_pot_0_aux_siteAmps g Pr β Cg
  obtain ⟨Cχ, hCχ0, hC6v⟩ := timeRows_shearDecomp_ring_s_lit3_1_aux_corrVel g Kop χ₀ hχ
    (fun nt ↦ KN_movingNode_siteGrad_rows' g Kop hK nt)
  obtain ⟨Nn', hNn'⟩ := Layer.corrector_small_aux_unifN Nn Kmax
  obtain ⟨Nnl', hNnl'⟩ := Layer.corrector_small_aux_unifN Nnl Kmax
  set Kβ : ℝ := (Mβ : ℝ) * ((2 : ℝ) ^ Mβ + 1) * 2 with hKβ
  obtain ⟨Nab, hNab⟩ := Layer.polylog_absorb Kβ 0 (3 / 4 * β) (by positivity)
  set CV : ℕ → ℝ := fun j' ↦ ∑ k ∈ Finset.range (j' + 1), (j'.choose k : ℝ) * Cc k * Cχ (j' - k)
  have hCV0 : ∀ n, 0 ≤ CV n := fun n ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCc0 k)) (hCχ0 _)
  set Cs : ℕ → ℝ := fun j' ↦ Cd j' + Cn (2 * j' + 3) j' + Cnl (2 * j' + 3) j' + CV j' + 1 with hCs
  have hCs0 : ∀ n, 0 ≤ Cs n := fun n ↦ by
    have := hCd0 n; have := hCn0 (2 * n + 3) n; have := hCnl0 (2 * n + 3) n; have :=
      hCV0 n; simp only [hCs]; positivity
  refine ⟨Cs, hCs0, max (max (max (max Nn' Nnl') (max N5 N6)) (max (max NJ Np) NS1))
      (max Nab (Real.exp 1)), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBg hi hPL t₁ bbar ht₁ ht₁τ hamp bbarE hbbarE hNL hampE
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨⟨hNn, hNnl⟩, hN5, hN6⟩, ⟨hNJ', hNp⟩, hNS1⟩, hNab', -⟩ := hpN
  have hG := hH.gauge
  have hm0 : p.m0 = m0β := by simp [Layer.LayerParams.m0, hm0β, hpβ]
  have hM : p.M = Mβ := by simp [Layer.LayerParams.M, hMβ, hpβ]
  set J := Icc B.tIn B.τ
  set J' := Icc t₁ B.τ
  have hNprev1 : 1 ≤ Nprev := hG.Nprev.1
  have ht₁0 : B.tIn ≤ t₁ := by have := inv_pos.2 (lt_of_lt_of_le one_pos hNprev1); linarith
  have hJ'J : J' ⊆ J := Icc_subset_Icc ht₁0 le_rfl
  have hU' : UniqueDiffOn ℝ J' := uniqueDiffOn_Icc ht₁τ
  have ht₁J' : t₁ ∈ J' := left_mem_Icc.2 ht₁τ.le
  have hL1 : 1 ≤ L := hNprev1.trans hNL
  set N := p.N with hNdef
  have hNpos : 0 < N := Real.exp_pos _
  have hN1 : 1 ≤ N := (Real.one_le_exp zero_le_one).trans hG.N_ge
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar0 : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ ht₁J'
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hnu : 0 ≤ B.nu κ N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  set rr : ℝ := L + (bbar + bbarE) * B.sigma κ with hrr
  have hr1 : ∀ n : ℕ, (L + bbar * B.sigma κ) ^ n ≤ rr ^ n := fun n ↦
    pow_le_pow_left₀ (by positivity) (by rw [hrr]; nlinarith) n
  have hr2 : ∀ n : ℕ, (L + bbarE * B.sigma κ) ^ n ≤ rr ^ n := fun n ↦
    pow_le_pow_left₀ (by positivity) (by rw [hrr]; nlinarith) n
  have hcap : ∀ j' ≤ i + 1, 2 * (2 * j' + 3) + 2 ≤ 2 * p.M + 3 := fun j' hj' ↦ by
    have hi' : i ≤ Nat.floor (1 / (8 * β)) - 10 := by have h := hi; rw [hm0, hm0β] at h; exact h
    rw [hM, hMβ]; exact Layer.timeRows_shearDecomp_aux_cap hβ0 hβ1 hj' hi'
  have hKle : ∀ j' ≤ i + 1, 2 * j' + 3 ≤ Kmax := fun j' hj' ↦ by rw [hKmax]; omega
  have hc2 := fun j' (hj' : j' ≤ i + 1) ↦
      hN2 (2 * j' + 3) p hpβ ((hNn' _ (hKle j' hj')).trans hNn) R K Nprev hH hA
    i L hBg hPL t₁ bbar ht₁ ht₁τ hamp (hcap j' hj')
  have hc3 := fun j' (hj' : j' ≤ i + 1) ↦
      hN3 (2 * j' + 3) p hpβ ((hNnl' _ (hKle j' hj')).trans hNnl) R K Nprev hH hA
    i L hBg hPL t₁ bbarE ht₁ ht₁τ hNL hbbarE hampE
  have hc5 := hC5 p hpβ hN5 R K Nprev hH hA i L hBg hi t₁ bbarE ht₁0 ht₁τ hNL hbbarE hampE
  have hsl : ∀ (n : ℕ), 2 ≤ n → n ≤ p.M → ∀ (l : ℕ) (q : Fin 2),
      ContDiffOn ℝ ∞ (fun s ↦ (piece Pr p R Nprev n).om.g l q s 0) J' := by
    intro n hn hnM l q
    have hE :=
      ((hTP p hpβ hNp R K Nprev hH hA i L hBg hNL bbarE hbbarE hampE n (by omega) hnM).1 l q).2
    have h2 : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) J' :=
      contDiffOn_id.prodMk contDiffOn_const
    exact (hE.comp h2 fun s hs ↦ ⟨hJ'J hs, mem_univ _⟩)
  have hNJw : ∀ (n : ℕ), 2 ≤ n → n ≤ p.M → ∀ (l : ℕ) (q : Fin 2), ∀ j' ≤ i + 1, ∀ t ∈ J',
      |iteratedDerivWithin j' (fun s ↦ (piece Pr p R Nprev n).om.g l q s 0) J' t| ≤
        B.nu κ N * l * (Layer.rowG cJ j' * Real.log N ^ cJ * (L + bbar * B.sigma κ) ^ j' *
          (envScale p R (n - 1) t * N ^ (-(2 * p.β)))) := by
    intro n hn hnM l q j' hj' t ht
    have h :=
      ((hNJ p hpβ hNJ' R K Nprev hH hA i L hBg hPL t₁ bbar ht₁ ht₁τ hamp n (by omega) hnM
          l q [] (by simp)
      j' hj' t ht).2 hn (by simp)).2
    have hlam : Layer.lamPow p ([] : List (Fin 2)).length = 1 := by unfold Layer.lamPow; simp
    rw [hlam, mul_one] at h
    exact h
  have hc6 := hC6 p hpβ hN6 R K Nprev hH hA i L hBg hPL t₁ bbar ht₁ ht₁τ hamp hNJw hsl
  have hsa := hS1 p hpβ hNS1 R K Nprev hH hA i L hBg hPL t₁ bbar ht₁ ht₁τ hamp
  have hcv := hC6v p R K Nprev Cg hH i L hBg hPL t₁ ht₁0 ht₁τ
  set g' : ℕ → ℕ × Fin 2 → ℝ → R2 → ℝ :=
    fun j lq s ↦ (piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s with hgdef
  set sj : ℕ → Finset (ℕ × Fin 2) := fun j ↦
    Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)) with hsj
  set F2 : ℕ → ℕ → ℕ × Fin 2 → ℝ → (R2 →L[ℝ] R2) := fun K' j lq s ↦
    fderiv ℝ (vKRing g (B.xc s) N (Layer.phiL lq.1 (R.X s))
      (Analysis.slotPhase lq.2) (g' j lq s) K') 0 -
      (g' j lq s 0 * Real.cos (Analysis.slotPhase lq.2)) • Layer.shearCLM (R.xi N s) with hF2
  set F3 : ℕ → ℕ → ℕ × Fin 2 → ℝ → (R2 →L[ℝ] R2) := fun K' j lq s ↦
    fderiv ℝ (KN Kop (B.xc s) (fun y ↦
      rKRing g (B.xc s) N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2) (g' j lq s) K' y /
      g.radN (B.xc s) y)) 0 with hF3
  set V : ℝ → (R2 →L[ℝ] R2) := fun s ↦ fderiv ℝ (corrVelR Kop B χ₀ s) 0 with hV
  set δ : ℝ → ℝ := fun s ↦ -(∑ j ∈ Finset.range (p.M - 1),
      ∑ lq ∈ Finset.range ((piece Pr p R Nprev (j + 1 + 1)).om.L +
        1) ×ˢ (Finset.univ : Finset (Fin 2)),
        (if 1 ≤
          lq.1 then
          (piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 s 0 *
           Real.cos (Analysis.slotPhase lq.2) else 0)) with hδ
  have hdec : ∀ (K' : ℕ), ∀ s ∈ J', fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0 +
      (R.Omega N (ramp Pr B Nprev) p.thetaSeed s + δ s) • Layer.shearCLM (R.xi N s) =
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, (if 1 ≤ lq.1 then F2 K' j lq s + F3 K' j lq s else 0)) +
        corrCoeffN Pr p R Nprev s • V s := by
    intro K' s hs
    have h := timeRows_shearDecomp_ring_s_asm_4_aux_dec g Kop hK Pr p R K Nprev Cg χ₀ hχ
        hH K' s (hJ'J hs)
    simp only [hδ, hsj, hF2, hF3, hV, hgdef, hNdef]
    exact h
  have hF23 : ∀ j' ≤ i + 1, ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j, 1 ≤ lq.1 →
      ContDiffOn ℝ ∞ (F2 (2 * j' + 3) j lq) J' ∧ ContDiffOn ℝ ∞ (F3 (2 * j' + 3) j lq) J' ∧
      ∀ t ∈ J', ‖iteratedDerivWithin j' (F2 (2 * j' + 3) j lq) J' t‖ ≤
          Cn (2 * j' + 3) j' * (L + bbar * B.sigma κ) ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
            (B.nu κ N * envScale p R (j + 1) t) ∧
        ‖iteratedDerivWithin j' (F3 (2 * j' + 3) j lq) J' t‖ ≤
          Cnl (2 * j' + 3) j' * (L + bbarE * B.sigma κ) ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
            (B.nu κ N * envScale p R (j + 1) t) := by
    intro j' hj' j hj lq _ hl
    have hjM : j + 1 ≤ p.M := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
    obtain ⟨h2s, h2r⟩ := hc2 j' hj' (j + 1) (Nat.succ_pos j) hjM lq.1 hl lq.2
    obtain ⟨h3s, h3r⟩ := hc3 j' hj' (j + 1) (Nat.succ_pos j) hjM lq.1 hl lq.2
    exact ⟨h2s, h3s, fun t ht ↦ ⟨h2r j' hj' t ht, h3r j' hj' le_rfl t ht⟩⟩
  have hsumS : ∀ j' ≤ i + 1, ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j,
      ContDiffOn ℝ ∞ (fun s ↦ if 1 ≤
        lq.1 then F2 (2 * j' + 3) j lq s + F3 (2 * j' + 3) j lq s else 0) J' := by
    intro j' hj' j hj lq hlq
    by_cases hl : 1 ≤ lq.1
    · simp only [hl, ite_true]; obtain ⟨h2, h3, -⟩ := hF23 j' hj' j hj lq hlq hl; exact h2.add h3
    · simp only [hl, ite_false]; exact contDiffOn_const
  have hRS : ∀ j' ≤ i + 1, ContDiffOn ℝ ∞ (fun s ↦ (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j,
      (if 1 ≤ lq.1 then F2 (2 * j' + 3) j lq s + F3 (2 * j' + 3) j lq s else 0)) +
        corrCoeffN Pr p R Nprev s • V s) J' :=
    fun j' hj' ↦ (ContDiffOn.sum fun j hj ↦ ContDiffOn.sum fun lq hlq ↦
      hsumS j' hj' j hj lq hlq).add
      (hc5.1.smul hcv.1)
  have hδs : ContDiffOn ℝ ∞ δ J' := by simp only [hδ]; exact hc6.1.neg
  have hΩs : ContDiffOn ℝ ∞ (fun s ↦ R.Omega N (ramp Pr B Nprev) p.thetaSeed s) J' := by
    have hw : ContDiffOn ℝ ∞ (fun s ↦ ramp Pr B Nprev s) J' :=
      ((Pr.hw.smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn)
    have hD : ContDiffOn ℝ ∞ (fun s ↦ R.whatD s) J' :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hsa.1.2
    exact contDiffOn_const.mul ((hw.mul contDiffOn_const).mul hD)
  have hξ0 : ∀ s ∈ J', R.xi N s ≠ 0 := by
    intro s hs h
    have h1 := (hH.stretch s (hJ'J hs)).1
    have h2 : R.xi N s = N • R.xiN s := rfl
    rw [h2, smul_eq_zero] at h
    rcases h with h | h
    · exact hNpos.ne' h
    · rw [h, norm_zero] at h1; exact absurd h1 (not_le.2 (Real.rpow_pos_of_pos two_pos _))
  have hlog1 : 1 ≤ Real.log N := hG.one_le_log_N
  have hSs : ContDiffOn ℝ ∞ (fun s ↦ Layer.shearCLM (R.xi N s)) J' := by
    have h := (Layer.xiShear_timeRows ht₁τ (c := max cS 2) (le_max_right _ _) (jm := 0)
        (L := Real.log N ^ cS * L)
      (by positivity) (fun s ↦ R.xi N s) hsa.1.1 hξ0 ?_).2.2
    · exact h.1
    · intro j hj t _
      have hj0 : j = 0 := Nat.le_zero.1 hj
      subst hj0
      simp only [iteratedDerivWithin_zero, pow_zero, mul_one]
      have : (1 : ℝ) ≤ Layer.rowG (max cS 2) 0 := by
        unfold Layer.rowG; exact one_le_pow₀ (le_trans (by norm_num) (le_max_right _ _))
      exact le_mul_of_one_le_left (norm_nonneg _) this
  have hWs : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0 +
      (R.Omega N (ramp Pr B Nprev) p.thetaSeed s + δ s) • Layer.shearCLM (R.xi N s)) J' :=
    (hRS 0 (Nat.zero_le _)).congr fun s hs ↦ hdec 3 s hs
  have hUs : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0) J' := by
    have h := hWs.sub ((hΩs.add hδs).smul hSs)
    exact h.congr fun s _ ↦ (add_sub_cancel_right _ _).symm
  refine ⟨δ, hδs, hUs, ?_⟩
  intro j' hj' t ht
  have hGT0 : 0 ≤ R.growth t * p.thetaSeed :=
    mul_nonneg (hA t (hJ'J ht)).1 (Real.rpow_pos_of_pos hNpos _).le
  have hνGT : 0 ≤ B.nu κ N * (R.growth t * p.thetaSeed) := mul_nonneg hnu hGT0
  refine ⟨?_, ?_⟩
  · simp only [hδ]
    rw [iteratedDerivWithin_fun_neg, abs_neg]
    refine (hc6.2 j' hj' t ht).trans ?_
    have h1 : Cd j' ≤ Cs j' := by
      simp only [hCs]; linarith only [hCn0 (2 * j' + 3) j', hCnl0 (2 * j' + 3) j', hCV0 j']
    have h7 : 0 ≤ N ^ (-(7 / 4 * p.β)) := Real.rpow_nonneg hNpos.le _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul h1 (hr1 j') (pow_nonneg (by positivity) _) (hCs0 j')) h7) hνGT
  · set K' : ℕ := 2 * j' + 3 with hK'
    have hEq : EqOn (fun s ↦ fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0 +
        (R.Omega N (ramp Pr B Nprev) p.thetaSeed s + δ s) • Layer.shearCLM (R.xi N s))
        (fun s ↦ (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j,
          (if 1 ≤ lq.1 then F2 K' j lq s + F3 K' j lq s else 0)) +
          corrCoeffN Pr p R Nprev s • V s) J' := fun s hs ↦ hdec K' s hs
    rw [(iteratedDerivWithin_congr hEq) ht]
    have hin := fun j (hj : j ∈ Finset.range p.M) ↦
      Layer.shearDecomp_node_rows_aux_sum ht₁τ (sj j) _ (fun lq hlq ↦
        hsumS j' hj' j hj lq hlq) j' t ht
    have hout := Layer.shearDecomp_node_rows_aux_sum ht₁τ (Finset.range p.M) _
        (fun j hj ↦ (hin j hj).1) j' t ht
    have h1 : ContDiffWithinAt ℝ j' (fun s ↦ ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j,
        (if 1 ≤ lq.1 then F2 K' j lq s + F3 K' j lq s else 0)) J' t := (hout.1 t ht).of_le
          (by exact_mod_cast le_top)
    have hcVs : ContDiffOn ℝ ∞ (fun s ↦ corrCoeffN Pr p R Nprev s • V s) J' := hc5.1.smul hcv.1
    have h2 : ContDiffWithinAt ℝ j' (fun s ↦ corrCoeffN Pr p R Nprev s • V s) J' t :=
      (hcVs t ht).of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_fun_add ht hU' h1 h2, hout.2,
        Finset.sum_congr rfl fun j hj ↦ (hin j hj).2]
    have he0 : 0 ≤ N ^ (-(4 * p.β + p.β / 2)) := Real.rpow_nonneg hNpos.le _
    have hrr0 : 0 ≤ rr := by rw [hrr]; positivity
    have hterm : ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j,
        ‖iteratedDerivWithin j' (fun s ↦
          if 1 ≤ lq.1 then F2 K' j lq s + F3 K' j lq s else 0) J' t‖ ≤
          (Cn K' j' + Cnl K' j') * rr ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
            (B.nu κ N * (R.growth t * p.thetaSeed)) := by
      intro j hj lq hlq
      have hR0 : 0 ≤ (Cn K' j' + Cnl K' j') * rr ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
          (B.nu κ N * (R.growth t * p.thetaSeed)) := by
        have := hCn0 K' j'; have := hCnl0 K' j'; positivity
      by_cases hl : 1 ≤ lq.1
      · obtain ⟨h2s, h3s, hr⟩ := hF23 j' hj' j hj lq hlq hl
        obtain ⟨hb2, hb3⟩ := hr t ht
        have hf : (fun s ↦ if 1 ≤ lq.1 then F2 K' j lq s + F3 K' j lq s else 0) =
            F2 K' j lq + F3 K' j lq := by
          funext s; rw [ite_eq_left hl]; rfl
        rw [hf, iteratedDerivWithin_add ht hU' ((h2s t ht).of_le (by exact_mod_cast le_top))
          ((h3s t ht).of_le (by exact_mod_cast le_top))]
        refine (norm_add_le _ _).trans ?_
        have hES0 : 0 ≤ envScale p R (j + 1) t := by
          unfold envScale; positivity
        have hES : envScale p R (j + 1) t ≤ R.growth t * p.thetaSeed := by
          unfold envScale
          refine mul_le_of_le_one_right hGT0 (Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_)
          have : (0 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) - 1) := by
            push_cast; linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
          nlinarith only [this, p.β_pos]
        have hνES : B.nu κ N * envScale p R (j + 1) t ≤ B.nu κ N * (R.growth t * p.thetaSeed) :=
          mul_le_mul_of_nonneg_left hES hnu
        have hνES0 : 0 ≤ B.nu κ N * envScale p R (j + 1) t := mul_nonneg hnu hES0
        calc ‖iteratedDerivWithin j' (F2 K' j lq) J' t‖ + ‖iteratedDerivWithin j' (F3 K' j lq) J' t‖
            ≤ Cn K' j' * (L + bbar * B.sigma κ) ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
              (B.nu κ N * envScale p R (j + 1) t) +
              Cnl K' j' * (L + bbarE * B.sigma κ) ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
                (B.nu κ N * envScale p R (j + 1) t) :=
              add_le_add hb2 hb3
          _ ≤ Cn K' j' * rr ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
              (B.nu κ N * (R.growth t * p.thetaSeed)) +
              Cnl K' j' * rr ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
                (B.nu κ N * (R.growth t * p.thetaSeed)) := by
              have hc2 := hCn0 K' j'; have hc3 := hCnl0 K' j'
              exact add_le_add
                (mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hr1 j') hc2) he0) hνES hνES0 (by positivity))
                (mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hr2 j') hc3) he0) hνES hνES0 (by positivity))
          _ = (Cn K' j' + Cnl K' j') * rr ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
              (B.nu κ N * (R.growth t * p.thetaSeed)) := by ring
      · have hf : (fun s ↦ if 1 ≤ lq.1 then F2 K' j lq s + F3 K' j lq s else 0) = fun _ ↦
            (0 : R2 →L[ℝ] R2) := by
          cas
        rw [hf, iteratedDerivWithin_const]
        split_ifs <;> simpa using hR0
    have hcard : ∀ j ∈ Finset.range p.M, ((sj j).card : ℝ) ≤ ((2 : ℝ) ^ Mβ + 1) * 2 := by
      intro j hj
      have hjM : j + 1 ≤ p.M := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
      have hL := (piece_bands_ring Pr p R Nprev (j + 1) (Nat.succ_pos j)).2.1
      have h2 : 2 ^ (j + 1) ≤ 2 ^ Mβ := Nat.pow_le_pow_right (by norm_num) (hM ▸ hjM)
      simp only [hsj, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
      have : ((piece Pr p R Nprev (j + 1)).om.L + 1) * 2 ≤ (2 ^ Mβ + 1) * 2 := by omega
      exact_mod_cast this
    set X : ℝ := (Cn K' j' + Cnl K' j') * rr ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
        (B.nu κ N * (R.growth t * p.thetaSeed)) with hX
    have hX0 : 0 ≤ X := by have := hCn0 K' j'; have := hCnl0 K' j'; positivity
    have hS1 : ‖∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j,
        iteratedDerivWithin j' (fun s ↦ if 1 ≤ lq.1 then F2 K' j lq s + F3 K' j lq s else 0) J' t‖ ≤
          Kβ * X := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.range p.M, ‖∑ lq ∈ sj j,
            iteratedDerivWithin j' (fun s ↦
              if 1 ≤ lq.1 then F2 K' j lq s + F3 K' j lq s else 0) J' t‖
          ≤ ∑ j ∈ Finset.range p.M, ((2 : ℝ) ^ Mβ + 1) * 2 * X := by
            refine Finset.sum_le_sum fun j hj ↦ (norm_sum_le _ _).trans ?_
            refine (Finset.sum_le_sum fun lq hlq ↦ hterm j hj lq hlq).trans ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard j hj) hX0
        _ = Kβ * X := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hM, hKβ]; ring
    have hS2 : ‖iteratedDerivWithin j' (fun s ↦ corrCoeffN Pr p R Nprev s • V s) J' t‖ ≤
        CV j' * rr ^ j' * (N ^ (-((2 : ℕ) : ℝ)) * (B.nu κ N * (R.growth t * p.thetaSeed)) * 1) := by
      have hB : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := R2 →L[ℝ] R2)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_lsmul_le
      have hRf0 : 0 ≤ L + bbarE * B.sigma κ := by positivity
      have hRfR : L + bbarE * B.sigma κ ≤ rr := by rw [hrr]; nlinarith only [hbbar0, hσ0]
      have hRgR : L ≤ rr := by rw [hrr]; nlinarith only [hbbar0, hσ0, hbbarE]
      have hX2 : 0 ≤ N ^ (-((2 : ℕ) : ℝ)) * (B.nu κ N * (R.growth t * p.thetaSeed)) :=
        mul_nonneg (Real.rpow_nonneg hNpos.le _) hνGT
      have h := Layer.timeRows_siteShear_aux_leib ht₁τ (ContinuousLinearMap.lsmul ℝ ℝ) hB
          hc5.1 hcv.1 j' ht
        (cf := Cc) (cg := Cχ) (Rf := L + bbarE * B.sigma κ) (Rg := L) (R := rr)
        (X := N ^ (-((2 : ℕ) : ℝ)) * (B.nu κ N * (R.growth t * p.thetaSeed))) (Y := 1)
        hCc0 hCχ0 hX2 zero_le_one hRf0 (zero_le_one.trans hL1) hRfR hRgR ?_ ?_
      · simpa only [ContinuousLinearMap.lsmul_apply] using h
      · intro k hk
        rw [Real.norm_eq_abs]
        exact (hc5.2 k (hk.trans hj') t ht).trans (le_of_eq (by ring))
      · intro k hk
        exact (hcv.2 k (hk.trans hj') t ht).trans (le_of_eq (by ring))
    have hKβN : Kβ * N ^ (-(4 * p.β + p.β / 2)) ≤ N ^ (-(15 / 4 * p.β)) := by
      have h := hNab N hNab'
      rw [Real.rpow_zero, mul_one] at h
      have hsplit : N ^ (-(4 * p.β + p.β / 2)) = N ^ (-(3 / 4 * β)) * N ^ (-(15 / 4 * p.β)) := by
        rw [← Real.rpow_add hNpos, hpβ]; ring_nf
      rw [hsplit, ← mul_assoc]
      refine mul_le_of_le_one_left (Real.rpow_nonneg hNpos.le _) ?_
      calc Kβ * N ^ (-(3 / 4 * β)) ≤ N ^ (3 / 4 * β) * N ^ (-(3 / 4 * β)) :=
            mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hNpos.le _)
        _ = 1 := by rw [← Real.rpow_add hNpos]; simp
    have hN2 : N ^ (-((2 : ℕ) : ℝ)) ≤ N ^ (-(15 / 4 * p.β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hpβ]; push_cast; linarith)
    have h15 : 0 ≤ N ^ (-(15 / 4 * p.β)) := Real.rpow_nonneg hNpos.le _
    refine (norm_add_le _ _).trans ((add_le_add hS1 hS2).trans ?_)
    have hfin := timeRows_shearDecomp_ring_s_asm_4_aux_arith (Kβ := Kβ) (hCn0 K' j') (hCnl0 K' j')
        (hCV0 j') (hCd0 j')
      (pow_nonneg hrr0 j') hνGT h15 hKβN hN2
    refine (le_of_eq ?_).trans (hfin.trans (le_of_eq ?_))
    · simp only [hX]
    · simp only [hCs, hK']

/-- The structured shear rows of a ring layer: for every `β` and gauge constant `Cg ≥ 0`, above a
threshold, with background time data of order `i ≤ m0` with rate `L ≥ Nprev`, a time `t₁` after the
ramp and time rows `bbar L ^ a` of the amplitude generator on `[t₁, τ]`, the `j'`-th time
derivatives for `j' ≤ i + 1` of `∇v_layer(0) + Ω shear(ξ)` and of the cross term
`⟨ξ̂, ∇v_layer(0) ξ̂^⊥⟩` are at most `Cs j' (log N) ^ Cs j' (L + bbar σ) ^ j'` times
`N ^ (-(7/4) β) ν growth(t) θ_seed` and `N ^ (-(15/4) β) ν growth(t) θ_seed`. -/
@[expose]
def StructuredShearTimeRowsRing (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2) (Pr : Layer.Profiles)
    (χ₀ : R2 → ℝ) : Prop :=
    ∀ (β Cg : ℝ), 0 ≤ Cg → ∃ Cs : ℕ → ℝ, (∀ n, 0 ≤ Cs n) ∧ ∃ Nthr : ℝ,
      ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0 +
            R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s • Layer.shearCLM (R.xi p.N s))
              (Icc t₁ B.τ) t‖ ≤
          Cs j' * Real.log p.N ^ Cs j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) ∧
        |iteratedDerivWithin j' (fun s ↦ inner ℝ (‖R.xi p.N s‖⁻¹ • R.xi p.N s)
            ((fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ s) 0)
              (Layer.perp (‖R.xi p.N s‖⁻¹ • R.xi p.N s))))
              (Icc t₁ B.τ) t| ≤
          Cs j' * Real.log p.N ^ Cs j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(15 / 4 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed))

/-- Under the recipe hypotheses the frequency `ξ` does not vanish on the stage. -/
theorem structuredShearTimeRows_ring_s_asm_3_aux_xi_ne {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    {p : Layer.LayerParams}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) {Nprev Cg : ℝ} (hH : RecipeHyp p R K Nprev Cg) :
    ∀ t ∈ Icc B.tIn B.τ, R.xi p.N t ≠ 0 := by
  intro t ht
  have hNpos : 0 < p.N := p.N_pos
  have h := (hH.stretch t ht).1
  have hc0 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hne : R.xiN t ≠ 0 := norm_pos_iff.1 (hc0.trans_le h)
  change p.N • R.xiN t ≠ 0
  exact smul_ne_zero hNpos.ne' hne

/-- The vorticity amplitude `Ω` of the layer is smooth on `[a, b]` when `s ↦ R̂(s, t_in) e₀` is,
for the amplitude propagator `R̂`. -/
theorem structuredShearTimeRows_ring_s_asm_3_aux_Omega_smooth (Pr : Layer.Profiles) {κ : ℝ}
    {g : RingGeom} {B : NodeBackground g}
    {p : Layer.LayerParams} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) {a b : ℝ}
    (hR : ContDiffOn ℝ ∞ (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc a b)) :
    ContDiffOn ℝ ∞ (fun s ↦ R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s) (Icc a b) := by
  have hw : ContDiff ℝ ∞ (ramp Pr B Nprev) := by
    unfold ramp BoussinesqBlowup.Layer.ramp; exact Pr.hw.smooth.comp
        ((contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hW : ContDiffOn ℝ ∞ (fun s ↦ R.whatD s) (Icc a b) := by
    have : (fun s ↦ R.whatD s) = fun s ↦
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (R.Rhat s B.tIn (e 0)) := by
      rfl
    rw [this]; exact (EuclideanSpace.proj (1 : Fin 2)).contDiff.comp_contDiffOn hR
  unfold NodeRecipeKin.Omega
  exact contDiffOn_const.mul ((hw.contDiffOn.mul contDiffOn_const).mul hW)

end Layer
end Ring
end EulerBlowup
