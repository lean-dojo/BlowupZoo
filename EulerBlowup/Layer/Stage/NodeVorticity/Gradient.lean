/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Layer.Strain
import EulerBlowup.Layer.NodeJets
import EulerBlowup.Layer.Recipe.NodeColumnG4

public import EulerBlowup.Layer.Stage.Layer
import BoussinesqBlowup.Layer.Stage.StageProposition
import CAS.CEGA

/-!
# The velocity gradient of the layer at the node

We define the read-off condition `ReadsOffLambdaR` and the rate `sigmaNext` of the next stage. The
vorticity gradient of the layer at the node is at most a polylog multiple of `σ_next N ^ (3β/2)`
(`norm_siteGrad_omegaLayerR_le`), because the vorticity envelope of the first piece is flat at the
node (`piece_one_om_flat`). After the landing time the layer velocity gradient at the node plus the
shear `Ω shear(ξ)` is small (`fderiv_vLayer_approx_of_le`). The vorticity envelopes of the pieces
satisfy `EnvHypRing` (`piece_om_envHypRing`), and the packet of the first piece has a small
recentred velocity at the node (`norm_KN_main_packet_zero_le`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer (seedMode)

namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The layer reads off its growth exponent by time `T`: `e^Λ ≤ growth T`. -/
@[expose] def ReadsOffLambdaR (p : Layer.LayerParams) (R : NodeRecipeKin κ M B) (T : ℝ) : Prop :=
  Real.exp p.Λ ≤ R.growth T

/-- The rate of the next stage, `sqrt(κ A)` with `A` the swirl gradient size of the layer at time
`T`. -/
@[expose]
def sigmaNext (κ : ℝ) (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ M B)
    (Nprev T : ℝ) : ℝ :=
  Real.sqrt (κ * R.Agrad p.N (ramp Pr B Nprev) p.thetaSeed T)

/-- Derivative at the node of `g cos(a X + c)` when `X(0) = 0`: `cos c Dg - g(0) sin c a DX`. -/
private theorem prop49_iv_vort_ring_s_asm_5_aux_packetDeriv {gf X : R2 → ℝ}
    {gf' X' : R2 →L[ℝ] ℝ} {a c : ℝ}
    (hg : HasFDerivAt gf gf' 0) (hX : HasFDerivAt X X' 0) (hX0 : X 0 = 0) :
    HasFDerivAt (fun x ↦ gf x * Real.cos (a * X x + c))
      (Real.cos c • gf' - (gf 0 * Real.sin c * a) • X') 0 := by
  have hph : HasFDerivAt (fun x ↦ a * X x + c) (a • X') 0 := by fun_prop
  have hcos : HasFDerivAt (fun x ↦ Real.cos (a * X x + c))
      (-(Real.sin (a * X 0 + c) • (a • X'))) 0 := by
    have := (Real.hasDerivAt_cos (a * X 0 + c)).comp_hasFDerivAt 0 hph
    simpa [Function.comp_def] using this
  refine (hg.mul hcos).congr_fderiv ?_
  ext v
  simp only [hX0, mul_zero, zero_add, add_apply, FunLike.coe_smul,
    FunLike.coe_sub, neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- The seed profile composed with a linear map has zero derivative at the node. -/
private theorem prop49_iv_vort_ring_s_asm_5_aux_seedFlat (Pr : Layer.Profiles) (ℓ : ℝ)
    (Φ : R2 →L[ℝ] R2) :
    HasFDerivAt (fun x : R2 ↦ Pr.f (ℓ⁻¹ • Φ x)) (0 : R2 →L[ℝ] ℝ) 0 := by
  have hcont : Continuous (fun x : R2 ↦ ℓ⁻¹ • Φ x) := by fun_prop
  have h0 : (fun x : R2 ↦ ℓ⁻¹ • Φ x) 0 = 0 := by simp
  have hev : ∀ᶠ x in 𝓝 (0 : R2), Pr.f (ℓ⁻¹ • Φ x) = 1 := by
    have hball : Metric.closedBall (0 : R2) (1 / 2) ∈ 𝓝 ((fun x : R2 ↦ ℓ⁻¹ • Φ x) 0) := by
      rw [h0]; exact Metric.closedBall_mem_nhds _ (by norm_num)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hball] with x hx
    exact Pr.hf.eq_one _ (by simpa using hx)
  have hconst : HasFDerivAt (fun _ : R2 ↦ (1 : ℝ)) (0 : R2 →L[ℝ] ℝ) 0 := hasFDerivAt_const 1 0
  exact hconst.congr_of_eventuallyEq (hev.mono fun x hx ↦ hx)

/-- The vorticity envelopes of the first piece: ramp times `ν l` times the second entry of the
propagator times the seed coefficient carried back along the linear flow. -/
theorem piece_one_om_coef (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (l : ℕ) (q : Fin 2)
    (t : ℝ) (x : R2) :
    (piece Pr p R Nprev 1).om.g l q t x =
      (ramp Pr B Nprev t * (B.nu κ p.N * l) * R.Rhat t B.tIn (e 0) 1) *
        (BoussinesqBlowup.Layer.seedMode Pr p).th.coef l q B.tIn (R.backLabel t B.tIn x) := by
  have hp : piece Pr p R Nprev 1 = mainPiece Pr p R Nprev := by rfl
  rw [hp]
  simp only [mainPiece, Layer.Pres2.smulTime, Analysis.Pres.smulFun, Layer.solOp,
      Layer.solOpPair]
  have hom : ∀ y, (BoussinesqBlowup.Layer.seedMode Pr p).om.coef l q B.tIn y = 0 := fun y ↦ by
    simp [BoussinesqBlowup.Layer.seedMode, Analysis.Pres.coef, Analysis.Pres.zero]
  rw [hom, zero_div, zero_smul, add_zero, ContinuousLinearMap.map_smul]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- The `sin` slot of the first piece's vorticity vanishes and its envelopes have zero derivative at
the node. -/
private theorem prop49_iv_vort_ring_s_asm_5_aux_main1_node (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (l : ℕ) (q : Fin 2) (t : ℝ) :
    (piece Pr p R Nprev 1).om.g l 1 t = (fun _ ↦ 0) ∧
    HasFDerivAt ((piece Pr p R Nprev 1).om.g l q t) (0 : R2 →L[ℝ] ℝ) 0 := by
  have hform : (piece Pr p R Nprev 1).om.g l q t = fun x ↦
      (ramp Pr B Nprev t * (B.nu κ p.N * l) * R.Rhat t B.tIn (e 0) 1) *
        (BoussinesqBlowup.Layer.seedMode Pr p).th.coef l q B.tIn (R.backLabel t B.tIn x) :=
    funext (piece_one_om_coef Pr p R Nprev l q t)
  refine ⟨?_, ?_⟩
  · funext x
    rw [piece_one_om_coef]
    simp [BoussinesqBlowup.Layer.seedMode, Analysis.Pres.coef]
  · rw [hform]
    by_cases h : l ≤ 1 ∧ l = 1 ∧ q = 0
    · obtain ⟨_, h2, h3⟩ := h
      have hc : ∀ y, (BoussinesqBlowup.Layer.seedMode Pr p).th.coef l q B.tIn y =
          -(p.thetaSeed * Pr.f (p.ell⁻¹ • y)) :=
        fun y ↦ by
        simp [BoussinesqBlowup.Layer.seedMode, Analysis.Pres.coef, h2, h3]
      simp_rw [hc]
      have hf := prop49_iv_vort_ring_s_asm_5_aux_seedFlat Pr p.ell (R.Phi B.tIn t)
      have h2' : HasFDerivAt (fun x : R2 ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x)))
          (-(p.thetaSeed • (0 : R2 →L[ℝ] ℝ))) 0 := by fun_prop
      simpa using h2'.const_mul (ramp Pr B Nprev t * (B.nu κ p.N * l) * R.Rhat t B.tIn (e 0) 1)
    · have hc : ∀ y, (BoussinesqBlowup.Layer.seedMode Pr p).th.coef l q B.tIn y = 0 := fun y ↦ by
        dsimp only [BoussinesqBlowup.Layer.seedMode, Analysis.Pres.coef]
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ h
        · rfl
        · rfl
      simp_rw [hc, mul_zero]
      exact hasFDerivAt_const _ _

/-- Piece 0 has zero vorticity envelopes. -/
private theorem prop49_iv_vort_ring_s_asm_5_aux_piece0 (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (l : ℕ) (q : Fin 2) (t : ℝ) :
    (piece Pr p R Nprev 0).om.g l q t = fun _ ↦ 0 := by rfl

/-- Core bound on the vorticity gradient of the layer at the node, from bounds on the envelopes of
the pieces at the node and the correction coefficient. -/
private theorem prop49_iv_vort_ring_s_asm_5_aux_core (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (χ₀ : R2 → ℝ)
    (hχ : ContDiff ℝ 1 χ₀)
    (t : ℝ) (hX0 : R.X t 0 = 0) (hXd : DifferentiableAt ℝ (R.X t) 0)
    (hsm : ∀ j, 1 ≤ j → ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ 1 ((piece Pr p R Nprev j).om.g l q t))
    (hL : ∀ j, 1 ≤ j → (piece Pr p R Nprev j).om.L ≤ 2 ^ j)
    {E1 E0 Ξ : ℝ} (hE1 : 0 ≤ E1) (hE0 : 0 ≤ E0) (hΞ : ‖R.xiN t‖ ≤ Ξ) (hNpos : 0 ≤ p.N)
    (hsup : ∀ j, 2 ≤ j → j ≤ p.M → ∀ (l : ℕ) (q : Fin 2) (i : Fin 2),
      |pd i ((piece Pr p R Nprev j).om.g l q t) 0| ≤ l * E1)
    (hnode : ∀ j, 2 ≤ j → j ≤ p.M → ∀ (l : ℕ), |(piece Pr p R Nprev j).om.g l 1 t 0| ≤ l * E0) :
    ‖Layer.siteGrad (omegaLayerR Pr p R Nprev χ₀ t)‖ ≤
      2 * (p.M * ((2 ^ p.M + 1) * (2 * (2 ^ p.M * (E1 + E0 * (p.N * 2 ^ p.M * Ξ)))))) +
        |corrCoeffN Pr p R Nprev t| * (|pd 0 χ₀ 0| + |pd 1 χ₀ 0|) := by
  have hXlin : ∀ i : Fin 2, fderiv ℝ (R.X t) 0 (e i) = R.xiN t i := by
    intro i
    fin_cases i
    · exact (Layer.fderiv_poly_eval_zero_e (R.Xt t)).1
    · exact (Layer.fderiv_poly_eval_zero_e (R.Xt t)).2
  have hξi : ∀ i : Fin 2, |R.xiN t i| ≤ Ξ := fun i ↦
    by
    have h := PiLp.norm_apply_le (R.xiN t) i
    rw [Real.norm_eq_abs] at h
    exact h.trans hΞ
  have hgdiff : ∀ (j l : ℕ) (q : Fin 2),
      DifferentiableAt ℝ ((piece Pr p R Nprev j).om.g l q t) 0 := by
    intro j l q
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; rw [prop49_iv_vort_ring_s_asm_5_aux_piece0]; exact differentiableAt_const _
    · exact ((hsm j hj l q).differentiable (by norm_num)).differentiableAt
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℕ → Fin 2 → (R2 →L[ℝ] ℝ), ∀ j l q, D j l q =
      Real.cos (Analysis.slotPhase q) • fderiv ℝ ((piece Pr p R Nprev j).om.g l q t) 0 -
        ((piece Pr p R Nprev j).om.g l q t 0 * Real.sin (Analysis.slotPhase q) * (p.N * l)) •
          fderiv ℝ (R.X t) 0 :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  have hpk : ∀ (j l : ℕ) (q : Fin 2), HasFDerivAt
      (fun x ↦ (piece Pr p R Nprev j).om.g l q t x * Real.cos (Layer.Pres2.phase R.X p.N l q t x))
        (D j l q) 0 := by
    intro j l q
    rw [hD]
    exact prop49_iv_vort_ring_s_asm_5_aux_packetDeriv (hgdiff j l q).hasFDerivAt hXd.hasFDerivAt hX0
  have hreal : ∀ j, HasFDerivAt (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t)
      (∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∑ q : Fin 2, D j l q) 0 := by
    intro j
    unfold Layer.Pres2.realOm
    exact HasFDerivAt.fun_sum fun l _ ↦ HasFDerivAt.fun_sum fun q _ ↦ hpk j l q
  have hpieces : HasFDerivAt (omegaPiecesR Pr p R Nprev t)
      (∑ k ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (k + 1)).om.L + 1),
        ∑ q : Fin 2,
        D (k + 1) l q) 0 := by
    unfold omegaPiecesR omUpTo
    exact HasFDerivAt.fun_sum fun k _ ↦ hreal (k + 1)
  have hχd : HasFDerivAt χ₀ (fderiv ℝ χ₀ 0) 0 :=
    ((hχ.differentiable (by norm_num)).differentiableAt).hasFDerivAt
  have hlayer : HasFDerivAt (omegaLayerR Pr p R Nprev χ₀ t)
      ((∑ k ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (k + 1)).om.L + 1),
        ∑ q : Fin 2,
        D (k + 1) l q) + corrCoeffN Pr p R Nprev t • fderiv ℝ χ₀ 0) 0 := by
    unfold omegaLayerR omegaCorrected corrCoeffN
    exact hpieces.add (hχd.const_mul _)
  have hpd : ∀ i : Fin 2, pd i (omegaLayerR Pr p R Nprev χ₀ t) 0 =
      (∑ k ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (k + 1)).om.L + 1),
        ∑ q : Fin 2,
        D (k + 1) l q (e i)) + corrCoeffN Pr p R Nprev t * pd i χ₀ 0 := by
    intro i
    unfold pd
    rw [hlayer.fderiv]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul]
  have hΞ0 : 0 ≤ Ξ := (norm_nonneg _).trans hΞ
  have hterm : ∀ (i : Fin 2), ∀ k ∈ Finset.range p.M,
      ∀ l ∈ Finset.range ((piece Pr p R Nprev (k + 1)).om.L + 1),
      ∀ q : Fin 2, |D (k + 1) l q (e i)| ≤ 2 ^ p.M * (E1 + E0 * (p.N * 2 ^ p.M * Ξ)) := by
    intro i k hk l hl q
    obtain ⟨j, hjdef⟩ : ∃ j, j = k + 1 := ⟨_, rfl⟩
    rw [← hjdef] at hl ⊢
    have hjM : j ≤ p.M := by have := Finset.mem_range.mp hk; omega
    have hj1 : 1 ≤ j := by omega
    have hRHS0 : 0 ≤ 2 ^ p.M * (E1 + E0 * (p.N * 2 ^ p.M * Ξ)) := by positivity
    have hval : D j l q (e i) =
        Real.cos (Analysis.slotPhase q) * pd i ((piece Pr p R Nprev j).om.g l q t) 0 -
        (piece Pr p R Nprev j).om.g l q t 0 * Real.sin (Analysis.slotPhase q) * (p.N * l) *
          R.xiN t i := by
      rw [hD]
      simp only [sub_apply, smul_apply, smul_eq_mul, hXlin, pd]
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · have hzero : D j l q (e i) = 0 := by
        rw [hval]
        obtain rfl : j = 1 := by omega
        · obtain ⟨h1, h2⟩ := prop49_iv_vort_ring_s_asm_5_aux_main1_node Pr p R Nprev l q t
          have hpd0 : pd i ((piece Pr p R Nprev 1).om.g l q t) 0 = 0 := by
            unfold pd; rw [h2.fderiv]; rfl
          rw [hpd0, mul_zero, zero_sub, neg_eq_zero]
          fin_cases q
          · simp [Analysis.slotPhase]
          · have : (piece Pr p R Nprev 1).om.g l 1 t 0 = 0 := by rw [h1]
            simp [this]
      rw [hzero, abs_zero]; exact hRHS0
    · have hlL : (l : ℝ) ≤ 2 ^ p.M := by
        have h1 : l ≤ (piece Pr p R Nprev j).om.L := by have := Finset.mem_range.mp hl; omega
        have h2 := hL j (by omega)
        have h3 : (2 : ℕ) ^ j ≤ 2 ^ p.M := Nat.pow_le_pow_right (by norm_num) hjM
        exact_mod_cast h1.trans (h2.trans h3)
      have hA : |Real.cos (Analysis.slotPhase q) * pd i ((piece Pr p R Nprev j).om.g l q t) 0| ≤
          2 ^ p.M * E1 := by
        rw [abs_mul]
        calc |Real.cos (Analysis.slotPhase q)| * |pd i ((piece Pr p R Nprev j).om.g l q t) 0|
            ≤ 1 * (l * E1) := mul_le_mul (Real.abs_cos_le_one _) (hsup j hj2 hjM l q i)
              (abs_nonneg _) zero_le_one
          _ ≤ 2 ^ p.M * E1 := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hlL hE1
      have hBq : |(piece Pr p R Nprev j).om.g l q t 0 * Real.sin (Analysis.slotPhase q) *
          (p.N * l) * R.xiN t i| ≤
          2 ^ p.M * (E0 * (p.N * 2 ^ p.M * Ξ)) := by
        fin_cases q
        · simp only [Fin.zero_eta, Fin.isValue, Analysis.slotPhase, CharP.cast_eq_zero, zero_mul,
              sin_zero, mul_zero, abs_zero, Nat.ofNat_pos, pow_pos,
              mul_nonneg_iff_of_pos_left]; positivity
        · have hg0 := hnode j hj2 hjM l
          have hs : |Real.sin (Analysis.slotPhase 1)| ≤ 1 := Real.abs_sin_le_one _
          rw [abs_mul, abs_mul, abs_mul]
          have hξ := hξi i
          have hNl : |p.N * (l : ℝ)| ≤ p.N * 2 ^ p.M := by
            rw [abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left hlL hNpos
          calc |(piece Pr p R Nprev j).om.g l 1 t 0| * |Real.sin (Analysis.slotPhase 1)| * |p.N *
                (l : ℝ)| * |R.xiN t i|
              ≤ (l * E0) * 1 * (p.N * 2 ^ p.M) * Ξ := by
                apply mul_le_mul (mul_le_mul (mul_le_mul hg0 hs (abs_nonneg _) (by positivity))
                    hNl (abs_nonneg _)
                  (by positivity)) hξ (abs_nonneg _) (by positivity)
            _ ≤ (2 ^ p.M * E0) * 1 * (p.N * 2 ^ p.M) * Ξ := by gcongr
            _ = 2 ^ p.M * (E0 * (p.N * 2 ^ p.M * Ξ)) := by ring
      rw [hval]
      calc _ ≤ |Real.cos (Analysis.slotPhase q) * pd i ((piece Pr p R Nprev j).om.g l q t) 0| +
            |(piece Pr p R Nprev j).om.g l q t 0 * Real.sin (Analysis.slotPhase q) * (p.N * l) *
                R.xiN t i| := abs_sub _ _
        _ ≤ 2 ^ p.M * E1 + 2 ^ p.M * (E0 * (p.N * 2 ^ p.M * Ξ)) := add_le_add hA hBq
        _ = _ := by ring
  have hsum : ∀ i : Fin 2,
      |∑ k ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (k + 1)).om.L + 1),
        ∑ q : Fin 2,
        D (k + 1) l q (e i)| ≤ p.M *
          ((2 ^ p.M + 1) * (2 * (2 ^ p.M * (E1 + E0 * (p.N * 2 ^ p.M * Ξ))))) := by
    intro i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hj : ∀ k ∈ Finset.range p.M,
        |∑ l ∈ Finset.range ((piece Pr p R Nprev (k + 1)).om.L + 1), ∑ q : Fin 2,
          D (k + 1) l q (e i)| ≤
          (2 ^ p.M + 1) * (2 * (2 ^ p.M * (E1 + E0 * (p.N * 2 ^ p.M * Ξ)))) := by
      intro k hk
      have hkM : k + 1 ≤ p.M := by have := Finset.mem_range.mp hk; omega
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hl : ∀ l ∈ Finset.range ((piece Pr p R Nprev (k + 1)).om.L + 1),
          |∑ q : Fin 2, D (k + 1) l q (e i)| ≤ 2 * (2 ^ p.M * (E1 + E0 * (p.N * 2 ^ p.M * Ξ))) := by
        intro l hl
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ q : Fin 2, |D (k + 1) l q (e i)| ≤ ∑ _q : Fin 2,
              2 ^ p.M * (E1 + E0 * (p.N * 2 ^ p.M * Ξ)) :=
              Finset.sum_le_sum fun q _ ↦ hterm i k hk l hl q
          _ = _ := by simp [two_mul]
      refine (Finset.sum_le_sum hl).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcard : ((piece Pr p R Nprev (k + 1)).om.L + 1 : ℕ) ≤ 2 ^ p.M + 1 := by
        have := hL (k + 1) (by omega)
        have h3 : (2 : ℕ) ^ (k + 1) ≤ 2 ^ p.M := Nat.pow_le_pow_right (by norm_num) hkM
        omega
      have : ((piece Pr p R Nprev (k + 1)).om.L + 1 : ℕ) ≤ (2 ^ p.M + 1 : ℝ) := by
        exact_mod_cast hcard
      push_cast at this ⊢
      exact mul_le_mul_of_nonneg_right this (by positivity)
    refine (Finset.sum_le_sum hj).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (Layer.norm_siteGrad_le _).trans ?_
  rw [hpd 0, hpd 1]
  have h0 := hsum 0
  have h1 := hsum 1
  have hc0 : |corrCoeffN Pr p R Nprev t * pd 0 χ₀ 0| = |corrCoeffN Pr p R Nprev t| * |pd 0 χ₀ 0| :=
    abs_mul _ _
  have hc1 : |corrCoeffN Pr p R Nprev t * pd 1 χ₀ 0| = |corrCoeffN Pr p R Nprev t| * |pd 1 χ₀ 0| :=
    abs_mul _ _
  calc _ ≤ (|∑ k ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (k + 1)).om.L + 1),
      ∑ q : Fin 2,
        D (k + 1) l q (e 0)| + |corrCoeffN Pr p R Nprev t * pd 0 χ₀ 0|) +
      (|∑ k ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (k + 1)).om.L + 1),
        ∑ q : Fin 2,
        D (k + 1) l q (e 1)| + |corrCoeffN Pr p R Nprev t * pd 1 χ₀ 0|) := add_le_add (abs_add_le _
          _) (abs_add_le _ _)
    _ ≤ _ := by linarith

/-- `sqrt κ N ^ (2β) ≤ 2 σ N ^ (3β/2)` when `Θ ≥ N ^ (-1 + β)` and the wave vector has size at least
`N / 2`. -/
private theorem prop49_iv_vort_ring_s_asm_5_aux_sigma {κ N β Θ ξn A σ : ℝ} (hκ : 0 ≤ κ) (hN : 0 < N)
    (hΘ : N ^ (-1 + β) ≤ Θ) (hξ : 1 / 2 ≤ ξn) (hA : A = |Θ| * (N * ξn))
    (hσ : σ = Real.sqrt (κ * A)) :
    Real.sqrt κ * N ^ (2 * β) ≤ 2 * σ * N ^ (3 * β / 2) := by
  have hΘpos : 0 < Θ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hΘ
  have hNb : 0 < N ^ β := Real.rpow_pos_of_pos hN _
  have hA' : N ^ β * ξn ≤ A := by
    have heq : N ^ β * ξn = N ^ (-1 + β) * (N * ξn) := by cas
    rw [hA, abs_of_pos hΘpos, heq]
    exact mul_le_mul_of_nonneg_right hΘ (by nlinarith)
  have hκN : κ * N ^ β ≤ 2 * (κ * A) := by
    have h1 : κ * (N ^ β * ξn) ≤ κ * A := mul_le_mul_of_nonneg_left hA' hκ
    nlinarith [mul_nonneg hκ hNb.le]
  have h1 : Real.sqrt (κ * N ^ β) ≤ Real.sqrt (2 * (κ * A)) := Real.sqrt_le_sqrt hκN
  have h2 : Real.sqrt (2 * (κ * A)) = Real.sqrt 2 * σ := by rw [hσ, Real.sqrt_mul (by norm_num)]
  have h3 : Real.sqrt 2 ≤ 2 := by norm_num
  have hσ0 : 0 ≤ σ := by rw [hσ]; exact Real.sqrt_nonneg _
  have h4 : Real.sqrt (κ * N ^ β) = Real.sqrt κ * N ^ (β / 2) := by
    rw [Real.sqrt_mul hκ, Real.sqrt_eq_rpow (N ^ β), ← Real.rpow_mul hN.le]
    ring_nf
  have h5 : N ^ (2 * β) = N ^ (β / 2) * N ^ (3 * β / 2) := by cas
  rw [h5, ← mul_assoc, ← h4]
  have h6 := Real.rpow_nonneg hN.le (3 * β / 2)
  calc Real.sqrt (κ * N ^ β) * N ^ (3 * β / 2) ≤ (Real.sqrt 2 * σ) * N ^ (3 * β / 2) :=
        mul_le_mul_of_nonneg_right (h1.trans h2.le) h6
    _ ≤ (2 * σ) * N ^ (3 * β / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hσ0) h6
    _ = _ := by ring

/-- Once the ramp is on and the growth exponent has been read off, `Θ(T) ≥ θ_park`. -/
private theorem prop49_iv_vort_ring_s_asm_5_aux_thetaT {g : RingGeom} (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev T : ℝ) (hN : 0 < Nprev)
    (hramp : B.tIn + Nprev⁻¹ ≤ T) (hΛ : ReadsOffLambdaR p R T) :
    p.thetaPark ≤ R.Theta (ramp Pr B Nprev) p.thetaSeed T := by
  have hNpos : 0 < p.N := p.N_pos
  have hmb : (p.m0 : ℝ) + p.β ≠ 0 := by have := p.β_pos; positivity
  have hexp : p.N ^ ((p.m0 : ℝ) + p.β) = Real.exp p.Λ := by
    unfold Layer.LayerParams.N
    rw [← Real.exp_mul, div_mul_cancel₀ _ hmb]
  have hΛlo : Real.exp p.Λ ≤ R.growth T := by
    exact hΛ
  have hseed0 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hpark : p.thetaPark = p.thetaSeed * Real.exp p.Λ := by
    rw [← hexp, Layer.thetaSeed_eq, mul_assoc, ← Real.rpow_add hNpos, neg_add_cancel,
        Real.rpow_zero, mul_one]
  have hw : ramp Pr B Nprev T = 1 := (Layer.ramp_flat Pr B.toBackground Nprev hN T).2 hramp
  unfold NodeRecipeKin.Theta
  rw [hw, one_mul, hpark]
  exact mul_le_mul_of_nonneg_left hΛlo hseed0

/-- The vorticity gradient of the layer at the node is at most `C (log N) ^ C σ_next N ^ (3β/2)`. -/
theorem norm_siteGrad_omegaLayerR_le (g : RingGeom) (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg)
    (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const)
      (Nprev tv T δ : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → HabSelDip R tv T δ → ReadsOffLambdaR p R T →
      B.tIn + Nprev⁻¹ ≤ T → T ≤ B.τ →
      ∀ t ∈ Icc B.tIn B.τ,
        ‖Layer.siteGrad (omegaLayerR Pr p R Nprev χ₀ t)‖ ≤
          C * Real.log p.N ^ C * sigmaNext κ Pr p R Nprev T * p.N ^ (3 * p.β / 2) := by
  classical
  obtain ⟨N₁, h47⟩ := envBound_recipe_ring g Pr β Cg hCg
  obtain ⟨N₂, hnc⟩ := node_column_ring_s_asm_5_aux_main g Pr β Cg
  obtain ⟨N₃, hcorr⟩ := corrector_small_N g Pr β Cg hCg 0
  have hsm := piece_smooth_ring Pr β Cg
  have h47' : ∀ j : ℕ, ∃ C : ℝ, 1 ≤ j → ∀ (p : Layer.LayerParams), p.β = β → N₁ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt (pieces Pr p R Nprev) p κ B R C j 1 t := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨C, hC⟩ := h47 1 j hj; exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose Ce hCe using h47'
  have hnc' : ∀ j : ℕ, ∃ C : ℝ, 2 ≤ j → ∀ (p : Layer.LayerParams), p.β = β → N₂ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        |(piece Pr p R Nprev j).th.g l q t 0| ≤ C * Real.log p.N ^ C * envScale p R 1 t *
            p.N ^ (-1 + p.β) ∧
        |(piece Pr p R Nprev j).om.g l q t 0| ≤
          B.nu κ p.N * l * (C * Real.log p.N ^ C * envScale p R 1 t * p.N ^ (-1 + p.β)) := by
    intro j
    by_cases hj : 2 ≤ j
    · obtain ⟨C, hC⟩ := hnc j hj; exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose Cn hCn using hnc'
  obtain ⟨Mβ, hMβ⟩ : ∃ Mβ : ℕ, Mβ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = 1 + ∑ j ∈ Finset.range (Mβ + 2), |Ce j| := ⟨_, rfl⟩
  obtain ⟨Cns, hCns⟩ : ∃ Cns : ℝ, Cns = 1 + ∑ j ∈ Finset.range (Mβ + 2), |Cn j| := ⟨_, rfl⟩
  have hCs1 : 1 ≤ Cs := by
    rw [hCs]; linarith [Finset.sum_nonneg
        (fun j (_ : j ∈ Finset.range (Mβ + 2)) ↦ abs_nonneg (Ce j))]
  have hCns1 : 1 ≤ Cns := by
    rw [hCns]; linarith [Finset.sum_nonneg
        (fun j (_ : j ∈ Finset.range (Mβ + 2)) ↦ abs_nonneg (Cn j))]
  have hCej : ∀ j ≤ Mβ + 1, Ce j ≤ Cs := by
    intro j hj
    have : |Ce j| ≤ ∑ j ∈ Finset.range (Mβ + 2), |Ce j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (Ce j)) (Finset.mem_range.mpr (by omega))
    rw [hCs]; linarith [le_abs_self (Ce j)]
  have hCnj : ∀ j ≤ Mβ + 1, Cn j ≤ Cns := by
    intro j hj
    have : |Cn j| ≤ ∑ j ∈ Finset.range (Mβ + 2), |Cn j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (Cn j)) (Finset.mem_range.mpr (by omega))
    rw [hCns]; linarith [le_abs_self (Cn j)]
  obtain ⟨Dχ, hDχ⟩ : ∃ Dχ : ℝ, Dχ = |pd 0 χ₀ 0| + |pd 1 χ₀ 0| := ⟨_, rfl⟩
  have hDχ0 : 0 ≤ Dχ := by rw [hDχ]; positivity
  obtain ⟨Ktot, hKtot⟩ : ∃ Ktot : ℝ,
      Ktot = 2 * (Mβ * ((2 ^ Mβ + 1) * (2 * (2 ^ Mβ * (64 * Cs + 64 * Cns * 2 ^ Mβ))))) + 64 * Dχ :=
        ⟨_, rfl⟩
  have hKtot0 : 0 ≤ Ktot := by rw [hKtot]; positivity
  obtain ⟨Cfin, hCfin⟩ : ∃ Cfin : ℝ, Cfin = max (2 * Ktot) (Cs + Cns + Cg) := ⟨_, rfl⟩
  refine ⟨max (max N₁ N₂) N₃, Cfin, ?_⟩
  intro p hpβ hpN κ B R K Nprev tv T δ hH hA _ hΛ hramp hT t ht
  have hG := hH.gauge
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpN
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpN
  have hN₃ : N₃ ≤ p.N := le_trans (le_max_right _ _) hpN
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hβpos : 0 < p.β := p.β_pos
  have hPH := hH.phase t ht
  have hPHT :=
    hH.phase T ⟨le_trans (by linarith [inv_nonneg.mpr (zero_le_one.trans hG.Nprev.1)]) hramp, hT⟩
  have hX0 : R.X t 0 = 0 := hPH.hx.zero
  have hXs : ContDiff ℝ (⊤ : ℕ∞) (R.X t) := contDiff_of_phaseHypRing _ _ _ _ _ hPH.hx
  have hXd : DifferentiableAt ℝ (R.X t) 0 := (hXs.differentiable (by simp)).differentiableAt
  have hξt : ‖R.xiN t‖ ≤ p.gammaStar := by rw [← gradSize_X_zero R t]; exact hPH.hx.grad_upper
  have hξT : 1 / 2 ≤ ‖R.xiN T‖ := by
    rw [← gradSize_X_zero R T]
    refine le_trans ?_ hPHT.hx.grad_lower
    rw [show (1 : ℝ)/2 = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hγ : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  obtain ⟨hgr0, hgr⟩ := hA t ht
  have hTh0 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hν0 : 0 ≤ B.nu κ p.N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hgT : R.growth t * p.thetaSeed ≤ 64 * p.N ^ (-1 + p.β) := by
    have hpark0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
    have h64 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by linarith
    simpa [Layer.LayerParams.thetaPark] using h64
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℝ, E1 = Cs * Real.log p.N ^ Cs *
      (B.nu κ p.N * (64 * p.N ^ (-1 + p.β)) * p.N ^ (-p.β) * p.N ^ (2 * p.β)) := ⟨_, rfl⟩
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ, E0 = Cns * Real.log p.N ^ Cns *
      (B.nu κ p.N * (64 * p.N ^ (-1 + p.β)) * p.N ^ (-1 + p.β)) := ⟨_, rfl⟩
  have hE1nn : 0 ≤ E1 := by rw [hE1]; positivity
  have hE0nn : 0 ≤ E0 := by rw [hE0]; positivity
  have hsup : ∀ j, 2 ≤ j → j ≤ p.M → ∀ (l : ℕ) (q : Fin 2) (i : Fin 2),
      |pd i ((piece Pr p R Nprev j).om.g l q t) 0| ≤ l * E1 := by
    intro j hj2 hjM l q i
    have henv := ((hCe j (by omega) p hpβ hN₁ R K Nprev hH hA (by omega) t ht) l q).2
    simp only [pieces] at henv
    have hscale : envScale p R j t ≤ (64 * p.N ^ (-1 + p.β)) * p.N ^ (-p.β) := by
      unfold envScale
      have h1 : p.N ^ (-(p.β * ((j : ℝ) - 1))) ≤ p.N ^ (-p.β) := by
        apply Real.rpow_le_rpow_of_exponent_le hN1
        have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
        nlinarith
      exact mul_le_mul hgT h1 (Real.rpow_nonneg hNpos.le _) (by positivity)
    have hle : B.nu κ p.N * l * (Ce j * Real.log p.N ^ Ce j * envScale p R j t * Layer.lamPow p 1) ≤
        l * E1 := by
      rw [hE1]
      unfold Layer.lamPow
      have h1 : Ce j * Real.log p.N ^ Ce j * envScale p R j t ≤
          Cs * Real.log p.N ^ Cs * envScale p R j t :=
        Layer.mul_rpow_mul_le_of_le (hCej j (by omega)) (by linarith) hlog1
          (by unfold envScale; positivity)
      have h2 : Cs * Real.log p.N ^ Cs * envScale p R j t ≤
          Cs * Real.log p.N ^ Cs * ((64 * p.N ^ (-1 + p.β)) * p.N ^ (-p.β)) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      have h3 := mul_le_mul_of_nonneg_right (h1.trans h2)
          (Real.rpow_nonneg hNpos.le (2 * p.β * (1 : ℕ)))
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hν0 (Nat.cast_nonneg l))
      simp only [Nat.cast_one, mul_one] at h4 ⊢
      refine h4.trans (le_of_eq ?_)
      ring
    have hcn : Analysis.cnorm 1 ((piece Pr p R Nprev j).om.g l q t) ≤ ENNReal.ofReal (l * E1) :=
      henv.trans (ENNReal.ofReal_le_ofReal hle)
    have hw : |iteratedPartialDeriv [i] ((piece Pr p R Nprev j).om.g l q t) 0| ≤ l * E1 :=
      Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) hcn _ (by simp) 0
    simpa [iteratedPartialDeriv_word, PDE.partialDeriv, pd, e] using hw
  have hnode : ∀ j, 2 ≤ j → j ≤ p.M →
      ∀ (l : ℕ), |(piece Pr p R Nprev j).om.g l 1 t 0| ≤ l * E0 := by
    intro j hj2 hjM l
    have h := ((hCn j hj2 p hpβ hN₂ R K Nprev hH hA (by omega) t ht) l 1).2
    refine h.trans ?_
    rw [hE0]
    have hscale : envScale p R 1 t ≤ 64 * p.N ^ (-1 + p.β) := by
      unfold envScale; simpa using hgT
    have h1 : Cn j * Real.log p.N ^ Cn j * envScale p R 1 t ≤
        Cns * Real.log p.N ^ Cns * envScale p R 1 t :=
      Layer.mul_rpow_mul_le_of_le (hCnj j (by omega)) (by linarith) hlog1
        (by unfold envScale; positivity)
    have h2 : Cns * Real.log p.N ^ Cns * envScale p R 1 t ≤
        Cns * Real.log p.N ^ Cns * (64 * p.N ^ (-1 + p.β)) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg hNpos.le (-1 + p.β))
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hν0 (Nat.cast_nonneg l))
    refine h4.trans (le_of_eq ?_)
    ring
  have hsm1 : ∀ j, 1 ≤ j → ∀ (l : ℕ) (q : Fin 2),
      ContDiff ℝ 1 ((piece Pr p R Nprev j).om.g l q t) :=
    fun j hj l q ↦ ((hsm p hpβ R K Nprev hH j hj t ht l q).2.1.1).of_le (by exact_mod_cast le_top)
  have hL : ∀ j, 1 ≤ j → (piece Pr p R Nprev j).om.L ≤ 2 ^ j :=
    fun j hj ↦ (piece_bands_ring Pr p R Nprev j hj).2.1
  have hcore := prop49_iv_vort_ring_s_asm_5_aux_core Pr p R Nprev χ₀
      (hχ.smooth.of_le (by exact_mod_cast le_top))
    t hX0 hXd hsm1 hL hE1nn hE0nn hξt hNpos.le hsup hnode
  have hc : |corrCoeffN Pr p R Nprev t| ≤ B.nu κ p.N * (64 * p.N ^ (-1 + p.β)) := by
    have h := (hcorr p hpβ hN₃ R K Nprev hH hA t ht).1
    simp only [CharP.cast_eq_zero, neg_zero, Real.rpow_zero, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hgT hν0)
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hsq : Real.sqrt (κ / B.Aflat) ≤ Real.sqrt κ := by
    apply Real.sqrt_le_sqrt
    exact div_le_self hG.kappa.1.le hG.Aflat.1
  have hpow1 : p.N * p.N ^ (-1 + p.β) * p.N ^ (-p.β) * p.N ^ (2 * p.β) = p.N ^ (2 * p.β) := by
    nth_rewrite 1 [← Real.rpow_one p.N]
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1; ring
  have hpow2 : p.N * p.N ^ (-1 + p.β) * p.N ^ (-1 + p.β) * p.N = p.N ^ (2 * p.β) := by
    nth_rewrite 1 [← Real.rpow_one p.N]
    nth_rewrite 4 [← Real.rpow_one p.N]
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1; ring
  have hpow3 : p.N * p.N ^ (-1 + p.β) ≤ p.N ^ (2 * p.β) := by
    nth_rewrite 1 [← Real.rpow_one p.N]
    rw [← Real.rpow_add hNpos]
    apply Real.rpow_le_rpow_of_exponent_le hN1; linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = Real.sqrt (κ / B.Aflat) * p.N ^ (2 * p.β) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨Lt, hLt⟩ : ∃ Lt : ℝ, Lt = Real.log p.N ^ (Cs + Cns + Cg) := ⟨_, rfl⟩
  have hLt1 : 1 ≤ Lt := by rw [hLt]; exact Real.one_le_rpow hlog1 (by linarith)
  have hLCs : Real.log p.N ^ Cs ≤ Lt := by
    rw [hLt]; exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
  have hLCns : Real.log p.N ^ Cns * p.gammaStar ≤ Lt := by
    have h1 : p.gammaStar ≤ Real.log p.N ^ Cg := hγ
    calc Real.log p.N ^ Cns * p.gammaStar ≤ Real.log p.N ^ Cns * Real.log p.N ^ Cg :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hlog0 _)
      _ = Real.log p.N ^ (Cns + Cg) := by rw [← Real.rpow_add (by linarith)]
      _ ≤ Lt := by rw [hLt]; exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
  have hE1le : E1 ≤ 64 * Cs * Lt * W := by
    have : E1 = 64 * Cs * Real.log p.N ^ Cs * W := by
      rw [hE1, hW, hν]
      calc Cs * Real.log p.N ^ Cs *
            (p.N * Real.sqrt (κ / B.Aflat) * (64 * p.N ^ (-1 + p.β)) * p.N ^
              (-p.β) * p.N ^ (2 * p.β))
          = 64 * Cs * Real.log p.N ^ Cs * (Real.sqrt (κ / B.Aflat) *
              (p.N * p.N ^ (-1 + p.β) * p.N ^ (-p.β) * p.N ^ (2 * p.β))) := by ring
        _ = _ := by rw [hpow1]
    rw [this]
    have h2 : 0 ≤ 64 * Cs := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLCs h2) hW0
  have hE0le : E0 * (p.N * 2 ^ p.M * p.gammaStar) ≤ 64 * 2 ^ Mβ * Cns * Lt * W := by
    have : E0 * (p.N * 2 ^ p.M * p.gammaStar) =
        64 * 2 ^ Mβ * Cns * (Real.log p.N ^ Cns * p.gammaStar) * W := by
      rw [hE0, hW, hν, hM]
      calc Cns * Real.log p.N ^ Cns *
            (p.N * Real.sqrt (κ / B.Aflat) * (64 * p.N ^ (-1 + p.β)) * p.N ^ (-1 + p.β)) *
            (p.N * 2 ^ Mβ * p.gammaStar)
          = 64 * 2 ^ Mβ * Cns * (Real.log p.N ^ Cns * p.gammaStar) * (Real.sqrt (κ / B.Aflat) *
              (p.N * p.N ^ (-1 + p.β) * p.N ^ (-1 + p.β) * p.N)) := by ring
        _ = _ := by rw [hpow2]
    rw [this]
    have h0 : 0 ≤ 64 * 2 ^ Mβ * Cns := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLCns h0) hW0
  have hcle : |corrCoeffN Pr p R Nprev t| * (|pd 0 χ₀ 0| + |pd 1 χ₀ 0|) ≤ 64 * Dχ * Lt * W := by
    rw [← hDχ]
    have h1 : |corrCoeffN Pr p R Nprev t| ≤ 64 * W := by
      refine hc.trans ?_
      rw [hν, hW]
      calc p.N * Real.sqrt (κ / B.Aflat) * (64 * p.N ^ (-1 + p.β))
          = 64 * (Real.sqrt (κ / B.Aflat) * (p.N * p.N ^ (-1 + p.β))) := by ring
        _ ≤ 64 * (Real.sqrt (κ / B.Aflat) * p.N ^ (2 * p.β)) := by gcongr
    calc |corrCoeffN Pr p R Nprev t| * Dχ ≤ 64 * W * Dχ := mul_le_mul_of_nonneg_right h1 hDχ0
      _ = 64 * Dχ * 1 * W := by ring
      _ ≤ 64 * Dχ * Lt * W := by gcongr
  have hMcast : (p.M : ℝ) = Mβ := by rw [hM]
  have h2M : (2 : ℝ) ^ p.M = 2 ^ Mβ := by rw [hM]
  have htot : ‖Layer.siteGrad (omegaLayerR Pr p R Nprev χ₀ t)‖ ≤ Ktot * Lt * W := by
    refine hcore.trans ?_
    rw [hMcast, h2M]
    rw [h2M] at hE0le
    have hin : E1 + E0 * (p.N * 2 ^ Mβ * p.gammaStar) ≤ (64 * Cs + 64 * 2 ^ Mβ * Cns) * Lt * W := by
      linarith
    calc 2 *
          ((Mβ : ℝ) * ((2 ^ Mβ + 1) * (2 * (2 ^ Mβ * (E1 + E0 * (p.N * 2 ^ Mβ * p.gammaStar)))))) +
          |corrCoeffN Pr p R Nprev t| * (|pd 0 χ₀ 0| + |pd 1 χ₀ 0|)
        ≤ 2 *
              ((Mβ : ℝ) * ((2 ^ Mβ + 1) *
                (2 * (2 ^ Mβ * ((64 * Cs + 64 * 2 ^ Mβ * Cns) * Lt * W))))) +
          64 * Dχ * Lt * W := by gcongr
      _ = Ktot * Lt * W := by rw [hKtot]; ring
  have hThT := prop49_iv_vort_ring_s_asm_5_aux_thetaT Pr p R Nprev T
      (lt_of_lt_of_le one_pos hG.Nprev.1) hramp hΛ
  have hAg : R.Agrad p.N (ramp Pr B Nprev) p.thetaSeed T =
      |R.Theta (ramp Pr B Nprev) p.thetaSeed T| * (p.N * ‖R.xiN T‖) := by
    unfold NodeRecipeKin.Agrad NodeRecipeKin.xi
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
  have hσ := prop49_iv_vort_ring_s_asm_5_aux_sigma (σ := sigmaNext κ Pr p R Nprev T)
      hG.kappa.1.le hNpos
    (show p.N ^ (-1 + p.β) ≤ _ from hThT) hξT hAg rfl
  have hWle : W ≤ 2 * sigmaNext κ Pr p R Nprev T * p.N ^ (3 * p.β / 2) := by
    rw [hW]
    exact (mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hNpos.le _)).trans hσ
  have hσ0 : 0 ≤ sigmaNext κ Pr p R Nprev T := Real.sqrt_nonneg _
  have hLtC : Lt ≤ Real.log p.N ^ Cfin := by
    rw [hLt]; exact Real.rpow_le_rpow_of_exponent_le hlog1 (by rw [hCfin]; exact le_max_right _ _)
  have hKC : 2 * Ktot ≤ Cfin := by rw [hCfin]; exact le_max_left _ _
  calc ‖Layer.siteGrad (omegaLayerR Pr p R Nprev χ₀ t)‖ ≤ Ktot * Lt * W := htot
    _ ≤ Ktot * Lt * (2 * sigmaNext κ Pr p R Nprev T * p.N ^ (3 * p.β / 2)) :=
        mul_le_mul_of_nonneg_left hWle (mul_nonneg hKtot0 (by linarith))
    _ = (2 * Ktot) * Lt * (sigmaNext κ Pr p R Nprev T * p.N ^ (3 * p.β / 2)) := by ring
    _ ≤ Cfin * Real.log p.N ^ Cfin * (sigmaNext κ Pr p R Nprev T * p.N ^ (3 * p.β / 2)) := by
        apply mul_le_mul (mul_le_mul hKC hLtC (by linarith) (by linarith [hKtot0])) le_rfl
            (by positivity)
        exact mul_nonneg (by linarith [hKtot0]) (Real.rpow_nonneg hlog0 _)
    _ = _ := by ring

/-- Arithmetic comparing `N sqrt(κ / A) G N ^ (-2β)` with `96 sqrt(κ N ^ (-1 + β) N ξ) N ^ (-3β/2)`.
-/
theorem ivnd_s_lit3_5_aux_sigma {κ A G N ξ β : ℝ} (hκ : 0 ≤ κ) (hA : 1 ≤ A) (hG0 : 0 ≤ G)
    (hG : G ≤ 64 * N ^ (-1 + β)) (hξ : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ξ) (hN : 1 ≤ N) :
    N * Real.sqrt (κ / A) * G * N ^ (-(2 * β)) ≤ 96 * Real.sqrt (κ * (N ^ (-1 + β) * (N * ξ))) * N ^
      (-(3 * β / 2)) := by
  have hN0 : 0 < N := by linarith
  have hξhalf : 1 / 2 ≤ ξ := by
    refine le_trans ?_ hξ
    rw [Real.rpow_neg (by norm_num), le_inv_comm₀ (by norm_num) (by positivity)]
    have : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := by rw [Real.sqrt_eq_rpow]
    rw [this]
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsA : Real.sqrt (κ / A) ≤ Real.sqrt κ := Real.sqrt_le_sqrt (div_le_self hκ hA)
  have hNβ : N ^ (-1 + β) * N = N ^ β := by cas
  have hR : Real.sqrt κ * N ^ (β / 2) * Real.sqrt (1 / 2) ≤
      Real.sqrt (κ * (N ^ (-1 + β) * (N * ξ))) := by
    have hid : κ * (N ^ (-1 + β) * (N * ξ)) = κ * N ^ β * ξ := by rw [← hNβ]; ring
    rw [hid, Real.sqrt_mul (mul_nonneg hκ (Real.rpow_nonneg hN0.le _)), Real.sqrt_mul hκ,
      show Real.sqrt (N ^ β) = N ^
        (β / 2) by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; ring_nf]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hξhalf) (by positivity)
  have hhalf : (2 : ℝ) / 3 ≤ Real.sqrt (1 / 2) := by cega
  have hL : N * Real.sqrt (κ / A) * G * N ^ (-(2 * β)) ≤ 64 * Real.sqrt κ * (N ^ (-1 + β) * N) * N ^
      (-(2 * β)) := by
    have h1 : N * Real.sqrt (κ / A) * G ≤ N * Real.sqrt κ * (64 * N ^ (-1 + β)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsA hN0.le) hG hG0 (by positivity)
    calc N * Real.sqrt (κ / A) * G * N ^ (-(2 * β)) ≤ N * Real.sqrt κ * (64 * N ^ (-1 + β)) *
          N ^ (-(2 * β)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN0.le _)
      _ = _ := by ring
  rw [hNβ] at hL
  refine hL.trans ?_
  have hsplit : N ^ β * N ^ (-(2 * β)) = N ^ (β / 2) * N ^ (-(3 * β / 2)) := by cas
  have hP0 : 0 ≤ N ^ (-(3 * β / 2)) := Real.rpow_nonneg hN0.le _
  have hK0 : 0 ≤ Real.sqrt κ * N ^ (β / 2) := by positivity
  calc 64 * Real.sqrt κ * N ^ β * N ^ (-(2 * β)) =
        64 * (Real.sqrt κ * N ^ (β / 2)) * N ^ (-(3 * β / 2)) := by
        grind
    _ ≤ 96 * (Real.sqrt κ * N ^ (β / 2) * Real.sqrt (1 / 2)) * N ^ (-(3 * β / 2)) := by
        apply mul_le_mul_of_nonneg_right _ hP0
        have hm := mul_le_mul_of_nonneg_left hhalf hK0
        linarith
    _ ≤ 96 * Real.sqrt (κ * (N ^ (-1 + β) * (N * ξ))) * N ^ (-(3 * β / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num)) hP0

/-- After `T`, the layer velocity gradient at the node plus the shear `Ω shear(ξ)` is at most
`C (log N) ^ C σ_next N ^ (-3β/2)`. -/
theorem fderiv_vLayer_approx_of_le (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const)
      (Nprev tv T δ : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → HabSelDip R tv T δ → ReadsOffLambdaR p R T →
      B.tIn + Nprev⁻¹ ≤ T → T ≤ B.τ →
      ∀ t ∈ Icc T B.τ,
        ‖fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ t) 0 +
            R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t • Layer.shearCLM (R.xi p.N t)‖ ≤
          C * Real.log p.N ^ C * sigmaNext κ Pr p R Nprev T * p.N ^ (-(3 * p.β / 2)) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨N0, Ca, ea, hCa0, hcore⟩ := ivsh_s_lit3_5_aux_core g Kop hK Pr β Cg hCg χ₀ hχ
  refine ⟨N0, max (96 * Ca * 2 ^ ea) (Ca + ea * |Cg|), ?_⟩
  intro p hpβ hpN κ B R K Nprev tv T δ hH hA _ hΛ hramp hTτ t ht
  have hG := hH.gauge
  have hNp0 : 0 < Nprev := by linarith only [hG.Nprev.1]
  have hTin : B.tIn ≤ T := by
    have : 0 ≤ Nprev⁻¹ := inv_nonneg.mpr hNp0.le; linarith only [this, hramp]
  have ht' : t ∈ Icc B.tIn B.τ := ⟨hTin.trans ht.1, ht.2⟩
  have hT' : T ∈ Icc B.tIn B.τ := ⟨hTin, hTτ⟩
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hph := hH.phase t ht'
  have hgauge : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
    unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  have hγ1 : 1 ≤ p.gammaStar := hph.one_le_γ
  have hγ : p.gammaStar ≤ Real.log p.N ^ |Cg| := hG.gammaStar.trans hgauge
  have hCX0 : 0 < K.CX := hph.CX_pos
  have hCX : K.CX ≤ Real.log p.N ^ |Cg| := hG.CX.trans hgauge
  have hPC : p.gammaStar + K.CX ≤ 2 * Real.log p.N ^ |Cg| := by linarith only [hγ, hCX]
  have hPC0 : 0 ≤ p.gammaStar + K.CX := by linarith only [hγ1, hCX0]
  obtain ⟨hk0, -, -⟩ := hG.kappa
  obtain ⟨hA1, -⟩ := hG.Aflat
  have hc := hcore p hpβ hpN R K Nprev hH hA t ht'
  refine hc.trans ?_
  have hmb : (p.m0 : ℝ) + p.β ≠ 0 := by have := p.β_pos; positivity
  have hexp : p.N ^ ((p.m0 : ℝ) + p.β) = Real.exp p.Λ := by
    unfold Layer.LayerParams.N
    rw [← Real.exp_mul, div_mul_cancel₀ _ hmb]
  have hΛlo : Real.exp p.Λ ≤ R.growth T := by exact hΛ
  have hseed0 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hparkle : p.thetaPark ≤ p.thetaSeed * R.growth T := by
    have hid : p.thetaSeed * Real.exp p.Λ = p.thetaPark := by
      rw [← hexp, Layer.thetaSeed_eq, mul_assoc, ← Real.rpow_add hNpos, neg_add_cancel,
          Real.rpow_zero, mul_one]
    rw [← hid]; exact mul_le_mul_of_nonneg_left hΛlo hseed0
  have hw : ramp Pr B Nprev T = 1 := (Layer.ramp_flat Pr B.toBackground Nprev hNp0 T).2 hramp
  have hThge : p.thetaPark ≤ R.Theta (ramp Pr B Nprev) p.thetaSeed T := by
    unfold NodeRecipeKin.Theta; rw [hw, one_mul]; exact hparkle
  have hσNge : Real.sqrt (κ * (p.N ^ (-1 + p.β) * (p.N * ‖R.xiN T‖))) ≤
      sigmaNext κ Pr p R Nprev T := by
    unfold sigmaNext NodeRecipeKin.Agrad NodeRecipeKin.xi
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hk0.le)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc p.N ^ (-1 + p.β) = p.thetaPark := rfl
      _ ≤ R.Theta (ramp Pr B Nprev) p.thetaSeed T := hThge
      _ ≤ |R.Theta (ramp Pr B Nprev) p.thetaSeed T| := le_abs_self _
  have hξ : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN T‖ := (hH.stretch T hT').1
  have hsig0 := ivnd_s_lit3_5_aux_sigma (β := p.β) hk0.le hA1 (mul_nonneg (hA t ht').1 hseed0 : 0 ≤
      R.growth t * p.thetaSeed)
    (by
      have h := (hA t ht').2
      have h0 : (0 : ℝ) < p.N ^ (-1 + p.β) := Real.rpow_pos_of_pos hNpos _
      unfold Layer.LayerParams.thetaPark at h
      linarith) hξ hN1
  have hsig :=
    hsig0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσNge (by norm_num))
    (Real.rpow_nonneg hNpos.le _))
  have hν : B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(2 * p.β)) ≤
      96 * sigmaNext κ Pr p R Nprev T * p.N ^ (-(3 * p.β / 2)) := by
    have : B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(2 * p.β)) =
        p.N * Real.sqrt (κ / B.Aflat) * (R.growth t * p.thetaSeed) * p.N ^ (-(2 * p.β)) := by rfl
    rw [this]; exact hsig
  have hPCpow : (p.gammaStar + K.CX) ^ ea ≤ 2 ^ ea * Real.log p.N ^ ((ea : ℝ) * |Cg|) := by
    calc (p.gammaStar + K.CX) ^ ea ≤ (2 * Real.log p.N ^ |Cg|) ^ ea := pow_le_pow_left₀ hPC0 hPC ea
      _ = 2 ^ ea * Real.log p.N ^ ((ea : ℝ) * |Cg|) := by
        rw [mul_pow, Layer.rpow_pow_eq_rpow_nat_mul hlog]
  have hlgsplit : Real.log p.N ^ (Ca + ea * |Cg|) =
      Real.log p.N ^ Ca * Real.log p.N ^ ((ea : ℝ) * |Cg|) := by
    cas
  set C : ℝ := max (96 * Ca * 2 ^ ea) (Ca + ea * |Cg|)
  have hlgC : Real.log p.N ^ (Ca + ea * |Cg|) ≤ Real.log p.N ^ C :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)
  have hσ0 : 0 ≤ sigmaNext κ Pr p R Nprev T := Real.sqrt_nonneg _
  have hX0 : 0 ≤ B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(2 * p.β)) := by
    have hnu : 0 ≤ B.nu κ p.N := by
      unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
    exact mul_nonneg (mul_nonneg hnu (mul_nonneg (hA t ht').1 (Real.rpow_pos_of_pos hNpos _).le))
        (Real.rpow_nonneg hNpos.le _)
  have hlgCa0 : 0 ≤ Real.log p.N ^ Ca := Real.rpow_nonneg hlog0 _
  calc Ca * (p.gammaStar + K.CX) ^ ea * Real.log p.N ^ Ca *
        (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-(2 * p.β))
      = Ca * (p.gammaStar + K.CX) ^ ea * Real.log p.N ^ Ca *
          (B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(2 * p.β))) := by ring
    _ ≤ Ca * (2 ^ ea * Real.log p.N ^ ((ea : ℝ) * |Cg|)) * Real.log p.N ^ Ca *
          (96 * sigmaNext κ Pr p R Nprev T * p.N ^ (-(3 * p.β / 2))) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPCpow hCa0) hlgCa0)
            hν hX0 (by positivity)
    _ = (96 * Ca * 2 ^ ea) * Real.log p.N ^ (Ca + ea * |Cg|) * sigmaNext κ Pr p R Nprev T * p.N ^
        (-(3 * p.β / 2)) := by
        rw [hlgsplit]; ring
    _ ≤ C * Real.log p.N ^ C * sigmaNext κ Pr p R Nprev T * p.N ^ (-(3 * p.β / 2)) := by
        have h1 : (96 * Ca * 2 ^ ea) * Real.log p.N ^ (Ca + ea * |Cg|) ≤ C * Real.log p.N ^ C :=
          mul_le_mul (le_max_left _ _) hlgC (Real.rpow_nonneg hlog0 _)
            (le_trans (by positivity) (le_max_left _ _))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hσ0)
            (Real.rpow_nonneg hNpos.le _)

/-- The node velocity bound of `layer_node_census_s_cyl_3_aux_jet` restated for the node vorticity
argument. -/
theorem ivnd_s_lit3_5_aux_hjet (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) :
    ∀ (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
      ∀ (xc : R2), g.NodeOK xc →
      ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing g X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (f : R2 → ℝ) (G0 lam : ℝ),
        EnvHypRing g f ℓ' G0 lam (N * l) imax →
        ∀ (K : ℕ), 2 * K + 3 ≤ imax → ∀ (ϑ : ℝ),
          ‖KN Kop xc (Layer.packet N l X ϑ f) 0‖ ≤
            C * (γ + CX) ^ e' *
              (|Real.sin ϑ| * |f 0| / (N * l) +
                G0 * ((lam + hessSize X + g.r₀⁻¹) / (N * l) ^ 2 +
                  (2 * N * l) * (lam / (N * l)) ^ (K + 1))) := by
  intro imax
  obtain ⟨C, hC0, e, h⟩ := displacedSiteJets_ring g Kop hK imax
  refine ⟨C, hC0, e, fun xc hxc X M γ CX ℓ' hph N hN l hl f G0 lam hE K hK' ϑ ↦ ?_⟩
  have hd :=
    (h xc hxc X M γ CX ℓ' hph N hN l hl f G0 lam hE K hK' ϑ 0 le_rfl hph.ℓ'_pos.le).val_node
  refine hd.trans (le_of_eq ?_)
  ring

/-- Arithmetic `ν G Θ N ^ (-2β) ≤ 96 sqrt(κ GT Θ N ξ) N ^ (-3β/2)`. -/
private theorem prop49_iv_node_ring_s_cyl_3_aux_sigma {κ A ν G GT Θ N ξ β : ℝ}
    (hκ : 0 ≤ κ) (hA : 1 ≤ A)
    (hν : ν = N * Real.sqrt (κ / A)) (hG0 : 0 ≤ G) (hGT : G ≤ 64 * GT) (hΘ : 0 ≤ Θ)
    (hGΘ : G * Θ ≤ 64 * N ^ (-1 + β)) (hξ : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ξ) (hN : 1 ≤ N) :
    ν * (G * Θ) * N ^ (-(2 * β)) ≤ 96 * Real.sqrt (κ * (GT * Θ * (N * ξ))) * N ^
      (-(3 * β / 2)) := by
  have hN0 : 0 < N := by linarith
  have hξ0 : 0 < ξ := lt_of_lt_of_le (by positivity) hξ
  have hξ1 : 4 / 9 ≤ ξ := by
    refine le_trans ?_ hξ
    rw [Real.rpow_neg (by norm_num), le_inv_comm₀ (by norm_num) (by positivity)]
    have : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := by rw [Real.sqrt_eq_rpow]
    rw [this]
    have h2 : Real.sqrt 2 ≤ 3 / 2 := by cega
    linarith
  have hGTΘ : 0 ≤ GT * Θ := mul_nonneg (by linarith) hΘ
  have hL0 : 0 ≤ ν * (G * Θ) * N ^ (-(2 * β)) := by rw [hν]; positivity
  have hR0 : 0 ≤ 96 * Real.sqrt (κ * (GT * Θ * (N * ξ))) * N ^ (-(3 * β / 2)) := by positivity
  rw [← abs_of_nonneg hL0, ← abs_of_nonneg hR0, ← sq_le_sq]
  have hsq : Real.sqrt (κ * (GT * Θ * (N * ξ))) ^ 2 = κ * (GT * Θ * (N * ξ)) :=
    Real.sq_sqrt (by positivity)
  have hsqA : Real.sqrt (κ / A) ^ 2 = κ / A := Real.sq_sqrt (by positivity)
  have hq2 : (N ^ (-(2 * β))) ^ 2 = N ^ (-(4 * β)) := by
    rw [← Real.rpow_natCast (N ^ (-(2 * β))) 2, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
  have hp2 : (N ^ (-(3 * β / 2))) ^ 2 = N ^ (-(3 * β)) := by cas
  have e1 : (N ^ (-(2 * β))) ^ 2 * N ^ 2 * N ^ (-1 + β) = N * (N ^ (-(3 * β / 2))) ^ 2 := by
    rw [hq2, hp2, ← Real.rpow_two, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    nth_rewrite 2 [← Real.rpow_one N]
    rw [← Real.rpow_add hN0]
    congr 1; ring
  calc (ν * (G * Θ) * N ^ (-(2 * β))) ^ 2
      = N ^ 2 * (κ / A) * ((G * Θ) * (G * Θ)) * (N ^ (-(2 * β))) ^ 2 := by
        rw [hν]; rw [mul_pow, mul_pow, mul_pow, hsqA]; ring
    _ ≤ N ^ 2 * (κ / A) * ((64 * N ^ (-1 + β)) * (G * Θ)) * (N ^ (-(2 * β))) ^ 2 := by
        gcongr
    _ ≤ N ^ 2 * (κ / A) * ((64 * N ^ (-1 + β)) * (64 * GT * Θ)) * (N ^ (-(2 * β))) ^ 2 := by
        have : G * Θ ≤ 64 * GT * Θ := by nlinarith
        gcongr
    _ = 4096 * (κ / A) * (GT * Θ) * ((N ^ (-(2 * β))) ^ 2 * N ^ 2 * N ^ (-1 + β)) := by ring
    _ = 4096 * (κ / A) * (GT * Θ) * (N * (N ^ (-(3 * β / 2))) ^ 2) := by rw [e1]
    _ ≤ 9216 * (κ * ξ) * (GT * Θ) * (N * (N ^ (-(3 * β / 2))) ^ 2) := by
        have h1 : κ / A ≤ κ := div_le_self hκ hA
        have h2 : 4096 * (κ / A) ≤ 9216 * (κ * ξ) := by nlinarith
        have h3 : 0 ≤ (GT * Θ) * (N * (N ^ (-(3 * β / 2))) ^ 2) := by positivity
        nlinarith
    _ = (96 * Real.sqrt (κ * (GT * Θ * (N * ξ))) * N ^ (-(3 * β / 2))) ^ 2 := by grind

/-- The shear map has norm at most 1. -/
theorem norm_shearCLM_le_one (ξ : R2) : ‖Layer.shearCLM ξ‖ ≤ 1 := by
  unfold Layer.shearCLM
  by_cases hξ : ξ = 0
  · subst hξ; simp
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
    Tower.frame2D_facts_aux_norm_perp, norm_inv, norm_pow, Real.norm_eq_abs, abs_of_pos hn]
  rw [← pow_two, inv_mul_cancel₀ (pow_ne_zero 2 hn.ne')]

/-- The mode `(1, 0)` vorticity envelope of the first piece: `-ν ramp θ_seed Rhat₁₀` times the seed
profile carried back. -/
private theorem prop49_iv_node_ring_s_cyl_3_aux_main_env {g : RingGeom} (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev t : ℝ) (x : R2) :
    (piece Pr p R Nprev 1).om.g 1 0 t x =
      -(B.nu κ p.N * (ramp Pr B Nprev t * p.thetaSeed * R.Rhat t B.tIn (e 0) 1)) *
        Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) := by
  have hpiece : piece Pr p R Nprev 1 = mainPiece Pr p R Nprev := by rfl
  have hθ : ∀ y : R2, (seedMode Pr p).th.coef 1 0 B.tIn y =
      -(p.thetaSeed * Pr.f (p.ell⁻¹ • y)) := by
    intro y
    unfold BoussinesqBlowup.Layer.seedMode Analysis.Pres.coef
    simp
  have hω : ∀ y : R2, (seedMode Pr p).om.coef 1 0 B.tIn y = 0 := by
    intro y
    unfold BoussinesqBlowup.Layer.seedMode Analysis.Pres.coef Analysis.Pres.zero
    split_ifs <;> rfl
  rw [hpiece]
  unfold mainPiece Layer.Pres2.smulTime Analysis.Pres.smulFun Layer.solOp Layer.solOpPair
  simp only [hθ, hω, zero_div, zero_smul, add_zero, Nat.cast_one, mul_one]
  rw [map_smul]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- `ν growth θ_seed N ^ (-2 + β) ≤ 96 σ_next N ^ (-2 + 3β/2)` on the stage after the ramp is on. -/
theorem nu_growth_le_sigmaNext {g : RingGeom} (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg T : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) (hA : AmpBound p R) (hΛ : ReadsOffLambdaR p R T)
    (hT1 : B.tIn + Nprev⁻¹ ≤ T) (hT2 : T ≤ B.τ) :
    ∀ t ∈ Icc B.tIn B.τ,
      B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-2 + p.β) ≤
        96 * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + 3 * p.β / 2) := by
  intro t ht
  have hG := hH.gauge
  obtain ⟨hκ0, -, -⟩ := hG.kappa
  obtain ⟨hA1, -⟩ := hG.Aflat
  obtain ⟨hNp1, -⟩ := hG.Nprev
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hN0 : 0 < p.N := by linarith
  have hTin : B.tIn ≤ T := by
    have : 0 ≤ Nprev⁻¹ := inv_nonneg.2 (by linarith)
    linarith
  have hTera : T ∈ Icc B.tIn B.τ := ⟨hTin, hT2⟩
  have hΛlo : Real.exp p.Λ ≤ R.growth T := by
    exact hΛ
  have hΘ0 : 0 < p.thetaSeed := p.thetaSeed_pos
  have hparkeq : Real.exp p.Λ * p.thetaSeed = p.thetaPark := by
    rw [Layer.thetaSeed_eq]
    have hNdef : p.N = Real.exp (p.Λ / (p.m0 + p.β)) := rfl
    have hm : (p.m0 : ℝ) + p.β ≠ 0 := by
      have := p.β_pos; positivity
    have : Real.exp p.Λ * p.N ^ (-((p.m0 : ℝ) + p.β)) = 1 := by
      rw [hNdef, ← Real.exp_mul, ← Real.exp_add]
      rw [show p.Λ + p.Λ / (↑p.m0 + p.β) * -(↑p.m0 + p.β) = 0 by field_simp; ring, Real.exp_zero]
    calc Real.exp p.Λ * (p.thetaPark * p.N ^ (-((p.m0 : ℝ) + p.β)))
        = p.thetaPark * (Real.exp p.Λ * p.N ^ (-((p.m0 : ℝ) + p.β))) := by ring
      _ = p.thetaPark := by rw [this, mul_one]
  have hpark : p.thetaPark ≤ R.growth T * p.thetaSeed := by nlinarith
  have hAt := hA t ht
  have hθp0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hA64 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by linarith
  have hGT : R.growth t ≤ 64 * R.growth T := by nlinarith
  have hGΘ : R.growth t * p.thetaSeed ≤ 64 * p.N ^ (-1 + p.β) := hA64
  have hξ : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN T‖ := (hH.stretch T hTera).1
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hw : ramp Pr B Nprev T = 1 := by
    unfold ramp BoussinesqBlowup.Layer.ramp
    apply Pr.hw.one
    have hNp0 : 0 < Nprev := by linarith
    have : Nprev⁻¹ ≤ T - B.tIn := by linarith
    calc (1 : ℝ) = Nprev * Nprev⁻¹ := by field_simp
      _ ≤ Nprev * (T - B.tIn) := mul_le_mul_of_nonneg_left this hNp0.le
  have hGT0 : 0 ≤ R.growth T := (hA T hTera).1
  have hσ : sigmaNext κ Pr p R Nprev T =
      Real.sqrt (κ * (R.growth T * p.thetaSeed * (p.N * ‖R.xiN T‖))) := by
    unfold sigmaNext NodeRecipeKin.Agrad NodeRecipeKin.Theta NodeRecipeKin.xi
    rw [hw, one_mul, abs_of_nonneg (mul_nonneg hΘ0.le hGT0), norm_smul,
        Real.norm_eq_abs, abs_of_pos hN0]
    ring_nf
  have key := prop49_iv_node_ring_s_cyl_3_aux_sigma (κ := κ) (A := B.Aflat) (ν := B.nu κ p.N)
    (G := R.growth t) (GT := R.growth T) (Θ := p.thetaSeed) (N := p.N) (ξ := ‖R.xiN T‖) (β := p.β)
    hκ0.le hA1 hν hAt.1 hGT hΘ0.le hGΘ hξ hN1
  have hc0 : 0 ≤ p.N ^ (-2 + 3 * p.β) := Real.rpow_nonneg hN0.le _
  have e1 : p.N ^ (-2 + p.β) = p.N ^ (-(2 * p.β)) * p.N ^ (-2 + 3 * p.β) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  have e2 : p.N ^ (-2 + 3 * p.β / 2) = p.N ^ (-(3 * p.β / 2)) * p.N ^ (-2 + 3 * p.β) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  calc B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-2 + p.β)
      = (B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(2 * p.β))) * p.N ^ (-2 + 3 * p.β) := by
        grind
    _ ≤ (96 * Real.sqrt (κ * (R.growth T * p.thetaSeed * (p.N * ‖R.xiN T‖))) *
        p.N ^ (-(3 * p.β / 2))) *
          p.N ^ (-2 + 3 * p.β) := mul_le_mul_of_nonneg_right key hc0
    _ = 96 * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + 3 * p.β / 2) := by grind

/-- A function locally constant near the node has zero derivatives of positive order there. -/
private theorem prop49_iv_node_ring_s_cyl_3_aux_flat (f : R2 → ℝ) (c : ℝ)
    (hf : ∀ᶠ y in 𝓝 (0 : R2), f y = c)
    (w : List (Fin 2)) (hw : w ≠ []) : iteratedPartialDeriv w f 0 = 0 := by
  obtain ⟨S, hS, hSo, h0⟩ := eventually_nhds_iff.mp hf
  have hEq : EqOn f (fun _ ↦ c) S := fun y hy ↦ hS y hy
  have h1 := BoussinesqBlowup.Evolution.iterPartial_congr hSo hEq w h0
  rw [h1, Analysis.iterPartial_const c w hw]

/-- `a f(s φ(x))` with `f` constant near 0 and `φ(0) = 0` has zero derivatives of positive order at
the node. -/
private theorem prop49_iv_node_ring_s_cyl_3_aux_flat_comp (f : R2 → ℝ) (c a s r : ℝ) (hr : 0 < r)
    (hf : ∀ y ∈ Metric.ball (0 : R2) r, f y = c) (φ : R2 → R2) (hφ : Continuous φ) (hφ0 : φ 0 = 0)
    (w : List (Fin 2)) (hw : w ≠ []) :
    iteratedPartialDeriv w (fun x ↦ a * f (s • φ x)) 0 = 0 := by
  refine prop49_iv_node_ring_s_cyl_3_aux_flat _ (a * c) ?_ w hw
  have hcont : Continuous fun x ↦ s • φ x := hφ.const_smul s
  have h0 : (fun x ↦ s • φ x) 0 ∈ Metric.ball (0 : R2) r := by simp [hφ0, hr]
  have hev : ∀ᶠ x in 𝓝 (0 : R2), s • φ x ∈ Metric.ball (0 : R2) r :=
    hcont.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds h0)
  exact hev.mono fun x hx ↦ by rw [hf _ hx]

/-- The vorticity envelope of the first piece is flat at the node. -/
theorem piece_one_om_flat {g : RingGeom} (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev t : ℝ) :
    ∀ w : List (Fin 2), w ≠ [] →
    iteratedPartialDeriv w ((piece Pr p R Nprev 1).om.g 1 0 t) 0 = 0 := by
  intro w hw
  have hfun : (piece Pr p R Nprev 1).om.g 1 0 t = fun x ↦
      -(B.nu κ p.N * (ramp Pr B Nprev t * p.thetaSeed * R.Rhat t B.tIn (e 0) 1)) *
        Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) :=
    funext fun x ↦ prop49_iv_node_ring_s_cyl_3_aux_main_env Pr p R Nprev t x
  rw [hfun]
  have hφ : Continuous (R.backLabel t B.tIn) := by
    unfold NodeRecipeKin.backLabel; exact (R.Phi B.tIn t).continuous
  have hφ0 : R.backLabel t B.tIn 0 = 0 := by unfold NodeRecipeKin.backLabel; exact map_zero _
  exact prop49_iv_node_ring_s_cyl_3_aux_flat_comp Pr.f 1 _ p.ell⁻¹ (1 / 2) (by norm_num)
    (fun y hy ↦ Pr.hf.eq_one y (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le))
    (R.backLabel t B.tIn) hφ hφ0 w hw

/-- Past a threshold, `N ^ (2β) (log N) ^ Cg ≤ N`. -/
private theorem prop49_iv_node_ring_s_cyl_3_aux_D3b (β Cg : ℝ) (hβ : 0 < β) (hβ' : β ≤ 1 / 80) :
    ∃ Nthr : ℝ, ∀ N : ℝ, Nthr ≤ N → N ^ (2 * β) * Real.log N ^ Cg ≤ N := by
  obtain ⟨N₀, hN₀⟩ := Layer.polylog_absorb 1 Cg (1 - 2 * β) (by linarith)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hN0 : 0 < N := by linarith
  have h := hN₀ N ((le_max_left _ _).trans hN)
  rw [one_mul] at h
  calc N ^ (2 * β) * Real.log N ^ Cg ≤ N ^ (2 * β) * N ^ (1 - 2 * β) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hN0.le _)
    _ = N := by rw [← Real.rpow_add hN0]; norm_num

/-- The vorticity envelopes of the pieces satisfy `EnvHypRing` with frequency `N ^ (2β) gauge`. -/
theorem piece_om_envHypRing (g : RingGeom) (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg)
    (imax : ℕ) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        EnvHypRing g ((piece Pr p R Nprev j).om.g l q t) (p.gammaStar * p.ell)
          (B.nu κ p.N * l * (C * Real.log p.N ^ C * envScale p R j t))
          (p.N ^ (2 * p.β) * p.gauge Cg) (p.N * l) imax := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, fun p hpβ _ ↦ ?_⟩
    exact absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨Nthr₀, h0⟩ := envBound_recipe_ring g Pr β Cg hCg
  obtain ⟨Nthr₁, h1⟩ := prop49_iv_node_ring_s_cyl_3_aux_D3b β Cg hβ0 hβ1
  have h0' : ∀ m j : ℕ, ∃ C : ℝ, 1 ≤ j → ∀ (p : Layer.LayerParams), p.β = β → Nthr₀ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt (pieces Pr p R Nprev) p κ B R C j m t := by
    intro m j
    by_cases hj : 1 ≤ j
    · obtain ⟨C, hC⟩ := h0 m j hj
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose Cf hCf using h0'
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Cbig : ℝ := ∑ i ∈ Finset.range (imax + 1), ∑ j ∈ Finset.range (Mβ + 2), |Cf i j|
  have hCbig0 : 0 ≤ Cbig := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hCle : ∀ i ≤ imax, ∀ j ≤ Mβ + 1, Cf i j ≤ Cbig := by
    intro i hi j hj
    calc Cf i j ≤ |Cf i j| := le_abs_self _
      _ ≤ ∑ j' ∈ Finset.range (Mβ + 2), |Cf i j'| :=
          Finset.single_le_sum (f := fun j' ↦ |Cf i j'|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_range.mpr (by omega))
      _ ≤ Cbig := Finset.single_le_sum (f := fun i' ↦ ∑ j' ∈ Finset.range (Mβ + 2), |Cf i' j'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (by omega))
  refine ⟨max Nthr₀ Nthr₁, Cbig, ?_⟩
  intro p hpβ hN κ B R K Nprev hH hA j hj hjM t ht l q hl
  have hN0 : Nthr₀ ≤ p.N := (le_max_left _ _).trans hN
  have hN1 : Nthr₁ ≤ p.N := (le_max_right _ _).trans hN
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hNe : Real.exp 1 ≤ p.N := hH.gauge.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1' : 1 ≤ p.N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hgauge : 1 ≤ p.gauge Cg := by
    unfold Layer.LayerParams.gauge; exact Real.one_le_rpow hlog hCg
  have hgauge0 : 0 ≤ p.gauge Cg := by linarith
  have hN2β : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1' (by linarith [p.β_pos])
  have hph := hH.phase t ht
  have hγ : 1 ≤ p.gammaStar := hph.one_le_γ
  obtain ⟨hsup, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  obtain ⟨-, ⟨hs, -⟩, -, -⟩ := piece_smooth_ring Pr p.β Cg p rfl R K Nprev hH j hj t ht l q
  have hν : 0 ≤ B.nu κ p.N := by
    change 0 ≤ p.N * Real.sqrt (κ / B.Aflat)
    exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hl0 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hνl : 0 ≤ B.nu κ p.N * l := mul_nonneg hν (by linarith)
  have henv : 0 ≤ envScale p R j t := by
    unfold envScale Layer.LayerParams.thetaSeed
    exact mul_nonneg (mul_nonneg (hA t ht).1 (Real.rpow_nonneg hNpos.le _))
        (Real.rpow_nonneg hNpos.le _)
  have hlogC : 0 ≤ Real.log p.N ^ Cbig := Real.rpow_nonneg (by linarith) _
  refine ⟨hs, fun y hy ↦ hseed ((hsup j hj l q).2.1 hy), ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg hνl (mul_nonneg (mul_nonneg hCbig0 hlogC) henv)
  · calc g.r₀⁻¹ ≤ p.gauge Cg := hH.r0_gauge.2
      _ ≤ p.N ^ (2 * p.β) * p.gauge Cg := le_mul_of_one_le_left hgauge0 hN2β
  · have h := h1 p.N hN1
    rw [← hpβ] at h
    calc p.N ^ (2 * p.β) * p.gauge Cg = p.N ^ (2 * p.β) * Real.log p.N ^ Cg := by rfl
      _ ≤ p.N := h
      _ ≤ p.N * l := le_mul_of_one_le_right hNpos.le hl0
  · have hNN : p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) = 1 := by cas
    calc (1 : ℝ) ≤ p.gauge Cg * p.gammaStar := one_le_mul_of_one_le_of_one_le hgauge hγ
      _ = p.N ^ (2 * p.β) * p.gauge Cg * (p.gammaStar * p.ell) := by
          unfold Layer.LayerParams.ell
          linear_combination (-(p.gauge Cg * p.gammaStar)) * hNN
  · intro i hi
    have hjM' : j ≤ Mβ + 1 := by omega
    have hE := (hCf i j hj p hpβ hN0 R K Nprev hH hA (by omega) t ht l q).2
    have k1 : Cf i j * Real.log p.N ^ Cf i j ≤ Cbig * Real.log p.N ^ Cbig :=
      BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (max_le (hCle i hi j hjM') hCbig0) hlog
    have k2 : Layer.lamPow p i = (p.N ^ (2 * p.β)) ^ i := by
      unfold Layer.lamPow; rw [Real.rpow_mul_natCast hNpos.le]
    have k3 : (1 : ℝ) ≤ p.gauge Cg ^ i := one_le_pow₀ hgauge
    have hpow : 0 ≤ (p.N ^ (2 * p.β)) ^ i := pow_nonneg (Real.rpow_nonneg hNpos.le _) _
    refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [k2, mul_pow]
    have step1 : Cf i j * Real.log p.N ^ Cf i j * envScale p R j t * (p.N ^ (2 * p.β)) ^ i ≤
        Cbig * Real.log p.N ^ Cbig * envScale p R j t * (p.N ^ (2 * p.β)) ^ i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1 henv) hpow
    have step2 : Cbig * Real.log p.N ^ Cbig * envScale p R j t * (p.N ^ (2 * p.β)) ^ i ≤
        Cbig * Real.log p.N ^ Cbig * envScale p R j t * (p.N ^ (2 * p.β)) ^ i * p.gauge Cg ^ i :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg (mul_nonneg hCbig0 hlogC) henv) hpow) k3
    calc B.nu κ p.N * l * (Cf i j * Real.log p.N ^ Cf i j * envScale p R j t *
        (p.N ^ (2 * p.β)) ^ i)
        ≤ B.nu κ p.N * l * (Cbig * Real.log p.N ^ Cbig * envScale p R j t * (p.N ^ (2 * p.β)) ^ i *
            p.gauge Cg ^ i) := mul_le_mul_of_nonneg_left (step1.trans step2) hνl
      _ = B.nu κ p.N * l * (Cbig * Real.log p.N ^ Cbig * envScale p R j t) *
            ((p.N ^ (2 * p.β)) ^ i * p.gauge Cg ^ i) := by ring

/-- The recentred velocity of the first piece's packet at the node is at most
`C (log N) ^ C ν growth θ_seed N ^ (-2)`, using that its envelope is flat there. -/
theorem layer_node_census_s_cyl_3_aux_P1sharp (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        ‖KN Kop (B.xc t) (Layer.packet p.N 1 (R.X t) (Analysis.slotPhase 0)
          ((piece Pr p R Nprev 1).om.g 1 0 t)) 0‖ ≤
          C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 : ℝ) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, fun p hpβ _ ↦ ?_⟩
    exact absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨C₁, hC₁0, e', hflat⟩ := norm_KN_packet_zero_le_of_flat g Kop hK 6
  obtain ⟨Nthr₃, C₃, hD3⟩ := piece_om_envHypRing g Pr β Cg hCg 6
  obtain ⟨N₄, hN₄⟩ := Layer.polylog_absorb 1 (4 * Cg) (1 - 6 * β) (by linarith)
  set Cexp : ℝ := Cg * (e' + 1) + |C₃| with hCexp
  set Cmul : ℝ := C₁ * 2 ^ e' * 5 * |C₃| with hCmul
  set Cfin : ℝ := max Cexp Cmul
  have hCfin0 : 0 ≤ Cfin := le_max_of_le_left (by positivity)
  refine ⟨max (max Nthr₃ N₄) 1, Cfin, ?_⟩
  intro p hpβ hN κ B R K Nprev hH hA t ht
  have hN3 : Nthr₃ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN4 : N₄ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNe : Real.exp 1 ≤ p.N := hH.gauge.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hgauge_def : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hgauge : 1 ≤ p.gauge Cg := by rw [hgauge_def]; exact Real.one_le_rpow hlog hCg
  have hM1 : 1 ≤ p.M := by
    rw [Layer.LayerParams.M, hpβ]
    refine Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hph := hH.phase t ht
  have hxc := hH.wf.node_ok t ht
  have hEnv := hD3 p hpβ hN3 R K Nprev hH hA 1 le_rfl hM1 t ht 1 0 le_rfl
  have hflatg := piece_one_om_flat Pr p R Nprev t
  set g₁ := (piece Pr p R Nprev 1).om.g 1 0 t
  set G0 : ℝ := B.nu κ p.N * (1 : ℕ) * (C₃ * Real.log p.N ^ C₃ * envScale p R 1 t) with hG0
  set lam : ℝ := p.N ^ (2 * p.β) * p.gauge Cg with hlam
  have hγ : p.gammaStar ≤ p.gauge Cg := hH.gauge.gammaStar
  have hCX : K.CX ≤ p.gauge Cg := hH.gauge.CX
  have hCX0 : 0 ≤ K.CX := hph.CX_pos.le
  have hγ1 : 1 ≤ p.gammaStar := hph.one_le_γ
  have hr0 : g.r₀⁻¹ ≤ p.gauge Cg := hH.r0_gauge.2
  have hr0' : (p.gauge Cg)⁻¹ ≤ g.r₀⁻¹ := by
    rw [inv_le_inv₀ (by linarith) g.r₀_pos]; exact hH.r0_gauge.1
  have hhess := node_column_ring_s_asm_3_aux_hess g hph
  have hhess0 : 0 ≤ hessSize (R.X t) := by
    unfold hessSize; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have habs : lam ^ (2 + 1) ≤ (p.N * (1 : ℕ)) ^ (2 - 1) * (g.r₀⁻¹ + hessSize (R.X t)) := by
    have h4 := hN₄ p.N hN4
    rw [one_mul] at h4
    simp only [Nat.cast_one, mul_one, Nat.add_one_sub_one, pow_one]
    have hl3 : lam ^ (2 + 1) = p.N ^ (6 * p.β) * Real.log p.N ^ (3 * Cg) := by
      rw [hlam, hgauge_def, mul_pow, ← Real.rpow_natCast (p.N ^ (2 * p.β)) (2 + 1),
        ← Real.rpow_mul hNpos.le, ← Real.rpow_natCast (Real.log p.N ^ Cg) (2 + 1),
        ← Real.rpow_mul (by linarith)]
      congr 1 <;> push_cast <;> ring_nf
    have hlog4 : Real.log p.N ^ (3 * Cg) * Real.log p.N ^ Cg = Real.log p.N ^ (4 * Cg) := by
      rw [← Real.rpow_add (by linarith)]; ring_nf
    have hgpos : 0 < Real.log p.N ^ Cg := Real.rpow_pos_of_pos (by linarith) _
    have key : lam ^ (2 + 1) * Real.log p.N ^ Cg ≤ p.N := by
      rw [hl3, mul_assoc, hlog4]
      calc p.N ^ (6 * p.β) * Real.log p.N ^ (4 * Cg) ≤ p.N ^ (6 * p.β) * p.N ^ (1 - 6 * β) :=
            mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hNpos.le _)
        _ = p.N := by rw [← Real.rpow_add hNpos, hpβ]; norm_num
    calc lam ^ (2 + 1) = lam ^ (2 + 1) * Real.log p.N ^ Cg * (Real.log p.N ^ Cg)⁻¹ := by grind
      _ ≤ p.N * (Real.log p.N ^ Cg)⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.2 hgpos.le)
      _ ≤ p.N * (g.r₀⁻¹ + hessSize (R.X t)) := by
          apply mul_le_mul_of_nonneg_left _ hNpos.le
          rw [← hgauge_def]; linarith
  have hsite := hflat (B.xc t) hxc (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hph
      p.N hN1 1 le_rfl
    g₁ G0 lam hEnv 2 (by norm_num) (by norm_num)
    (fun w hw1 _ ↦ hflatg w (List.ne_nil_of_length_pos (by omega))) habs
  have hslot : Analysis.slotPhase 0 = 0 := by simp [Analysis.slotPhase]
  rw [hslot]
  refine hsite.trans ?_
  have henv1 : envScale p R 1 t = R.growth t * p.thetaSeed := by
    unfold envScale; simp
  have hν0 : 0 ≤ B.nu κ p.N := by
    change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hGΘ0 : 0 ≤ R.growth t * p.thetaSeed := by
    unfold Layer.LayerParams.thetaSeed; exact mul_nonneg (hA t ht).1 (Real.rpow_nonneg hNpos.le _)
  have hG0le : G0 ≤ B.nu κ p.N * (|C₃| * Real.log p.N ^ |C₃|) * (R.growth t * p.thetaSeed) := by
    rw [hG0, henv1]; simp only [Nat.cast_one, mul_one]
    have := BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le
      (max_le (le_abs_self C₃) (abs_nonneg C₃)) hlog
    nlinarith [mul_nonneg hν0 hGΘ0]
  have hG0nn : 0 ≤ G0 := hEnv.G0_nonneg
  have hg0 : 0 ≤ p.gauge Cg := by linarith
  have hlogpos : 0 < Real.log p.N := by linarith
  have A1 : C₁ * (p.gammaStar + K.CX) ^ e' ≤ C₁ * (2 ^ e' * p.gauge Cg ^ e') := by
    apply mul_le_mul_of_nonneg_left _ hC₁0
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) e'
  have A3 : (g.r₀⁻¹ + hessSize (R.X t)) / (p.N * (1 : ℕ)) ^ 2 ≤
      5 * p.gauge Cg * p.N ^ (-2 : ℝ) := by
    simp only [Nat.cast_one, mul_one]
    have h5 : g.r₀⁻¹ + hessSize (R.X t) ≤ 5 * p.gauge Cg := by linarith
    have hN2 : (p.N ^ 2)⁻¹ ≤ p.N ^ (-2 : ℝ) := by norm_num
    rw [div_eq_mul_inv]
    exact mul_le_mul h5 hN2 (by positivity) (by positivity)
  have A4 : p.gauge Cg ^ e' * p.gauge Cg * Real.log p.N ^ |C₃| = Real.log p.N ^ Cexp := by
    rw [hgauge_def, ← Real.rpow_natCast (Real.log p.N ^ Cg) e', ← Real.rpow_mul hlogpos.le,
      ← Real.rpow_add hlogpos, ← Real.rpow_add hlogpos, hCexp]
    congr 1; ring
  have A5 : Cmul * Real.log p.N ^ Cexp ≤ Cfin * Real.log p.N ^ Cfin := by
    have h1 : Real.log p.N ^ Cexp ≤ Real.log p.N ^ Cfin :=
      Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
    have h2 : Cmul ≤ Cfin := le_max_right _ _
    exact mul_le_mul h2 h1 (Real.rpow_nonneg hlogpos.le _) hCfin0
  have hνG : 0 ≤ B.nu κ p.N * (R.growth t * p.thetaSeed) := mul_nonneg hν0 hGΘ0
  calc C₁ * (p.gammaStar + K.CX) ^ e' * G0 * ((g.r₀⁻¹ + hessSize (R.X t)) / (p.N * (1 : ℕ)) ^ 2)
      ≤ (C₁ * (2 ^ e' * p.gauge Cg ^ e')) *
          (B.nu κ p.N * (|C₃| * Real.log p.N ^ |C₃|) * (R.growth t * p.thetaSeed)) *
          (5 * p.gauge Cg * p.N ^ (-2 : ℝ)) := by
        have n1 : 0 ≤ C₁ * (2 ^ e' * p.gauge Cg ^ e') :=
          mul_nonneg hC₁0 (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hg0 _))
        have n2 : 0 ≤ (g.r₀⁻¹ + hessSize (R.X t)) / (p.N * (1 : ℕ)) ^ 2 :=
          div_nonneg (add_nonneg (inv_nonneg.2 g.r₀_pos.le) hhess0) (pow_nonneg (by positivity) _)
        have n3 : 0 ≤ B.nu κ p.N * (|C₃| * Real.log p.N ^ |C₃|) * (R.growth t * p.thetaSeed) :=
          mul_nonneg (mul_nonneg hν0
            (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hlogpos.le _))) hGΘ0
        exact mul_le_mul (mul_le_mul A1 hG0le hG0nn n1) A3 n2 (mul_nonneg n1 n3)
    _ = Cmul * (p.gauge Cg ^ e' * p.gauge Cg * Real.log p.N ^ |C₃|) *
          (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 : ℝ) := by rw [hCmul]; ring
    _ = Cmul * Real.log p.N ^ Cexp * (B.nu κ p.N * (R.growth t * p.thetaSeed)) *
        p.N ^ (-2 : ℝ) := by
        grind
    _ ≤ Cfin * Real.log p.N ^ Cfin * (B.nu κ p.N * (R.growth t * p.thetaSeed)) *
        p.N ^ (-2 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNpos.le _)
        exact mul_le_mul_of_nonneg_right A5 hνG

/-- The same with the weaker exponent `N ^ (-2 + β)`. -/
theorem norm_KN_main_packet_zero_le (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        ‖KN Kop (B.xc t) (Layer.packet p.N 1 (R.X t) (Analysis.slotPhase 0)
          ((piece Pr p R Nprev 1).om.g 1 0 t)) 0‖ ≤
          C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) := by
  obtain ⟨Nthr, C, h⟩ := layer_node_census_s_cyl_3_aux_P1sharp g Kop hK Pr β Cg hCg
  refine ⟨Nthr, C, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA t ht
  have h1 := h p hpβ hpN R K Nprev hH hA t ht
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hH.gauge.N_ge
  have hN2 : 0 < p.N ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  refine h1.trans (mul_le_mul_of_nonneg_left ?_
      (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) hN2))
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_pos])

end EulerBlowup.Ring.Layer
