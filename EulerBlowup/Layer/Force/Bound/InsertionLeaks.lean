/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Analysis.DiffToolkit
import EulerBlowup.Layer.Force.Quadratic.Bilinear
import EulerBlowup.Layer.Force.Targets
import EulerBlowup.Layer.Products
import EulerBlowup.Layer.Recipe.Tables

public import EulerBlowup.Layer.Force.Remainders
import CAS.CEGA
public import EulerBlowup.Layer.Force.Regularity

/-!
# Lemma 4.8 for the ring: the insertion force and the leaks

Parts (a), (b) and (d) of Lemma 4.8 on the ring. Past a frequency threshold the good force of the
seed piece is small (`cnorm_insertion_force_le_ring`), the quadratic swirl part of the force of
piece `j` is at most a polylog factor times a power of `N` (`cnorm_quad_swirl_le_ring`), and the
self and older leaks of piece `j` and the transport of the background by the velocity error are
small (`cnorm_leak_brace_le_ring`), from envelope bounds on all pieces with one constant. We also
start part (f): a smooth extension of the background velocity with the same Taylor polynomial and
the advection of the realized vorticity by the velocity minus its Taylor truncation.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE

variable {g : RingGeom}

/-- Lemma 4.8 (a) on the ring: past a frequency threshold that depends only on `β` and `Cg`, the
good force of the seed piece has swirl `C^{m0}` norm plus velocity-form norm at most `N ^ (-1/2)` at
every time of the stage, given the recipe hypotheses, the amplitude bound and the burn-in bound
`‖Rtil‖ ≤ e³`. -/
theorem cnorm_insertion_force_le_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (FgoodG Kop Pr p R Nprev 0 t) +
            velCnormRing g (B.xc t) p.m0 (velFormRing Kop (B.xc t) (FgoodO Kop Pr p R Nprev 0 t)) ≤
          ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ))) := by
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  set imax : ℕ := m0β + 2 * Mβ + 2
  set Cf : ℝ := Analysis.cn imax Pr.f
  have hCf0 : 0 ≤ Cf := Analysis.cn_nonneg _ _
  obtain ⟨C45, hC45, e45, h45⟩ := exists_cnorm_mul_sin_cos_phase_le_ring g m0β
  obtain ⟨Cv, hCv, ev, hvel⟩ := s_lit3_1_aux_velPacket g Kop hK m0β Mβ
  set Aθ : ℝ := C45 * 2 ^ e45 * (((m0β : ℝ) + 1) * (Cf * 2 ^ m0β * (2 * Real.exp 3)))
  set Aω : ℝ := Cv * 2 ^ ev * (2 * Real.exp 4 * Cf) * (1 + 2 ^ m0β * 2 ^ (Mβ + 1))
  have hAθ0 : 0 ≤ Aθ := by positivity
  have hAω0 : 0 ≤ Aω := by positivity
  set amax : ℕ := max (e45 + m0β + 1) (ev + Mβ + 3)
  obtain ⟨N₁, hN₁⟩ := Layer.polylog_absorb 2 Cg (1 - 2 * β) (by linarith)
  obtain ⟨N₃, hN₃'⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Layer.polylog_absorb (Aθ + Aω) (Cg * amax) (1 / 2) (by norm_num)
  refine ⟨max (max N₁ N₂) N₃, ?_⟩
  intro p hp hN κ B R K Nprev hH _ hramp3 _ t ht
  have hG := hH.gauge
  have hN1' := hN₁ p.N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
  have hN2' := hN₂ p.N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hN₃ : N₃ ≤ p.N := le_trans (le_max_right _ _) hN
  have hm0 : p.m0 = m0β := by rw [hm0β]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hPH := hH.phase t ht
  have hxc := hH.wf.node_ok t ht
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hG1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCXG : K.CX ≤ p.gauge Cg := hG.CX
  have hCX0 := K.CX_pos
  have hβp : p.β = β := hp
  have hβ2 : p.β ≤ 1 / 2 := by rw [hβp]; linarith
  have hβ4 : p.β ≤ 1 / 4 := by rw [hβp]; linarith
  have hM1 : 1 ≤ Mβ := by cas
  have hthm : p.thetaSeed * p.N ^ (m0β : ℝ) = p.N ^ (-1 : ℝ) := by
    unfold Layer.LayerParams.thetaSeed; rw [hm0, ← Real.rpow_add hNpos]; ring_nf
  have hts : p.thetaSeed = p.N ^ (-1 - (m0β : ℝ)) := by unfold Layer.LayerParams.thetaSeed; rw [hm0]
  obtain ⟨cθ, cω, hgθs, hgωs, hgθT, hgωT, hgωc, hcnθ, hcnω, hcθabs, hcωabs⟩ :=
    s_lit3_1_aux_env Pr Cg p R K Nprev hH hramp3 t ht imax
  have hphase : ∀ x : R2, Layer.Pres2.phase R.X p.N 1 0 t x =
      Layer.phaseΦ p.N 1 (R.X t) (Analysis.slotPhase 0) x := by
    intro x; simp only [Layer.Pres2.phase, Layer.phaseΦ, Layer.phiL]; push_cast; ring
  obtain ⟨hrealTh, hrealOm⟩ := time_rates_force_ends_ring_s_cyl_0_aux_vreal Pr p R Nprev t
  have hθ : Analysis.cnorm p.m0 (FgoodG Kop Pr p R Nprev 0 t) ≤
      ENNReal.ofReal (Aθ * p.gauge Cg ^ (e45 + m0β + 1) * p.N ^ (-1 : ℝ)) := by
    have hF : FgoodG Kop Pr p R Nprev 0 t = fun x ↦ (insertionForce Pr p R Nprev).th.g 1 0 t x *
        Real.sin (Layer.phaseΦ p.N 1 (R.X t) (Analysis.slotPhase 0) x) := by
      funext x; rw [FgoodG, ite_eq_left rfl, hrealTh]; simp only [hphase]
    rw [hF, hm0]
    have h1 := (h45 (R.X t) p.M p.gammaStar K.CX _ hPH p.N hN1 1 le_rfl (Analysis.slotPhase 0) _
      hgθs hgθT).1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Nat.cast_one]
    have hcabs : |cθ| * p.N ^ (m0β : ℝ) ≤ 2 * p.gauge Cg * Real.exp 3 * p.N ^ (-1 : ℝ) := by
      calc |cθ| * p.N ^ (m0β : ℝ) ≤ (2 * p.gauge Cg * Real.exp 3 * p.thetaSeed) * p.N ^ (m0β : ℝ) :=
            mul_le_mul_of_nonneg_right hcθabs (by positivity)
        _ = 2 * p.gauge Cg * Real.exp 3 * (p.thetaSeed * p.N ^ (m0β : ℝ)) := by ring
        _ = _ := by rw [hthm]
    exact Layer.insertion_temperature_arith p.N (p.gauge Cg) p.β m0β Cf C45 (Real.exp 3) (|cθ|)
        p.gammaStar e45
      (p.gammaStar + K.CX) (fun i ↦ Analysis.cn i ((insertionForce Pr p R Nprev).th.g 1 0 t))
      (fun i ↦ Analysis.cn_nonneg _ _) hN1 hβ2 hCf0
      hC45 hγs hγG (by positivity) (by linarith) (abs_nonneg _) hcabs
      (fun i hi ↦ hcnθ i (by omega))
  have hlamN : 2 * (p.gammaStar * p.N ^ (2 * p.β)) ≤ p.N * (1 : ℕ) := by
    rw [Nat.cast_one, mul_one]
    calc 2 * (p.gammaStar * p.N ^ (2 * p.β)) = (2 * p.gammaStar) * p.N ^ (2 * p.β) := by ring
      _ ≤ (2 * p.gauge Cg) * p.N ^ (2 * p.β) := by gcongr
      _ ≤ p.N ^ (1 - 2 * β) * p.N ^ (2 * p.β) :=
          mul_le_mul_of_nonneg_right (by unfold Layer.LayerParams.gauge; linarith) (by positivity)
      _ = p.N := by rw [← Real.rpow_add hNpos, hβp]; norm_num
  have hN2b : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_pos])
  have hEnv : EnvHypRing g ((insertionForce Pr p R Nprev).om.g 1 0 t) (p.gammaStar * p.ell)
      (|cω| * Cf) (2 * (p.gammaStar * p.N ^ (2 * p.β))) (p.N * (1 : ℕ)) imax := by
    refine ⟨hgωs, hgωT, by positivity, ?_, hlamN, ?_, ?_⟩
    · have h3 : 1 * Real.log p.N ^ Cg ≤ p.N ^ (2 * β) := hN₃' p.N hN₃
      have h4 : p.gauge Cg ≤ p.N ^ (2 * p.β) := by
        unfold Layer.LayerParams.gauge; rw [hβp]; linarith
      have h5 : p.N ^ (2 * p.β) ≤ 2 * (p.gammaStar * p.N ^ (2 * p.β)) := by
        have h6 : p.N ^ (2 * p.β) ≤ p.gammaStar * p.N ^ (2 * p.β) :=
          le_mul_of_one_le_left (by positivity) hγs
        linarith
      exact (hH.r0_gauge.2.trans h4).trans h5
    · unfold Layer.LayerParams.ell
      have h1 : p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) = 1 := by cas
      have e : 2 * (p.gammaStar * p.N ^ (2 * p.β)) * (p.gammaStar * p.N ^ (-(2 * p.β))) =
          2 * (p.gammaStar * p.gammaStar) * (p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β))) := by ring
      rw [e, h1, mul_one]
      nlinarith [hγs]
    · intro i hi
      have htop : Analysis.cnorm i ((insertionForce Pr p R Nprev).om.g 1 0 t) ≠ ⊤ :=
        (Analysis.cnorm_lt_top (hgωs.of_le (by exact_mod_cast le_top)) hgωc).ne
      rw [Analysis.cnorm_le_ofReal_iff htop (by positivity)]
      exact hcnω i hi
  have hω : velCnormRing g (B.xc t) p.m0 (velFormRing Kop (B.xc t) (FgoodO Kop Pr p R Nprev 0 t)) ≤
      ENNReal.ofReal (Aω * p.gauge Cg ^ (ev + Mβ + 3) * p.N ^ (-1 : ℝ)) := by
    have hF : FgoodO Kop Pr p R Nprev 0 t =
        Layer.packet p.N 1 (R.X t) (Analysis.slotPhase 0)
          ((insertionForce Pr p R Nprev).om.g 1 0 t) := by
      funext x; rw [FgoodO, ite_eq_left rfl, hrealOm]; simp only [Layer.packet, hphase]
    rw [hF, hm0]
    unfold velFormRing
    have h1 := hvel (B.xc t) hxc (R.X t) p.M p.gammaStar K.CX _ hPH p.N hN1 1 le_rfl _ _ _ hEnv
      (Analysis.slotPhase 0)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Nat.cast_one, mul_one]
    have hG0le : |cω| * Cf ≤
        2 * p.gauge Cg * (p.N * p.gauge Cg) * p.N ^ (-1 - (m0β : ℝ)) * Real.exp 4 * Cf := by
      rw [← hts]; exact mul_le_mul_of_nonneg_right hcωabs hCf0
    exact Layer.insertion_vorticity_arith p.N (p.gauge Cg) p.β _ _ m0β Mβ Cf Cv
        (Real.exp 4) p.gammaStar
      (p.gammaStar + K.CX) ev hN1 hβ4 hM1 hCf0 hCv (Real.exp_pos 4).le hγs hγG (by positivity)
      (by linarith) rfl (by positivity) hG0le
  exact Layer.add_le_ofReal_rpow_neg_half hNpos hlog0 hG1 rfl (le_max_left _ _)
      (le_max_right _ _) hAθ0 hAω0
    hN2' hθ hω

/-- Lemma 4.8 (b) on the ring: past a threshold in `N`, the quadratic swirl part of the force of
piece `j` has `C^{m0}` norm at most `C (log N) ^ C sqrt(κ / A_flat) N ^ (-7/4 - 16 β)`, hence at
most `N⁻¹`. -/
theorem cnorm_quad_swirl_le_ring (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Def46r.FgG_quad B R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * Real.sqrt (κ / B.Aflat) *
            p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)) ∧
        Analysis.cnorm p.m0 (Def46r.FgG_quad B R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (p.N ^ (-(1 : ℝ))) := by
  obtain ⟨N₀, A, a, hA0, hcore⟩ := s_lit3_1b_aux_core g Pr β Cg
  obtain ⟨N₁, hN₁⟩ := Layer.polylog_absorb A (a + Cg) (3 / 4) (by norm_num)
  refine ⟨max N₀ N₁, max A a, ?_⟩
  intro p hp hN κ B R K Nprev hS hA j hj hjM t ht
  have hG := hS.gauge
  have hN₀ : N₀ ≤ p.N := le_trans (le_max_left _ _) hN
  have hN1' := hN₁ p.N (le_trans (le_max_right _ _) hN)
  have h := hcore p hp hN₀ R K Nprev hS hA j hj hjM t ht
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  obtain ⟨_, hnuG⟩ := Layer.piece_size_om_aux_nu p B.toBackground K Nprev Cg hG
  have hsqG : Real.sqrt (κ / B.Aflat) ≤ p.gauge Cg := by
    have : p.N * Real.sqrt (κ / B.Aflat) ≤ p.N * p.gauge Cg := hnuG
    exact le_of_mul_le_mul_left this hNpos
  have hX0 : 0 ≤ Real.sqrt (κ / B.Aflat) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) := by positivity
  constructor
  · refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : A ≤ max A a := le_max_left _ _
    have h2 : Real.log p.N ^ a ≤ Real.log p.N ^ (max A a) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
    calc A * Real.log p.N ^ a * Real.sqrt (κ / B.Aflat) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)
        = (A * Real.log p.N ^ a) *
          (Real.sqrt (κ / B.Aflat) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)) := by ring
      _ ≤ (max A a * Real.log p.N ^ (max A a)) *
          (Real.sqrt (κ / B.Aflat) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) (hA0.trans h1)) hX0
      _ = _ := by ring
  · refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hGdef : p.gauge Cg = Real.log p.N ^ Cg := rfl
    have h3 : Real.log p.N ^ a * p.gauge Cg = Real.log p.N ^ (a + Cg) := by
      rw [hGdef, ← Real.rpow_add (by linarith)]
    have hNe : p.N ^ (3 / 4 : ℝ) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) ≤ p.N ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hNpos]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith [hG.N_ge, Real.add_one_le_exp (1 : ℝ)])
      linarith [p.β_pos]
    calc A * Real.log p.N ^ a * Real.sqrt (κ / B.Aflat) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)
        ≤ A * Real.log p.N ^ a * p.gauge Cg * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) := by gcongr
      _ = (A * Real.log p.N ^ (a + Cg)) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) := by rw [← h3]; ring
      _ ≤ p.N ^ (3 / 4 : ℝ) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) :=
        mul_le_mul_of_nonneg_right hN1' (by positivity)
      _ ≤ p.N ^ (-1 : ℝ) := hNe
      _ = p.N ^ (-(1 : ℝ)) := by norm_num

/-- Positivity facts used throughout the proof of `cnorm_leak_brace_le_ring`: `N > 0`, `1 ≤ N`,
`1 ≤ log N` and `0 ≤ ν`. -/
private theorem basic_pos_of_recipeHyp (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    {R : NodeRecipeKin κ p.M B} {K : Layer.S4Const} {Nprev Cg : ℝ} (hH : RecipeHyp p R K Nprev Cg) :
    0 < p.N ∧ 1 ≤ p.N ∧ 1 ≤ Real.log p.N ∧ 0 ≤ B.nu κ p.N := by
  have hNe : Real.exp 1 ≤ p.N := hH.gauge.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  exact ⟨hNpos, hN1, hlog, mul_nonneg hNpos.le (Real.sqrt_nonneg _)⟩

/-- The envelope bound passes from the constant `C` to any `C' ≥ max C 1`. -/
private theorem envBoundAt_mono_of_max_le (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Z : ℕ → Layer.Pres2) (C C' : ℝ) (i m : ℕ) (t : ℝ)
    (hlog : 1 ≤ Real.log p.N)
    (hNpos : 0 < p.N) (hsc : 0 ≤ envScale p R i t) (hν : 0 ≤ B.nu κ p.N) (hC' : max C 1 ≤ C')
    (h : EnvBoundAt Z p κ B R C i m t) : EnvBoundAt Z p κ B R C' i m t := by
  intro l q
  obtain ⟨h1, h2⟩ := h l q
  have hs : 0 ≤ envScale p R i t * Layer.lamPow p m := by
    unfold Layer.lamPow; exact mul_nonneg hsc (Real.rpow_nonneg hNpos.le _)
  have key : C * Real.log p.N ^ C * (envScale p R i t * Layer.lamPow p m) ≤
      C' * Real.log p.N ^ C' * (envScale p R i t * Layer.lamPow p m) :=
    (Layer.mul_rpow_mul_le_max_one C _ _ hlog hs).trans
      (Layer.mul_rpow_mul_mono_of_one_le _ _ _ _ (le_max_right _ _) hC' hlog hs)
  have key' : C * Real.log p.N ^ C * envScale p R i t * Layer.lamPow p m ≤
      C' * Real.log p.N ^ C' * envScale p R i t * Layer.lamPow p m := by linarith
  constructor
  · exact h1.trans (ENNReal.ofReal_le_ofReal key')
  · exact h2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left key' (mul_nonneg hν (Nat.cast_nonneg l))))

/-- Envelope bounds on all pieces up to `jmax` and all orders up to `mtop`, with one constant
`C₀ ≥ 1`, past a threshold in `N`. -/
private theorem exists_envBoundUpTo_pieces_forall_le (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (jmax mtop : ℕ), ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ jmax → j ≤ p.M → EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j mtop := by
  obtain ⟨Nthr, henv⟩ := envBound_recipe_ring g Pr β Cg hCg
  refine ⟨Nthr, ?_⟩
  intro jmax mtop
  let P : ℝ → ℕ → Prop := fun C n ↦ 1 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → n / (mtop + 1) + 1 ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt (pieces Pr p R Nprev) p κ B R C (n / (mtop + 1) + 1)
          (n % (mtop + 1)) t
  have hmono : ∀ C C' n, C ≤ C' → P C n → P C' n := by
    intro C C' n hCC ⟨hC1, hPC⟩
    refine ⟨le_trans hC1 hCC, ?_⟩
    intro p hpβ hpN κ B R K Nprev hH hA hiM t ht
    obtain ⟨hNpos, -, hlog, hν⟩ := basic_pos_of_recipeHyp p hH
    have hsc : 0 ≤ envScale p R (n / (mtop + 1) + 1) t := by
      unfold envScale
      exact mul_nonneg (mul_nonneg (hA t ht).1 (Real.rpow_nonneg hNpos.le _))
          (Real.rpow_nonneg hNpos.le _)
    exact envBoundAt_mono_of_max_le p R _ C C' _ _ t hlog hNpos hsc hν
      (by rw [max_eq_left hC1]; exact hCC) (hPC p hpβ hpN R K Nprev hH hA hiM t ht)
  have hex : ∀ n, ∃ C, P C n := by
    intro n
    obtain ⟨C, hC⟩ := henv (n % (mtop + 1)) (n / (mtop + 1) + 1) (Nat.le_add_left 1 _)
    refine ⟨max C 1, le_max_right _ _, ?_⟩
    intro p hpβ hpN κ B R K Nprev hH hA hiM t ht
    obtain ⟨hNpos, -, hlog, hν⟩ := basic_pos_of_recipeHyp p hH
    have hsc : 0 ≤ envScale p R (n / (mtop + 1) + 1) t := by
      unfold envScale
      exact mul_nonneg (mul_nonneg (hA t ht).1 (Real.rpow_nonneg hNpos.le _))
          (Real.rpow_nonneg hNpos.le _)
    exact envBoundAt_mono_of_max_le p R _ C _ _ _ t hlog hNpos hsc hν le_rfl
      (hC p hpβ hpN R K Nprev hH hA (by omega) t ht)
  obtain ⟨C₀, hC₀⟩ := Layer.exists_uniform_const P hmono hex ((jmax + 1) * (mtop + 1))
  have hC₀1 : 1 ≤ C₀ := (hC₀ 0 (Nat.zero_le _)).1
  refine ⟨C₀, hC₀1, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA j _ hjm hjM i hi1 hij m' hm' s hs
  have hn : (i - 1) * (mtop + 1) + m' ≤ (jmax + 1) * (mtop + 1) := by
    have : i - 1 ≤ jmax := by omega
    nlinarith
  have hdiv : ((i - 1) * (mtop + 1) + m') / (mtop + 1) + 1 = i := by
    rw [Nat.add_comm ((i-1) * (mtop+1)) m', Nat.add_mul_div_right _ _ (by omega : 0 < mtop + 1),
      Nat.div_eq_of_lt (by omega : m' < mtop + 1)]
    omega
  have hmod : ((i - 1) * (mtop + 1) + m') % (mtop + 1) = m' := by cas
  have key := (hC₀ ((i - 1) * (mtop + 1) + m') hn).2 p hpβ hpN R K Nprev hH hA
      (by rw [hdiv]; omega) s hs
  rw [hdiv, hmod] at key
  exact key

/-- Size facts for the pieces: `0 ≤ envScale j ≤ growth θ_seed`, equality for `j = 1`, and
`growth θ_seed ≤ 64 N ^ (-1 + β)`. -/
private theorem envScale_le_growth_mul_thetaSeed (p : Layer.LayerParams) {κ : ℝ} {rg : RingGeom}
    {B : NodeBackground rg}
    (R : NodeRecipeKin κ p.M B) (hA : AmpBound p R) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ)
    (j : ℕ) (hj : 1 ≤ j)
    (hN1 : 1 ≤ p.N) :
    0 ≤ envScale p R j t ∧ envScale p R j t ≤ R.growth t * p.thetaSeed ∧
      envScale p R 1 t = R.growth t * p.thetaSeed ∧ 0 ≤ R.growth t * p.thetaSeed ∧
      R.growth t * p.thetaSeed ≤ 64 * p.N ^ (-1 + p.β) := by
  obtain ⟨h1, h2, h3, h4⟩ := targets_ring_s_cyl_8_aux_envScale p R hA t ht j hj hN1
  refine ⟨h1, h2, ?_, h3, h4⟩
  unfold envScale
  rw [show ((1 : ℕ) : ℝ) - 1 = 0 by norm_num, mul_zero, neg_zero, Real.rpow_zero, mul_one]

/-- The vorticity envelopes of piece `j` and of the sum of the earlier pieces satisfy `EnvHypRing`
with radius `γ* ℓ`, frequency `N ^ (2β)` and size `ν (M + 1) 2 ^ M C₀ (log N) ^ C₀ growth θ_seed`,
and have no mode-zero part. -/
private theorem envHypRing_om_piece_sumTo (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (C₀ : ℝ), 1 ≤ C₀ → ∀ (j mtop : ℕ), 1 ≤ j → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j mtop →
      ∀ t ∈ Icc B.tIn B.τ,
        ((∀ q : Fin 2, (pieceFam Pr p R Nprev j j).om.g 0 q t = fun _ ↦ 0) ∧
          ((pieceFam Pr p R Nprev j j).om.L : ℝ) + 1 ≤ 2 ^ (p.M + 1) ∧
          ∀ l, 1 ≤ l → l ≤ (pieceFam Pr p R Nprev j j).om.L → ∀ q : Fin 2,
            EnvHypRing g ((pieceFam Pr p R Nprev j j).om.g l q t) (p.gammaStar * p.ell)
              (B.nu κ p.N * (((p.M : ℝ) + 1) * 2 ^ p.M) * (C₀ * Real.log p.N ^ C₀) *
                (R.growth t * p.thetaSeed))
              (p.N ^ (2 * p.β)) (p.N * l) mtop) ∧
        ((∀ q : Fin 2, (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g 0 q t = fun _ ↦ 0) ∧
          ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.L : ℝ) + 1 ≤ 2 ^ (p.M + 1) ∧
          ∀ l, 1 ≤ l → l ≤ (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.L → ∀ q : Fin 2,
            EnvHypRing g ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l q t)
              (p.gammaStar * p.ell)
              (B.nu κ p.N * (((p.M : ℝ) + 1) * 2 ^ p.M) * (C₀ * Real.log p.N ^ C₀) *
                (R.growth t * p.thetaSeed))
              (p.N ^ (2 * p.β)) (p.N * l) mtop) := by
  obtain ⟨N₂, henvH⟩ := envHyp_of_envBound_ring g Pr β Cg
  obtain ⟨N₇, hsumTo⟩ := sumTo_envHyp_ring g Pr β Cg
  refine ⟨max N₂ N₇, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA C₀ hC₀1 j mtop hj1 hjM hUp t ht
  have hN2 : N₂ ≤ p.N := le_trans (le_max_left _ _) hpN
  have hN7 : N₇ ≤ p.N := le_trans (le_max_right _ _) hpN
  obtain ⟨_, hN1', hlog, hν0⟩ := basic_pos_of_recipeHyp p hH
  obtain ⟨hes0, hesj, hes1, hϑ0, -⟩ := envScale_le_growth_mul_thetaSeed p R hA t ht j hj1 hN1'
  have hCG : 0 ≤ C₀ * Real.log p.N ^ C₀ :=
    mul_nonneg (le_trans zero_le_one hC₀1) (Real.rpow_nonneg (le_trans zero_le_one hlog) _)
  have hLc0 : (0 : ℝ) ≤ ((p.M : ℝ) + 1) * 2 ^ p.M := by positivity
  have hG0c0 : 0 ≤ B.nu κ p.N * (((p.M : ℝ) + 1) * 2 ^ p.M) * (C₀ * Real.log p.N ^ C₀) *
      (R.growth t * p.thetaSeed) := mul_nonneg (mul_nonneg (mul_nonneg hν0 hLc0) hCG) hϑ0
  have hZj : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j := rfl
  obtain ⟨-, hLom, -, -, -, hz_om, -, -⟩ := piece_bands_ring Pr p R Nprev j hj1
  have h2M : ((2 ^ p.M : ℕ) : ℝ) = (2 : ℝ) ^ p.M := by push_cast; ring
  have hpow_j : ((2 ^ j : ℕ) : ℝ) ≤ (2 : ℝ) ^ p.M := by
    rw [← h2M]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) hjM
  have h2Lc : (2 : ℝ) ^ p.M ≤ ((p.M : ℝ) + 1) * 2 ^ p.M := by norm_num
  have h2pow : (2 : ℝ) ^ p.M + 1 ≤ 2 ^ (p.M + 1) := by
    rw [pow_succ]; have : (1 : ℝ) ≤ 2 ^ p.M := one_le_pow₀ (by norm_num); linarith
  have hLr : ((piece Pr p R Nprev j).om.L : ℝ) ≤ 2 ^ p.M :=
    le_trans (by exact_mod_cast hLom) hpow_j
  constructor
  · rw [hZj]
    refine ⟨fun q ↦ hz_om q t, le_trans (by linarith) h2pow, ?_⟩
    intro l hl1 hlL q
    have h := ((henvH p hpβ hN2 R K Nprev hH C₀ j mtop hUp).1 j hj1 le_rfl t ht l hl1 q).2
    apply envHypRing_mono_size h
    apply max_le hG0c0
    have hlr : (l : ℝ) ≤ ((p.M : ℝ) + 1) * 2 ^ p.M :=
      le_trans (le_trans (by exact_mod_cast hlL) hLr) h2Lc
    calc B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R j t)
        = B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀) * envScale p R j t := by ring
      _ ≤ B.nu κ p.N * (((p.M : ℝ) + 1) * 2 ^ p.M) * (C₀ * Real.log p.N ^ C₀) *
          (R.growth t * p.thetaSeed) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlr hν0) hCG) hesj hes0
            (mul_nonneg (mul_nonneg hν0 hLc0) hCG)
  · obtain ⟨hz0S, hLS, hEnvS0⟩ :=
      hsumTo p hpβ hN7 R K Nprev hH hA C₀ j mtop hUp (j - 1) (Nat.sub_le j 1) t ht
    have hLrS : ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.L : ℝ) ≤ 2 ^ p.M := by
      have h1 : ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.L : ℝ) ≤
          ((2 ^ (j - 1) : ℕ) : ℝ) := by
        exact_mod_cast hLS.2
      have h2 : ((2 ^ (j - 1) : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 1)
      exact h1.trans (h2.trans hpow_j)
    refine ⟨fun q ↦ (hz0S q).2, le_trans (by linarith) h2pow, ?_⟩
    intro l hl1 hlL q
    have h := (hEnvS0 l hl1 q).2
    apply envHypRing_mono_size h
    rw [max_eq_right hCG, hes1]
    have hjl : ((j - 1 : ℕ) : ℝ) * (l : ℝ) ≤ ((p.M : ℝ) + 1) * 2 ^ p.M := by
      have h1 : ((j - 1 : ℕ) : ℝ) ≤ (p.M : ℝ) + 1 := by
        have : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
        have : (j : ℝ) ≤ p.M := by exact_mod_cast hjM
        linarith
      have h2 : (l : ℝ) ≤ 2 ^ p.M := le_trans (by exact_mod_cast hlL) hLrS
      exact mul_le_mul h1 h2 (Nat.cast_nonneg l) (by linarith [Nat.cast_nonneg (α := ℝ) p.M])
    calc B.nu κ p.N * (((j - 1 : ℕ) : ℝ) *
          (C₀ * Real.log p.N ^ C₀ * (R.growth t * p.thetaSeed))) * l
        = B.nu κ p.N * ((((j - 1 : ℕ) : ℝ)) * l) * (C₀ * Real.log p.N ^ C₀) *
          (R.growth t * p.thetaSeed) := by
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hjl hν0) hCG) hϑ0

/-- Lemma 4.8 (d) on the ring, the leaks: past a threshold in `N`, the self and older leaks of piece
`j`, and the transport of the background by the velocity error `vEx - vMf` of the piece, all have
swirl `C^{m0}` norms and velocity-form norms at most `N ^ (-2)`. -/
theorem cnorm_leak_brace_le_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Def46r.FgG_leakSelf B Kop R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        Analysis.cnorm p.m0 (Def46r.FgG_leakOlder B Kop R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        Analysis.cnorm p.m0 (advect (fun y ↦
          Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t y -
          Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t y)
            (B.Th t)) ≤ ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        velCnormRing g (B.xc t) p.m0
          (velFormRing Kop (B.xc t)
            (Def46r.FgO_leakSelf B Kop R p.N (pieceFam Pr p R Nprev j) j t)) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        velCnormRing g (B.xc t) p.m0
          (velFormRing Kop (B.xc t)
            (Def46r.FgO_leakOlder B Kop R p.N (pieceFam Pr p R Nprev j) j t)) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        velCnormRing g (B.xc t) p.m0 (velFormRing Kop (B.xc t) (fun x ↦
            advect (fun y ↦ Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t y -
              Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t y) (B.Om t) x -
              ((Def46r.vEx B Kop R p.N ((pieceFam Pr p R Nprev j) j) t x -
                Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 / B.rad t x) *
                B.Om t x)) ≤ ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := by
  classical
  by_cases hβr : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, fun p hp _ ↦ absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβr⟩
  obtain ⟨hβ0, hβ80⟩ := hβr
  obtain ⟨mβ, hmβ⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨Lc, hLc⟩ : ∃ x : ℝ, x = ((Mβ : ℝ) + 1) * 2 ^ Mβ * 32 := ⟨_, rfl⟩
  have hLc0 : 0 ≤ Lc := by rw [hLc]; positivity
  obtain ⟨Cd, hCd0, ed, hV⟩ := vDiff_ring g Kop hK mβ (mβ + 2 * Mβ + 2)
  obtain ⟨CK, hCK⟩ := exists_velCnormRing_KN_le hK mβ
  obtain ⟨W, hW0, hWq⟩ := exists_cnormOn_stretch_coef_le g mβ
  obtain ⟨N₂, henvs⟩ := envHypRing_om_piece_sumTo g Pr β Cg
  obtain ⟨N₃, hupto⟩ := exists_envBoundUpTo_pieces_forall_le g Pr β Cg hCg
  obtain ⟨C₀, hC₀1, hC₀⟩ := hupto Mβ (mβ + 2 * Mβ + 2)
  obtain ⟨N₄, htar⟩ := targets_ring g Pr β Cg
  obtain ⟨T, hT1, hT⟩ := htar (mβ + 1)
  obtain ⟨T', hT'⟩ : ∃ T' : ℝ, T' = max T (max Cg 0 * ((mβ : ℝ) + 2) + 1) := ⟨_, rfl⟩
  have hT'1 : 1 ≤ T' := hT' ▸ le_trans hT1 (le_max_left _ _)
  have hTT' : T ≤ T' := hT' ▸ le_max_left _ _
  set Aθ : ℝ := 2 * 2 ^ mβ * 4 * 2 ^ (Mβ + 1) * Cd * 2 ^ ed * Lc * C₀ * 2 *
      (2 * 2 ^ (Mβ + 1)) ^ mβ * T'
  set Kω : ℝ := (CK : ℝ) * (1 + 2 ^ mβ * W) + 1
  obtain ⟨N₅, habsθ⟩ :=
    Layer.exists_log_rpow_mul_le (1 * Aθ) (max Cg 0 * ((ed + 1 : ℕ) : ℝ) + (C₀ + T'))
  obtain ⟨N₆, habsω⟩ :=
    Layer.exists_log_rpow_mul_le (Kω * Aθ) (max Cg 0 * ((ed + 1 : ℕ) : ℝ) + (C₀ + T'))
  obtain ⟨N₇, hρabs⟩ := Layer.polylog_absorb g.R₀⁻¹ Cg (2 * β) (by linarith)
  refine ⟨max (max (max N₂ N₃) (max N₄ N₇)) (max N₅ N₆), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hGl hA j hj1 hjM t ht
  have hNa : max (max N₂ N₃) (max N₄ N₇) ≤ p.N := le_trans (le_max_left _ _) hpN
  have hNb : max N₅ N₆ ≤ p.N := le_trans (le_max_right _ _) hpN
  have hN2 : N₂ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNa
  have hN3 : N₃ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNa
  have hN4 : N₄ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNa
  have hN7 : N₇ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNa
  have hN5 : N₅ ≤ p.N := le_trans (le_max_left _ _) hNb
  have hN6 : N₆ ≤ p.N := le_trans (le_max_right _ _) hNb
  obtain ⟨hm0e, hMe, hm0le, hMle⟩ := Layer.layerParams_orders p
  have hm0 : p.m0 = mβ := by rw [hm0e, hpβ, hmβ]
  have hM : p.M = Mβ := by rw [hMe, hpβ, hMβ]
  have hm0le' : (mβ : ℝ) ≤ 1 / (8 * p.β) := hm0 ▸ hm0le
  have hMle' : 1 / p.β ^ 2 ≤ (Mβ : ℝ) + 1 := hM ▸ hMle
  have hjM' : j ≤ Mβ := hM ▸ hjM
  have hLcEq : ((p.M : ℝ) + 1) * 2 ^ p.M * 32 = Lc := by rw [hLc, hM]
  have h2eq : (2 : ℝ) ^ (p.M + 1) = 2 ^ (Mβ + 1) := by rw [hM]
  have hG := hH.gauge
  have hwf := hH.wf
  obtain ⟨hNpos, hN1', hlog, hν0⟩ := basic_pos_of_recipeHyp p hH
  have hΓ1 : 1 ≤ p.gauge Cg := le_trans hG.Aflat.1 hG.Aflat.2
  have hΓG : p.gauge Cg ≤ Real.log p.N ^ (max Cg 0) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
  have hPR := hH.phase t ht
  have hγ1 : 1 ≤ p.gammaStar := hPR.one_le_γ
  have hγpos : 0 < p.gammaStar := by linarith
  have hνle : B.nu κ p.N ≤ p.N * p.gauge Cg :=
    (Layer.piece_size_om_aux_nu p B.toBackground K Nprev Cg hG).2
  have hxc : g.NodeOK (B.xc t) := hwf.node_ok t ht
  obtain ⟨-, -, -, hϑ0, hϑle⟩ := envScale_le_growth_mul_thetaSeed p R hA t ht j hj1 hN1'
  have hPh : PhaseRegimeRing g (R.X t) Mβ p.gammaStar K.CX (p.gammaStar * p.ell) :=
    (congrArg (fun n ↦ PhaseRegimeRing g (R.X t) n p.gammaStar K.CX
      (p.gammaStar * p.ell)) hM).mp hPR
  have hUp := hC₀ p hpβ hN3 R K Nprev hH hA j hj1 hjM' hjM
  obtain ⟨⟨hzZ, hLZ, hEnvZ⟩, ⟨hzS, hLS, hEnvS⟩⟩ :=
    henvs p hpβ hN2 R K Nprev hH hA C₀ hC₀1 j (mβ + 2 * Mβ + 2) hj1 hjM hUp t ht
  have hLZ' := hLZ.trans (le_of_eq h2eq)
  have hLS' := hLS.trans (le_of_eq h2eq)
  have hϑ0' : 0 ≤ R.growth t * p.thetaSeed / 32 := by positivity
  have hϑle' : R.growth t * p.thetaSeed / 32 ≤ 2 * p.N ^ (-1 + p.β) := by linarith
  have hG0le' : B.nu κ p.N * (((p.M : ℝ) + 1) * 2 ^ p.M) * (C₀ * Real.log p.N ^ C₀) *
      (R.growth t * p.thetaSeed)
      ≤ B.nu κ p.N * Lc * (C₀ * Real.log p.N ^ C₀) * (R.growth t * p.thetaSeed / 32) := by
        rw [← hLcEq]; apply le_of_eq; ring
  have hCG : 0 ≤ C₀ * Real.log p.N ^ C₀ :=
    mul_nonneg (le_trans zero_le_one hC₀1) (Real.rpow_nonneg (le_trans zero_le_one hlog) _)
  have hG00 : 0 ≤ B.nu κ p.N * (((p.M : ℝ) + 1) * 2 ^ p.M) * (C₀ * Real.log p.N ^ C₀) *
      (R.growth t * p.thetaSeed) := mul_nonneg (mul_nonneg (mul_nonneg hν0 (by positivity)) hCG) hϑ0
  have hlam0 : 0 ≤ p.N ^ (2 * p.β) := Real.rpow_nonneg hNpos.le _
  have hvD : ∀ Q : Layer.Pres2, (fun y ↦ Def46r.vEx B Kop R p.N Q t y - Def46r.vMf B R p.N Q t y) =
      fun y ↦ KN Kop (B.xc t) (Layer.Pres2.realOm R.X p.N Q t) y
          - ∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
              vKRing g (B.xc t) p.N (fun y ↦ l * R.X t y) (Analysis.slotPhase q)
                (Q.om.g l q t) Mβ y := by
    intro Q
    have hvM : (fun y ↦ ∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
        vKRing g (B.xc t) p.N (fun y ↦ l * R.X t y) (Analysis.slotPhase q) (Q.om.g l q t) p.M y) =
        fun y ↦ ∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
          vKRing g (B.xc t) p.N (fun y ↦ l * R.X t y) (Analysis.slotPhase q) (Q.om.g l q t) Mβ y :=
      congrArg (fun n ↦ fun y ↦ ∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
        vKRing g (B.xc t) p.N (fun y ↦ l * R.X t y) (Analysis.slotPhase q) (Q.om.g l q t) n y) hM
    funext y
    have := congrFun hvM y
    change KN Kop (B.xc t) (Layer.Pres2.realOm R.X p.N Q t) y - Def46r.vMfun B R p.N Q.om t y = _
    unfold Def46r.vMfun
    rw [this]
  obtain ⟨-, -, -, -, hD1, hDb1⟩ :=
    hV (B.xc t) hxc Mβ le_rfl R.X t _ _ _ hPh p.N hN1' _ _ _ hG00 hlam0 hzZ hEnvZ
  obtain ⟨-, -, -, -, hD2, hDb2⟩ :=
    hV (B.xc t) hxc Mβ le_rfl R.X t _ _ _ hPh p.N hN1' _ _ _ hG00 hlam0 hzS hEnvS
  rw [← hvD] at hD1 hDb1 hD2 hDb2
  have hUb0 : ∀ Lr : ℝ, 0 ≤ Lr → 0 ≤ 4 * (Lr + 1) * (Cd * (p.gammaStar + K.CX) ^ ed *
      (B.nu κ p.N * (((p.M : ℝ) + 1) * 2 ^ p.M) * (C₀ * Real.log p.N ^ C₀) *
        (R.growth t * p.thetaSeed) *
        (2 * p.N * (Lr + 1)) ^ mβ * (p.N ^ (2 * p.β) / p.N) ^ (Mβ + 1))) := by
    intro Lr hLr
    have : 0 ≤ p.N ^ (2 * p.β) / p.N := div_nonneg hlam0 hNpos.le
    have : 0 ≤ p.gammaStar + K.CX := by linarith [K.CX_pos]
    positivity
  obtain ⟨hq1, hq1A⟩ := hWq (B.xc t) hxc _ _ (hUb0 _ (Nat.cast_nonneg _)) hD1 hDb1
  obtain ⟨hq2, hq2A⟩ := hWq (B.xc t) hxc _ _ (hUb0 _ (Nat.cast_nonneg _)) hD2 hDb2
  obtain ⟨⟨hTh_sm, hTh_ts, hTh_bd⟩, ⟨hOm_sm, hOm_ts, hOm_bd⟩, ⟨hSTh_sm, hSTh_ts, hSTh_bd⟩,
    ⟨hSOm_sm, hSOm_ts, hSOm_bd⟩⟩ := hT p hpβ hN4 R K Nprev hH hA j hj1 hjM t ht
  have hGpos : 0 < Real.log p.N := lt_of_lt_of_le zero_lt_one hlog
  have hGT' : 0 ≤ Real.log p.N ^ T' := Real.rpow_nonneg hGpos.le _
  have hNe1 : 1 ≤ p.N ^ (p.β + mβ + 1) := Real.one_le_rpow hN1' (by have := p.β_pos; positivity)
  have hTg0 : 0 ≤ T' * Real.log p.N ^ T' * p.N ^ (p.β + mβ + 1) :=
    mul_nonneg (mul_nonneg (le_trans zero_le_one hT'1) hGT') (le_trans zero_le_one hNe1)
  have hNβ : p.N ^ (-1 + p.β) * p.N ^ (((mβ + 1 : ℕ) : ℝ)) ≤ p.N ^ (p.β + mβ + 1) := by
    rw [← Real.rpow_add hNpos]; push_cast
    apply Real.rpow_le_rpow_of_exponent_le hN1'; linarith
  have hGT : Real.log p.N ^ T ≤ Real.log p.N ^ T' := Real.rpow_le_rpow_of_exponent_le hlog hTT'
  have hTGT : T * Real.log p.N ^ T ≤ T' * Real.log p.N ^ T' :=
    mul_le_mul hTT' hGT (Real.rpow_nonneg hGpos.le _) (le_trans zero_le_one hT'1)
  have hTgTh : T * Real.log p.N ^ T * (p.N ^ (-1 + p.β) * p.N ^ (((mβ + 1 : ℕ) : ℝ))) ≤
      T' * Real.log p.N ^ T' * p.N ^ (p.β + mβ + 1) :=
    mul_le_mul hTGT hNβ (mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _))
      (mul_nonneg (le_trans zero_le_one hT'1) hGT')
  have hTgOm : T * Real.log p.N ^ T * p.N ^ (p.β + ((mβ + 1 : ℕ) : ℝ)) ≤
      T' * Real.log p.N ^ T' * p.N ^ (p.β + mβ + 1) := by
    have : p.N ^ (p.β + ((mβ + 1 : ℕ) : ℝ)) = p.N ^ (p.β + mβ + 1) := by push_cast; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right hTGT (Real.rpow_nonneg hNpos.le _)
  have hballU : Metric.closedBall (0 : R2) (2 * g.R₀) ⊆ halfPlaneN g (B.xc t) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have h1 : |(B.xc t + x) 1| ≤ ‖B.xc t + x‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (B.xc t + x) 1
    have h2 : ‖B.xc t + x‖ ≤ g.R₀ / 2 + 2 * g.R₀ := (norm_add_le _ _).trans (add_le_add hxc hx)
    have h3 := g.R₀_le
    have h4 := g.r₀_pos
    change 0 < g.r₀ + (B.xc t + x) 1
    have := neg_abs_le ((B.xc t + x) 1)
    linarith
  have hρR : Metric.ball (0 : R2) (p.gammaStar * p.ell) ⊆
      Metric.closedBall (0 : R2) (2 * g.R₀) := by
    refine Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall
          (le_trans ?_ (by linarith [g.R₀_pos] : g.R₀ ≤ 2 * g.R₀)))
    have h1 := hρabs p.N hN7
    rw [← hpβ] at h1
    have hell : p.ell = p.N ^ (-(2 * p.β)) := rfl
    have hγg : p.gammaStar ≤ Real.log p.N ^ Cg := hG.gammaStar
    have hR0 := g.R₀_pos
    rw [hell, Real.rpow_neg hNpos.le]
    have hpow : 0 < p.N ^ (2 * p.β) := Real.rpow_pos_of_pos hNpos _
    rw [← div_eq_mul_inv, div_le_iff₀ hpow]
    calc p.gammaStar ≤ Real.log p.N ^ Cg := hγg
      _ = g.R₀ * (g.R₀⁻¹ * Real.log p.N ^ Cg) := by field_simp
      _ ≤ g.R₀ * p.N ^ (2 * p.β) := mul_le_mul_of_nonneg_left h1 hR0.le
  have hkmax : mβ + 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by omega
  have hT'k : max Cg 0 * ((mβ + 1 + 1 : ℕ) : ℝ) + 1 ≤ T' := by
    have : ((mβ + 1 + 1 : ℕ) : ℝ) = (mβ : ℝ) + 2 := by push_cast; ring
    rw [this, hT']; exact le_max_right _ _
  have hBg : K.P ^ (mβ + 1 + 1) ≤ T' * Real.log p.N ^ T' * p.N ^ (p.β + mβ + 1) :=
    Layer.pow_le_mul_rpow_mul K.P (p.gauge Cg) (Real.log p.N) T' Cg _ (mβ + 1 + 1) K.P_one hG.P hΓG
      hlog hT'k hT'1 hNe1
  have hdiscHP : Metric.closedBall (0 : R2) (2 * g.R₀) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have h1 : |x 1| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x 1
    have h3 := g.R₀_le
    have h4 := g.r₀_pos
    change -(3 * g.r₀ / 4) < x 1
    have := neg_abs_le (x 1)
    linarith
  have hBTh_bd : Analysis.cnorm (mβ + 1) (B.Th t) ≤
      ENNReal.ofReal (T' * Real.log p.N ^ T' * p.N ^ (p.β + mβ + 1)) := by
    rw [← Analysis.cnormOn_eq_cnorm_of_tsupport_subset
      ((hGl.thSupp t ht).trans hdiscHP)]
    exact (hGl.thGlobal t ht (mβ + 1) hkmax).trans (ENNReal.ofReal_le_ofReal hBg)
  have hBOm_bd : Analysis.cnorm (mβ + 1) (B.Om t) ≤
      ENNReal.ofReal (T' * Real.log p.N ^ T' * p.N ^ (p.β + mβ + 1)) := by
    rw [← Analysis.cnormOn_eq_cnorm_of_tsupport_subset
      ((hGl.omSupp t ht).trans hdiscHP)]
    exact (hGl.omGlobal t ht (mβ + 1) hkmax).trans (ENNReal.ofReal_le_ofReal hBg)
  have hBTh_U : tsupport (B.Th t) ⊆ halfPlaneN g (B.xc t) := by
    refine (hGl.thSupp t ht).trans ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have h1 : |(B.xc t + x) 1| ≤ ‖B.xc t + x‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (B.xc t + x) 1
    have h2 : ‖B.xc t + x‖ ≤ g.R₀ / 2 + 2 * g.R₀ := (norm_add_le _ _).trans (add_le_add hxc hx)
    have h3 := g.R₀_le
    have h4 := g.r₀_pos
    change 0 < g.r₀ + (B.xc t + x) 1
    have := neg_abs_le ((B.xc t + x) 1)
    linarith
  have habsθ' := habsθ p.N hN5 hN1'
  have habsω' := habsω p.N hN6 hN1'
  rw [hm0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, -, hb, hf⟩ :=
      swirl_leak_arith g (B.xc t) mβ Mβ ed Cd hCd0 _ hD1 p.N p.β _ _ _ _
      hN1' hG00 (Nat.cast_nonneg _) hDb1 _ _ hSTh_sm hTg0
        (hSTh_bd.trans (ENNReal.ofReal_le_ofReal hTgTh))
      (hSTh_ts.trans (hρR.trans hballU)) _ _ C₀ T' Lc _ (R.growth t * p.thetaSeed / 32) Cg p.β_pos
        p.β_le hm0le' hMle'
      hlog hΓ1 hΓG hC₀1 hT'1 hLc0 hγpos.le hG.gammaStar K.CX_pos.le hG.CX hLZ' hνle hϑ0'
        hϑle' hG0le' le_rfl
      1 le_rfl habsθ'
    exact hb.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · obtain ⟨-, -, hb, hf⟩ :=
      swirl_leak_arith g (B.xc t) mβ Mβ ed Cd hCd0 _ hD2 p.N p.β _ _ _ _
      hN1' hG00 (Nat.cast_nonneg _) hDb2 _ _ hTh_sm hTg0
        (hTh_bd.trans (ENNReal.ofReal_le_ofReal hTgTh))
      (hTh_ts.trans (hρR.trans hballU)) _ _ C₀ T' Lc _ (R.growth t * p.thetaSeed / 32) Cg p.β_pos
        p.β_le hm0le' hMle'
      hlog hΓ1 hΓG hC₀1 hT'1 hLc0 hγpos.le hG.gammaStar K.CX_pos.le hG.CX hLS' hνle hϑ0'
        hϑle' hG0le' le_rfl
      1 le_rfl habsθ'
    exact hb.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · obtain ⟨-, -, hb, hf⟩ :=
      swirl_leak_arith g (B.xc t) mβ Mβ ed Cd hCd0 _ hD1 p.N p.β _ _ _ _
      hN1' hG00 (Nat.cast_nonneg _) hDb1 _ _
        (contDiff_Th_slice hwf t ht ((hGl.thSupp t ht).trans hdiscHP)) hTg0 hBTh_bd
      hBTh_U _ _ C₀ T' Lc _ (R.growth t * p.thetaSeed / 32) Cg p.β_pos p.β_le hm0le' hMle'
      hlog hΓ1 hΓG hC₀1 hT'1 hLc0 hγpos.le hG.gammaStar K.CX_pos.le hG.CX hLZ' hνle hϑ0'
        hϑle' hG0le' le_rfl
      1 le_rfl habsθ'
    exact hb.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · exact vorticity_leak_arith g Kop (B.xc t) mβ Mβ ed Cd hCd0 CK
        (hCK (B.xc t) hxc) W hW0 _ hD1
      p.N p.β _ _ _ _ hN1' hG00 (Nat.cast_nonneg _) hDb1 _ hq1 hq1A hballU _ _ hSOm_sm hTg0
        (hSOm_bd.trans (ENNReal.ofReal_le_ofReal hTgOm)) (hSOm_ts.trans hρR)
      _ _ C₀ T' Lc _ (R.growth t * p.thetaSeed / 32) Cg p.β_pos p.β_le hm0le' hMle'
      hlog hΓ1 hΓG hC₀1 hT'1 hLc0 hγpos.le hG.gammaStar K.CX_pos.le hG.CX hLZ' hνle hϑ0' hϑle'
          hG0le' le_rfl habsω'
  · exact vorticity_leak_arith g Kop (B.xc t) mβ Mβ ed Cd hCd0 CK
        (hCK (B.xc t) hxc) W hW0 _ hD2
      p.N p.β _ _ _ _ hN1' hG00 (Nat.cast_nonneg _) hDb2 _ hq2 hq2A hballU _ _ hOm_sm hTg0
        (hOm_bd.trans (ENNReal.ofReal_le_ofReal hTgOm)) (hOm_ts.trans hρR)
      _ _ C₀ T' Lc _ (R.growth t * p.thetaSeed / 32) Cg p.β_pos p.β_le hm0le' hMle'
      hlog hΓ1 hΓG hC₀1 hT'1 hLc0 hγpos.le hG.gammaStar K.CX_pos.le hG.CX hLS' hνle hϑ0' hϑle'
          hG0le' le_rfl habsω'
  · exact vorticity_leak_arith g Kop (B.xc t) mβ Mβ ed Cd hCd0 CK
        (hCK (B.xc t) hxc) W hW0 _ hD1
      p.N p.β _ _ _ _ hN1' hG00 (Nat.cast_nonneg _) hDb1 _ hq1 hq1A hballU _ _
        (contDiff_Om_slice hwf t ht ((hGl.omSupp t ht).trans hdiscHP)) hTg0 hBOm_bd
        (hGl.omSupp t ht)
      _ _ C₀ T' Lc _ (R.growth t * p.thetaSeed / 32) Cg p.β_pos p.β_le hm0le' hMle'
      hlog hΓ1 hΓG hC₀1 hT'1 hLc0 hγpos.le hG.gammaStar K.CX_pos.le hG.CX hLZ' hνle hϑ0' hϑle'
          hG0le' le_rfl habsω'

/-- A smooth extension `V` of a background velocity component that agrees with it on the disc of
radius `max 2 (2 R₀)`, with the same Taylor truncations and the same `C^k` norms on the ball of
radius 2. -/
theorem exists_contDiff_eq_U_on_closedBall {g : RingGeom} (B : NodeBackground g)
    (hB : B.WellFormed) (t : ℝ)
    (ht : t ∈ Icc B.tIn B.τ)
    (hball : Metric.closedBall (0 : R2) 2 ⊆ Ring3D.halfPlane (3 * g.r₀ / 4)) (i : Fin 2) :
    ∃ V : R2 → ℝ, ContDiff ℝ ∞ V ∧
    (∀ x ∈ Metric.closedBall (0 : R2) (max 2 (2 * g.R₀)), V x = B.U t x i) ∧
      (∀ M, Analysis.taylorTrunc M V = Analysis.taylorTrunc M (fun z ↦ B.U t z i)) ∧
      (∀ k, Analysis.cnormOn (Metric.ball (0 : R2) 2) k V =
        Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun z ↦ B.U t z i)) := by
  have hopen : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    change IsOpen {x : R2 | -(3 * g.r₀ / 4) < x 1}
    exact isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have h2 : (2 : ℝ) < 3 * g.r₀ / 4 := by
    have hm : ((-2 : ℝ) • e 1 : R2) ∈ Metric.closedBall (0 : R2) 2 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
      simp [e]
    have := hball hm
    change -(3 * g.r₀ / 4) < ((-2 : ℝ) • e 1 : R2) 1 at this
    simpa [e] using this
  obtain ⟨rIn, hrIn⟩ : ∃ r : ℝ, r = max 2 (2 * g.R₀) := ⟨_, rfl⟩
  have hrIn0 : 0 < rIn := by rw [hrIn]; exact lt_max_of_lt_left (by norm_num)
  have hrIn3 : rIn < 3 * g.r₀ / 4 := by rw [hrIn]; exact max_lt h2 (by linarith [g.R₀_le])
  obtain ⟨rOut, hrOut⟩ : ∃ r : ℝ, r = (rIn + 3 * g.r₀ / 4) / 2 := ⟨_, rfl⟩
  have hio : rIn < rOut := by rw [hrOut]; linarith
  let χ : ContDiffBump (0 : R2) := ⟨rIn, rOut, hrIn0, hio⟩
  have hχs : ContDiff ℝ ∞ (χ : R2 → ℝ) := χ.contDiff
  have hχ1 : ∀ x ∈ Metric.closedBall (0 : R2) rIn, χ x = 1 := fun x hx ↦ χ.one_of_mem_closedBall hx
  have hχsupp : tsupport (χ : R2 → ℝ) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    rw [χ.tsupport_eq]
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    change -(3 * g.r₀ / 4) < x 1
    have h1 : |x 1| ≤ ‖x‖ := by
      have := EuclideanSpace.norm_eq x ▸
          Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ ‖x j‖ ^ 2) (fun j _ ↦ sq_nonneg _)
        (Finset.mem_univ (1 : Fin 2)))
      rw [Real.sqrt_sq (norm_nonneg _)] at this
      simpa using this
    have h2' : -‖x‖ ≤ x 1 := by have := neg_abs_le (x 1); linarith
    have : ‖x‖ ≤ rOut := hx
    linarith
  have HP : ∀ y ∈ Ring3D.halfPlane (3 * g.r₀ / 4), y ∈ halfPlaneN g (B.xc t) := by
    intro y hy
    have hxc : ‖B.xc t‖ ≤ g.R₀ / 2 := hB.node_ok t ht
    have h1 : |B.xc t 1| ≤ ‖B.xc t‖ := abs_apply_le_norm (B.xc t) 1
    have hy' : -(3 * g.r₀ / 4) < y 1 := hy
    change 0 < g.radN (B.xc t) y
    simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply]
    have := g.R₀_le; have := (abs_le.mp h1).1
    linarith
  have hUon : ContDiffOn ℝ ∞ (fun x ↦ B.U t x i) (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    have h1 : ContDiffOn ℝ ∞ (fun x : R2 ↦ B.U t x) (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
      exact hB.smoothU.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨ht, HP y hy⟩)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp_contDiffOn h1
  refine ⟨fun x ↦ χ x * B.U t x i, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ring3D.halfPlane (3 * g.r₀ / 4)
    · exact hχs.contDiffAt.mul (hUon.contDiffAt (hopen.mem_nhds hx))
    · have hx' : x ∉ tsupport (χ : R2 → ℝ) := fun h ↦ hx (hχsupp h)
      have h0 : (χ : R2 → ℝ) =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx'
      have h1 : (fun y ↦ χ y * B.U t y i) =ᶠ[nhds x] fun _ ↦ 0 :=
        h0.mono fun y hy ↦ by simp [hy]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h1
  · intro x hx
    rw [← hrIn] at hx
    change χ x * B.U t x i = B.U t x i
    rw [hχ1 x hx, one_mul]
  · intro M
    funext y
    unfold Analysis.taylorTrunc Analysis.mixedPartial
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Evolution.iterPartial_congr (Metric.isOpen_ball (x := (0 : R2)) (ε := rIn))
      (fun x hx ↦ by
        rw [hχ1 x (Metric.ball_subset_closedBall hx), one_mul]) _
      (Metric.mem_ball_self hrIn0)]
  · intro k
    refine Evolution.cnormOn_congr Metric.isOpen_ball (fun x hx ↦ ?_) k
    have hx' : x ∈ Metric.closedBall (0 : R2) rIn := by
      rw [mem_ball_zero_iff] at hx
      rw [mem_closedBall_zero_iff, hrIn]
      exact le_max_of_le_left hx.le
    change χ x * B.U t x i = B.U t x i
    rw [hχ1 x hx', one_mul]

/-- The Taylor remainder of degree `Mβ` of that extension is smooth with derivatives on the ball of
radius `2 ℓ'` at most `CT P ^ (Mβ + 2) (2 ℓ') ^ (Mβ + 1) (2 ℓ')^-|v|`. -/
theorem abs_iteratedPartialDeriv_sub_taylorTrunc_le (Mβ : ℕ) (CT : ℝ) (hCT0 : 0 ≤ CT)
    (hCT : ∀ (f : R2 → ℝ) (A : ℝ), 0 ≤ A → ContDiff ℝ ∞ f →
      (∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k f ≤ ENNReal.ofReal A) →
      ∀ w : List (Fin 2), w.length ≤ Mβ + 1 → ∀ y : R2, ‖y‖ ≤ 1 →
        |iteratedPartialDeriv w (fun x ↦ f x - Analysis.taylorTrunc Mβ f x) y| ≤
            CT * A * ‖y‖ ^ (Mβ + 1 - w.length))
    (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
            (R : NodeRecipeKin κ p.M B)
            (K : Layer.S4Const)
    (Nprev Cg : ℝ) (hS : RecipeHyp p R K Nprev Cg)
    (hM : p.M = Mβ) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (i : Fin 2) (V : R2 → ℝ) (hUs : ContDiff ℝ ∞ V)
    (hVcn : ∀ k, Analysis.cnormOn (Metric.ball (0 : R2) 2) k V =
            Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun z ↦ B.U t z i))
    (ℓ' : ℝ) (hℓ0 : 0 < ℓ') (hℓ : 2 * ℓ' ≤ 1)
    (m : ℕ) (hm : m ≤ Mβ + 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ V x - Analysis.taylorTrunc Mβ V x) ∧
    ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ V x - Analysis.taylorTrunc Mβ V x) y| ≤
        (CT * K.P ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1)) * ((2 * ℓ')⁻¹) ^ v.length := by
  have hbd : ∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k V ≤
      ENNReal.ofReal (K.P ^ (Mβ + 2)) :=
    fun k hk ↦ by
      rw [hVcn k]
      exact (hS.taylorU t ht i k (by rw [hM]; nlinarith)).trans
        (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ K.P_one (by omega)))
  exact Layer.taylor_remainder_ball_le Mβ CT hCT0 hCT V hUs
      (pow_nonneg (zero_le_one.trans K.P_one) _) hbd ℓ' hℓ0 hℓ
    m hm

/-- Leibniz bound for the combination `Tc W + U2 Rw - Tc Rw + cμ Rw` from derivative bounds on its
four factors. -/
theorem abs_iteratedPartialDeriv_stretch_coef_remainder_le (n : ℕ) (U2 Tc W Rw : R2 → ℝ)
    (ℓ' L KT KW KR PU cμ : ℝ)
    (hL : 1 ≤ L) (hU2 : ContDiff ℝ (⊤ : ℕ∞) U2) (hTc : ContDiff ℝ (⊤ : ℕ∞) Tc)
    (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hRw : ContDiff ℝ (⊤ : ℕ∞) Rw) (hKT : 0 ≤ KT) (hKW : 0 ≤ KW) (hKR : 0 ≤ KR) (hPU : 0 ≤ PU)
    (hTcb : ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v Tc y| ≤ KT * L ^ v.length)
    (hWb : ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v W y| ≤ KW * L ^ v.length)
    (hRwb : ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v Rw y| ≤ KR * L ^ v.length)
    (hU2b : ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v U2 y| ≤ PU * L ^ v.length) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (Tc y * W y + U2 y * Rw y) + ((-1) * Tc y) * Rw y + (cμ) * Rw y) ∧
      ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv v (fun y ↦
            (Tc y * W y + U2 y * Rw y) + ((-1) * Tc y) * Rw y + (cμ) * Rw y) y|
          ≤ ((2 ^ n * KT * KW + 2 ^ n * PU * KR) + 2 ^ n * (|(-1 : ℝ)| * KT) * KR + |cμ| * KR) *
            L ^ v.length := by
  set S := Metric.ball (0 : R2) (2 * ℓ')
  have h1 := Layer.abs_iteratedPartialDeriv_mul_le_pow_pow S n Tc W KT KW L hTc hW hKT
      hKW hL hTcb hWb
  have h2 := Layer.abs_iteratedPartialDeriv_mul_le_pow_pow S n U2 Rw PU KR L hU2 hRw hPU
      hKR hL hU2b hRwb
  obtain ⟨hnT, hnTb⟩ := abs_iteratedPartialDeriv_const_mul_le_pow S n Tc (-1) KT L hTc hTcb
  have h3 := Layer.abs_iteratedPartialDeriv_mul_le_pow_pow S n (fun y ↦ (-1) * Tc y) Rw
      (|(-1 : ℝ)| * KT) KR L hnT hRw
    (by positivity) hKR hL hnTb hRwb
  obtain ⟨hcR, hcRb⟩ := abs_iteratedPartialDeriv_const_mul_le_pow S n Rw cμ KR L hRw hRwb
  obtain ⟨h12, h12b⟩ := abs_iteratedPartialDeriv_add_le_pow S n (fun y ↦ Tc y * W y)
      (fun y ↦ U2 y * Rw y)
    (2 ^ n * KT * KW) (2 ^ n * PU * KR) L (hTc.mul hW) (hU2.mul hRw) h1 h2
  obtain ⟨h123, h123b⟩ := abs_iteratedPartialDeriv_add_le_pow S n _ (fun y ↦ ((-1) * Tc y) * Rw y)
    _ (2 ^ n * (|(-1 : ℝ)| * KT) * KR) L h12 (hnT.mul hRw) h12b h3
  exact abs_iteratedPartialDeriv_add_le_pow S n _ (fun y ↦ cμ * Rw y) _ (|cμ| * KR) L
      h123 hcR h123b hcRb

/-- Taylor truncation commutes with multiplication by a constant. -/
theorem taylorTrunc_const_mul (M : ℕ) (c : ℝ) (f : R2 → ℝ) :
    Analysis.taylorTrunc M (fun x ↦ c * f x) = fun x ↦ c * Analysis.taylorTrunc M f x := by
  funext x
  unfold Analysis.taylorTrunc Analysis.mixedPartial
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Analysis.iterPartial_const_mul c f]
  ring

/-- Advection of the realized vorticity of piece `j` by the velocity minus its Taylor truncation is
smooth, supported in the ball of radius `γ* ℓ`, with `C^{m0}` norm at most
`A (log N) ^ e N ^ (-2 - 4β)`. -/
theorem cnorm_FgG_transport_le (g : RingGeom)
    (hball : Metric.closedBall (0 : R2) 2 ⊆ Ring3D.halfPlane (3 * g.r₀ / 4))
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (htar : (∃ Nthr : ℝ, ∀ k : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        (ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ∧
          tsupport (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ)))) ∧
        (ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ∧
          tsupport (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * p.N ^ (p.β + k))) ∧
        (ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ∧
          tsupport (Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Layer.Pres2.realTh R.X p.N
            (sumTo (pieceFam Pr p R Nprev j) j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ)))) ∧
        (ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ∧
          tsupport (Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Layer.Pres2.realOm R.X p.N
            (sumTo (pieceFam Pr p R Nprev j) j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * p.N ^ (p.β + k))))) :
    ∃ Nthr A e : ℝ, 0 ≤ A ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Def46r.FgG_transport B R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (A * Real.log p.N ^ e * p.N ^ (-2 - 4 * p.β)) ∧
        ContDiff ℝ ∞ (fun x ↦ advect (fun y ↦ B.U t y - B.PMU p.M t y)
          (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) x) ∧
        tsupport (fun x ↦ advect (fun y ↦ B.U t y - B.PMU p.M t y)
          (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) x) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm p.m0 (fun x ↦ advect (fun y ↦ B.U t y - B.PMU p.M t y)
          (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) x) ≤
          ENNReal.ofReal (A * Real.log p.N ^ e * p.N ^ (-2 - 4 * p.β)) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨CT, hCT0, hCT⟩ := Layer.taylor_rem_ball Mβ
  obtain ⟨N₁, htar'⟩ := htar
  choose T hT1 hT using htar'
  set Ts : ℝ := ∑ n ∈ Finset.range (k + 2), T n with hTsdef
  have hTn : ∀ n ≤ k + 1, T n ≤ Ts := fun n hn ↦ by
    rw [hTsdef]
    exact Finset.single_le_sum (f := T) (fun i _ ↦ zero_le_one.trans (hT1 i))
      (Finset.mem_range.mpr (by omega))
  have hTs1 : 1 ≤ Ts := (hT1 0).trans (hTn 0 (by omega))
  have hTs0 : 0 ≤ Ts := by linarith
  obtain ⟨N₃, hN₃⟩ := Layer.polylog_absorb 2 Cg (2 * β) (by linarith)
  have hexpo := Layer.m0_add_one_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
  have hkM : k ≤ Mβ + 1 := by
    have : (k : ℝ) ≤ (Mβ : ℝ) + 1 := by nlinarith
    exact_mod_cast this
  set A : ℝ := 2 * 2 ^ k * CT * (((k : ℝ) + 1) * Ts) * 2 ^ (Mβ + 1) with hAdef
  refine ⟨max N₁ N₃, A, Cg * (2 * Mβ + 3) + Ts, by positivity, ?_⟩
  intro p hp hN κ B R K Nprev hS hA j hj hjM t ht
  have hN₁ : N₁ ≤ p.N := le_trans (le_max_left _ _) hN
  have hN₃' : N₃ ≤ p.N := le_trans (le_max_right _ _) hN
  have hG := hS.gauge
  have hm0 : p.m0 = k := by rw [hkdef]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hPH := hS.phase t ht
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hP1 := K.P_one
  have hPG : K.P ≤ p.gauge Cg := hG.P
  have hG1 : 1 ≤ p.gauge Cg := le_trans hP1 hPG
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hGdef : p.gauge Cg = Real.log p.N ^ Cg := rfl
  set ℓ' : ℝ := p.gammaStar * p.ell with hℓ'def
  have hℓpos : 0 < ℓ' := hPH.ℓ'_pos
  have hell : p.ell = p.N ^ (-(2 * β)) := by unfold Layer.LayerParams.ell; rw [hp]
  have h2ℓ : 2 * ℓ' ≤ 1 := by
    have h1 := hN₃ p.N hN₃'
    have e1 : 2 * ℓ' = (2 * p.gammaStar) * p.N ^ (-(2 * β)) := by rw [hℓ'def, hell]; ring
    rw [e1, Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
    calc 2 * p.gammaStar ≤ 2 * Real.log p.N ^ Cg := by rw [← hGdef]; linarith
      _ ≤ _ := h1
  have hL1 : 1 ≤ (2 * ℓ')⁻¹ := (one_le_inv₀ (by positivity)).mpr h2ℓ
  have hLN : (2 * ℓ')⁻¹ ≤ p.N := by
    rw [inv_le_comm₀ (by positivity) hNpos]
    have h1 : p.N⁻¹ ≤ p.N ^ (-(2 * β)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : p.N ^ (-(2 * β)) ≤ ℓ' := by
      rw [hℓ'def, hell]; exact le_mul_of_one_le_left (by positivity) hγs
    linarith
  set Fθ := Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t
  set Fω := Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t
  have hV := fun i : Fin 2 ↦ exists_contDiff_eq_U_on_closedBall B hS.wf t ht hball i
  choose V hVs hVeq hVtay hVcn using hV
  set Tc : Fin 2 → R2 → ℝ := fun i x ↦ V i x - Analysis.taylorTrunc Mβ (V i) x with hTc
  set KT : ℝ := CT * K.P ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1) with hKT
  have hKT0 : 0 ≤ KT := by positivity
  set Gz : ℝ := Ts * Real.log p.N ^ Ts * p.N ^ β with hGz
  have hGz0 : 0 ≤ Gz := by positivity
  set X : ℝ := 2 ^ k * KT * (((k : ℝ) + 1) * (Gz * p.N ^ (k + 1))) with hX
  have hX0 : 0 ≤ X := by positivity
  have hrem : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (Tc i) ∧
      ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv v (Tc i) y| ≤ KT * ((2 * ℓ')⁻¹) ^ v.length := by
    intro i
    rw [hKT]
    exact abs_iteratedPartialDeriv_sub_taylorTrunc_le Mβ CT hCT0 hCT p R K Nprev Cg hS hM t ht
        i (V i) (hVs i)
        (hVcn i) ℓ' hℓpos h2ℓ k hkM
  obtain ⟨⟨hFθs, hFθsupp, -⟩, ⟨hFωs, hFωsupp, -⟩, -, -⟩ :=
    hT 0 p hp hN₁ R K Nprev hS hA j hj hjM t ht
  have hFbθ : ∀ n ≤ k + 1, Analysis.cn n Fθ ≤ Gz * p.N ^ n := by
    intro n hn
    obtain ⟨⟨-, -, hb⟩, -, -, -⟩ := hT n p hp hN₁ R K Nprev hS hA j hj hjM t ht
    have hT0 : 0 ≤ T n := zero_le_one.trans (hT1 n)
    have h0 : 0 ≤ T n * Real.log p.N ^ T n * (p.N ^ (-1 + p.β) * p.N ^ (n : ℝ)) := by positivity
    refine (Layer.cn_le_of_cnorm_le h0 hb).trans ?_
    rw [hp, Real.rpow_natCast, hGz]
    have h1 : T n ≤ Ts := hTn n hn
    have h2 : Real.log p.N ^ T n ≤ Real.log p.N ^ Ts := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    have h3 : p.N ^ (-1 + β) ≤ p.N ^ β := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc T n * Real.log p.N ^ T n * (p.N ^ (-1 + β) * p.N ^ n)
        ≤ Ts * Real.log p.N ^ Ts * (p.N ^ β * p.N ^ n) :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) hTs0)
            (mul_le_mul_of_nonneg_right h3 (by positivity))
            (by positivity) (by positivity)
      _ = Ts * Real.log p.N ^ Ts * p.N ^ β * p.N ^ n := by ring
  have hFbω : ∀ n ≤ k + 1, Analysis.cn n Fω ≤ Gz * p.N ^ n := by
    intro n hn
    obtain ⟨-, ⟨-, -, hb⟩, -, -⟩ := hT n p hp hN₁ R K Nprev hS hA j hj hjM t ht
    have hT0 : 0 ≤ T n := zero_le_one.trans (hT1 n)
    have h0 : 0 ≤ T n * Real.log p.N ^ T n * p.N ^ (p.β + (n : ℝ)) := by positivity
    refine (Layer.cn_le_of_cnorm_le h0 hb).trans ?_
    rw [hp, Real.rpow_add hNpos, Real.rpow_natCast, hGz]
    have h1 : T n ≤ Ts := hTn n hn
    have h2 : Real.log p.N ^ T n ≤ Real.log p.N ^ Ts := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    calc T n * Real.log p.N ^ T n * (p.N ^ β * p.N ^ n)
        ≤ Ts * Real.log p.N ^ Ts * (p.N ^ β * p.N ^ n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) hTs0) (by positivity)
      _ = Ts * Real.log p.N ^ Ts * p.N ^ β * p.N ^ n := by ring
  have hprodθ : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ Tc i x * pd i Fθ x) ∧
      tsupport (fun x ↦ Tc i x * pd i Fθ x) ⊆ Metric.ball (0 : R2) ℓ' ∧
      Analysis.cnorm k (fun x ↦ Tc i x * pd i Fθ x) ≤ ENNReal.ofReal X := fun i ↦
    Layer.cnorm_mul_pd_envelope_le k Fθ (Tc i) ℓ' KT ((2 * ℓ')⁻¹) Gz p.N hFθs hFθsupp
      (hrem i).1 hKT0 hL1 hLN
      hGz0 (hrem i).2 hFbθ i
  have hprodω : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ Tc i x * pd i Fω x) ∧
      tsupport (fun x ↦ Tc i x * pd i Fω x) ⊆ Metric.ball (0 : R2) ℓ' ∧
      Analysis.cnorm k (fun x ↦ Tc i x * pd i Fω x) ≤ ENNReal.ofReal X := fun i ↦
    Layer.cnorm_mul_pd_envelope_le k Fω (Tc i) ℓ' KT ((2 * ℓ')⁻¹) Gz p.N hFωs hFωsupp
      (hrem i).1 hKT0 hL1 hLN
      hGz0 (hrem i).2 hFbω i
  have hpd0 : ∀ (F : R2 → ℝ), tsupport F ⊆ Metric.ball (0 : R2) ℓ' → ∀ (i : Fin 2) (x : R2),
      x ∉ Metric.ball (0 : R2) (2 * ℓ') → pd i F x = 0 := by
    intro F hF i x hx
    have hx' : x ∉ tsupport F := fun h ↦ hx (by
      have := hF h; rw [mem_ball_zero_iff] at this ⊢; linarith)
    have h0 : F =ᶠ[nhds x] (fun _ ↦ (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hx'
    change fderiv ℝ F x (e i) = 0
    rw [h0.fderiv_eq]; simp
  have hTcx : ∀ (i : Fin 2) (x : R2), x ∈ Metric.ball (0 : R2) (2 * ℓ') →
      Tc i x = B.U t x i - B.PMU p.M t x i := by
    intro i x hx
    have hx2 : x ∈ Metric.closedBall (0 : R2) (max 2 (2 * g.R₀)) := by
      rw [mem_ball_zero_iff] at hx
      rw [mem_closedBall_zero_iff]
      exact le_max_of_le_left (by linarith)
    simp only [hTc, hVeq i x hx2, hVtay i, Layer.PMU_apply_eq_taylorTrunc, hM]
  have hfunθ : Def46r.FgG_transport B R p.N (pieceFam Pr p R Nprev j) j t =
      fun x ↦ Tc 0 x * pd 0 Fθ x + Tc 1 x * pd 1 Fθ x := by
    funext x
    change (B.U t x - B.PMU p.M t x) 0 * pd 0 Fθ x + (B.U t x - B.PMU p.M t x) 1 * pd 1 Fθ x = _
    by_cases hx : x ∈ Metric.ball (0 : R2) (2 * ℓ')
    · simp only [PiLp.sub_apply, hTcx 0 x hx, hTcx 1 x hx]
    · rw [hpd0 Fθ hFθsupp 0 x hx, hpd0 Fθ hFθsupp 1 x hx]; simp
  have hfunω :
      (fun x ↦ advect (fun y ↦ B.U t y - B.PMU p.M t y)
        (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) x) =
      fun x ↦ Tc 0 x * pd 0 Fω x + Tc 1 x * pd 1 Fω x := by
    funext x
    change (B.U t x - B.PMU p.M t x) 0 * pd 0 Fω x + (B.U t x - B.PMU p.M t x) 1 * pd 1 Fω x = _
    by_cases hx : x ∈ Metric.ball (0 : R2) (2 * ℓ')
    · simp only [PiLp.sub_apply, hTcx 0 x hx, hTcx 1 x hx]
    · rw [hpd0 Fω hFωsupp 0 x hx, hpd0 Fω hFωsupp 1 x hx]; simp
  have h2X : 2 * X ≤ A * Real.log p.N ^ (Cg * (2 * Mβ + 3) + Ts) * p.N ^ (-2 - 4 * β) := by
    have harith := Layer.transport_term_arith k Mβ p.N (p.gauge Cg) β Cg CT K.P p.gammaStar Ts
        Gz (Real.log p.N)
      hN1 hGdef hlog1 hCT0 hP1 hPG hγs hγG hTs0 hGz0 (le_of_eq (by rw [hGz])) hβ0 hexpo
    calc 2 * X = 2 * (2 ^ k *
        (CT * K.P ^ (Mβ + 2) * (2 * (p.gammaStar * p.N ^ (-(2 * β)))) ^ (Mβ + 1)) *
          (((k : ℝ) + 1) * (Gz * p.N ^ (k + 1)))) := by rw [hX, hKT, hℓ'def, hell]
      _ ≤ _ := harith
      _ = _ := by rw [hAdef]
  have hcast : ∀ {f : R2 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ (k : ℕ∞) f := fun hf ↦
    hf.of_le (by exact_mod_cast le_top)
  rw [hm0, hp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfunθ]
    refine (Analysis.cnorm_add_le (hcast (hprodθ 0).1) (hcast (hprodθ 1).1)).trans ?_
    refine (add_le_add (hprodθ 0).2.2 (hprodθ 1).2.2).trans ?_
    rw [← ENNReal.ofReal_add hX0 hX0, ← two_mul]
    exact ENNReal.ofReal_le_ofReal h2X
  · rw [hfunω]; exact (hprodω 0).1.add (hprodω 1).1
  · rw [hfunω]
    exact (tsupport_add (fun x ↦ Tc 0 x * pd 0 Fω x) (fun x ↦ Tc 1 x * pd 1 Fω x)).trans
      (Set.union_subset (hprodω 0).2.1 (hprodω 1).2.1)
  · rw [hfunω]
    refine (Analysis.cnorm_add_le (hcast (hprodω 0).1) (hcast (hprodω 1).1)).trans ?_
    refine (add_le_add (hprodω 0).2.2 (hprodω 1).2.2).trans ?_
    rw [← ENNReal.ofReal_add hX0 hX0, ← two_mul]
    exact ENNReal.ofReal_le_ofReal h2X

end EulerBlowup.Ring.Layer
