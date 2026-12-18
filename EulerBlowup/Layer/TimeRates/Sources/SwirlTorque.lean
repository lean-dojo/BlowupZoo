/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.PresentationCalculus
import BoussinesqBlowup.Kit.SmoothODE
import EulerBlowup.Layer.Recipe.RowsG5O12.QuadraticSources
import EulerBlowup.Layer.TimeRates.PresRows
import PDE.FDeriv.PartialDeriv.WithinExtension

public import EulerBlowup.Layer.TimeRates.RowG4
import CAS.CEGA
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import EulerBlowup.Layer.TimeRates.RowsO7O9O10.RowO7

/-!
# Time rows of the quadratic swirl and curvature torque sources

Given time-dependent envelope bounds on the pieces up to `j` at order `m + 2 M + 3`, the `n`-th
time derivative of the quadratic swirl source of piece `j` satisfies the swirl time row with
exponent `-1 + 3β` (time row G5, `trow_G5`). The partial sum of the first pieces has envelope time
rows (`trow_G5_s_unq_4_aux_sumEnvT`). The source `κ_C` times the swirl of piece `j` times
`N l (∂_z X - ∂_z X(0))` satisfies the vorticity time row with exponent `-2β` (time row O8,
`trow_O8`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {g : RingGeom}

/-- An envelope time bound with constant `C₀` also holds with any larger constant `C' ≥ 0`. -/
private theorem trow_G5_s_unq_4_aux_etbMono {g : RingGeom} (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Z : ℕ → Layer.Pres2) {C₀ C' Lr : ℝ} {i n k : ℕ} {t : ℝ}
    (hlog : 1 ≤ Real.log p.N)
    (hC' : 0 ≤ C') (hle : C₀ ≤ C') (hLr : 0 ≤ Lr) (henv : 0 ≤ envScale p R i t)
    (hν : 0 ≤ B.nu κ p.N)
    (h : EnvTimeBoundAtR p R Z (fun _ ↦ C₀) Lr i n k t) :
      EnvTimeBoundAtR p R Z (fun _ ↦ C') Lr i n k t := by
  intro l q
  obtain ⟨h1, h2⟩ := h l q
  have hNpos : 0 < p.N := p.N_pos
  have hlp : 0 ≤ Layer.lamPow p (k + n) := Real.rpow_nonneg hNpos.le _
  have hc := BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (max_le hle hC') hlog
  have hrest : 0 ≤ Lr ^ n * envScale p R i t * Layer.lamPow p (k + n) := by positivity
  have hm : C₀ * Real.log p.N ^ C₀ * Lr ^ n * envScale p R i t * Layer.lamPow p (k + n) ≤
      C' * Real.log p.N ^ C' * Lr ^ n * envScale p R i t * Layer.lamPow p (k + n) := by nlinarith
  exact ⟨h1.trans (ENNReal.ofReal_le_ofReal hm),
    h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm (by positivity)))⟩

/-- The partial sum of the first `nn` pieces has no harmonic `0`, at most `2 ^ nn` harmonics, and
envelope time rows of size `nn G` for the swirl and `ν nn G l` for the vorticity, when each of those
pieces has rows `G` and `ν G l`. -/
theorem trow_G5_s_unq_4_aux_sumEnvT {g : RingGeom} (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (hab : B.tIn < B.τ) (jj nn : ℕ)
    {G : ℕ → ℝ → ℝ} {ν : ℝ} {jm imax : ℕ} (hG : ∀ n t, 0 ≤ G n t) (hν : 0 ≤ ν)
    (hlam1 : 1 ≤ p.N ^ (2 * p.β)) (hlamN : ∀ l : ℕ, 1 ≤ l → p.N ^ (2 * p.β) ≤ p.N * l)
    (hlamℓ : 1 ≤ p.N ^ (2 * p.β) * (p.gammaStar * p.ell))
    (h : ∀ i', 1 ≤ i' → i' ≤ nn → ∀ l : ℕ, 1 ≤ l → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i').th.g l q) (p.gammaStar * p.ell) G
        (p.N ^ (2 * p.β))
        (p.N * l) jm imax ∧
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i').om.g l q) (p.gammaStar * p.ell)
        (fun n t ↦ ν * G n t * l)
        (p.N ^ (2 * p.β)) (p.N * l) jm imax) :
    (∀ (q : Fin 2) (t : ℝ), (sumTo (pieceFam Pr p R Nprev jj) nn).th.g 0 q t = (fun _ ↦ 0) ∧
      (sumTo (pieceFam Pr p R Nprev jj) nn).om.g 0 q t = (fun _ ↦ 0)) ∧
    ((sumTo (pieceFam Pr p R Nprev jj) nn).th.L ≤ 2 ^ nn ∧
      (sumTo (pieceFam Pr p R Nprev jj) nn).om.L ≤ 2 ^ nn) ∧
    ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((sumTo (pieceFam Pr p R Nprev jj) nn).th.g l q)
        (p.gammaStar * p.ell)
        (fun n t ↦ nn * G n t) (p.N ^ (2 * p.β)) (p.N * l) jm imax ∧
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((sumTo (pieceFam Pr p R Nprev jj) nn).om.g l q)
        (p.gammaStar * p.ell)
        (fun n t ↦ ν * (nn * G n t) * l) (p.N ^ (2 * p.β)) (p.N * l) jm imax := by
  set Z := pieceFam Pr p R Nprev jj
  set F : ℕ → Layer.Pres2 := fun i ↦ Z (i + 1)
  have hsumTo : sumTo Z nn = Layer.Pres2.sum F nn := rfl
  have hstab := pjw_s_pot_6_auxdStable Pr p R Nprev jj
  have hFi : ∀ i, i + 1 ≤ jj → F i = piece Pr p R Nprev (i + 1) := fun i hi ↦ (hstab (i + 1)).1 hi
  have hFz : ∀ i, jj < i + 1 → F i = Layer.Pres2.zero := fun i hi ↦ (hstab (i + 1)).2 hi
  obtain ⟨hLth, hLom⟩ := Layer.piece_bands_auxLsum (F := F) (fun i ↦ by
      rcases le_or_gt (i + 1) jj with h' | h'
      · rw [hFi i h']
        obtain ⟨h1, h2, -⟩ := piece_bands_ring Pr p R Nprev (i + 1) (by omega)
        exact ⟨h1, h2⟩
      · rw [hFz i h']; exact ⟨Nat.zero_le _, Nat.zero_le _⟩) nn
  refine ⟨fun q t ↦ ⟨?_, ?_⟩, ⟨hLth, hLom⟩, fun l hl q ↦ ⟨?_, ?_⟩⟩
  · funext x
    rw [hsumTo, (Layer.pres2_sum_coef F 0 q t x nn).1]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases le_or_gt (i + 1) jj with hij | hij
    swap
    · rw [hFz i hij]; simp [Analysis.Pres.coef, Layer.Pres2.zero, Analysis.Pres.zero]
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), hFi i hij]
    obtain ⟨-, -, -, -, hz, -⟩ := piece_bands_ring Pr p R Nprev (i + 1) (by omega)
    rw [hz q t]
  · funext x
    rw [hsumTo, (Layer.pres2_sum_coef F 0 q t x nn).2]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases le_or_gt (i + 1) jj with hij | hij
    swap
    · rw [hFz i hij]; simp [Analysis.Pres.coef, Layer.Pres2.zero, Analysis.Pres.zero]
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), hFi i hij]
    obtain ⟨-, -, -, -, -, hz, -⟩ := piece_bands_ring Pr p R Nprev (i + 1) (by omega)
    rw [hz q t]
  · have hfun : (sumTo Z nn).th.g l q = fun t x ↦ ∑ i ∈ Finset.range nn,
        (F i).th.coef l q t x := by
      funext t x; rw [hsumTo, (Layer.pres2_sum_coef F l q t x nn).1]
    rw [hfun]
    refine Layer.timeRows_rowTh_quad_aux_etrSum hab (fun i t x ↦ (F i).th.coef l q t x) nn hG hlam1
        (hlamN l hl) hlamℓ
      (fun i hi ↦ ?_)
    have hcoef : (fun t x ↦ (F i).th.coef l q t x) = if l ≤
        (F i).th.L then (F i).th.g l q else fun _ _ ↦ 0 := by
      funext t x; unfold Analysis.Pres.coef; split_ifs <;> rfl
    rw [hcoef]
    split_ifs with hL
    · rcases le_or_gt (i + 1) jj with hij | hij
      · rw [hFi i hij]; exact (h (i + 1) (by omega) (by omega) l hl q).1
      · rw [hFz i hij] at hL; change l ≤ 0 at hL; omega
    · exact Layer.timeRows_rowTh_quad_aux_etrZero hG hlam1 (hlamN l hl) hlamℓ
  · have hfun : (sumTo Z nn).om.g l q = fun t x ↦ ∑ i ∈ Finset.range nn,
        (F i).om.coef l q t x := by
      funext t x; rw [hsumTo, (Layer.pres2_sum_coef F l q t x nn).2]
    rw [hfun]
    have hνG' : ∀ n t, 0 ≤ ν * G n t * l :=
      fun n t ↦ mul_nonneg (mul_nonneg hν (hG n t)) (Nat.cast_nonneg l)
    have key := Layer.timeRows_rowTh_quad_aux_etrSum hab (G := fun n t ↦ ν * G n t * l) (fun i t x ↦
        (F i).om.coef l q t x) nn
      hνG' hlam1 (hlamN l hl) hlamℓ (fun i hi ↦ by
        have hcoef : (fun t x ↦ (F i).om.coef l q t x) = if l ≤
            (F i).om.L then (F i).om.g l q else fun _ _ ↦ 0 := by
          funext t x; unfold Analysis.Pres.coef; split_ifs <;> rfl
        rw [hcoef]
        split_ifs with hL
        · rcases le_or_gt (i + 1) jj with hij | hij
          · rw [hFi i hij]; exact (h (i + 1) (by omega) (by omega) l hl q).2
          · rw [hFz i hij] at hL; change l ≤ 0 at hL; omega
        · exact Layer.timeRows_rowTh_quad_aux_etrZero hνG' hlam1 (hlamN l hl) hlamℓ)
    exact Layer.timeRows_rowTh_quad_aux_etrMono key (fun n _ t _ ↦ le_of_eq (by ring))

set_option maxHeartbeats 800000 in
-- 226998 heartbeats: 25 `simp`, 23 `positivity`, 22 `linarith`; 468-line proof, 14-line statement
/-- Time row G5: given time-dependent envelope bounds on the pieces up to `j` at order
`m + 2 M + 3`, the `n`-th time derivative of the quadratic swirl source of piece `j` satisfies the
swirl time row with exponent `-1 + 3β`. -/
theorem trow_G5 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m n j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L → n ≤ jt →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      j ≤ p.M →
      EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ) j n
        (m + 2 * p.M + 3) →
      TimeRowHoldsGamma (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C
        (L + bbar * B.sigma κ) j n m .G5 (-1 + 3 * p.β) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun k n i _ C₀ ↦ ⟨0, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N2, hN2⟩ := envTimeRows_of_envTimeBound_ring g β Cg
  obtain ⟨c, hc1, N3, hN3⟩ := timeRows_phaseFactors_ring g β Cg
  obtain ⟨N4, hN4⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by linarith)
  refine ⟨max N2 (max N3 N4), fun k n i hi C₀ ↦ ?_⟩
  obtain ⟨Cq, hCq, eq, hq⟩ := timeRows_quad_pres_ring g n k Mβ (2 ^ i)
  set C₁ : ℝ := max C₀ 1
  have hC₁0 : 0 ≤ C₁ := le_trans zero_le_one (le_max_right _ _)
  set CF : ℝ := (((k + 2 * Mβ + 2 + 1 : ℕ) : ℝ)) * C₁ with hCF
  have hCF0 : 0 ≤ CF := by rw [hCF]; positivity
  set c' : ℝ := c + 1 / 2 with hc'
  set A₀ : ℝ :=
    4 * (Cq * (2 + 2 * c') ^ eq * ((n : ℝ) + 1) ^ 2 * i * CF ^ 2 * (2 * Layer.rowG c' (n + 1)) ^ n *
    ((2 : ℝ) ^ i + 1) ^ 3) with hA₀
  set a₀ : ℝ := |Cg| * (2 * (eq : ℝ) + n + 1) + 2 * CF with ha₀
  clear_value A₀ a₀
  refine ⟨max (32 * A₀) a₀, ?_⟩
  intro p hpβ hpN κ B R K Nprev hRH hA j L hBg _ hnj bbar hbbar _ _ hEnv
  unfold TimeRowHoldsGamma
  intro l s
  have hpN2 : N2 ≤ p.N := le_trans (le_max_left _ _) hpN
  have hpN3 : N3 ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hpN
  have hpN4 : N4 ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hpN
  have hpM : p.M = Mβ := by simp only [Layer.LayerParams.M, hpβ, hMβ]
  have hG := hRH.gauge
  have hwf := hRH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hg1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hg0 : 0 ≤ p.gauge Cg := by linarith
  have hgpow : ∀ e : ℝ, 0 ≤ e → p.gauge Cg ^ e ≤ Real.log p.N ^ (|Cg| * e) := by
    intro e he
    unfold Layer.LayerParams.gauge
    rw [← Real.rpow_mul hlog0]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (mul_le_mul_of_nonneg_right (le_abs_self Cg) he)
  have hP : ∀ t ∈ Icc B.tIn B.τ,
      PhaseRegimeRing g (R.X t) Mβ p.gammaStar K.CX (p.gammaStar * p.ell) := by
    intro t ht; rw [← hpM]; exact hRH.phase t ht
  have hγ1 : 1 ≤ p.gammaStar := (hP B.tIn (left_mem_Icc.2 hab.le)).one_le_γ
  have hCX0 : 0 < K.CX := (hP B.tIn (left_mem_Icc.2 hab.le)).CX_pos
  have hZi : pieceFam Pr p R Nprev i i = piece Pr p R Nprev i :=
    (pjw_s_pot_6_auxdStable Pr p R Nprev i i).1 le_rfl
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have hL1 : 1 ≤ L := hP1.trans hBg.planar.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  set Lr : ℝ := L + bbar * B.sigma κ with hLr
  have hLLr : L ≤ Lr := by rw [hLr]; linarith [mul_nonneg hbbar hσ0]
  have hLr1 : 1 ≤ Lr := hL1.trans hLLr
  have hLr0 : 0 ≤ Lr := by linarith
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
  have hgr0 : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ R.growth t := fun t ht ↦ (hA t ht).1
  have henv0 : ∀ i', 1 ≤ i' → ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i' t := fun i' hi' t ht ↦
    (envScale_le_envScale_one_ring p R t (hgr0 t ht) hN1' i' hi').1
  have hlp0 : ∀ a : ℕ, 0 ≤ Layer.lamPow p a := fun a ↦ Real.rpow_nonneg hNpos.le _
  have hlam1 : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1' (by linarith [p.β_pos])
  have hlamℓ : 1 ≤ p.N ^ (2 * p.β) * (p.gammaStar * p.ell) := by
    unfold Layer.LayerParams.ell
    rw [show p.N ^ (2 * p.β) * (p.gammaStar * p.N ^ (-(2 * p.β))) =
      p.gammaStar * (p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β))) by ring, ← Real.rpow_add hNpos]
    norm_num; exact hγ1
  have hlamN : ∀ l : ℕ, 1 ≤ l → p.N ^ (2 * p.β) ≤ p.N * l := by
    intro l hl
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    calc p.N ^ (2 * p.β) ≤ p.N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1'
          (by linarith [p.β_le])
      _ = p.N * 1 := by rw [Real.rpow_one, mul_one]
      _ ≤ p.N * l := by gcongr
  have hlpow : ∀ a : ℕ, (p.N ^ (2 * p.β)) ^ a = Layer.lamPow p a := by
    intro a; rw [Layer.lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hMX := Xt_le_gauge_ring g Cg p R K Nprev hRH
  have hXr0 := hN3 p hpβ hpN3 R K Nprev hRH hA n L (bgTimeDataRing_mono hBg hnj)
      (p.gauge Cg ^ 2) hMX hL1
  have hXr : Layer.PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * (p.gammaStar * p.ell)) n
      (c * (1 + |p.gauge Cg ^ 2|)) K.P
      (Layer.rowG c (n + 1) * (L + K.P ^ 2)) :=
        Layer.timeRows_rowTh_quad_aux_ptrMono hXr0 (Nat.le_succ n)
  have hgaugelam : p.gauge Cg ≤ p.N ^ (2 * p.β) := by
    have h1 := hN4 p.N hpN4
    rw [one_mul] at h1
    unfold Layer.LayerParams.gauge
    rw [hpβ]; exact h1
  have hmulam : K.P ≤ p.N ^ (2 * p.β) := hG.P.trans hgaugelam
  have hr0lam : g.r₀⁻¹ ≤ p.N ^ (2 * p.β) := hRH.r0_gauge.2.trans hgaugelam
  set Θ : ℝ := Layer.rowG c (n + 1) * (L + K.P ^ 2) with hΘ
  have hrowc1 : 1 ≤ Layer.rowG c (n + 1) := by unfold Layer.rowG; exact one_le_pow₀ hc1
  have hΘL : L ≤ Θ := by
    rw [hΘ]
    calc L = 1 * L := (one_mul L).symm
      _ ≤ Layer.rowG c (n + 1) * (L + K.P ^ 2) :=
        mul_le_mul hrowc1 (le_add_of_nonneg_right (by positivity)) hL0 (by linarith)
  have hΘP : K.P ≤ Θ := by
    rw [hΘ]
    have hP2 : K.P ≤ K.P ^ 2 := le_self_pow₀ hP1 two_ne_zero
    calc K.P = 1 * K.P := (one_mul _).symm
      _ ≤ Layer.rowG c (n + 1) * (L + K.P ^ 2) :=
        mul_le_mul hrowc1 (hP2.trans (le_add_of_nonneg_left hL0)) hP0 (by linarith)
  have hΘ0 : 0 ≤ Θ := hL0.trans hΘL
  have hxc_ok : ∀ t ∈ Icc B.tIn B.τ, g.NodeOK (B.xc t) := hwf.node_ok
  have hxc_sm : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ) := hBg.smoothXc
  have hxc_rows : ∀ a, 1 ≤ a → a ≤ n → ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a B.xc (Icc B.tIn B.τ) t‖ ≤ 1 * Θ ^ a := by
    intro a ha han t ht
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have h1 := hBg.dtXc a' (by omega) t ht
    refine h1.trans ?_
    rw [one_mul, pow_succ]
    calc K.P * L ^ a' = L ^ a' * K.P := mul_comm _ _
      _ ≤ Θ ^ a' * Θ := mul_le_mul (pow_le_pow_left₀ hL0 hΘL a') hΘP hP0 (pow_nonneg hΘ0 _)
  obtain ⟨ρ', hρ', hρsupp⟩ := seedSupp_closedBall_ring Pr p R K Nprev Cg hRH
  set Gpc : ℕ → ℕ → ℝ → ℝ :=
    fun i' n' t ↦ CF * Real.log p.N ^ CF * Lr ^ n' * envScale p R i' t * Layer.lamPow p n' with hGpc
  have hGpc0 : ∀ i', 1 ≤ i' → ∀ n', ∀ t ∈ Icc B.tIn B.τ, 0 ≤ Gpc i' n' t := by
    intro i' hi' n' t ht; simp only [hGpc]; have := henv0 i' hi' t ht; have := hlp0 n'; positivity
  have hET : ∀ i', 1 ≤ i' → i' ≤ i → ∀ l' : ℕ, 1 ≤ l' → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i').th.g l' q)
        (p.gammaStar * p.ell) (Gpc i')
        (p.N ^ (2 * p.β)) (p.N * l') n (k + 2 * Mβ + 2) ∧
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i').om.g l' q) (p.gammaStar * p.ell)
        (fun n' t ↦ B.nu κ p.N * Gpc i' n' t * l') (p.N ^ (2 * p.β)) (p.N * l') n
          (k + 2 * Mβ + 2) := by
    intro i' hi' hi'i l' hl' q
    have hEi : ∀ n' ≤ n, ∀ k' ≤ k + 2 * Mβ + 2, ∀ t ∈ Icc B.tIn B.τ,
        EnvTimeBoundAtR p R (pieces Pr p R Nprev) (fun _ ↦ C₁) Lr i' n' k' t := by
      intro n' hn' k' hk' t ht
      exact trow_G5_s_unq_4_aux_etbMono p R (pieces Pr p R Nprev) hlog1 hC₁0 (le_max_left _ _) hLr0
          (henv0 i' hi' t ht) hν0
        (hEnv i' hi' hi'i n' hn' k' (by rw [hpM]; omega) t ht)
    have hsm : ∀ (l : ℕ) (q : Fin 2),
        Layer.EnvSmooth (Icc B.tIn B.τ) (((pieces Pr p R Nprev) i').th.g l q) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ) (((pieces Pr p R Nprev) i').om.g l q) := by
      intro l q
      have h := piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hRH i' hi' l q
      exact ⟨h.1, h.2.1⟩
    have hsupp : ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B.tIn B.τ,
        tsupport (((pieces Pr p R Nprev) i').th.g l q t) ⊆ Metric.closedBall 0 ρ' ∧
          tsupport (((pieces Pr p R Nprev) i').om.g l q t) ⊆ Metric.closedBall 0 ρ' := by
      intro l q t ht
      obtain ⟨hall, -⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hRH t ht
      obtain ⟨h1, h2, -, -⟩ := hall i' hi' l q
      exact ⟨h1.trans (hρsupp t ht), h2.trans (hρsupp t ht)⟩
    obtain ⟨hth, hom⟩ := hN2 p hpβ hpN2 R K Nprev hRH hA (pieces Pr p R Nprev) (fun _ ↦ C₁) Lr i' n
        (k + 2 * Mβ + 2) hi'
      (fun _ ↦ hC₁0) hLr0 hsm ρ' hρ' hsupp hEi l' hl' q
    constructor
    · refine Layer.timeRows_rowTh_quad_aux_etrMono hth (fun n' _ t _ ↦ le_of_eq ?_)
      simp only [hGpc]
      rw [show (∑ _ ∈ Finset.range (k + 2 * Mβ + 2 + 1), C₁) = CF from by cas]
    · refine Layer.timeRows_rowTh_quad_aux_etrMono hom (fun n' _ t _ ↦ le_of_eq ?_)
      simp only [hGpc]
      rw [show (∑ _ ∈ Finset.range (k + 2 * Mβ + 2 + 1), C₁) = CF from by cas]
      ring
  have hGle : ∀ i', 1 ≤ i' → ∀ n', ∀ t ∈ Icc B.tIn B.τ, Gpc i' n' t ≤ Gpc 1 n' t := by
    intro i' hi' n' t ht
    simp only [hGpc]
    have := (envScale_le_envScale_one_ring p R t (hgr0 t ht) hN1' i' hi').2
    have := hlp0 n'
    gcongr
  have hETc : ∀ i', 1 ≤ i' → i' ≤ i → ∀ l' : ℕ, 1 ≤ l' → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i').th.g l' q)
        (p.gammaStar * p.ell) (Gpc 1)
        (p.N ^ (2 * p.β)) (p.N * l') n (k + 2 * Mβ + 2) ∧
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i').om.g l' q) (p.gammaStar * p.ell)
        (fun n' t ↦ B.nu κ p.N * Gpc 1 n' t * l') (p.N ^ (2 * p.β)) (p.N * l') n
          (k + 2 * Mβ + 2) := by
    intro i' hi' hi'i l' hl' q
    obtain ⟨h1, h2⟩ := hET i' hi' hi'i l' hl' q
    exact ⟨Layer.timeRows_rowTh_quad_aux_etrMono h1 (fun n' _ t ht ↦ hGle i' hi' n' t ht),
      Layer.timeRows_rowTh_quad_aux_etrMono h2 (fun n' _ t ht ↦
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hGle i' hi' n' t ht) hν0)
          (Nat.cast_nonneg l'))⟩
  have hG10 : ∀ n' t, 0 ≤ max 0 (Gpc 1 n' t) := fun n' t ↦ le_max_left _ _
  have hS := trow_G5_s_unq_4_aux_sumEnvT Pr p R Nprev hab i i
      (G := fun n' t ↦ max 0 (Gpc 1 n' t)) hG10 hν0
    hlam1 hlamN hlamℓ (fun i' hi' hi'i l' hl' q ↦ by
      obtain ⟨h1, h2⟩ := hETc i' hi' hi'i l' hl' q
      exact ⟨Layer.timeRows_rowTh_quad_aux_etrMono h1 (fun n' _ t _ ↦ le_max_right _ _),
        Layer.timeRows_rowTh_quad_aux_etrMono h2 (fun n' _ t _ ↦
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hν0)
            (Nat.cast_nonneg l'))⟩)
  have hS' := trow_G5_s_unq_4_aux_sumEnvT Pr p R Nprev hab i (i - 1)
    (G := fun n' t ↦ max 0 (Gpc 1 n' t)) hG10 hν0 hlam1 hlamN hlamℓ (fun i' hi' hi'i l' hl' q ↦ by
      obtain ⟨h1, h2⟩ := hETc i' hi' (hi'i.trans (Nat.sub_le i 1)) l' hl' q
      exact ⟨Layer.timeRows_rowTh_quad_aux_etrMono h1 (fun n' _ t _ ↦ le_max_right _ _),
        Layer.timeRows_rowTh_quad_aux_etrMono h2 (fun n' _ t _ ↦
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hν0)
            (Nat.cast_nonneg l'))⟩)
  obtain ⟨hS0, ⟨hSLth, -⟩, hSE⟩ := hS
  obtain ⟨hS0', ⟨-, hSLom'⟩, hSE'⟩ := hS'
  obtain ⟨hLith, hLiom, -, -, hZ0th, hZ0om, -⟩ := piece_bands_ring Pr p R Nprev i hi
  have h2i : (2 : ℕ) ^ (i - 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le i 1)
  set G1a : ℕ → ℝ → ℝ := fun n' t ↦ B.nu κ p.N * max 0 (Gpc i n' t) with hG1a
  set G2a : ℕ → ℝ → ℝ := fun n' t ↦ (i : ℝ) * max 0 (Gpc 1 n' t) with hG2a
  set G1b : ℕ → ℝ → ℝ := fun n' t ↦
      B.nu κ p.N * ((((i - 1 : ℕ)) : ℝ) * max 0 (Gpc 1 n' t)) with hG1b
  set G2b : ℕ → ℝ → ℝ := fun n' t ↦ max 0 (Gpc i n' t) with hG2b
  have hG1a0 : ∀ n' t, 0 ≤ G1a n' t := fun n' t ↦ by simp only [hG1a]; positivity
  have hG2a0 : ∀ n' t, 0 ≤ G2a n' t := fun n' t ↦ by simp only [hG2a]; positivity
  have hG1b0 : ∀ n' t, 0 ≤ G1b n' t := fun n' t ↦ by simp only [hG1b]; positivity
  have hG2b0 : ∀ n' t, 0 ≤ G2b n' t := fun n' t ↦ by simp only [hG2b]; positivity
  have hEPa : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (pieceFam Pr p R Nprev i i).om.L → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((pieceFam Pr p R Nprev i i).om.g l' q)
        (p.gammaStar * p.ell)
        (fun n' t ↦ G1a n' t * l')
        (p.N ^ (2 * p.β)) (p.N * l') n (k + 2 * Mβ + 2) := by
    intro l' hl' _ q
    rw [hZi]
    refine Layer.timeRows_rowTh_quad_aux_etrMono (hET i hi le_rfl l' hl' q).2 (fun n' _ t _ ↦ ?_)
    simp only [hG1a]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hν0)
        (Nat.cast_nonneg l')
  have hEQa : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (sumTo (pieceFam Pr p R Nprev i) i).th.L → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((sumTo (pieceFam Pr p R Nprev i) i).th.g l' q)
        (p.gammaStar * p.ell) G2a
        (p.N ^ (2 * p.β)) (p.N * l') n (k + 2 * Mβ + 2) := fun l' hl' _ q ↦ (hSE l' hl' q).1
  have hEPb : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (sumTo (pieceFam Pr p R Nprev i) (i - 1)).om.L →
      ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((sumTo (pieceFam Pr p R Nprev i) (i - 1)).om.g l' q)
        (p.gammaStar * p.ell)
        (fun n' t ↦ G1b n' t * l') (p.N ^ (2 * p.β)) (p.N * l') n (k + 2 * Mβ + 2) :=
          fun l' hl' _ q ↦ (hSE' l' hl' q).2
  have hEQb : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (pieceFam Pr p R Nprev i i).th.L → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((pieceFam Pr p R Nprev i i).th.g l' q)
        (p.gammaStar * p.ell) G2b
        (p.N ^ (2 * p.β)) (p.N * l') n (k + 2 * Mβ + 2) := by
    intro l' hl' _ q
    rw [hZi]
    exact Layer.timeRows_rowTh_quad_aux_etrMono (hET i hi le_rfl l' hl' q).1
        (fun n' _ t _ ↦ le_max_right _ _)
  have hPa := hq hab B.xc hxc_ok hxc_sm R.X p.gammaStar K.CX (p.gammaStar * p.ell)
      (c * (1 + |p.gauge Cg ^ 2|)) K.P Θ 1
    hP hXr le_rfl hxc_rows p.N hN1' (pieceFam Pr p R Nprev i i).om
    (sumTo (pieceFam Pr p R Nprev i) i).th G1a G2a (p.N ^ (2 * p.β)) hG1a0
      hG2a0 hmulam hr0lam
    (by rw [hZi]; exact hLiom) hSLth (fun q t ↦ by
      rw [hZi]; exact hZ0om q t) (fun q t ↦ (hS0 q t).1) hEPa hEQa l s
  have hPb := hq hab B.xc hxc_ok hxc_sm R.X p.gammaStar K.CX (p.gammaStar * p.ell)
      (c * (1 + |p.gauge Cg ^ 2|)) K.P Θ 1
    hP hXr le_rfl hxc_rows p.N hN1' (sumTo (pieceFam Pr p R Nprev i) (i - 1)).om
    (pieceFam Pr p R Nprev i i).th G1b G2b (p.N ^ (2 * p.β)) hG1b0 hG2b0 hmulam hr0lam
    (hSLom'.trans h2i) (by rw [hZi]; exact hLith) (fun q t ↦ (hS0' q t).2) (fun q t ↦ by
      rw [hZi]; exact hZ0th q t)
    hEPb hEQb l s
  set D1 := Analysis.Pres.dot (fun q ↦ vMpres g B.xc Mβ R.X p.N (pieceFam Pr p R Nprev i i).om q)
    (fun q ↦ Layer.presGrad R.X p.N q (sumTo (pieceFam Pr p R Nprev i) i).th) with hD1
  set D2 := Analysis.Pres.dot (fun q ↦
      vMpres g B.xc Mβ R.X p.N (sumTo (pieceFam Pr p R Nprev i) (i - 1)).om q)
    (fun q ↦ Layer.presGrad R.X p.N q (pieceFam Pr p R Nprev i i).th) with hD2
  have hquad : Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev i) i .G5 =
      Analysis.Pres.Ppos (Analysis.Pres.add D1 D2) := by
    rw [hD1, hD2, ← hpM]; rfl
  set bq : ℝ := p.gammaStar + K.CX + c * (1 + |p.gauge Cg ^ 2|) + 1 with hbq
  set Ta : ℕ → ℝ → ℝ := fun n' t ↦ Cq * bq ^ eq * (Layer.phaseConv2 G1a G2a (K.P * Θ) n' t *
    (((2 ^ i : ℕ) : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) with hTa
  set Tb : ℕ → ℝ → ℝ := fun n' t ↦ Cq * bq ^ eq * (Layer.phaseConv2 G1b G2b (K.P * Θ) n' t *
    (((2 ^ i : ℕ) : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) with hTb
  have hDa : Layer.EnvSmooth (Icc B.tIn B.τ) (D1.g l s) ∧ ∀ n' ≤ n, ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n' (fun s' ↦ D1.g l s s' x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Ta n' t) := hPa
  have hDb : Layer.EnvSmooth (Icc B.tIn B.τ) (D2.g l s) ∧ ∀ n' ≤ n, ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n' (fun s' ↦ D2.g l s s' x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Tb n' t) := hPb
  have hcoef : ∀ (D : Analysis.Pres) (T : ℕ → ℝ → ℝ),
      (Layer.EnvSmooth (Icc B.tIn B.τ) (D.g l s) ∧ ∀ n' ≤ n, ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (fun x ↦
          iteratedDerivWithin n' (fun s' ↦ D.g l s s' x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (T n' t)) →
      Layer.EnvSmooth (Icc B.tIn B.τ) (fun t x ↦ D.coef l s t x) ∧ ∀ n' ≤ n, ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (fun x ↦
          iteratedDerivWithin n' (fun s' ↦ D.coef l s s' x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (T n' t) := by
    intro D T h
    by_cases hL : l ≤ D.L
    · have e : ∀ t x, D.coef l s t x = D.g l s t x := fun t x ↦ by simp [Analysis.Pres.coef, hL]
      simp only [e]; exact h
    · have e : ∀ t x, D.coef l s t x = 0 := fun t x ↦ by simp [Analysis.Pres.coef, hL]
      simp only [e]
      refine ⟨contDiffOn_const, fun n' _ t _ ↦ ?_⟩
      have h0 : (fun _ : R2 ↦ iteratedDerivWithin n' (fun _ : ℝ ↦ (0 : ℝ)) (Icc B.tIn B.τ) t) =
          fun _ ↦ 0 := by
        norm_num
      rw [h0]; exact Layer.cnorm_zero_fun_le k _
  obtain ⟨hc1s, hc1b⟩ := hcoef D1 Ta hDa
  obtain ⟨hc2s, hc2b⟩ := hcoef D2 Tb hDb
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have e0 : ∀ t x, (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev i) i .G5).g 0 s t x = 0 := by
      intro t x; rw [hquad]; rfl
    refine ⟨?_, fun t _ ↦ ?_⟩
    · have e : (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev i) i .G5).g 0 s = fun _ _ ↦ 0 :=
        funext fun t ↦ funext fun x ↦ e0 t x
      rw [e]; exact contDiffOn_const
    · have h0 : (fun x : R2 ↦ iteratedDerivWithin n
          (fun s' ↦ (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev i) i .G5).g 0 s s' x)
            (Icc B.tIn B.τ) t) = fun _ ↦ 0 := by
        funext x; simp only [e0]; rw [iteratedDerivWithin_const]; split_ifs <;> rfl
      rw [h0]; unfold trowRhsTh; exact Layer.cnorm_zero_fun_le k _
  have e : (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev i) i .G5).g l s = fun t x ↦
      D1.coef l s t x + D2.coef l s t x := by
    funext t x
    rw [hquad]
    change (if l = 0 then (0 : ℝ) else (Analysis.Pres.add D1 D2).g l s t x) = _
    rw [ite_eq_right (by omega)]
    rfl
  rw [e]
  refine ⟨hc1s.add hc2s, fun t ht ↦ ?_⟩
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hsplit :
      (fun x ↦ iteratedDerivWithin n (fun s' ↦
        D1.coef l s s' x + D2.coef l s s' x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin n (fun s' ↦ D1.coef l s s' x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin n (fun s' ↦ D2.coef l s s' x) (Icc B.tIn B.τ) t := by
    funext x
    exact iteratedDerivWithin_fun_add ht hUq
      (((Layer.timeRows_mul_fun_aux_tslice hab _ hc1s x) t ht).of_le (by exact_mod_cast le_top))
      (((Layer.timeRows_mul_fun_aux_tslice hab _ hc2s x) t ht).of_le (by exact_mod_cast le_top))
  rw [hsplit]
  unfold trowRhsTh
  have hR0 : 0 ≤ K.P * Θ := by positivity
  obtain ⟨hP2a, -⟩ := Layer.timeRows_quad_pres_aux_pcTwo G1a G2a (K.P * Θ) n t
    (fun a ↦ hG1a0 a t) (fun a ↦ hG2a0 a t) hR0
  obtain ⟨hP2b, -⟩ := Layer.timeRows_quad_pres_aux_pcTwo G1b G2b (K.P * Θ) n t
    (fun a ↦ hG1b0 a t) (fun a ↦ hG2b0 a t) hR0
  have hTan : 0 ≤ Ta n t := by simp only [hTa]; positivity
  have hTbn : 0 ≤ Tb n t := by simp only [hTb]; positivity
  refine (Layer.cnorm_add_le_ofReal (Layer.timeRows_mul_fun_aux_xsmooth hab _ hc1s n t ht)
    (Layer.timeRows_mul_fun_aux_xsmooth hab _ hc2s n t ht) hTan hTbn (hc1b n le_rfl t ht)
      (hc2b n le_rfl t ht)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  set E1 : ℝ := envScale p R 1 t with hE1
  set Ei : ℝ := envScale p R i t with hEi
  have hE10 : 0 ≤ E1 := henv0 1 le_rfl t ht
  have hEi0 : 0 ≤ Ei := henv0 i hi t ht
  have henv1 : E1 ≤ 64 * p.N ^ (-1 + p.β) := by
    have h64 : R.growth t * p.thetaSeed ≤ 64 * p.N ^ (-1 + p.β) :=
      (hA t ht).2.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hNpos.le _))
    rw [hE1]; unfold envScale
    simp only [Nat.cast_one, sub_self, mul_zero, neg_zero, Real.rpow_zero, mul_one]
    exact h64
  have hGgeo : ∀ i' a, Gpc i' a t = CF * Real.log p.N ^ CF * envScale p R i' t *
      (Lr * p.N ^ (2 * p.β)) ^ a := by
    intro i' a; simp only [hGpc]; rw [mul_pow, hlpow]; ring
  have hmaxG : ∀ i', 1 ≤ i' → ∀ a, max 0 (Gpc i' a t) = Gpc i' a t :=
    fun i' hi' a ↦ max_eq_right (hGpc0 i' hi' a t ht)
  have him1 : (((i - 1 : ℕ)) : ℝ) ≤ i := by exact_mod_cast Nat.sub_le i 1
  have hrowc'1 : 1 ≤ Layer.rowG c' (n + 1) := by
    unfold Layer.rowG; exact one_le_pow₀ (by rw [hc']; linarith)
  have hrowcc' : Layer.rowG c (n + 1) ≤ Layer.rowG c' (n + 1) := by
    unfold Layer.rowG; exact pow_le_pow_left₀ (by linarith) (by rw [hc']; linarith) _
  have hσ1 : (1 : ℝ) ≤ 2 * p.gauge Cg * Layer.rowG c' (n + 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) hrowc'1
  have hRle : K.P * Θ ≤ Lr * (2 * p.gauge Cg * Layer.rowG c' (n + 1)) := by
    rw [hΘ]
    have h1 : L + K.P ^ 2 ≤ 2 * Lr := by linarith [hBg.planar.P2_le]
    have h2 : K.P ≤ p.gauge Cg := hG.P
    calc K.P * (Layer.rowG c (n + 1) * (L + K.P ^ 2)) ≤
          p.gauge Cg * (Layer.rowG c' (n + 1) * (2 * Lr)) :=
          mul_le_mul h2 (mul_le_mul hrowcc' h1 (by positivity) (by linarith)) (by positivity) hg0
      _ = Lr * (2 * p.gauge Cg * Layer.rowG c' (n + 1)) := by ring
  obtain ⟨hk0, _, -⟩ := hG.kappa
  have hA1 := hG.Aflat.1
  have hA0 : 0 < B.Aflat := by linarith
  have hσpos : 0 < B.sigma κ := by
    unfold Layer.Background.sigma; exact Real.sqrt_pos.2 (mul_pos hk0 hA0)
  have hνσ : B.nu κ p.N / p.N ≤ B.sigma κ := by
    have eν : B.nu κ p.N / p.N = Real.sqrt (κ / B.Aflat) := by
      unfold Layer.Background.nu; field_simp
    rw [eν]; unfold Layer.Background.sigma
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hA0]
    have h1 : κ ≤ κ * B.Aflat := by simpa using mul_le_mul_of_nonneg_left hA1 hk0.le
    have h2 : κ * B.Aflat ≤ κ * B.Aflat * B.Aflat := le_mul_of_one_le_right (by positivity) hA1
    exact h1.trans h2
  have hpcA := Layer.timeRows_rowTh_quad_aux_pc2geo G1a G2a (K.P * Θ)
    (B.nu κ p.N * ((CF * Real.log p.N ^ CF) * Ei)) ((i : ℝ) * ((CF * Real.log p.N ^ CF) * E1)) Lr
      (p.N ^ (2 * p.β))
    (2 * p.gauge Cg * Layer.rowG c' (n + 1)) n t
    (by positivity) (by positivity) hLr0 hlam1 hσ1 hR0 hRle
    (fun a _ ↦ ⟨hG1a0 a t, le_of_eq (by simp only [hG1a]; rw [hmaxG i hi, hGgeo, hEi]; ring)⟩)
    (fun a _ ↦
      ⟨hG2a0 a t, le_of_eq (by simp only [hG2a]; rw [hmaxG 1 le_rfl, hGgeo, hE1]; ring)⟩)
  have hpcB := Layer.timeRows_rowTh_quad_aux_pc2geo G1b G2b (K.P * Θ)
    (B.nu κ p.N * ((i : ℝ) * ((CF * Real.log p.N ^ CF) * E1))) ((CF * Real.log p.N ^ CF) * Ei) Lr
      (p.N ^ (2 * p.β))
    (2 * p.gauge Cg * Layer.rowG c' (n + 1)) n t
    (by positivity) (by positivity) hLr0 hlam1 hσ1 hR0 hRle
    (fun a _ ↦ ⟨hG1b0 a t, by
      simp only [hG1b]; rw [hmaxG 1 le_rfl, hGgeo, hE1]
      have h0 : 0 ≤ B.nu κ p.N *
          (CF * Real.log p.N ^ CF * envScale p R 1 t * (Lr * p.N ^ (2 * p.β)) ^ a) := by
        have := hlp0 a; positivity
      nlinarith only [h0, him1]⟩)
    (fun a _ ↦ ⟨hG2b0 a t, le_of_eq (by simp only [hG2b]; rw [hmaxG i hi, hGgeo, hEi])⟩)
  set PC : ℝ := ((n : ℝ) + 1) ^ 2 * (B.nu κ p.N * (i : ℝ) * (CF * Real.log p.N ^ CF) ^ 2 * E1 * Ei *
    (Lr ^ n * (p.N ^ (2 * p.β) * (2 * p.gauge Cg * Layer.rowG c' (n + 1))) ^ n)) with hPC
  have hpcA' : Layer.phaseConv2 G1a G2a (K.P * Θ) n t ≤ PC :=
    hpcA.trans (le_of_eq (by rw [hPC]; ring))
  have hpcB' : Layer.phaseConv2 G1b G2b (K.P * Θ) n t ≤ PC :=
    hpcB.trans (le_of_eq (by rw [hPC]; ring))
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have hc'0 : 0 ≤ c' := by rw [hc']; linarith
  have hbq1 : 1 ≤ bq := by
    rw [hbq]; have : 0 ≤ c * (1 + |p.gauge Cg ^ 2|) := by positivity
    linarith
  have hbqle : bq ≤ (2 + 2 * c') * p.gauge Cg ^ 2 := by
    rw [hbq, hc', abs_of_nonneg (by positivity : (0 : ℝ) ≤ p.gauge Cg ^ 2)]
    have hg2 : p.gauge Cg ≤ p.gauge Cg ^ 2 := le_self_pow₀ hg1 two_ne_zero
    have hg21 : 1 ≤ p.gauge Cg ^ 2 := hg1.trans hg2
    have h1 : p.gammaStar ≤ p.gauge Cg ^ 2 := hG.gammaStar.trans hg2
    have h2 : K.CX ≤ p.gauge Cg ^ 2 := hG.CX.trans hg2
    have h3 : c * (1 + p.gauge Cg ^ 2) ≤ c * (p.gauge Cg ^ 2 + p.gauge Cg ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    nlinarith only [h1, h2, h3, hg21]
  set PCσ : ℝ := ((n : ℝ) + 1) ^ 2 *
      (B.nu κ p.N / B.sigma κ * (i : ℝ) * (CF * Real.log p.N ^ CF) ^ 2 * E1 * Ei *
    (Lr ^ n * (p.N ^ (2 * p.β) * (2 * p.gauge Cg * Layer.rowG c' (n + 1))) ^ n)) with hPCσ
  have hPCdiv : PC / B.sigma κ = PCσ := by rw [hPC, hPCσ]; field_simp
  have hνσN : B.nu κ p.N / B.sigma κ / p.N ≤ p.gauge Cg := by
    rw [div_right_comm]
    exact ((div_le_one hσpos).2 hνσ).trans hg1
  have henv1' : E1 / 32 ≤ 2 * p.N ^ (-1 + p.β) := by linarith
  have hT1 : ∀ T : ℝ, 0 ≤ T → T ≤ PC →
      Cq * bq ^ eq * (T * (((2 ^ i : ℕ) : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) ≤
      B.sigma κ * ((A₀ / 2) * Real.log p.N ^ a₀ * Lr ^ n * (32 * Ei) * Layer.lamPow p (k + n) *
        p.N ^ (-1 + 3 * p.β)) := by
    intro T hT0 hT
    have hb := Layer.timeRows_rowTh_quad_aux_book p Cq c' Cg CF (E1 / 32) (32 * Ei) Lr
        (B.nu κ p.N / B.sigma κ) PCσ (T / B.sigma κ) bq A₀ a₀
      eq n k i hNpos hlog1 hCq hc'0 hg1 hgpow (div_nonneg hE10 (by norm_num)) henv1'
        (mul_nonneg (by norm_num) hEi0) hLr0
      hνσN hrowc'1
      (by linarith) hbqle (by rw [hPCσ]; ring) (div_nonneg hT0 hσpos.le)
        (by rw [← hPCdiv]; exact div_le_div_of_nonneg_right hT hσpos.le)
      hA₀ ha₀
    have e : Cq * bq ^ eq * (T * (((2 ^ i : ℕ) : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) =
        B.sigma κ * (Cq * bq ^ eq *
          (T / B.sigma κ * (((2 ^ i : ℕ) : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1))) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hb hσpos.le
  calc Ta n t + Tb n t
      ≤ B.sigma κ * ((A₀ / 2) * Real.log p.N ^ a₀ * Lr ^ n * (32 * Ei) * Layer.lamPow p (k + n) *
        p.N ^ (-1 + 3 * p.β)) +
        B.sigma κ * ((A₀ / 2) * Real.log p.N ^ a₀ * Lr ^ n * (32 * Ei) * Layer.lamPow p (k + n) *
          p.N ^ (-1 + 3 * p.β)) := by
        simp only [hTa, hTb]; exact add_le_add (hT1 _ hP2a hpcA') (hT1 _ hP2b hpcB')
    _ = (32 * A₀) * Real.log p.N ^ a₀ *
        (B.sigma κ * Lr ^ n * Ei * Layer.lamPow p (k + n) * p.N ^ (-1 + 3 * p.β)) := by ring
    _ ≤ (max (32 * A₀) a₀) * Real.log p.N ^ (max (32 * A₀) a₀) *
        (B.sigma κ * Lr ^ n * Ei * Layer.lamPow p (k + n) * p.N ^ (-1 + 3 * p.β)) := by
        have hX0 : 0 ≤ B.sigma κ * Lr ^ n * Ei * Layer.lamPow p (k + n) * p.N ^ (-1 + 3 * p.β) := by
          have := hlp0 (k + n); have : 0 ≤ p.N ^ (-1 + 3 * p.β) :=
            Real.rpow_nonneg hNpos.le _; positivity
        have hA00 : 0 ≤ 32 * A₀ := by rw [hA₀]; have := zero_le_one.trans hrowc'1; positivity
        apply mul_le_mul_of_nonneg_right _ hX0
        exact mul_le_mul (le_max_left _ _)
            (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _))
          (Real.rpow_nonneg hlog0 _) (hA00.trans (le_max_left _ _))
    _ = _ := by rw [hEi]; ring

/-- A polynomial of degree `M` with nonconstant coefficients at most `A`, minus its first-order
Taylor polynomial, has partial derivatives on the ball of radius `2 ℓ'` at most `A` times the
polynomial constant `(M + 1) ^ 2 (M + 1) ^ (M + 2) (M + 1) ^ (M + 2) 2 ^ M` times `ℓ' ^ e`, where
`e = 2 - |w|` for orders below two and `0` beyond. -/
private theorem trow_O8_aux_ball {M : ℕ} (G : Analysis.Poly M) (A ℓ' : ℝ) (hA : 0 ≤ A) (hℓ : 0 < ℓ')
    (hℓ1 : ℓ' ≤ 1) (hG : ∀ ij : Analysis.Idx M, 1 ≤ (ij.val.1 : ℕ) + ij.val.2 → |G ij| ≤ A)
    (w : List (Fin 2)) (e : ℕ) (he : max (2 - w.length) 0 = e)
    (x : R2) (hx : ‖x‖ ≤ 2 * ℓ') :
    |iteratedPartialDeriv w (fun y ↦
        Analysis.Poly.eval G y - Analysis.taylorTrunc 1 (Analysis.Poly.eval G) y) x| ≤
      ((M : ℝ) + 1) ^ 2 * (((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) *
        A * ℓ' ^ e := by
  have hRf : (fun y ↦ Analysis.Poly.eval G y - Analysis.taylorTrunc 1 (Analysis.Poly.eval G) y) =
      fun y ↦ ∑ ij : Analysis.Idx M, (if (ij.val.1 : ℕ) + ij.val.2 ≤ 1 then 0 else
        G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            Analysis.monom ij.val.1 ij.val.2 y := by
    funext y; exact Layer.poly_eval_sub_taylorTrunc_one G y
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦
      ∑ ij : Analysis.Idx M, (if (ij.val.1 : ℕ) + ij.val.2 ≤ 1 then 0 else
        G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
            Analysis.monom ij.val.1 ij.val.2 y) :=
    ContDiff.sum fun ij _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  rw [hRf, Analysis.iterPartial_eq_mixedPartial (hsmooth.of_le (by exact_mod_cast le_top)) w le_rfl]
  have hcnt := PDE.count_zero_add_count_one w
  have h := abs_mixedPartial_beyond_linear_le G A ℓ' hA hℓ hℓ1 hG (w.count 0) (w.count 1) x hx
  rw [hcnt, he] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- One term of the Leibniz sum of row O8: the product of the two factor bounds is at most `Mb`. -/
private theorem trow_O8_aux_term {A0 K0 AXK Lr lamua lamkn ℓe γ Npow Mb gua hvb : ℝ} {a n : ℕ}
    (hA0 : 0 ≤ A0) (hK0 : 0 ≤ K0) (hAXK : 0 ≤ AXK) (hLr : 0 ≤ Lr) (hlamkn : 0 ≤ lamkn) (hγ : 0 ≤ γ)
    (hNpow : 0 ≤ Npow)
    (hlamua : 0 ≤ lamua) (hh0 : 0 ≤ hvb)
    (h1 : gua ≤ A0 * Lr ^ a * lamua) (h2 : hvb ≤ K0 * (AXK * (2 * Lr) ^ (n - a)) * ℓe)
    (hs1 : lamua * ℓe ≤ γ * (lamkn * Npow)) (hs2 : Lr ^ a * (2 * Lr) ^ (n - a) ≤ 2 ^ n * Lr ^ n)
    (hMb : Mb = A0 * K0 * AXK * (γ * (lamkn * Npow) * (2 ^ n * Lr ^ n))) :
    gua * hvb ≤ Mb := by
  have hr : 0 ≤ A0 * Lr ^ a * lamua := by positivity
  have hs12 := mul_le_mul hs1 hs2 (by positivity) (by positivity)
  calc gua * hvb ≤ (A0 * Lr ^ a * lamua) *
        (K0 * (AXK * (2 * Lr) ^ (n - a)) * ℓe) := mul_le_mul h1 h2 hh0 hr
    _ = A0 * K0 * AXK * ((lamua * ℓe) * (Lr ^ a * (2 * Lr) ^ (n - a))) := by ring
    _ ≤ A0 * K0 * AXK * ((γ * (lamkn * Npow)) * (2 ^ n * Lr ^ n)) :=
      mul_le_mul_of_nonneg_left hs12 (by positivity)
    _ = Mb := by rw [hMb]

/-- The constant bookkeeping of `trow_O8`: the bound collected from the pieces is at most
`l C Lg ^ C σν Lrn Es λ N^e`. -/
private theorem trow_O8_aux_gauge {κ Lg Cg C₀ K0 AXK A0 γ Q₁ Pb rG C Mb Es Lrn lam Npow N σν : ℝ}
    {n k M₀ : ℕ} (l : ℕ) (hΓ : 0 < Lg) (hlog : 1 ≤ Lg)
    (hk2 : (Lg ^ Cg)⁻¹ ≤ κ) (hP1 : 1 ≤ Pb) (hPg : Pb ≤ Lg ^ Cg) (hγ0 : 0 ≤ γ) (hγg : γ ≤ Lg ^ Cg)
    (hK0 : 0 ≤ K0) (hrG : 0 ≤ rG) (hAXK : AXK = Pb * 2 ^ n * (rG * Pb ^ M₀ * (Lg ^ Cg) ^ 2))
    (hQ₁ : Q₁ = 2 ^ (3 * n + k) * |C₀| * K0 * rG) (hC : C = Q₁ + |C₀| + ((M₀ : ℝ) + 5) * |Cg| + 1)
    (hA0 : A0 = |C₀| * Lg ^ C₀ * Es)
    (hMb : Mb = A0 * K0 * AXK * (γ * (lam * Npow) * (2 ^ n * Lrn)))
    (hEs : 0 ≤ Es) (hLrn : 0 ≤ Lrn) (hlam : 0 ≤ lam) (hNpow : 0 ≤ Npow) (hN : 0 ≤ N)
    (hσν : σν = N * κ) :
    (N * l) * (2 ^ n * (2 ^ k * Mb)) ≤ l * (C * Lg ^ C * σν * Lrn * Es * lam * Npow) := by
  have hLC : ∀ e : ℝ, 0 < Lg ^ e := fun e ↦ Real.rpow_pos_of_pos hΓ e
  have hQ₁0 : 0 ≤ Q₁ := by rw [hQ₁]; positivity
  have hM5 : 0 ≤ ((M₀ : ℝ) + 5) * |Cg| := by positivity
  have hC1 : 1 ≤ C := by rw [hC]; have := abs_nonneg C₀; linarith
  have hC0 : 0 ≤ C := by linarith
  have hQC : Q₁ ≤ C := by rw [hC]; have := abs_nonneg C₀; linarith
  have hPM : Pb ^ (M₀ + 1) ≤ Lg ^ (Cg * ((M₀ : ℝ) + 1)) := by
    calc Pb ^ (M₀ + 1) ≤ (Lg ^ Cg) ^ (M₀ + 1) := pow_le_pow_left₀ (by linarith) hPg _
      _ = Lg ^ (Cg * ((M₀ : ℝ) + 1)) := by
          rw [← Real.rpow_natCast (Lg ^ Cg) (M₀ + 1), ← Real.rpow_mul hΓ.le]; push_cast; ring_nf
  have h2 : (Lg ^ Cg) ^ 2 = Lg ^ (Cg * 2) := by
    rw [← Real.rpow_natCast (Lg ^ Cg) 2, ← Real.rpow_mul hΓ.le]; push_cast; ring_nf
  have hexp : C₀ + Cg * ((M₀ : ℝ) + 1) + Cg * 2 + Cg + Cg ≤ C := by
    have := le_abs_self C₀; have := le_abs_self Cg; have := neg_abs_le Cg
    have h6 : Cg * ((M₀ : ℝ) + 5) ≤ ((M₀ : ℝ) + 5) * |Cg| := by
      have : 0 ≤ (M₀ : ℝ) + 5 := by positivity
      nlinarith
    rw [hC]; linarith
  have hpow : Lg ^ C₀ * Lg ^ (Cg * ((M₀ : ℝ) + 1)) * Lg ^ (Cg * 2) * Lg ^ Cg * Lg ^
      Cg ≤ Lg ^ C := by
    rw [← Real.rpow_add hΓ, ← Real.rpow_add hΓ, ← Real.rpow_add hΓ, ← Real.rpow_add hΓ]
    exact Real.rpow_le_rpow_of_exponent_le hlog hexp
  have hX : 2 ^ n * (2 ^ k * Mb) = (2 ^ (3 * n + k) * |C₀| * K0 * rG) *
      (Lg ^ C₀ * Pb ^ (M₀ + 1) * (Lg ^ Cg) ^ 2 * γ) * (Lrn * Es * lam * Npow) := by
    rw [hMb, hA0, hAXK]
    have : (2 : ℝ) ^ (3 * n + k) = 2 ^ n * 2 ^ k * 2 ^ n * 2 ^ n := by ring
    rw [this]; ring
  have hmid : Lg ^ C₀ * Pb ^ (M₀ + 1) * (Lg ^ Cg) ^ 2 * γ ≤ (Lg ^ Cg)⁻¹ * Lg ^ C := by
    have hinv : (Lg ^ Cg)⁻¹ *
        (Lg ^ C₀ * Lg ^ (Cg * ((M₀ : ℝ) + 1)) * Lg ^ (Cg * 2) * Lg ^ Cg * Lg ^ Cg) =
        Lg ^ C₀ * Lg ^ (Cg * ((M₀ : ℝ) + 1)) * Lg ^ (Cg * 2) * Lg ^ Cg := by cas
    calc Lg ^ C₀ * Pb ^ (M₀ + 1) * (Lg ^ Cg) ^ 2 * γ
        ≤ Lg ^ C₀ * Lg ^ (Cg * ((M₀ : ℝ) + 1)) * Lg ^ (Cg * 2) * Lg ^ Cg := by
          rw [h2]; have := hLC C₀; have := hLC (Cg * 2); gcongr
      _ = (Lg ^ Cg)⁻¹ * (Lg ^ C₀ * Lg ^ (Cg * ((M₀ : ℝ) + 1)) * Lg ^
          (Cg * 2) * Lg ^ Cg * Lg ^ Cg) := hinv.symm
      _ ≤ (Lg ^ Cg)⁻¹ * Lg ^ C := mul_le_mul_of_nonneg_left hpow (inv_pos.2 (hLC Cg)).le
  have hrest : 0 ≤ Lrn * Es * lam * Npow := by positivity
  calc (N * l) * (2 ^ n * (2 ^ k * Mb))
      = (N * l) * ((2 ^ (3 * n + k) * |C₀| * K0 * rG) *
        (Lg ^ C₀ * Pb ^ (M₀ + 1) * (Lg ^ Cg) ^ 2 * γ) *
          (Lrn * Es * lam * Npow)) := by rw [hX]
    _ ≤ (N * l) * (C * ((Lg ^ Cg)⁻¹ * Lg ^ C) * (Lrn * Es * lam * Npow)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hrest
        exact mul_le_mul (by rw [← hQ₁]; exact hQC) hmid (by positivity) hC0
    _ ≤ (N * l) * (C * (κ * Lg ^ C) * (Lrn * Es * lam * Npow)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hrest
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk2 (hLC C).le) hC0
    _ = l * (C * Lg ^ C * σν * Lrn * Es * lam * Npow) := by rw [hσν]; ring

/-- Time row O8: given time-dependent envelope bounds on the pieces up to `j` at order
`m + 2 M + 3`, the `n`-th time derivative of the source `κ_C` times the swirl of piece `j` times
`N l (∂_z X - ∂_z X(0))` satisfies the vorticity time row with exponent `-2β`. -/
theorem trow_O8 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m n j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L → n ≤ jt →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      j ≤ p.M →
      EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ) j n
        (m + 2 * p.M + 3) →
      TimeRowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C
        (L + bbar * B.sigma κ) j n m .O8 (-(2 * p.β)) := by
  obtain ⟨c₁, _, N₁, hXn⟩ := timeRows_X_node_ring g β Cg
  obtain ⟨c₂, hc₂, N₂, hXs⟩ := timeRows_Xt_split_ring g β Cg
  obtain ⟨c₃, -, N₅, _⟩ := timeRows_Xt_ring g β Cg
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨N₄, hN₄⟩ : ∃ N₄ : ℝ, ∀ N : ℝ, N₄ ≤ N → 0 < β → 1 * Real.log N ^ Cg ≤ N ^ (2 * β) := by
    by_cases hβ : 0 < β
    · obtain ⟨N₀, hN₀⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by linarith)
      exact ⟨N₀, fun N hN _ ↦ hN₀ N hN⟩
    · exact ⟨0, fun N _ h ↦ absurd h hβ⟩
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 =
      ((M₀ : ℝ) + 1) ^ 2 * (((M₀ : ℝ) + 1) ^ (M₀ + 2) * ((M₀ : ℝ) + 1) ^ (M₀ + 2) * 2 ^ M₀) :=
    ⟨_, rfl⟩
  have hK00 : 0 ≤ K0 := by rw [hK0]; positivity
  refine ⟨max (max N₁ N₂) (max N₄ N₅), fun k n i hi C₀ ↦ ?_⟩
  have hrowG0 : 0 ≤ Layer.rowG c₂ n := by unfold Layer.rowG; positivity
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : ℝ, Q₁ = 2 ^ (3 * n + k) * |C₀| * K0 * Layer.rowG c₂ n := ⟨_, rfl⟩
  refine ⟨Q₁ + |C₀| + ((M₀ : ℝ) + 5) * |Cg| + 1, ?_⟩
  intro p hβ hN κ B R K Nprev hS hA j L hBT _ hnj bbar hbbar _ hiM hE l s
  have hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg := hS.gauge
  have hpN1 : N₁ ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hpN2 : N₂ ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hpN4 : N₄ ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨hNpos, hlog, hgpos, _⟩ := Layer.gauge_basic_bounds p hG
  set C : ℝ := Q₁ + |C₀| + ((M₀ : ℝ) + 5) * |Cg| + 1 with hCdef
  set Lg := Real.log p.N with hLg
  have hLgpos : 0 < Lg := lt_of_lt_of_le one_pos hlog
  have hMp : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hβ]
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = L + bbar * B.sigma κ := ⟨_, rfl⟩
  rw [← hLr] at hE ⊢
  have hLLr : L ≤ Lr := by rw [hLr]; exact le_add_of_nonneg_right (mul_nonneg hbbar hσ0)
  have hLr0 : 0 ≤ Lr := zero_le_one.trans (hL1.trans hLLr)
  have hLr1 : 1 ≤ Lr := hL1.trans hLLr
  have hgauge : p.gauge Cg = Lg ^ Cg := rfl
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 := Xt_le_gauge_ring g Cg p R K Nprev hS
  obtain ⟨hXcoef, hXnode⟩ := hXn p hβ hpN1 R K Nprev hS hA j L hBT _ hMX
  have hXj : Layer.EnvSmooth (Icc B.tIn B.τ) R.X := hXcoef.1
  have hXsp := hXs p hβ hpN2 R K Nprev hS hA j L hBT _ hMX
  have hZ : pieceFam Pr p R Nprev i i = piece Pr p R Nprev i := rfl
  obtain ⟨hfun, hhfun⟩ : ∃ hfun : ℝ → R2 → ℝ, hfun = fun s x ↦
      pd 0 (R.X s) x - pd 0 (R.X s) 0 := ⟨_, rfl⟩
  obtain ⟨hfunK, hhfunK⟩ : ∃ hfunK : ℝ → R2 → ℝ, hfunK = fun s x ↦ B.kappaC s * hfun s x := ⟨_, rfl⟩
  have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  obtain ⟨s', c, hcoef, hcabs⟩ : ∃ (s' : Fin 2) (c : ℝ),
      ((Def46r.FtO_torqueCurv B R p.N (pieceFam Pr p R Nprev i) i).g l s =
        fun t x ↦ c * ((piece Pr p R Nprev i).th.g l s' t x * hfunK t x)) ∧ |c| = p.N * l := by
    have hNl : 0 ≤ p.N * l := by positivity
    rcases hs01 with rfl | rfl
    · refine ⟨1, p.N * l, ?_, by rw [abs_of_nonneg hNl]⟩
      funext t x
      rw [hhfunK, hhfun]
      simp [Def46r.FtO_torqueCurv, hZ, Layer.requad, Fin.sum_univ_two]
      ring
    · refine ⟨0, -(p.N * l), ?_, by rw [abs_neg, abs_of_nonneg hNl]⟩
      funext t x
      rw [hhfunK, hhfun]
      simp [Def46r.FtO_torqueCurv, hZ, Layer.requad, Fin.sum_univ_two]
      ring
  change Layer.EnvSmooth (Icc B.tIn B.τ)
      ((Def46r.FtO_torqueCurv B R p.N (pieceFam Pr p R Nprev i) i).g l s) ∧
    ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
      (fun s₁ ↦ (Def46r.FtO_torqueCurv B R p.N (pieceFam Pr p R Nprev i) i).g l s s₁ x)
        (Icc B.tIn B.τ) t) ≤
      trowRhsOm p κ B R C Lr i n k t l (-(2 * p.β))
  rw [hcoef]
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → R2 → ℝ, g = (piece Pr p R Nprev i).th.g l s' := ⟨_, rfl⟩
  rw [← hgdef]
  have hgJ : Layer.EnvSmooth (Icc B.tIn B.τ) g :=
    hgdef ▸ (piece_jointSmooth_ring Pr β Cg p hβ R K Nprev hS i hi l s').1
  have hpd : ∀ (f : R2 → ℝ) (x : R2), pd 0 f x = iteratedPartialDeriv [0] f x := fun f x ↦ rfl
  obtain ⟨hX1, hX2⟩ := Kit.iterPartial_slice_contDiffOn R.X B.tIn B.τ hXj [0]
  have hX0 : ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv [0] (R.X s) 0) (Icc B.tIn B.τ) := hX2 1 0
  have hhJ : Layer.EnvSmooth (Icc B.tIn B.τ) hfun := by
    rw [hhfun]
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd 0 (R.X z.1) z.2 - pd 0 (R.X z.1) 0)
        (Icc B.tIn B.τ ×ˢ univ)
    simp only [hpd]
    exact hX1.sub (hX0.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1)
  have hκs : ContDiffOn ℝ ∞ B.kappaC (Icc B.tIn B.τ) := hBT.smoothKappaC
  have hκJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.kappaC z.1) (Icc B.tIn B.τ ×ˢ univ) :=
    hκs.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1
  have hhKJ : Layer.EnvSmooth (Icc B.tIn B.τ) hfunK := by
    rw [hhfunK]
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.kappaC z.1 * hfun z.1 z.2) (Icc B.tIn B.τ ×ˢ univ)
    exact hκJ.mul hhJ
  have hFJ : Layer.EnvSmooth (Icc B.tIn B.τ) (fun t x ↦ c * (g t x * hfunK t x)) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ c * (g z.1 z.2 * hfunK z.1 z.2)) (Icc B.tIn B.τ ×ˢ univ)
    exact contDiffOn_const.mul (hgJ.mul hhKJ)
  refine ⟨hFJ, fun t ht ↦ ?_⟩
  set ℓ' := p.gammaStar * p.ell with hℓ'
  have hγ1 : 1 ≤ p.gammaStar := by
    unfold Layer.LayerParams.gammaStar
    have h1 := hG.psi0_pos; have h2 := hG.psi0_le
    rw [le_div_iff₀ h1]; linarith
  have hγpos : 0 < p.gammaStar := by linarith
  have hℓpos : 0 < p.ell := p.ell_pos
  have hℓ'pos : 0 < ℓ' := by positivity
  have hγg : p.gammaStar ≤ Lg ^ Cg := hgauge ▸ hG.gammaStar
  have hℓ'1 : ℓ' ≤ 1 := by
    have h1 := hN₄ p.N hpN4 (hβ ▸ p.β_pos)
    rw [one_mul, ← hβ] at h1
    have h2 : p.ell = p.N ^ (-(2 * p.β)) := rfl
    have h3 : p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) = 1 := by cas
    calc ℓ' = p.gammaStar * p.N ^ (-(2 * p.β)) := by rw [hℓ', h2]
      _ ≤ p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) :=
          mul_le_mul_of_nonneg_right (hγg.trans h1) (Real.rpow_nonneg hNpos.le _)
      _ = 1 := h3
  obtain ⟨Ga, hGa⟩ : ∃ Ga : ℕ → R2 → ℝ, Ga = fun a y ↦
      iteratedDerivWithin a (fun s₁ ↦ g s₁ y) (Icc B.tIn B.τ) t :=
    ⟨_, rfl⟩
  obtain ⟨Hb, hHb⟩ : ∃ Hb : ℕ → R2 → ℝ, Hb = fun b y ↦
      iteratedDerivWithin b (fun s₁ ↦ hfun s₁ y) (Icc B.tIn B.τ) t :=
    ⟨_, rfl⟩
  obtain ⟨HK, hHK⟩ : ∃ HK : ℕ → R2 → ℝ, HK = fun b y ↦
      iteratedDerivWithin b (fun s₁ ↦ hfunK s₁ y) (Icc B.tIn B.τ) t :=
    ⟨_, rfl⟩
  have hGas : ∀ a, ContDiff ℝ ∞ (Ga a) := fun a ↦ by
    rw [hGa]; exact Layer.timeRows_mul_fun_aux_xsmooth hab g hgJ a t ht
  have hHbs : ∀ b, ContDiff ℝ ∞ (Hb b) := fun b ↦ by
    rw [hHb]; exact Layer.timeRows_mul_fun_aux_xsmooth hab hfun hhJ b t ht
  have hHKs : ∀ b, ContDiff ℝ ∞ (HK b) := fun b ↦ by
    rw [hHK]; exact Layer.timeRows_mul_fun_aux_xsmooth hab hfunK hhKJ b t ht
  have hGev : ∀ b ≤ n, ∀ y : R2, iteratedDerivWithin b (fun s' ↦ R.X s' y) (Icc B.tIn B.τ) t =
      Analysis.Poly.eval (iteratedDerivWithin b R.Xt (Icc B.tIn B.τ) t) y :=
    fun b hb ↦ (hXnode b (by omega) t ht).1
  obtain ⟨AX, hAX⟩ : ∃ AX : ℝ, AX = Layer.rowG c₂ n * K.P ^ M₀ * p.gauge Cg ^ 2 := ⟨_, rfl⟩
  have hAX0 : 0 ≤ AX := by rw [hAX]; positivity
  have hGcoef : ∀ b ≤ n, ∀ ij : Analysis.Idx p.M, 1 ≤ (ij.val.1 : ℕ) + ij.val.2 →
      |iteratedDerivWithin b R.Xt (Icc B.tIn B.τ) t ij| ≤ AX * (2 * Lr) ^ b := by
    intro b hb ij hij
    refine (hXsp b (by omega) t ht ij).trans ?_
    have h1 : Layer.rowG c₂ b ≤ Layer.rowG c₂ n := Layer.timeRows_ampGen_aux_rowG_le hc₂ hb
    have h2 : (L + K.P ^ 2) ^ b ≤ (2 * Lr) ^ b := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [hBT.planar.P2_le]
    have h3 : K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) ≤ K.P ^ M₀ :=
      pow_le_pow_right₀ hP1 (by have := ij.property; omega)
    calc Layer.rowG c₂ b * (L + K.P ^ 2) ^ b * K.P ^
          ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) * p.gauge Cg ^ 2
        ≤ Layer.rowG c₂ n * (2 * Lr) ^ b * K.P ^ M₀ * p.gauge Cg ^ 2 := by gcongr
      _ = AX * (2 * Lr) ^ b := by rw [hAX]; ring
  have hdt : ∀ b ≤ n, Hb b =
      iteratedPartialDeriv [0] (fun x ↦
        Analysis.Poly.eval (iteratedDerivWithin b R.Xt (Icc B.tIn B.τ) t) x -
        Analysis.taylorTrunc 1 (Analysis.Poly.eval (iteratedDerivWithin b R.Xt (Icc B.tIn B.τ) t))
          x) := by
    intro b hb
    obtain ⟨Gb, hGb⟩ : ∃ Gb : Analysis.Poly p.M, Gb =
        iteratedDerivWithin b R.Xt (Icc B.tIn B.τ) t :=
      ⟨_, rfl⟩
    rw [← hGb]
    have hev : (fun y ↦ iteratedDerivWithin b (fun s' ↦ R.X s' y) (Icc B.tIn B.τ) t) =
        Analysis.Poly.eval Gb := by
      cas
    have hD : Differentiable ℝ (Analysis.Poly.eval Gb) := Analysis.R10_propagator_aux1 _
    have hDT : Differentiable ℝ (Analysis.taylorTrunc 1 (Analysis.Poly.eval Gb)) := by
      rw [Analysis.taylorTrunc_eq_sum_monom]
      exact Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦
        (Analysis.monom_differentiable _ _).const_mul _
    rw [hHb]
    funext x
    have hcx : ContDiffWithinAt ℝ (b : ℕ) (fun s₁ ↦ iteratedPartialDeriv [0] (R.X s₁) x)
        (Icc B.tIn B.τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab (fun s₁ y ↦
        iteratedPartialDeriv [0] (R.X s₁) y) hX1 x) t ht).of_le
        (by exact_mod_cast le_top)
    have hc0 : ContDiffWithinAt ℝ (b : ℕ) (fun s₁ ↦ iteratedPartialDeriv [0] (R.X s₁) 0)
        (Icc B.tIn B.τ) t :=
      (hX0 t ht).of_le (by exact_mod_cast le_top)
    have hsplit : (fun s₁ ↦ hfun s₁ x) =
        (fun s₁ ↦ iteratedPartialDeriv [0] (R.X s₁) x) -
          (fun s₁ ↦ iteratedPartialDeriv [0] (R.X s₁) 0) := by
      funext s₁; rw [hhfun]; rfl
    change iteratedDerivWithin b (fun s₁ ↦ hfun s₁ x) (Icc B.tIn B.τ) t = _
    rw [hsplit, iteratedDerivWithin_sub ht hU hcx hc0,
      Layer.timeRows_Xt_aux_comm hab [0] R.X hXj b t ht x,
        Layer.timeRows_Xt_aux_comm hab [0] R.X hXj b t ht 0, hev]
    change ∂[0] (Analysis.Poly.eval Gb) x - ∂[0] (Analysis.Poly.eval Gb) 0 =
      ∂[0] (fun x ↦ Analysis.Poly.eval Gb x - Analysis.taylorTrunc 1 (Analysis.Poly.eval Gb) x) x
    have : (fun x ↦ Analysis.Poly.eval Gb x - Analysis.taylorTrunc 1 (Analysis.Poly.eval Gb) x) =
        fun x ↦ Analysis.Poly.eval Gb x +
          (-1) * Analysis.taylorTrunc 1 (Analysis.Poly.eval Gb) x := by
      funext y; ring
    rw [this, Analysis.partialDeriv_add hD (hDT.const_mul _), Analysis.partialDeriv_const_mul]
    beta_reduce
    rw [Analysis.partialDeriv_taylorTrunc_one]
    ring
  have hB0 : ∀ b ≤ n, ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (Hb b) y| ≤
          K0 * (AX * (2 * Lr) ^ b) * ℓ' ^ (max (1 - v.length) 0) := by
    intro b hb v _ y hy
    have hΘb : 0 ≤ AX * (2 * Lr) ^ b := by positivity
    rw [hdt b hb, ← Analysis.iterPartial_append]
    rcases Nat.lt_or_ge (p.M + 2) (v.length + 1) with hbig | hsmall
    · obtain ⟨-, hRvan⟩ := Layer.poly_sub_linear_high_deriv_eq_zero
          (iteratedDerivWithin b R.Xt (Icc B.tIn B.τ) t)
      rw [hRvan (v ++ [0]) (by simp; omega) y, abs_zero]; positivity
    · have hyn : ‖y‖ ≤ 2 * ℓ' := by
        have : dist y 0 < 2 * ℓ' := hy
        rw [dist_zero_right] at this
        exact this.le
      have h := trow_O8_aux_ball (iteratedDerivWithin b R.Xt (Icc B.tIn B.τ) t)
        (AX * (2 * Lr) ^ b) ℓ' hΘb hℓ'pos hℓ'1 (hGcoef b hb) (v ++ [0])
        (max (1 - v.length) 0) (by rw [List.length_append, List.length_singleton]; omega) y hyn
      refine h.trans (le_of_eq ?_)
      have hcast : ((p.M : ℕ) : ℝ) = (M₀ : ℝ) := by rw [hMp]
      rw [hK0, hcast, hMp]
  obtain ⟨AXK, hAXK⟩ : ∃ AXK : ℝ, AXK = K.P * 2 ^ n * AX := ⟨_, rfl⟩
  have hAXK0 : 0 ≤ AXK := by rw [hAXK]; positivity
  have hκb : ∀ a ≤ n, |iteratedDerivWithin a B.kappaC (Icc B.tIn B.τ) t| ≤ K.P * L ^ a :=
    fun a ha ↦ hBT.dtKappaC a (ha.trans hnj) t ht
  have hHKeq : ∀ b ≤ n, HK b = fun y ↦ ∑ d ∈ Finset.range (b + 1),
      ((b.choose d : ℝ) * iteratedDerivWithin d B.kappaC (Icc B.tIn B.τ) t) * Hb (b - d) y := by
    intro b _
    rw [hHK]; funext y
    dsimp only
    have h1 : ContDiffWithinAt ℝ (b : ℕ) B.kappaC (Icc B.tIn B.τ) t :=
      (hκs t ht).of_le (by exact_mod_cast le_top)
    have h2 : ContDiffWithinAt ℝ (b : ℕ) (fun s₁ ↦ hfun s₁ y) (Icc B.tIn B.τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab hfun hhJ y) t ht).of_le (by exact_mod_cast le_top)
    have hm := iteratedDerivWithin_mul ht hU h1 h2
    have hfg : (fun s₁ ↦ hfunK s₁ y) = B.kappaC * (fun s₁ ↦ hfun s₁ y) := by
      funext s₁; rw [hhfunK]; rfl
    rw [hfg, hm]
    simp only [hHb]
  have hB : ∀ b ≤ n, ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (HK b) y| ≤
          K0 * (AXK * (2 * Lr) ^ b) * ℓ' ^ (max (1 - v.length) 0) := by
    intro b hb v hv y hy
    rw [hHKeq b hb]
    refine (trow_O7_aux_sumbound (Finset.range (b + 1)) _ (fun d ↦ Hb (b - d))
        (fun d _ ↦ hHbs (b - d)) v y
      (fun d ↦ (b.choose d : ℝ) * (K.P * L ^ d) *
        (K0 * (AX * (2 * Lr) ^ (b - d)) * ℓ' ^ (max (1 - v.length) 0)))
      ?_).trans ?_
    · intro d hd
      have hd' : d ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
      rw [abs_mul, Nat.abs_cast]
      have h1 := hκb d (hd'.trans hb)
      have h2 := hB0 (b - d) (by omega) v hv y hy
      have : 0 ≤ K0 * (AX * (2 * Lr) ^ (b - d)) * ℓ' ^ (max (1 - v.length) 0) := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (abs_nonneg _)
          (by positivity)
    · have hLd : ∀ d ≤ b, L ^ d * (2 * Lr) ^ (b - d) ≤ (2 * Lr) ^ b := by
        intro d hd
        have hL2 : L ≤ 2 * Lr := by linarith
        calc L ^ d * (2 * Lr) ^ (b - d) ≤ (2 * Lr) ^ d * (2 * Lr) ^ (b - d) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hL2 d) (by positivity)
          _ = (2 * Lr) ^ b := by rw [← pow_add]; congr 1; omega
      have hterm : ∀ d ∈ Finset.range (b + 1),
          (b.choose d : ℝ) * (K.P * L ^ d) *
            (K0 * (AX * (2 * Lr) ^ (b - d)) * ℓ' ^ (max (1 - v.length) 0)) ≤
            (b.choose d : ℝ) * (K.P * K0 * AX * (2 * Lr) ^ b * ℓ' ^ (max (1 - v.length) 0)) := by
        intro d hd
        have hd' : d ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
        have := hLd d hd'
        have h0 : 0 ≤ (b.choose d : ℝ) * K.P * K0 * AX * ℓ' ^ (max (1 - v.length) 0) := by
          positivity
        calc (b.choose d : ℝ) * (K.P * L ^ d) * (K0 * (AX * (2 * Lr) ^ (b - d)) * ℓ' ^
            (max (1 - v.length) 0))
            = ((b.choose d : ℝ) * K.P * K0 * AX * ℓ' ^ (max (1 - v.length) 0)) *
              (L ^ d * (2 * Lr) ^ (b - d)) := by ring
          _ ≤ ((b.choose d : ℝ) * K.P * K0 * AX * ℓ' ^ (max (1 - v.length) 0)) * (2 * Lr) ^ b :=
              mul_le_mul_of_nonneg_left this h0
          _ = _ := by ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have hchoose : ∑ d ∈ Finset.range (b + 1), (b.choose d : ℝ) = 2 ^ b := by
        exact_mod_cast Nat.sum_range_choose b
      rw [hchoose, hAXK]
      have h2b : (2 : ℝ) ^ b ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hb
      have h0 : 0 ≤ K.P * K0 * AX * (2 * Lr) ^ b * ℓ' ^ (max (1 - v.length) 0) := by positivity
      calc (2 : ℝ) ^ b * (K.P * K0 * AX * (2 * Lr) ^ b * ℓ' ^ (max (1 - v.length) 0))
          ≤ 2 ^ n * (K.P * K0 * AX * (2 * Lr) ^ b * ℓ' ^ (max (1 - v.length) 0)) :=
            mul_le_mul_of_nonneg_right h2b h0
        _ = K0 * (K.P * 2 ^ n * AX * (2 * Lr) ^ b) * ℓ' ^ (max (1 - v.length) 0) := by ring
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p R i t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : ∀ a : ℕ, 0 < Layer.lamPow p a := Layer.lamPow_pos p
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = |C₀| * Lg ^ C₀ * envScale p R i t := ⟨_, rfl⟩
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  have hAg : ∀ a ≤ n, ∀ u : List (Fin 2), u.length ≤ k → ∀ y,
      |iteratedPartialDeriv u (Ga a) y| ≤ A0 * Lr ^ a * Layer.lamPow p (u.length + a) := by
    intro a ha u hu y
    have h1 := ((hE i hi le_rfl a ha u.length (by omega) t ht) l s').1
    simp only [pieces] at h1
    rw [← hgdef] at h1
    have h2 : Analysis.cnorm u.length (Ga a) ≤
        ENNReal.ofReal (A0 * Lr ^ a * Layer.lamPow p (u.length + a)) := by
      rw [hGa]
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hA0]
      have : 0 ≤ Lg ^ C₀ * Lr ^ a * envScale p R i t * Layer.lamPow p (u.length + a) := by
        have := hlam (u.length + a); positivity
      calc C₀ * Real.log p.N ^ C₀ * Lr ^ a * envScale p R i t * Layer.lamPow p (u.length + a)
          = C₀ * (Lg ^ C₀ * Lr ^ a * envScale p R i t * Layer.lamPow p (u.length + a)) := by
            rw [hLg]; ring
        _ ≤ |C₀| * (Lg ^ C₀ * Lr ^ a * envScale p R i t * Layer.lamPow p (u.length + a)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) this
        _ = _ := by ring
    exact Analysis.abs_iterPartial_le_of_cnorm_le
        (by have := hlam (u.length + a); positivity) h2 u le_rfl y
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hscale : ∀ a k' : ℕ, k' ≤ 1 → a + 1 ≤ k + n + k' →
      Layer.lamPow p a * ℓ' ^ k' ≤ p.gammaStar * (Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))) := by
    intro a k' hk2 hak
    have hkab : (a : ℝ) + 1 ≤ ((k + n : ℕ) : ℝ) + k' := by exact_mod_cast hak
    have hℓk : ℓ' ^ k' = p.gammaStar ^ k' * p.N ^ (-(2 * p.β) * k') := by
      rw [hℓ', mul_pow]; unfold Layer.LayerParams.ell
      rw [← Real.rpow_natCast (p.N ^ (-(2 * p.β))) k', ← Real.rpow_mul hNpos.le]
    rw [hℓk]
    unfold Layer.lamPow
    have hβ0 : 0 < p.β := p.β_pos
    calc p.N ^ (2 * p.β * a) * (p.gammaStar ^ k' * p.N ^ (-(2 * p.β) * k'))
        = p.gammaStar ^ k' * p.N ^ (2 * p.β * a + -(2 * p.β) * k') := by
          rw [Real.rpow_add hNpos]; ring
      _ ≤ p.gammaStar ^ 1 * p.N ^ (2 * p.β * ((k + n : ℕ) : ℝ) + -(2 * p.β)) := by
          apply mul_le_mul (pow_le_pow_right₀ hγ1 hk2) _ (Real.rpow_nonneg hNpos.le _)
              (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le hN1
          have h2β : 0 ≤ 2 * p.β := by linarith only [hβ0]
          have hh := mul_le_mul_of_nonneg_left hkab h2β
          have e1 : 2 * p.β * ((a : ℝ) + 1) = 2 * p.β * a + 2 * p.β := by ring
          have e2 : 2 * p.β * (((k + n : ℕ) : ℝ) + k') = 2 * p.β * ((k + n : ℕ) : ℝ) +
              2 * p.β * k' := by ring
          have e3 : -(2 * p.β) * (k' : ℝ) = -(2 * p.β * k') := by ring
          rw [e1, e2] at hh
          rw [e3]
          linarith only [hh]
      _ = p.gammaStar * (p.N ^ (2 * p.β * ((k + n : ℕ) : ℝ)) * p.N ^ (-(2 * p.β))) := by
          rw [pow_one, Real.rpow_add hNpos]
  have hscale2 : ∀ a b : ℕ, a + b = n → Lr ^ a * (2 * Lr) ^ b ≤ 2 ^ n * Lr ^ n := by
    intro a b habn
    rw [← habn, mul_pow, pow_add, pow_add]
    have hb2 : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    have h0 : 0 ≤ 2 ^ b * (Lr ^ a * Lr ^ b) := by positivity
    calc Lr ^ a * (2 ^ b * Lr ^ b) = 1 * (2 ^ b * (Lr ^ a * Lr ^ b)) := by ring
      _ ≤ 2 ^ a * (2 ^ b * (Lr ^ a * Lr ^ b)) := mul_le_mul_of_nonneg_right hb2 h0
      _ = 2 ^ a * 2 ^ b * (Lr ^ a * Lr ^ b) := by ring
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℝ,
      Mb =
        A0 * K0 * AXK * (p.gammaStar *
          (Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))) * (2 ^ n * Lr ^ n)) := ⟨_, rfl⟩
  have hN2β : 0 < p.N ^ (-(2 * p.β)) := Real.rpow_pos_of_pos hNpos _
  have hMb0 : 0 ≤ Mb := by rw [hMb]; have := hlam (k + n); positivity
  have hsuppg : ∀ s₁ ∈ Icc B.tIn B.τ, tsupport (g s₁) ⊆ Metric.ball (0 : R2) ℓ' := by
    intro s₁ hs₁
    obtain ⟨hsupp1, hsupp2⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hS s₁ hs₁
    rw [hgdef]; exact (hsupp1 i hi l s').1.trans hsupp2
  have hclos : closure (Metric.ball (0 : R2) ℓ') ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
  have hLeib :
      (fun x ↦ iteratedDerivWithin n (fun s₁ ↦ c * (g s₁ x * hfunK s₁ x)) (Icc B.tIn B.τ) t) =
      fun x ↦ c * ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * (Ga a x * HK (n - a) x) := by
    funext x
    have hgx : ContDiffWithinAt ℝ (n : ℕ) (fun s₁ ↦ g s₁ x) (Icc B.tIn B.τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab g hgJ x) t ht).of_le (by exact_mod_cast le_top)
    have hhx : ContDiffWithinAt ℝ (n : ℕ) (fun s₁ ↦ hfunK s₁ x) (Icc B.tIn B.τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab hfunK hhKJ x) t ht).of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_const_mul ht hU c (hgx.mul hhx)]
    have hfg : (fun s₁ ↦ g s₁ x * hfunK s₁ x) = (fun s₁ ↦ g s₁ x) * (fun s₁ ↦ hfunK s₁ x) := rfl
    rw [hfg, iteratedDerivWithin_mul ht hU hgx hhx]
    simp only [hGa, hHK]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  change Analysis.cnorm k (fun x ↦
      iteratedDerivWithin n (fun s₁ ↦ c * (g s₁ x * hfunK s₁ x)) (Icc B.tIn B.τ) t) ≤ _
  rw [hLeib]
  have hsum : Analysis.cnorm k (fun x ↦ ∑ a ∈ Finset.range (n + 1),
      (n.choose a : ℝ) * (Ga a x * HK (n - a) x)) ≤
      ENNReal.ofReal (2 ^ n * (2 ^ k * Mb)) := by
    refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
    have hterm_s : ∀ a ∈ Finset.range (n + 1),
        ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (n.choose a : ℝ) * (Ga a y * HK (n - a) y)) :=
      fun a _ ↦ contDiff_const.mul ((hGas a).mul (hHKs (n - a)))
    rw [Analysis.iterPartial_finset_sum _ _ hterm_s w]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ a ∈ Finset.range (n + 1),
        |iteratedPartialDeriv w (fun y ↦ (n.choose a : ℝ) * (Ga a y * HK (n - a) y)) x| ≤
            (n.choose a : ℝ) * (2 ^ k * Mb) := by
      intro a ha
      have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      rw [Analysis.iterPartial_const_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      by_cases hx : x ∈ Metric.ball (0 : R2) (2 * ℓ')
      · have hL := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod
            (Metric.ball (0 : R2) (2 * ℓ')) w (Ga a)
            (HK (n - a)) Mb
          ((hGas a).of_le (by exact_mod_cast le_top))
            ((hHKs (n - a)).of_le (by exact_mod_cast le_top)) ?_ x hx
        · exact hL.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw) hMb0)
        intro u v huv y hy
        exact trow_O8_aux_term hA00 hK00 hAXK0 hLr0 (hlam (k + n)).le hγpos.le hN2β.le
            (hlam (u.length + a)).le
          (abs_nonneg _) (hAg a ha' u (by omega) y) (hB (n - a) (by omega) v (by omega) y hy)
          (hscale (u.length + a) (max (1 - v.length) 0) (by omega) (by omega))
            (hscale2 a (n - a) (by omega)) hMb
      · have hx' : x ∉ closure (Metric.ball (0 : R2) ℓ') := fun h ↦ hx (hclos h)
        have hcomm : (fun y ↦ Ga a y * HK (n - a) y) =
            fun y ↦ HK (n - a) y * iteratedDerivWithin a (fun s₁ ↦ g s₁ y) (Icc B.tIn B.τ) t := by
          funext y; rw [hGa]; ring
        rw [hcomm, Layer.timeRows_smulFun_aux_vanish g hsuppg (HK (n - a)) a ht w hx', abs_zero]
        positivity
    calc ∑ a ∈ Finset.range (n + 1),
          |iteratedPartialDeriv w (fun y ↦ (n.choose a : ℝ) * (Ga a y * HK (n - a) y)) x|
        ≤ ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * (2 ^ k * Mb) := Finset.sum_le_sum hterm
      _ = (∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ)) * (2 ^ k * Mb) := by rw [Finset.sum_mul]
      _ = 2 ^ n * (2 ^ k * Mb) := by
          congr 1
          rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  have h2kM : (0 : ℝ) ≤ 2 ^ n * (2 ^ k * Mb) :=
    mul_nonneg (pow_nonneg (by norm_num) n) (mul_nonneg (pow_nonneg (by norm_num) k) hMb0)
  refine (Layer.cnorm_const_mul_le_of_le h2kM hsum c).trans ?_
  change ENNReal.ofReal (|c| * (2 ^ n * (2 ^ k * Mb))) ≤ ENNReal.ofReal (B.nu κ p.N * l *
    (C * Real.log p.N ^ C * B.sigma κ * Lr ^ n * envScale p R i t *
      Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))))
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hcabs, ← hLg]
  obtain ⟨hk0, _, hk2⟩ := hG.kappa
  obtain ⟨hA1, _⟩ := hG.Aflat
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hσ : B.sigma κ = Real.sqrt (κ * B.Aflat) := rfl
  have hApos : 0 < B.Aflat := by linarith
  have hνσ : B.nu κ p.N * B.sigma κ = p.N * κ := by
    rw [hν, hσ, Real.sqrt_div hk0.le, mul_assoc, div_mul_eq_mul_div, ← Real.sqrt_mul hk0.le,
      show κ * (κ * B.Aflat) = (κ * κ) * B.Aflat by ring, Real.sqrt_mul (mul_nonneg hk0.le hk0.le),
      Real.sqrt_mul_self hk0.le, mul_div_assoc, div_self (Real.sqrt_pos.2 hApos).ne', mul_one]
  have hAXK' : AXK = K.P * 2 ^ n * (Layer.rowG c₂ n * K.P ^ M₀ * (Lg ^ Cg) ^ 2) := by
    rw [hAXK, hAX, hgauge]
  have key := trow_O8_aux_gauge (κ := κ) (N := p.N) (σν := B.nu κ p.N * B.sigma κ) l hLgpos hlog
    (hgauge ▸ hk2) hP1 (hgauge ▸ hG.P) hγpos.le hγg hK00 hrowG0 hAXK' hQ₁ hCdef hA0 hMb henv
    (pow_nonneg hLr0 n) (hlam (k + n)).le hN2β.le hNpos.le hνσ
  calc p.N * l * (2 ^ n * (2 ^ k * Mb)) ≤ l * (C * Lg ^ C * (B.nu κ p.N * B.sigma κ) * Lr ^ n *
      envScale p R i t *
        Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))) := key
    _ = B.nu κ p.N * l * (C * Lg ^ C * B.sigma κ * Lr ^ n * envScale p R i t *
        Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))) := by
        linarith

end Layer
end Ring
end EulerBlowup
