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
import EulerBlowup.Layer.Products
import EulerBlowup.Layer.Recipe.Tables
import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import EulerBlowup.Layer.Force.LastPiece
import EulerBlowup.Layer.Force.Regularity
import CAS.CEGA

/-!
# Target bounds for the sums of the pieces

The sums of the pieces up to a level are smooth, supported in the ball of radius `gammaStar * ell`
and bounded in every `C^k` norm (`targets_ring`). The proof bounds the transport remainder `RX`
(`targets_ring_s_cyl_8_aux_RX`) and each trigonometric slot of a presentation by its envelope size
(`targets_ring_s_cyl_8_aux_slot`). The velocity of a presentation differs from the sum of its
packet velocities `vKRing` by a small field in the ring velocity norm (`vDiff_ring`), using that
the recentred velocity law is additive on admissible sources.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE

variable {g : RingGeom}

/-- The recipe hypotheses give the Lemma 4.3 hypotheses with `γ = γ*`, `P = (M + 1) P_K ^ (M + 1)`
and window length `T_era`. -/
theorem targets_ring_s_cyl_8_aux_l43 (p : Layer.LayerParams) {κ : ℝ} {rg : RingGeom}
    {B : NodeBackground rg}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hS : RecipeHyp p R K Nprev Cg) :
    KinBoundsHypRing R p.gammaStar (((p.M : ℝ) + 1) * K.P ^ (p.M + 1)) K.Tera := by
  have hwf := hS.wf
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hγ1 : 1 ≤ p.gammaStar := (hS.phase B.tIn htIn).one_le_γ
  have hP1 : 1 ≤ K.P := K.P_one
  have hPM1 : 1 ≤ K.P ^ (p.M + 1) := one_le_pow₀ hP1
  have hMk : ∀ k ≤ p.M, k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by grind
  have hPk : ∀ k ≤ p.M, K.P ^ (k + 1) ≤ K.P ^ (p.M + 1) :=
    fun k hk ↦ pow_le_pow_right₀ hP1 (by omega)
  refine ⟨hwf, hS.deform, hγ1, ?_, ?_, ?_, hS.eraLength⟩
  · intro t ht i _h2i hiM
    have hcomp : ∀ m : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2) i (fun x ↦ B.U t x m) ≤
        ENNReal.ofReal (K.P ^ (p.M + 1)) := fun m ↦
      (hS.taylorU t ht m i (hMk i hiM)).trans (ENNReal.ofReal_le_ofReal (hPk i hiM))
    have hiR : (i : ℝ) ≤ p.M := by exact_mod_cast hiM
    calc Layer.hnormV i (B.U t) ≤ ((i : ℝ) + 1) * K.P ^ (p.M + 1) :=
          Layer.hnormV_le_of_cnormOn i (B.U t) _ (by positivity) hcomp
      _ ≤ ((p.M : ℝ) + 1) * K.P ^ (p.M + 1) := by gcongr
  · intro t ht m a b _h2 hM
    have h := Layer.hnormV_le_of_cnormOn_aux1 (a + b) (B.U t) (K.P ^ (a + b + 1)) (by positivity) m
      (hS.taylorU t ht m (a + b) (hMk _ hM)) a b le_rfl
    calc |Analysis.vjet (B.U t) m a b| ≤ K.P ^ (a + b + 1) := h
      _ ≤ K.P ^ (p.M + 1) := hPk _ hM
      _ = 1 * K.P ^ (p.M + 1) := (one_mul _).symm
      _ ≤ ((p.M : ℝ) + 1) * K.P ^ (p.M + 1) := by gcongr; linarith
  · calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ((p.M : ℝ) + 1) * K.P ^ (p.M + 1) :=
        mul_le_mul (by linarith) hPM1 zero_le_one (by positivity)

/-- Derivatives of the transport remainder `RX` on the ball of radius `2 ρ` are at most
`C gauge ^ e ρ ^ (M + 1 - |v|)` for `0 < ρ ≤ 1`. -/
theorem targets_ring_s_cyl_8_aux_RX (rg : RingGeom) (Mβ : ℕ) (Cg : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (p : Layer.LayerParams), p.M = Mβ →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg →
      ∀ t ∈ Icc B.tIn B.τ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
        ∀ (v : List (Fin 2)) (y : R2), y ∈ Metric.ball (0 : R2) (2 * ρ) →
          |iteratedPartialDeriv v (R.RX t) y| ≤
              C * p.gauge Cg ^ e * ρ ^ ((Mβ : ℤ) + 1 - v.length) := by
  obtain ⟨C43, hC43, e43, h43⟩ := exists_cnormOn_RX_le Mβ
  refine ⟨C43 * (2 * ((Mβ : ℝ) + 1)) ^ e43, by positivity, (Mβ + 3) * e43, ?_⟩
  intro p hM κ B R K Nprev hS t ht ρ hρ hρ1 v y hy
  subst hM
  have hG := hS.gauge
  have hL := targets_ring_s_cyl_8_aux_l43 p R K Nprev Cg hS
  have h := h43 κ rg B R _ _ _ hL t ht ρ hρ hρ1 v.length
  have hG1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hγ0 : 0 ≤ p.gammaStar := by linarith [hL.one_le_γ]
  have hT0 : 0 ≤ K.Tera := K.Tera_pos.le
  have hP0 : 0 ≤ K.P := by linarith [K.P_one]
  set Q : ℝ := p.gammaStar * (1 + K.Tera) * (((p.M : ℝ) + 1) * K.P ^ (p.M + 1))
  have hQ0 : 0 ≤ Q := by positivity
  have hrhs0 : 0 ≤ C43 * Q ^ e43 * ρ ^ ((p.M : ℤ) + 1 - v.length) := by positivity
  have hpt := Evolution.abs_iterPartial_le_of_cnormOn hrhs0 h v le_rfl y hy
  refine hpt.trans ?_
  have hQle : Q ≤ (2 * ((p.M : ℝ) + 1)) * p.gauge Cg ^ (p.M + 3) := by
    have hγ : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
    have hT : 1 + K.Tera ≤ 2 * p.gauge Cg := by linarith [hG.Tera]
    have hP : K.P ^ (p.M + 1) ≤ p.gauge Cg ^ (p.M + 1) := pow_le_pow_left₀ hP0 hG.P _
    calc Q = p.gammaStar * (1 + K.Tera) * (((p.M : ℝ) + 1) * K.P ^ (p.M + 1)) := rfl
      _ ≤ p.gauge Cg * (2 * p.gauge Cg) * (((p.M : ℝ) + 1) * p.gauge Cg ^ (p.M + 1)) := by gcongr
      _ = (2 * ((p.M : ℝ) + 1)) * p.gauge Cg ^ (p.M + 3) := by ring
  have hQe : Q ^ e43 ≤ (2 * ((p.M : ℝ) + 1)) ^ e43 * p.gauge Cg ^ ((p.M + 3) * e43) := by
    calc Q ^ e43 ≤ ((2 * ((p.M : ℝ) + 1)) * p.gauge Cg ^ (p.M + 3)) ^
          e43 := pow_le_pow_left₀ hQ0 hQle _
      _ = _ := by rw [mul_pow, ← pow_mul]
  calc C43 * Q ^ e43 * ρ ^ ((p.M : ℤ) + 1 - v.length)
      ≤ C43 * ((2 * ((p.M : ℝ) + 1)) ^ e43 * p.gauge Cg ^ ((p.M + 3) * e43)) *
          ρ ^ ((p.M : ℤ) + 1 - v.length) := by gcongr
    _ = _ := by ring

/-- Envelope hypotheses survive multiplication by a smooth factor whose derivatives are at most
`Br λ ^ |v|` on the ball of radius `2 ℓ'`, with size `2 ^ imax G0 Br`. -/
theorem targets_ring_s_cyl_8_aux_envG {rg : RingGeom} {f r : R2 → ℝ}
    {ℓ' G0 lam Nl Br : ℝ} {imax : ℕ}
    (hE : EnvHypRing rg f ℓ' G0 lam Nl imax) (hlam1 : 1 ≤ lam) (hr : ContDiff ℝ ∞ r) (hBr : 0 ≤ Br)
    (hrb : ∀ v : List (Fin 2), v.length ≤ imax → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v r y| ≤ Br * lam ^ v.length) :
    EnvHypRing rg (fun x ↦ f x * r x) ℓ' (2 ^ imax * G0 * Br) lam Nl imax := by
  have hG0 := hE.G0_nonneg
  have hℓ : 0 < ℓ' := by
    rcases le_or_gt ℓ' 0 with h | h
    · have := hE.lam_ell; nlinarith
    · exact h
  have hsub : tsupport (fun x ↦ f x * r x) ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    tsupport_mul_subset_left.trans (hE.supp.trans (Metric.ball_subset_ball (by linarith)))
  refine ⟨hE.smooth.mul hr, tsupport_mul_subset_left.trans hE.supp, by positivity,
      hE.r0inv_le_lam, hE.lam_le,
    hE.lam_ell, ?_⟩
  intro i hi
  rw [← Analysis.cnormOn_eq_cnorm_of_tsupport_subset
    hsub]
  apply BoussinesqBlowup.Analysis.cnormOn_le_of_forall
  intro w hw x hx
  have hA : ∀ v : List (Fin 2), v.length ≤ i → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v f y| ≤ G0 * lam ^ v.length := fun v hv y _ ↦
    Analysis.abs_iterPartial_le_of_cnorm_le (by positivity)
          (hE.bound v.length (by omega)) v le_rfl y
  have hB : ∀ v : List (Fin 2), v.length ≤ i → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v r y| ≤ Br * lam ^ v.length := fun v hv y hy ↦ hrb v (by omega) y hy
  have h := Layer.abs_iteratedPartialDeriv_mul_le_pow_pow _ i f r G0 Br lam hE.smooth hr hG0 hBr
      hlam1 hA hB w hw x hx
  have h1 : (2 : ℝ) ^ i ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) hi
  have h2 : lam ^ w.length ≤ lam ^ i := pow_le_pow_right₀ hlam1 hw
  calc _ ≤ 2 ^ i * G0 * Br * lam ^ w.length := h
    _ ≤ 2 ^ imax * G0 * Br * lam ^ i :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hG0) hBr) h2
          (by positivity) (by positivity)

/-- Size facts for the pieces: `0 ≤ envScale ≤ growth θ_seed ≤ 64 N ^ (-1 + β)`. -/
theorem targets_ring_s_cyl_8_aux_envScale (p : Layer.LayerParams) {κ : ℝ} {rg : RingGeom}
    {B : NodeBackground rg}
    (R : NodeRecipeKin κ p.M B) (hA : AmpBound p R) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ)
    (j : ℕ) (hj : 1 ≤ j)
    (hN1 : 1 ≤ p.N) :
    0 ≤ envScale p R j t ∧ envScale p R j t ≤ R.growth t * p.thetaSeed ∧
      0 ≤ R.growth t * p.thetaSeed ∧ R.growth t * p.thetaSeed ≤ 64 * p.N ^ (-1 + p.β) := by
  have hNpos : 0 < p.N := p.N_pos
  have hϑ0 : 0 ≤ R.growth t * p.thetaSeed := mul_nonneg (hA t ht).1 (Real.rpow_nonneg hNpos.le _)
  have hx : p.N ^ (-(p.β * ((j : ℝ) - 1))) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hN1
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have := p.β_pos
    nlinarith
  refine ⟨?_, ?_, hϑ0, ?_⟩
  · unfold envScale; positivity
  · unfold envScale
    calc R.growth t * p.thetaSeed * p.N ^ (-(p.β * ((j : ℝ) - 1))) ≤ R.growth t * p.thetaSeed * 1 :=
          mul_le_mul_of_nonneg_left hx hϑ0
      _ = _ := mul_one _
  · have h := (hA t ht).2
    unfold Layer.LayerParams.thetaPark at h
    have h0 : 0 ≤ p.N ^ (-1 + p.β) := by positivity
    nlinarith [h, h0, hϑ0]

/-- The oscillating factors `cos` and `sin` of each mode phase are smooth. -/
theorem targets_ring_s_cyl_8_aux_phaseSmooth {κ : ℝ} {M : ℕ} {rg : RingGeom} {B : NodeBackground rg}
    (R : NodeRecipeKin κ M B) (N : ℝ) (l : ℕ) (q : Fin 2) (t : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ Real.cos (Layer.Pres2.phase R.X N l q t x)) ∧
      ContDiff ℝ ∞ (fun x ↦ Real.sin (Layer.Pres2.phase R.X N l q t x)) := by
  have hX : ContDiff ℝ ∞ (R.X t) := by
    have hE : R.X t = Analysis.taylorTrunc M (Analysis.Poly.eval (R.Xt t)) := by
      funext y
      change Analysis.Poly.eval (R.Xt t) y = _
      conv_lhs => rw [← Analysis.D3_1_jet_eval M (R.Xt t)]
      rw [Analysis.D3_1_eval_jet]
    rw [hE]; exact Layer.brace_split_aux_taylor _ _
  have hph : ContDiff ℝ ∞ (fun x ↦ Layer.Pres2.phase R.X N l q t x) := by
    unfold Layer.Pres2.phase
    exact (contDiff_const.mul hX).add contDiff_const
  exact ⟨Real.contDiff_cos.comp hph, Real.contDiff_sin.comp hph⟩

/-- One trigonometric slot of a presentation, `∑ Q_{l,q} trig(Φ_{l,q})`, has `C^k` norm at most an
explicit product of the envelope size `G`, the number of modes and `N ^ k`. -/
theorem targets_ring_s_cyl_8_aux_slot {κ : ℝ} {rg : RingGeom} {B : NodeBackground rg}
    (p : Layer.LayerParams)
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (t : ℝ)
    (hPH : PhaseRegimeRing rg (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell)) (hN1 : 1 ≤ p.N)
    (k j : ℕ) (C45 : ℝ) (e45 : ℕ) (hC45 : 0 ≤ C45)
    (h45 : ∀ (l : ℕ), 1 ≤ l → ∀ (ϑ : ℝ) (f : R2 → ℝ), ContDiff ℝ ∞ f →
      tsupport f ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
      Analysis.cnorm k (fun x ↦ f x * Real.sin (Layer.phaseΦ p.N l (R.X t) ϑ x)) ≤
          ENNReal.ofReal (C45 * (p.gammaStar + K.CX) ^ e45 *
            ∑ i ∈ Finset.range (k + 1), Analysis.cn i f * (p.N * l) ^ (k - i)) ∧
        Analysis.cnorm k (fun x ↦ f x * Real.cos (Layer.phaseΦ p.N l (R.X t) ϑ x)) ≤
          ENNReal.ofReal (C45 * (p.gammaStar + K.CX) ^ e45 *
            ∑ i ∈ Finset.range (k + 1), Analysis.cn i f * (p.N * l) ^ (k - i)))
    (Q : Analysis.Pres) (trig : ℝ → ℝ) (htrig : trig = Real.sin ∨ trig = Real.cos)
    (hL : Q.L ≤ 2 ^ j) (hz : ∀ q : Fin 2, Q.g 0 q t = fun _ ↦ 0)
    (hsm : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (Q.g l q t))
    (hsupp : ∀ (l : ℕ) (q : Fin 2), tsupport (Q.g l q t) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell))
    (G : ℝ) (hG : 0 ≤ G)
    (hcn : ∀ i ≤ k, ∀ (l : ℕ), 1 ≤ l → l ≤ Q.L → ∀ q : Fin 2, Analysis.cn i (Q.g l q t) ≤
      G * p.N ^ (2 * p.β * i)) :
    Analysis.cnorm k (fun x ↦ ∑ l ∈ Finset.range (Q.L + 1), ∑ q : Fin 2,
        Q.g l q t x * trig (Layer.Pres2.phase R.X p.N l q t x)) ≤
      ENNReal.ofReal (((2 : ℝ) ^ j + 1) * 2 *
        (C45 * (p.gammaStar + K.CX) ^ e45 *
          (((k : ℝ) + 1) * (G * (2 ^ (j * k) * p.N ^ (k : ℝ)))))) := by
  have hβ2 : p.β ≤ 1 / 2 := by linarith [p.β_le]
  have hγ0 : 0 ≤ p.gammaStar := by linarith [hPH.one_le_γ]
  have hCX0 : 0 ≤ K.CX := K.CX_pos.le
  set T : ℝ := C45 * (p.gammaStar + K.CX) ^ e45 *
      (((k : ℝ) + 1) * (G * (2 ^ (j * k) * p.N ^ (k : ℝ)))) with hT
  have hT0 : 0 ≤ T := by positivity
  have hmodes := Layer.cnorm_trig_modeSum_le_of_modes (L := Q.L) (fun l q ↦ Q.g l q t) hT0
    (src_rows_smooth_ring_aux_X R t) h45 hsm (fun l _ q ↦ hsupp l q) hz fun l hl1 hlQ q ↦ by
      have hlL : l ≤ 2 ^ j := hlQ.trans hL
      have hcn' : ∀ i ∈ Finset.range (k + 1),
          Analysis.cn i (Q.g l q t) * (p.N * l) ^ (k - i) ≤ G * (2 ^ (j * k) * p.N ^ (k : ℝ)) := by
        intro i hi
        have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
        exact Layer.cn_mul_pow_le_of_cn_le p.N p.β k i j l _ G hN1 hβ2 hik hlL hG
            (hcn i hik l hl1 hlQ q)
      have hsum : ∑ i ∈ Finset.range (k + 1), Analysis.cn i (Q.g l q t) * (p.N * l) ^ (k - i) ≤
          ((k : ℝ) + 1) * (G * (2 ^ (j * k) * p.N ^ (k : ℝ))) := by
        calc _ ≤ ∑ i ∈ Finset.range (k + 1),
              G * (2 ^ (j * k) * p.N ^ (k : ℝ)) := Finset.sum_le_sum hcn'
          _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      rw [hT]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hLr : (Q.L : ℝ) + 1 ≤ (2 : ℝ) ^ j + 1 := by
    have : (Q.L : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hL
    linarith
  have hfin : ENNReal.ofReal (((Q.L : ℝ) + 1) * (2 * T)) ≤
      ENNReal.ofReal (((2 : ℝ) ^ j + 1) * 2 * T) :=
    ENNReal.ofReal_le_ofReal
      (by nlinarith [mul_le_mul_of_nonneg_right hLr (by positivity : (0 : ℝ) ≤ 2 * T)])
  rcases htrig with h | h <;> subst h
  · exact hmodes.1.trans hfin
  · exact hmodes.2.trans hfin

/-- Sums of presentations that agree term by term agree. -/
private theorem targets_ring_s_cyl_8_aux_sum_congr (F G : ℕ → Layer.Pres2) :
    ∀ n, (∀ i < n, F i = G i) → Layer.Pres2.sum F n = Layer.Pres2.sum G n
  | 0, _ => rfl
  | n + 1, h => by
      change Layer.Pres2.add (Layer.Pres2.sum F n) (F n) =
          Layer.Pres2.add (Layer.Pres2.sum G n) (G n)
      rw [targets_ring_s_cyl_8_aux_sum_congr F G n (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)),
          h n (Nat.lt_succ_self n)]

/-- The sum of the first `n` entries of the piece family at stage `j ≥ n` equals that at stage `n`.
-/
theorem targets_ring_s_cyl_8_aux_sumTo_restrict (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {rg : RingGeom}
    {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (j n : ℕ) (hn : n ≤ j) :
    sumTo (pieceFam Pr p R Nprev j) n = sumTo (pieceFam Pr p R Nprev n) n := by
  unfold sumTo
  apply targets_ring_s_cyl_8_aux_sum_congr
  intro i hi
  rw [row_O14_aux_fam Pr p R Nprev j (i + 1) (by omega),
    row_O14_aux_fam Pr p R Nprev n (i + 1) (by omega)]

/-- The empty sum of pieces realizes to zero swirl and vorticity. -/
theorem targets_ring_s_cyl_8_aux_sumTo_zero (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ}
    {rg : RingGeom}
    {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (j : ℕ) (t : ℝ) :
    Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) 0) t = (fun _ ↦ 0) ∧
      Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) 0) t = (fun _ ↦ 0) := by
  constructor <;> funext x <;>
    simp [sumTo, Layer.Pres2.sum, Layer.Pres2.zero, Layer.Pres2.realTh,
      Layer.Pres2.realOm, Analysis.Pres.zero]

/-- An envelope bound `C (log N) ^ C E λ ^ i` gives the real bound `Cs (log N) ^ Cs E' N ^ (2 β i)`
for `|C| ≤ Cs` and `E ≤ E'`. -/
private theorem targets_ring_s_cyl_8_aux_cn (p : Layer.LayerParams) (hN1 : 1 ≤ p.N)
    (hlog1 : 1 ≤ Real.log p.N)
    {C Cs E E' : ℝ} (hCabs : |C| ≤ Cs) (hCs1 : 1 ≤ Cs) (hE0 : 0 ≤ E) (hEE : E ≤ E')
    (i : ℕ) {f : R2 → ℝ}
    (h : Analysis.cnorm i f ≤ ENNReal.ofReal (C * Real.log p.N ^ C * E * Layer.lamPow p i)) :
    Analysis.cn i f ≤ Cs * Real.log p.N ^ Cs * E' * p.N ^ (2 * p.β * i) := by
  have hNpos : 0 < p.N := by linarith
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hCs0 : 0 ≤ Cs := by linarith
  have hE'0 : 0 ≤ E' := hE0.trans hEE
  have hrhs0 : 0 ≤ Cs * Real.log p.N ^ Cs * E' * p.N ^ (2 * p.β * i) := by positivity
  have hCC : C * Real.log p.N ^ C ≤ Cs * Real.log p.N ^ Cs := by
    rcases le_or_gt C 0 with hc | _
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _)) (by positivity)
    · have h1 : C ≤ Cs := le_trans (le_abs_self _) hCabs
      exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 h1)
          (Real.rpow_nonneg hlog0 _) hCs0
  have hle : C * Real.log p.N ^ C * E * Layer.lamPow p i ≤
      Cs * Real.log p.N ^ Cs * E' * p.N ^ (2 * p.β * i) := by
    unfold Layer.lamPow
    exact mul_le_mul_of_nonneg_right (mul_le_mul hCC hEE hE0 (by positivity))
        (Real.rpow_nonneg hNpos.le _)
  by_cases htop : Analysis.cnorm i f = ⊤
  · have : ENNReal.ofReal (C * Real.log p.N ^ C * E * Layer.lamPow p i) =
        ⊤ := eq_top_iff.mpr (htop ▸ h)
    exact absurd this ENNReal.ofReal_ne_top
  · unfold Analysis.cn
    exact ENNReal.toReal_le_of_le_ofReal hrhs0 (h.trans (ENNReal.ofReal_le_ofReal hle))

/-- Domination `A L ^ a s ≤ T L ^ T s` for `A, a ≤ T` and `L ≥ 1`. -/
private theorem targets_ring_s_cyl_8_aux_dom {A a T L s : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ T)
    (ha : a ≤ T) (hL : 1 ≤ L)
    (hs : 0 ≤ s) : A * L ^ a * s ≤ T * L ^ T * s := by
  have h1 : L ^ a ≤ L ^ T := Real.rpow_le_rpow_of_exponent_le hL ha
  have hT0 : 0 ≤ T := hA0.trans hA
  exact mul_le_mul_of_nonneg_right (mul_le_mul hA h1 (Real.rpow_nonneg (by linarith) _) hT0) hs

/-- Core of `targets_ring`: for each order `k`, the realized swirl and vorticity of the sum of the
pieces up to `j` are smooth, supported in the ball of radius `γ* ℓ`, with `C^k` norms at most
`T (log N) ^ T N ^ (β + k)`, given Lemma 4.5 and the envelope bounds. -/
private theorem targets_ring_s_cyl_8_aux_core (rg : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (h45 : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
      ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (ϑ : ℝ) (f : R2 → ℝ),
        ContDiff ℝ ∞ f → tsupport f ⊆ Metric.ball (0 : R2) ℓ' →
        Analysis.cnorm k (fun x ↦ f x * Real.sin (Layer.phaseΦ N l X ϑ x)) ≤
            ENNReal.ofReal (C * (γ + CX) ^ e * ∑ i ∈ Finset.range (k + 1),
              Analysis.cn i f * (N * l) ^ (k - i)) ∧
          Analysis.cnorm k (fun x ↦ f x * Real.cos (Layer.phaseΦ N l X ϑ x)) ≤
            ENNReal.ofReal (C * (γ + CX) ^ e * ∑ i ∈ Finset.range (k + 1),
              Analysis.cn i f * (N * l) ^ (k - i)))
    (hEnv : ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        EnvBoundAt (pieces Pr p R Nprev) p κ B R C j m t)
    (hBands : ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground rg}
      (R : NodeRecipeKin κ p.M B) (Nprev : ℝ),
      ∀ j, 1 ≤ j →
        (piece Pr p R Nprev j).th.L ≤ 2 ^ j ∧ (piece Pr p R Nprev j).om.L ≤ 2 ^ j ∧
        (Ftilde Pr p R Nprev j).th.L ≤ 2 ^ (j + 1) ∧ (Ftilde Pr p R Nprev j).om.L ≤ 2 ^ (j + 1) ∧
        (∀ (q : Fin 2) (t : ℝ), (piece Pr p R Nprev j).th.g 0 q t = fun _ ↦ 0) ∧
        (∀ (q : Fin 2) (t : ℝ), (piece Pr p R Nprev j).om.g 0 q t = fun _ ↦ 0) ∧
        (∀ (q : Fin 2) (t : ℝ), (Ftilde Pr p R Nprev j).th.g 0 q t = fun _ ↦ 0) ∧
        (∀ (q : Fin 2) (t : ℝ), (Ftilde Pr p R Nprev j).om.g 0 q t = fun _ ↦ 0)) :
    ∃ Nthr : ℝ, ∀ k : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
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
            ENNReal.ofReal (T * Real.log p.N ^ T * p.N ^ (p.β + k))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun k ↦ ⟨1, le_rfl, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  obtain ⟨N₁, hE⟩ := hEnv
  refine ⟨N₁, fun k ↦ ?_⟩
  obtain ⟨C45, hC45, e45, h45k⟩ := h45 k
  have hex : ∀ i j : ℕ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → N₁ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j + 1 ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        EnvBoundAt (pieces Pr p R Nprev) p κ B R C (j + 1) i t :=
          fun i j ↦ hE i (j + 1) (Nat.le_add_left 1 j)
  choose Cenv hCenv using hex
  set Cs : ℝ := 1 + ∑ j ∈ Finset.range Mβ, ∑ i ∈ Finset.range (k + 1), |Cenv i j| with hCsdef
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range Mβ, ∑ i ∈ Finset.range (k + 1), |Cenv i j| :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hCs1 : 1 ≤ Cs := by rw [hCsdef]; linarith
  have hCi : ∀ i ≤ k, ∀ j < Mβ, |Cenv i j| ≤ Cs := by
    intro i hi j hj
    have h1 : |Cenv i j| ≤ ∑ i ∈ Finset.range (k + 1), |Cenv i j| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (Cenv i j)) (Finset.mem_range.mpr (by omega))
    have h2 : ∑ i ∈ Finset.range (k + 1), |Cenv i j| ≤ ∑ j ∈ Finset.range Mβ,
        ∑ i ∈ Finset.range (k + 1), |Cenv i j| :=
      Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (Cenv i j))
        (Finset.mem_range.mpr hj)
    rw [hCsdef]; linarith
  set Aθ : ℝ := ((2 : ℝ) ^ Mβ + 1) * 2 *
      (C45 * 2 ^ e45 * (((k : ℝ) + 1) * (Cs * 64 * 2 ^ (Mβ * k)))) with hAθ
  set Aω : ℝ := ((2 : ℝ) ^ Mβ + 1) * 2 *
      (C45 * 2 ^ e45 * (((k : ℝ) + 1) * (2 ^ Mβ * Cs * 64 * 2 ^ (Mβ * k)))) with hAω
  set a : ℝ := Cg * e45 + Cs + |Cg| with hadef
  set A' : ℝ := max (max Aθ Aω) (max a 1)
  set T : ℝ := ((Mβ : ℝ) + 1) * A' with hTdef
  have hAθ0 : 0 ≤ Aθ := by positivity
  have hAω0 : 0 ≤ Aω := by positivity
  have hA'1 : 1 ≤ A' := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT1 : 1 ≤ T := by nlinarith
  have hA'T : A' ≤ T := by nlinarith
  refine ⟨T, hT1, ?_⟩
  intro p hp hpN κ B R K Nprev hR hA j hj1 hjM t ht
  have hG := hR.gauge
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hPH := hR.phase t ht
  have hγ0 : 0 ≤ p.gammaStar := by linarith [hPH.one_le_γ]
  have hCX0 : 0 ≤ K.CX := K.CX_pos.le
  obtain ⟨hnu0, hnu⟩ := Layer.piece_size_om_aux_nu p B.toBackground K Nprev Cg hG
  have hgauge := Layer.piece_size_th_aux_gauge (Real.log p.N) Cg p.gammaStar K.CX e45 hlog0 hγ0 hCX0
    hG.gammaStar hG.CX
  have hXs := src_rows_smooth_ring_aux_X R t
  obtain ⟨hsuppAll, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hR t ht
  have hE1 := targets_ring_s_cyl_8_aux_envScale p R hA t ht
  set Sθ : ℝ := p.N ^ (-1 + p.β) * p.N ^ (k : ℝ) with hSθ
  set Sω : ℝ := p.N ^ (p.β + k) with hSω
  have hSθ0 : 0 ≤ Sθ := by positivity
  have hSω0 : 0 ≤ Sω := by positivity
  have hνS : B.nu κ p.N * (64 * p.N ^ (-1 + p.β)) * p.N ^ (k : ℝ) ≤
      64 * Real.log p.N ^ Cg * Sω := by
    have h1 : p.N * p.N ^ (-1 + p.β) * p.N ^ (k : ℝ) = Sω := by
      rw [hSω, ← Real.rpow_one_add' hNpos.le (by linarith [p.β_pos] : (1 : ℝ) + (-1 + p.β) ≠ 0) ,
        ← Real.rpow_add hNpos]
      ring_nf
    calc B.nu κ p.N * (64 * p.N ^ (-1 + p.β)) * p.N ^ (k : ℝ)
        ≤ (p.N * p.gauge Cg) * (64 * p.N ^ (-1 + p.β)) * p.N ^ (k : ℝ) := by gcongr
      _ = 64 * p.gauge Cg * (p.N * p.N ^ (-1 + p.β) * p.N ^ (k : ℝ)) := by ring
      _ = 64 * Real.log p.N ^ Cg * Sω := by rw [h1]; rfl
  have hpiece : ∀ i, 1 ≤ i → i ≤ p.M →
      ((ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev i) t) ∧
        tsupport (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev i) t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        HasCompactSupport (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev i) t)) ∧
      (ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev i) t) ∧
        tsupport (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev i) t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        HasCompactSupport (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev i) t))) ∧
      Analysis.cnorm k (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev i) t) ≤
        ENNReal.ofReal (Aθ * Real.log p.N ^ a * Sθ) ∧
      Analysis.cnorm k (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev i) t) ≤
        ENNReal.ofReal (Aω * Real.log p.N ^ a * Sω) := by
    intro i hi1 hiM
    have hiMβ : i ≤ Mβ := hM ▸ hiM
    set P := piece Pr p R Nprev i
    have hsm := fun l q ↦ piece_smooth_ring Pr β Cg p hp R K Nprev hR i hi1 t ht l q
    have hgsT : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.th.g l q t) := fun l q ↦ (hsm l q).1.1
    have hgsO : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.om.g l q t) := fun l q ↦ (hsm l q).2.1.1
    have hspT : ∀ (l : ℕ) (q : Fin 2), tsupport (P.th.g l q t) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
      fun l q ↦ (hsuppAll i hi1 l q).1.trans hseed
    have hspO : ∀ (l : ℕ) (q : Fin 2), tsupport (P.om.g l q t) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
      fun l q ↦ (hsuppAll i hi1 l q).2.1.trans hseed
    obtain ⟨hLth, hLom, -, -, hzT, hzO, -, -⟩ := hBands p R Nprev i hi1
    have hreg := Layer.contDiff_realTh_realOm R.X t hXs p.N P (p.gammaStar * p.ell)
      (fun l _ q ↦ ⟨hgsT l q, hspT l q⟩) (fun l _ q ↦ ⟨hgsO l q, hspO l q⟩)
    have henv : ∀ i' ≤ k, ∀ (l : ℕ) (q : Fin 2),
        Analysis.cnorm i' (P.th.g l q t) ≤
          ENNReal.ofReal (Cenv i' (i - 1) * Real.log p.N ^ Cenv i' (i - 1) *
          envScale p R i t * Layer.lamPow p i') ∧
        Analysis.cnorm i' (P.om.g l q t) ≤
          ENNReal.ofReal (B.nu κ p.N * l * (Cenv i' (i - 1) * Real.log p.N ^ Cenv i' (i - 1) *
          envScale p R i t * Layer.lamPow p i')) := by
      intro i' _ l q
      have h := hCenv i' (i - 1) p hp hpN R K Nprev hR hA (by omega) t ht
      rw [Nat.sub_add_cancel hi1] at h
      exact h l q
    obtain ⟨hEs0, hEs1, _, hgr⟩ := hE1 i hi1 hN1
    have hEle : envScale p R i t ≤ 64 * p.N ^ (-1 + p.β) := hEs1.trans hgr
    have hcnT : ∀ i' ≤ k, ∀ (l : ℕ), 1 ≤ l → l ≤ P.th.L → ∀ q : Fin 2,
        Analysis.cn i' (P.th.g l q t) ≤ (Cs * Real.log p.N ^ Cs * (64 * p.N ^ (-1 + p.β))) * p.N ^
          (2 * p.β * i') := by
      intro i' hi' l _ _ q
      exact targets_ring_s_cyl_8_aux_cn p hN1 hlog1 (hCi i' hi' (i - 1) (by omega)) hCs1 hEs0 hEle
          i' (henv i' hi' l q).1
    have hcnO : ∀ i' ≤ k, ∀ (l : ℕ), 1 ≤ l → l ≤ P.om.L → ∀ q : Fin 2,
        Analysis.cn i' (P.om.g l q t) ≤
          (Cs * Real.log p.N ^ Cs * (B.nu κ p.N * 2 ^ Mβ * (64 * p.N ^ (-1 + p.β)))) * p.N ^
            (2 * p.β * i') := by
      intro i' hi' l hl1 hlL q
      have h := (henv i' hi' l q).2
      have hlR : (l : ℝ) ≤ (2 : ℝ) ^ Mβ := by
        exact_mod_cast hlL.trans (hLom.trans (Nat.pow_le_pow_right (by norm_num) hiMβ))
      have e : B.nu κ p.N * l *
          (Cenv i' (i - 1) * Real.log p.N ^ Cenv i' (i - 1) *
            envScale p R i t * Layer.lamPow p i') =
          Cenv i' (i - 1) * Real.log p.N ^ Cenv i' (i - 1) * (B.nu κ p.N * l * envScale p R i t) *
            Layer.lamPow p i' := by
        linarith
      rw [e] at h
      have hE0' : 0 ≤ B.nu κ p.N * l * envScale p R i t := by positivity
      have hEE' : B.nu κ p.N * l * envScale p R i t ≤
          B.nu κ p.N * 2 ^ Mβ * (64 * p.N ^ (-1 + p.β)) := by gcongr
      exact targets_ring_s_cyl_8_aux_cn p hN1 hlog1 (hCi i' hi' (i - 1) (by omega))
          hCs1 hE0' hEE' i' h
    have h45t := fun (l : ℕ) (hl : 1 ≤ l) (ϑ : ℝ) (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f)
        (hfs : tsupport f ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell)) ↦
      h45k (R.X t) p.M p.gammaStar K.CX _ hPH p.N hN1 l hl ϑ f hf hfs
    have hslotT := targets_ring_s_cyl_8_aux_slot p R K t hPH hN1 k i C45 e45 hC45 h45t P.th
        Real.sin (Or.inl rfl)
      hLth (fun q ↦ hzT q t) hgsT hspT _ (by positivity) hcnT
    have hslotO := targets_ring_s_cyl_8_aux_slot p R K t hPH hN1 k i C45 e45 hC45 h45t P.om
        Real.cos (Or.inr rfl)
      hLom (fun q ↦ hzO q t) hgsO hspO _ (by positivity) hcnO
    have h2i : (2 : ℝ) ^ i ≤ 2 ^ Mβ := pow_le_pow_right₀ (by norm_num) hiMβ
    have h2ik : (2 : ℝ) ^ (i * k) ≤ 2 ^ (Mβ * k) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right k hiMβ)
    have hloga : Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs ≤ Real.log p.N ^ a := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hlog1 (by rw [hadef]; linarith [abs_nonneg Cg])
    have hloga' : Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs * Real.log p.N ^ Cg ≤
        Real.log p.N ^ a := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hlog1 (by rw [hadef]; linarith [le_abs_self Cg])
    refine ⟨hreg, hslotT.trans (ENNReal.ofReal_le_ofReal ?_),
        hslotO.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · calc ((2 : ℝ) ^ i + 1) * 2 * (C45 * (p.gammaStar + K.CX) ^ e45 *
            (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs * (64 * p.N ^ (-1 + p.β)) *
              (2 ^ (i * k) * p.N ^ (k : ℝ)))))
          ≤ ((2 : ℝ) ^ Mβ + 1) * 2 * (C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
            (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs * (64 * p.N ^ (-1 + p.β)) *
              (2 ^ (Mβ * k) * p.N ^ (k : ℝ))))) := by
            gcongr
        _ = Aθ * (Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs) * Sθ := by rw [hAθ, hSθ]; ring
        _ ≤ Aθ * Real.log p.N ^ a * Sθ := by gcongr
    · calc ((2 : ℝ) ^ i + 1) * 2 * (C45 * (p.gammaStar + K.CX) ^ e45 *
            (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs *
              (B.nu κ p.N * 2 ^ Mβ * (64 * p.N ^ (-1 + p.β))) *
              (2 ^ (i * k) * p.N ^ (k : ℝ)))))
          ≤ ((2 : ℝ) ^ Mβ + 1) * 2 * (C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
            (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs *
              (B.nu κ p.N * 2 ^ Mβ * (64 * p.N ^ (-1 + p.β))) *
              (2 ^ (Mβ * k) * p.N ^ (k : ℝ))))) := by
            gcongr
        _ = ((2 : ℝ) ^ Mβ + 1) * 2 *
            (C45 * 2 ^ e45 * (((k : ℝ) + 1) * (2 ^ Mβ * Cs * 2 ^ (Mβ * k)))) *
            (Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs) *
            (B.nu κ p.N * (64 * p.N ^ (-1 + p.β)) * p.N ^ (k : ℝ)) := by ring
        _ ≤ ((2 : ℝ) ^ Mβ + 1) * 2 *
            (C45 * 2 ^ e45 * (((k : ℝ) + 1) * (2 ^ Mβ * Cs * 2 ^ (Mβ * k)))) *
            (Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs) *
              (64 * Real.log p.N ^ Cg * Sω) := by gcongr
        _ = Aω * (Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs * Real.log p.N ^ Cg) * Sω := by
            linarith
        _ ≤ Aω * Real.log p.N ^ a * Sω := by gcongr
  have hAθT : Aθ ≤ A' := le_trans (le_max_left _ _) (le_max_left _ _)
  have hAωT : Aω ≤ A' := le_trans (le_max_right _ _) (le_max_left _ _)
  have haT : a ≤ A' := le_trans (le_max_left _ _) (le_max_right _ _)
  have hdomθ : Aθ * Real.log p.N ^ a * Sθ ≤ A' * Real.log p.N ^ A' * Sθ :=
    targets_ring_s_cyl_8_aux_dom hAθ0 hAθT haT hlog1 hSθ0
  have hdomω : Aω * Real.log p.N ^ a * Sω ≤ A' * Real.log p.N ^ A' * Sω :=
    targets_ring_s_cyl_8_aux_dom hAω0 hAωT haT hlog1 hSω0
  have hjsum : ∀ s : ℝ, 0 ≤ s → (j : ℝ) * (A' * Real.log p.N ^ A' * s) ≤
      T * Real.log p.N ^ T * s := by
    intro s hs
    have hjR : (j : ℝ) ≤ (Mβ : ℝ) + 1 := by
      have : (j : ℝ) ≤ Mβ := by exact_mod_cast (hM ▸ hjM)
      linarith
    have h1 : Real.log p.N ^ A' ≤ Real.log p.N ^ T := Real.rpow_le_rpow_of_exponent_le hlog1 hA'T
    calc (j : ℝ) * (A' * Real.log p.N ^ A' * s) ≤
          ((Mβ : ℝ) + 1) * (A' * Real.log p.N ^ A' * s) := by
          gcongr
      _ = T * Real.log p.N ^ A' * s := by rw [hTdef]; ring
      _ ≤ T * Real.log p.N ^ T * s := by gcongr
  have h1sum : ∀ s : ℝ, 0 ≤ s → A' * Real.log p.N ^ A' * s ≤ T * Real.log p.N ^ T * s := by
    intro s hs
    have h3 := hjsum s hs
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have h2 : 0 ≤ A' * Real.log p.N ^ A' * s := by positivity
    calc A' * Real.log p.N ^ A' * s = 1 * (A' * Real.log p.N ^ A' * s) := (one_mul _).symm
      _ ≤ (j : ℝ) * (A' * Real.log p.N ^ A' * s) := mul_le_mul_of_nonneg_right hj1' h2
      _ ≤ _ := h3
  have hstab := row_O14_aux_fam Pr p R Nprev
  have hsumTh : Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t =
      fun x ↦ ∑ i ∈ Finset.range j,
        Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (i + 1)) t x := by
    funext x
    unfold sumTo
    rw [Layer.realPres2_linear_aux_thsum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hstab j (i + 1) (by simp at hi; omega)]
  have hsumOm : Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t =
      fun x ↦ ∑ i ∈ Finset.range j,
        Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) t x := by
    funext x
    unfold sumTo
    rw [Layer.realPres2_linear_aux_omsum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hstab j (i + 1) (by simp at hi; omega)]
  have hkle : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  obtain ⟨⟨hregT, hregO⟩, hszT, hszO⟩ := hpiece j hj1 hjM
  refine ⟨⟨hregT.1, hregT.2.1, hszT.trans (ENNReal.ofReal_le_ofReal (hdomθ.trans (h1sum _ hSθ0)))⟩,
    ⟨hregO.1, hregO.2.1, hszO.trans (ENNReal.ofReal_le_ofReal (hdomω.trans (h1sum _ hSω0)))⟩,
      ?_, ?_⟩
  · rw [hsumTh]
    refine ⟨ContDiff.sum fun i hi ↦
        ((hpiece (i + 1) (Nat.le_add_left 1 i) (by simp at hi; omega)).1).1.1,
      Layer.tsupport_finset_sum_subset _ _ _ (fun i hi ↦
        ((hpiece (i + 1) (Nat.le_add_left 1 i) (by simp at hi; omega)).1).1.2.1), ?_⟩
    calc _ ≤ ∑ i ∈ Finset.range j,
          Analysis.cnorm k (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (i + 1)) t) :=
          Analysis.cnorm_finset_sum_le k _ j (fun i hi ↦
            (((hpiece (i + 1) (Nat.le_add_left 1 i) (by omega)).1).1.1).of_le hkle)
      _ ≤ ∑ _ ∈ Finset.range j, ENNReal.ofReal (A' * Real.log p.N ^ A' * Sθ) :=
          Finset.sum_le_sum fun i hi ↦
            ((hpiece (i + 1) (Nat.le_add_left 1 i) (by simp at hi; omega)).2.1).trans
              (ENNReal.ofReal_le_ofReal hdomθ)
      _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg j)]
          exact ENNReal.ofReal_le_ofReal (hjsum _ hSθ0)
  · rw [hsumOm]
    refine ⟨ContDiff.sum fun i hi ↦
        ((hpiece (i + 1) (Nat.le_add_left 1 i) (by simp at hi; omega)).1).2.1,
      Layer.tsupport_finset_sum_subset _ _ _ (fun i hi ↦
        ((hpiece (i + 1) (Nat.le_add_left 1 i) (by simp at hi; omega)).1).2.2.1), ?_⟩
    calc _ ≤ ∑ i ∈ Finset.range j,
          Analysis.cnorm k (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) t) :=
          Analysis.cnorm_finset_sum_le k _ j (fun i hi ↦
            (((hpiece (i + 1) (Nat.le_add_left 1 i) (by omega)).1).2.1).of_le hkle)
      _ ≤ ∑ _ ∈ Finset.range j, ENNReal.ofReal (A' * Real.log p.N ^ A' * Sω) :=
          Finset.sum_le_sum fun i hi ↦
            ((hpiece (i + 1) (Nat.le_add_left 1 i) (by simp at hi; omega)).2.2).trans
              (ENNReal.ofReal_le_ofReal hdomω)
      _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg j)]
          exact ENNReal.ofReal_le_ofReal (hjsum _ hSω0)

/-- Target bounds for the sums of the pieces on the ring: past a threshold in `N`, for each order
`k` there is `T ≥ 1` such that the realized swirl and vorticity of the sum of the pieces up to `j`
are smooth, supported in the ball of radius `γ* ℓ`, with `C^k` norms at most
`T (log N) ^ T N ^ (β + k)`. -/
theorem targets_ring (rg : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ k : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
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
            ENNReal.ofReal (T * Real.log p.N ^ T * p.N ^ (p.β + k))) := by
  have hCg' : 0 ≤ max Cg 0 := le_max_right _ _
  obtain ⟨N₁, hE⟩ := envBound_recipe_ring rg Pr β (max Cg 0) hCg'
  have hEnv : ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev (max Cg 0) → AmpBound p R → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        EnvBoundAt (pieces Pr p R Nprev) p κ B R C j m t := by
    refine ⟨N₁, fun m j hj ↦ ?_⟩
    obtain ⟨C, hC⟩ := hE m j hj
    exact ⟨C, fun p hp hpN κ B R K Nprev hR hA hjM t ht ↦
        hC p hp hpN R K Nprev hR hA (Nat.le_succ_of_le hjM) t ht⟩
  obtain ⟨Nthr, hcore⟩ := targets_ring_s_cyl_8_aux_core rg Pr β (max Cg 0)
      (exists_cnorm_mul_sin_cos_phase_le_ring rg) hEnv
    (fun p κ B R Nprev j hj ↦ by
      have h := piece_bands_ring Pr p R Nprev j hj
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, ?_⟩
      have h8 := h.2.2.2.2.2.2.2
      exact h8)
  refine ⟨Nthr, fun k ↦ ?_⟩
  obtain ⟨T, hT1, h⟩ := hcore k
  exact ⟨T, hT1, fun p hp hpN κ B R K Nprev hR hA ↦
    h p hp hpN R K Nprev (targets_ring_s_cyl_8_aux_recipeMono p R K Nprev (le_max_left _ _) hR) hA⟩

/-- A smooth function supported in the disc of radius `ρ ≤ R₀`, translated to an admissible node, is
an admissible source. -/
theorem vDiff_ring_s_cyl_4_aux_p9_adm (g : RingGeom) (xc : R2) (hxc : g.NodeOK xc) (f : R2 → ℝ)
    (hf : ContDiff ℝ ∞ f) (ρ : ℝ) (hρ : ρ ≤ g.R₀) (hsupp : tsupport f ⊆ Metric.closedBall 0 ρ) :
    Ring3D.AdmSrc g.r₀ (fun y ↦ f (y - xc)) :=
  FgParts_reg_ring_aux_adm g xc hxc f hf ρ (by linarith [g.R₀_pos]) hsupp

/-- The recentred velocity law is additive on admissible sources. -/
theorem vDiff_ring_s_cyl_4_aux_p9_KN_add {g : RingGeom} {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (xc : R2) (f h : R2 → ℝ)
    (hf : Ring3D.AdmSrc g.r₀ (fun y ↦ f (y - xc))) (hh : Ring3D.AdmSrc g.r₀ (fun y ↦ h (y - xc))) :
    KN Kop xc (fun y ↦ f y + h y) = fun x ↦ KN Kop xc f x + KN Kop xc h x := by
  have hlin := hK.linear (fun y ↦ f (y - xc)) (fun y ↦ h (y - xc)) 1 1 hf hh
  simp only [one_smul] at hlin
  funext x
  change Kop (fun y ↦ f (y - xc) + h (y - xc)) (xc + x) = _
  have e : (fun y ↦ f (y - xc) + h (y - xc)) = (fun y ↦ f (y - xc)) + (fun y ↦ h (y - xc)) := rfl
  rw [e, hlin]
  rfl

/-- The recentred velocity law of an admissible source is smooth on the half-plane `r > 0`. -/
theorem vDiff_ring_s_cyl_4_aux_p9_KN_smooth {g : RingGeom} {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (xc : R2) (f : R2 → ℝ)
    (hf : Ring3D.AdmSrc g.r₀ (fun y ↦ f (y - xc))) :
    ContDiffOn ℝ ∞ (KN Kop xc f) (halfPlaneN g xc) := by
  have hs := hK.smooth _ hf
  have hmaps : Set.MapsTo (fun x : R2 ↦ xc + x) (halfPlaneN g xc) (Ring3D.halfPlane g.r₀) :=
    fun x hx ↦ ((isOpen_halfPlaneN_and_mem_iff g xc).2 x).mp hx
  exact hs.comp (contDiff_const.add contDiff_id).contDiffOn hmaps

/-- Triangle inequality for the ring velocity norm of fields smooth on the half-plane `r > 0`. -/
theorem vDiff_ring_s_cyl_4_aux_p9_vel_add (g : RingGeom) (xc : R2) (m : ℕ) (v w : R2 → R2)
    (hv : ContDiffOn ℝ ∞ v (halfPlaneN g xc)) (hw : ContDiffOn ℝ ∞ w (halfPlaneN g xc)) :
    velCnormRing g xc m (fun x ↦ v x + w x) ≤ velCnormRing g xc m v + velCnormRing g xc m w :=
  velCnormRing_add g xc m v w (contDiffOn_euclidean.mp hv) (contDiffOn_euclidean.mp hw)

/-- The recentred velocity law of a finite sum of admissible sources is the sum of their velocities,
and the sum is admissible. -/
theorem vDiff_ring_s_cyl_4_aux_p9_KN_sum {g : RingGeom} {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (xc : R2) (F : ℕ → R2 → ℝ)
    (hF : ∀ i, Ring3D.AdmSrc g.r₀ (fun y ↦ F i (y - xc))) :
    ∀ n : ℕ, Ring3D.AdmSrc g.r₀ (fun y ↦ ∑ i ∈ Finset.range n, F i (y - xc)) ∧
      KN Kop xc (fun x ↦ ∑ i ∈ Finset.range n, F i x) =
        fun x ↦ ∑ i ∈ Finset.range n, KN Kop xc (F i) x
  | 0 => by
    refine ⟨by simpa using admSrc_const_zero g.r₀, ?_⟩
    funext x
    simp only [Finset.range_zero, Finset.sum_empty]
    have h0 := admSrc_const_zero g.r₀
    have hlin := hK.linear (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) 0 0 h0 h0
    simp only [zero_smul, add_zero] at hlin
    change Kop (fun _ ↦ (0 : ℝ)) (xc + x) = 0
    have e : (fun _ : R2 ↦ (0 : ℝ)) = (0 : R2 → ℝ) := rfl
    have h2 : Kop (0 : R2 → ℝ) = 0 := by simpa using hlin
    rw [e, h2]
    rfl
  | n + 1 => by
    obtain ⟨hadm, hsum⟩ := vDiff_ring_s_cyl_4_aux_p9_KN_sum hK xc F hF n
    have hadm' : Ring3D.AdmSrc g.r₀ (fun y ↦ (fun z ↦ ∑ i ∈ Finset.range n, F i z) (y - xc)) := hadm
    refine ⟨?_, ?_⟩
    · have := admSrc_add _ _ _ hadm (hF n)
      simpa [Finset.sum_range_succ] using this
    · have hadd := vDiff_ring_s_cyl_4_aux_p9_KN_add hK xc (fun z ↦ ∑ i ∈ Finset.range n, F i z)
          (F n) hadm' (hF n)
      funext x
      have e1 : (fun x ↦ ∑ i ∈ Finset.range (n + 1), F i x)
          = fun x ↦ (∑ i ∈ Finset.range n, F i x) + F n x := by
        funext y; rw [Finset.sum_range_succ]
      rw [e1, hadd, Finset.sum_range_succ, hsum]

/-- Triangle inequality for finite sums in the ring velocity norm. -/
theorem vDiff_ring_s_cyl_4_aux_p9_vel_sum (g : RingGeom) (xc : R2) (m : ℕ) (V : ℕ → R2 → R2)
    (hV : ∀ i, ContDiffOn ℝ ∞ (V i) (halfPlaneN g xc)) :
    ∀ n : ℕ, ContDiffOn ℝ ∞ (fun x ↦ ∑ i ∈ Finset.range (n + 1), V i x) (halfPlaneN g xc) ∧
      velCnormRing g xc m (fun x ↦ ∑ i ∈ Finset.range (n + 1), V i x) ≤
        ∑ i ∈ Finset.range (n + 1), velCnormRing g xc m (V i)
  | 0 => by
    have e : (fun x ↦ ∑ i ∈ Finset.range (0 + 1), V i x) = V 0 := by norm_num
    rw [e]
    exact ⟨hV 0, by simp⟩
  | n + 1 => by
    obtain ⟨hc, hle⟩ := vDiff_ring_s_cyl_4_aux_p9_vel_sum g xc m V hV n
    have e : (fun x ↦ ∑ i ∈ Finset.range (n + 1 + 1), V i x)
        = fun x ↦ (∑ i ∈ Finset.range (n + 1), V i x) + V (n + 1) x := by
      funext x; rw [Finset.sum_range_succ]
    rw [e]
    refine ⟨hc.add (hV (n + 1)), ?_⟩
    calc velCnormRing g xc m (fun x ↦ (∑ i ∈ Finset.range (n + 1), V i x) + V (n + 1) x)
        ≤ velCnormRing g xc m (fun x ↦ ∑ i ∈ Finset.range (n + 1), V i x) +
          velCnormRing g xc m (V (n + 1)) :=
          vDiff_ring_s_cyl_4_aux_p9_vel_add g xc m _ _ hc (hV (n + 1))
      _ ≤ (∑ i ∈ Finset.range (n + 1), velCnormRing g xc m (V i)) +
          velCnormRing g xc m (V (n + 1)) :=
          add_le_add hle le_rfl
      _ = ∑ i ∈ Finset.range (n + 1 + 1), velCnormRing g xc m (V i) :=
          (Finset.sum_range_succ (fun i ↦ velCnormRing g xc m (V i)) (n + 1)).symm

/-- A packet with a smooth envelope supported in the ball of radius `ℓ'` is smooth, supported in
that ball, compactly supported and, translated to the node, an admissible source. -/
private theorem vDiff_ring_s_cyl_4_aux_packet (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ')
    (N : ℝ) (l : ℕ) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (ϑ : ℝ) :
    ContDiff ℝ ∞ (Layer.packet N l X ϑ g) ∧ tsupport (Layer.packet N l X ϑ g) ⊆
      Metric.ball (0 : R2) ℓ' ∧
      HasCompactSupport (Layer.packet N l X ϑ g) ∧
      Ring3D.AdmSrc rg.r₀ (fun y ↦ Layer.packet N l X ϑ g (y - xc)) := by
  have hX := contDiff_of_phaseHypRing X M γ CX ℓ' h.hx
  have hsm : ContDiff ℝ ∞ (Layer.packet N l X ϑ g) := by
    unfold Layer.packet Layer.phaseΦ Layer.phiL
    exact hg.mul (Real.contDiff_cos.comp (by fun_prop))
  have hts : tsupport (Layer.packet N l X ϑ g) ⊆ Metric.ball (0 : R2) ℓ' :=
    (tsupport_mul_subset_left (f := g)).trans hsupp
  have hcp : HasCompactSupport (Layer.packet N l X ϑ g) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ℓ') (isClosed_tsupport _)
      (hts.trans Metric.ball_subset_closedBall)
  have hℓR : ℓ' ≤ rg.R₀ := by
    have h1 := h.ℓ'_le
    unfold ell0Ring at h1
    have h2 : ℓ' ≤ rg.R₀ / 2 := h1.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [rg.R₀_pos]
  exact ⟨hsm, hts, hcp, vDiff_ring_s_cyl_4_aux_p9_adm rg xc hxc _ hsm ℓ' hℓR
      (hts.trans Metric.ball_subset_closedBall)⟩

/-- The explicit packet velocity of the zero envelope vanishes. -/
theorem vDiff_ring_s_cyl_4_aux_vK_zero (rg : RingGeom) (xc : R2) (N : ℝ) (φl : R2 → ℝ)
    (ϑ : ℝ) (K : ℕ) :
    vKRing rg xc N φl ϑ (fun _ ↦ (0 : ℝ)) K = fun _ ↦ 0 := by
  have hA : ∀ k, aRing rg xc N φl (fun _ ↦ (0 : ℝ)) k = fun _ ↦ 0 := by
    intro k
    induction k with
    | zero => funext x; simp [aRing]
    | succ k ih =>
      funext x
      simp only [aRing, ih]
      have hpd : ∀ i : Fin 2, Layer.pdC i (fun _ : R2 ↦ (0 : ℂ)) = fun _ ↦ 0 := by
        intro i; funext y; simp [Layer.pdC]
      have hT : TLop rg xc N φl (fun _ : R2 ↦ (0 : ℂ)) x = 0 := by
        simp [TLop, Layer.parT, Layer.lapC, hpd]
      rw [hT]; simp
  have hAK : ARing rg xc N φl (fun _ ↦ (0 : ℝ)) K = fun _ ↦ 0 := by
    funext x; simp [ARing, hA]
  have hψ : PsiK_ring rg xc N φl ϑ (fun _ ↦ (0 : ℝ)) K = fun _ ↦ 0 := by
    funext x; simp [PsiK_ring, hAK]
  funext x
  have hpd : ∀ i : Fin 2, pd i (fun _ : R2 ↦ (0 : ℝ)) x = 0 := by intro i; simp [pd]
  simp [vKRing, hψ, perpGrad, hpd]

/-- The explicit packet velocity is smooth on the half-plane `r > 0` of offsets. -/
private theorem vDiff_ring_s_cyl_4_aux_vK_smoothOn (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    (ϑ : ℝ) (K : ℕ) :
    ContDiffOn ℝ ∞ (vKRing rg xc N (Layer.phiL l X) ϑ g K) (halfPlaneN rg xc) := by
  have hX := contDiff_of_phaseHypRing X M γ CX ℓ' h.hx
  have hφ : ContDiff ℝ ∞ (Layer.phiL l X) := by unfold Layer.phiL; exact contDiff_const.mul hX
  have hA : ∀ k, ContDiff ℝ ∞ (aRing rg xc N (Layer.phiL l X) g k) := fun k ↦ by
    obtain ⟨h1, h2, -, -⟩ := contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp k
    exact Layer.contDiff_of_re_im h1 h2
  have hAK : ContDiff ℝ ∞ (ARing rg xc N (Layer.phiL l X) g K) := by
    change ContDiff ℝ ∞ (fun x ↦ ∑ k ∈ Finset.range (K + 1), aRing rg xc N (Layer.phiL l X) g k x)
    exact ContDiff.sum fun k _ ↦ hA k
  have hE : ContDiff ℝ ∞ (fun x : R2 ↦
      Complex.exp (Complex.I * ((N * Layer.phiL l X x + ϑ : ℝ) : ℂ))) := by
    refine Complex.contDiff_exp.comp (contDiff_const.mul ?_)
    exact Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul hφ).add contDiff_const)
  have hΨ : ContDiff ℝ ∞ (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K) := by
    unfold PsiK_ring
    exact Complex.reCLM.contDiff.comp (hAK.mul hE)
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (pd 0 (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K)) :=
    contDiff_top_iteratedPartialDeriv hΨ [0]
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (pd 1 (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K)) :=
    contDiff_top_iteratedPartialDeriv hΨ [1]
  have hperp : ContDiff ℝ ∞ (perpGrad (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K)) := by
    unfold perpGrad
    exact ((hp1.of_le (by exact_mod_cast le_top)).neg.smul contDiff_const).add
      ((hp0.of_le (by exact_mod_cast le_top)).smul contDiff_const)
  have hrad : ContDiff ℝ ∞ (fun x : R2 ↦ rg.radN xc x) := by
    unfold RingGeom.radN RingGeom.rad Ring3D.rr; fun_prop
  have hinv : ContDiffOn ℝ ∞ (fun x : R2 ↦ (rg.radN xc x)⁻¹) (halfPlaneN rg xc) :=
    hrad.contDiffOn.inv fun x hx ↦ (ne_of_gt hx)
  unfold vKRing
  exact (hinv.smul hperp.contDiffOn).neg

/-- The velocity of a presentation differs from the sum of its explicit packet velocities by a small
field: in the ring velocity norm of order `m` the difference is at most
`4 (L + 1) C (γ + CX) ^ e G0 (2 N (L + 1)) ^ m (λ / N) ^ (M + 1)`. -/
theorem vDiff_ring (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts rg.r₀ Kop) (m imax : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ, ∀ (xc : R2), rg.NodeOK xc → ∀ (M : ℕ), m + 2 * M + 2 ≤ imax →
    ∀ (X : ℝ → R2 → ℝ) (t : ℝ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg (X t) M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (Q : Layer.Pres2) (G0 lam : ℝ), 0 ≤ G0 → 0 ≤ lam →
      (∀ q : Fin 2, Q.om.g 0 q t = fun _ ↦ 0) →
      (∀ l, 1 ≤ l → l ≤ Q.om.L → ∀ q : Fin 2, EnvHypRing rg (Q.om.g l q t) ℓ' G0 lam (N * l) imax) →
      ContDiff ℝ ∞ (Layer.Pres2.realOm X N Q t) ∧ HasCompactSupport (Layer.Pres2.realOm X N Q t) ∧
      tsupport (Layer.Pres2.realOm X N Q t) ⊆ Metric.ball (0 : R2) ℓ' ∧
      Ring3D.AdmSrc rg.r₀ (fun y ↦ Layer.Pres2.realOm X N Q t (y - xc)) ∧
      ContDiffOn ℝ ∞ (fun x ↦ KN Kop xc (Layer.Pres2.realOm X N Q t) x
          - ∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
              vKRing rg xc N (fun y ↦ l * X t y) (Analysis.slotPhase q) (Q.om.g l q t) M x)
        (halfPlaneN rg xc) ∧
      velCnormRing rg xc m (fun x ↦ KN Kop xc (Layer.Pres2.realOm X N Q t) x
          - ∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
              vKRing rg xc N (fun y ↦ l * X t y) (Analysis.slotPhase q) (Q.om.g l q t) M x) ≤
        ENNReal.ofReal (4 * ((Q.om.L : ℝ) + 1) *
          (C * (γ + CX) ^ e * (G0 * (2 * N * ((Q.om.L : ℝ) + 1)) ^ m * (lam / N) ^ (M + 1)))) := by
  obtain ⟨C, hC0, e, hsize⟩ := exists_cnormVOn_KN_packet_sub_vK_ring_le rg Kop hK imax
  refine ⟨C, hC0, e, ?_⟩
  intro xc hxc M hMi X t γ CX ℓ' hPh N hN Q G0 lam hG0 hlam hzero hEnv
  have hγ : 0 ≤ γ + CX := by linarith [hPh.one_le_γ, hPh.CX_pos]
  have hN0 : 0 < N := by linarith
  have hpk : ∀ l, 1 ≤ l → l ≤ Q.om.L → ∀ q : Fin 2,
      ContDiff ℝ ∞ (Layer.packet N l (X t) (Analysis.slotPhase q) (Q.om.g l q t)) ∧
      tsupport (Layer.packet N l (X t) (Analysis.slotPhase q) (Q.om.g l q t)) ⊆
        Metric.ball (0 : R2) ℓ' ∧
      HasCompactSupport (Layer.packet N l (X t) (Analysis.slotPhase q) (Q.om.g l q t)) ∧
      Ring3D.AdmSrc rg.r₀ (fun y ↦
        Layer.packet N l (X t) (Analysis.slotPhase q) (Q.om.g l q t) (y - xc)) := by
    intro l hl1 hlL q
    exact vDiff_ring_s_cyl_4_aux_packet rg xc hxc (X t) M γ CX ℓ' hPh N l _
        (hEnv l hl1 hlL q).smooth
      (hEnv l hl1 hlL q).supp _
  have hpk0 : ∀ q : Fin 2, Layer.packet N 0 (X t) (Analysis.slotPhase q) (Q.om.g 0 q t) =
      fun _ ↦ 0 := by
    intro q; funext x; simp [Layer.packet, hzero q]
  obtain ⟨F, hF⟩ : ∃ F : ℕ → R2 → ℝ, F = fun l x ↦ if l ≤ Q.om.L then
      (Layer.packet N l (X t) (Analysis.slotPhase 0) (Q.om.g l 0 t) x +
        Layer.packet N l (X t) (Analysis.slotPhase 1) (Q.om.g l 1 t) x) else 0 := ⟨_, rfl⟩
  have hF0 : F 0 = fun _ ↦ 0 := by grind
  have hFin : ∀ l, 1 ≤ l → l ≤ Q.om.L → F l = fun x ↦
      Layer.packet N l (X t) (Analysis.slotPhase 0) (Q.om.g l 0 t) x +
        Layer.packet N l (X t) (Analysis.slotPhase 1) (Q.om.g l 1 t) x := by
    grind
  have hF_adm : ∀ l, Ring3D.AdmSrc rg.r₀ (fun y ↦ F l (y - xc)) := by
    intro l
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hF0]; exact admSrc_const_zero rg.r₀
    · by_cases hlL : l ≤ Q.om.L
      · rw [hFin l hpos hlL]
        exact admSrc_add _ _ _ (hpk l hpos hlL 0).2.2.2
            (hpk l hpos hlL 1).2.2.2
      · have : F l = fun _ ↦ 0 := by funext x; rw [hF]; simp [hlL]
        rw [this]; exact admSrc_const_zero rg.r₀
  have hF_reg : ∀ l, ContDiff ℝ ∞ (F l) ∧ tsupport (F l) ⊆ Metric.ball (0 : R2) ℓ' := by
    intro l
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hF0]; exact ⟨contDiff_const, by intro x hx; simp at hx⟩
    · by_cases hlL : l ≤ Q.om.L
      · rw [hFin l hpos hlL]
        exact ⟨(hpk l hpos hlL 0).1.add (hpk l hpos hlL 1).1,
          (tsupport_add _ _).trans (Set.union_subset (hpk l hpos hlL 0).2.1 (hpk l hpos hlL 1).2.1)⟩
      · have : F l = fun _ ↦ 0 := by funext x; rw [hF]; simp [hlL]
        rw [this]; exact ⟨contDiff_const, by intro x hx; simp at hx⟩
  have hreal : Layer.Pres2.realOm X N Q t = fun x ↦ ∑ l ∈ Finset.range (Q.om.L + 1), F l x := by
    funext x
    unfold Layer.Pres2.realOm
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlL : l ≤ Q.om.L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [hF]
    simp only [hlL, ite_true, Fin.sum_univ_two, Layer.packet, Layer.phaseΦ, Layer.phiL,
        Layer.Pres2.phase, Analysis.slotPhase]
    ring_nf
  obtain ⟨hadm_sum, hKsum⟩ := vDiff_ring_s_cyl_4_aux_p9_KN_sum hK xc F hF_adm (Q.om.L + 1)
  have hreal_sm : ContDiff ℝ ∞ (Layer.Pres2.realOm X N Q t) := by
    rw [hreal]; exact ContDiff.sum fun l _ ↦ (hF_reg l).1
  have hreal_ts : tsupport (Layer.Pres2.realOm X N Q t) ⊆ Metric.ball (0 : R2) ℓ' := by
    rw [hreal]; exact Layer.tsupport_finset_sum_subset _ _ _ (fun l _ ↦ (hF_reg l).2)
  have hreal_c : HasCompactSupport (Layer.Pres2.realOm X N Q t) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ℓ') (isClosed_tsupport _)
      (hreal_ts.trans Metric.ball_subset_closedBall)
  have hreal_adm : Ring3D.AdmSrc rg.r₀ (fun y ↦ Layer.Pres2.realOm X N Q t (y - xc)) := by grind
  obtain ⟨V, hV⟩ : ∃ V : ℕ → R2 → R2, V = fun l x ↦ if l ≤ Q.om.L then
      (KN Kop xc (F l) x - ∑ q : Fin 2,
          vKRing rg xc N (fun y ↦ l * X t y) (Analysis.slotPhase q) (Q.om.g l q t) M x)
      else 0 := ⟨_, rfl⟩
  have hKN0 : KN Kop xc (fun _ : R2 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    have h := (vDiff_ring_s_cyl_4_aux_p9_KN_sum hK xc F hF_adm 0).2
    simpa using h
  have hV0 : V 0 = fun _ ↦ 0 := by
    funext x; rw [hV]
    have hvk : ∀ (φl : R2 → ℝ) (q : Fin 2),
        vKRing rg xc N φl (Analysis.slotPhase q) (Q.om.g 0 q t) M =
        fun _ ↦ 0 := by
      intro φl q; rw [hzero q]; exact vDiff_ring_s_cyl_4_aux_vK_zero rg xc N _ _ M
    simp [hF0, hKN0, hvk]
  have hD : (fun x ↦ KN Kop xc (Layer.Pres2.realOm X N Q t) x
        - ∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
            vKRing rg xc N (fun y ↦ l * X t y) (Analysis.slotPhase q) (Q.om.g l q t) M x) =
      fun x ↦ ∑ l ∈ Finset.range (Q.om.L + 1), V l x := by
    funext x
    rw [hreal, hKsum]
    simp only
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlL : l ≤ Q.om.L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [hV]; simp only [hlL, ite_true]
  have hvKs : ∀ l, 1 ≤ l → l ≤ Q.om.L → ∀ q : Fin 2,
      ContDiffOn ℝ ∞ (vKRing rg xc N (fun y ↦ l * X t y) (Analysis.slotPhase q) (Q.om.g l q t) M)
        (halfPlaneN rg xc) := by
    intro l hl1 hlL q
    exact vDiff_ring_s_cyl_4_aux_vK_smoothOn rg xc hxc (X t) M γ CX ℓ' hPh N hN l hl1 _
        (hEnv l hl1 hlL q).smooth
      (hEnv l hl1 hlL q).supp _ M
  have hW_sm : ∀ l, 1 ≤ l → l ≤ Q.om.L → ∀ q : Fin 2, ContDiffOn ℝ ∞
      (fun x ↦ KN Kop xc (Layer.packet N l (X t) (Analysis.slotPhase q) (Q.om.g l q t)) x
        - vKRing rg xc N (fun y ↦ l * X t y) (Analysis.slotPhase q) (Q.om.g l q t) M x)
          (halfPlaneN rg xc) := by
    intro l hl1 hlL q
    exact (vDiff_ring_s_cyl_4_aux_p9_KN_smooth hK xc _ (hpk l hl1 hlL q).2.2.2).sub
        (hvKs l hl1 hlL q)
  have hVsplit : ∀ l, 1 ≤ l → l ≤ Q.om.L → V l = fun x ↦
      (KN Kop xc (Layer.packet N l (X t) (Analysis.slotPhase 0) (Q.om.g l 0 t)) x
          - vKRing rg xc N (fun y ↦ l * X t y) (Analysis.slotPhase 0) (Q.om.g l 0 t) M x) +
      (KN Kop xc (Layer.packet N l (X t) (Analysis.slotPhase 1) (Q.om.g l 1 t)) x
          - vKRing rg xc N (fun y ↦ l * X t y) (Analysis.slotPhase 1) (Q.om.g l 1 t) M x) := by
    intro l hl1 hlL
    have hadd := vDiff_ring_s_cyl_4_aux_p9_KN_add hK xc _ _ (hpk l hl1 hlL 0).2.2.2
        (hpk l hl1 hlL 1).2.2.2
    funext x
    rw [hV]
    simp only [hlL, ite_true, hFin l hl1 hlL, hadd, Fin.sum_univ_two]
    abel
  have hV_sm : ∀ l, ContDiffOn ℝ ∞ (V l) (halfPlaneN rg xc) := by
    intro l
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hV0]; exact contDiffOn_const
    · by_cases hlL : l ≤ Q.om.L
      · rw [hVsplit l hpos hlL]; exact (hW_sm l hpos hlL 0).add (hW_sm l hpos hlL 1)
      · have : V l = fun _ ↦ 0 := by funext x; rw [hV]; simp [hlL]
        rw [this]; exact contDiffOn_const
  obtain ⟨hDsm, hVsum⟩ := vDiff_ring_s_cyl_4_aux_p9_vel_sum rg xc m V hV_sm Q.om.L
  refine ⟨hreal_sm, hreal_c, hreal_ts, hreal_adm, by rw [hD]; exact hDsm, ?_⟩
  set Bmax :=
    C * (γ + CX) ^ e * (G0 * (2 * N * ((Q.om.L : ℝ) + 1)) ^ m * (lam / N) ^ (M + 1)) with hBmax
  have hBmax0 : 0 ≤ Bmax := by positivity
  have hVl : ∀ l ≤ Q.om.L, velCnormRing rg xc m (V l) ≤ ENNReal.ofReal (2 * Bmax) := by
    intro l hlL
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hV0]
      have : velCnormRing rg xc m (fun _ : R2 ↦ (0 : R2)) = 0 := by
        unfold velCnormRing cnormVOn
        have h00 : (fun _ : R2 ↦ (0 : R2) 0) = fun _ ↦ 0 := by funext _; rfl
        have h01 : (fun _ : R2 ↦ (0 : R2) 1) = fun _ ↦ 0 := by funext _; rfl
        rw [h00, h01]
        simp [Analysis.cnormOn, Analysis.iterPartial_zero]
      rw [this]; exact bot_le
    · have hW : ∀ q : Fin 2, velCnormRing rg xc m (fun x ↦
          KN Kop xc (Layer.packet N l (X t) (Analysis.slotPhase q) (Q.om.g l q t)) x
          - vKRing rg xc N (fun y ↦ l * X t y) (Analysis.slotPhase q) (Q.om.g l q t) M x) ≤
            ENNReal.ofReal Bmax := by
        intro q
        have hs := hsize xc hxc (X t) M γ CX ℓ' hPh N hN l hpos (Q.om.g l q t) G0 lam
            (hEnv l hpos hlL q)
          m M (Analysis.slotPhase q) hMi
        have hBl : C * (γ + CX) ^ e * (G0 * (2 * N * l) ^ m * (lam / (N * l)) ^ (M + 1)) ≤
            Bmax := by
          have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hpos
          have hlL' : (l : ℝ) ≤ (Q.om.L : ℝ) + 1 := by
            have : (l : ℝ) ≤ Q.om.L := by exact_mod_cast hlL
            linarith
          have h1 : (2 * N * l) ^ m ≤ (2 * N * ((Q.om.L : ℝ) + 1)) ^ m :=
            pow_le_pow_left₀ (by positivity) (by nlinarith) m
          have h2 : lam / (N * l) ≤ lam / N := by
            apply div_le_div_of_nonneg_left hlam hN0; nlinarith
          have h3 : (lam / (N * l)) ^ (M + 1) ≤ (lam / N) ^ (M + 1) :=
            pow_le_pow_left₀ (by positivity) h2 (M + 1)
          rw [hBmax]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hG0) h3 (by positivity) (by positivity)
        exact hs.trans (ENNReal.ofReal_le_ofReal hBl)
      rw [hVsplit l hpos hlL]
      calc _ ≤ _ := vDiff_ring_s_cyl_4_aux_p9_vel_add rg xc m _ _ (hW_sm l hpos hlL 0)
            (hW_sm l hpos hlL 1)
        _ ≤ ENNReal.ofReal Bmax + ENNReal.ofReal Bmax := add_le_add (hW 0) (hW 1)
        _ = ENNReal.ofReal (2 * Bmax) := by cas
  calc velCnormRing rg xc m (fun x ↦ KN Kop xc (Layer.Pres2.realOm X N Q t) x
          - ∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
              vKRing rg xc N (fun y ↦ l * X t y) (Analysis.slotPhase q) (Q.om.g l q t) M x)
      = velCnormRing rg xc m (fun x ↦ ∑ l ∈ Finset.range (Q.om.L + 1), V l x) := by rw [hD]
    _ ≤ ∑ l ∈ Finset.range (Q.om.L + 1), velCnormRing rg xc m (V l) := hVsum
    _ ≤ ∑ l ∈ Finset.range (Q.om.L + 1), ENNReal.ofReal (2 * Bmax) :=
        Finset.sum_le_sum fun l hl ↦ hVl l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    _ = ENNReal.ofReal (2 * ((Q.om.L : ℝ) + 1) * Bmax) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [hBmax]; nlinarith [hBmax0])

end EulerBlowup.Ring.Layer
