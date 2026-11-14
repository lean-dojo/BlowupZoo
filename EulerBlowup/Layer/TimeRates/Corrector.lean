/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.ParamLinearOp
import EulerBlowup.Layer.TimeRates.Fields.Velocity
import EulerBlowup.Layer.TimeRates.NonlocalShear.Corrector
import Mathlib.Analysis.Complex.ExponentialBounds

public import EulerBlowup.Layer.TimeRates.Corrector.TimeRows

/-!
# Time rates of the corrector residual

The corrector residual has time rates (`time_rates_force_corr_ring`): past a threshold in `N`, the
time derivatives of the swirl and vorticity corrector residuals have `C^m` rows
(`time_rates_force_corr_ring_s_rd_1_aux_gam`, `time_rates_force_corr_ring_s_pot_8_aux_om`). Its
smoothness in time is in `EulerBlowup.Layer.TimeRates.Corrector.Smoothness` and the rules
for time rows in `EulerBlowup.Layer.TimeRates.Corrector.TimeRows`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer
variable {g : RingGeom}

/-- The kernel factor is bounded uniformly over derivative orders with `j ≤ m` and
`j + a ≤ 2m`; the dependence on `P` is at most `P ^ (2m)`. -/
private theorem kernel_factor_sq_le (m j a : ℕ) (P : ℝ) (hP : 1 ≤ P)
    (hj : j ≤ m) (ha : j + a ≤ 2 * m) :
    ((1 + 2 ^ (j + a + 2) * P) ^ j) ^ 2 ≤
      ((1 + 2 ^ (2 * m + 2)) ^ m) ^ 2 * P ^ (2 * m) := by
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hbase : (1 : ℝ) + 2 ^ (j + a + 2) * P ≤ (1 + 2 ^ (2 * m + 2)) * P := by
    have hpow : (2 : ℝ) ^ (j + a + 2) ≤ 2 ^ (2 * m + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc (1 : ℝ) + 2 ^ (j + a + 2) * P ≤ P + 2 ^ (2 * m + 2) * P :=
          add_le_add hP (mul_le_mul_of_nonneg_right hpow hP0)
      _ = (1 + 2 ^ (2 * m + 2)) * P := by ring
  have hlarge : (1 : ℝ) ≤ (1 + 2 ^ (2 * m + 2)) * P :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) hP
  have hpow : ((1 : ℝ) + 2 ^ (j + a + 2) * P) ^ j ≤
      ((1 + 2 ^ (2 * m + 2)) * P) ^ m :=
    (pow_le_pow_left₀ (by positivity) hbase j).trans (pow_le_pow_right₀ hlarge hj)
  calc (((1 : ℝ) + 2 ^ (j + a + 2) * P) ^ j) ^ 2 ≤
        (((1 + 2 ^ (2 * m + 2)) * P) ^ m) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hpow 2
    _ = ((1 + 2 ^ (2 * m + 2)) ^ m) ^ 2 * P ^ (2 * m) := by cas

/-- A gauge bound controls both the nodal frequency factor and the background strain. -/
private theorem gauge_frequency_bounds {κ Nprev Cg U : ℝ} {p : Layer.LayerParams}
    {B : Layer.Background} {K : Layer.S4Const} (hG : Layer.GaugeHyp κ p B K Nprev Cg)
    (hU : p.gauge Cg ≤ U) : B.nu κ p.N ≤ U * p.N ∧ B.sigma κ ≤ U := by
  have hgauge1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  obtain ⟨hκ, hκle, -⟩ := hG.kappa
  obtain ⟨hA1, hAle⟩ := hG.Aflat
  constructor
  · unfold Layer.Background.nu
    have h1 : Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg) :=
      Real.sqrt_le_sqrt ((div_le_self hκ.le hA1).trans hκle)
    have h2 : Real.sqrt (p.gauge Cg) ≤ p.gauge Cg :=
      calc Real.sqrt (p.gauge Cg) ≤ Real.sqrt (p.gauge Cg ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith only [hgauge1])
        _ = p.gauge Cg := Real.sqrt_sq (zero_le_one.trans hgauge1)
    calc p.N * Real.sqrt (κ / B.Aflat) ≤ p.N * U :=
          mul_le_mul_of_nonneg_left ((h1.trans h2).trans hU) p.N_pos.le
      _ = U * p.N := mul_comm _ _
  · unfold Layer.Background.sigma
    calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [hκle, hAle, hκ, hA1, hgauge1])
      _ = p.gauge Cg := Real.sqrt_sq (zero_le_one.trans hgauge1)
      _ ≤ U := hU

/-- A real-power envelope controls integer powers whose exponents stay within its range. -/
private theorem pow_le_of_rpow_envelope {P b c e U : ℝ} {n : ℕ}
    (hP0 : 0 ≤ P) (hb0 : 0 ≤ b) (hP : P ≤ b ^ |c|)
    (hU : ∀ a : ℝ, |a| ≤ e → b ^ a ≤ U) (hn : (n : ℝ) * |c| ≤ e) :
    P ^ n ≤ U := by
  calc P ^ n ≤ (b ^ |c|) ^ n := pow_le_pow_left₀ hP0 hP n
    _ = b ^ ((n : ℝ) * |c|) := by rw [← Real.rpow_mul_natCast hb0, mul_comm]
    _ ≤ U := hU _ (by rw [abs_of_nonneg (by positivity)]; exact hn)

/-- The parked amplitude is at most one, and the grown seed stays nonnegative and below 64. -/
private theorem growth_seed_bounds {p : Layer.LayerParams} {A : ℝ} (hN : 1 ≤ p.N)
    (hA : 0 ≤ A ∧ A * p.thetaSeed ≤ 32 * p.thetaPark) :
    p.thetaPark ≤ 1 ∧ 0 ≤ p.thetaPark ∧ 0 ≤ A * p.thetaSeed ∧ A * p.thetaSeed ≤ 64 := by
  have hp : p.thetaPark ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith only [p.β_le])
  refine ⟨hp, p.thetaPark_pos.le, mul_nonneg hA.1 p.thetaSeed_pos.le, ?_⟩
  exact hA.2.trans (by linarith only [hp])

/-- An amplitude factor below `U²` and strain below `U` enlarge the time scale by at most `U⁴`. -/
private theorem strain_envelope_le {L b σ U : ℝ} (hL : 0 ≤ L) (hσ : 0 ≤ σ)
    (hb : b ≤ U * U) (hσU : σ ≤ U) (hU : 2 ≤ U) :
    L + b * L * σ ≤ L * U ^ 4 := by
  have hU1 : 1 ≤ U := by linarith only [hU]
  have hU0 : 0 ≤ U := zero_le_one.trans hU1
  calc L + b * L * σ = L * (1 + b * σ) := by ring
    _ ≤ L * (U + U * U * U) := by
      refine mul_le_mul_of_nonneg_left ?_ hL
      have := mul_le_mul hb hσU hσ (mul_nonneg hU0 hU0)
      linarith only [this, hU1]
    _ ≤ L * U ^ 4 := by
      refine mul_le_mul_of_nonneg_left ?_ hL
      have h3 : U ≤ U ^ 3 := by
        simpa only [pow_one] using pow_le_pow_right₀ hU1 (by norm_num : 1 ≤ 3)
      calc U + U * U * U ≤ U ^ 3 + U ^ 3 := by nlinarith only [h3]
        _ = 2 * U ^ 3 := by ring
        _ ≤ U * U ^ 3 := mul_le_mul_of_nonneg_right hU (pow_nonneg hU0 _)
        _ = U ^ 4 := by ring

/-- Coefficient and time-scale upper bounds give a uniform geometric row estimate. -/
private theorem coefficient_row_bound {C D A Λ Q R : ℝ} (a : ℕ)
    (hCD : C ≤ D) (hD : 0 ≤ D) (hA : 0 ≤ A) (hAΛ : A ≤ Λ)
    (hQ : 0 ≤ Q) (hR : 0 ≤ R) :
    C * A ^ a * Q * R ≤ D * Q * R * Λ ^ a := by
  calc C * A ^ a * Q * R = (C * A ^ a) * (Q * R) := by ring
    _ ≤ (D * Λ ^ a) * (Q * R) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hCD (pow_le_pow_left₀ hA hAΛ a) (pow_nonneg hA _) hD)
        (mul_nonneg hQ hR)
    _ = D * Q * R * Λ ^ a := by ring

set_option maxHeartbeats 800000 in
-- Mixed time/spatial row bounds require repeated positivity and polynomial comparisons.
/-- Time rows of the swirl corrector residual: its `j'`-th time derivative has `C^{m0 - j'}` norm at
most `L ^ (j' + 1) N ^ (-1/4) / 4`. -/
private theorem time_rates_force_corr_ring_s_rd_1_aux_gam (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm (p.m0 - j') (fun x ↦
          iteratedDerivWithin j' (fun s ↦ corrResGam Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) / 4) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  set m : ℕ := Nat.floor (1 / (8 * β)) - 10 with hmdef
  set Kexp : ℕ := 2 * m + 12 with hKexp
  obtain ⟨Cc, hCc0, Nc, hc⟩ := corrCoeff_timeRows_ring_s_asm_5_aux_main g Pr β Cg hCg Kexp
  obtain ⟨NΓ, Cf, hCf0, hΓ⟩ := timeRows_layerSums_ring g Pr β Cg hCg
  obtain ⟨Cx, Cb, hCxb, hCbmono, Nk, hkin⟩ := timeRows_kin_ring g β Cg hCg
  obtain ⟨ψ, hψs, hψc, hψ1, hψS, hball2⟩ := time_rates_force_corr_ring_s_pot_8_aux_cutoff g
  have hKall : ∀ mn : ℕ × ℕ, ∃ CK : ℝ, 0 ≤ CK ∧ _ :=
    fun mn ↦ time_rates_force_corr_ring_s_rd_1_aux_Krows g Kop hK mn.1 mn.2
  choose CKf hCKf0 hCKf using hKall
  have hχs := hχ.smooth
  have hχsupp : tsupport χ₀ ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2) :=
    hχ.supp.trans Metric.ball_subset_closedBall
  have hχc : HasCompactSupport χ₀ :=
    (isCompact_closedBall (0 : R2) (g.R₀ / 2)).of_isClosed_subset (isClosed_tsupport _) hχsupp
  set Aχ : ℝ := Analysis.cn (2 * m) χ₀ with hAχ
  have hAχ0 : 0 ≤ Aχ := Analysis.cn_nonneg _ _
  set Cψ : ℝ := Analysis.cn m ψ with hCψdef
  have hCψ0 : 0 ≤ Cψ := Analysis.cn_nonneg _ _
  set CKmax : ℝ := ∑ mn ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), CKf mn with hCKmax
  have hCKmax0 : 0 ≤ CKmax := Finset.sum_nonneg fun mn _ ↦ hCKf0 mn
  have hCKle : ∀ a ≤ m, ∀ b ≤ m, CKf (a, b) ≤ CKmax := fun a ha b hb ↦
    Finset.single_le_sum (f := CKf) (fun mn _ ↦ hCKf0 mn)
      (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)
  set CcMax : ℝ := ∑ a ∈ Finset.range (m + 2), Cc a with hCcMax
  have hCcMax0 : 0 ≤ CcMax := Finset.sum_nonneg fun a _ ↦ hCc0 a
  have hCcle : ∀ a ≤ m + 1, Cc a ≤ CcMax := fun a ha ↦
    Finset.single_le_sum (f := Cc) (fun a _ ↦ hCc0 a) (Finset.mem_range.2 (by omega))
  set CfMax : ℝ := ∑ a ∈ Finset.range (2 * m + 3), Cf a with hCfMax
  have hCfMax0 : 0 ≤ CfMax := Finset.sum_nonneg fun a _ ↦ hCf0 a
  have hCfle : ∀ a ≤ 2 * m + 2, Cf a ≤ CfMax := fun a ha ↦
    Finset.single_le_sum (f := Cf) (fun a _ ↦ hCf0 a) (Finset.mem_range.2 (by omega))
  set Λ0 : ℝ := 2 ^ (4 * m + 8) + Aχ + Cψ + CKmax + CcMax + CfMax + Cb m +
      ((1 + 2 ^ (2 * m + 2)) ^ m) ^ 2 + 8 with hΛ0
  set emax : ℝ := |Cg| * (4 * m + 8) + CfMax + Cb m + 1 with hemax
  have hCb1 : 1 ≤ Cb m := (hCxb m).2
  have hΛ2 : 2 ≤ Λ0 := by
    have : (0 : ℝ) ≤ 2 ^ (4 * m + 8) := by positivity
    have : (0 : ℝ) ≤ ((1 + 2 ^ (2 * m + 2)) ^ m) ^ 2 := by positivity
    linarith
  have hemax0 : 0 ≤ emax := by
    have : (0 : ℝ) ≤ |Cg| * (4 * m + 8) := by positivity
    linarith
  obtain ⟨NA, hNA⟩ := Layer.polylog_absorb (Λ0 ^ (4 * m + 40)) ((4 * m + 40) * emax) 5 (by norm_num)
  clear_value Aχ Cψ CKmax CcMax CfMax Λ0 emax
  refine ⟨max (max (max Nc NΓ) Nk) (max NA 1), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hGl hA j L hB hNL j' hj'j hj'm t ht
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨hNc, hNΓ⟩, hNk⟩, hNA', -⟩ := hpN
  have hG := hH.gauge
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hm : p.m0 = m := by rw [hmdef, Layer.LayerParams.m0, hpβ]
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := by linarith
  have hPL : K.P ≤ L := hB.planar.P_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := by linarith
  set U : ℝ := Λ0 * Real.log p.N ^ emax with hU
  have hLe1 : 1 ≤ Real.log p.N ^ emax := Real.one_le_rpow hlog hemax0
  have hU2 : 2 ≤ U := by rw [hU]; nlinarith only [hΛ2, hLe1]
  have hU1 : 1 ≤ U := by linarith only [hU2]
  have hU0 : 0 ≤ U := by linarith only [hU2]
  have hΛU : Λ0 ≤ U := by rw [hU]; nlinarith only [hΛ2, hLe1]
  have hLU : ∀ a : ℝ, |a| ≤ emax → Real.log p.N ^ a ≤ U := fun a ha ↦ by
    rw [hU]
    exact (Real.rpow_le_rpow_of_exponent_le hlog ((le_abs_self a).trans ha)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hlog0 _) (by linarith only [hΛ2]))
  have hUE : U ^ (4 * m + 40) ≤ p.N ^ 5 := by
    have h := hNA p.N hNA'
    have h1 : U ^ (4 * m + 40) = Λ0 ^ (4 * m + 40) * Real.log p.N ^ ((4 * m + 40 : ℕ) * emax) := by
      rw [hU, mul_pow, ← Real.rpow_natCast (Real.log p.N ^ emax), ← Real.rpow_mul hlog0];
          push_cast; ring_nf
    rw [h1]
    have h2 : p.N ^ (5 : ℝ) = p.N ^ 5 := by exact_mod_cast Real.rpow_natCast p.N 5
    rw [← h2]; push_cast at h ⊢; exact h
  clear_value U
  have hUp : ∀ k : ℕ, 0 ≤ U ^ k := fun k ↦ pow_nonneg hU0 k
  have hUmono : ∀ a b : ℕ, a ≤ b → U ^ a ≤ U ^ b := fun a b h ↦ pow_le_pow_right₀ hU1 h
  have hgaugeL : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
    unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  have habsCg : |(|Cg|)| ≤ emax := by
    rw [abs_abs, hemax]
    have h1 : |Cg| ≤ |Cg| * (4 * m + 8) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    linarith only [h1, hCfMax0, hCb1]
  have hgaugeU : p.gauge Cg ≤ U := hgaugeL.trans (hLU _ habsCg)
  have hPpow : ∀ n : ℕ, n ≤ 4 * m + 8 → K.P ^ n ≤ U := by
    intro n hn
    apply pow_le_of_rpow_envelope hP0 hlog0 (hG.P.trans hgaugeL) hLU
    rw [hemax]
    have : (n : ℝ) * |Cg| ≤ |Cg| * (4 * m + 8) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (abs_nonneg _)
    linarith only [this, hCfMax0, hCb1]
  have h2m8 : (0 : ℝ) ≤ 2 ^ (4 * m + 8) := by positivity
  have hsq0 : (0 : ℝ) ≤ ((1 + 2 ^ (2 * m + 2)) ^ m) ^ 2 := by positivity
  have hCgm0 : (0 : ℝ) ≤ |Cg| * (4 * m + 8) := by positivity
  have hΛU' := hΛU
  rw [hΛ0] at hΛU'
  have hΛall : 2 ^ (4 * m + 8) + Aχ + Cψ + CKmax + CcMax + CfMax + Cb m +
      ((1 + 2 ^ (2 * m + 2) : ℝ) ^ m) ^ 2 + 8 ≤ U := hΛU'
  have hAχU : Aχ ≤ U := by
    linarith only [hΛall, h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCcMax0, hCfMax0, hCb1]
  have hCψU : Cψ ≤ U := by
    linarith only [hΛall, h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCcMax0, hCfMax0, hCb1]
  have hCKU : CKmax ≤ U := by
    linarith only [hΛall, h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCcMax0, hCfMax0, hCb1]
  have hCcU : CcMax ≤ U := by
    linarith only [hΛall, h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCcMax0, hCfMax0, hCb1]
  have h2U : (2 : ℝ) ^ (4 * m + 8) ≤ U := by
    linarith only [hΛall, h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCcMax0, hCfMax0, hCb1]
  have hsqU : ((1 + 2 ^ (2 * m + 2) : ℝ) ^ m) ^ 2 ≤ U := by
    linarith only [hΛall, h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCcMax0, hCfMax0, hCb1]
  have hCfU : CfMax * Real.log p.N ^ CfMax ≤ U * U := by
    have h1 : CfMax ≤ U := by
      linarith only [hΛall, h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCcMax0, hCfMax0, hCb1]
    have h2 : Real.log p.N ^ CfMax ≤ U :=
      hLU _ (by rw [abs_of_nonneg hCfMax0, hemax]; linarith only [hCgm0, hCb1])
    exact mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hU0
  have hCbU : Cb m * Real.log p.N ^ Cb m ≤ U * U := by
    have h1 : Cb m ≤ U := by
      linarith only [hΛall, h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCcMax0, hCfMax0, hCb1]
    have h2 : Real.log p.N ^ Cb m ≤ U :=
      hLU _ (by rw [abs_of_nonneg (by linarith only [hCb1]), hemax]; linarith only [hCgm0, hCfMax0])
    exact mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hU0
  have hnu : 0 ≤ B.nu κ p.N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  obtain ⟨hνU, hσU⟩ := gauge_frequency_bounds hG hgaugeU
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  obtain ⟨hθp1, hθp0, hGT0, hGT2⟩ := growth_seed_bounds hN1 (hA t ht)
  have hB' : BgTimeDataRing κ p B K j' L := bgTimeDataRing_mono hB hj'j
  obtain ⟨-, -, hbrow⟩ := hkin p hpβ hNk R K Nprev hH hA j' L hB'
  set bbar : ℝ := Cb j' * Real.log p.N ^ Cb j' * L with hbbar
  have hCbj1 : 1 ≤ Cb j' := (hCxb j').2
  have hbbar0 : 0 ≤ bbar := by rw [hbbar]; have := Real.rpow_nonneg hlog0 (Cb j'); positivity
  have hbrow' : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    refine (hbrow a ha s hs).trans ?_
    rw [hbbar, pow_succ]
    have hC := mul_rpow_le_mul_rpow_of_le
      (max_le (hCbmono a j' ha) (zero_le_one.trans hCbj1)) hlog
    calc Cb a * Real.log p.N ^ Cb a * (L ^ a * L) =
          (Cb a * Real.log p.N ^ Cb a) * L * L ^ a := by ring
      _ ≤ (Cb j' * Real.log p.N ^ Cb j') * L * L ^ a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hL0) (pow_nonneg hL0 _)
  set Λ : ℝ := p.N * (L + bbar * B.sigma κ) with hΛdef
  have hLbσ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hLbΛ : L + bbar * B.sigma κ ≤ Λ := by
    rw [hΛdef]
    exact le_mul_of_one_le_left hLbσ0 hN1
  have hLΛ : L ≤ Λ :=
    (le_add_of_nonneg_right (mul_nonneg hbbar0 hσ0)).trans hLbΛ
  have hΛ1 : 1 ≤ Λ := hL1.trans hLΛ
  have hΛ0' : 0 ≤ Λ := by linarith
  have hLbσ : L + bbar * B.sigma κ ≤ L * U ^ 4 := by
    have hCbj := (mul_rpow_le_mul_rpow_of_le
      (max_le (hCbmono j' m (by omega)) (zero_le_one.trans hCb1)) hlog).trans hCbU
    rw [hbbar]
    exact strain_envelope_le hL0 hσ0 hCbj hσU hU2
  obtain ⟨hcs, hcr⟩ := hc p hpβ hNc R K Nprev hH hA j' L hB' hj'm B.tIn bbar le_rfl hab
      hNL hbbar0 hbrow'
  set c : ℝ → ℝ := corrCoeffN Pr p R Nprev
  have hNK0 : 0 ≤ p.N ^ (-(Kexp : ℝ)) := Real.rpow_nonneg hNpos.le _
  set Tc : ℝ := CcMax * p.N ^ (-(Kexp : ℝ)) * (B.nu κ p.N * (R.growth t * p.thetaSeed)) with hTc
  have hTc0 : 0 ≤ Tc := by
    rw [hTc]; exact mul_nonneg (mul_nonneg hCcMax0 hNK0) (mul_nonneg hnu hGT0)
  have hcr' : ∀ a ≤ j', |iteratedDerivWithin a c (Icc B.tIn B.τ) t| ≤ Tc * Λ ^ a := by
    intro a ha
    refine (hcr a (by omega) t ht).trans ?_
    rw [hTc]
    exact coefficient_row_bound a (hCcle a (by omega)) hCcMax0 hLbσ0 hLbΛ hNK0
      (mul_nonneg hnu hGT0)
  obtain ⟨hΓjoint, -, -, hΓrows⟩ := hΓ p hpβ hNΓ R K Nprev hH hA j' L hB' hNL bbar hbbar0 hbrow'
  have hThj : Layer.EnvSmooth (Icc B.tIn B.τ) B.Th := by
    exact time_rates_force_good_brace_ring_s_asm_5_aux_envSmooth_of_halfPlane B.Th
        hwf.smoothxc.continuousOn hwf.node_ok hwf.smoothTh hGl.thSupp
  have hΓj : Layer.EnvSmooth (Icc B.tIn B.τ) (gamLayer Pr p R Nprev) := hΓjoint
  set k' : ℕ := m - j' + 1 with hk'
  have hk'le : k' ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by rw [hm, hk']; omega
  have hNnat : ∀ k : ℕ, p.N ^ ((k : ℕ) : ℝ) = p.N ^ k := fun k ↦ Real.rpow_natCast _ _
  have hLΛpow : ∀ d : ℕ, L ^ d ≤ Λ ^ d := fun d ↦ pow_le_pow_left₀ hL0 hLΛ d
  have hThr : ∀ d ≤ j', Analysis.cnorm k' (fun x ↦
      iteratedDerivWithin d (fun s ↦ B.Th s x) (Icc B.tIn B.τ) t)
      ≤ ENNReal.ofReal (U * Λ ^ d) := by
    intro d hd
    refine (hB'.planar.dtThG d hd t ht k' hk'le).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (hPpow (k' + 1) (by rw [hk']; omega)) (hLΛpow d) (pow_nonneg hL0 _) hU0
  have hΓr : ∀ d ≤ j', Analysis.cnorm k' (fun x ↦
      iteratedDerivWithin d (fun s ↦ gamLayer Pr p R Nprev s x) (Icc B.tIn B.τ) t)
      ≤ ENNReal.ofReal (U * U * p.N ^ k' * Λ ^ d) := by
    intro d hd
    refine ((hΓrows d (by omega) k' t ht).1).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Cf (d + k') ≤ CfMax := hCfle _ (by rw [hk']; omega)
    have h2 : Real.log p.N ^ Cf (d + k') ≤ Real.log p.N ^ CfMax :=
      Real.rpow_le_rpow_of_exponent_le hlog h1
    have h12 : Cf (d + k') * Real.log p.N ^ Cf (d + k') ≤ U * U :=
      (mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hCfMax0).trans hCfU
    have h3 : (L + bbar * B.sigma κ) ^ d * p.N ^ ((d + k' : ℕ) : ℝ) = p.N ^ k' * Λ ^ d := by
      rw [hNnat, hΛdef, mul_pow, pow_add]; ring
    calc Cf (d + k') * Real.log p.N ^ Cf (d + k') * (L + bbar * B.sigma κ) ^ d * p.thetaPark * p.N ^
          ((d + k' : ℕ) : ℝ)
        = (Cf (d + k') * Real.log p.N ^ Cf (d + k')) * p.thetaPark *
          ((L + bbar * B.sigma κ) ^ d * p.N ^ ((d + k' : ℕ) : ℝ)) := by ring
      _ ≤ (U * U) * 1 * (p.N ^ k' * Λ ^ d) := by
          rw [h3]
          exact mul_le_mul (mul_le_mul h12 hθp1 hθp0 (mul_nonneg hU0 hU0)) le_rfl (by positivity)
              (by positivity)
      _ = U * U * p.N ^ k' * Λ ^ d := by ring
  set BG : ℝ := U + U * U * p.N ^ k' with hBG
  have hBG0 : 0 ≤ BG := by rw [hBG]; positivity
  obtain ⟨hGj, hGr⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_add hab B.Th
      (gamLayer Pr p R Nprev) hThj hΓj k' j' ht
    hU0 (by positivity : 0 ≤ U * U * p.N ^ k') hΛ0' hThr hΓr
  have hψfin : Analysis.cnorm m ψ ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hψs.of_le (by exact_mod_cast le_top)) hψc).ne
  have hCψ' : Analysis.cnorm (m - j') ψ ≤ ENNReal.ofReal Cψ := by
    refine (Kit.integral_iteratedDerivWithin_comm_aux_mono (by omega : m - j' ≤ m) ψ).trans ?_
    rw [hCψdef, Analysis.cn, ENNReal.ofReal_toReal hψfin]
  have hKr := fun i : Fin 2 ↦ hCKf (m - j', j') hwf hB hj'j χ₀ hχ hψs hψc hψS hCψ0 hCψ' i
  set u : ℝ → R2 → R2 := fun s x ↦ ψ x • KN Kop (B.xc s) χ₀ x with hudef
  have hucomp : ∀ i : Fin 2, (fun s x ↦ u s x i) = fun s x ↦ ψ x * KN Kop (B.xc s) χ₀ x i := by
    intro i; funext s x; simp only [hudef, PiLp.smul_apply, smul_eq_mul]
  have huEnv : ∀ i : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ u s x i) := fun i ↦ by
    rw [hucomp i]; exact (hKr i).1
  have hχfinall : ∀ k'', Analysis.cnorm k'' χ₀ ≠ ⊤ := fun k'' ↦
    (Analysis.cnorm_lt_top (hχs.of_le (by exact_mod_cast le_top)) hχc).ne
  have hχfin2 : Analysis.cnorm (2 * m) χ₀ ≠ ⊤ := hχfinall _
  have hBu : 2 ^ (m - j') * Cψ * (CKf (m - j', j') * Analysis.cn (j' + (m - j')) χ₀ *
      ((1 + 2 ^ (j' + (m - j') + 2) * K.P) ^ j') ^ 2) ≤ U ^ 6 := by
    have a1 : (2 : ℝ) ^ (m - j') ≤ U := (pow_le_pow_right₀ (by norm_num) (by omega)).trans h2U
    have a2 : CKf (m - j', j') ≤ U := (hCKle _ (by omega) _ (by omega)).trans hCKU
    have a3 : Analysis.cn (j' + (m - j')) χ₀ ≤ U := by
      refine (Analysis.cn_mono (by omega : j' + (m - j') ≤ 2 * m) hχfin2).trans ?_
      rw [← hAχ]; exact hAχU
    have a4 : ((1 + 2 ^ (j' + (m - j') + 2) * K.P) ^ j') ^ 2 ≤ U * U := by
      exact (kernel_factor_sq_le m j' (m - j') K.P hP1 (by omega) (by omega)).trans
        (mul_le_mul hsqU (hPpow (2 * m) (by omega)) (by positivity) hU0)
    have h0 : 0 ≤ CKf (m - j', j') := hCKf0 _
    calc 2 ^ (m - j') * Cψ * (CKf (m - j', j') * Analysis.cn (j' + (m - j')) χ₀ *
          ((1 + 2 ^ (j' + (m - j') + 2) * K.P) ^ j') ^ 2)
        ≤ U * U * (U * U * (U * U)) := by
          refine mul_le_mul (mul_le_mul a1 hCψU hCψ0 hU0)
              (mul_le_mul (mul_le_mul a2 a3 (Analysis.cn_nonneg _ _) hU0) a4
            (by positivity) (by positivity)) (mul_nonneg (mul_nonneg h0 (Analysis.cn_nonneg _ _))
              (by positivity)) (by positivity)
      _ = U ^ 6 := by ring
  have hur : ∀ i : Fin 2, ∀ b ≤ j',
      Analysis.cnorm (m - j') (fun x ↦ iteratedDerivWithin b (fun s ↦ u s x i) (Icc B.tIn B.τ) t)
      ≤ ENNReal.ofReal (U ^ 6 * Λ ^ b) := by
    intro i b hb
    simp only [hudef, PiLp.smul_apply, smul_eq_mul]
    refine ((hKr i).2 t ht b hb (m - j') le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
    have := mul_le_mul hBu (hLΛpow b) (pow_nonneg hL0 _) (hUp 6)
    refine le_trans (le_of_eq ?_) this
    ring
  obtain ⟨hAj, hAr⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_advect hab u huEnv _ hGj (m - j')
      j' ht (hUp 6) hBG0 hΛ1 hur
    (fun d hd ↦ by rw [show m - j' + 1 = k' by rw [hk']]; exact hGr d hd)
  obtain ⟨-, hcAr⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_cmul hab c hcs _ hAj
      (m - j') j' ht hTc0
    (by positivity : 0 ≤ 2 * (2 ^ j' * 2 ^ (m - j') * U ^ 6 * BG)) hΛ1 hcr'
    (fun d hd ↦ by
      refine (hAr d hd).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)); ring)
  have hmain := hcAr j' le_rfl
  have hpsupp := fun s (hs : s ∈ Icc B.tIn B.τ) ↦
      layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH s hs
  have hγℓ : ∀ s ∈ Icc B.tIn B.τ, p.gammaStar * p.ell ≤ g.R₀ / 2 := fun s hs ↦
    ((hH.phase s hs).ℓ'_le).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hGsupp : ∀ s ∈ Icc B.tIn B.τ, tsupport (fun y ↦ B.Th s y + gamLayer Pr p R Nprev s y) ⊆
      Metric.closedBall (0 : R2) (g.r₀ / 2) := by
    intro s hs
    obtain ⟨hsupp, hball⟩ := hpsupp s hs
    have hΓ0 : ∀ x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell), gamLayer Pr p R Nprev s x = 0 := by
      intro x hx
      unfold gamLayer gamUpTo
      refine Finset.sum_eq_zero fun jj _ ↦ ?_
      unfold Layer.Pres2.realTh
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      obtain ⟨h1, -, -, -⟩ := hsupp (jj + 1) (by omega) l q
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hball (h1 h)), zero_mul]
    have hΓs : tsupport (gamLayer Pr p R Nprev s) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) := by
      refine (closure_minimal (fun x hx ↦ by_contra fun h' ↦ (Function.mem_support.mp hx)
        (hΓ0 x fun h ↦ h' (Metric.ball_subset_closedBall h))) Metric.isClosed_closedBall).trans ?_
      exact Metric.closedBall_subset_closedBall (by linarith [hγℓ s hs, g.R₀_pos])
    exact (tsupport_add _ _).trans ((union_subset (hGl.thSupp s hs) hΓs).trans hball2)
  have hident : ∀ x : R2, Set.EqOn (fun s ↦ corrResGam Kop Pr p R Nprev χ₀ s x)
      (fun s ↦ c s * advect (u s) (fun y ↦ B.Th s y + gamLayer Pr p R Nprev s y) x)
        (Icc B.tIn B.τ) := by
    intro x s hs
    have hloc :=
      (time_rates_force_corr_ring_s_pot_8_aux_localize hψ1 (KN Kop (B.xc s) χ₀) (hGsupp s hs)).1
    change corrCoeffN Pr p R Nprev s * advect (corrVelR Kop B χ₀ s) (fun y ↦
        B.Th s y + gamLayer Pr p R Nprev s y) x = _
    rw [show corrVelR Kop B χ₀ s = KN Kop (B.xc s) χ₀ from rfl, hloc]
  have hfun :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        corrResGam Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t)
      = fun x ↦ iteratedDerivWithin j' (fun s ↦
        c s * advect (u s) (fun y ↦ B.Th s y + gamLayer Pr p R Nprev s y) x)
          (Icc B.tIn B.τ) t := by
    funext x; exact iteratedDerivWithin_congr (hident x) ht
  rw [hm, hfun]
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  set NK : ℝ := p.N ^ (-(Kexp : ℝ)) with hNKdef
  have hXeq : (2 : ℝ) ^ j' * 2 ^ (m - j') = 2 ^ m := by rw [← pow_add]; congr 1; omega
  have hX2U : (2 : ℝ) ^ m * 2 ^ m ≤ U := by
    rw [← pow_add]; exact (pow_le_pow_right₀ (by norm_num) (by omega)).trans h2U
  have hνGT : B.nu κ p.N * (R.growth t * p.thetaSeed) ≤ U * p.N * 64 :=
    mul_le_mul hνU hGT2 hGT0 (by positivity)
  have hTcU : Tc ≤ U * NK * (U * p.N * 64) := by
    rw [hTc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCcU hNK0) hνGT (mul_nonneg hnu hGT0)
        (by positivity)
  have hNk' : p.N ^ k' ≤ p.N ^ (m + 1) := pow_le_pow_right₀ hN1 (by rw [hk']; omega)
  have hBGU : BG ≤ U ^ 3 * p.N ^ (m + 1) := by
    rw [hBG]
    have h1 : U ≤ U * U * p.N ^ k' := by
      calc U = U * 1 * 1 := by ring
        _ ≤ U * U * p.N ^ k' := mul_le_mul (mul_le_mul_of_nonneg_left hU1 hU0) (one_le_pow₀ hN1)
            zero_le_one (by positivity)
    calc U + U * U * p.N ^ k' ≤ 2 * (U * U * p.N ^ k') := by linarith only [h1]
      _ ≤ U * (U * U * p.N ^ (m + 1)) :=
        mul_le_mul hU2 (mul_le_mul_of_nonneg_left hNk' (by positivity)) (by positivity) hU0
      _ = U ^ 3 * p.N ^ (m + 1) := by ring
  have hΛpow : Λ ^ j' ≤ p.N ^ m * L ^ j' * U ^ (4 * m) := by
    have h1 : Λ ≤ p.N * (L * U ^ 4) := by rw [hΛdef]; exact mul_le_mul_of_nonneg_left hLbσ hNpos.le
    calc Λ ^ j' ≤ (p.N * (L * U ^ 4)) ^ j' := pow_le_pow_left₀ hΛ0' h1 _
      _ = p.N ^ j' * L ^ j' * (U ^ 4) ^ j' := by rw [mul_pow, mul_pow]; ring
      _ ≤ p.N ^ m * L ^ j' * (U ^ 4) ^ m := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hN1 (by omega)) (pow_nonneg hL0 _))
            (pow_le_pow_right₀ (one_le_pow₀ hU1) (by omega)) (by positivity) (by positivity)
      _ = p.N ^ m * L ^ j' * U ^ (4 * m) := by rw [← pow_mul]
  have hUpow : (128 : ℝ) * U ^ (4 * m + 12) ≤ p.N ^ 5 := by
    have h4 : (128 : ℝ) ≤ U ^ 2 := by
      have h256 : (2 : ℝ) ^ 8 ≤ U :=
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 8 ≤ 4 * m + 8)).trans h2U
      nlinarith only [h256, hU2]
    calc (128 : ℝ) * U ^ (4 * m + 12) ≤
          U ^ 2 * U ^ (4 * m + 12) := mul_le_mul_of_nonneg_right h4 (hUp _)
      _ = U ^ (4 * m + 14) := by rw [← pow_add]; congr 1; omega
      _ ≤ U ^ (4 * m + 40) := hUmono _ _ (by omega)
      _ ≤ p.N ^ 5 := hUE
  have hNfin : p.N ^ 5 * (p.N * p.N ^ (m + 1) * p.N ^ m) * NK = p.N ^ (-(5 : ℝ)) := by
    rw [hNKdef, show p.N ^ 5 * (p.N * p.N ^ (m + 1) * p.N ^ m) = p.N ^ (2 * m + 7) by
      rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; omega]
    rw [← Real.rpow_natCast, ← Real.rpow_add hNpos]
    congr 1
    rw [hKexp]; push_cast; ring
  have hlast : p.N ^ (-(5 : ℝ)) * L ^ j' ≤ L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) / 4 := by
    have hL' : L ^ j' ≤ L ^ (j' + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hL0 _) hL1
    have he : (2.7 : ℝ) ≤ p.N := by
      have := Real.exp_one_gt_d9; linarith only [this, hG.N_ge]
    have hN2 : (4 : ℝ) ≤ p.N ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      calc (4 : ℝ) ≤ 2.7 * 2.7 := by norm_num
        _ ≤ p.N * p.N := mul_le_mul he he (by norm_num) hNpos.le
        _ = p.N ^ 2 := by ring
    have hN194 : p.N ^ (2 : ℝ) ≤ p.N ^ (19 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h4 : (4 : ℝ) * p.N ^ (-(5 : ℝ)) ≤ p.N ^ (-(1 / 4 : ℝ)) := by
      have e1 : p.N ^ (-(1 / 4 : ℝ)) = p.N ^ (19 / 4 : ℝ) * p.N ^ (-(5 : ℝ)) := by
        rw [← Real.rpow_add hNpos]; norm_num
      rw [e1]
      exact mul_le_mul_of_nonneg_right (hN2.trans hN194) (Real.rpow_nonneg hNpos.le _)
    calc p.N ^ (-(5 : ℝ)) * L ^ j' ≤ (p.N ^ (-(1 / 4 : ℝ)) / 4) * L ^ (j' + 1) :=
          mul_le_mul (by linarith only [h4]) hL' (pow_nonneg hL0 _) (by positivity)
      _ = L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) / 4 := by ring
  calc 2 ^ j' * 2 ^ (m - j') * Tc * (2 * (2 ^ j' * 2 ^ (m - j') * U ^ 6 * BG)) * Λ ^ j'
      = (2 ^ m * 2 ^ m) * 2 * U ^ 6 * Tc * BG * Λ ^ j' := by rw [← hXeq]; ring
    _ ≤ U * 2 * U ^ 6 * (U * NK * (U * p.N * 64)) * (U ^ 3 * p.N ^ (m + 1)) *
        (p.N ^ m * L ^ j' * U ^ (4 * m)) := by
        have s1 : (2 : ℝ) ^ m * 2 ^ m * 2 * U ^ 6 ≤ U * 2 * U ^ 6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX2U (by norm_num)) (hUp 6)
        have s2 := mul_le_mul s1 hTcU hTc0 (by positivity)
        have s3 := mul_le_mul s2 hBGU hBG0 (by positivity)
        exact mul_le_mul s3 hΛpow (pow_nonneg hΛ0' _) (by positivity)
    _ = (128 * U ^ (4 * m + 12)) * (p.N * p.N ^ (m + 1) * p.N ^ m) * NK * L ^ j' := by ring
    _ ≤ p.N ^ 5 * (p.N * p.N ^ (m + 1) * p.N ^ m) * NK * L ^ j' := by
        have : 0 ≤ (p.N * p.N ^ (m + 1) * p.N ^ m) * NK * L ^ j' := by positivity
        calc (128 * U ^ (4 * m + 12)) * (p.N * p.N ^ (m + 1) * p.N ^ m) * NK * L ^ j'
            = (128 * U ^ (4 * m + 12)) * ((p.N * p.N ^ (m + 1) * p.N ^ m) * NK * L ^ j') := by ring
          _ ≤ p.N ^ 5 * ((p.N * p.N ^ (m + 1) * p.N ^ m) * NK * L ^ j') :=
            mul_le_mul_of_nonneg_right hUpow this
          _ = p.N ^ 5 * (p.N * p.N ^ (m + 1) * p.N ^ m) * NK * L ^ j' := by ring
    _ = p.N ^ (-(5 : ℝ)) * L ^ j' := by rw [hNfin]
    _ ≤ L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) / 4 := hlast

set_option maxHeartbeats 800000 in
-- Advection and commutator rows require many order checks and nonlinear envelope comparisons.

/-- Time rows of the vorticity corrector residual: the velocity form of its `j'`-th time derivative
has ring velocity norm of order `m0 - j'` at most `L ^ (j' + 1) N ^ (-1/4) / 4`. -/
private theorem time_rates_force_corr_ring_s_pot_8_aux_om (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀)
    (Cv : ℕ → ℝ) (hCv0 : ∀ n, 0 ≤ Cv n) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L →
      (∀ j' ≤ j + 1, ∀ k : ℕ, ∀ t ∈ Icc B.tIn B.τ, ∀ i : Fin 2,
        Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k
            (fun x ↦ iteratedDerivWithin j' (fun s ↦
              vLayer Kop Pr p R Nprev χ₀ s x i) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (Cv (j' + k) * Real.log p.N ^ Cv (j' + k) * L ^ j' *
            B.nu κ p.N * p.thetaPark *
            p.N ^ ((j' + k : ℕ) : ℝ))) →
      (∀ s ∈ Icc B.tIn B.τ, derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn s) s =
        derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) s) →
      ∀ j' ≤ j, j' ≤ p.m0 → ∀ t ∈ Icc B.tIn B.τ,
        velCnormRing g (B.xc t) (p.m0 - j')
            (velFormRing Kop (B.xc t) (fun x ↦
              iteratedDerivWithin j' (fun s ↦
                corrResOm Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t)) ≤
          ENNReal.ofReal (L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) / 4) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  set m : ℕ := Nat.floor (1 / (8 * β)) - 10 with hmdef
  set Kexp : ℕ := 4 * m + 30 with hKexp
  obtain ⟨Cc, hCc0, Nc, hc⟩ := corrCoeff_timeRows_ring_s_asm_5_aux_main g Pr β Cg hCg Kexp
  obtain ⟨NΓ, Cf, hCf0, hΓ⟩ := timeRows_layerSums_ring g Pr β Cg hCg
  obtain ⟨Cx, Cb, hCxb, hCbmono, Nk, hkin⟩ := timeRows_kin_ring g β Cg hCg
  obtain ⟨Nls, hls⟩ := layer_jointSmooth_ring g Kop hK Pr β Cg χ₀ hχ
  obtain ⟨Nsm, hsm⟩ := time_rates_force_corr_smooth_ring g Kop hK Pr β Cg χ₀ hχ
  obtain ⟨ψ, hψs, hψc, hψ1, hψS, hball2⟩ := time_rates_force_corr_ring_s_pot_8_aux_cutoff g
  obtain ⟨ψU, hψUs, hψUc, hψU1, hψUS⟩ := time_rates_force_corr_ring_s_pot_8_aux_cutoffU g
  have hKall : ∀ mn : ℕ × ℕ, ∃ CK : ℝ, 0 ≤ CK ∧ _ :=
    fun mn ↦ time_rates_force_corr_ring_s_rd_1_aux_Krows g Kop hK mn.1 mn.2
  choose CKf hCKf0 hCKf using hKall
  have hQall : ∀ mn : ℕ × ℕ, ∃ Cq : ℝ, 0 ≤ Cq ∧ _ :=
    fun mn ↦ time_rates_force_corr_ring_s_cyl_1_aux_Qrows g mn.1 mn.2
  choose Cqf hCqf0 hCqf using hQall
  have hK2all : ∀ k : ℕ, ∃ C : ℝ≥0, _ :=
    fun k ↦ exists_velCnormRing_KN_le (g := g) hK k
  choose CK2f hCK2f using hK2all
  have hχsm := hχ.smooth
  have hχsupp : tsupport χ₀ ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2) :=
    hχ.supp.trans Metric.ball_subset_closedBall
  have hχcpt : HasCompactSupport χ₀ :=
    (isCompact_closedBall (0 : R2) (g.R₀ / 2)).of_isClosed_subset (isClosed_tsupport _) hχsupp
  set Aχ : ℝ := Analysis.cn (2 * m + 2) χ₀ with hAχ
  have hAχ0 : 0 ≤ Aχ := Analysis.cn_nonneg _ _
  set Cψ : ℝ := Analysis.cn m ψ + Analysis.cn m ψU with hCψdef
  have hCψ0 : 0 ≤ Cψ := add_nonneg (Analysis.cn_nonneg _ _) (Analysis.cn_nonneg _ _)
  set CKmax : ℝ := ∑ mn ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), CKf mn with hCKmax
  have hCKmax0 : 0 ≤ CKmax := Finset.sum_nonneg fun mn _ ↦ hCKf0 mn
  have hCKle : ∀ a ≤ m, ∀ b ≤ m, CKf (a, b) ≤ CKmax := fun a ha b hb ↦
    Finset.single_le_sum (f := CKf) (fun mn _ ↦ hCKf0 mn)
      (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)
  set Cqmax : ℝ := ∑ mn ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), Cqf mn with hCqmax
  have hCqmax0 : 0 ≤ Cqmax := Finset.sum_nonneg fun mn _ ↦ hCqf0 mn
  have hCqle : ∀ a ≤ m, ∀ b ≤ m, Cqf (a, b) ≤ Cqmax := fun a ha b hb ↦
    Finset.single_le_sum (f := Cqf) (fun mn _ ↦ hCqf0 mn)
      (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)
  set CK2max : ℝ := ∑ k ∈ Finset.range (m + 1), (CK2f k : ℝ) with hCK2max
  have hCK2max0 : 0 ≤ CK2max := Finset.sum_nonneg fun k _ ↦ (CK2f k).coe_nonneg
  have hCK2le : ∀ k ≤ m, (CK2f k : ℝ) ≤ CK2max := fun k hk ↦
    Finset.single_le_sum (f := fun k ↦ (CK2f k : ℝ)) (fun k _ ↦ (CK2f k).coe_nonneg)
      (Finset.mem_range.2 (by omega))
  set CcMax : ℝ := ∑ a ∈ Finset.range (m + 3), Cc a with hCcMax
  have hCcMax0 : 0 ≤ CcMax := Finset.sum_nonneg fun a _ ↦ hCc0 a
  have hCcle : ∀ a ≤ m + 2, Cc a ≤ CcMax := fun a ha ↦
    Finset.single_le_sum (f := Cc) (fun a _ ↦ hCc0 a) (Finset.mem_range.2 (by omega))
  set CfMax : ℝ := ∑ a ∈ Finset.range (2 * m + 3), Cf a with hCfMax
  have hCfMax0 : 0 ≤ CfMax := Finset.sum_nonneg fun a _ ↦ hCf0 a
  have hCfle : ∀ a ≤ 2 * m + 2, Cf a ≤ CfMax := fun a ha ↦
    Finset.single_le_sum (f := Cf) (fun a _ ↦ hCf0 a) (Finset.mem_range.2 (by omega))
  set CvMax : ℝ := ∑ a ∈ Finset.range (2 * m + 3), Cv a with hCvMax
  have hCvMax0 : 0 ≤ CvMax := Finset.sum_nonneg fun a _ ↦ hCv0 a
  have hCvle : ∀ a ≤ 2 * m + 2, Cv a ≤ CvMax := fun a ha ↦
    Finset.single_le_sum (f := Cv) (fun a _ ↦ hCv0 a) (Finset.mem_range.2 (by omega))
  set Λ0 : ℝ := 2 ^ (4 * m + 8) + Aχ + Cψ + CKmax + Cqmax + CK2max + CcMax + CfMax + CvMax + Cb m
    + ((1 + 2 ^ (2 * m + 2)) ^ m) ^ 2 + (g.r₀ + g.R₀ / 2) + 8 with hΛ0
  set emax : ℝ := |Cg| * (4 * m + 8) + CfMax + CvMax + Cb m + 1 with hemax
  have hCb1 : 1 ≤ Cb m := (hCxb m).2
  have hgr0 : 0 ≤ g.r₀ + g.R₀ / 2 := by have := g.r₀_pos; have := g.R₀_pos; positivity
  have hΛ2 : 2 ≤ Λ0 := by
    have : (0 : ℝ) ≤ 2 ^ (4 * m + 8) := by positivity
    have : (0 : ℝ) ≤ ((1 + 2 ^ (2 * m + 2)) ^ m) ^ 2 := by positivity
    linarith
  have hemax0 : 0 ≤ emax := by
    have : (0 : ℝ) ≤ |Cg| * (4 * m + 8) := by positivity
    linarith
  obtain ⟨NA, hNA⟩ := Layer.polylog_absorb (Λ0 ^ (8 * m + 80)) ((8 * m + 80) * emax) 5 (by norm_num)
  clear_value Aχ Cψ CKmax Cqmax CK2max CcMax CfMax CvMax Λ0 emax
  refine ⟨max (max (max (max Nc NΓ) Nk) (max Nls Nsm)) (max NA 7), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hGl hA hburn hNσ j L hB hNL hvr hcd j' hj'j hj'm t ht
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨⟨hNc, hNΓ⟩, hNk⟩, hNls, hNsm⟩, hNA', hN7⟩ := hpN
  have hG := hH.gauge
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hm : p.m0 = m := by rw [hmdef, Layer.LayerParams.m0, hpβ]
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := by linarith
  have hPL : K.P ≤ L := hB.planar.P_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hj'mm : j' ≤ m := hm ▸ hj'm
  set U : ℝ := Λ0 * Real.log p.N ^ emax with hU
  have hLe1 : 1 ≤ Real.log p.N ^ emax := Real.one_le_rpow hlog hemax0
  have hU2 : 2 ≤ U := by rw [hU]; nlinarith only [hΛ2, hLe1]
  have hU1 : 1 ≤ U := by linarith only [hU2]
  have hU0 : 0 ≤ U := by linarith only [hU2]
  have hΛU : Λ0 ≤ U := by rw [hU]; nlinarith only [hΛ2, hLe1]
  have hLU : ∀ a : ℝ, |a| ≤ emax → Real.log p.N ^ a ≤ U := fun a ha ↦ by
    rw [hU]
    exact (Real.rpow_le_rpow_of_exponent_le hlog ((le_abs_self a).trans ha)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hlog0 _) (by linarith only [hΛ2]))
  have hUE : U ^ (8 * m + 80) ≤ p.N ^ 5 := by
    have h := hNA p.N hNA'
    have h1 : U ^ (8 * m + 80) = Λ0 ^ (8 * m + 80) * Real.log p.N ^ ((8 * m + 80 : ℕ) * emax) := by
      rw [hU, mul_pow, ← Real.rpow_natCast (Real.log p.N ^ emax), ← Real.rpow_mul hlog0];
          push_cast; ring_nf
    rw [h1]
    have h2 : p.N ^ (5 : ℝ) = p.N ^ 5 := by exact_mod_cast Real.rpow_natCast p.N 5
    rw [← h2]; push_cast at h ⊢; exact h
  clear_value U
  have hUp : ∀ k : ℕ, 0 ≤ U ^ k := fun k ↦ pow_nonneg hU0 k
  have hUmono : ∀ a b : ℕ, a ≤ b → U ^ a ≤ U ^ b := fun a b h ↦ pow_le_pow_right₀ hU1 h
  have hgaugeL : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
    unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  have habsCg : |(|Cg|)| ≤ emax := by
    rw [abs_abs, hemax]
    have h1 : |Cg| ≤ |Cg| * (4 * m + 8) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    linarith only [h1, hCfMax0, hCvMax0, hCb1]
  have hgaugeU : p.gauge Cg ≤ U := hgaugeL.trans (hLU _ habsCg)
  have hPU : K.P ≤ U := hG.P.trans hgaugeU
  have hPpow : ∀ n : ℕ, n ≤ 4 * m + 8 → K.P ^ n ≤ U := by
    intro n hn
    apply pow_le_of_rpow_envelope hP0 hlog0 (hG.P.trans hgaugeL) hLU
    rw [hemax]
    have : (n : ℝ) * |Cg| ≤ |Cg| * (4 * m + 8) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (abs_nonneg _)
    linarith only [this, hCfMax0, hCvMax0, hCb1]
  have h2m8 : (0 : ℝ) ≤ 2 ^ (4 * m + 8) := by positivity
  have hsq0 : (0 : ℝ) ≤ ((1 + 2 ^ (2 * m + 2)) ^ m) ^ 2 := by positivity
  have hCgm0 : (0 : ℝ) ≤ |Cg| * (4 * m + 8) := by positivity
  have hΛU' := hΛU
  rw [hΛ0] at hΛU'
  have hAχU : Aχ ≤ U := by
    linarith only [hΛU', h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCqmax0, hCK2max0, hCcMax0,
        hCfMax0, hCvMax0, hCb1, hgr0]
  have hCψU : Cψ ≤ U := by
    linarith only [hΛU', h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCqmax0, hCK2max0, hCcMax0,
        hCfMax0, hCvMax0, hCb1, hgr0]
  have hCKU : CKmax ≤ U := by
    linarith only [hΛU', h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCqmax0, hCK2max0, hCcMax0,
        hCfMax0, hCvMax0, hCb1, hgr0]
  have hCqU : Cqmax ≤ U := by
    linarith only [hΛU', h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCqmax0, hCK2max0, hCcMax0,
        hCfMax0, hCvMax0, hCb1, hgr0]
  have hCK2U : CK2max ≤ U := by
    linarith only [hΛU', h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCqmax0, hCK2max0, hCcMax0,
        hCfMax0, hCvMax0, hCb1, hgr0]
  have hCcU : CcMax ≤ U := by
    linarith only [hΛU', h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCqmax0, hCK2max0, hCcMax0,
        hCfMax0, hCvMax0, hCb1, hgr0]
  have h2U : (2 : ℝ) ^ (4 * m + 8) ≤ U := by
    linarith only [hΛU', h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCqmax0, hCK2max0, hCcMax0,
        hCfMax0, hCvMax0, hCb1, hgr0]
  have hsqU : ((1 + 2 ^ (2 * m + 2) : ℝ) ^ m) ^ 2 ≤ U := by
    linarith only [hΛU', h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCqmax0, hCK2max0, hCcMax0,
        hCfMax0, hCvMax0, hCb1, hgr0]
  have hlogpow : ∀ a : ℝ, 0 ≤ a → a ≤ CfMax + CvMax + Cb m → Real.log p.N ^ a ≤ U := fun a ha0 ha ↦
    hLU _ (by rw [abs_of_nonneg ha0, hemax]; linarith only [hCgm0, ha])
  have hCfU : ∀ a ≤ 2 * m + 2, Cf a * Real.log p.N ^ Cf a ≤ U * U := fun a ha ↦ by
    have h1 : Cf a ≤ U :=
      (hCfle a ha).trans
          (by linarith only [hΛU', h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCqmax0, hCK2max0, hCcMax0,
               hCfMax0, hCvMax0, hCb1, hgr0])
    have h2 : Real.log p.N ^ Cf a ≤ U :=
      hlogpow _ (hCf0 a) (by linarith only [hCfle a ha, hCvMax0, hCb1])
    exact mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hU0
  have hCvU : ∀ a ≤ 2 * m + 2, Cv a * Real.log p.N ^ Cv a ≤ U * U := fun a ha ↦ by
    have h1 : Cv a ≤ U :=
      (hCvle a ha).trans
          (by linarith only [hΛU', h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCqmax0, hCK2max0, hCcMax0,
               hCfMax0, hCvMax0, hCb1, hgr0])
    have h2 : Real.log p.N ^ Cv a ≤ U :=
      hlogpow _ (hCv0 a) (by linarith only [hCvle a ha, hCfMax0, hCb1])
    exact mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hU0
  have hCbU : Cb m * Real.log p.N ^ Cb m ≤ U * U := by
    have h1 : Cb m ≤ U := by
      linarith only [hΛU', h2m8, hsq0, hAχ0, hCψ0, hCKmax0, hCqmax0, hCK2max0, hCcMax0,
          hCfMax0, hCvMax0, hCb1, hgr0]
    have h2 : Real.log p.N ^ Cb m ≤ U :=
      hlogpow _ (by linarith only [hCb1]) (by linarith only [hCfMax0, hCvMax0])
    exact mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hU0
  have hnu : 0 ≤ B.nu κ p.N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  obtain ⟨hνU, hσU⟩ := gauge_frequency_bounds hG hgaugeU
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  obtain ⟨hθp1, hθp0, hGT0, hGT2⟩ := growth_seed_bounds hN1 (hA t ht)
  have hB' : BgTimeDataRing κ p B K j' L := bgTimeDataRing_mono hB hj'j
  obtain ⟨-, -, hbrow⟩ := hkin p hpβ hNk R K Nprev hH hA j' L hB'
  set bbar : ℝ := Cb j' * Real.log p.N ^ Cb j' * L with hbbar
  have hCbj1 : 1 ≤ Cb j' := (hCxb j').2
  have hbbar0 : 0 ≤ bbar := by rw [hbbar]; have := Real.rpow_nonneg hlog0 (Cb j'); positivity
  have hbrow' : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    refine (hbrow a ha s hs).trans ?_
    rw [hbbar, pow_succ]
    have hC := mul_rpow_le_mul_rpow_of_le
      (max_le (hCbmono a j' ha) (zero_le_one.trans hCbj1)) hlog
    calc Cb a * Real.log p.N ^ Cb a * (L ^ a * L) =
          (Cb a * Real.log p.N ^ Cb a) * L * L ^ a := by ring
      _ ≤ (Cb j' * Real.log p.N ^ Cb j') * L * L ^ a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hL0) (pow_nonneg hL0 _)
  set Λ : ℝ := p.N * (L + bbar * B.sigma κ) with hΛdef
  have hLbσ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hLbΛ : L + bbar * B.sigma κ ≤ Λ := by
    rw [hΛdef]
    exact le_mul_of_one_le_left hLbσ0 hN1
  have hLΛ : L ≤ Λ :=
    (le_add_of_nonneg_right (mul_nonneg hbbar0 hσ0)).trans hLbΛ
  have hΛ1 : 1 ≤ Λ := hL1.trans hLΛ
  have hΛ0' : 0 ≤ Λ := by linarith
  have hNLΛ : p.N * L ≤ Λ := by
    rw [hΛdef]; exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hbbar0 hσ0]) hNpos.le
  have hLbσ : L + bbar * B.sigma κ ≤ L * U ^ 4 := by
    have hCbj := (mul_rpow_le_mul_rpow_of_le
      (max_le (hCbmono j' m (by omega)) (zero_le_one.trans hCb1)) hlog).trans hCbU
    rw [hbbar]
    exact strain_envelope_le hL0 hσ0 hCbj hσU hU2
  have hLΛpow : ∀ d : ℕ, L ^ d ≤ Λ ^ d := fun d ↦ pow_le_pow_left₀ hL0 hLΛ d
  have hNLpow : ∀ d : ℕ, (p.N * L) ^ d ≤ Λ ^ d := fun d ↦ pow_le_pow_left₀ (by positivity) hNLΛ d
  have hNnat : ∀ k : ℕ, p.N ^ ((k : ℕ) : ℝ) = p.N ^ k := fun k ↦ Real.rpow_natCast _ _
  have hNp : ∀ k : ℕ, 0 ≤ p.N ^ k := fun k ↦ pow_nonneg hNpos.le k
  have hN1p : ∀ k : ℕ, 1 ≤ p.N ^ k := fun k ↦ one_le_pow₀ hN1
  obtain ⟨hcs, hcr⟩ := hc p hpβ hNc R K Nprev hH hA j' L hB' hj'm B.tIn bbar le_rfl hab
      hNL hbbar0 hbrow'
  set c : ℝ → ℝ := corrCoeffN Pr p R Nprev with hcdef
  have hNK0 : 0 ≤ p.N ^ (-(Kexp : ℝ)) := Real.rpow_nonneg hNpos.le _
  set Tc : ℝ := CcMax * p.N ^ (-(Kexp : ℝ)) * (B.nu κ p.N * (R.growth t * p.thetaSeed)) with hTc
  have hTc0 : 0 ≤ Tc := by
    rw [hTc]; exact mul_nonneg (mul_nonneg hCcMax0 hNK0) (mul_nonneg hnu hGT0)
  have hcr' : ∀ a ≤ j' + 1, |iteratedDerivWithin a c (Icc B.tIn B.τ) t| ≤ Tc * Λ ^ a := by
    intro a ha
    refine (hcr a (by omega) t ht).trans ?_
    rw [hTc]
    exact coefficient_row_bound a (hCcle a (by omega)) hCcMax0 hLbσ0 hLbΛ hNK0
      (mul_nonneg hnu hGT0)
  set d : ℝ → ℝ := derivWithin c (Icc B.tIn B.τ) with hddef
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hds : ContDiffOn ℝ ∞ d (Icc B.tIn B.τ) := hcs.derivWithin hUq (by exact_mod_cast le_top)
  have hdr : ∀ a ≤ j', |iteratedDerivWithin a d (Icc B.tIn B.τ) t| ≤ Tc * Λ * Λ ^ a := by
    intro a ha
    have e : iteratedDerivWithin a d (Icc B.tIn B.τ) t =
        iteratedDerivWithin (a + 1) c (Icc B.tIn B.τ) t := by
      rw [iteratedDerivWithin_succ']
    rw [e]
    refine (hcr' (a + 1) (by omega)).trans (le_of_eq ?_)
    ring
  set mm : ℕ := m - j' with hmm
  have hle : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun k ↦ by exact_mod_cast le_top
  have hχfin : ∀ k, Analysis.cnorm k χ₀ ≠ ⊤ :=
    fun k ↦ (Analysis.cnorm_lt_top (hχsm.of_le (hle k)) hχcpt).ne
  have hAχU' : Analysis.cn (2 * m + 2) χ₀ ≤ U := by rw [← hAχ]; exact hAχU
  have hCψU' : Analysis.cn m ψ ≤ U :=
    le_trans (le_add_of_nonneg_right (Analysis.cn_nonneg m ψU)) (by rw [← hCψdef]; exact hCψU)
  have hCψUU' : Analysis.cn m ψU ≤ U :=
    le_trans (le_add_of_nonneg_left (Analysis.cn_nonneg m ψ)) (by rw [← hCψdef]; exact hCψU)
  have hχcn : ∀ k ≤ 2 * m + 2, Analysis.cn k χ₀ ≤ U := fun k hk ↦
    (ENNReal.toReal_mono (hχfin (2 * m + 2))
      (Kit.integral_iteratedDerivWithin_comm_aux_mono hk χ₀)).trans hAχU'
  have hχX : ∀ k ≤ 2 * m + 2, Analysis.cnorm k χ₀ ≤ ENNReal.ofReal U := fun k hk ↦ by
    rw [← ENNReal.ofReal_toReal (hχfin k)]
    exact ENNReal.ofReal_le_ofReal (hχcn k hk)
  have hψfin : Analysis.cnorm mm ψ ≠ ⊤ := (Analysis.cnorm_lt_top (hψs.of_le (hle mm)) hψc).ne
  have hψX : Analysis.cnorm mm ψ ≤ ENNReal.ofReal U := by
    rw [← ENNReal.ofReal_toReal hψfin]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hCψU')
    exact ENNReal.toReal_mono (Analysis.cnorm_lt_top (hψs.of_le (hle m)) hψc).ne
      (Kit.integral_iteratedDerivWithin_comm_aux_mono (by omega : mm ≤ m) ψ)
  have hψUfin : Analysis.cnorm mm ψU ≠ ⊤ := (Analysis.cnorm_lt_top (hψUs.of_le (hle mm)) hψUc).ne
  have hψUX : Analysis.cnorm mm ψU ≤ ENNReal.ofReal U := by
    rw [← ENNReal.ofReal_toReal hψUfin]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hCψUU')
    exact ENNReal.toReal_mono (Analysis.cnorm_lt_top (hψUs.of_le (hle m)) hψUc).ne
      (Kit.integral_iteratedDerivWithin_comm_aux_mono (by omega : mm ≤ m) ψU)
  set X : ℝ := U ^ 8 * p.N ^ (m + 2) with hX
  have hX1 : 1 ≤ X := by
    rw [hX]
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ U ^ 8 * p.N ^ (m + 2) := mul_le_mul (one_le_pow₀ hU1) (hN1p _) zero_le_one (hUp 8)
  have hX0 : 0 ≤ X := zero_le_one.trans hX1
  have hUX : ∀ k ≤ 8, U ^ k ≤ X := fun k hk ↦ by
    rw [hX]
    calc U ^ k ≤ U ^ 8 := hUmono k 8 hk
      _ = U ^ 8 * 1 := by ring
      _ ≤ U ^ 8 * p.N ^ (m + 2) := mul_le_mul_of_nonneg_left (hN1p _) (hUp 8)
  have hUX1 : U ≤ X := by simpa using hUX 1 (by norm_num)
  obtain ⟨-, -, hvs, -⟩ := hls p hpβ hNls R K Nprev hH hA
  have hmmle : mm ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by rw [hm, hmm]; omega
  set Xv : ℝ := U * U * (U * p.N) * p.N ^ mm with hXv
  have hXv0 : 0 ≤ Xv := by positivity
  have hvr' : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ, ∀ i : Fin 2,
      Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) mm
        (fun x ↦ iteratedDerivWithin a (fun s ↦
          vLayer Kop Pr p R Nprev χ₀ s x i) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (Xv * Λ ^ a) := by
    intro a ha s hs i
    refine (hvr a (by omega) mm s hs i).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hNnat, pow_add, hXv]
    have h1 := hCvU (a + mm) (by omega)
    calc Cv (a + mm) * Real.log p.N ^ Cv (a + mm) * L ^ a * B.nu κ p.N * p.thetaPark *
          (p.N ^ a * p.N ^ mm)
        = (Cv (a + mm) * Real.log p.N ^ Cv (a + mm)) * (B.nu κ p.N) * p.thetaPark * p.N ^ mm *
          (p.N * L) ^ a := by
          ring
      _ ≤ (U * U) * (U * p.N) * 1 * p.N ^ mm * Λ ^ a := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul h1 hνU hnu (by positivity)) hθp1 hθp0
            (by positivity)) (hNp _)) (hNLpow a) (by positivity) (by positivity)
      _ = U * U * (U * p.N) * p.N ^ mm * Λ ^ a := by ring
  have hHP : Ring3D.halfPlane (g.r₀ / 2) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := fun x hx ↦ by
    change -(3 * g.r₀ / 4) < x 1
    have h := (show -(g.r₀ / 2) < x 1 from hx)
    linarith [g.r₀_pos]
  have hvsU : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ vLayer Kop Pr p R Nprev χ₀ z.1 z.2 i)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (g.r₀ / 2)) := fun i ↦ (hvs i).mono (prod_mono le_rfl hHP)
  have hvrU : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ, ∀ i : Fin 2,
      Analysis.cnormOn (Ring3D.halfPlane (g.r₀ / 2)) mm
        (fun x ↦ iteratedDerivWithin a (fun s ↦
          vLayer Kop Pr p R Nprev χ₀ s x i) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (Xv * Λ ^ a) :=
          fun a ha s hs i ↦ (Analysis.cnormOn_mono_set hHP mm _).trans (hvr' a ha s hs i)
  have hW := time_rates_force_corr_ring_s_cyl_1_aux_Wrows Kop Pr p R K Nprev χ₀ hwf j' L hB' hL1 mm
      j' le_rfl hmmle
    ψU hψUs hψUc hψUS U hU0 hψUX hvsU Xv Λ hXv0 hLΛ hvrU
  have hWX : 2 ^ mm * U * (K.P ^ (mm + 1) + Xv) ≤ X := by
    have h1 : K.P ^ (mm + 1) ≤ U := hPpow (mm + 1) (by omega)
    have h2 : (2 : ℝ) ^ mm ≤ U :=
      (pow_le_pow_right₀ (by norm_num) (by omega : mm ≤ 4 * m + 8)).trans h2U
    have h3 : Xv ≤ U ^ 3 * p.N ^ (m + 2) := by
      rw [hXv]
      have h4 : p.N * p.N ^ mm ≤ p.N ^ (m + 2) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ hN1 (by omega)
      calc U * U * (U * p.N) * p.N ^ mm = U ^ 3 * (p.N * p.N ^ mm) := by ring
        _ ≤ U ^ 3 * p.N ^ (m + 2) := mul_le_mul_of_nonneg_left h4 (hUp 3)
    rw [hX]
    have h5 : K.P ^ (mm + 1) + Xv ≤ U + U ^ 3 * p.N ^ (m + 2) := add_le_add h1 h3
    have h6 : U + U ^ 3 * p.N ^ (m + 2) ≤ 2 * (U ^ 3 * p.N ^ (m + 2)) := by
      have : U ≤ U ^ 3 * p.N ^ (m + 2) := by
        calc U ≤ U ^ 3 := by simpa using hUmono 1 3 (by norm_num)
          _ = U ^ 3 * 1 := by ring
          _ ≤ U ^ 3 * p.N ^ (m + 2) := mul_le_mul_of_nonneg_left (hN1p _) (hUp 3)
      linarith
    have hP0' : 0 ≤ K.P ^ (mm + 1) + Xv :=
      add_nonneg (pow_nonneg (zero_le_one.trans K.P_one) _) hXv0
    calc 2 ^ mm * U * (K.P ^ (mm + 1) + Xv) ≤ U * U * (2 * (U ^ 3 * p.N ^ (m + 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2 hU0) (h5.trans h6) hP0' (mul_nonneg hU0 hU0)
      _ = (2 * U ^ 5) * p.N ^ (m + 2) := by ring
      _ ≤ (U * U ^ 5) * p.N ^ (m + 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU2 (hUp 5)) (hNp _)
      _ ≤ U ^ 8 * p.N ^ (m + 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (hNp _)
          calc U * U ^ 5 = U ^ 6 := by ring
            _ ≤ U ^ 8 := hUmono 6 8 (by norm_num)
  have hWr : ∀ i : Fin 2, ∀ k ≤ j', Analysis.cnorm mm (fun x ↦ iteratedDerivWithin k
      (fun s ↦ ψU x * (B.U s x i + vLayer Kop Pr p R Nprev χ₀ s x i)) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (X * Λ ^ k) :=
    fun i k hk ↦ ((hW i).2 t ht k hk).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hWX (pow_nonneg hΛ0' _)))
  have hKr := fun i : Fin 2 ↦ hCKf (mm, j') hwf hB' le_rfl χ₀ hχ hψs hψc hψS hU0 hψX i
  have hBuX :
      2 ^ mm * U * (CKf (mm, j') * Analysis.cn (j' + mm) χ₀ *
        ((1 + 2 ^ (j' + mm + 2) * K.P) ^ j') ^ 2) ≤ X := by
    have a1 : (2 : ℝ) ^ mm ≤ U :=
      (pow_le_pow_right₀ (by norm_num) (by omega : mm ≤ 4 * m + 8)).trans h2U
    have a2 : CKf (mm, j') ≤ U := (hCKle mm (by omega) j' hj'mm).trans hCKU
    have a3 : Analysis.cn (j' + mm) χ₀ ≤ U := hχcn (j' + mm) (by omega)
    have a4 : ((1 + 2 ^ (j' + mm + 2) * K.P) ^ j') ^ 2 ≤ U * U := by
      exact (kernel_factor_sq_le m j' mm K.P hP1 (by omega) (by omega)).trans
        (mul_le_mul hsqU (hPpow (2 * m) (by omega)) (by positivity) hU0)
    have h0 : 0 ≤ CKf (mm, j') := hCKf0 _
    calc 2 ^ mm * U * (CKf (mm, j') * Analysis.cn (j' + mm) χ₀ *
        ((1 + 2 ^ (j' + mm + 2) * K.P) ^ j') ^ 2)
        ≤ U * U * (U * U * (U * U)) := by
          refine mul_le_mul (mul_le_mul a1 le_rfl hU0 hU0)
              (mul_le_mul (mul_le_mul a2 a3 (Analysis.cn_nonneg _ _) hU0) a4
            (by positivity) (by positivity)) (mul_nonneg (mul_nonneg h0 (Analysis.cn_nonneg _ _))
              (by positivity)) (by positivity)
      _ = U ^ 6 := by ring
      _ ≤ X := hUX 6 (by norm_num)
  have hUr : ∀ i : Fin 2, ∀ k ≤ j', Analysis.cnorm mm (fun x ↦ iteratedDerivWithin k
      (fun s ↦ ψ x * KN Kop (B.xc s) χ₀ x i) (Icc B.tIn B.τ) t) ≤ ENNReal.ofReal (X * Λ ^ k) := by
    intro i k hk
    refine ((hKr i).2 t ht k hk mm le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
    calc 2 ^ mm * U * (CKf (mm, j') * Analysis.cn (j' + mm) χ₀ *
        ((1 + 2 ^ (j' + mm + 2) * K.P) ^ j') ^ 2 * L ^ k)
        = (2 ^ mm * U * (CKf (mm, j') * Analysis.cn (j' + mm) χ₀ *
          ((1 + 2 ^ (j' + mm + 2) * K.P) ^ j') ^ 2)) * L ^ k := by ring
      _ ≤ X * Λ ^ k := mul_le_mul hBuX (hLΛpow k) (pow_nonneg hL0 _) hX0
  obtain ⟨-, hωjoint, hωsupp, hΓrows⟩ :=
    hΓ p hpβ hNΓ R K Nprev hH hA j' L hB' hNL bbar hbbar0 hbrow'
  have hOmj : Layer.EnvSmooth (Icc B.tIn B.τ) B.Om := by
    have hUD : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
        {z | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
      exact hwf.smoothU
    have hOmD : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ halfPlaneN g (B.xc t), B.Om t x = curl2 (B.U t) x := by
      exact hwf.Om_eq
    exact time_rates_force_good_brace_ring_s_asm_5_aux_envSmooth_of_halfPlane B.Om
        hwf.smoothxc.continuousOn hwf.node_ok
      (time_rates_force_good_brace_ring_s_asm_5_aux_Om_halfPlane hwf.tIn_lt
        hwf.smoothxc.continuousOn hUD hOmD) (fun s hs ↦ hGl.omSupp s hs)
  have hmm1le : mm + 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by rw [hm, hmm]; omega
  have hOmr : ∀ kk, kk ≤ mm + 1 →
      ∀ dd ≤ j', Analysis.cnorm kk (fun x ↦
        iteratedDerivWithin dd (fun s ↦ B.Om s x) (Icc B.tIn B.τ) t)
      ≤ ENNReal.ofReal (U * Λ ^ dd) := by
    intro kk hkk dd hdd
    refine (hB'.dtOmG dd hdd t ht kk (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (hPpow (kk + 1) (by omega)) (hLΛpow dd) (pow_nonneg hL0 _) hU0
  have hωr : ∀ kk, kk ≤ mm + 1 →
      ∀ dd ≤ j', Analysis.cnorm kk (fun x ↦
        iteratedDerivWithin dd (fun s ↦ omegaPiecesR Pr p R Nprev s x) (Icc B.tIn B.τ) t)
      ≤ ENNReal.ofReal (U * U * (U * p.N) * p.N ^ kk * Λ ^ dd) := by
    intro kk hkk dd hdd
    refine ((hΓrows dd (by omega) kk t ht).2).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hNnat, pow_add]
    have h1 := hCfU (dd + kk) (by omega)
    have h2 : (L + bbar * B.sigma κ) ^ dd * p.N ^ dd = ((L + bbar * B.sigma κ) * p.N) ^ dd := by
      rw [mul_pow]
    calc Cf (dd + kk) * Real.log p.N ^ Cf (dd + kk) * (L + bbar * B.sigma κ) ^ dd * B.nu κ p.N *
          p.thetaPark * (p.N ^ dd * p.N ^ kk)
        = (Cf (dd + kk) * Real.log p.N ^ Cf (dd + kk)) * B.nu κ p.N * p.thetaPark * p.N ^ kk *
          ((L + bbar * B.sigma κ) ^ dd * p.N ^ dd) := by ring
      _ ≤ (U * U) * (U * p.N) * 1 * p.N ^ kk * Λ ^ dd := by
          rw [h2]
          have q2 : ((L + bbar * B.sigma κ) * p.N) ^ dd ≤ Λ ^ dd := by rw [hΛdef, mul_comm]
          refine mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul h1 hνU hnu (by positivity)) hθp1 hθp0
            (by positivity)) (hNp _)) q2 (by positivity) (by positivity)
      _ = U * U * (U * p.N) * p.N ^ kk * Λ ^ dd := by ring
  have hGX : U + U * U * (U * p.N) * p.N ^ (mm + 1) ≤ X := by
    rw [hX]
    have h1 : U * U * (U * p.N) * p.N ^ (mm + 1) ≤ U ^ 3 * p.N ^ (m + 2) := by
      have h2 : p.N * p.N ^ (mm + 1) ≤ p.N ^ (m + 2) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ hN1 (by omega)
      calc U * U * (U * p.N) * p.N ^ (mm + 1) = U ^ 3 * (p.N * p.N ^ (mm + 1)) := by ring
        _ ≤ U ^ 3 * p.N ^ (m + 2) := mul_le_mul_of_nonneg_left h2 (hUp 3)
    have h3 : U ≤ U ^ 3 * p.N ^ (m + 2) := by
      calc U ≤ U ^ 3 := by simpa using hUmono 1 3 (by norm_num)
        _ = U ^ 3 * 1 := by ring
        _ ≤ U ^ 3 * p.N ^ (m + 2) := mul_le_mul_of_nonneg_left (hN1p _) (hUp 3)
    have h4 : U ^ 3 * p.N ^ (m + 2) + U ^ 3 * p.N ^ (m + 2) ≤ U ^ 8 * p.N ^ (m + 2) := by
      rw [← two_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hNp _)
      calc 2 * U ^ 3 ≤ U * U ^ 3 := mul_le_mul_of_nonneg_right hU2 (hUp 3)
        _ = U ^ 4 := by ring
        _ ≤ U ^ 8 := hUmono 4 8 (by norm_num)
    linarith
  have hGrk : ∀ kk, kk ≤ mm + 1 → ∀ dd ≤ j', Analysis.cnorm kk (fun x ↦ iteratedDerivWithin dd
      (fun s ↦ B.Om s x + omegaPiecesR Pr p R Nprev s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (X * Λ ^ dd) := by
    intro kk hkk dd hdd
    obtain ⟨-, h⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_add hab B.Om
        (omegaPiecesR Pr p R Nprev) hOmj hωjoint kk j' ht hU0 (by positivity) hΛ0'
      (hOmr kk hkk) (hωr kk hkk)
    refine (h dd hdd).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hΛ0' _)))
    refine le_trans ?_ hGX
    have : p.N ^ kk ≤ p.N ^ (mm + 1) := pow_le_pow_right₀ hN1 hkk
    have : U * U * (U * p.N) * p.N ^ kk ≤ U * U * (U * p.N) * p.N ^ (mm + 1) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  obtain ⟨hGj, -⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_add hab B.Om
      (omegaPiecesR Pr p R Nprev) hOmj hωjoint mm j' ht hU0 (by positivity) hΛ0'
    (hOmr mm (by omega)) (hωr mm (by omega))
  obtain ⟨Φ, _, _, hΦeq, hQpkg⟩ := hCqf (j', mm)
  obtain ⟨hQj, hQr0⟩ := hQpkg p K j' L hwf hB' le_rfl hL1
  have hQX : Cqf (j', mm) * (1 + K.P) ^ j' ≤ X := by
    have h1 : Cqf (j', mm) ≤ U := (hCqle j' hj'mm mm (by omega)).trans hCqU
    have h2 : (1 + K.P) ^ j' ≤ U * U := by
      have : (1 + K.P) ^ j' ≤ (2 * K.P) ^ j' := pow_le_pow_left₀ (by positivity) (by linarith) j'
      refine this.trans ?_
      rw [mul_pow]
      exact mul_le_mul ((pow_le_pow_right₀ (by norm_num) (by omega : j' ≤ 4 * m + 8)).trans h2U)
          (hPpow j' (by omega))
        (by positivity) hU0
    calc Cqf (j', mm) * (1 + K.P) ^ j' ≤ U * (U * U) := mul_le_mul h1 h2 (by positivity) hU0
      _ = U ^ 3 := by ring
      _ ≤ X := hUX 3 (by norm_num)
  have hQr : ∀ k ≤ j', Analysis.cnorm mm (fun x ↦
      iteratedDerivWithin k (fun s ↦ Φ (x + B.xc s)) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (X * Λ ^ k) := fun k hk ↦
    (hQr0 t ht k hk).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul hQX (hLΛpow k) (pow_nonneg hL0 _) hX0))
  obtain ⟨hnvs, hnvr0⟩ := time_rates_force_corr_ring_s_cyl_1_aux_NVrows p K j' L hwf
      hB' hL1 j' le_rfl
  have hNVX : 2 ^ j' * K.P * (g.r₀ + g.R₀ / 2 + K.P) ≤ X := by
    have h1 : (2 : ℝ) ^ j' ≤ U :=
      (pow_le_pow_right₀ (by norm_num) (by omega : j' ≤ 4 * m + 8)).trans h2U
    have h2 : g.r₀ + g.R₀ / 2 + K.P ≤ U + U := by linarith
    calc 2 ^ j' * K.P * (g.r₀ + g.R₀ / 2 + K.P) ≤ U * U * (U + U) :=
          mul_le_mul (mul_le_mul h1 hPU hP0 hU0) h2 (by positivity) (by positivity)
      _ = 2 * U ^ 3 := by ring
      _ ≤ U * U ^ 3 := mul_le_mul_of_nonneg_right hU2 (hUp 3)
      _ = U ^ 4 := by ring
      _ ≤ X := hUX 4 (by norm_num)
  have hnvr : ∀ k ≤ j', |iteratedDerivWithin k (fun s ↦ (nodeVel B.xc s) 1) (Icc B.tIn B.τ) t| ≤
      X * Λ ^ k := fun k hk ↦
    (hnvr0 k hk t ht).trans (mul_le_mul hNVX (hLΛpow k) (pow_nonneg hL0 _) hX0)
  have hWj : ∀ i, Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      (fun s x i ↦ ψU x * (B.U s x i + vLayer Kop Pr p R Nprev χ₀ s x i)) s x i) :=
    fun i ↦ (hW i).1
  have hUj : ∀ i, Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      (fun s x i ↦ ψ x * KN Kop (B.xc s) χ₀ x i) s x i) :=
    fun i ↦ (hKr i).1
  obtain ⟨_, hFr⟩ := time_rates_force_corr_ring_s_pot_8_aux_omRows hab mm j' ht hX1 hΛ1 hTc0 c d
      (fun s ↦ (nodeVel B.xc s) 1) hcs hds hnvs
    (fun a ha ↦ hcr' a (by omega)) hdr hnvr χ₀ hχsm
    ((hχX mm (by omega)).trans (ENNReal.ofReal_le_ofReal hUX1))
      ((hχX (mm + 1) (by omega)).trans (ENNReal.ofReal_le_ofReal hUX1))
    (fun s x i ↦ ψU x * (B.U s x i + vLayer Kop Pr p R Nprev χ₀ s x i)) (fun s x i ↦
      ψ x * KN Kop (B.xc s) χ₀ x i)
    hWj hUj hWr hUr (fun s x ↦ B.Om s x + omegaPiecesR Pr p R Nprev s x)
      (fun s x ↦ Φ (x + B.xc s)) hGj hQj
    (hGrk mm (by omega)) (hGrk (mm + 1) le_rfl) hQr
  have hrow := hFr j' le_rfl
  obtain ⟨-, hResj, hRessupp⟩ := hsm p hpβ hNsm R K Nprev hH hGl hA hburn hNσ
  have hγℓ : ∀ s ∈ Icc B.tIn B.τ, p.gammaStar * p.ell ≤ g.R₀ / 2 := fun s hs ↦
    ((hH.phase s hs).ℓ'_le).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hψ1' : ∀ x ∈ Metric.closedBall (0 : R2) (2 * g.R₀), ψ x = 1 := fun x hx ↦ hψ1 x (hball2 hx)
  have hident : ∀ s ∈ Icc B.tIn B.τ, ∀ x, corrResOm Kop Pr p R Nprev χ₀ s x = _ := fun s hs x ↦
    time_rates_force_corr_ring_s_pot_8_aux_decomp_om Kop Pr p R Nprev χ₀ hχsupp
      (Metric.closedBall_subset_closedBall (by linarith [g.R₀_pos])) hψ1' hψU1 s
        (hΦeq (B.xc s) (hwf.node_ok s hs))
      ((hGl.omSupp s hs)) ((hωsupp s hs).trans ((Metric.ball_subset_closedBall).trans
        (Metric.closedBall_subset_closedBall (by linarith [hγℓ s hs, g.R₀_pos])))) x
  have hident' : ∀ s ∈ Icc B.tIn B.τ, ∀ x, corrResOm Kop Pr p R Nprev χ₀ s x =
      (fun s x ↦ d s * χ₀ x
        + c s * (∑ i : Fin 2, (fun s x i ↦
          ψU x * (B.U s x i + vLayer Kop Pr p R Nprev χ₀ s x i)) s x i * pd i χ₀ x)
        + c s * (∑ i : Fin 2, (fun s x i ↦ ψ x * KN Kop (B.xc s) χ₀ x i) s x i *
            pd i ((fun s x ↦ B.Om s x + omegaPiecesR Pr p R Nprev s x) s) x)
        + c s *
          ((-1) *
            (χ₀ x * (((fun s x i ↦ ψU x * (B.U s x i + vLayer Kop Pr p R Nprev χ₀ s x i)) s x 1 +
            (fun s ↦ (nodeVel B.xc s) 1) s) * (fun s x ↦ Φ (x + B.xc s)) s x)))
        + c s * ((-1) * ((fun s x i ↦ ψ x * KN Kop (B.xc s) χ₀ x i) s x 1 *
          (fun s x ↦ Φ (x + B.xc s)) s x *
            (fun s x ↦ B.Om s x + omegaPiecesR Pr p R Nprev s x) s x))) s x := by
    intro s hs x
    rw [hident s hs x, hcdef, hddef, hcd s hs]
  have hRessupp2 : ∀ s ∈ Icc B.tIn B.τ, tsupport (corrResOm Kop Pr p R Nprev χ₀ s) ⊆
      Metric.closedBall (0 : R2) (2 * g.R₀) :=
    fun s hs ↦ (hRessupp s hs).trans (Metric.closedBall_subset_closedBall (by linarith [g.R₀_pos]))
  have houter := time_rates_force_corr_ring_s_pot_8_aux_outer (g := g)
      (Kop := Kop) hab (corrResOm Kop Pr p R Nprev χ₀) hResj hRessupp2 mm j'
    (hCK2f mm) (B.xc t) (hwf.node_ok t ht) ht _ hident' hrow
  rw [hm]
  refine houter.trans (ENNReal.ofReal_le_ofReal ?_)
  have hjmm : j' + mm = m := by rw [hmm]; omega
  rw [hjmm]
  have hCK2 : (CK2f mm : ℝ) ≤ U := (hCK2le mm (by omega)).trans hCK2U
  have h16m : (16 : ℝ) ^ m ≤ U := by
    have : (16 : ℝ) ^ m = 2 ^ (4 * m) := by rw [pow_mul]; norm_num
    rw [this]; exact (pow_le_pow_right₀ (by norm_num) (by omega)).trans h2U
  have h8 : (8 : ℝ) ≤ U ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ U ^ 3 := pow_le_pow_left₀ (by norm_num) hU2 3
  have hX3 : X ^ 3 = U ^ 24 * p.N ^ (3 * (m + 2)) := by rw [hX]; ring
  have hTcb : Tc ≤ 64 * U * (U * p.N) * p.N ^ (-(Kexp : ℝ)) := by
    rw [hTc]
    have h1 : B.nu κ p.N * (R.growth t * p.thetaSeed) ≤ (U * p.N) * 64 :=
      mul_le_mul hνU hGT2 hGT0 (by positivity)
    calc CcMax * p.N ^ (-(Kexp : ℝ)) * (B.nu κ p.N * (R.growth t * p.thetaSeed))
        ≤ U * p.N ^ (-(Kexp : ℝ)) * ((U * p.N) * 64) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hCcU hNK0) h1 (mul_nonneg hnu hGT0) (by positivity)
      _ = 64 * U * (U * p.N) * p.N ^ (-(Kexp : ℝ)) := by ring
  have hΛN : Λ ≤ p.N * (L * U ^ 4) := by rw [hΛdef]; exact mul_le_mul_of_nonneg_left hLbσ hNpos.le
  have hΛb : Λ * Λ ^ j' ≤ (p.N * (L * U ^ 4)) ^ (j' + 1) := by
    rw [← pow_succ']; exact pow_le_pow_left₀ hΛ0' hΛN _
  have hprod : (CK2f mm : ℝ) * (8 * 16 ^ m * X ^ 3 * Tc * Λ * Λ ^ j')
      ≤ U * (U ^ 3 * U * (U ^ 24 * p.N ^ (3 * (m + 2))) *
        (64 * U * (U * p.N) * p.N ^ (-(Kexp : ℝ))) *
        ((p.N * (L * U ^ 4)) ^ (j' + 1))) := by
    have e1 : (8 : ℝ) * 16 ^ m * X ^ 3 * Tc * Λ * Λ ^ j' =
        (8 * 16 ^ m * X ^ 3) * Tc * (Λ * Λ ^ j') := by ring
    rw [e1]
    refine mul_le_mul hCK2 ?_ (by positivity) hU0
    refine mul_le_mul (mul_le_mul ?_ hTcb hTc0 (by positivity)) hΛb (by positivity) (by positivity)
    rw [hX3]
    exact mul_le_mul (mul_le_mul h8 h16m (by positivity) (hUp 3)) le_rfl (by positivity)
        (by positivity)
  have hring :
      U * (U ^ 3 * U * (U ^ 24 * p.N ^ (3 * (m + 2))) * (64 * U * (U * p.N) * p.N ^ (-(Kexp : ℝ))) *
        ((p.N * (L * U ^ 4)) ^ (j' + 1)))
      = (64 * U ^ (4 * j' + 35)) * p.N ^ (3 * m + j' + 8) * p.N ^ (-(Kexp : ℝ)) * L ^
        (j' + 1) := by ring
  have hmono : (64 * U ^ (4 * j' + 35)) * p.N ^ (3 * m + j' + 8) * p.N ^
      (-(Kexp : ℝ)) * L ^ (j' + 1)
      ≤ (U ^ (4 * m + 36) * p.N ^ (4 * m + 8) * p.N ^ (-(Kexp : ℝ))) * L ^ (j' + 1) := by
    have h1 : 64 * U ^ (4 * j' + 35) ≤ U ^ (4 * m + 36) := by
      have h16U : (64 : ℝ) ≤ U :=
        le_trans (by norm_num) ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (by omega : 6 ≤ 4 * m + 8)).trans h2U)
      calc 64 * U ^ (4 * j' + 35) ≤ U * U ^ (4 * j' + 35) := mul_le_mul_of_nonneg_right h16U (hUp _)
        _ = U ^ (4 * j' + 36) := by ring
        _ ≤ U ^ (4 * m + 36) := hUmono _ _ (by omega)
    have h2 : p.N ^ (3 * m + j' + 8) ≤ p.N ^ (4 * m + 8) := pow_le_pow_right₀ hN1 (by omega)
    have h3 : 0 ≤ L ^ (j' + 1) := pow_nonneg hL0 _
    exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (hNp _) (hUp _)) hNK0) h3
  have hUe' : U ^ (4 * m + 36) ≤ p.N ^ 5 := (hUmono _ _ (by omega)).trans hUE
  have habs := time_rates_force_corr_ring_s_pot_8_aux_absorb p.N U 5 (4 * m + 36) (4 * m + 8) Kexp
      hN7 hUe' (by rw [hKexp]; omega)
  calc (CK2f mm : ℝ) * (8 * 16 ^ m * X ^ 3 * Tc * Λ * Λ ^ j')
      ≤ (64 * U ^ (4 * j' + 35)) * p.N ^ (3 * m + j' + 8) * p.N ^ (-(Kexp : ℝ)) * L ^ (j' + 1) := by
        rw [← hring]; exact hprod
    _ ≤ (U ^ (4 * m + 36) * p.N ^ (4 * m + 8) * p.N ^ (-(Kexp : ℝ))) * L ^ (j' + 1) := hmono
    _ ≤ (p.N ^ (-(1 / 4 : ℝ)) / 4) * L ^ (j' + 1) :=
      mul_le_mul_of_nonneg_right habs (pow_nonneg hL0 _)
    _ = L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) / 4 := by ring

/-- Time rates of the corrector residual: past a threshold in `N`, for `j' ≤ j` and `j' ≤ m0` the
`j'`-th time derivatives of the swirl residual and of the velocity form of the vorticity residual
have combined norm of order `m0 - j'` at most `L ^ (j' + 1) N ^ (-1/4) / 2`. -/
theorem time_rates_force_corr_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm (p.m0 - j') (fun x ↦
          iteratedDerivWithin j' (fun s ↦ corrResGam Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t) +
            velCnormRing g (B.xc t) (p.m0 - j')
              (velFormRing Kop (B.xc t) (fun x ↦
                iteratedDerivWithin j' (fun s ↦
                  corrResOm Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t)) ≤
          ENNReal.ofReal (L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) / 2) := by
  obtain ⟨Nv, Cv, hCv0, hvel⟩ := time_rates_vel_ring g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨N1, h1⟩ := time_rates_force_corr_ring_s_rd_1_aux_gam g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨N2, h2⟩ := time_rates_force_corr_ring_s_pot_8_aux_om g Kop hK Pr β Cg hCg χ₀ hχ Cv hCv0
  refine ⟨max (max N1 N2) Nv, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hGl hA hburn hNσ j L hB hNL j' hj' hj'm t ht
  simp only [max_le_iff] at hpN
  obtain ⟨⟨hN1, hN2⟩, hNv⟩ := hpN
  have hcd := (time_rates_force_corr_smooth_ring_s_asm_2_aux_causalDeriv Pr p R K Nprev Cg hH).2.2.2
  have hg := h1 p hpβ hN1 R K Nprev hH hGl hA j L hB hNL j' hj' hj'm t ht
  have ho := h2 p hpβ hN2 R K Nprev hH hGl hA hburn hNσ j L hB hNL
      (hvel p hpβ hNv R K Nprev hH hA j L hB hNL) hcd
    j' hj' hj'm t ht
  have hL0 : 0 ≤ L := le_trans (le_trans zero_le_one K.P_one) hB.planar.P_le
  have hq : 0 ≤ L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) / 4 := by
    have := Real.rpow_nonneg (Real.exp_pos _).le (-(1 / 4 : ℝ)) (x := p.N); positivity
  calc _ ≤ ENNReal.ofReal (L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) / 4) +
        ENNReal.ofReal (L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) / 4) :=
        add_le_add hg ho
    _ = ENNReal.ofReal (L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) / 2) := by
        rw [← ENNReal.ofReal_add hq hq]; ring_nf

end Layer
end Ring
end EulerBlowup
