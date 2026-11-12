/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Geometry.Objects
import EulerBlowup.Geometry.Merid
public import EulerBlowup.Layer.ForceRecovery
public import EulerBlowup.Layer.Force.Bound
import BoussinesqBlowup.Layer.Stage.Corrector
import CAS.CEGA
import EulerBlowup.Layer.Recipe.Tables
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
# The corrector coefficient and its size

We define the vorticity `omegaPiecesR` of the pieces of a ring layer and the corrector coefficient
`corrCoeffN` that cancels its mean, minus the total integral of that vorticity. Non-stationary
phase bounds the integral of each vorticity mode against its phase
(`corrector_small_N_s_cyl_8_aux_term`), so the coefficient is at most `ν growth θ_seed N ^ (-Kexp)`
for every `Kexp` past a threshold in `N` (`corrector_small_N_s_pot_4_aux_c`). The last lemmas write
out the vorticity layer operator of one mode and bound its integral term by term.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The vorticity of the pieces of the ring layer, before the mean correction. -/
@[expose] def omegaPiecesR (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ M B)
    (Nprev : ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  omUpTo Pr p R Nprev p.M t x

/-- The correction coefficient, minus the total integral of the vorticity of the pieces. -/
@[expose] def corrCoeffN (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ M B)
    (Nprev : ℝ) (t : ℝ) : ℝ :=
  corrCoeffR (omegaPiecesR Pr p R Nprev) t

/-- Non-stationary phase: for an envelope with derivatives up to order `Kt` at most `A` and a phase
in the ring regime, the integrals of `g cos(N X + ϑ)` and `g sin(N X + ϑ)` are at most
`|N|^-Kt Ct (γ + CX) ^ et A`. -/
private theorem corrector_small_N_s_cyl_8_aux_term (rg : RingGeom) (Kt : ℕ) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∃ et : ℕ,
    ∀ {X : R2 → ℝ} {M : ℕ} {γ CX ℓ' : ℝ}, PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ {g : R2 → ℝ}, ContDiff ℝ ∞ g → tsupport g ⊆ Metric.ball (0 : R2) ℓ' →
    ∀ {A : ℝ}, 0 ≤ A →
      (∀ v : List (Fin 2), v.length ≤ Kt → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv v g y| ≤ A) →
    ∀ {N : ℝ}, N ≠ 0 → ∀ ϑ : ℝ,
      |∫ x, g x * Real.cos (N * X x + ϑ)| ≤ |N|⁻¹ ^ Kt * (Ct * (γ + CX) ^ et * A) ∧
      |∫ x, g x * Real.sin (N * X x + ϑ)| ≤ |N|⁻¹ ^ Kt * (Ct * (γ + CX) ^ et * A) := by
  obtain ⟨Qt, hQt, et, hsetup⟩ := exists_smooth_inv_gradSq_ring rg (Kt + 1)
  refine ⟨volume.real (Metric.closedBall (0 : R2) 1) *
      (2 ^ (Kt + 2) * (2 ^ (Kt + 1) * 2 * Qt)) ^ Kt,
    by positivity, (et + 1) * Kt, ?_⟩
  intro X M γ CX ℓ' hph g hg hgs A hA hgb N hN ϑ
  obtain ⟨qt, hqts, hqtV, hqtb⟩ := hsetup X M γ CX ℓ' hph
  obtain ⟨hXs, hXb⟩ := abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' hph
  have hℓ0 := hph.ℓ'_pos
  have hℓ1 : ℓ' ≤ 1 := hph.ℓ'_le.trans (min_le_left _ _)
  have hγ0 : 0 ≤ γ := zero_le_one.trans hph.one_le_γ
  have hCX0 : 0 ≤ CX := hph.CX_pos.le
  have hgrad : ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), Layer.gradSq X y ≠ 0 := fun y hy ↦
    (lt_of_lt_of_le (by norm_num) (one_ninth_le_gradSq_ring rg X M γ CX ℓ' hph y hy)).ne'
  have hV2 : Metric.ball (0 : R2) (3 / 2 * ℓ') ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.ball_subset_ball (by linarith)
  have hqb : ∀ (i : Fin 2) (v : List (Fin 2)), v.length ≤ Kt + 1 →
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv v (fun y ↦ pd i X y * qt y) y| ≤
            2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et) := by
    intro i
    refine Layer.abs_iteratedPartialDeriv_mul_le _ (Kt + 1) (pd i X) qt _ _
        (contDiff_top_partialDeriv (i := i) hXs) hqts ?_ hqtb
    intro v _ y hy
    have e1 : iteratedPartialDeriv v (pd i X) y = iteratedPartialDeriv (v ++ [i]) X y := by
      rw [Analysis.iterPartial_append]; rfl
    rw [e1]
    exact hXb (v ++ [i]) (by simp) y (hV2 hy)
  have hQq : 0 ≤ 2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et) := by positivity
  have hg' : ContDiff ℝ (⊤ : ℕ∞) g := hg
  obtain ⟨hc, hs⟩ := Layer.corrector_small_osc_aux Kt hℓ0 hℓ1 hXs hgrad hqts hqtV hQq hqb hg'
      hgs hA hgb hN ϑ
  have hcmp : |N|⁻¹ ^ Kt * (volume.real (Metric.closedBall (0 : R2) 1) *
      ((2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et))) ^ Kt * A)) ≤
      |N|⁻¹ ^ Kt * (volume.real (Metric.closedBall (0 : R2) 1) *
          (2 ^ (Kt + 2) * (2 ^ (Kt + 1) * 2 * Qt)) ^ Kt *
        (γ + CX) ^ ((et + 1) * Kt) * A) := by
    have h1 : 2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et)) ≤
        2 ^ (Kt + 2) * (2 ^ (Kt + 1) * 2 * Qt) * (γ + CX) ^ (et + 1) := by
      have : 2 * γ + CX ≤ 2 * (γ + CX) := by linarith
      calc 2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et))
          ≤ 2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * (γ + CX)) * (Qt * (γ + CX) ^ et)) := by gcongr
        _ = 2 ^ (Kt + 2) * (2 ^ (Kt + 1) * 2 * Qt) * (γ + CX) ^ (et + 1) := by ring
    have h2 : (2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et))) ^ Kt ≤
        (2 ^ (Kt + 2) * (2 ^ (Kt + 1) * 2 * Qt)) ^ Kt * (γ + CX) ^ ((et + 1) * Kt) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1 Kt
    calc |N|⁻¹ ^ Kt * (volume.real (Metric.closedBall (0 : R2) 1) *
          ((2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et))) ^ Kt * A))
        ≤ |N|⁻¹ ^ Kt * (volume.real (Metric.closedBall (0 : R2) 1) *
          ((2 ^ (Kt + 2) * (2 ^ (Kt + 1) * 2 * Qt)) ^ Kt *
            (γ + CX) ^ ((et + 1) * Kt) * A)) := by gcongr
      _ = _ := by ring
  exact ⟨hc.trans hcmp, hs.trans hcmp⟩

/-- Sign facts for the corrector bound: `N > 0`, `log N ≥ 1`, `ν ≥ 0`, `θ_seed > 0` and
`0 ≤ envScale i ≤ growth θ_seed`. -/
private theorem corrector_small_N_s_pot_4_aux_pos (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) {K : Layer.S4Const} {Nprev Cg : ℝ} (hH : RecipeHyp p R K Nprev Cg)
    (hA : AmpBound p R) (i : ℕ) (hi : 1 ≤ i) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    0 < p.N ∧ 1 ≤ Real.log p.N ∧ 0 ≤ B.nu κ p.N ∧ 0 < p.thetaSeed ∧ 0 ≤ R.growth t * p.thetaSeed ∧
      0 ≤ envScale p R i t ∧ envScale p R i t ≤ R.growth t * p.thetaSeed := by
  have hN : Real.exp 1 ≤ p.N := hH.gauge.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hN
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hν : 0 ≤ B.nu κ p.N := by
    change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  have hG0 : 0 ≤ R.growth t * p.thetaSeed := mul_nonneg hgr hth.le
  have hpow : p.N ^ (-(p.β * ((i : ℝ) - 1))) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hN1
    have hβ := p.β_pos
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have : 0 ≤ p.β * ((i : ℝ) - 1) := mul_nonneg hβ.le (by linarith)
    linarith
  refine ⟨hNpos, hlog, hν, hth, hG0, ?_, ?_⟩
  · unfold envScale; exact mul_nonneg hG0 (Real.rpow_nonneg hNpos.le _)
  · unfold envScale
    calc R.growth t * p.thetaSeed * p.N ^ (-(p.β * ((i : ℝ) - 1)))
        ≤ R.growth t * p.thetaSeed * 1 := mul_le_mul_of_nonneg_left hpow hG0
      _ = R.growth t * p.thetaSeed := mul_one _

/-- The vorticity envelopes of piece `j` has derivatives of order at most `Kd` on the ball of radius
`3 γ* ℓ / 2` at most `ν l² C (log N) ^ C growth θ_seed N ^ (1 + 6β Kd)`. -/
private theorem corrector_small_N_s_pot_4_aux_envOm (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (Kd j : ℕ), 1 ≤ j → ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N → j ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) ((piece Pr p R Nprev j).om.g l q t) ∧
        tsupport ((piece Pr p R Nprev j).om.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        ∀ v : List (Fin 2), v.length ≤ Kd →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
          |iteratedPartialDeriv v ((piece Pr p R Nprev j).om.g l q t) y| ≤
            B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
              p.N ^ (1 + 6 * p.β * Kd) := by
  obtain ⟨Ne, he⟩ := envBound_recipe_ring g Pr β Cg hCg
  refine ⟨Ne, fun Kd j hj ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := he Kd j hj
  refine ⟨max C₀ 1, le_max_right _ _, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA _ hjM t ht l q hl
  obtain ⟨-, ⟨hsm, -⟩, -⟩ := piece_smooth_ring Pr β Cg p hpβ R K Nprev hH j hj t ht l q
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  refine ⟨hsm, ((hsp j hj l q).2.1).trans hball, ?_⟩
  intro v hv y _
  obtain ⟨-, hlog1, hν0, _, -, hes0, hes⟩ := corrector_small_N_s_pot_4_aux_pos p R hH hA j hj t ht
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hH.gauge.N_ge
  exact Layer.corrector_small_aux_env_pt p hl hν0 hN1 hlog1 zero_le_one le_rfl
    (by simpa only [mul_one, pieces] using (hC₀ p hpβ hpN R K Nprev hH hA (by omega) t ht l q).2)
      hes0 hes v hv y

/-- Arithmetic turning the non-stationary phase bound with `Kt = 2 Kexp + 4` into
`ν G N ^ (-Kexp) / T`. -/
private theorem corrector_small_N_s_pot_4_aux_arith (β : ℝ) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 80) (Kexp et : ℕ)
    (Cg Ct C T : ℝ) (hCt : 0 ≤ Ct) (hC : 1 ≤ C) (hT : 0 < T) :
    ∃ N₀ : ℝ, ∀ (N γ CX ν G l β' : ℝ), β' = β → N₀ ≤ N → Real.exp 1 ≤ N →
      γ ≤ Real.log N ^ Cg → CX ≤ Real.log N ^ Cg → 0 ≤ γ → 0 ≤ CX → 0 ≤ ν → 0 ≤ G → 1 ≤ l →
      |N * l|⁻¹ ^ (2 * Kexp + 4) * (Ct * (γ + CX) ^ et *
          (ν * l ^ 2 * (C * Real.log N ^ C) * G * N ^ (1 + 6 * β' * ((2 * Kexp + 4 : ℕ) : ℝ)))) ≤
        ν * G * N ^ (-(Kexp : ℝ)) / T := by
  set Kt : ℕ := 2 * Kexp + 4 with hKt
  set a₁ : ℝ := |Cg| * et with ha₁
  set W : ℝ := Ct * 2 ^ et * C with hW
  obtain ⟨N₀, hN₀⟩ := Layer.polylog_absorb (T * W) (a₁ + C) 2 (by norm_num)
  refine ⟨N₀, ?_⟩
  intro N γ CX ν G l β' hβ' hN hNe hγ hCX hγ0 hCX0 hν hG hl
  rw [hβ']
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1 : 1 ≤ N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  set L := Real.log N
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hL0 : 0 ≤ L := by linarith
  have hLC : L ^ Cg ≤ L ^ |Cg| := Real.rpow_le_rpow_of_exponent_le hL1 (le_abs_self _)
  have h2 : γ + CX ≤ 2 * L ^ |Cg| := by linarith [hγ.trans hLC, hCX.trans hLC]
  have hQq : (γ + CX) ^ et ≤ 2 ^ et * L ^ a₁ := by
    have h3 : (γ + CX) ^ et ≤ (2 * L ^ |Cg|) ^ et := pow_le_pow_left₀ (by linarith) h2 et
    have h4 : (2 * L ^ |Cg|) ^ et = 2 ^ et * L ^ (|Cg| * et) := by
      rw [mul_pow, ← Real.rpow_natCast (L ^ |Cg|), ← Real.rpow_mul hL0]
    rw [ha₁, ← h4]; exact h3
  have hl0 : 0 < l := by linarith
  have hNl : |N * l|⁻¹ ^ Kt ≤ (N ^ Kt)⁻¹ * (l ^ 2)⁻¹ := by
    rw [abs_of_pos (mul_pos hNpos hl0), mul_inv, mul_pow, inv_pow, inv_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hl (by omega))
  have hexp : N ^ (1 + 6 * β * ((Kt : ℕ) : ℝ)) * (N ^ Kt)⁻¹ ≤
      N ^ (-(Kexp : ℝ)) * (N ^ (2 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast N Kt, ← Real.rpow_neg hNpos.le, ← Real.rpow_neg hNpos.le,
      ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hKtR : ((Kt : ℕ) : ℝ) = 2 * Kexp + 4 := by rw [hKt]; push_cast; ring
    have hbK : β * Kexp ≤ Kexp / 80 := by nlinarith
    rw [hKtR]; nlinarith
  have hWL : W * L ^ (a₁ + C) ≤ N ^ (2 : ℝ) / T := by
    rw [le_div_iff₀ hT]
    have := hN₀ N hN
    linarith [this]
  have hA0 : 0 ≤ ν * l ^ 2 * (C * L ^ C) * G * N ^ (1 + 6 * β * ((Kt : ℕ) : ℝ)) := by positivity
  calc |N * l|⁻¹ ^ Kt * (Ct * (γ + CX) ^ et *
          (ν * l ^ 2 * (C * L ^ C) * G * N ^ (1 + 6 * β * ((Kt : ℕ) : ℝ))))
      ≤ ((N ^ Kt)⁻¹ * (l ^ 2)⁻¹) * (Ct * (2 ^ et * L ^ a₁) *
          (ν * l ^ 2 * (C * L ^ C) * G * N ^ (1 + 6 * β * ((Kt : ℕ) : ℝ)))) := by
        apply mul_le_mul hNl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQq hCt) hA0)
          (by positivity) (by positivity)
    _ = ν * G * (W * (L ^ a₁ * L ^ C)) * (N ^ (1 + 6 * β * ((Kt : ℕ) : ℝ)) * (N ^ Kt)⁻¹) *
          ((l ^ 2)⁻¹ * l ^ 2) := by rw [hW]; ring
    _ = ν * G * (W * L ^ (a₁ + C)) * (N ^ (1 + 6 * β * ((Kt : ℕ) : ℝ)) * (N ^ Kt)⁻¹) := by
        rw [inv_mul_cancel₀ (by positivity), mul_one, ← Real.rpow_add (by linarith)]
    _ ≤ ν * G * (N ^ (2 : ℝ) / T) * (N ^ (-(Kexp : ℝ)) * (N ^ (2 : ℝ))⁻¹) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hWL (by positivity)) hexp (by positivity)
            (by positivity)
    _ = ν * G * N ^ (-(Kexp : ℝ)) / T := by
        field_simp

/-- Integrals of an envelope family `E` with the derivative bounds above, against `cos` and `sin` of
the mode phase, are at most `ν growth θ_seed N ^ (-Kexp) / T`. -/
theorem corrector_small_N_s_pot_4_aux_gterm (g : RingGeom) (β Cg : ℝ) (Kexp : ℕ)
    (T : ℝ) (hT : 0 < T)
    (E : (p : Layer.LayerParams) → (κ : ℝ) → (B : NodeBackground g) →
      NodeRecipeKin κ p.M B → ℝ → ℕ →
      ℕ → Fin 2 → ℝ → R2 → ℝ)
    (hE : ∃ Nthr : ℝ, ∀ (Kd j : ℕ), 1 ≤ j → ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N → j ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) (E p κ B R Nprev j l q t) ∧
        tsupport (E p κ B R Nprev j l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        ∀ v : List (Fin 2), v.length ≤ Kd →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
          |iteratedPartialDeriv v (E p κ B R Nprev j l q t) y| ≤
            B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
              p.N ^ (1 + 6 * p.β * Kd)) :
    ∃ Nthr : ℝ, ∀ j : ℕ, 1 ≤ j → ∃ Nj : ℝ, ∀ (p : Layer.LayerParams), p.β = β →
              Nthr ≤ p.N → Nj ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N → j ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        |∫ x, E p κ B R Nprev j l q t x * Real.cos (Layer.Pres2.phase R.X p.N l q t x)| ≤
          B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) / T ∧
        |∫ x, E p κ B R Nprev j l q t x * Real.sin (Layer.Pres2.phase R.X p.N l q t x)| ≤
          B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) / T := by
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, fun j _ ↦ ⟨0, fun p hpβ _ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨Ct, hCt, et, hterm⟩ := corrector_small_N_s_cyl_8_aux_term g (2 * Kexp + 4)
  obtain ⟨Ne, he⟩ := hE
  refine ⟨Ne, fun j hj ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := he (2 * Kexp + 4) j hj
  obtain ⟨N₀, hN₀⟩ := corrector_small_N_s_pot_4_aux_arith β hβ0 hβ1 Kexp et Cg Ct C T hCt hC1 hT
  refine ⟨N₀, ?_⟩
  intro p hpβ hpN hpN0 κ B R K Nprev hH hA hL hjM t ht l q hl
  have hphase := hH.phase t ht
  obtain ⟨hsm, hsupp, hbd⟩ := hC p hpβ hpN R K Nprev hH hA hL hjM t ht l q hl
  obtain ⟨hNpos, hlog1, hν0, _, hG0, -, -⟩ := corrector_small_N_s_pot_4_aux_pos p R hH hA j hj t ht
  have hA0 : 0 ≤ B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
      p.N ^ (1 + 6 * p.β * ((2 * Kexp + 4 : ℕ) : ℝ)) := by positivity
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl : p.N * (l : ℝ) ≠ 0 := mul_ne_zero hNpos.ne' (by positivity)
  have hsm' : ContDiff ℝ ∞ (E p κ B R Nprev j l q t) := hsm
  have ht2 := hterm hphase hsm' hsupp hA0 hbd hNl (Analysis.slotPhase q)
  have hγ0 : 0 ≤ p.gammaStar := zero_le_one.trans hphase.one_le_γ
  have hCX0 : 0 ≤ K.CX := hphase.CX_pos.le
  have hfin := hN₀ p.N p.gammaStar K.CX (B.nu κ p.N) (R.growth t * p.thetaSeed) l p.β hpβ
      hpN0 hH.gauge.N_ge
    hH.gauge.gammaStar hH.gauge.CX hγ0 hCX0 hν0 hG0 hl1
  unfold Layer.Pres2.phase
  exact ⟨ht2.1.trans hfin, ht2.2.trans hfin⟩

/-- The integral of each vorticity mode of piece `j` against its phase is at most
`ν growth θ_seed N ^ (-Kexp) / T`. -/
private theorem corrector_small_N_s_pot_4_aux_cterm (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) (Kexp : ℕ) (T : ℝ)
    (hT : 0 < T) :
    ∃ Nthr : ℝ, ∀ j : ℕ, 1 ≤ j → ∃ Nj : ℝ, ∀ (p : Layer.LayerParams), p.β = β →
    Nthr ≤ p.N → Nj ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N → j ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        |∫ x, (piece Pr p R Nprev j).om.g l q t x * Real.cos (Layer.Pres2.phase R.X p.N l q t x)| ≤
          B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) / T := by
  obtain ⟨Nthr, h⟩ := corrector_small_N_s_pot_4_aux_gterm g β Cg Kexp T hT
    (fun p κ B R Nprev j l q t ↦ (piece Pr p R Nprev j).om.g l q t)
      (corrector_small_N_s_pot_4_aux_envOm g Pr β Cg hCg)
  refine ⟨Nthr, fun j hj ↦ ?_⟩
  obtain ⟨Nj, hNj⟩ := h j hj
  exact ⟨Nj, fun p hpβ hpN hpN0 κ B R K Nprev hH hA hL hjM t ht l q hl ↦
    (hNj p hpβ hpN hpN0 R K Nprev hH hA hL hjM t ht l q hl).1⟩

/-- The correction coefficient is at most `ν growth θ_seed N ^ (-Kexp)`, for every `Kexp` past a
threshold in `N`. -/
theorem corrector_small_N_s_pot_4_aux_c (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) (Kexp : ℕ) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N →
      ∀ t ∈ Icc B.tIn B.τ,
        |corrCoeffN Pr p R Nprev t| ≤ B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^
            (-(Kexp : ℝ)) := by
  classical
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set T : ℝ := ((Mβ : ℝ) + 1) * (((2 : ℝ) ^ Mβ + 1) * 2) with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨N1, hkey⟩ := corrector_small_N_s_pot_4_aux_cterm g Pr β Cg hCg Kexp T hT
  have hkey' : ∀ j : ℕ, ∃ Nj : ℝ, 1 ≤ j → ∀ (p : Layer.LayerParams), p.β = β → N1 ≤ p.N → Nj ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → FirstOrderHypRing R p.N → j ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        |∫ x, (piece Pr p R Nprev j).om.g l q t x * Real.cos (Layer.Pres2.phase R.X p.N l q t x)| ≤
          B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) / T := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨Nj, h⟩ := hkey j hj
      exact ⟨Nj, fun _ ↦ h⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose Nj hNj using hkey'
  obtain ⟨N2, hN2⟩ := Layer.corrector_small_aux_unifN Nj (Mβ + 1)
  refine ⟨max N1 N2, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA hL t ht
  have hN1 : N1 ≤ p.N := (le_max_left _ _).trans hpN
  have hN2' : N2 ≤ p.N := (le_max_right _ _).trans hpN
  have hM : p.M = Mβ := by simp [Layer.LayerParams.M, hMβ, hpβ]
  have hintg : ∀ j (l : ℕ) (q : Fin 2), ∀ τ ∈ Icc B.tIn B.τ,
      Integrable (fun x ↦ (piece Pr p R Nprev (j + 1)).om.g l q τ x *
        Real.cos (Layer.Pres2.phase R.X p.N l q τ x)) volume := by
    intro j l q τ hτ
    obtain ⟨-, ⟨hs1, hcs⟩, -⟩ :=
      piece_smooth_ring Pr β Cg p hpβ R K Nprev hH (j + 1) (Nat.succ_pos j) τ hτ l q
    have hXc : Continuous (R.X τ) := by
      change Continuous fun x ↦ Analysis.Poly.eval (R.Xt τ) x
      exact (Layer.poly_eval_high_deriv_eq_zero (R.Xt τ)).1.continuous
    refine Continuous.integrable_of_hasCompactSupport (hs1.continuous.mul ?_) hcs.mul_right
    exact Real.continuous_cos.comp ((continuous_const.mul hXc).add continuous_const)
  have heq : corrCoeffN Pr p R Nprev t =
      -(∑ j ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1),
        ∑ q : Fin 2,
        ∫ x, (piece Pr p R Nprev (j + 1)).om.g l q t x *
          Real.cos (Layer.Pres2.phase R.X p.N l q t x)) := by
    unfold corrCoeffN corrCoeffR
    congr 1
    have h1 : (fun x ↦ omegaPiecesR Pr p R Nprev t x) = fun x ↦ ∑ j ∈ Finset.range p.M,
        ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), ∑ q : Fin 2,
          (piece Pr p R Nprev (j + 1)).om.g l q t x *
            Real.cos (Layer.Pres2.phase R.X p.N l q t x) := by
      rfl
    rw [show (∫ x, omegaPiecesR Pr p R Nprev t x) = ∫ x,
        (fun x ↦ omegaPiecesR Pr p R Nprev t x) x from rfl, h1]
    rw [integral_finsetSum _ fun j _ ↦ ?_]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ ?_]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        exact integral_finsetSum _ fun q _ ↦ hintg j l q t ht
      · exact integrable_finsetSum _ fun q _ ↦ hintg j l q t ht
    · exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun q _ ↦ hintg j l q t ht
  rw [heq, abs_neg]
  set Xb : ℝ := B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ))
  obtain ⟨hNpos, -, hν0, _, hG0, -, -⟩ := corrector_small_N_s_pot_4_aux_pos p R hH hA 1 le_rfl t ht
  have hterm : ∀ j ∈ Finset.range p.M, ∀ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1),
      ∀ q : Fin 2,
      |∫ x, (piece Pr p R Nprev (j + 1)).om.g l q t x *
        Real.cos (Layer.Pres2.phase R.X p.N l q t x)| ≤
        Xb / T := by
    intro j hj l _ q
    have hjM : j + 1 ≤ Mβ + 1 := by have := Finset.mem_range.mp hj; omega
    have hjM' : j + 1 ≤ p.M := by have := Finset.mem_range.mp hj; omega
    rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · obtain ⟨-, -, -, -, -, hb, -, -⟩ := piece_bands_ring Pr p R Nprev (j + 1) (by omega)
      have :
          (fun x ↦ (piece Pr p R Nprev (j + 1)).om.g 0 q t x *
            Real.cos (Layer.Pres2.phase R.X p.N 0 q t x)) =
          fun _ ↦ 0 := by funext x; rw [hb q t]; simp
      rw [this, integral_zero, abs_zero]; positivity
    · exact hNj (j + 1) (by omega) p hpβ hN1 ((hN2 (j + 1) hjM).trans hN2') R K Nprev hH hA hL
          hjM' t ht l q hlpos
  refine (Layer.abs_sum_modes_le (n := p.M) (m := Mβ) (fun j ↦ (piece Pr p R Nprev (j + 1)).om.L)
    (fun j l q ↦ ∫ x, (piece Pr p R Nprev (j + 1)).om.g l q t x *
      Real.cos (Layer.Pres2.phase R.X p.N l q t x))
    (by positivity) hterm (fun j hj ↦ (piece_bands_ring Pr p R Nprev (j + 1) (by omega)).2.1.trans
      (Nat.pow_le_pow_right (by norm_num) (by have := Finset.mem_range.mp hj; omega)))
        (by omega)).trans
    (le_of_eq ?_)
  rw [hTdef]; field_simp

/-- The phase is jointly `C^1` in time and space. -/
theorem corrector_small_N_s_for_2_aux_Xjoint {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (hB : B.WellFormed) :
    ContDiffOn ℝ 1 (fun z : ℝ × R2 ↦ R.X z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) := by
  have hJ : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hB.tIn_lt
  have hsol := R.phase.solves
  have hdiff : DifferentiableOn ℝ R.Xt (Icc B.tIn B.τ) :=
    fun t ht ↦ (hsol t ht).differentiableWithinAt
  have hder : ∀ t ∈ Icc B.tIn B.τ,
      derivWithin R.Xt (Icc B.tIn B.τ) t = Analysis.truncField M M B.U t (R.Xt t) :=
    fun t ht ↦ (hsol t ht).derivWithin (hJ t ht)
  have hfc := Analysis.D3_2_field_continuous M M B.U (Icc B.tIn B.τ)
    (by simpa using NodeBackground.WellFormed.jetsContinuousOn hB M)
  have hcont : ContinuousOn (derivWithin R.Xt (Icc B.tIn B.τ)) (Icc B.tIn B.τ) := by
    have h2 := hfc.comp (continuousOn_id.prodMk hdiff.continuousOn)
      (fun t ht ↦ Set.mk_mem_prod ht (mem_univ (R.Xt t)))
    exact h2.congr fun t ht ↦ by simp only [Function.comp_apply, id]; exact hder t ht
  have hXt : ContDiffOn ℝ 1 R.Xt (Icc B.tIn B.τ) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm, contDiffOn_succ_iff_derivWithin hJ]
    exact ⟨hdiff, fun h ↦ absurd h WithTop.zero_ne_top, contDiffOn_zero.2 hcont⟩
  have hcoord : ∀ ij, ContDiffOn ℝ 1 (fun z : ℝ × R2 ↦ R.Xt z.1 ij) (Icc B.tIn B.τ ×ˢ univ) :=
    fun ij ↦
    (contDiffOn_pi.1 hXt ij).comp contDiffOn_fst (fun z hz ↦ hz.1)
  have h0 : ContDiff ℝ 1 (fun z : ℝ × R2 ↦ z.2 0) := (Analysis.contDiff_coord 0).comp contDiff_snd
  have h1 : ContDiff ℝ 1 (fun z : ℝ × R2 ↦ z.2 1) := (Analysis.contDiff_coord 1).comp contDiff_snd
  unfold NodeRecipeKin.X Analysis.Poly.eval
  refine ContDiffOn.sum fun ij _ ↦ ?_
  exact (((hcoord ij).mul (h0.pow _).contDiffOn).mul (h1.pow _).contDiffOn).div_const _

/-- The vorticity layer operator of one mode written out term by term. -/
private theorem corrector_small_N_s_for_2_aux_lmode {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (l : ℕ)
    (q : Fin 2) (hθ hω : R2 → ℝ) (t : ℝ) (x : R2) (hX : DifferentiableAt ℝ (R.X t) x) :
    LmodeOm R N l q hθ hω t x =
      hω x * ((N * l) * ∑ i : Fin 2, B.PMU M t x i * pd i (R.X t) x) *
        Real.sin (Layer.Pres2.phase R.X N l q t x)
      - advect (B.PMU 1 t) hω x * Real.cos (Layer.Pres2.phase R.X N l q t x)
      + (B.sigma κ * R.b t * (B.nu κ N * l)) * hθ x * Real.cos (Layer.Pres2.phase R.X N l q t x)
      + B.mu t * hω x * Real.cos (Layer.Pres2.phase R.X N l q t x)
      - hω x * ((N * l) * R.RX t x) * Real.sin (Layer.Pres2.phase R.X N l q t x) := by
  have hph : HasFDerivAt (fun y ↦ Real.cos (Layer.Pres2.phase R.X N l q t y))
      (-(Real.sin (Layer.Pres2.phase R.X N l q t x)) • ((N * l) • fderiv ℝ (R.X t) x)) x := by
    unfold Layer.Pres2.phase
    exact ((hX.hasFDerivAt.const_mul (N * l)).add_const (Analysis.slotPhase q)).cos
  have hpd : ∀ i, pd i (fun y ↦ Real.cos (Layer.Pres2.phase R.X N l q t y)) x =
      -(Real.sin (Layer.Pres2.phase R.X N l q t x)) * ((N * l) * pd i (R.X t) x) := by
    intro i
    unfold pd
    rw [hph.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  unfold LmodeOm advect
  rw [hpd 0, hpd 1]
  simp only [Fin.sum_univ_two]
  ring

/-- The layer operator vanishes on zero envelopes. -/
theorem corrector_small_N_s_for_2_aux_lm0 {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (l : ℕ) (q : Fin 2) (t : ℝ) (x : R2) :
    LmodeOm R N l q (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) t x = 0 := by
  unfold LmodeOm advect pd
  simp

/-- The integral of the vorticity layer operator of one mode is at most the sum of the integrals of
its terms. -/
theorem corrector_small_N_s_for_2_aux_lmInt {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (l : ℕ)
    (q : Fin 2) (hθ hω : R2 → ℝ) (t : ℝ) (hX : Differentiable ℝ (R.X t))
    (ha : Continuous (fun y ↦ hω y * ((N * l) * ∑ i : Fin 2, B.PMU M t y i * pd i (R.X t) y)) ∧
      HasCompactSupport (fun y ↦ hω y * ((N * l) * ∑ i : Fin 2, B.PMU M t y i * pd i (R.X t) y)))
    (hb : Continuous (advect (B.PMU 1 t) hω) ∧ HasCompactSupport (advect (B.PMU 1 t) hω))
    (hc : Continuous (fun y ↦ (B.sigma κ * R.b t * (B.nu κ N * l)) * hθ y) ∧
      HasCompactSupport (fun y ↦ (B.sigma κ * R.b t * (B.nu κ N * l)) * hθ y))
    (hm : Continuous (fun y ↦ B.mu t * hω y) ∧ HasCompactSupport (fun y ↦ B.mu t * hω y))
    (hd : Continuous (fun y ↦ hω y * ((N * l) * R.RX t y)) ∧
      HasCompactSupport (fun y ↦ hω y * ((N * l) * R.RX t y))) :
    Integrable (fun x ↦ LmodeOm R N l q hθ hω t x) volume ∧
    |∫ x, LmodeOm R N l q hθ hω t x| ≤
      |∫ x, hω x * ((N * l) * ∑ i : Fin 2, B.PMU M t x i * pd i (R.X t) x) *
        Real.sin (Layer.Pres2.phase R.X N l q t x)| +
      |∫ x, advect (B.PMU 1 t) hω x * Real.cos (Layer.Pres2.phase R.X N l q t x)| +
      |∫ x, (B.sigma κ * R.b t * (B.nu κ N * l)) * hθ x *
        Real.cos (Layer.Pres2.phase R.X N l q t x)| +
      |∫ x, B.mu t * hω x * Real.cos (Layer.Pres2.phase R.X N l q t x)| +
      |∫ x, hω x * ((N * l) * R.RX t x) * Real.sin (Layer.Pres2.phase R.X N l q t x)| := by
  have hXc : Continuous (R.X t) := hX.continuous
  have hphc : Continuous (fun x ↦ Layer.Pres2.phase R.X N l q t x) := by
    unfold Layer.Pres2.phase; exact (continuous_const.mul hXc).add continuous_const
  have hsin : Continuous fun x ↦ Real.sin (Layer.Pres2.phase R.X N l q t x) :=
    Real.continuous_sin.comp hphc
  have hcos : Continuous fun x ↦ Real.cos (Layer.Pres2.phase R.X N l q t x) :=
    Real.continuous_cos.comp hphc
  have iA : Integrable (fun x ↦ hω x * ((N * l) * ∑ i : Fin 2, B.PMU M t x i * pd i (R.X t) x) *
      Real.sin (Layer.Pres2.phase R.X N l q t x)) volume :=
    (ha.1.mul hsin).integrable_of_hasCompactSupport ha.2.mul_right
  have iB : Integrable (fun x ↦
      advect (B.PMU 1 t) hω x * Real.cos (Layer.Pres2.phase R.X N l q t x)) volume :=
    (hb.1.mul hcos).integrable_of_hasCompactSupport hb.2.mul_right
  have iC : Integrable (fun x ↦ (B.sigma κ * R.b t * (B.nu κ N * l)) * hθ x *
      Real.cos (Layer.Pres2.phase R.X N l q t x)) volume :=
    (hc.1.mul hcos).integrable_of_hasCompactSupport hc.2.mul_right
  have iM : Integrable (fun x ↦
      B.mu t * hω x * Real.cos (Layer.Pres2.phase R.X N l q t x)) volume :=
    (hm.1.mul hcos).integrable_of_hasCompactSupport hm.2.mul_right
  have iD : Integrable (fun x ↦
      hω x * ((N * l) * R.RX t x) * Real.sin (Layer.Pres2.phase R.X N l q t x)) volume :=
    (hd.1.mul hsin).integrable_of_hasCompactSupport hd.2.mul_right
  have e : (fun x ↦ LmodeOm R N l q hθ hω t x) = fun x ↦
      hω x * ((N * l) * ∑ i : Fin 2, B.PMU M t x i * pd i (R.X t) x) *
        Real.sin (Layer.Pres2.phase R.X N l q t x) -
      advect (B.PMU 1 t) hω x * Real.cos (Layer.Pres2.phase R.X N l q t x) +
      (B.sigma κ * R.b t * (B.nu κ N * l)) * hθ x * Real.cos (Layer.Pres2.phase R.X N l q t x) +
      B.mu t * hω x * Real.cos (Layer.Pres2.phase R.X N l q t x) -
      hω x * ((N * l) * R.RX t x) * Real.sin (Layer.Pres2.phase R.X N l q t x) := by
    funext x
    exact corrector_small_N_s_for_2_aux_lmode R N l q hθ hω t x (hX x)
  rw [e]
  have iAB : Integrable (fun x ↦
      hω x * ((N * l) * ∑ i : Fin 2, B.PMU M t x i * pd i (R.X t) x) *
        Real.sin (Layer.Pres2.phase R.X N l q t x) -
      advect (B.PMU 1 t) hω x * Real.cos (Layer.Pres2.phase R.X N l q t x)) volume := iA.sub iB
  have iABC : Integrable (fun x ↦
      hω x * ((N * l) * ∑ i : Fin 2, B.PMU M t x i * pd i (R.X t) x) *
        Real.sin (Layer.Pres2.phase R.X N l q t x) -
      advect (B.PMU 1 t) hω x * Real.cos (Layer.Pres2.phase R.X N l q t x) +
      (B.sigma κ * R.b t * (B.nu κ N * l)) * hθ x * Real.cos (Layer.Pres2.phase R.X N l q t x))
        volume := iAB.add iC
  have iABCM : Integrable (fun x ↦
      hω x * ((N * l) * ∑ i : Fin 2, B.PMU M t x i * pd i (R.X t) x) *
        Real.sin (Layer.Pres2.phase R.X N l q t x) -
      advect (B.PMU 1 t) hω x * Real.cos (Layer.Pres2.phase R.X N l q t x) +
      (B.sigma κ * R.b t * (B.nu κ N * l)) * hθ x * Real.cos (Layer.Pres2.phase R.X N l q t x) +
      B.mu t * hω x * Real.cos (Layer.Pres2.phase R.X N l q t x)) volume := iABC.add iM
  have iAll : Integrable (fun x ↦
      hω x * ((N * l) * ∑ i : Fin 2, B.PMU M t x i * pd i (R.X t) x) *
        Real.sin (Layer.Pres2.phase R.X N l q t x) -
      advect (B.PMU 1 t) hω x * Real.cos (Layer.Pres2.phase R.X N l q t x) +
      (B.sigma κ * R.b t * (B.nu κ N * l)) * hθ x * Real.cos (Layer.Pres2.phase R.X N l q t x) +
      B.mu t * hω x * Real.cos (Layer.Pres2.phase R.X N l q t x) -
      hω x * ((N * l) * R.RX t x) * Real.sin (Layer.Pres2.phase R.X N l q t x))
        volume := iABCM.sub iD
  refine ⟨iAll, ?_⟩
  rw [integral_sub iABCM iD, integral_add iABC iM, integral_add iAB iC, integral_sub iA iB]
  have h5 : ∀ a b c m d : ℝ, |a - b + c + m - d| ≤ |a| + |b| + |c| + |m| + |d| := by
    intro a b c m d
    calc |a - b + c + m - d| ≤ |a - b + c + m| + |d| := abs_sub _ _
      _ ≤ |a - b + c| + |m| + |d| := by gcongr; exact abs_add_le _ _
      _ ≤ |a - b| + |c| + |m| + |d| := by gcongr; exact abs_add_le _ _
      _ ≤ |a| + |b| + |c| + |m| + |d| := by gcongr; exact abs_sub _ _
  exact h5 _ _ _ _ _

end EulerBlowup.Ring.Layer
