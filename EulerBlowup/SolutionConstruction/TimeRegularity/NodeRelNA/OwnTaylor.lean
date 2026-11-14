/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import EulerBlowup.TowerData.CentreWeight

import CAS.CEGA
public import EulerBlowup.Layer.TimeRates.ShearDecomp
public import EulerBlowup.SolutionConstruction.LayerRows.NodeVel.Constants

/-!
# The own and Taylor letters along the wave vector

Helpers for `nodeRelN_deriv_bound`: time rows of the wave vector `ξ_m`
(`nodeRelN_deriv_bound_s_cyl_7_aux_xiRows`), of the own and younger layer velocities at the centre
paired with `ξ_m` (`nodeRelN_deriv_bound_s_cyl_7_aux_ownRows`,
`nodeRelN_deriv_bound_s_cyl_7_aux_youngRows`) and of the own layer term of the normal node equation
(`nodeRelN_deriv_bound_s_cyl_7_aux_ownT`). The own letter puts the own layer term of the parked
phase under `σ² N^(-1+11β/16)` times a power of the row scale
(`nodeRelN_deriv_bound_s_cyl_7_aux_letterOwn`). The Taylor letter fits the Taylor term, at most a
constant times `N^(-9/4) R^i`, into the growing row shape `N^(-1+23β/16) G²`
(`nodeRelN_deriv_bound_s_cyl_7_aux_letterTaylor`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {K : (R2 → ℝ) → R2 → R2}
    {b : Tower.RingBaseParams g}

/-- Binomial convolution of geometric rows: `∑ C(n,i) (A La^i)(B Lb^(n-i)) = A B (La + Lb)^n`. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_geomConv (A B La Lb : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * La ^ i) * (B * Lb ^ (n - i)) =
      A * B * (La + Lb) ^ n := by
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Time rows of the wave vector `ξ_m` from the background time data, of size `N_m rowG P L^j'`. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_xiRows (Cr : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (m : ℕ)
    (hm : 1 ≤ m) (τ : ℝ)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ)) (hKin : T.IsKinOnRing m τ R)
    (K₅ : Layer.S4Const)
    (hH : Layer.RecipeHyp (T.pl.P m) R K₅ (T.pl.N (m - 1)) (Cr (T.pl.P m).β)) (n : ℕ) (L : ℝ)
    (hBg : Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m τ) K₅ n L) (hera : T.pl.tIn m < τ) :
    Layer.FunTimeRows (Icc (T.pl.tIn m) τ) (T.pl.xi m) (n + 1)
      (fun j' ↦
        (T.pl.N m * Layer.rowG 18 (n + 1) * (T.pl.P m).gauge (Cr (T.pl.P m).β)) * L ^ j') := by
  have hξF := Layer.timeRows_kin_ring_s_unq_4_aux_xi (T.pl.P m) R K₅ (T.pl.N (m - 1))
      (Cr (T.pl.P m).β) hH n L hBg
  have hEq : EqOn (T.pl.xiN m) (fun s ↦ R.xiN s) (Icc (T.pl.tIn m) τ) := fun s hs ↦ hKin.xiN_eq s hs
  have hξT : ContDiffOn ℝ ∞ (T.pl.xiN m) (Icc (T.pl.tIn m) τ) := hξF.1.congr hEq
  have hL0 : 0 ≤ L := le_trans (zero_le_one.trans K₅.P_one) hBg.planar.P_le
  have hg0 : 0 ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := zero_le_one.trans (K₅.P_one.trans hH.gauge.P)
  have hrowG : ∀ a ≤ n + 1, Layer.rowG 18 a ≤ Layer.rowG 18 (n + 1) := by
    intro a ha; unfold Layer.rowG
    exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
  have hN0 : 0 ≤ T.pl.N m := by
    have : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    rw [this]; unfold Layer.LayerParams.N; positivity
  have hxiN : Layer.FunTimeRows (Icc (T.pl.tIn m) τ) (T.pl.xiN m) (n + 1)
      (fun j' ↦ Layer.rowG 18 (n + 1) * (T.pl.P m).gauge (Cr (T.pl.P m).β) * L ^ j') := by
    refine ⟨hξT, fun a ha s hs ↦ ?_⟩
    rw [iteratedDerivWithin_congr hEq hs]
    refine (hξF.2 a ha s hs).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hrowG a ha) hg0)
        (pow_nonneg hL0 a)
  have hsm := (Layer.funTimeRows_add_smul hera _ _ (n + 1) _ _ hxiN hxiN (T.pl.N m)).2
  have hfun : (T.pl.xi m) = fun s ↦ T.pl.N m • T.pl.xiN m s := by funext s; rfl
  rw [hfun]
  refine ⟨hsm.1, fun a ha s hs ↦ (hsm.2 a ha s hs).trans (le_of_eq ?_)⟩
  rw [abs_of_nonneg hN0]; ring

/-- `-nodeRel m` is smooth on `[a', b']` with weighted bound `δ₁` for the weights `Lg^l`. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_dBdd (T : Tower.TowerData g κc Pr) (m : ℕ) {a' b' : ℝ}
    (hab : a' < b')
    (htIn : T.pl.tIn m ≤ a') (hbT : b' < T.pl.Tstar)
    (hnode : ContDiffOn ℝ ∞ (T.nodeRel m) (Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar))
    (N : ℕ) (Sz Rt ρ δ₁ Lg : ℝ) (hRt : 0 ≤ Rt) (hLg : 1 ≤ Lg) (hRL : Rt ≤ Lg) (hρ : ρ ≤ δ₁)
    (hSz : Sz ≤ δ₁ * Lg) (hδ : 0 ≤ δ₁)
    (hrows : ∀ j', 1 ≤ j' → j' ≤ N →
      ∀ u ∈ Icc a' b', ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m))
      u‖ ≤ Sz * Rt ^ (j' - 1))
    (h0 : ∀ u ∈ Icc a' b', ‖T.nodeRel m u‖ ≤ ρ) :
    ContDiffOn ℝ ∞ (fun s ↦ -T.nodeRel m s) (Icc a' b') ∧
    ∀ c : Fin 2, Kit.Weight.Bdd δ₁ (fun l ↦ Lg ^ l) N (fun s ↦ (-T.nodeRel m s) c) (Icc a' b') := by
  have hU := uniqueDiffOn_Icc hab
  have hsub : Icc a' b' ⊆ Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar :=
    fun s hs ↦ ⟨mem_Ici.2 (htIn.trans hs.1), mem_Iio.2 (lt_of_le_of_lt hs.2 hbT)⟩
  have hyS : ContDiffOn ℝ ∞ (T.nodeRel m) (Icc a' b') := hnode.mono hsub
  have heS : ContDiffOn ℝ ∞ (fun s ↦ -T.nodeRel m s) (Icc a' b') := hyS.neg
  refine ⟨heS, fun c l hl u hu ↦ ?_⟩
  have h12 : iteratedDerivWithin l (T.nodeRel m) (Ici (T.pl.tIn m)) u =
      iteratedDerivWithin l (T.nodeRel m) (Icc a' b') u := by
    by_cases hlt : T.pl.tIn m < u
    · have hnhds : Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar ∈ 𝓝 u :=
        Filter.inter_mem (Ici_mem_nhds hlt) (Iio_mem_nhds (lt_of_le_of_lt hu.2 hbT))
      have hyu : ContDiffAt ℝ ∞ (T.nodeRel m) u := hnode.contDiffAt hnhds
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _)
          (hyu.of_le (by exact_mod_cast le_top)) (htIn.trans hu.1 : T.pl.tIn m ≤ u),
        iteratedDerivWithin_eq_iteratedDeriv hU (hyu.of_le (by exact_mod_cast le_top)) hu]
    · have hta : T.pl.tIn m = a' := le_antisymm htIn (by linarith [not_lt.mp hlt, hu.1])
      have hua : u = a' := le_antisymm (by linarith [not_lt.mp hlt, hu.1]) hu.1
      apply iteratedDerivWithin_congr_set
      have h1 : Iio b' ∈ 𝓝 u := Iio_mem_nhds (by rw [hua]; exact hab)
      filter_upwards [h1] with z hz
      simp only [eq_iff_iff, mem_Ici, mem_Icc, mem_Iio] at hz ⊢
      constructor
      · intro h; exact ⟨hta ▸ h, hz.le⟩
      · intro h; exact hta ▸ h.1
  have hcomp : iteratedDerivWithin l (fun s ↦ (-T.nodeRel m s) c) (Icc a' b') u =
      -((iteratedDerivWithin l (T.nodeRel m) (Icc a' b') u) c) := by
    have h1 := Layer.timeRows_quad_pres_aux_proj hab _ heS l _ hu c
    rw [← h1]
    have : (fun s ↦ -T.nodeRel m s) = -(T.nodeRel m) := rfl
    rw [this, iteratedDerivWithin_neg]; rfl
  rw [hcomp, abs_neg]
  have hle : |(iteratedDerivWithin l (T.nodeRel m) (Icc a' b') u) c| ≤
      ‖iteratedDerivWithin l (T.nodeRel m) (Icc a' b') u‖ := by
    have := PiLp.norm_apply_le (iteratedDerivWithin l (T.nodeRel m) (Icc a' b') u) c;
        rwa [Real.norm_eq_abs] at this
  refine hle.trans ?_
  rw [← h12]
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · change ‖iteratedDerivWithin 0 (T.nodeRel m) (Ici (T.pl.tIn m)) u‖ ≤ δ₁ * Lg ^ 0
    rw [iteratedDerivWithin_zero, pow_zero, mul_one]; exact (h0 u hu).trans hρ
  · change _ ≤ δ₁ * Lg ^ l
    refine (hrows l hl1 hl u hu).trans ?_
    calc Sz * Rt ^ (l - 1) ≤ (δ₁ * Lg) * Lg ^ (l - 1) := by
          have : Sz * Rt ^ (l - 1) ≤ Sz * Rt ^ (l-1) := le_rfl
          by_cases hS : 0 ≤ Sz
          · exact mul_le_mul hSz (pow_le_pow_left₀ hRt hRL _) (pow_nonneg hRt _) (by positivity)
          · have : Sz * Rt ^ (l - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hS))
                (pow_nonneg hRt _)
            exact this.trans (by positivity)
      _ = δ₁ * Lg ^ l := by
          obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
          simp [pow_succ]; ring

/-- A smooth function on `[a, b]` has rows `M Lg^l` up to order `N` for some `M`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_crudeRows {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f (Icc a b))
    (N : ℕ) (Lg : ℝ) (hLg : 1 ≤ Lg) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ l ≤ N, ∀ s ∈ Icc a b, |iteratedDerivWithin l f (Icc a b) s| ≤
      M * Lg ^ l := by
  have hU := uniqueDiffOn_Icc hab
  have hbd : ∀ l : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ s ∈ Icc a b, |iteratedDerivWithin l f (Icc a b) s| ≤ M := by
    intro l
    have hc : ContinuousOn (iteratedDerivWithin l f (Icc a b)) (Icc a b) :=
      hf.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) hU
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨max M 0, le_max_right _ _, fun s hs ↦ ?_⟩
    have := hM s hs; rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  choose M hM0 hM using hbd
  refine ⟨∑ l ∈ Finset.range (N + 1), M l, Finset.sum_nonneg fun l _ ↦ hM0 l, fun l hl s hs ↦ ?_⟩
  have h1 : M l ≤ ∑ l ∈ Finset.range (N + 1), M l :=
    Finset.single_le_sum (fun i _ ↦ hM0 i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
  have h2 : (1 : ℝ) ≤ Lg ^ l := one_le_pow₀ hLg
  calc |iteratedDerivWithin l f (Icc a b) s| ≤ M l := hM l s hs
    _ ≤ (∑ l ∈ Finset.range (N + 1), M l) * 1 := by rw [mul_one]; exact h1
    _ ≤ (∑ l ∈ Finset.range (N + 1), M l) * Lg ^ l :=
        mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun i _ ↦ hM0 i)

/-- Time rows of the own layer velocity at the centre along the wave vector, `⟨ξ, vLayer(s, 0)⟩`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_ownRows (Kop : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (β Cr' Cg' : ℝ) (hCr' : 0 ≤ Cr')
    (hCg' : 0 ≤ Cg')
    (p : Layer.LayerParams) (hpβ : p.β = β)
    (hthrN : NthrNodeNormalRing g Kop hK Pr β Cr' hCr' χ₀ hχ ≤ p.N)
    (hthrD : NthrDispValRing g Kop hK Pr β Cr' Cg' hCr' hCg' χ₀ hχ
      (Layer.structuredShearTimeRows_ring g Kop hK Pr χ₀ hχ) ≤ p.N)
    {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
    (K₄ : Layer.S4Const) (Nprev : ℝ)
    (hNp : 0 < Nprev)
    (hRH : Layer.RecipeHyp p R K₄ Nprev Cr') (hAmp : Layer.AmpBound p R)
    (hA1 : 1 ≤ B.Aflat) (hκ : 0 ≤ κ)
    (i : ℕ) (L : ℝ) (hBg : Layer.BgTimeDataRing κ p B K₄ i L) (hi : i ≤ p.m0) (hNL : Nprev ≤ L)
    (t₁ bbar : ℝ) (ht₁ : B.tIn + Nprev⁻¹ ≤ t₁) (ht₁τ : t₁ < B.τ) (hb0 : 0 ≤ bbar)
    (hamp : ∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤ bbar * L ^ a)
    (Lg : ℝ) (hLg : 1 ≤ Lg) (hLLg : L + bbar * B.sigma κ ≤ Lg)
    (d : ℝ → R2) (δ δ₁ Cδ : ℝ) (hd : ContDiffOn ℝ ∞ d (Icc t₁ B.τ)) (hδ0 : 0 ≤ δ)
    (hδbox : δ ≤ min (1 / 8) (g.R₀ / 16))
    (hdsup : ∀ s ∈ Icc t₁ B.τ, ‖d s‖ ≤ δ) (hδ01 : δ ≤ δ₁) (hCδ : 1 ≤ Cδ)
    (hδ1C : δ₁ ≤ Cδ * (p.N ^ (-(2 : ℝ) + 4 * p.β) * p.gauge Cg'))
    (hdrows : ∀ a ≤ i + 1, ∀ s ∈ Icc t₁ B.τ, ‖iteratedDerivWithin a d (Icc t₁ B.τ) s‖ ≤ δ₁ * Lg ^ a)
    (hxis : ContDiffOn ℝ ∞ (fun s ↦ R.xi p.N s) (Icc t₁ B.τ))
    (hΩs : ContDiffOn ℝ ∞ (fun s ↦
      R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed s) (Icc t₁ B.τ)) :
    ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
      |iteratedDerivWithin j' (fun s ↦ inner ℝ (R.xi p.N s) (Layer.vLayer Kop Pr p R Nprev χ₀ s 0))
          (Icc t₁ B.τ) t| ≤
        (CNodeNormalRing g Kop hK Pr β Cr' hCr' χ₀ hχ * Real.log p.N ^ CNodeNormalRing g Kop hK Pr β
          Cr' hCr' χ₀ hχ *
          (Real.sqrt κ * p.N * (32 * p.thetaPark)) * p.N ^ (-1 : ℝ)) * Lg ^ j' ∧
      |iteratedDerivWithin j' (fun s ↦ inner ℝ (R.xi p.N s)
            (Layer.vLayer Kop Pr p R Nprev χ₀ s (d s) - Layer.vLayer Kop Pr p R Nprev χ₀ s 0))
              (Icc t₁ B.τ) t| ≤
        ((CDispValRing g Kop hK Pr β Cr' Cg' hCr' hCg' χ₀ hχ
          (Layer.structuredShearTimeRows_ring g Kop hK Pr χ₀ hχ) *
            Real.log p.N ^ CDispValRing g Kop hK Pr β Cr' Cg' hCr' hCg' χ₀ hχ
              (Layer.structuredShearTimeRows_ring g Kop hK Pr χ₀ hχ)) *
          (2 * Cδ) ^ (5 * i + 21) * (δ₁ * p.N ^ (1 - 13 / 8 * p.β)) *
            (Real.sqrt κ * p.N * p.thetaPark)) * Lg ^ j' := by
  intro j' hj' t ht
  have hN0 : 0 < p.N := by unfold Layer.LayerParams.N; positivity
  have hNp' : 0 < Nprev⁻¹ := inv_pos.mpr hNp
  have htIn1 : B.tIn ≤ t₁ := by linarith
  have htE : t ∈ Icc B.tIn B.τ := ⟨htIn1.trans ht.1, ht.2⟩
  have hnu : B.nu κ p.N ≤ Real.sqrt κ * p.N := by
    change p.N * Real.sqrt (κ / B.Aflat) ≤ _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (div_le_self hκ hA1)) hN0.le
  have hnu0 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hgr := hAmp t htE
  have hθ0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hL0 : 0 ≤ L := hNp.le.trans hNL
  have hσ0 : 0 ≤ B.sigma κ := by
    unfold Layer.Background.sigma Layer.NodeBackground.toBackground; positivity
  have hLb0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hpow : (L + bbar * B.sigma κ) ^ j' ≤ Lg ^ j' := pow_le_pow_left₀ hLb0 hLLg j'
  constructor
  · obtain ⟨hCN1, hNsp⟩ := nodeNormalRing_spec g Kop hK Pr β Cr' hCr' χ₀ hχ
    obtain ⟨-, hNrows⟩ := hNsp p hpβ hthrN
    have h1 := hNrows R K₄ Nprev hRH hAmp i L hBg hi hNL t₁ bbar ht₁ ht₁τ hamp j' hj' t ht
    refine h1.trans ?_
    set CC : ℝ := CNodeNormalRing g Kop hK Pr β Cr' hCr' χ₀ hχ * Real.log p.N ^
        CNodeNormalRing g Kop hK Pr β Cr' hCr' χ₀ hχ
    have hlog : 0 ≤ Real.log p.N :=
      Real.log_nonneg (le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hRH.gauge.N_ge)
    have hX : B.nu κ p.N * (R.growth t * p.thetaSeed) ≤ Real.sqrt κ * p.N * (32 * p.thetaPark) :=
      mul_le_mul hnu hgr.2 (mul_nonneg hgr.1 (by positivity))
        (by positivity)
    calc CC * (L + bbar * B.sigma κ) ^ j' *
          (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-1 : ℝ)
        ≤ CC * Lg ^ j' * (Real.sqrt κ * p.N * (32 * p.thetaPark)) * p.N ^ (-1 : ℝ) := by
          gcongr
          exact mul_nonneg hnu0 (mul_nonneg hgr.1
              (by positivity))
      _ = (CC * (Real.sqrt κ * p.N * (32 * p.thetaPark)) * p.N ^ (-1 : ℝ)) * Lg ^ j' := by ring
  · obtain ⟨hCD1, hDsp⟩ := dispValRing_spec g Kop hK Pr β Cr' Cg' hCr' hCg' χ₀ hχ
        (Layer.structuredShearTimeRows_ring g Kop hK Pr χ₀ hχ)
    obtain ⟨-, hDrows⟩ := hDsp p hpβ hthrD
    have hfN : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (R.xi p.N s) (d s)) (Icc t₁ B.τ) := hxis.inner ℝ hd
    obtain ⟨δN, hδN0, hδN⟩ := nodeRelN_deriv_bound_s_cyl_7_aux_crudeRows ht₁τ _ hfN (i + 1) Lg hLg
    obtain ⟨Ωbar, hΩ0, hΩbar⟩ :=
      nodeRelN_deriv_bound_s_cyl_7_aux_crudeRows ht₁τ _ hΩs (i + 1) Lg hLg
    have h2 :=
      (hDrows R K₄ Nprev hRH hAmp i L hBg hi hNL t₁ bbar ht₁ ht₁τ hb0 hamp Lg hLg hLLg d δ δ₁ δN
          Ωbar hd hδ0 hδbox
      hdsup (hδ0.trans hδ01) hδ01 Cδ hCδ hδ1C hdrows hδN0 hδN hΩ0 hΩbar j' hj' t ht).1
    refine h2.trans ?_
    set CD : ℝ := CDispValRing g Kop hK Pr β Cr' Cg' hCr' hCg' χ₀ hχ
        (Layer.structuredShearTimeRows_ring g Kop hK Pr χ₀ hχ) *
      Real.log p.N ^ CDispValRing g Kop hK Pr β Cr' Cg' hCr' hCg' χ₀ hχ
        (Layer.structuredShearTimeRows_ring g Kop hK Pr χ₀ hχ)
    have hlog : 0 ≤ Real.log p.N :=
      Real.log_nonneg (le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hRH.gauge.N_ge)
    have hδ10 : 0 ≤ δ₁ := hδ0.trans hδ01
    have hX : B.nu κ p.N * p.thetaPark ≤ Real.sqrt κ * p.N * p.thetaPark :=
      mul_le_mul_of_nonneg_right hnu hθ0
    calc Lg ^ j' * (CD * (2 * Cδ) ^ (5 * i + 21) * (δ₁ * p.N ^ (1 - 13 / 8 * p.β)) *
        (B.nu κ p.N * p.thetaPark))
        ≤ Lg ^ j' * (CD * (2 * Cδ) ^ (5 * i + 21) * (δ₁ * p.N ^ (1 - 13 / 8 * p.β)) *
          (Real.sqrt κ * p.N * p.thetaPark)) := by
          gcongr
      _ = _ := by ring

/-- Time rows of a younger layer velocity at the centre paired with `ξ_m`, from the rows of `ξ_m`
and of the layer. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_youngRows (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j l : ℕ) (hl : 1 ≤ l) (L Ls Ls' Lv Lv' : ℝ)
    (hrec : LayerTimeRowsRing Cr Cg K hK χ₀ hχ T j l L Ls Ls' Lv Lv') (hcap : j ≤ (T.pl.P l).m0)
    (hLs : 0 ≤ Ls) (hLs' : 0 ≤ Ls') (hLv : 0 ≤ Lv) (hLv' : 0 ≤ Lv') {a' b' : ℝ} (hab : a' < b')
    (hwin : Icc a' b' ⊆ Ioo (T.pl.tIn l) T.pl.Tstar)
    (m : ℕ) (Ξ Lx : ℝ) (hΞ : 0 ≤ Ξ) (hLx : 0 ≤ Lx)
    (hξ : Layer.FunTimeRows (Icc a' b') (T.pl.xi m) (j + 1) (fun i ↦ Ξ * Lx ^ i)) :
    Layer.FunTimeRows (Icc a' b') (fun s ↦
      inner ℝ (T.pl.xi m s) (T.cwt l s • T.pl.uL l s 0)) (j + 1)
      (fun i ↦ Ξ * max Lv (Ls' * Lv') * (Lx + max Ls Ls') ^ i) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hU := uniqueDiffOn_Icc hab
  have htIn0 : 0 ≤ T.pl.tIn l := by
    change 0 ≤ T.pl.t (l - 1); rw [← hSF.t_zero]; exact hSF.t_strictMono.monotone (Nat.zero_le _)
  set V : ℝ → R2 := fun s ↦ T.cwt l s • T.pl.uL l s 0 with hV
  have hcwt : ContDiff ℝ ∞ (fun s ↦ T.cwt l s) := by
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    simp only [Tower.TowerData.cwt_succ_eq]; exact T.chiK_contDiff l'
  have hVat : ∀ s ∈ Icc a' b', ContDiffAt ℝ ∞ V s := by
    intro s hs
    exact (hcwt.contDiffAt).smul
        (nodeVelW2_prefix_uL_contDiffAt NStar Cr Cg K hK χ₀ hχ η T hT hΘ l hl s (hwin hs))
  have hVs : ContDiffOn ℝ ∞ V (Icc a' b') := fun s hs ↦ (hVat s hs).contDiffWithinAt
  have hVrows : Layer.FunTimeRows (Icc a' b') V (j + 1) (fun i ↦
      max Lv (Ls' * Lv') * (max Ls Ls') ^ i) := by
    refine ⟨hVs, fun i hi s hs ↦ ?_⟩
    have hs' := hwin hs
    have hsT : s ∈ Ico 0 T.pl.Tstar := ⟨htIn0.trans hs'.1.le, hs'.2⟩
    have h1 : iteratedDerivWithin i V (Icc a' b') s = iteratedDerivWithin i V (Ici 0) s := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hU ((hVat s hs).of_le (by exact_mod_cast le_top)) hs,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _)
          ((hVat s hs).of_le (by exact_mod_cast le_top)) (mem_Ici.2 hsT.1)]
    rw [h1]
    have hnv := hrec.nodeVel hcap i hi s hsT hs'.1
    have hM0 : 0 ≤ max Ls Ls' := hLs.trans (le_max_left _ _)
    rcases le_or_gt (T.pl.t l) s with hpk | hgr
    · calc ‖iteratedDerivWithin i V (Ici 0) s‖ ≤ Ls ^ i * Lv := hnv.1 hpk
        _ ≤ (max Ls Ls') ^ i * max Lv (Ls' * Lv') :=
            mul_le_mul (pow_le_pow_left₀ hLs (le_max_left _ _) _) (le_max_left _ _) hLv
              (pow_nonneg hM0 _)
        _ = max Lv (Ls' * Lv') * (max Ls Ls') ^ i := mul_comm _ _
    · calc ‖iteratedDerivWithin i V (Ici 0) s‖ ≤ Ls' ^ (i + 1) * Lv' := hnv.2 hgr
        _ = Ls' ^ i * (Ls' * Lv') := by rw [pow_succ]; ring
        _ ≤ (max Ls Ls') ^ i * max Lv (Ls' * Lv') :=
            mul_le_mul (pow_le_pow_left₀ hLs' (le_max_right _ _) _) (le_max_right _ _)
              (mul_nonneg hLs' hLv') (pow_nonneg hM0 _)
        _ = max Lv (Ls' * Lv') * (max Ls Ls') ^ i := mul_comm _ _
  have hB := Layer.funTimeRows_bilinear hab (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ) _ _ (j + 1) _ _
    (fun n ↦ by positivity) hξ hVrows
  refine ⟨hB.1, fun n hn s hs ↦ (hB.2 n hn s hs).trans ?_⟩
  have hin : ‖(innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ)‖ ≤ 1 := norm_innerSL_le ℝ
  have hsum : ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * (Ξ * Lx ^ i) * (max Lv (Ls' * Lv') * (max Ls Ls') ^ (n - i)) =
      Ξ * max Lv (Ls' * Lv') * (Lx + max Ls Ls') ^ n :=
    nodeRelN_deriv_bound_s_cyl_7_aux_geomConv Ξ (max Lv (Ls' * Lv')) Lx (max Ls Ls') n
  change ‖(innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ)‖ * _ ≤ _
  rw [hsum]
  have h0 : 0 ≤ Ξ * max Lv (Ls' * Lv') * (Lx + max Ls Ls') ^ n := by positivity
  calc _ ≤ 1 * (Ξ * max Lv (Ls' * Lv') * (Lx + max Ls Ls') ^ n) := mul_le_mul_of_nonneg_right hin h0
    _ = _ := one_mul _

/-- Rows `δ₁ Lg^l` of `-nodeRel m` from its graded rows `Sz Rt^(j'-1)` and a bound `ρ` on its
size. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_dBddV (T : Tower.TowerData g κc Pr) (m : ℕ) {a' b' : ℝ}
    (hab : a' < b')
    (htIn : T.pl.tIn m ≤ a') (hbT : b' < T.pl.Tstar)
    (hnode : ContDiffOn ℝ ∞ (T.nodeRel m) (Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar))
    (N : ℕ) (Sz Rt ρ δ₁ Lg : ℝ) (hRt : 0 ≤ Rt) (hLg : 1 ≤ Lg) (hRL : Rt ≤ Lg) (hρ : ρ ≤ δ₁)
    (hSz : Sz ≤ δ₁ * Lg)
    (hrows : ∀ j', 1 ≤ j' → j' ≤ N →
      ∀ u ∈ Icc a' b', ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m))
      u‖ ≤ Sz * Rt ^ (j' - 1))
    (h0 : ∀ u ∈ Icc a' b', ‖T.nodeRel m u‖ ≤ ρ) :
    ∀ l ≤ N, ∀ u ∈ Icc a' b', ‖iteratedDerivWithin l (fun s ↦ -T.nodeRel m s) (Icc a' b') u‖ ≤
      δ₁ * Lg ^ l := by
  have hδ : 0 ≤ δ₁ := (norm_nonneg _).trans ((h0 a' ⟨le_rfl, hab.le⟩).trans hρ)
  intro l hl u hu
  obtain ⟨_, _⟩ := nodeRelN_deriv_bound_s_cyl_7_aux_dBdd T m hab htIn hbT hnode N Sz Rt ρ δ₁
      (2 * Lg) hRt (by linarith) (by linarith)
    hρ (by nlinarith) hδ hrows h0
  have hU := uniqueDiffOn_Icc hab
  have h12 : iteratedDerivWithin l (T.nodeRel m) (Ici (T.pl.tIn m)) u =
      iteratedDerivWithin l (T.nodeRel m) (Icc a' b') u := by
    by_cases hlt : T.pl.tIn m < u
    · have hnhds : Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar ∈ 𝓝 u :=
        Filter.inter_mem (Ici_mem_nhds hlt) (Iio_mem_nhds (lt_of_le_of_lt hu.2 hbT))
      have hyu : ContDiffAt ℝ ∞ (T.nodeRel m) u := hnode.contDiffAt hnhds
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _)
          (hyu.of_le (by exact_mod_cast le_top)) (htIn.trans hu.1 : T.pl.tIn m ≤ u),
        iteratedDerivWithin_eq_iteratedDeriv hU (hyu.of_le (by exact_mod_cast le_top)) hu]
    · have hta : T.pl.tIn m = a' := le_antisymm htIn (by linarith [not_lt.mp hlt, hu.1])
      have hua : u = a' := le_antisymm (by linarith [not_lt.mp hlt, hu.1]) hu.1
      apply iteratedDerivWithin_congr_set
      have h1 : Iio b' ∈ 𝓝 u := Iio_mem_nhds (by rw [hua]; exact hab)
      filter_upwards [h1] with z hz
      simp only [eq_iff_iff, mem_Ici, mem_Icc, mem_Iio] at hz ⊢
      exact ⟨fun h ↦ ⟨hta ▸ h, hz.le⟩, fun h ↦ hta ▸ h.1⟩
  have hneg : iteratedDerivWithin l (fun s ↦ -T.nodeRel m s) (Icc a' b') u =
      -iteratedDerivWithin l (T.nodeRel m) (Icc a' b') u := by
    have : (fun s ↦ -T.nodeRel m s) = -(T.nodeRel m) := rfl
    rw [this, iteratedDerivWithin_neg]
  rw [hneg, norm_neg, ← h12]
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · rw [iteratedDerivWithin_zero, pow_zero, mul_one]; exact (h0 u hu).trans hρ
  · refine (hrows l hl1 hl u hu).trans ?_
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    by_cases hS : 0 ≤ Sz
    · calc Sz * Rt ^ l' ≤ (δ₁ * Lg) * Lg ^ l' := mul_le_mul hSz (pow_le_pow_left₀ hRt hRL _)
            (pow_nonneg hRt _) (by positivity)
        _ = δ₁ * Lg ^ (l' + 1) := by ring
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hS)) (pow_nonneg hRt _))
          (by positivity)

/-- Time rows pass to a function equal on the interval. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_rowsCongr {a b : ℝ} {f f' : ℝ → ℝ} {n : ℕ} {c : ℕ → ℝ}
    (h : Layer.FunTimeRows (Icc a b) f n c) (heq : EqOn f' f (Icc a b)) :
      Layer.FunTimeRows (Icc a b) f' n c := by
  refine ⟨h.1.congr heq, fun i hi t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr heq ht]; exact h.2 i hi t ht

/-- Time rows of the own layer term of the normal node equation on the tower. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_ownT (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j m : ℕ) (hm : 1 ≤ m) (hcap : j ≤ (T.pl.P m).m0)
    (hthrN : NthrNodeNormalRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0) (le_max_right _ _)
      χ₀ hχ ≤ (T.pl.P m).N)
    (hthrD : NthrDispValRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
      (max (Cg (T.pl.P m).β) 0) (le_max_right _ _) (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) ≤ (T.pl.P m).N)
    (τ' : ℝ) (hτ' : τ' ∈ Ioo (T.pl.tIn m) T.pl.Tstar) (k₂ : ℕ) (hk₂ : 2 ≤ k₂) (hmk₂ : m ≤ k₂)
    (hτk₂ : τ' ≤ T.pl.t k₂)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ')) (hKin : T.IsKinOnRing m τ' R)
    (K₄ : Layer.S4Const)
    (hRH : Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β))
    (hAmp : Layer.AmpBound (T.pl.P m) R)
    (L : ℝ) (hBg : Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m τ') K₄ j L)
    (hNL : T.pl.N (m - 1) ≤ L)
    (hNp : 0 < T.pl.N (m - 1))
    (t₁ bbar : ℝ) (ht₁ : T.pl.tIn m + (T.pl.N (m - 1))⁻¹ ≤ t₁) (ht₁τ : t₁ < τ') (hb0 : 0 ≤ bbar)
    (hamp : ∀ a ≤ j, ∀ s ∈ Icc t₁ τ',
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ τ') s‖ ≤ bbar * L ^ a)
    (Lg : ℝ) (hLg : 1 ≤ Lg) (hLLg : L + bbar * (T.nbg m τ').sigma κc ≤ Lg)
    (δ₁ Cδ : ℝ) (hCδ : 1 ≤ Cδ)
    (hδ1C : δ₁ ≤ Cδ * ((T.pl.P m).N ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) *
      (T.pl.P m).gauge (max (Cg (T.pl.P m).β) 0)))
    (hρδ : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤ δ₁)
    (hbox : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤ min (1 / 8) (g.R₀ / 16))
    (hdrows : ∀ a ≤ j + 1, ∀ s ∈ Icc t₁ τ',
      ‖iteratedDerivWithin a (fun s ↦ -T.nodeRel m s) (Icc t₁ τ') s‖ ≤ δ₁ * Lg ^ a)
    (Cw Lw : ℝ) (hCw : 0 ≤ Cw) (hLw : 0 ≤ Lw)
    (hcw : Layer.FunTimeRows (Icc t₁ τ') (fun s ↦ T.cwt m s) (j + 1) (fun a ↦ Cw * Lw ^ a)) :
    Layer.FunTimeRows (Icc t₁ τ') (fun s ↦
      T.cwt m s * inner ℝ (T.pl.xi m s) (T.pl.uL m s 0)) (j + 1)
      (fun a ↦ Cw *
        ((CNodeNormalRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
          (le_max_right _ _) χ₀ hχ *
            Real.log (T.pl.P m).N ^ CNodeNormalRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
              (le_max_right _ _) χ₀ hχ *
            (Real.sqrt κc * (T.pl.P m).N * (32 * (T.pl.P m).thetaPark)) * (T.pl.P m).N ^ (-1 : ℝ)) +
         ((CDispValRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0) (max (Cg (T.pl.P m).β) 0)
           (le_max_right _ _) (le_max_right _ _) χ₀ hχ
           (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) *
              Real.log (T.pl.P m).N ^ CDispValRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
                (max (Cg (T.pl.P m).β) 0) (le_max_right _ _) (le_max_right _ _) χ₀ hχ
                (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ)) *
            (2 * Cδ) ^ (5 * j + 21) * (δ₁ * (T.pl.P m).N ^ (1 - 13 / 8 * (T.pl.P m).β)) *
              (Real.sqrt κc * (T.pl.P m).N * (T.pl.P m).thetaPark))) *
        (Lw + Lg) ^ a) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hNp' : 0 < (T.pl.N (m - 1))⁻¹ := inv_pos.mpr hNp
  have htIn1 : T.pl.tIn m < t₁ := by linarith
  have hsubE : Icc t₁ τ' ⊆ Icc (T.pl.tIn m) τ' := Icc_subset_Icc htIn1.le le_rfl
  have hsubI : Icc t₁ τ' ⊆ Ioo (T.pl.tIn m) T.pl.Tstar :=
    fun s hs ↦ ⟨htIn1.trans_le hs.1, lt_of_le_of_lt hs.2 hτ'.2⟩
  have hpN : T.pl.N m = (T.pl.P m).N := by
    change (if m = 0 then T.pl.base.N0 else (T.pl.P m).N) = _; rw [ite_eq_right (by omega)]
  have hCr0 : 0 ≤ Cr (T.pl.P m).β := (hΘ.cr0 (T.pl.P m).β (T.pl.P m).β_pos).le
  have hmaxr : max (Cr (T.pl.P m).β) 0 = Cr (T.pl.P m).β := max_eq_left hCr0
  have hRH' : Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (max (Cr (T.pl.P m).β) 0) := by
    rw [hmaxr]; exact hRH
  obtain ⟨R'', hKin'', -, -, huL, -⟩ :=
    nodeVelW2_prefix_realisedAt NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm τ' hτ'
  have hcongr := Tower.layerR_congr_of_isKinOnRing K T m τ' (T.pl.N (m - 1)) χ₀ R'' R hKin'' hKin
  have huLR : ∀ s ∈ Icc (T.pl.tIn m) τ', ∀ x, T.pl.uL m s x =
      Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s (x - T.nodeRel m s) := by
    grind
  have hxi : ∀ s ∈ Icc (T.pl.tIn m) τ', T.pl.xi m s = R.xi (T.pl.P m).N s := by
    intro s hs; rw [Tower.K0b_xi_eq T m τ' R hKin s hs, hpN]
  obtain ⟨-, -, hξNs, -, _, _⟩ :=
    fanBridge_kin_facts NStar Cr Cg K hK χ₀ hχ η T hT hΘ.core m k₂ hm hmk₂ (T.pl.t k₂)
    ⟨le_rfl, hSF.t_strictMono.monotone (Nat.le_succ _)⟩
  have hxis : ContDiffOn ℝ ∞ (fun s ↦ R.xi (T.pl.P m).N s) (Icc t₁ τ') := by
    have h1 : ContDiffOn ℝ ∞ (T.pl.xi m) (Icc t₁ τ') := by
      change ContDiffOn ℝ ∞ (fun s ↦ T.pl.N m • T.pl.xiN m s) _
      exact (hξNs.mono (Icc_subset_Icc htIn1.le hτk₂)).const_smul (T.pl.N m)
    exact h1.congr fun s hs ↦ (hxi s (hsubE hs)).symm
  obtain ⟨thr4, Kc', hKc', hNring⟩ := hΘ.nring
  obtain ⟨-, -, hcut⟩ := fanBridge_layer_cut NStar Cr Cg thr4 Kc' hKc' hNring hΘ.cg K hK
      χ₀ hχ η hΘ.cutR
    T hT hΘ m hm k₂ hk₂ hmk₂
  have hnodeS : ContDiffOn ℝ ∞ (T.nodeRel m) (Icc t₁ τ') := fun s hs ↦
    (nodeVelW2_prefix_nodeRel_contDiffAt NStar Cr Cg T hT hΘ m s (hsubI hs)).contDiffWithinAt
  have hnodeHP : ∀ s ∈ Icc t₁ τ', T.nodeRel m s ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro s hs
    have hd := nodeVelW2_prefix_dist1 NStar Cr Cg T hT m hm s ⟨(hsubE hs).1, (hsubI hs).2⟩
    have h1 : |(T.nodeRel m s) 1| ≤ ‖T.nodeRel m s‖ := by
      have := PiLp.norm_apply_le (T.nodeRel m s) 1; rwa [Real.norm_eq_abs] at this
    have hb : ‖T.nodeRel m s‖ ≤ g.R₀ / 16 := (hd.trans hbox).trans (min_le_right _ _)
    change -(3 * g.r₀ / 4) < (T.nodeRel m s) 1
    have := (abs_le.mp (h1.trans hb)).1; have := g.R₀_le; have := g.r₀_pos; linarith
  have hF1c : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦
      Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s 0 c) (Icc t₁ τ') := by
    intro c
    have h1 : ContDiffOn ℝ ∞ (fun s ↦
        (fun z : ℝ × R2 ↦ if T.pl.tIn m ≤ z.1 then T.pl.uL m z.1 z.2 c else 0) (s, T.nodeRel m s))
        (Icc t₁ τ') :=
      (hcut c).comp (contDiffOn_id.prodMk hnodeS) fun s hs ↦
        ⟨show s ≤ T.pl.t k₂ from hs.2.trans hτk₂, hnodeHP s hs⟩
    refine h1.congr fun s hs ↦ ?_
    change Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s 0 c =
        (if T.pl.tIn m ≤ s then T.pl.uL m s (T.nodeRel m s) c else 0)
    rw [ite_eq_left (hsubE hs).1, huLR s (hsubE hs), sub_self]
  have hF1v : ContDiffOn ℝ ∞ (fun s ↦ Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s 0)
      (Icc t₁ τ') := contDiffOn_euclidean.2 hF1c
  have hF1 : ContDiffOn ℝ ∞ (fun s ↦
      inner ℝ (R.xi (T.pl.P m).N s) (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s 0))
      (Icc t₁ τ') := hxis.inner ℝ hF1v
  have hFtot : ContDiffOn ℝ ∞ (fun s ↦
      inner ℝ (R.xi (T.pl.P m).N s)
      (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s (-T.nodeRel m s))) (Icc t₁ τ') := by
    have h1 : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (T.pl.xi m s) (T.pl.uL m s 0)) (Icc t₁ τ') := by
      intro s hs
      have hξa : ContDiffAt ℝ ∞ (T.pl.xi m) s := by
        have h2 : ContDiffOn ℝ ∞ (T.pl.xi m) (Icc (T.pl.tIn m) (T.pl.t k₂)) :=
          hξNs.const_smul (T.pl.N m)
        by_cases hlt : s < T.pl.t k₂
        · exact h2.contDiffAt (Icc_mem_nhds (hsubI hs).1 hlt)
        · have hs' : s < T.pl.t (k₂ + 1) := lt_of_le_of_lt (hs.2.trans hτk₂)
              (hSF.t_strictMono (Nat.lt_succ_self _))
          obtain ⟨-, -, hξNs', -, -, -⟩ :=
            fanBridge_kin_facts NStar Cr Cg K hK χ₀ hχ η T hT hΘ.core m (k₂ + 1) hm (by omega)
            (T.pl.t (k₂ + 1)) ⟨le_rfl, hSF.t_strictMono.monotone (Nat.le_succ _)⟩
          have h3 : ContDiffOn ℝ ∞ (T.pl.xi m) (Icc (T.pl.tIn m) (T.pl.t (k₂ + 1))) :=
            hξNs'.const_smul (T.pl.N m)
          exact h3.contDiffAt (Icc_mem_nhds (hsubI hs).1 hs')
      exact (hξa.inner ℝ (nodeVelW2_prefix_uL_contDiffAt NStar Cr Cg K hK χ₀ hχ η T hT
          hΘ m hm s (hsubI hs))).contDiffWithinAt
    refine h1.congr fun s hs ↦ ?_
    show inner ℝ (R.xi (T.pl.P m).N s) _ = inner ℝ (T.pl.xi m s) (T.pl.uL m s 0)
    rw [hxi s (hsubE hs), huLR s (hsubE hs), zero_sub]
  have hF2 : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (R.xi (T.pl.P m).N s)
      (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s (-T.nodeRel m s) -
        Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s 0)) (Icc t₁ τ') := by
    refine (hFtot.sub hF1).congr fun s _ ↦ ?_
    simp only [inner_sub_right]
  have hΩT : ContDiffOn ℝ ∞ (T.pl.Omega m) (Icc t₁ τ') := fun s hs ↦
    (nodeVelW2_prefix_xiOffset_Omega_contDiffAt NStar Cr Cg K hK χ₀ hχ η T hT
      hΘ m hm s (hsubI hs)).2.contDiffWithinAt
  have himu : ContDiffOn ℝ ∞ (T.nbg m τ').imu (Icc (T.pl.tIn m) τ') := by
    have hmuS : ContDiffOn ℝ ∞ (T.nbg m τ').mu (Icc (T.nbg m τ').tIn (T.nbg m τ').τ) := hBg.smoothMu
    have hμc : ContinuousOn (T.nbg m τ').mu (Icc (T.nbg m τ').tIn (T.nbg m τ').τ) :=
      hmuS.continuousOn
    refine Kit.linearODE_contDiffOn (fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) (T.nbg m τ').mu _ _ contDiffOn_const
        hmuS (T.nbg m τ').imu (fun u _ ↦ ?_)
    simpa using Layer.Rtil_prop_aux_imu (T.nbg m τ') hμc u
  have hΩs : ContDiffOn ℝ ∞ (fun s ↦
      R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1))) (T.pl.P m).thetaSeed s)
      (Icc t₁ τ') := by
    have h1 : ContDiffOn ℝ ∞ (fun s ↦
        Tower.TowerData.sgnAmp * Real.exp ((T.nbg m τ').imu s) * T.pl.Omega m s) (Icc t₁ τ') :=
      (contDiffOn_const.mul (himu.mono hsubE).exp).mul hΩT
    refine h1.congr fun s hs ↦ ?_
    exact nodeVelW2_prefix_Omega_dict NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm τ' hτ' R
        hKin s (hsubE hs)
  have hA1' : 1 ≤ (T.nbg m τ').Aflat := hRH.gauge.Aflat.1
  have hNL' : T.pl.N (m - 1) ≤ L := hNL
  have hdS : ContDiffOn ℝ ∞ (fun s ↦ -T.nodeRel m s) (Icc t₁ τ') := hnodeS.neg
  have hdsup : ∀ s ∈ Icc t₁ τ', ‖-T.nodeRel m s‖ ≤
      T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m := by
    intro s hs; rw [norm_neg]
    exact nodeVelW2_prefix_dist1 NStar Cr Cg T hT m hm s ⟨(hsubE hs).1, (hsubI hs).2⟩
  have hρ0 : 0 ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m :=
    (norm_nonneg _).trans (hdsup t₁ ⟨le_rfl, ht₁τ.le⟩)
  have hown := nodeRelN_deriv_bound_s_cyl_7_aux_ownRows (Pr := Pr) K hK χ₀ hχ (T.pl.P m).β
      (max (Cr (T.pl.P m).β) 0) (max (Cg (T.pl.P m).β) 0) (le_max_right _ _) (le_max_right _ _)
    (T.pl.P m) rfl hthrN hthrD R K₄ (T.pl.N (m - 1)) hNp hRH' hAmp hA1' hT.kpos.le j L hBg hcap hNL'
      t₁ bbar ht₁ ht₁τ hb0 hamp Lg hLg hLLg
    (fun s ↦ -T.nodeRel m s) _ δ₁ Cδ hdS hρ0 hbox hdsup hρδ hCδ hδ1C hdrows hxis hΩs
  set AN : ℝ := CNodeNormalRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
      (le_max_right _ _) χ₀ hχ *
      Real.log (T.pl.P m).N ^ CNodeNormalRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
        (le_max_right _ _) χ₀ hχ *
      (Real.sqrt κc * (T.pl.P m).N * (32 * (T.pl.P m).thetaPark)) * (T.pl.P m).N ^ (-1 : ℝ) with hAN
  set AD : ℝ :=
    (CDispValRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0) (max (Cg (T.pl.P m).β) 0)
        (le_max_right _ _) (le_max_right _ _) χ₀ hχ
        (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) *
        Real.log (T.pl.P m).N ^ CDispValRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
          (max (Cg (T.pl.P m).β) 0) (le_max_right _ _) (le_max_right _ _) χ₀ hχ
          (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ)) *
      (2 * Cδ) ^ (5 * j + 21) * (δ₁ * (T.pl.P m).N ^ (1 - 13 / 8 * (T.pl.P m).β)) *
        (Real.sqrt κc * (T.pl.P m).N * (T.pl.P m).thetaPark) with hAD
  have hAN0 : 0 ≤ AN :=
    le_trans (abs_nonneg _) ((hown 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩).1.trans
        (by rw [pow_zero, mul_one]))
  have hAD0 : 0 ≤ AD :=
    le_trans (abs_nonneg _) ((hown 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩).2.trans
        (by rw [pow_zero, mul_one]))
  have hR1 : Layer.FunTimeRows (Icc t₁ τ') (fun s ↦
      inner ℝ (R.xi (T.pl.P m).N s)
        (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s 0)) (j + 1)
      (fun a ↦ AN * Lg ^ a) := ⟨hF1, fun a ha s hs ↦ by
        rw [Real.norm_eq_abs]; exact (hown a ha s hs).1⟩
  have hR2 : Layer.FunTimeRows (Icc t₁ τ') (fun s ↦ inner ℝ (R.xi (T.pl.P m).N s)
      (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s (-T.nodeRel m s) -
        Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s 0)) (j + 1)
      (fun a ↦ AD * Lg ^ a) := ⟨hF2, fun a ha s hs ↦ by
        rw [Real.norm_eq_abs]; exact (hown a ha s hs).2⟩
  have hR12 := (Layer.funTimeRows_add_smul ht₁τ _ _ (j + 1) _ _ hR1 hR2 1).1
  have hR12' : Layer.FunTimeRows (Icc t₁ τ') (fun s ↦ inner ℝ (T.pl.xi m s) (T.pl.uL m s 0)) (j + 1)
      (fun a ↦ (AN + AD) * Lg ^ a) := by
    refine ⟨?_, fun a ha s hs ↦ ?_⟩
    · refine hR12.1.congr fun s hs ↦ ?_
      change inner ℝ (T.pl.xi m s) (T.pl.uL m s 0) =
          inner ℝ (R.xi (T.pl.P m).N s) (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s 0) +
          inner ℝ (R.xi (T.pl.P m).N s)
            (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s (-T.nodeRel m s) -
            Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s 0)
      rw [hxi s (hsubE hs), huLR s (hsubE hs), zero_sub, ← inner_add_right]; congr 1; abel
    · have heq : EqOn (fun s ↦ inner ℝ (T.pl.xi m s) (T.pl.uL m s 0))
          (fun s ↦ inner ℝ (R.xi (T.pl.P m).N s)
            (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s 0) +
            inner ℝ (R.xi (T.pl.P m).N s)
              (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s (-T.nodeRel m s) -
              Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s 0)) (Icc t₁ τ') := by
        intro s hs
        change inner ℝ (T.pl.xi m s) (T.pl.uL m s 0) =
            inner ℝ (R.xi (T.pl.P m).N s) (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s 0) +
          inner ℝ (R.xi (T.pl.P m).N s)
            (Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s (-T.nodeRel m s) -
            Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s 0)
        rw [hxi s (hsubE hs), huLR s (hsubE hs), zero_sub, ← inner_add_right]; congr 1; abel
      rw [iteratedDerivWithin_congr heq hs]
      refine (hR12.2 a ha s hs).trans (le_of_eq ?_); ring
  have hB := Layer.funTimeRows_bilinear ht₁τ (ContinuousLinearMap.mul ℝ ℝ) _ _ (j + 1) _ _
    (fun n ↦ by positivity) hcw hR12'
  refine ⟨hB.1, fun n hn s hs ↦ (hB.2 n hn s hs).trans ?_⟩
  have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have hsum := nodeRelN_deriv_bound_s_cyl_7_aux_geomConv Cw (AN + AD) Lw Lg n
  change ‖ContinuousLinearMap.mul ℝ ℝ‖ * _ ≤ _
  rw [hsum]
  have h0 : 0 ≤ Cw * (AN + AD) * (Lw + Lg) ^ n := by positivity
  calc _ ≤ 1 * (Cw * (AN + AD) * (Lw + Lg) ^ n) := mul_le_mul_of_nonneg_right hmul h0
    _ = _ := by rw [one_mul, hAN, hAD]

/-- If `Φ' = G` and `G` has rows `c`, then `|Φ^(j')| ≤ c (j' - 1)` for `1 ≤ j' ≤ N + 1`. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_phiRowsAt (Φ G : ℝ → ℝ) {tIn t b' : ℝ}
    (htIn : tIn ≤ t) (htb : t < b')
    (hΦat : tIn < t → ContDiffAt ℝ ∞ Φ t)
    (hder : ∀ s ∈ Icc t b', HasDerivWithinAt Φ (G s) (Ici tIn) s)
    (N : ℕ) (c : ℕ → ℝ) (hG : Layer.FunTimeRows (Icc t b') G N c) :
    ∀ j', 1 ≤ j' → j' ≤ N + 1 → |iteratedDerivWithin j' Φ (Ici tIn) t| ≤ c (j' - 1) := by
  intro j' hj1 hjN
  have hU := uniqueDiffOn_Icc htb
  have ht : t ∈ Icc t b' := ⟨le_rfl, htb.le⟩
  have hdW : ∀ s ∈ Icc t b', derivWithin Φ (Icc t b') s = G s := fun s hs ↦
    ((hder s hs).mono (fun z hz ↦ mem_Ici.2 (htIn.trans hz.1))).derivWithin (hU s hs)
  have h1 : iteratedDerivWithin j' Φ (Ici tIn) t = iteratedDerivWithin j' Φ (Icc t b') t := by
    by_cases hlt : tIn < t
    · have hΦ := (hΦat hlt).of_le (by exact_mod_cast le_top : ((j' : ℕ) : WithTop ℕ∞) ≤ _)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _) hΦ (mem_Ici.2 htIn),
          iteratedDerivWithin_eq_iteratedDeriv hU hΦ ht]
    · have heq : tIn = t := le_antisymm htIn (not_lt.mp hlt)
      apply iteratedDerivWithin_congr_set
      filter_upwards [Iio_mem_nhds htb] with z hz
      simp only [eq_iff_iff, mem_Ici, mem_Icc, mem_Iio] at hz ⊢
      exact ⟨fun h ↦ ⟨heq ▸ h, hz.le⟩, fun h ↦ heq ▸ h.1⟩
  obtain ⟨i, rfl⟩ : ∃ i, j' = i + 1 := ⟨j' - 1, by omega⟩
  rw [h1, iteratedDerivWithin_succ', iteratedDerivWithin_congr (f := derivWithin Φ (Icc t b'))
      (g := G) (fun s hs ↦ hdW s hs) ht]
  simp only [Nat.add_sub_cancel]
  have := hG.2 i (by omega) t ht
  rwa [Real.norm_eq_abs] at this

/-- Time rows of a finite sum are the sums of the rows. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_rowsSum {a b : ℝ} (hab : a < b) {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (n : ℕ)
    (c : ι → ℕ → ℝ) (h : ∀ i ∈ s, Layer.FunTimeRows (Icc a b) (f i) n (c i)) :
    Layer.FunTimeRows (Icc a b) (fun t ↦ ∑ i ∈ s, f i t) n (fun l ↦ ∑ i ∈ s, c i l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using contDiffOn_const, fun l _ t _ ↦ ?_⟩
    simp
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self _ _)
    have h2 := ih fun i' hi' ↦ h i' (Finset.mem_insert_of_mem hi')
    have h12 := (Layer.funTimeRows_add_smul hab _ _ n _ _ h1 h2 1).1
    refine ⟨h12.1.congr fun t _ ↦ by simp [Finset.sum_insert hi], fun l hl t ht ↦ ?_⟩
    have heq : EqOn (fun t ↦ ∑ i' ∈ insert i s, f i' t) (fun t ↦ f i t + ∑ i' ∈ s, f i' t)
        (Icc a b) := fun t _ ↦ by
      grind
    rw [iteratedDerivWithin_congr heq ht]
    change _ ≤ ∑ i' ∈ insert i s, c i' l
    rw [Finset.sum_insert hi]
    exact h12.2 l hl t ht

/-- Scalar step of the parked phase: the term `32 A ClN √κ N^(-1+β)` fits under `1/2` of
`KO² σ² N^(-1+11β/16) R`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_letterOwnN (N β κ σ R A KO ClN : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β) (hκ : 0 < κ) (hR0 : 0 ≤ R) (hA0 : 0 ≤ A) (hKO2 : 20 * A ≤ KO ^ 2)
    (hClN : ClN ≤ N ^ (β / 16)) (hsκ_le : Real.sqrt κ ≤ κ * R) (hσlo : 3.2 * κ * N ^ β ≤ σ ^ 2) :
    A * (32 * ClN * Real.sqrt κ * N ^ (-1 + β)) ≤
      (1 / 2) * (KO ^ 2 * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) * R) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have rp : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have rle : ∀ a b : ℝ, a ≤ b → N ^ a ≤ N ^ b := fun a b h ↦ Real.rpow_le_rpow_of_exponent_le hN h
  have rpos : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  have hsκ0 : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg κ
  have hσR0 : 0 ≤ σ ^ 2 * N ^ (-1 + 11 / 16 * β) * R := by
    have := (rpos (-1 + 11 / 16 * β)).le; positivity
  have h1 : ClN * Real.sqrt κ ≤ N ^ (β / 16) * (κ * R) := mul_le_mul hClN hsκ_le hsκ0 (rpos _).le
  have h2 : N ^ (β / 16) * N ^ (-1 + β) ≤ N ^ β * N ^ (-1 + 11 / 16 * β) := by
    rw [rp, rp]; exact rle _ _ (by linarith)
  have h3 : 32 * ClN * Real.sqrt κ * N ^ (-1 + β) ≤
      32 * (κ * R) * (N ^ β * N ^ (-1 + 11 / 16 * β)) := by
    calc 32 * ClN * Real.sqrt κ * N ^ (-1 + β) = 32 * (ClN * Real.sqrt κ) * N ^ (-1 + β) := by ring
      _ ≤ 32 * (N ^ (β / 16) * (κ * R)) * N ^ (-1 + β) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (rpos _).le
      _ = 32 * (κ * R) * (N ^ (β / 16) * N ^ (-1 + β)) := by ring
      _ ≤ 32 * (κ * R) * (N ^ β * N ^ (-1 + 11 / 16 * β)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 32 * (κ * R) * (N ^ β * N ^ (-1 + 11 / 16 * β)) =
      10 * ((3.2 * κ * N ^ β) * N ^ (-1 + 11 / 16 * β) * R) := by ring
  have h5 : (3.2 * κ * N ^ β) * N ^ (-1 + 11 / 16 * β) * R ≤ σ ^ 2 * N ^ (-1 + 11 / 16 * β) * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσlo (rpos _).le) hR0
  calc A * (32 * ClN * Real.sqrt κ * N ^ (-1 + β))
      ≤ A * (10 * (σ ^ 2 * N ^ (-1 + 11 / 16 * β) * R)) := by
        refine mul_le_mul_of_nonneg_left ?_ hA0
        rw [h4] at h3; exact h3.trans (mul_le_mul_of_nonneg_left h5 (by norm_num))
    _ = (1 / 2) * (20 * A) * (σ ^ 2 * N ^ (-1 + 11 / 16 * β) * R) := by ring
    _ ≤ (1 / 2) * KO ^ 2 * (σ ^ 2 * N ^ (-1 + 11 / 16 * β) * R) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKO2 (by norm_num)) hσR0
    _ = (1 / 2) * (KO ^ 2 * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) * R) := by ring

/-- Scalar step of the parked phase: the term with `E N^(-2+2β) G` fits under `1/4` of the same
target. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_letterOwnE (N β G κ σ E R c₃ KO ClD : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β) (hG : 1 ≤ G) (hκ : 0 < κ) (hR0 : 0 ≤ R) (hER : E ≤ R)
    (hGN : G ^ 2 ≤ N ^ (β / 16))
    (hc₃0 : 0 ≤ c₃) (hc₃KO : 20 * c₃ ≤ KO ^ 2) (hClD0 : 0 ≤ ClD) (hClD : ClD ≤ N ^ (β / 16))
    (hsκG' : Real.sqrt κ ≤ κ * G) (hσlo : 3.2 * κ * N ^ β ≤ σ ^ 2) :
    c₃ * ClD * (Real.sqrt κ * N ^ β) * N ^ (1 - 13 / 8 * β) * (E * N ^ (-2 + 2 * β) * G) ≤
      (1 / 4) * (KO ^ 2 * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) * R) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have rp : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have rle : ∀ a b : ℝ, a ≤ b → N ^ a ≤ N ^ b := fun a b h ↦ Real.rpow_le_rpow_of_exponent_le hN h
  have rpos : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have hE0R : E * N ^ (-2 + 2 * β) * G ≤ R * N ^ (-2 + 2 * β) * G :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hER (rpos _).le) hG0
  have h1a : c₃ * ClD * (Real.sqrt κ * N ^ β) ≤ c₃ * N ^ (β / 16) * ((κ * G) * N ^ β) := by
    have e1 : ClD * (Real.sqrt κ * N ^ β) ≤ N ^ (β / 16) * ((κ * G) * N ^ β) :=
      mul_le_mul hClD (mul_le_mul_of_nonneg_right hsκG' (rpos _).le) (by positivity) (rpos _).le
    calc c₃ * ClD * (Real.sqrt κ * N ^ β) = c₃ * (ClD * (Real.sqrt κ * N ^ β)) := by ring
      _ ≤ c₃ * (N ^ (β / 16) * ((κ * G) * N ^ β)) := mul_le_mul_of_nonneg_left e1 hc₃0
      _ = _ := by ring
  have h1 : c₃ * ClD * (Real.sqrt κ * N ^ β) * N ^ (1 - 13 / 8 * β) * (E * N ^ (-2 + 2 * β) * G) ≤
      c₃ * N ^ (β / 16) * ((κ * G) * N ^ β) * N ^ (1 - 13 / 8 * β) *
        (R * N ^ (-2 + 2 * β) * G) := by
    have h0 : 0 ≤ c₃ * ClD * (Real.sqrt κ * N ^ β) * N ^ (1 - 13 / 8 * β) := by positivity
    have h0' : 0 ≤ R * N ^ (-2 + 2 * β) * G := by have := (rpos (-2 + 2 * β)).le; positivity
    calc _ ≤ c₃ * ClD * (Real.sqrt κ * N ^ β) * N ^ (1 - 13 / 8 * β) * (R * N ^ (-2 + 2 * β) * G) :=
          mul_le_mul_of_nonneg_left hE0R h0
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1a (rpos _).le) h0'
  have h2 : c₃ * N ^ (β / 16) * ((κ * G) * N ^ β) * N ^ (1 - 13 / 8 * β) *
      (R * N ^ (-2 + 2 * β) * G) =
      c₃ * κ * R * G ^ 2 * (N ^ (β / 16) * N ^ β * N ^ (1 - 13 / 8 * β) * N ^ (-2 + 2 * β)) := by
        ring
  have h3 : N ^ (β / 16) * N ^ β * N ^ (1 - 13 / 8 * β) * N ^ (-2 + 2 * β) =
      N ^ (-1 + 23 / 16 * β) := by
    cas
  have h4 : c₃ * κ * R * G ^ 2 * N ^ (-1 + 23 / 16 * β) ≤
      c₃ * κ * R * N ^ (β / 16) * N ^ (-1 + 23 / 16 * β) := by
    have h0 : 0 ≤ c₃ * κ * R := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGN h0) (rpos _).le
  have h5 : N ^ (β / 16) * N ^ (-1 + 23 / 16 * β) = N ^ (-1 + 3 / 2 * β) := by rw [rp]; ring_nf
  have h6 : N ^ (-1 + 3 / 2 * β) ≤ N ^ β * N ^ (-1 + 11 / 16 * β) := by
    rw [rp]; exact rle _ _ (by linarith)
  have h7 : c₃ * κ * R * (N ^ β * N ^ (-1 + 11 / 16 * β)) =
      (c₃ / 3.2) * ((3.2 * κ * N ^ β) * N ^ (-1 + 11 / 16 * β) * R) := by ring
  have h8 : (3.2 * κ * N ^ β) * N ^ (-1 + 11 / 16 * β) * R ≤ σ ^ 2 * N ^ (-1 + 11 / 16 * β) * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσlo (rpos _).le) hR0
  have h9 : c₃ / 3.2 ≤ (1 / 4) * KO ^ 2 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith only [hc₃KO, hc₃0]
  have hS0 : 0 ≤ σ ^ 2 * N ^ (-1 + 11 / 16 * β) := by
    have := (rpos (-1 + 11 / 16 * β)).le; positivity
  calc _ ≤ _ := h1
    _ = _ := h2
    _ = c₃ * κ * R * G ^ 2 * N ^ (-1 + 23 / 16 * β) := by rw [h3]
    _ ≤ c₃ * κ * R * N ^ (β / 16) * N ^ (-1 + 23 / 16 * β) := h4
    _ = c₃ * κ * R * N ^ (-1 + 3 / 2 * β) := by rw [mul_assoc (c₃ * κ * R), h5]
    _ ≤ c₃ * κ * R * (N ^ β * N ^ (-1 + 11 / 16 * β)) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = (c₃ / 3.2) * ((3.2 * κ * N ^ β) * N ^ (-1 + 11 / 16 * β) * R) := h7
    _ ≤ (c₃ / 3.2) * (σ ^ 2 * N ^ (-1 + 11 / 16 * β) * R) :=
      mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = (c₃ / 3.2) * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) * R := by ring
    _ ≤ ((1 / 4) * KO ^ 2) * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9 hS0) hR0
    _ = _ := by ring

/-- Scalar step of the parked phase: the term with `σ N^(-2+7β/4) G` fits under `1/4` of the same
target. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_letterOwnS (N β G κ σ R c₃ KO ClD : ℝ)
    (hN : 1 ≤ N) (hκ : 0 < κ) (hσ : 0 < σ) (hR0 : 0 ≤ R) (hGR : G ≤ R)
    (hc₃0 : 0 ≤ c₃) (hc₃KO : 20 * c₃ ≤ KO ^ 2) (hClD0 : 0 ≤ ClD) (hClD : ClD ≤ N ^ (β / 16))
    (hσlo' : 1.7 * Real.sqrt κ * N ^ (β / 2) ≤ σ) :
    c₃ * ClD * (Real.sqrt κ * N ^ β) * N ^ (1 - 13 / 8 * β) * (σ * N ^ (-2 + 7 / 4 * β) * G) ≤
      (1 / 4) * (KO ^ 2 * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) * R) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have rp : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have rpos : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  have hhalf : N ^ (β / 2) * N ^ (-(β / 2)) = 1 := by rw [rp]; simp
  have hsσ : 1.7 * Real.sqrt κ ≤ σ * N ^ (-(β / 2)) := by
    have := mul_le_mul_of_nonneg_right hσlo' (rpos (-(β / 2))).le
    calc 1.7 * Real.sqrt κ = 1.7 * Real.sqrt κ *
          (N ^ (β / 2) * N ^ (-(β / 2))) := by rw [hhalf, mul_one]
      _ = 1.7 * Real.sqrt κ * N ^ (β / 2) * N ^ (-(β / 2)) := by ring
      _ ≤ σ * N ^ (-(β / 2)) := this
  have hsk : Real.sqrt κ ≤ σ * N ^ (-(β / 2)) / 1.7 := by
    rw [le_div_iff₀ (by norm_num)]
    simpa only [mul_comm (Real.sqrt κ) 1.7] using hsσ
  have h1a : c₃ * ClD * (Real.sqrt κ * N ^ β) ≤
      c₃ * N ^ (β / 16) * ((σ * N ^ (-(β / 2)) / 1.7) * N ^ β) := by
    have e1 : ClD * (Real.sqrt κ * N ^ β) ≤ N ^ (β / 16) * ((σ * N ^ (-(β / 2)) / 1.7) * N ^ β) :=
      mul_le_mul hClD (mul_le_mul_of_nonneg_right hsk (rpos _).le) (by positivity) (rpos _).le
    calc c₃ * ClD * (Real.sqrt κ * N ^ β) = c₃ * (ClD * (Real.sqrt κ * N ^ β)) := by ring
      _ ≤ c₃ * (N ^ (β / 16) * ((σ * N ^ (-(β / 2)) / 1.7) * N ^ β)) :=
        mul_le_mul_of_nonneg_left e1 hc₃0
      _ = _ := by ring
  have hGR' : σ * N ^ (-2 + 7 / 4 * β) * G ≤ σ * N ^ (-2 + 7 / 4 * β) * R :=
    mul_le_mul_of_nonneg_left hGR (by have := (rpos (-2 + 7 / 4 * β)).le; have := hσ.le; positivity)
  have h1 : c₃ * ClD * (Real.sqrt κ * N ^ β) * N ^ (1 - 13 / 8 * β) *
      (σ * N ^ (-2 + 7 / 4 * β) * G) ≤
      c₃ * N ^ (β / 16) * ((σ * N ^ (-(β / 2)) / 1.7) * N ^ β) * N ^ (1 - 13 / 8 * β) *
        (σ * N ^ (-2 + 7 / 4 * β) * R) := by
    have h0 : 0 ≤ c₃ * ClD * (Real.sqrt κ * N ^ β) * N ^ (1 - 13 / 8 * β) := by positivity
    have h0' : 0 ≤ σ * N ^ (-2 + 7 / 4 * β) * R := by
      have := (rpos (-2 + 7 / 4 * β)).le; have := hσ.le; positivity
    calc _ ≤ c₃ * ClD * (Real.sqrt κ * N ^ β) * N ^ (1 - 13 / 8 * β) *
          (σ * N ^ (-2 + 7 / 4 * β) * R) :=
          mul_le_mul_of_nonneg_left hGR' h0
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1a (rpos _).le) h0'
  have h2 : c₃ * N ^ (β / 16) * ((σ * N ^ (-(β / 2)) / 1.7) * N ^ β) * N ^ (1 - 13 / 8 * β) *
      (σ * N ^ (-2 + 7 / 4 * β) * R) =
      (c₃ / 1.7) * σ ^ 2 * R * (N ^ (β / 16) * N ^ (-(β / 2)) * N ^ β * N ^ (1 - 13 / 8 * β) *
        N ^ (-2 + 7 / 4 * β)) := by ring
  have h3 : N ^ (β / 16) * N ^ (-(β / 2)) * N ^ β * N ^ (1 - 13 / 8 * β) * N ^ (-2 + 7 / 4 * β) =
      N ^ (-1 + 11 / 16 * β) := by
    cas
  have hS0 : 0 ≤ σ ^ 2 * N ^ (-1 + 11 / 16 * β) := by
    have := (rpos (-1 + 11 / 16 * β)).le; positivity
  have h9 : c₃ / 1.7 ≤ (1 / 4) * KO ^ 2 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith only [hc₃KO, hc₃0]
  calc _ ≤ _ := h1
    _ = _ := h2
    _ = (c₃ / 1.7) * σ ^ 2 * R * N ^ (-1 + 11 / 16 * β) := by rw [h3]
    _ = (c₃ / 1.7) * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) * R := by ring
    _ ≤ ((1 / 4) * KO ^ 2) * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9 hS0) hR0
    _ = _ := by ring

/-- The own layer term in the parked phase is at most `σ² N^(-1+11β/16)` times a power of the row
scale `R`. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_letterOwn (j i : ℕ) (hi : i ≤ j + 1)
    (N β G κ σ E R W Kb Kn₀ CS Cw Cϖ ClN ClD : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β) (hG : 1 ≤ G) (hκ : 0 < κ) (hσ : 0 < σ) (hE : 1 ≤ E)
    (hER : E ≤ R) (hGR : G ≤ R)
    (hGN : G ^ 2 ≤ N ^ (β / 16)) (hκG : 1 ≤ κ * G)
    (hKb : 1 ≤ Kb) (hKn₀ : 1 ≤ Kn₀) (hCS : 0 ≤ CS) (hCw : 0 ≤ Cw) (hCϖ : 0 ≤ Cϖ) (hW0 : 0 ≤ W)
    (hW : W ≤ Cϖ * R)
    (hClN0 : 0 ≤ ClN) (hClN : ClN ≤ N ^ (β / 16)) (hClD0 : 0 ≤ ClD) (hClD : ClD ≤ N ^ (β / 16))
    (hσlo : 3.2 * κ * N ^ β ≤ σ ^ 2) :
    Cw * (ClN * (Real.sqrt κ * N * (32 * N ^ (-1 + β))) * N ^ (-1 : ℝ) +
        ClD * (2 * (1 + Kn₀ * CS)) ^ (5 * j + 21) *
          ((N ^ (-2 + 2 * β) * G + Kn₀ *
            (E * N ^ (-2 + 2 * β) * G + σ * N ^ (-2 + 7 / 4 * β) * G)) * N ^ (1 - 13 / 8 * β)) *
          (Real.sqrt κ * N * N ^ (-1 + β))) *
      (W + (Kb * R + Kn₀ * R + 1)) ^ i ≤
    (20 * (Cw * (Cϖ + Kb + Kn₀ + 1) ^ (j + 1) * (2 * (1 + Kn₀ * CS)) ^ (5 * j + 21) * (1 + Kn₀) +
      Cw * (Cϖ + Kb + Kn₀ + 1) ^ (j + 1) + 1)) *
      (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) *
      ((20 * (Cw * (Cϖ + Kb + Kn₀ + 1) ^ (j + 1) * (2 * (1 + Kn₀ * CS)) ^ (5 * j + 21) * (1 + Kn₀) +
        Cw * (Cϖ + Kb + Kn₀ + 1) ^ (j + 1) + 1)) * R) ^ (i + 1) := by
  have hR1 : 1 ≤ R := by linarith
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have hK0 : 0 ≤ Kn₀ := zero_le_one.trans hKn₀
  have hc₂1 : 1 ≤ (2 * (1 + Kn₀ * CS)) ^ (5 * j + 21) := by
    refine one_le_pow₀ ?_; have := mul_nonneg hK0 hCS; linarith
  generalize hc₂g : (2 * (1 + Kn₀ * CS)) ^ (5 * j + 21) = c₂ at hc₂1 ⊢
  have hc₁1 : 1 ≤ Cϖ + Kb + Kn₀ + 1 := by linarith
  generalize hc₁g : Cϖ + Kb + Kn₀ + 1 = c₁ at hc₁1 ⊢
  set c₃ : ℝ := Cw * c₁ ^ (j + 1) * c₂ * (1 + Kn₀) with hc₃
  set KO : ℝ := 20 * (c₃ + Cw * c₁ ^ (j + 1) + 1) with hKO
  have hA0 : 0 ≤ Cw * c₁ ^ (j + 1) := by positivity
  have hc₃0 : 0 ≤ c₃ := by positivity
  have hKO1 : 1 ≤ KO := by rw [hKO]; linarith [hc₃0, hA0]
  have hKO0 : 0 ≤ KO := zero_le_one.trans hKO1
  have rp : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have rpos : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  have hκR : 1 ≤ κ * R := hκG.trans (mul_le_mul_of_nonneg_left hGR hκ.le)
  have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
  have hsκ0 : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg κ
  have hKOsq : KO ≤ KO ^ 2 := by
    calc KO = KO * 1 := (mul_one _).symm
      _ ≤ KO * KO := mul_le_mul_of_nonneg_left hKO1 hKO0
      _ = KO ^ 2 := (sq KO).symm
  have hsqrt1 : ∀ x : ℝ, 1 ≤ x → 1 ≤ κ * x → 1 ≤ Real.sqrt κ * x := by
    intro x hx1 hκx
    have hx : 0 ≤ x := zero_le_one.trans hx1
    have h1 : 1 ≤ κ * x ^ 2 := by
      calc (1 : ℝ) ≤ (κ * x) * x := by nlinarith
        _ = κ * x ^ 2 := by ring
    have h2 : Real.sqrt (κ * x ^ 2) = Real.sqrt κ * x := by
      rw [Real.sqrt_mul hκ.le, Real.sqrt_sq hx]
    rw [← h2]; exact Real.one_le_sqrt.mpr h1
  have hsκR : 1 ≤ Real.sqrt κ * R := hsqrt1 R hR1 hκR
  have hsκG : 1 ≤ Real.sqrt κ * G := hsqrt1 G hG hκG
  have hsκ_le : Real.sqrt κ ≤ κ * R := by
    calc Real.sqrt κ = Real.sqrt κ * 1 := (mul_one _).symm
      _ ≤ Real.sqrt κ * (Real.sqrt κ * R) := mul_le_mul_of_nonneg_left hsκR hsκ0
      _ = κ * R := by rw [← mul_assoc, hsq]
  have hNβ : N ^ (β / 2) * N ^ (β / 2) = N ^ β := by rw [rp]; ring_nf
  have hσlo' : 1.7 * Real.sqrt κ * N ^ (β / 2) ≤ σ := by
    have h0 : 0 ≤ 1.7 * Real.sqrt κ * N ^ (β / 2) := by positivity
    have h2 : (1.7 * Real.sqrt κ * N ^ (β / 2)) ^ 2 ≤ σ ^ 2 := by
      have : (1.7 * Real.sqrt κ * N ^ (β / 2)) ^ 2 = 2.89 * κ * N ^ β := by
        calc _ = 2.89 * (Real.sqrt κ * Real.sqrt κ) *
              (N ^ (β / 2) * N ^ (β / 2)) := by ring
          _ = _ := by rw [hsq, hNβ]
      rw [this]; nlinarith [(rpos β).le, hκ.le]
    exact (pow_le_pow_iff_left₀ h0 hσ.le two_ne_zero).mp h2
  have hrate : W + (Kb * R + Kn₀ * R + 1) ≤ c₁ * R := by
    rw [← hc₁g]
    have e : (Cϖ + Kb + Kn₀ + 1) * R = Cϖ * R + Kb * R + Kn₀ * R + R := by ring
    rw [e]; linarith
  have hrate0 : 0 ≤ W + (Kb * R + Kn₀ * R + 1) := by positivity
  have hpowR : (W + (Kb * R + Kn₀ * R + 1)) ^ i ≤ c₁ ^ (j + 1) * R ^ i := by
    calc (W + (Kb * R + Kn₀ * R + 1)) ^ i ≤ (c₁ * R) ^ i := pow_le_pow_left₀ hrate0 hrate i
      _ = c₁ ^ i * R ^ i := mul_pow _ _ _
      _ ≤ c₁ ^ (j + 1) * R ^ i :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc₁1 hi) (pow_nonneg hR0 _)
  set AN : ℝ := ClN * (Real.sqrt κ * N * (32 * N ^ (-1 + β))) * N ^ (-1 : ℝ) with hAN
  set δ₁ : ℝ := N ^ (-2 + 2 * β) * G +
      Kn₀ * (E * N ^ (-2 + 2 * β) * G + σ * N ^ (-2 + 7 / 4 * β) * G) with hδ₁
  set AD : ℝ := ClD * c₂ * (δ₁ * N ^ (1 - 13 / 8 * β)) * (Real.sqrt κ * N * N ^ (-1 + β)) with hAD
  have hAN_eq : AN = 32 * ClN * Real.sqrt κ * N ^ (-1 + β) := by
    rw [hAN]
    have : N * N ^ (-1 : ℝ) = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hN0.ne']
    calc ClN * (Real.sqrt κ * N * (32 * N ^ (-1 + β))) * N ^ (-1 : ℝ)
        = 32 * ClN * Real.sqrt κ * N ^ (-1 + β) * (N * N ^ (-1 : ℝ)) := by ring
      _ = _ := by rw [this, mul_one]
  have hN1β : N * N ^ (-1 + β) = N ^ β := by
    rw [show N * N ^ (-1 + β) = N ^ (1 : ℝ) * N ^ (-1 + β) by rw [Real.rpow_one], rp]; ring_nf
  have hνθ : Real.sqrt κ * N * N ^ (-1 + β) = Real.sqrt κ * N ^ β := by rw [mul_assoc, hN1β]
  set S : ℝ := σ ^ 2 * N ^ (-1 + 11 / 16 * β) with hS
  have htarget : KO ^ 2 * S * R * R ^ i ≤ KO * S * (KO * R) ^ (i + 1) := by
    have h1 : KO * R ^ (i + 1) ≤ (KO * R) ^ (i + 1) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hKO1 (Nat.succ_ne_zero i))
          (pow_nonneg hR0 _)
    have h2 : KO ^ 2 * S * R * R ^ i = KO * S * (KO * R ^ (i + 1)) := by rw [pow_succ]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine le_trans ?_ htarget
  have hstep : Cw * (AN + AD) * (W + (Kb * R + Kn₀ * R + 1)) ^ i ≤
      (Cw * c₁ ^ (j + 1) * (AN + AD)) * R ^ i := by
    have : 0 ≤ Cw * (AN + AD) := by positivity
    calc Cw * (AN + AD) * (W + (Kb * R + Kn₀ * R + 1)) ^ i ≤
          Cw * (AN + AD) * (c₁ ^ (j + 1) * R ^ i) :=
          mul_le_mul_of_nonneg_left hpowR this
      _ = _ := by ring
  refine hstep.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR0 _))
  have hKO2 : 20 * (Cw * c₁ ^ (j + 1)) ≤ KO ^ 2 := by linarith
  have hc₃KO : 20 * c₃ ≤ KO ^ 2 := by linarith
  have hpieceN : Cw * c₁ ^ (j + 1) * AN ≤ (1 / 2) * (KO ^ 2 * S * R) := by
    rw [hAN_eq, hS]
    exact nodeRelN_deriv_bound_s_cyl_7_aux_letterOwnN N β κ σ R (Cw * c₁ ^ (j + 1)) KO ClN hN hβ hκ
        hR0 hA0 hKO2 hClN hsκ_le hσlo
  have hpieceD : Cw * c₁ ^ (j + 1) * AD ≤ (1 / 2) * (KO ^ 2 * S * R) := by
    set TE : ℝ := E * N ^ (-2 + 2 * β) * G with hTE
    set Tσ : ℝ := σ * N ^ (-2 + 7 / 4 * β) * G with hTσ
    have hTσ0 : 0 ≤ Tσ := by rw [hTσ]; have := (rpos (-2 + 7 / 4 * β)).le; have := hσ.le; positivity
    have hδle : δ₁ ≤ (1 + Kn₀) * (TE + Tσ) := by
      have hρE : N ^ (-2 + 2 * β) * G ≤ TE := by
        rw [hTE]
        have h0 : 0 ≤ N ^ (-2 + 2 * β) * G := by have := (rpos (-2 + 2 * β)).le; positivity
        calc N ^ (-2 + 2 * β) * G = 1 * (N ^ (-2 + 2 * β) * G) := (one_mul _).symm
          _ ≤ E * (N ^ (-2 + 2 * β) * G) := mul_le_mul_of_nonneg_right hE h0
          _ = _ := by ring
      have e : (1 + Kn₀) * (TE + Tσ) = (TE + Tσ) + Kn₀ * (TE + Tσ) := by ring
      rw [hδ₁, e]; linarith [hρE, hTσ0]
    have hADle : Cw * c₁ ^ (j + 1) * AD ≤ c₃ * ClD * (Real.sqrt κ * N ^ β) * N ^ (1 - 13 / 8 * β) *
        (TE + Tσ) := by
      rw [hAD, hνθ, hc₃]
      have h0 : 0 ≤ ClD * c₂ * N ^ (1 - 13 / 8 * β) * (Real.sqrt κ * N ^ β) := by positivity
      calc Cw * c₁ ^ (j + 1) * (ClD * c₂ * (δ₁ * N ^ (1 - 13 / 8 * β)) * (Real.sqrt κ * N ^ β))
          = Cw * c₁ ^ (j + 1) *
            ((ClD * c₂ * N ^ (1 - 13 / 8 * β) * (Real.sqrt κ * N ^ β)) * δ₁) := by ring
        _ ≤ Cw * c₁ ^ (j + 1) * ((ClD * c₂ * N ^ (1 - 13 / 8 * β) * (Real.sqrt κ * N ^ β)) *
            ((1 + Kn₀) * (TE + Tσ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδle h0) hA0
        _ = _ := by ring
    refine hADle.trans ?_
    rw [hS]
    have hsκG' : Real.sqrt κ ≤ κ * G := by
      calc Real.sqrt κ = Real.sqrt κ * 1 := (mul_one _).symm
        _ ≤ Real.sqrt κ * (Real.sqrt κ * G) := mul_le_mul_of_nonneg_left hsκG hsκ0
        _ = κ * G := by rw [← mul_assoc, hsq]
    have hEpiece : c₃ * ClD * (Real.sqrt κ * N ^ β) * N ^ (1 - 13 / 8 * β) * TE ≤
        (1 / 4) * (KO ^ 2 * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) * R) := by
      rw [hTE]
      exact nodeRelN_deriv_bound_s_cyl_7_aux_letterOwnE N β G κ σ E R c₃ KO ClD hN hβ hG hκ hR0 hER
          hGN hc₃0 hc₃KO hClD0 hClD hsκG' hσlo
    have hσpiece : c₃ * ClD * (Real.sqrt κ * N ^ β) * N ^ (1 - 13 / 8 * β) * Tσ ≤
        (1 / 4) * (KO ^ 2 * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) * R) := by
      rw [hTσ]
      exact nodeRelN_deriv_bound_s_cyl_7_aux_letterOwnS N β G κ σ R c₃ KO ClD hN hκ hσ hR0 hGR hc₃0
          hc₃KO hClD0 hClD hσlo'
    calc c₃ * ClD * (Real.sqrt κ * N ^ β) * N ^ (1 - 13 / 8 * β) * (TE + Tσ)
        = c₃ * ClD * (Real.sqrt κ * N ^ β) * N ^ (1 - 13 / 8 * β) * TE +
          c₃ * ClD * (Real.sqrt κ * N ^ β) * N ^ (1 - 13 / 8 * β) * Tσ := by ring
      _ ≤ (1 / 4) * (KO ^ 2 * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) * R) +
          (1 / 4) * (KO ^ 2 * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) * R) :=
          add_le_add hEpiece hσpiece
      _ = (1 / 2) * (KO ^ 2 * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) * R) := by ring
  calc Cw * c₁ ^ (j + 1) * (AN + AD) = Cw * c₁ ^ (j + 1) * AN + Cw * c₁ ^ (j + 1) * AD := by ring
    _ ≤ (1 / 2) * (KO ^ 2 * S * R) + (1 / 2) * (KO ^ 2 * S * R) := add_le_add hpieceN hpieceD
    _ = KO ^ 2 * S * R := by ring

/-- The Taylor term is at most a constant times `N^(-9/4) R^i`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_letterTaylorU (j i : ℕ) (hi : i ≤ j + 1)
    (N β G P rG Ct κ σ R L Rt Sz Kb Kn₀ cu : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β) (hβ1 : β ≤ 1 / 80) (hjβ : (j + 1 : ℝ) * β ≤ 3 / 20) (hG : 1 ≤ G)
    (hP1 : 1 ≤ P) (hPG : P ≤ G)
    (hrG : 0 ≤ rG) (hCt : 0 ≤ Ct) (hκ : 0 < κ) (hσ : 0 < σ) (hcu : 0 ≤ cu)
    (hσup : σ ≤ cu * Real.sqrt (κ * G) * N ^ (β / 2)) (hR1 : 1 ≤ R)
    (hL0 : 0 ≤ L) (hL : L ≤ Kb * (R * N ^ (3 / 4 * β))) (hKb : 1 ≤ Kb) (hKn₀ : 1 ≤ Kn₀)
    (hRt0 : 0 ≤ Rt) (hRt : Rt ≤ Kn₀ * (R * N ^ (3 / 4 * β)))
    (hSz0 : 0 ≤ Sz) (hSz : Sz ≤ 2 * Kn₀ * (N ^ (-2 + 2 * β) * G) * (R * N ^ (3 / 4 * β) * G + σ))
    (hGpow : G ^ (5 * j + 11) ≤ N ^ (1 / 2 : ℝ)) :
    Ct * (∑ q ∈ Finset.range (j + 2), (40 * P ^ 3) ^ (q + 1)) * (N * rG * P) *
      (N ^ (-2 + 2 * β) * G) ^ 2 *
        (L + (1 + L + Rt + Sz / (N ^ (-2 + 2 * β) * G))) ^ i ≤
      (Ct * (j + 2) * 40 ^ (j + 2) * rG * (2 * Kb + 1 + 5 * Kn₀) ^ (j + 1) *
        ((1 + cu) * (1 + κ)) ^ (j + 1)) * N ^ (-(9 / 4 : ℝ)) * R ^ i := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have hK0 : 0 ≤ Kn₀ := zero_le_one.trans hKn₀
  have rp : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have rle : ∀ a b : ℝ, a ≤ b → N ^ a ≤ N ^ b := fun a b h ↦ Real.rpow_le_rpow_of_exponent_le hN h
  have rpos : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  have r1 : ∀ a : ℝ, 0 ≤ a → 1 ≤ N ^ a := fun a ha ↦ Real.one_le_rpow hN ha
  set ρ : ℝ := N ^ (-2 + 2 * β) * G with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; exact mul_pos (rpos _) (zero_lt_one.trans_le hG)
  set Q : ℝ := R * N ^ (3 / 4 * β) with hQ
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact one_le_mul_of_one_le_of_one_le hR1 (r1 _ (by positivity))
  have hRQ : R ≤ Q := by rw [hQ]; exact le_mul_of_one_le_right hR0 (r1 _ (by positivity))
  set c₄ : ℝ := 2 * Kb + 1 + 5 * Kn₀ with hc₄
  have hc₄1 : 1 ≤ c₄ := by rw [hc₄]; linarith
  set B : ℝ := Q * G * (1 + σ) with hB
  have hB1 : 1 ≤ B := by
    rw [hB]; exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hQ1 hG) (by linarith)
  have hQB : Q ≤ B := by
    rw [hB]; calc Q = Q * 1 * 1 := by ring
      _ ≤ Q * G * (1 + σ) := by gcongr; linarith
  have hSzρ : Sz / ρ ≤ 2 * Kn₀ * (Q * G + σ) := by
    rw [div_le_iff₀ hρ0]; calc Sz ≤ 2 * Kn₀ * ρ * (Q * G + σ) := by rw [hρ, hQ]; exact hSz
      _ = 2 * Kn₀ * (Q * G + σ) * ρ := by ring
  have hQGσ : Q * G + σ ≤ 2 * B := by
    rw [hB]
    have h1 : Q * G ≤ Q * G * (1 + σ) := le_mul_of_one_le_right (by positivity) (by linarith)
    have h2 : σ ≤ Q * G * (1 + σ) := by
      calc σ = 1 * 1 * σ := by ring
        _ ≤ Q * G * (1 + σ) := by gcongr; linarith
    linarith
  have hrate : L + (1 + L + Rt + Sz / ρ) ≤ c₄ * B := by
    rw [hc₄]
    have : L ≤ Kb * B := hL.trans (mul_le_mul_of_nonneg_left hQB (zero_le_one.trans hKb))
    have h2 : Rt ≤ Kn₀ * B := hRt.trans (mul_le_mul_of_nonneg_left hQB hK0)
    have h3 : Sz / ρ ≤ 2 * Kn₀ * (2 * B) :=
      hSzρ.trans (mul_le_mul_of_nonneg_left hQGσ (by positivity))
    have h4 : Kb * R ≤ Kb * B := mul_le_mul_of_nonneg_left (hRQ.trans hQB) (zero_le_one.trans hKb)
    have h5 : 2 * Kn₀ * (2 * B) = 4 * (Kn₀ * B) := by ring
    rw [h5] at h3
    linarith
  have hrate0 : 0 ≤ L + (1 + L + Rt + Sz / ρ) := by have := div_nonneg hSz0 hρ0.le; positivity
  set D : ℝ := N ^ (3 / 4 * β) * G * (1 + σ) with hD
  have hD1 : 1 ≤ D := by
    rw [hD]; exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (r1 _ (by positivity)) hG) (by linarith)
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hBD : B = R * D := by rw [hB, hQ, hD]; ring
  have hpowR : (L + (1 + L + Rt + Sz / ρ)) ^ i ≤ (c₄ * D) ^ (j + 1) * R ^ i := by
    calc (L + (1 + L + Rt + Sz / ρ)) ^ i ≤ (c₄ * B) ^ i := pow_le_pow_left₀ hrate0 hrate i
      _ = (c₄ * D) ^ i * R ^ i := by rw [hBD, show c₄ * (R * D) = (c₄ * D) * R by ring, mul_pow]
      _ ≤ (c₄ * D) ^ (j + 1) * R ^ i :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hc₄1 hD1) hi) (pow_nonneg hR0 _)
  have hsqκG : Real.sqrt (κ * G) ≤ (1 + κ) * G := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : κ * G ≤ (1 + κ) * G := mul_le_mul_of_nonneg_right (by linarith) hG0
    have h2 : (1 + κ) * G ≤ ((1 + κ) * G) ^ 2 := by
      have h3 : 1 ≤ (1 + κ) * G := one_le_mul_of_one_le_of_one_le (by linarith) hG
      calc (1 + κ) * G = (1 + κ) * G * 1 := (mul_one _).symm
        _ ≤ (1 + κ) * G * ((1 + κ) * G) := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans h3)
        _ = _ := (sq _).symm
    exact h1.trans h2
  have h1σ : 1 + σ ≤ (1 + cu) * (1 + κ) * G * N ^ (β / 2) := by
    have hκG1 : 1 ≤ (1 + κ) * G * N ^ (β / 2) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hG)
        (r1 _ (by positivity))
    have hσ' : σ ≤ cu * ((1 + κ) * G * N ^ (β / 2)) := by
      calc σ ≤ cu * Real.sqrt (κ * G) * N ^ (β / 2) := hσup
        _ = cu * (Real.sqrt (κ * G) * N ^ (β / 2)) := by ring
        _ ≤ cu * ((1 + κ) * G * N ^ (β / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqκG (rpos _).le) hcu
    have e : (1 + cu) * (1 + κ) * G * N ^ (β / 2) = (1 + κ) * G * N ^ (β / 2) +
        cu * ((1 + κ) * G * N ^ (β / 2)) := by ring
    rw [e]; linarith
  have hDpow : D ^ (j + 1) ≤ ((1 + cu) * (1 + κ)) ^ (j + 1) * G ^ (2 * (j + 1)) * N ^
      ((5 / 4) * (j + 1 : ℝ) * β) := by
    have hDle : D ≤ ((1 + cu) * (1 + κ)) * G ^ 2 * (N ^ (3 / 4 * β) * N ^ (β / 2)) := by
      rw [hD]
      calc N ^ (3 / 4 * β) * G * (1 + σ) ≤
            N ^ (3 / 4 * β) * G * ((1 + cu) * (1 + κ) * G * N ^ (β / 2)) :=
            mul_le_mul_of_nonneg_left h1σ (by have := (rpos (3 / 4 * β)).le; positivity)
        _ = _ := by ring
    calc D ^ (j + 1) ≤ (((1 + cu) * (1 + κ)) * G ^ 2 * (N ^ (3 / 4 * β) * N ^ (β / 2))) ^
          (j + 1) := pow_le_pow_left₀ hD0 hDle _
      _ = ((1 + cu) * (1 + κ)) ^ (j + 1) * (G ^ 2) ^ (j + 1) * (N ^ (3 / 4 * β) * N ^ (β / 2)) ^
          (j + 1) := by rw [mul_pow, mul_pow]
      _ = ((1 + cu) * (1 + κ)) ^ (j + 1) * G ^ (2 * (j + 1)) * N ^ ((5 / 4) * (j + 1 : ℝ) * β) := by
          rw [← pow_mul, rp, ← Real.rpow_mul_natCast (hN0.le)]
          congr 2; push_cast; ring
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  have h40 : 1 ≤ 40 * P ^ 3 := by have := one_le_pow₀ (M₀ := ℝ) hP1 (n := 3); linarith
  have hPp : ∑ q ∈ Finset.range (j + 2), (40 * P ^ 3) ^ (q + 1) ≤
      (j + 2 : ℝ) * (40 ^ (j + 2) * G ^ (3 * (j + 2))) := by
    have h1 : ∀ q ∈ Finset.range (j + 2), (40 * P ^ 3) ^ (q + 1) ≤
        40 ^ (j + 2) * G ^ (3 * (j + 2)) := by
      intro q hq
      have hq' := Finset.mem_range.mp hq
      calc (40 * P ^ 3) ^ (q + 1) ≤ (40 * P ^ 3) ^ (j + 2) := pow_le_pow_right₀ h40 (by omega)
        _ = 40 ^ (j + 2) * P ^ (3 * (j + 2)) := by rw [mul_pow, ← pow_mul]
        _ ≤ 40 ^ (j + 2) * G ^ (3 * (j + 2)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0 hPG _) (by positivity)
    calc ∑ q ∈ Finset.range (j + 2), (40 * P ^ 3) ^ (q + 1) ≤ ∑ q ∈ Finset.range (j + 2),
          (40 ^ (j + 2) * G ^ (3 * (j + 2)) : ℝ) :=
          Finset.sum_le_sum h1
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  set CT' : ℝ := Ct * (j + 2) * 40 ^ (j + 2) * rG * c₄ ^ (j + 1) * ((1 + cu) * (1 + κ)) ^
      (j + 1) with hCT'
  have hU : Ct * (∑ q ∈ Finset.range (j + 2), (40 * P ^ 3) ^ (q + 1)) * (N * rG * P) * ρ ^ 2 *
      (L + (1 + L + Rt + Sz / ρ)) ^ i ≤
      CT' * (G ^ (5 * j + 11) * (N * N ^ (2 * (-2 + 2 * β)) * N ^ ((5 / 4) * (j + 1 : ℝ) * β))) *
        R ^ i := by
    have hρ2 : ρ ^ 2 = N ^ (2 * (-2 + 2 * β)) * G ^ 2 := by
      rw [hρ, mul_pow, ← Real.rpow_mul_natCast hN0.le]; push_cast; ring_nf
    have step1 : Ct * (∑ q ∈ Finset.range (j + 2), (40 * P ^ 3) ^ (q + 1)) * (N * rG * P) ≤
        Ct * ((j + 2 : ℝ) * (40 ^ (j + 2) * G ^ (3 * (j + 2)))) * (N * rG * G) := by
      gcongr
    have step2 : (L + (1 + L + Rt + Sz / ρ)) ^ i ≤
        (c₄ ^ (j + 1) * (((1 + cu) * (1 + κ)) ^ (j + 1) * G ^ (2 * (j + 1)) * N ^
          ((5 / 4) * (j + 1 : ℝ) * β))) * R ^ i := by
      refine hpowR.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR0 _))
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hDpow (by positivity)
    calc _ ≤ (Ct * ((j + 2 : ℝ) * (40 ^ (j + 2) * G ^ (3 * (j + 2)))) * (N * rG * G)) * ρ ^ 2 *
          ((c₄ ^ (j + 1) * (((1 + cu) * (1 + κ)) ^ (j + 1) * G ^ (2 * (j + 1)) * N ^
            ((5 / 4) * (j + 1 : ℝ) * β))) * R ^ i) := by
          gcongr
      _ = CT' * (G ^ (3 * (j + 2)) * G * G ^ 2 * G ^ (2 * (j + 1)) *
          (N * N ^ (2 * (-2 + 2 * β)) * N ^ ((5 / 4) * (j + 1 : ℝ) * β))) * R ^ i := by
          rw [hρ2, hCT']; ring
      _ = _ := by ring
  have hNexp : N * N ^ (2 * (-2 + 2 * β)) * N ^ ((5 / 4) * (j + 1 : ℝ) * β) ≤
      N ^ (-(11 / 4 : ℝ)) := by
    rw [show N * N ^ (2 * (-2 + 2 * β)) =
        N ^ (1 : ℝ) * N ^ (2 * (-2 + 2 * β)) by rw [Real.rpow_one], rp, rp]
    refine rle _ _ ?_
    linarith [hjβ, hβ1, hβ]
  have hU2 :
      CT' * (G ^ (5 * j + 11) * (N * N ^ (2 * (-2 + 2 * β)) * N ^ ((5 / 4) * (j + 1 : ℝ) * β))) *
      R ^ i ≤ CT' * N ^ (-(9 / 4 : ℝ)) * R ^ i := by
    have h1 : G ^ (5 * j + 11) * (N * N ^ (2 * (-2 + 2 * β)) * N ^ ((5 / 4) * (j + 1 : ℝ) * β)) ≤
        N ^ (1 / 2 : ℝ) * N ^ (-(11 / 4 : ℝ)) := by
      have : 0 ≤ N * N ^ (2 * (-2 + 2 * β)) * N ^ ((5 / 4) * (j + 1 : ℝ) * β) := by positivity
      exact mul_le_mul hGpow hNexp this (rpos _).le
    have h2 : N ^ (1 / 2 : ℝ) * N ^ (-(11 / 4 : ℝ)) = N ^ (-(9 / 4 : ℝ)) := by rw [rp]; norm_num
    calc _ ≤ CT' * (N ^ (1 / 2 : ℝ) * N ^ (-(11 / 4 : ℝ))) * R ^ i := by gcongr
      _ = _ := by rw [h2]
  exact hU.trans hU2

/-- A quantity below `CT' N^(-9/4) R^i` fits the parked row shape `σ² N^(-1+11β/16)`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_letterTaylorP (j i : ℕ) (N β G κ σ R CT' X : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β) (hG : 1 ≤ G) (hκ : 0 < κ)
    (hκG : 1 ≤ κ * G) (hR1 : 1 ≤ R) (hGpow : G ^ (5 * j + 11) ≤ N ^ (1 / 2 : ℝ))
    (hσlo : 3.2 * κ * N ^ β ≤ σ ^ 2)
    (hCT'0 : 0 ≤ CT') (hU : X ≤ CT' * N ^ (-(9 / 4 : ℝ)) * R ^ i) :
    X ≤ (CT' + 1) * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) * ((CT' + 1) * R) ^ (i + 1) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have rp : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have rle : ∀ a b : ℝ, a ≤ b → N ^ a ≤ N ^ b := fun a b h ↦ Real.rpow_le_rpow_of_exponent_le hN h
  have rpos : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  set CT : ℝ := CT' + 1 with hCTdef
  have hCT1 : 1 ≤ CT := by rw [hCTdef]; linarith
  have hCTsq : CT' ≤ CT ^ 2 := by nlinarith
  have hκlow : N ^ (-(1 / 2 : ℝ)) ≤ κ := by
    have hG5 : G ≤ G ^ (5 * j + 11) := le_self_pow₀ hG (by omega)
    have hGN : G ≤ N ^ (1 / 2 : ℝ) := hG5.trans hGpow
    have h1 : 1 ≤ κ * N ^ (1 / 2 : ℝ) := hκG.trans (mul_le_mul_of_nonneg_left hGN hκ.le)
    have h2 : N ^ (-(1 / 2 : ℝ)) * N ^ (1 / 2 : ℝ) = 1 := by rw [rp]; norm_num
    have h3 : N ^ (-(1 / 2 : ℝ)) * N ^ (1 / 2 : ℝ) ≤ κ * N ^ (1 / 2 : ℝ) := by rw [h2]; exact h1
    exact le_of_mul_le_mul_right h3 (rpos _)
  refine hU.trans ?_
  have h1 : CT ^ 2 * (3.2 * κ * N ^ β * N ^ (-1 + 11 / 16 * β)) * R ^ (i + 1) ≤
      CT * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) * (CT * R) ^ (i + 1) := by
    rw [mul_pow]
    have : CT ^ 2 * (3.2 * κ * N ^ β * N ^ (-1 + 11 / 16 * β)) * R ^ (i + 1) =
        CT * ((3.2 * κ * N ^ β) * N ^ (-1 + 11 / 16 * β)) * (CT * R ^ (i + 1)) := by ring
    rw [this]
    have := (rpos (-1 + 11 / 16 * β)).le
    have : CT ≤ CT ^ (i + 1) := le_self_pow₀ hCT1 (Nat.succ_ne_zero i)
    gcongr
  refine le_trans ?_ h1
  have h2 : N ^ (-(9 / 4 : ℝ)) ≤ κ * N ^ β * N ^ (-1 + 11 / 16 * β) * R := by
    have h3 : N ^ (-(9 / 4 : ℝ)) = N ^ (-(1 / 2 : ℝ)) * N ^ (-(7 / 4 : ℝ)) := by rw [rp]; norm_num
    have h4 : N ^ (-(7 / 4 : ℝ)) ≤ N ^ β * N ^ (-1 + 11 / 16 * β) := by
      rw [rp]; exact rle _ _ (by linarith)
    rw [h3]
    calc N ^ (-(1 / 2 : ℝ)) * N ^ (-(7 / 4 : ℝ)) ≤
          κ * (N ^ β * N ^ (-1 + 11 / 16 * β)) := mul_le_mul hκlow h4 (rpos _).le hκ.le
      _ = κ * N ^ β * N ^ (-1 + 11 / 16 * β) * 1 := by ring
      _ ≤ κ * N ^ β * N ^ (-1 + 11 / 16 * β) * R := by cas
  calc CT' * N ^ (-(9 / 4 : ℝ)) * R ^ i ≤ CT ^ 2 * (κ * N ^ β * N ^ (-1 + 11 / 16 * β) * R) *
        R ^ i := by gcongr
    _ ≤ CT ^ 2 * (3.2 * (κ * N ^ β * N ^ (-1 + 11 / 16 * β) * R)) * R ^ i := by
        have h0 : 0 ≤ κ * N ^ β * N ^ (-1 + 11 / 16 * β) * R := by
          have := (rpos β).le; have := (rpos (-1 + 11 / 16 * β)).le; positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg CT))
            (pow_nonneg hR0 _)
    _ = CT ^ 2 * (3.2 * κ * N ^ β * N ^ (-1 + 11 / 16 * β)) * R ^ (i + 1) := by rw [pow_succ]; ring

/-- A quantity below `CT' N^(-9/4) R^i` fits the growing row shape `N^(-1+23β/16) G²`. -/
private theorem nodeRelN_deriv_bound_s_cyl_7_aux_letterTaylorG (i : ℕ)
    (N β G R CT' X : ℝ) (hN : 1 ≤ N)
    (hβ : 0 < β) (hG : 1 ≤ G) (hR1 : 1 ≤ R)
    (hCT'0 : 0 ≤ CT') (hU : X ≤ CT' * N ^ (-(9 / 4 : ℝ)) * R ^ i) :
    X ≤ (CT' + 1) * (N ^ (-1 + 23 / 16 * β) * G ^ 2) *
      ((CT' + 1) * (R * N ^ (3 / 4 * β))) ^ (i + 1) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have rle : ∀ a b : ℝ, a ≤ b → N ^ a ≤ N ^ b := fun a b h ↦ Real.rpow_le_rpow_of_exponent_le hN h
  have rpos : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  have r1 : ∀ a : ℝ, 0 ≤ a → 1 ≤ N ^ a := fun a ha ↦ Real.one_le_rpow hN ha
  set CT : ℝ := CT' + 1 with hCTdef
  have hCT1 : 1 ≤ CT := by rw [hCTdef]; linarith
  have hCTsq : CT' ≤ CT ^ 2 := by nlinarith
  set Q : ℝ := R * N ^ (3 / 4 * β) with hQ
  have hRQ : R ≤ Q := by rw [hQ]; exact le_mul_of_one_le_right hR0 (r1 _ (by positivity))
  refine hU.trans ?_
  have h1 : CT ^ 2 * N ^ (-1 + 23 / 16 * β) * R ^ (i + 1) ≤ CT * (N ^ (-1 + 23 / 16 * β) * G ^ 2) *
      (CT * (R * N ^ (3 / 4 * β))) ^ (i + 1) := by
    rw [← hQ, mul_pow]
    have : CT ^ 2 * N ^ (-1 + 23 / 16 * β) * R ^ (i + 1) =
        CT * (N ^ (-1 + 23 / 16 * β) * 1) * (CT * R ^ (i + 1)) := by ring
    rw [this]
    have := (rpos (-1 + 23 / 16 * β)).le
    have : CT ≤ CT ^ (i + 1) := le_self_pow₀ hCT1 (Nat.succ_ne_zero i)
    have : (1 : ℝ) ≤ G ^ 2 := one_le_pow₀ hG
    have : R ^ (i + 1) ≤ Q ^ (i + 1) := pow_le_pow_left₀ hR0 hRQ _
    gcongr
  refine le_trans ?_ h1
  have h2 : N ^ (-(9 / 4 : ℝ)) ≤ N ^ (-1 + 23 / 16 * β) * R := by
    calc N ^ (-(9 / 4 : ℝ)) ≤ N ^ (-1 + 23 / 16 * β) := rle _ _ (by linarith)
      _ = N ^ (-1 + 23 / 16 * β) * 1 := (mul_one _).symm
      _ ≤ N ^ (-1 + 23 / 16 * β) * R := mul_le_mul_of_nonneg_left hR1 (rpos _).le
  calc CT' * N ^ (-(9 / 4 : ℝ)) * R ^ i ≤ CT ^ 2 * (N ^ (-1 + 23 / 16 * β) * R) * R ^ i := by gcongr
    _ = CT ^ 2 * N ^ (-1 + 23 / 16 * β) * R ^ (i + 1) := by rw [pow_succ]; ring

/-- The Taylor term fits the growing row shape `N^(-1+23β/16) G²`. -/
theorem nodeRelN_deriv_bound_s_cyl_7_aux_letterTaylor (j i : ℕ) (hi : i ≤ j + 1)
    (N β G P rG Ct κ σ R L Rt Sz Kb Kn₀ cu : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β) (hβ1 : β ≤ 1 / 80) (hjβ : (j + 1 : ℝ) * β ≤ 3 / 20)
    (hP1 : 1 ≤ P) (hPG : P ≤ G)
    (hrG : 0 ≤ rG) (hCt : 0 ≤ Ct) (hκ : 0 < κ) (hκG : 1 ≤ κ * G) (hσ : 0 < σ) (hcu : 0 ≤ cu)
    (hσup : σ ≤ cu * Real.sqrt (κ * G) * N ^ (β / 2)) (hR1 : 1 ≤ R)
    (hL0 : 0 ≤ L) (hL : L ≤ Kb * (R * N ^ (3 / 4 * β))) (hKb : 1 ≤ Kb) (hKn₀ : 1 ≤ Kn₀)
    (hRt0 : 0 ≤ Rt) (hRt : Rt ≤ Kn₀ * (R * N ^ (3 / 4 * β)))
    (hSz0 : 0 ≤ Sz) (hSz : Sz ≤ 2 * Kn₀ * (N ^ (-2 + 2 * β) * G) * (R * N ^ (3 / 4 * β) * G + σ))
    (hGpow : G ^ (5 * j + 11) ≤ N ^ (1 / 2 : ℝ)) (hσlo : 3.2 * κ * N ^ β ≤ σ ^ 2) :
    (Ct * (∑ q ∈ Finset.range (j + 2), (40 * P ^ 3) ^ (q + 1)) * (N * rG * P) *
      (N ^ (-2 + 2 * β) * G) ^ 2 *
        (L + (1 + L + Rt + Sz / (N ^ (-2 + 2 * β) * G))) ^ i ≤
      (Ct * (j + 2) * 40 ^ (j + 2) * rG * (2 * Kb + 1 + 5 * Kn₀) ^ (j + 1) *
        ((1 + cu) * (1 + κ)) ^ (j + 1) + 1) * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) *
        ((Ct * (j + 2) * 40 ^ (j + 2) * rG * (2 * Kb + 1 + 5 * Kn₀) ^ (j + 1) *
          ((1 + cu) * (1 + κ)) ^ (j + 1) + 1) * R) ^ (i + 1)) ∧
    (Ct * (∑ q ∈ Finset.range (j + 2), (40 * P ^ 3) ^ (q + 1)) * (N * rG * P) *
      (N ^ (-2 + 2 * β) * G) ^ 2 *
        (L + (1 + L + Rt + Sz / (N ^ (-2 + 2 * β) * G))) ^ i ≤
      (Ct * (j + 2) * 40 ^ (j + 2) * rG * (2 * Kb + 1 + 5 * Kn₀) ^ (j + 1) *
        ((1 + cu) * (1 + κ)) ^ (j + 1) + 1) * (N ^ (-1 + 23 / 16 * β) * G ^ 2) *
        ((Ct * (j + 2) * 40 ^ (j + 2) * rG * (2 * Kb + 1 + 5 * Kn₀) ^ (j + 1) *
          ((1 + cu) * (1 + κ)) ^ (j + 1) + 1) * (R * N ^ (3 / 4 * β))) ^ (i + 1)) := by
  have hG : 1 ≤ G := by linarith
  have hU := nodeRelN_deriv_bound_s_cyl_7_aux_letterTaylorU j i hi N β G P rG Ct κ σ R L Rt Sz Kb
      Kn₀ cu hN hβ hβ1 hjβ hG hP1 hPG hrG hCt hκ hσ hcu hσup hR1 hL0 hL hKb hKn₀ hRt0
      hRt hSz0 hSz hGpow
  exact ⟨nodeRelN_deriv_bound_s_cyl_7_aux_letterTaylorP j i N β G κ σ R _ _ hN hβ hG hκ hκG hR1
      hGpow hσlo (by positivity) hU,
    nodeRelN_deriv_bound_s_cyl_7_aux_letterTaylorG i N β G R _ _ hN hβ hG hR1 (by positivity) hU⟩

end SolutionConstruction
end Ring
end EulerBlowup
