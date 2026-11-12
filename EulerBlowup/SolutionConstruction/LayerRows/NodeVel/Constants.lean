/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import EulerBlowup.Layer.Stage.NodeLip
import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsWired.Estimates
import EulerBlowup.TowerData.CentreWeight
import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import EulerBlowup.SolutionConstruction.LayerRows.DispValue
import CAS.CEGA

/-!
# Constants of the site amplitude and displacement rows

The constants of the displacement and site amplitude rows (`CSiteAmpsRing`, `NthrSiteAmpsRing`,
`CDispValRing`, `NthrDispValRing`, `CDispVal0Ring`, `NthrDispVal0Ring`) with their specifications
(`siteAmpsRing_spec`, `dispValRing_spec`, `dispVal0Ring_spec`), and the order-zero value bounds of
the layer velocity at a displaced site (`timeRows_vLayer_dispValue0_ring`). The facts
`nodeVelW2_prefix_*` that the time regularity proof reads give the smoothness of the node offsets
and of the layer velocity at the centre after the entry time, and `nodeVelW2_vanish_below` shows
that the weighted node velocity vanishes to every order before the end of the coast.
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

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- The constant of the site amplitude rows of a node recipe. -/
noncomputable def CSiteAmpsRing (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) : ℝ :=
  Classical.choose (Layer.nodeRows_piece_ring_s_pot_0_aux_siteAmps g Pr β Cg)

/-- The frequency threshold of the site amplitude rows. -/
noncomputable def NthrSiteAmpsRing (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hβ : 0 < β) (n : ℕ) : ℝ :=
  max
    (max
      (Classical.choose (Classical.choose_spec
        (Layer.nodeRows_piece_ring_s_pot_0_aux_siteAmps g Pr β Cg)).2)
    (Classical.choose (Layer.polylog_absorb (∑ j' ∈ Finset.range (n + 2),
      Layer.rowG (CSiteAmpsRing g Pr β Cg) j')
      (CSiteAmpsRing g Pr β Cg) (β / 8) (by positivity))))
    (Classical.choose (Layer.polylog_absorb (∑ j' ∈ Finset.range (n + 2),
      Layer.rowG (CSiteAmpsRing g Pr β Cg) j')
      (CSiteAmpsRing g Pr β Cg + Cg) (β / 8) (by positivity)))

/-- Site amplitude rows: beyond `NthrSiteAmpsRing`, the amplitude propagator, the tilt rate and the
related site amplitudes of a node recipe have rows with the constant `CSiteAmpsRing`. -/
theorem siteAmpsRing_spec (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hβ : 0 < β) (n : ℕ) :
    1 ≤ CSiteAmpsRing g Pr β Cg ∧
    (∀ (p : Layer.LayerParams), p.β = β → NthrSiteAmpsRing g Pr β Cg hβ n ≤ p.N →
      (∑ j' ∈ Finset.range (n + 2), Layer.rowG (CSiteAmpsRing g Pr β Cg) j') * Real.log p.N ^
        CSiteAmpsRing g Pr β Cg ≤ p.N ^ (β / 8) ∧
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      (ContDiffOn ℝ ∞ (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc t₁ B.τ)) ∧
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) t‖ ≤
          Layer.rowG (CSiteAmpsRing g Pr β Cg) j' * Real.log p.N ^ CSiteAmpsRing g Pr β Cg * L ^
            j' * ‖R.xi p.N t‖ ∧
        ‖iteratedDerivWithin j' (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc t₁ B.τ) t‖ ≤
          Layer.rowG (CSiteAmpsRing g Pr β Cg) j' * Real.log p.N ^ CSiteAmpsRing g Pr β Cg *
            (L + bbar * B.sigma κ) ^ j' * ‖R.Rhat t B.tIn (e 0)‖ ∧
        |iteratedDerivWithin j' (fun s ↦ R.Theta (Layer.ramp Pr B Nprev) p.thetaSeed s)
            (Icc t₁ B.τ) t| ≤
          Layer.rowG (CSiteAmpsRing g Pr β Cg) j' * Real.log p.N ^ CSiteAmpsRing g Pr β Cg *
            (L + bbar * B.sigma κ) ^ j' * (‖R.Rhat t B.tIn (e 0)‖ * p.thetaSeed) ∧
        |iteratedDerivWithin j' (fun s ↦ R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed s)
            (Icc t₁ B.τ) t| ≤
          Layer.rowG (CSiteAmpsRing g Pr β Cg) j' * Real.log p.N ^ CSiteAmpsRing g Pr β Cg *
            (L + bbar * B.sigma κ) ^ j' *
            (B.nu κ p.N * (‖R.Rhat t B.tIn (e 0)‖ * p.thetaSeed))) ∧
    ∀ (p : Layer.LayerParams), p.β = β → NthrSiteAmpsRing g Pr β Cg hβ n ≤ p.N →
      (∑ j' ∈ Finset.range (n + 2), Layer.rowG (CSiteAmpsRing g Pr β Cg) j') * Real.log p.N ^
            (CSiteAmpsRing g Pr β Cg + Cg) ≤
        p.N ^ (β / 8) := by
  have hc := Classical.choose_spec (Layer.nodeRows_piece_ring_s_pot_0_aux_siteAmps g Pr β Cg)
  have hN := Classical.choose_spec hc.2
  have hA :=
    Classical.choose_spec (Layer.polylog_absorb (∑ j' ∈ Finset.range (n + 2),
        Layer.rowG (CSiteAmpsRing g Pr β Cg) j')
      (CSiteAmpsRing g Pr β Cg) (β / 8) (by positivity))
  have hA' :=
    Classical.choose_spec (Layer.polylog_absorb (∑ j' ∈ Finset.range (n + 2),
        Layer.rowG (CSiteAmpsRing g Pr β Cg) j')
      (CSiteAmpsRing g Pr β Cg + Cg) (β / 8) (by positivity))
  refine ⟨hc.1, fun p hpβ hpN ↦
      ⟨hA p.N (((le_max_right _ _).trans (le_max_left _ _)).trans hpN), ?_⟩,
    fun p _ hpN ↦ hA' p.N ((le_max_right _ _).trans hpN)⟩
  exact hN p hpβ (((le_max_left _ _).trans (le_max_left _ _)).trans hpN)

/-- Order-zero value bounds of the layer velocity at a displaced site: the recipe rotation rate is
at most `C (log N)^C ν growth θ_seed`, with the value of the velocity at the displaced site
controlled. -/
theorem timeRows_vLayer_dispValue0_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      C * Real.log p.N ^ C ≤ p.N ^ (p.β / 16) ∧
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (d : ℝ → R2) (δ δN Cδ : ℝ), δ ≤ p.N ^ (-2 + 9 / 4 * p.β) → 1 ≤ Cδ →
      ∀ t ∈ Icc B.tIn B.τ, ‖d t‖ ≤ δ → |inner ℝ (R.xi p.N t) (d t)| ≤ δN →
        |R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| ≤
            C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed)) ∧
        |inner ℝ (R.xi p.N t) (Layer.vLayer Kop Pr p R Nprev χ₀ t (d t))| ≤
          C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * ‖R.xi p.N t‖ *
            p.N ^ (-(2 : ℝ)) ∧
        |inner ℝ (R.xi p.N t)
            (Layer.vLayer Kop Pr p R Nprev χ₀ t (d t) - Layer.vLayer Kop Pr p R Nprev χ₀ t 0)| ≤
          (C * Real.log p.N ^ C) * (2 * Cδ) ^ 21 * (δ * p.N ^ (1 - 13 / 8 * p.β)) *
            (B.nu κ p.N * p.thetaPark) ∧
        ∀ k : Fin 2,
        |Layer.vLayer Kop Pr p R Nprev χ₀ t (d t) k| ≤
            C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) +
            C * Real.log p.N ^ C * |R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| *
              ‖R.xi p.N t‖⁻¹ * δN +
            (C * Real.log p.N ^ C) * (2 * Cδ) ^ 21 * (δ * p.N ^ (-(13 / 8 * p.β))) *
              (B.nu κ p.N * p.thetaPark) := by
  classical
  rcases le_or_gt β 0 with hβ0 | hβpos
  · exact ⟨1, le_rfl, 0, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) (not_lt.2 hβ0)⟩
  rcases lt_or_ge (1 / 80 : ℝ) β with hβbig | hβ1
  · exact ⟨1, le_rfl, 0, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_le) (not_le.2 hβbig)⟩
  obtain ⟨N0, C0, hM⟩ := Layer.nvl_s_lit3_5_aux_mainX g Kop hK Pr β Cg hCg χ₀ hχ
  set C1 : ℝ := max C0 1
  have hC11 : 1 ≤ C1 := le_max_right _ _
  have hC0C1 : max C0 0 ≤ C1 := max_le_max le_rfl zero_le_one
  set C : ℝ := 64 * C1 + Cg + 1 with hCdef
  have hC1 : 1 ≤ C := by rw [hCdef]; linarith
  have hCge : C1 + Cg ≤ C := by rw [hCdef]; linarith
  have hC1C : C1 ≤ C := by linarith
  have hC64 : 64 * C1 ≤ C := by rw [hCdef]; linarith
  obtain ⟨Nlg, hNlg⟩ := Layer.polylog_absorb C C (β / 16) (by positivity)
  refine ⟨C, hC1, max N0 (max Nlg (Real.exp 1)), fun p hpβ hpN ↦ ?_⟩
  have hN0' : N0 ≤ p.N := le_trans (le_max_left _ _) hpN
  have hNlg' : Nlg ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hpN
  have hNe : Real.exp 1 ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hpN
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hlg1 : 1 ≤ Real.log p.N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have habs : C * Real.log p.N ^ C ≤ p.N ^ (p.β / 16) := by rw [hpβ]; exact hNlg p.N hNlg'
  refine ⟨habs, ?_⟩
  intro κ B R K Nprev hH hAmp d δ δN Cδ hδ hCδ t ht hdt hnd
  have hD21 : (1 : ℝ) ≤ (2 * Cδ) ^ 21 := one_le_pow₀ (by linarith)
  obtain ⟨hΩv, hv0, hnrm, hW⟩ := hM p hpβ hN0' R K Nprev hH hAmp t ht
  have hν0 : 0 ≤ B.nu κ p.N := by simp only [Layer.Background.nu]; positivity
  have hθP0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hθ0 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hg0 : 0 ≤ R.growth t := (hH.growth_pos t ht).le
  have hX0 : 0 ≤ B.nu κ p.N * (R.growth t * p.thetaSeed) := by positivity
  have hνθP0 : 0 ≤ B.nu κ p.N * p.thetaPark := by positivity
  have hX32 : B.nu κ p.N * (R.growth t * p.thetaSeed) ≤ 32 * (B.nu κ p.N * p.thetaPark) := by
    calc B.nu κ p.N * (R.growth t * p.thetaSeed) ≤
          B.nu κ p.N * (32 * p.thetaPark) := mul_le_mul_of_nonneg_left (hAmp t ht).2 hν0
      _ = 32 * (B.nu κ p.N * p.thetaPark) := by ring
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hdt
  have hδN0 : 0 ≤ δN := (abs_nonneg _).trans hnd
  have hdN : ‖d t‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) := hdt.trans hδ
  have hNc : 0 ≤ p.N ^ (-(13 / 8 * p.β)) := Real.rpow_nonneg hNpos.le _
  have hNa : 0 ≤ p.N ^ (-2 + p.β) := Real.rpow_nonneg hNpos.le _
  set K1 : ℝ := C1 * Real.log p.N ^ C1 with hK1
  have hup : C0 * Real.log p.N ^ C0 ≤ K1 := by
    rw [hK1]; exact BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le hC0C1 hlg1
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  have hlgC : Real.log p.N ^ C1 ≤ Real.log p.N ^ C := Real.rpow_le_rpow_of_exponent_le hlg1 hC1C
  have hlgCg : Real.log p.N ^ C1 * Real.log p.N ^ Cg ≤ Real.log p.N ^ C := by
    rw [← Real.rpow_add (by linarith)]; exact Real.rpow_le_rpow_of_exponent_le hlg1 hCge
  have hCK : 64 * K1 ≤ C * Real.log p.N ^ C := by
    rw [hK1]
    calc 64 * (C1 * Real.log p.N ^ C1) = (64 * C1) * Real.log p.N ^ C1 := by ring
      _ ≤ C * Real.log p.N ^ C := mul_le_mul hC64 hlgC (by positivity) (by linarith)
  have hCKg : 64 * K1 * Real.log p.N ^ Cg ≤ C * Real.log p.N ^ C := by
    rw [hK1]
    calc 64 * (C1 * Real.log p.N ^ C1) * Real.log p.N ^ Cg =
          (64 * C1) * (Real.log p.N ^ C1 * Real.log p.N ^ Cg) := by ring
      _ ≤ C * Real.log p.N ^ C := mul_le_mul hC64 hlgCg (by positivity) (by linarith)
  have hK1C : K1 ≤ C * Real.log p.N ^ C := by linarith
  have hClg1 : 1 ≤ C * Real.log p.N ^ C :=
    one_le_mul_of_one_le_of_one_le hC1 (Real.one_le_rpow hlg1 (by linarith))
  have hWn := hW (d t) hdN
  have h2β : p.N ^ (-(2 * p.β)) ≤ p.N ^ (-(13 / 8 * p.β)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by have := p.β_pos; linarith)
  have h94 : p.N * ‖d t‖ ^ 2 ≤ ‖d t‖ * p.N ^ (-(13 / 8 * p.β)) := by
    have h2 : p.N * ‖d t‖ ≤ p.N * p.N ^ (-2 + 9 / 4 * p.β) := mul_le_mul_of_nonneg_left hdN hNpos.le
    have h3 : p.N * p.N ^ (-2 + 9 / 4 * p.β) = p.N ^ (-1 + 9 / 4 * p.β) := by
      rw [show (-1 + 9 / 4 * p.β) = 1 + (-2 + 9 / 4 * p.β) by ring,
          Real.rpow_add hNpos (1 : ℝ) (-2 + 9 / 4 * p.β), Real.rpow_one]
    have h4 : p.N ^ (-1 + 9 / 4 * p.β) ≤ p.N ^ (-(13 / 8 * p.β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by have := p.β_le; have := p.β_pos; linarith)
    calc p.N * ‖d t‖ ^ 2 = (p.N * ‖d t‖) * ‖d t‖ := by ring
      _ ≤ (p.N * p.N ^ (-2 + 9 / 4 * p.β)) * ‖d t‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = p.N ^ (-1 + 9 / 4 * p.β) * ‖d t‖ := by rw [h3]
      _ ≤ p.N ^ (-(13 / 8 * p.β)) * ‖d t‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
      _ = _ := mul_comm _ _
  have hsum : p.N ^ (-(2 * p.β)) * ‖d t‖ + p.N * ‖d t‖ ^ 2 ≤ 2 * (δ * p.N ^ (-(13 / 8 * p.β))) := by
    have h1 : p.N ^ (-(2 * p.β)) * ‖d t‖ ≤ p.N ^ (-(13 / 8 * p.β)) * ‖d t‖ :=
      mul_le_mul_of_nonneg_right h2β (norm_nonneg _)
    have h2 : p.N ^ (-(13 / 8 * p.β)) * ‖d t‖ ≤ p.N ^ (-(13 / 8 * p.β)) * δ :=
      mul_le_mul_of_nonneg_left hdt hNc
    have h3 : ‖d t‖ * p.N ^ (-(13 / 8 * p.β)) ≤ δ * p.N ^ (-(13 / 8 * p.β)) :=
      mul_le_mul_of_nonneg_right hdt hNc
    calc p.N ^ (-(2 * p.β)) * ‖d t‖ + p.N * ‖d t‖ ^ 2 ≤ p.N ^ (-(13 / 8 * p.β)) * δ +
          δ * p.N ^ (-(13 / 8 * p.β)) :=
          add_le_add (h1.trans h2) (h94.trans h3)
      _ = 2 * (δ * p.N ^ (-(13 / 8 * p.β))) := by ring
  have hWr : ‖Layer.vLayer Kop Pr p R Nprev χ₀ t (d t) - Layer.vLayer Kop Pr p R Nprev χ₀ t 0 +
        R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t • Layer.shearCLM (R.xi p.N t) (d t)‖ ≤
      64 * K1 * (δ * p.N ^ (-(13 / 8 * p.β))) * (B.nu κ p.N * p.thetaPark) := by
    refine hWn.trans ?_
    have h1 : C0 * Real.log p.N ^ C0 * (B.nu κ p.N * (R.growth t * p.thetaSeed)) *
        (p.N ^ (-(2 * p.β)) * ‖d t‖ + p.N * ‖d t‖ ^ 2) ≤
        K1 * (32 * (B.nu κ p.N * p.thetaPark)) * (2 * (δ * p.N ^ (-(13 / 8 * p.β)))) := by
      have hs0 : 0 ≤ p.N ^ (-(2 * p.β)) * ‖d t‖ + p.N * ‖d t‖ ^ 2 := by positivity
      exact mul_le_mul (mul_le_mul hup hX32 hX0 hK10) hsum hs0 (by positivity)
    refine h1.trans (le_of_eq ?_)
    ring
  have hξ0 : R.xi p.N t ≠ 0 := Layer.structuredShearTimeRows_ring_s_asm_3_aux_xi_ne R K hH t ht
  have hξpos : 0 < ‖R.xi p.N t‖ := norm_pos_iff.2 hξ0
  have hshear_apply : ∀ (v : R2) (k : Fin 2), (Layer.shearCLM (R.xi p.N t) v) k =
      inner ℝ (R.xi p.N t) v * ((‖R.xi p.N t‖ ^ 2)⁻¹ * Layer.perp (R.xi p.N t) k) := fun v k ↦ by
    have h2 : (innerSL ℝ (R.xi p.N t)) v = inner ℝ (R.xi p.N t) v := by simp
    simp only [Layer.shearCLM, smul_apply, ContinuousLinearMap.smulRight_apply, h2, smul_smul,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hshear_k : ∀ k : Fin 2, |R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t *
      (Layer.shearCLM (R.xi p.N t) (d t)) k| ≤
      |R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| * ‖R.xi p.N t‖⁻¹ * δN := by
    intro k
    rw [hshear_apply, abs_mul, abs_mul, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hp : |Layer.perp (R.xi p.N t) k| ≤ ‖R.xi p.N t‖ :=
      (abs_apply_le_norm _ k).trans (le_of_eq (Tower.frame2D_facts_aux_norm_perp _))
    have hinv : |(‖R.xi p.N t‖ ^ 2)⁻¹| = (‖R.xi p.N t‖ ^ 2)⁻¹ := abs_of_nonneg (by positivity)
    rw [hinv]
    have h1 : (‖R.xi p.N t‖ ^ 2)⁻¹ * |Layer.perp (R.xi p.N t) k| ≤ ‖R.xi p.N t‖⁻¹ := by
      calc (‖R.xi p.N t‖ ^ 2)⁻¹ * |Layer.perp (R.xi p.N t) k| ≤
            (‖R.xi p.N t‖ ^ 2)⁻¹ * ‖R.xi p.N t‖ :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ = ‖R.xi p.N t‖⁻¹ := by field_simp
    calc |inner ℝ (R.xi p.N t) (d t)| * ((‖R.xi p.N t‖ ^ 2)⁻¹ * |Layer.perp (R.xi p.N t) k|)
        ≤ δN * ‖R.xi p.N t‖⁻¹ := mul_le_mul hnd h1 (by positivity) hδN0
      _ = ‖R.xi p.N t‖⁻¹ * δN := mul_comm _ _
  have hinner0 : inner ℝ (R.xi p.N t) ((Layer.shearCLM (R.xi p.N t)) (d t)) = 0 := by
    simp only [Layer.shearCLM, smul_apply, ContinuousLinearMap.smulRight_apply, inner_smul_right,
      Tower.frame2D_facts_aux_inner_self_perp, mul_zero]
  set v1 : R2 := Layer.vLayer Kop Pr p R Nprev χ₀ t (d t)
  set v0 : R2 := Layer.vLayer Kop Pr p R Nprev χ₀ t 0
  set Ω : ℝ := R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t
  set Sd : R2 := Layer.shearCLM (R.xi p.N t) (d t)
  set W : R2 := v1 - v0 + Ω • Sd with hWdef
  have hdecomp : v1 = v0 - Ω • Sd + W := by rw [hWdef]; abel
  have hC0C : C0 * Real.log p.N ^ C0 ≤ C * Real.log p.N ^ C := hup.trans hK1C
  have hN2 : 0 ≤ p.N ^ (-(2 : ℝ)) := Real.rpow_nonneg hNpos.le _
  refine ⟨hΩv.trans (mul_le_mul_of_nonneg_right hC0C hX0), ?_, ?_, ?_⟩
  · have h3 := hnrm (d t) hdN
    have hsc : inner ℝ (R.xi p.N t) v1 =
        ‖R.xi p.N t‖ * inner ℝ (‖R.xi p.N t‖⁻¹ • R.xi p.N t) v1 := by
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hξpos.ne', one_mul]
    rw [hsc, abs_mul, abs_of_pos hξpos]
    calc ‖R.xi p.N t‖ * |inner ℝ (‖R.xi p.N t‖⁻¹ • R.xi p.N t) v1|
        ≤ ‖R.xi p.N t‖ * (C0 * Real.log p.N ^ C0 *
          (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ ≤ ‖R.xi p.N t‖ * (C * Real.log p.N ^ C *
          (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0C hX0) hN2) (norm_nonneg _)
      _ = _ := by ring
  · have hb : inner ℝ (R.xi p.N t) (v1 - v0) = inner ℝ (R.xi p.N t) W := by
      have : v1 - v0 = W - Ω • Sd := by rw [hWdef]; abel
      rw [this, inner_sub_right, inner_smul_right, hinner0, mul_zero, sub_zero]
    rw [hb]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hξn : ‖R.xi p.N t‖ ≤ 0.65 * p.N * Real.log p.N ^ Cg := by
      have hst := (hH.stretch t ht).2
      have hγ := hH.gauge.gammaStar
      have hψ := hH.gauge.psi0_pos
      have hxi : ‖R.xi p.N t‖ = p.N * ‖R.xiN t‖ := by
        change ‖p.N • R.xiN t‖ = _; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
      rw [hxi]
      have h1 : 6.5 / p.psi0 ≤ 0.65 * p.gauge Cg := by
        unfold Layer.LayerParams.gammaStar at hγ
        have : 6.5 / p.psi0 = 0.65 * (10 / p.psi0) := by field_simp; ring
        rw [this]; exact mul_le_mul_of_nonneg_left hγ (by norm_num)
      unfold Layer.LayerParams.gauge at h1
      calc p.N * ‖R.xiN t‖ ≤ p.N * (0.65 * Real.log p.N ^ Cg) := mul_le_mul_of_nonneg_left
            (hst.trans h1) hNpos.le
        _ = _ := by ring
    have hN1β : p.N * p.N ^ (-(13 / 8 * p.β)) = p.N ^ (1 - 13 / 8 * p.β) := by
      rw [show (1 - 13 / 8 * p.β) = 1 + (-(13 / 8 * p.β)) by ring,
          Real.rpow_add hNpos (1 : ℝ) (-(13 / 8 * p.β)), Real.rpow_one]
    have hWr' : ‖W‖ ≤ 64 * K1 * (δ * p.N ^ (-(13 / 8 * p.β))) * (B.nu κ p.N * p.thetaPark) := hWr
    have h0f : 0 ≤ (C * Real.log p.N ^ C) * (δ * p.N ^ (1 - 13 / 8 * p.β)) *
        (B.nu κ p.N * p.thetaPark) := by positivity
    refine le_trans ?_ (le_trans (le_mul_of_one_le_left h0f hD21) (le_of_eq (by ring)))
    calc ‖R.xi p.N t‖ * ‖W‖ ≤
          (0.65 * p.N * Real.log p.N ^ Cg) *
          (64 * K1 * (δ * p.N ^ (-(13 / 8 * p.β))) * (B.nu κ p.N * p.thetaPark)) :=
          mul_le_mul hξn hWr' (norm_nonneg _) (by positivity)
      _ = 0.65 * (64 * K1 * Real.log p.N ^ Cg) * (δ * (p.N * p.N ^ (-(13 / 8 * p.β)))) *
          (B.nu κ p.N * p.thetaPark) := by ring
      _ ≤ 1 * (C * Real.log p.N ^ C) * (δ * (p.N * p.N ^ (-(13 / 8 * p.β)))) *
          (B.nu κ p.N * p.thetaPark) := by
          have h0 : 0 ≤ (δ * (p.N * p.N ^ (-(13 / 8 * p.β)))) * (B.nu κ p.N * p.thetaPark) := by
            positivity
          have h1 : 0.65 * (64 * K1 * Real.log p.N ^ Cg) ≤ 1 * (C * Real.log p.N ^ C) :=
            mul_le_mul (by norm_num) hCKg (by positivity) (by norm_num)
          calc 0.65 * (64 * K1 * Real.log p.N ^ Cg) * (δ * (p.N * p.N ^ (-(13 / 8 * p.β)))) *
                (B.nu κ p.N * p.thetaPark)
              = (0.65 * (64 * K1 * Real.log p.N ^ Cg)) *
                ((δ * (p.N * p.N ^ (-(13 / 8 * p.β)))) * (B.nu κ p.N * p.thetaPark)) := by ring
            _ ≤ (1 * (C * Real.log p.N ^ C)) *
                ((δ * (p.N * p.N ^ (-(13 / 8 * p.β)))) * (B.nu κ p.N * p.thetaPark)) :=
                mul_le_mul_of_nonneg_right h1 h0
            _ = _ := by ring
      _ = (C * Real.log p.N ^ C) * (δ * p.N ^ (1 - 13 / 8 * p.β)) * (B.nu κ p.N * p.thetaPark) := by
        rw [hN1β]; ring
  · intro k
    have hk : v1 k = v0 k - Ω * Sd k + W k := by
      rw [hdecomp]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hk]
    have hT0 : |v0 k| ≤ K1 * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) := by
      refine (abs_apply_le_norm _ k).trans (hv0.trans ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hup hX0) hNa
    have hT1 : |Ω * Sd k| ≤ |R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| * ‖R.xi p.N t‖⁻¹ *
        δN := hshear_k k
    have hT2 : |W k| ≤ 64 * K1 * (δ * p.N ^ (-(13 / 8 * p.β))) * (B.nu κ p.N * p.thetaPark) :=
      (abs_apply_le_norm _ k).trans hWr
    have habs3 : |v0 k - Ω * Sd k + W k| ≤ |v0 k| + |Ω * Sd k| + |W k| := by
      have := abs_sub (v0 k) (Ω * Sd k)
      have := abs_add_le (v0 k - Ω * Sd k) (W k)
      linarith
    refine habs3.trans ?_
    have hA : K1 * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) ≤
        C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1C hX0) hNa
    have hB : |R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| * ‖R.xi p.N t‖⁻¹ * δN ≤
        C * Real.log p.N ^ C * |R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| *
          ‖R.xi p.N t‖⁻¹ * δN := by
      have h0 : 0 ≤ |R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| * ‖R.xi p.N t‖⁻¹ * δN := by
        positivity
      calc _ =
            1 * (|R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed
              t| * ‖R.xi p.N t‖⁻¹ * δN) := (one_mul _).symm
        _ ≤ (C * Real.log p.N ^ C) *
            (|R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| * ‖R.xi p.N t‖⁻¹ * δN) :=
            mul_le_mul_of_nonneg_right hClg1 h0
        _ = _ := by ring
    have hCc : 64 * K1 * (δ * p.N ^ (-(13 / 8 * p.β))) * (B.nu κ p.N * p.thetaPark) ≤
        (C * Real.log p.N ^ C) * (2 * Cδ) ^ 21 * (δ * p.N ^ (-(13 / 8 * p.β))) *
          (B.nu κ p.N * p.thetaPark) := by
      have h1 : 64 * K1 * (δ * p.N ^ (-(13 / 8 * p.β))) * (B.nu κ p.N * p.thetaPark) ≤
          (C * Real.log p.N ^ C) * (δ * p.N ^ (-(13 / 8 * p.β))) * (B.nu κ p.N * p.thetaPark) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK (by positivity)) hνθP0
      have h0f : 0 ≤ (C * Real.log p.N ^ C) * (δ * p.N ^ (-(13 / 8 * p.β))) *
          (B.nu κ p.N * p.thetaPark) := by positivity
      exact h1.trans (le_trans (le_mul_of_one_le_left h0f hD21) (le_of_eq (by ring)))
    linarith [hT0, hT1, hT2, hA, hB, hCc]

/-- The constant of `timeRows_vLayer_dispValue_ring`. -/
def CDispValRing (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg Cg' : ℝ) (hCg : 0 ≤ Cg) (hCg' : 0 ≤ Cg') (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (h : Layer.StructuredShearTimeRowsRing g Kop Pr χ₀) : ℝ :=
      Classical.choose (timeRows_vLayer_dispValue_ring g Kop hK Pr β Cg Cg' hCg hCg' χ₀ hχ h)

/-- The frequency threshold of `timeRows_vLayer_dispValue_ring`. -/
def NthrDispValRing (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg Cg' : ℝ) (hCg : 0 ≤ Cg) (hCg' : 0 ≤ Cg') (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (h : Layer.StructuredShearTimeRowsRing g Kop Pr χ₀) : ℝ :=
      Classical.choose (Classical.choose_spec
          (timeRows_vLayer_dispValue_ring g Kop hK Pr β Cg Cg' hCg hCg' χ₀ hχ h)).2

/-- The displaced value rows of `timeRows_vLayer_dispValue_ring` with the named constant and
threshold. -/
theorem dispValRing_spec (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg Cg' : ℝ) (hCg : 0 ≤ Cg) (hCg' : 0 ≤ Cg') (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (h : Layer.StructuredShearTimeRowsRing g Kop Pr χ₀) :
    1 ≤ CDispValRing g Kop hK Pr β Cg Cg' hCg hCg' χ₀ hχ h ∧
    ∀ (p : Layer.LayerParams), p.β = β →
    NthrDispValRing g Kop hK Pr β Cg Cg' hCg hCg' χ₀ hχ h ≤ p.N →
      CDispValRing g Kop hK Pr β Cg Cg' hCg hCg' χ₀ hχ h * Real.log p.N ^ CDispValRing g Kop hK Pr β
        Cg Cg' hCg hCg' χ₀ hχ h ≤ p.N ^ (p.β / 16) ∧
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ → 0 ≤ bbar →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (Lg : ℝ), 1 ≤ Lg → L + bbar * B.sigma κ ≤ Lg →
      ∀ (d : ℝ → R2) (δ δ₁ δN Ωbar : ℝ), ContDiffOn ℝ ∞ d (Icc t₁ B.τ) →
      0 ≤ δ → δ ≤ min (1 / 8) (g.R₀ / 16) → (∀ s ∈ Icc t₁ B.τ, ‖d s‖ ≤ δ) →
      0 ≤ δ₁ → δ ≤ δ₁ → ∀ (Cδ : ℝ), 1 ≤ Cδ → δ₁ ≤ Cδ * (p.N ^ (-(2 : ℝ) + 4 * p.β) * p.gauge Cg') →
      (∀ a ≤ i + 1, ∀ s ∈ Icc t₁ B.τ, ‖iteratedDerivWithin a d (Icc t₁ B.τ) s‖ ≤ δ₁ * Lg ^ a) →
      0 ≤ δN → (∀ a ≤ i + 1, ∀ s ∈ Icc t₁ B.τ,
        |iteratedDerivWithin a (fun s ↦ inner ℝ (R.xi p.N s) (d s)) (Icc t₁ B.τ) s| ≤ δN * Lg ^ a) →
      0 ≤ Ωbar → (∀ a ≤ i + 1, ∀ s ∈ Icc t₁ B.τ,
        |iteratedDerivWithin a (fun s ↦ R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed s)
            (Icc t₁ B.τ) s| ≤ Ωbar * Lg ^ a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦ inner ℝ (R.xi p.N s)
            (Layer.vLayer Kop Pr p R Nprev χ₀ s (d s) - Layer.vLayer Kop Pr p R Nprev χ₀ s 0))
              (Icc t₁ B.τ) t| ≤
          Lg ^ j' * ((CDispValRing g Kop hK Pr β Cg Cg' hCg hCg' χ₀ hχ h * Real.log p.N ^
            CDispValRing g Kop hK Pr β Cg Cg' hCg hCg' χ₀ hχ h) * (2 * Cδ) ^ (5 * i + 21) *
            (δ₁ * p.N ^ (1 - 13 / 8 * p.β)) * (B.nu κ p.N * p.thetaPark)) ∧
        ∀ k : Fin 2,
        |iteratedDerivWithin j' (fun s ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s (d s) k)
            (Icc t₁ B.τ) t| ≤
          Lg ^ j' *
            (
              CDispValRing g Kop hK Pr β Cg Cg' hCg hCg' χ₀ hχ h * Real.log p.N ^
                CDispValRing g Kop hK Pr β Cg Cg' hCg hCg' χ₀ hχ h *
                (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) +
              CDispValRing g Kop hK Pr β Cg Cg' hCg hCg' χ₀ hχ h * Real.log p.N ^
                CDispValRing g Kop hK Pr β Cg Cg' hCg hCg' χ₀ hχ h *
                (|R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| +
                  (if 1 ≤ j' then Ωbar else 0)) *
                ‖R.xi p.N t‖⁻¹ * δN +
              (CDispValRing g Kop hK Pr β Cg Cg' hCg hCg' χ₀ hχ h * Real.log p.N ^
                CDispValRing g Kop hK Pr β Cg Cg' hCg hCg' χ₀ hχ h) * (2 * Cδ) ^ (5 * i + 21) *
                (δ₁ * p.N ^ (-(13 / 8 * p.β))) * (B.nu κ p.N * p.thetaPark) ) :=
  ⟨(Classical.choose_spec (timeRows_vLayer_dispValue_ring g Kop hK Pr β Cg Cg' hCg hCg' χ₀ hχ h)).1,
    Classical.choose_spec (Classical.choose_spec
            (timeRows_vLayer_dispValue_ring g Kop hK Pr β Cg Cg' hCg hCg' χ₀ hχ h)).2⟩

/-- The constant of `timeRows_vLayer_dispValue0_ring`. -/
def CDispVal0Ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) :
      ℝ := Classical.choose (timeRows_vLayer_dispValue0_ring g Kop hK Pr β Cg hCg χ₀ hχ)

/-- The frequency threshold of `timeRows_vLayer_dispValue0_ring`. -/
def NthrDispVal0Ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) :
      ℝ :=
      Classical.choose (Classical.choose_spec
          (timeRows_vLayer_dispValue0_ring g Kop hK Pr β Cg hCg χ₀ hχ)).2

/-- The order-zero displaced value bounds with the named constant and threshold. -/
theorem dispVal0Ring_spec (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) :
    1 ≤ CDispVal0Ring g Kop hK Pr β Cg hCg χ₀ hχ ∧
    ∀ (p : Layer.LayerParams), p.β = β → NthrDispVal0Ring g Kop hK Pr β Cg hCg χ₀ hχ ≤ p.N →
      CDispVal0Ring g Kop hK Pr β Cg hCg χ₀ hχ * Real.log p.N ^ CDispVal0Ring g Kop hK Pr β Cg hCg
        χ₀ hχ ≤ p.N ^ (p.β / 16) ∧
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (d : ℝ → R2) (δ δN Cδ : ℝ), δ ≤ p.N ^ (-2 + 9 / 4 * p.β) → 1 ≤ Cδ →
      ∀ t ∈ Icc B.tIn B.τ, ‖d t‖ ≤ δ → |inner ℝ (R.xi p.N t) (d t)| ≤ δN →
        |R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| ≤
            CDispVal0Ring g Kop hK Pr β Cg hCg χ₀ hχ * Real.log p.N ^ CDispVal0Ring g Kop hK Pr β Cg
            hCg χ₀ hχ * (B.nu κ p.N * (R.growth t * p.thetaSeed)) ∧
        |inner ℝ (R.xi p.N t) (Layer.vLayer Kop Pr p R Nprev χ₀ t (d t))| ≤
          CDispVal0Ring g Kop hK Pr β Cg hCg χ₀ hχ * Real.log p.N ^ CDispVal0Ring g Kop hK Pr β Cg
            hCg χ₀ hχ * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * ‖R.xi p.N t‖ *
            p.N ^ (-(2 : ℝ)) ∧
        |inner ℝ (R.xi p.N t)
            (Layer.vLayer Kop Pr p R Nprev χ₀ t (d t) - Layer.vLayer Kop Pr p R Nprev χ₀ t 0)| ≤
          (CDispVal0Ring g Kop hK Pr β Cg hCg χ₀ hχ * Real.log p.N ^ CDispVal0Ring g Kop
            hK Pr β Cg hCg χ₀ hχ) * (2 * Cδ) ^ 21 * (δ * p.N ^ (1 - 13 / 8 * p.β)) *
            (B.nu κ p.N * p.thetaPark) ∧
        ∀ k : Fin 2,
        |Layer.vLayer Kop Pr p R Nprev χ₀ t (d t) k| ≤
            CDispVal0Ring g Kop hK Pr β Cg hCg χ₀ hχ * Real.log p.N ^ CDispVal0Ring g Kop hK Pr β Cg
              hCg χ₀ hχ * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) +
            CDispVal0Ring g Kop hK Pr β Cg hCg χ₀ hχ * Real.log p.N ^ CDispVal0Ring g Kop hK Pr β Cg
              hCg χ₀ hχ * |R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| *
                ‖R.xi p.N t‖⁻¹ * δN +
            (CDispVal0Ring g Kop hK Pr β Cg hCg χ₀ hχ * Real.log p.N ^ CDispVal0Ring g Kop
              hK Pr β Cg hCg χ₀ hχ) * (2 * Cδ) ^ 21 * (δ * p.N ^ (-(13 / 8 * p.β))) *
              (B.nu κ p.N * p.thetaPark) :=
  ⟨(Classical.choose_spec (timeRows_vLayer_dispValue0_ring g Kop hK Pr β Cg hCg χ₀ hχ)).1,
    Classical.choose_spec (Classical.choose_spec
            (timeRows_vLayer_dispValue0_ring g Kop hK Pr β Cg hCg χ₀ hχ)).2⟩

/-- Every time before `Tstar` lies in some stage. -/
theorem nodeVelW2_prefix_aux_locate {pde : Tower.PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    (NStar Cr Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (s : ℝ)
    (hs : s ∈ Ico 0 T.pl.Tstar) :
    ∃ k, T.pl.t k ≤ s ∧ s < T.pl.t (k + 1) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hex : ∃ k, s < T.pl.t k := by
    have h := hSF.t_tendsto.eventually (lt_mem_nhds hs.2)
    obtain ⟨k, hk⟩ := h.exists
    exact ⟨k, hk⟩
  classical
  let k₀ := Nat.find hex
  have hk₀ : s < T.pl.t k₀ := Nat.find_spec hex
  have hk₀pos : k₀ ≠ 0 := by
    intro h0
    have : s < T.pl.t 0 := by rw [← h0]; exact hk₀
    rw [hSF.t_zero] at this
    exact absurd hs.1 (not_le.2 this)
  refine ⟨k₀ - 1, ?_, by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk₀pos)]; exact hk₀⟩
  have hmin := Nat.find_min hex (show k₀ - 1 < k₀ by omega)
  exact not_lt.1 hmin

/-- The node offsets are smooth after their entry times. -/
theorem nodeVelW2_prefix_nodeRel_contDiffAt {pde : Tower.PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    {hK : Ring3D.KaxiFacts g.r₀ K} {χ₀ : R2 → ℝ} {hχ : Layer.IsCorrectorBumpN g χ₀}
    (NStar Cr Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (m : ℕ) : ∀ s ∈ Ioo (T.pl.tIn m) T.pl.Tstar, ContDiffAt ℝ ∞ (T.nodeRel m) s := by
  intro s hs
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have h0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← hSF.t_zero]; exact hSF.t_strictMono.monotone (Nat.zero_le _)
  have h := siteRows_of_nodeRows_ring_s_pot_1_aux_nodeRelSmooth NStar Cr Cg K hK χ₀ hχ T hΘ m h0
  refine h.contDiffAt ?_
  exact inter_mem (Ici_mem_nhds hs.1) (Iio_mem_nhds hs.2)

/-- The layer velocity at the centre is smooth after the entry time. -/
theorem nodeVelW2_prefix_uL_contDiffAt (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (m : ℕ) (hm : 1 ≤ m) :
    ∀ s ∈ Ioo (T.pl.tIn m) T.pl.Tstar, ContDiffAt ℝ ∞ (fun s ↦ T.pl.uL m s 0) s := by
  intro s hs
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have h0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← hSF.t_zero]; exact hSF.t_strictMono.monotone (Nat.zero_le _)
  obtain ⟨k, -, hk2⟩ := nodeVelW2_prefix_aux_locate NStar Cr Cg T hT s ⟨h0.trans hs.1.le, hs.2⟩
  obtain ⟨thr4, Kc', hKc', hNring⟩ := hΘ.nring
  set k₂ : ℕ := max (k + 1) (max 2 m)
  have hsk₂ : s < T.pl.t k₂ := hk2.trans_le (hSF.t_strictMono.monotone (le_max_left _ _))
  obtain ⟨-, -, hu⟩ := fanBridge_layer_cut NStar Cr Cg thr4 Kc' hKc' hNring hΘ.cg K hK
      χ₀ hχ η hΘ.cutR
    T hT hΘ m hm k₂ ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
  have h0U : (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    change -(3 * g.r₀ / 4) < (0 : R2) 1; simp; linarith [g.r₀_pos]
  rw [contDiffAt_euclidean]
  intro c
  have h1 : ContDiffOn ℝ ∞ (fun s ↦ if T.pl.tIn m ≤ s then T.pl.uL m s 0 c else 0)
      (Iic (T.pl.t k₂)) :=
    (hu c).comp (contDiffOn_id.prodMk contDiffOn_const) (fun s (hs : s ∈ Iic (T.pl.t k₂)) ↦
      (⟨hs, h0U⟩ : (s, (0 : R2)) ∈ Iic (T.pl.t k₂) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)))
  have h2 : ContDiffAt ℝ ∞ (fun s ↦ if T.pl.tIn m ≤ s then T.pl.uL m s 0 c else 0) s :=
    h1.contDiffAt (Iic_mem_nhds hsk₂)
  have hev : (fun s ↦ if T.pl.tIn m ≤ s then T.pl.uL m s 0 c else 0) =ᶠ[𝓝 s] fun s ↦
      T.pl.uL m s 0 c := by
    filter_upwards [Ioi_mem_nhds hs.1] with τ hτ
    exact ite_eq_left (le_of_lt hτ)
  exact h2.congr_of_eventuallyEq hev.symm

/-- The manoeuvre plus the coast `(8/5) / varpiS(m - 1)` ends before `t_m`, which is before
`Tstar`. -/
theorem nodeVelW2_prefix_zone {pde : Tower.PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    (NStar Cr Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (m : ℕ) (hm : 1 ≤ m) :
    T.pl.manStart m + (8 / 5) / T.pl.varpiS (m - 1) < T.pl.t m ∧ T.pl.t m < T.pl.Tstar := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hϖ : 0 < T.pl.varpiS (m - 1) := by
    have h := (SolutionConstruction.fan_sched_aux_pos NStar T.pl hT.toCore (m - 1)).2
    exact h
  have hpark : (37 / 20 : ℝ) ≤ T.pl.slow (m - 1) (T.pl.t m) :=
    (hT.state m hm).1.S9_slowPark m hm le_rfl
  have e : T.pl.slow (m - 1) (T.pl.t m) =
      T.pl.varpiS (m - 1) * (T.pl.t m - T.pl.manStart (m - 1 + 1)) := by
    rfl
  rw [e, Nat.sub_add_cancel hm] at hpark
  refine ⟨?_, hSF.t_lt m⟩
  have h1 : (8 / 5 : ℝ) / T.pl.varpiS (m - 1) < T.pl.t m - T.pl.manStart m := by
    rw [div_lt_iff₀ hϖ]
    linarith
  linarith

/-- The node background of layer `m` has flat value `Aflat4 m`, scale `sqrt (κc Aflat4)` and
`ν = N sqrt (κc / Aflat4)`. -/
theorem nodeVelW2_prefix_nbgAflat (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (m : ℕ) (hm : 1 ≤ m) :
    ∀ τ' ∈ Ioo (T.pl.tIn m) T.pl.Tstar,
      (T.nbg m τ').Aflat = T.pl.Aflat4 m ∧ (T.nbg m τ').sigma κc = Real.sqrt (κc * T.pl.Aflat4 m) ∧
      (∀ N, (T.nbg m τ').nu κc N = N * Real.sqrt (κc / T.pl.Aflat4 m)) := by
  intro τ' hτ'
  have hsf := staircase_facts_ring NStar Cr Cg T hT
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have hred : T.StateRed Cg m := (hT.state m hm).1
  have htIn0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← hsf.t_zero]; exact hmono (Nat.zero_le _)
  have htInT : T.pl.tIn m < T.pl.Tstar := hτ'.1.trans hτ'.2
  have hc0 := hΘ.core (T.pl.tIn m) htIn0 htInT
  have hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn m)) 0 := by
    intro i hi
    obtain ⟨Cε, -, hjets⟩ := hT.jets
    exact (hjets i (T.pl.tIn m) (show T.pl.t i ≤ T.pl.t (m - 1) from hmono (by omega)) htInT).diffθ
  have hins : T.node m (T.pl.tIn m) = T.xc (T.pl.tIn m) := hred.node_ins m hm (by omega)
  exact Tower.K0e_nbg_Aflat T m τ' hτ'.1.le hc0.fderiv hc0.differentiableAt hdiff hins

/-- The recipe rotation rate is `sgnAmp exp(imu) Omega_m`. -/
theorem nodeVelW2_prefix_Omega_dict (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (m : ℕ) (hm : 1 ≤ m) (τ' : ℝ)
    (hτ' : τ' ∈ Ioo (T.pl.tIn m) T.pl.Tstar)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ')) (hR : T.IsKinOnRing m τ' R) :
    ∀ t' ∈ Icc (T.pl.tIn m) τ',
      R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1))) (T.pl.P m).thetaSeed t' =
        Tower.TowerData.sgnAmp * Real.exp ((T.nbg m τ').imu t') * T.pl.Omega m t' := by
  intro t' ht'
  obtain ⟨-, -, hnu⟩ := nodeVelW2_prefix_nbgAflat NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm τ' hτ'
  have hm0 : m ≠ 0 := by omega
  have hNm : (T.pl.P m).N = T.pl.N m := by unfold Tower.TowerData.N; rw [ite_eq_right hm0]
  have hwhat : R.whatD t' = Real.exp ((T.nbg m τ').imu t') * T.pl.whatD m t' := by
    rw [(Tower.K0h_growth_eq T m τ' R hR t' ht').2]
    unfold Layer.NodeRecipeKin.whatDc
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hramp : Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)) t' = T.pl.ramp m t' := rfl
  have hΩT : T.pl.Omega m t' =
      Tower.TowerData.sgnAmp * (T.pl.nu m *
        (T.pl.ramp m t' * (T.pl.P m).thetaSeed * T.pl.whatD m t')) := by
    unfold Tower.TowerData.Omega; rw [ite_eq_right hm0]
  unfold Layer.NodeRecipeKin.Omega
  rw [hNm, hnu, hramp, hwhat, hΩT]
  unfold Tower.TowerData.nu Tower.TowerData.sgnAmp
  ring

/-- The node offsets are at most `N^(-2+2β) P`. -/
theorem nodeVelW2_prefix_dist1 {pde : Tower.PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    (NStar Cr Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (m : ℕ) (hm : 1 ≤ m) :
    ∀ s ∈ Ico (T.pl.tIn m) T.pl.Tstar, ‖T.nodeRel m s‖ ≤
      T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m := by
  intro s hs
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have h0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← hSF.t_zero]; exact hSF.t_strictMono.monotone (Nat.zero_le _)
  obtain ⟨k, -, hk2⟩ := nodeVelW2_prefix_aux_locate NStar Cr Cg T hT s ⟨h0.trans hs.1, hs.2⟩
  set k₁ : ℕ := max (k + 1) m
  have hsk₁ : s < T.pl.t k₁ := hk2.trans_le (hSF.t_strictMono.monotone (le_max_left _ _))
  have hI : T.pl.t k₁ ∈ T.pl.I k₁ := ⟨le_rfl, hSF.t_strictMono.monotone (Nat.le_succ _)⟩
  exact (hT.older k₁ (hm.trans (le_max_right _ _)) _ hI m hm (le_max_right _ _)).1.Lnode.dist s
      ⟨hs.1, hsk₁.le⟩

/-- `⟨ξ_m, nodeRel_m⟩` and `Omega_m` are smooth after the entry time. -/
theorem nodeVelW2_prefix_xiOffset_Omega_contDiffAt (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (m : ℕ) (hm : 1 ≤ m) :
    ∀ s ∈ Ioo (T.pl.tIn m) T.pl.Tstar,
      ContDiffAt ℝ ∞ (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s)) s ∧
      ContDiffAt ℝ ∞ (T.pl.Omega m) s := by
  intro s hs
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have h0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← hSF.t_zero]; exact hSF.t_strictMono.monotone (Nat.zero_le _)
  obtain ⟨k, -, hk2⟩ := nodeVelW2_prefix_aux_locate NStar Cr Cg T hT s ⟨h0.trans hs.1.le, hs.2⟩
  set k₁ : ℕ := max (k + 1) m
  have hsk₁ : s < T.pl.t k₁ := hk2.trans_le (hSF.t_strictMono.monotone (le_max_left _ _))
  have hI : T.pl.t k₁ ∈ T.pl.I k₁ := ⟨le_rfl, hSF.t_strictMono.monotone (Nat.le_succ _)⟩
  obtain ⟨-, -, hξs, hRhat, -, -⟩ :=
    fanBridge_kin_facts NStar Cr Cg K hK χ₀ hχ η T hT hΘ.core m k₁ hm (le_max_right _ _) _ hI
  have hmem : Icc (T.pl.tIn m) (T.pl.t k₁) ∈ 𝓝 s := Icc_mem_nhds hs.1 hsk₁
  have hm0 : m ≠ 0 := by omega
  have hxi : ContDiffOn ℝ ∞ (T.pl.xi m) (Icc (T.pl.tIn m) (T.pl.t k₁)) :=
    hξs.const_smul (T.pl.N m)
  have h1 : ContDiffAt ℝ ∞ (T.pl.xi m) s := hxi.contDiffAt hmem
  have h2 : ContDiffAt ℝ ∞ (T.nodeRel m) s :=
    nodeVelW2_prefix_nodeRel_contDiffAt NStar Cr Cg T hT hΘ m s hs
  refine ⟨h1.inner ℝ h2, ?_⟩
  have hwhat : ContDiffOn ℝ ∞ (T.pl.whatD m) (Icc (T.pl.tIn m) (T.pl.t k₁)) := by
    have hsl : ContDiffOn ℝ ∞ (fun s ↦ T.pl.Rhat m s (T.pl.tIn m)) (Icc (T.pl.tIn m) (T.pl.t k₁)) :=
      hRhat.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦
        ⟨hs, ⟨le_rfl, hs.1.trans hs.2⟩⟩)
    have h := ((ContinuousLinearMap.apply ℝ R2 (e 0)).contDiff.comp_contDiffOn hsl)
    have h' := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn h
    exact h'.congr fun s _ ↦ rfl
  have hramp : ContDiff ℝ ∞ (T.pl.ramp m) := by
    unfold Tower.TowerData.ramp; exact Pr.hw.smooth.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hΩ : ContDiffOn ℝ ∞ (T.pl.Omega m) (Icc (T.pl.tIn m) (T.pl.t k₁)) := by
    have h : ContDiffOn ℝ ∞ (fun s ↦
        Tower.TowerData.sgnAmp * (T.pl.nu m *
          (T.pl.ramp m s * (T.pl.P m).thetaSeed * T.pl.whatD m s)))
        (Icc (T.pl.tIn m) (T.pl.t k₁)) :=
      contDiffOn_const.mul (contDiffOn_const.mul
        ((hramp.contDiffOn.mul contDiffOn_const).mul hwhat))
    exact h.congr (fun s _ ↦ by unfold Tower.TowerData.Omega; rw [ite_eq_right hm0])
  exact hΩ.contDiffAt hmem

/-- Each layer is realised on the ring at every horizon after its entry time. -/
theorem nodeVelW2_prefix_realisedAt (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (m : ℕ) (hm : 1 ≤ m) :
    ∀ τ' ∈ Ioo (T.pl.tIn m) T.pl.Tstar, T.RealisedAtRing K χ₀ m τ' := by
  intro τ' hτ'
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have h0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← hSF.t_zero]; exact hSF.t_strictMono.monotone (Nat.zero_le _)
  obtain ⟨k, -, hk2⟩ := nodeVelW2_prefix_aux_locate NStar Cr Cg T hT τ' ⟨h0.trans hτ'.1.le, hτ'.2⟩
  set k' : ℕ := max k m
  have hk'1 : 1 ≤ k' := hm.trans (le_max_right _ _)
  have hτk : τ' ≤ T.pl.t (k' + 1) := hk2.le.trans (hSF.t_strictMono.monotone (by omega))
  have hT1 : T.pl.t (k' + 1) < T.pl.Tstar := hSF.t_lt _
  obtain ⟨_, hrunK⟩ := hT.run k' hk'1
  have hreal : T.RealisedAtRing K χ₀ m (T.pl.t (k' + 1)) := hrunK.kin_realised m hm (by omega)
  have hreg : ∀ u ∈ Icc (T.pl.tIn m) (T.pl.t (k' + 1)),
      DifferentiableWithinAt ℝ (T.node m) (Icc (T.pl.tIn m) (T.pl.t (k' + 1))) u := by
    intro u hu
    have hsub : Icc (T.pl.tIn m) (T.pl.t (k' + 1)) ⊆ Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar :=
      fun v hv ↦ ⟨hv.1, hv.2.trans_lt hT1⟩
    exact (((hΘ.node m).differentiableOn (by simp)) u (hsub hu)).mono hsub
  exact Tower.realisedAtRing_restrict K χ₀ T m (T.pl.t (k' + 1)) τ' ⟨hτ'.1.le, hτk⟩ hτ'.1 hreg hreal

/-- Before the end of the coast the weighted node velocity has zero time derivatives. -/
private theorem nodeVelW2_vanish_below_aux_vanish (T : Tower.TowerData g κc Pr) (m : ℕ) (hm : 1 ≤ m)
    (F : ℝ → R2) (t : ℝ)
    (ht : T.pl.slow (m - 1) t < 8 / 5) (j : ℕ) :
    iteratedDerivWithin j (fun s ↦ T.cwt m s • F s) (Ici 0) t = 0 := by
  have hcont : Continuous (T.pl.slow (m - 1)) := by
    have : T.pl.slow (m - 1) = fun s ↦ T.pl.varpiS (m - 1) * (s - T.pl.manStart (m - 1 + 1)) := by
      rfl
    rw [this]; exact continuous_const.mul (continuous_id.sub continuous_const)
  have hopen : IsOpen {s : ℝ | T.pl.slow (m - 1) s < 8 / 5} := isOpen_lt hcont continuous_const
  have hev : (fun s ↦ T.cwt m s • F s) =ᶠ[𝓝 t] fun _ ↦ (0 : R2) := by
    filter_upwards [hopen.mem_nhds ht] with s hs
    have hc : T.cwt m s = 0 := by
      have e : T.cwt m s = T.chiK (m - 1) s := by
        rw [show T.cwt m s = T.cwt ((m - 1) + 1) s by rw [Nat.sub_add_cancel hm],
            Tower.TowerData.cwt_succ_eq]
      rw [e]
      exact T.chiK_eq_zero_of_slow_le (m - 1) s (le_of_lt hs)
    rw [hc, zero_smul]
  have hevW : (fun s ↦ T.cwt m s • F s) =ᶠ[𝓝[Ici 0] t] fun _ ↦ (0 : R2) :=
    hev.filter_mono nhdsWithin_le_nhds
  have hz : ∀ n, iteratedDerivWithin n (fun _ : ℝ ↦ (0 : R2)) (Ici 0) = fun _ ↦ 0 := by
    intro n
    induction n with
    | zero => funext x; simp
    | succ k ih => funext x; rw [iteratedDerivWithin_succ, ih]; simp
  rw [hevW.iteratedDerivWithin_eq (hev.self_of_nhds), hz]

/-- Before the end of the coast the slow time is below `8/5`. -/
theorem nodeVelW2_vanish_below_aux_slow_lt (T : Tower.TowerData g κc Pr) (m : ℕ) (hm : 1 ≤ m)
    (hϖ : 0 < T.pl.varpiS (m - 1)) (t : ℝ)
    (ht : t < T.pl.manStart m + (8 / 5) / T.pl.varpiS (m - 1)) : T.pl.slow (m - 1) t < 8 / 5 := by
  have e : T.pl.slow (m - 1) t = T.pl.varpiS (m - 1) * (t - T.pl.manStart (m - 1 + 1)) := by rfl
  rw [e, Nat.sub_add_cancel hm]
  have h1 : t - T.pl.manStart m < (8 / 5) / T.pl.varpiS (m - 1) := by linarith
  calc T.pl.varpiS (m - 1) * (t - T.pl.manStart m) <
        T.pl.varpiS (m - 1) * ((8 / 5) / T.pl.varpiS (m - 1)) :=
        mul_lt_mul_of_pos_left h1 hϖ
    _ = 8 / 5 := mul_div_cancel₀ _ hϖ.ne'

/-- The weighted velocity `cwt m F` vanishes to every order before the end of the coast. -/
theorem nodeVelW2_vanish_below (T : Tower.TowerData g κc Pr) (m : ℕ) (hm : 1 ≤ m)
    (hϖ : 0 < T.pl.varpiS (m - 1))
    (F : ℝ → R2) (t : ℝ) (ht : t < T.pl.manStart m + (8 / 5) / T.pl.varpiS (m - 1)) (j : ℕ) :
    iteratedDerivWithin j (fun s ↦ T.cwt m s • F s) (Ici 0) t = 0 :=
  nodeVelW2_vanish_below_aux_vanish T m hm F t (nodeVelW2_vanish_below_aux_slow_lt T m hm hϖ t ht) j

/-- Iterated derivatives within `[a, b]` and within `[0, ∞)` agree for smooth functions. -/
theorem timeReg_layer_nodeVel_ring_aux_IciIcc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (f : ℝ → F) (t : ℝ) (ht : t ∈ Icc a b) (hf : ContDiffAt ℝ ∞ f t) (p : ℕ) :
    iteratedDerivWithin p f (Icc a b) t = iteratedDerivWithin p f (Ici 0) t := by
  have h1 := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hf.of_le (by exact_mod_cast le_top)) ht (n := p)
  have h2 := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (hf.of_le (by exact_mod_cast le_top))
    (show t ∈ Ici (0 : ℝ) from ha.trans ht.1) (n := p)
  rw [h1, h2]

/-- Iterated derivatives within `[a, b]` and within `[a₀, ∞)` agree for smooth functions. -/
theorem timeReg_layer_nodeVel_ring_aux_IciIcc' {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    {a₀ a b : ℝ} (ha : a₀ ≤ a) (hab : a < b)
    (f : ℝ → F) (t : ℝ) (ht : t ∈ Icc a b) (hf : ContDiffAt ℝ ∞ f t) (p : ℕ) :
    iteratedDerivWithin p f (Icc a b) t = iteratedDerivWithin p f (Ici a₀) t := by
  have h1 := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hf.of_le (by exact_mod_cast le_top)) ht (n := p)
  have h2 := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici a₀)
      (hf.of_le (by exact_mod_cast le_top))
    (show t ∈ Ici a₀ from ha.trans ht.1) (n := p)
  rw [h1, h2]

/-- Rows of `c u` on a window from rows `Cw^j` of `c` and `Bv^j Lv` of `u`. -/
theorem timeReg_layer_nodeVel_ring_aux_glueWin (c : ℝ → ℝ) (u : ℝ → R2)
    (w0 τ' Cw Bv Lv : ℝ) (n : ℕ)
    (hw0 : 0 ≤ w0) (hτ : w0 < τ') (hCw : 0 ≤ Cw) (hBv : 0 ≤ Bv) (hLv : 0 ≤ Lv)
    (hcs : ∀ s ∈ Icc w0 τ', ContDiffAt ℝ ∞ c s) (hus : ∀ s ∈ Icc w0 τ', ContDiffAt ℝ ∞ u s)
    (hcr : ∀ j ≤ n, ∀ s ∈ Icc w0 τ', |iteratedDerivWithin j c (Ici 0) s| ≤ Cw ^ j)
    (hur : ∀ j ≤ n, ∀ s ∈ Icc w0 τ', ‖iteratedDerivWithin j u (Icc w0 τ') s‖ ≤ Bv ^ j * Lv) :
    ∀ j ≤ n, ∀ t ∈ Icc w0 τ', ‖iteratedDerivWithin j (fun s ↦ c s • u s) (Ici 0) t‖ ≤
      2 ^ j * (Cw + Bv) ^ j * Lv := by
  intro j hj t htI
  have hcOn : ContDiffOn ℝ ∞ c (Icc w0 τ') := fun s hs ↦ (hcs s hs).contDiffWithinAt
  have huOn : ContDiffOn ℝ ∞ u (Icc w0 τ') := fun s hs ↦ (hus s hs).contDiffWithinAt
  have hcuAt : ContDiffAt ℝ ∞ (fun s ↦ c s • u s) t := (hcs t htI).smul (hus t htI)
  rw [← timeReg_layer_nodeVel_ring_aux_IciIcc hw0 hτ (fun s ↦ c s • u s) t htI hcuAt j]
  have hU : UniqueDiffOn ℝ (Icc w0 τ') := uniqueDiffOn_Icc hτ
  have hLeib := norm_iteratedFDerivWithin_smul_le hcOn huOn hU htI (n := j)
      (by exact_mod_cast le_top)
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at hLeib
  refine hLeib.trans ?_
  have hterm : ∀ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i c (Icc w0 τ') t‖ * ‖iteratedFDerivWithin ℝ
        (j - i) u (Icc w0 τ') t‖ ≤
        (j.choose i : ℝ) * (Cw ^ i * (Bv ^ (j - i) * Lv)) := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
        norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    have h1 : ‖iteratedDerivWithin i c (Icc w0 τ') t‖ ≤ Cw ^ i := by
      rw [timeReg_layer_nodeVel_ring_aux_IciIcc hw0 hτ c t htI (hcs t htI) i, Real.norm_eq_abs]
      exact hcr i (hij.trans hj) t htI
    have h2 : ‖iteratedDerivWithin (j - i) u (Icc w0 τ') t‖ ≤ Bv ^ (j - i) * Lv :=
      hur (j - i) (by omega) t htI
    have := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    calc (j.choose i : ℝ) * ‖iteratedDerivWithin i c (Icc w0 τ') t‖ * ‖iteratedDerivWithin (j - i)
          u (Icc w0 τ') t‖
        = (j.choose i : ℝ) * (‖iteratedDerivWithin i c (Icc w0 τ') t‖ * ‖iteratedDerivWithin
          (j - i) u (Icc w0 τ') t‖) := by ring
      _ ≤ (j.choose i : ℝ) * (Cw ^ i * (Bv ^ (j - i) * Lv)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  have hbin : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Cw ^ i * (Bv ^ (j - i) * Lv)) =
      (Cw + Bv) ^ j * Lv := by
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hbin]
  have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h2 : 0 ≤ (Cw + Bv) ^ j * Lv := by positivity
  nlinarith

/-- Iterated derivatives of a component are components of iterated derivatives. -/
theorem timeReg_layer_nodeVel_ring_aux_comp (u : ℝ → R2) (s : Set ℝ)
    (hs : UniqueDiffOn ℝ s) (n : ℕ)
    (t : ℝ) (ht : t ∈ s)
    (hu : ContDiffOn ℝ n u s) (k : Fin 2) :
    iteratedDerivWithin n (fun x ↦ u x k) s t = (iteratedDerivWithin n u s t) k := by
  have h := ContinuousLinearMap.iteratedFDerivWithin_comp_left
      (EuclideanSpace.proj (𝕜 := ℝ) k : R2 →L[ℝ] ℝ) (hu t ht) hs ht le_rfl
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
  have h2 : (fun x ↦ u x k) = (EuclideanSpace.proj (𝕜 := ℝ) k : R2 →L[ℝ] ℝ) ∘ u := by funext x; simp
  rw [h2, h]; simp

/-- Rows of the layer velocity at the centre on a window, from the displaced value rows. -/
theorem timeReg_layer_nodeVel_ring_aux_window (Kop : (R2 → ℝ) → R2 → R2)
    (χ₀ : R2 → ℝ) (Cg Cg' : ℝ)
    (T : Tower.TowerData g κc Pr)
    (m : ℕ) (i : ℕ) (w0 τ' : ℝ) (C : ℝ) (hC : 1 ≤ C) (hw0 : T.pl.tIn m + (T.pl.N (m - 1))⁻¹ ≤ w0)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ')) (Kc : Layer.S4Const) (L bbar : ℝ)
    (hRH : Layer.RecipeHyp (T.pl.P m) R Kc (T.pl.N (m - 1)) Cg) (hAmp : Layer.AmpBound (T.pl.P m) R)
    (hNL : T.pl.N (m - 1) ≤ L)
    (hτ : w0 < τ') (hbbar : 0 ≤ bbar)
    (hreal : ∀ s ∈ Icc (T.pl.tIn m) τ', ∀ x, T.pl.uL m s x =
      Layer.vLayer Kop Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s (x - T.nodeRel m s))
    (hxi : ∀ s ∈ Icc (T.pl.tIn m) τ', T.pl.xi m s = R.xi (T.pl.P m).N s)
    (hDV : ∀ (Lg : ℝ), 1 ≤ Lg → L + bbar * (T.nbg m τ').sigma κc ≤ Lg →
      ∀ (d : ℝ → R2) (δ δ₁ δN Ωbar : ℝ), ContDiffOn ℝ ∞ d (Icc w0 τ') →
      0 ≤ δ → δ ≤ min (1 / 8) (g.R₀ / 16) → (∀ s ∈ Icc w0 τ', ‖d s‖ ≤ δ) →
      0 ≤ δ₁ → δ ≤ δ₁ → ∀ (Cδ : ℝ), 1 ≤ Cδ →
      δ₁ ≤ Cδ * ((T.pl.P m).N ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * (T.pl.P m).gauge Cg') →
      (∀ a ≤ i + 1, ∀ s ∈ Icc w0 τ',
        ‖iteratedDerivWithin a d (Icc w0 τ') s‖ ≤ δ₁ * Lg ^ a) →
      0 ≤ δN → (∀ a ≤ i + 1, ∀ s ∈ Icc w0 τ',
        |iteratedDerivWithin a (fun s ↦ inner ℝ (R.xi (T.pl.P m).N s) (d s)) (Icc w0 τ') s| ≤
            δN * Lg ^ a) →
      0 ≤ Ωbar → (∀ a ≤ i + 1, ∀ s ∈ Icc w0 τ',
        |iteratedDerivWithin a (fun s ↦
            R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
              (T.pl.P m).thetaSeed s)
          (Icc w0 τ') s| ≤ Ωbar * Lg ^ a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc w0 τ', ∀ k : Fin 2,
        |iteratedDerivWithin j' (fun s ↦
            Layer.vLayer Kop Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s (d s) k)
            (Icc w0 τ') t| ≤
          Lg ^ j' *
            (C * Real.log (T.pl.P m).N ^ C *
              ((T.nbg m τ').nu κc (T.pl.P m).N * (R.growth t * (T.pl.P m).thetaSeed)) *
                (T.pl.P m).N ^ (-2 + (T.pl.P m).β) +
              C * Real.log (T.pl.P m).N ^ C *
                  (|R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
                    (T.pl.P m).thetaSeed t| + (if 1 ≤ j' then Ωbar else 0)) *
                ‖R.xi (T.pl.P m).N t‖⁻¹ * δN +
              (C * Real.log (T.pl.P m).N ^ C) * (2 * Cδ) ^ (5 * i + 21) *
                (δ₁ * (T.pl.P m).N ^ (-(13 / 8 * (T.pl.P m).β))) *
                ((T.nbg m τ').nu κc (T.pl.P m).N * (T.pl.P m).thetaPark)))
    (Kn Sd SdN Rd Ω0 Ωb ξi νm Cδ : ℝ) (hKn : 1 ≤ Kn) (hSd : 0 ≤ Sd) (hSdN : 0 ≤ SdN) (hRd : 1 ≤ Rd)
            (hΩ0 : 0 ≤ Ω0) (hΩb : 0 ≤ Ωb) (hCδ : 1 ≤ Cδ)
    (hνm : 0 ≤ νm)
    (δ0 : ℝ) (hδ0 : 0 ≤ δ0) (hsmall : δ0 ≤ min (1 / 8) (g.R₀ / 16)) (hδ01 : δ0 ≤ Kn * Sd)
    (habs : Kn * Sd ≤ Cδ * ((T.pl.P m).N ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * (T.pl.P m).gauge Cg'))
    (hdist : ∀ s ∈ Icc (T.pl.tIn m) τ', ‖T.nodeRel m s‖ ≤ δ0)
    (hdsm : ∀ s ∈ Icc w0 τ', ContDiffAt ℝ ∞ (T.nodeRel m) s)
    (hnodeRel : ∀ a, 1 ≤ a → a ≤ i + 1 → ∀ s ∈ Icc w0 τ',
      ‖iteratedDerivWithin a (T.nodeRel m) (Ici (T.pl.tIn m)) s‖ ≤ Kn * Sd * (Kn * Rd) ^ (a - 1))
    (hNsm : ∀ s ∈ Icc w0 τ', ContDiffAt ℝ ∞ (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s)) s)
    (hnodeRelN : ∀ a, a ≤ i + 1 → ∀ s ∈ Icc w0 τ',
      |iteratedDerivWithin a (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s)) (Ici (T.pl.tIn m)) s| ≤
          Kn * SdN * (Kn * Rd) ^ a)
    (hOm : ∀ a ≤ i + 1, ∀ s ∈ Icc w0 τ',
      |iteratedDerivWithin a (fun s ↦
          R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1))) (T.pl.P m).thetaSeed s)
        (Icc w0 τ') s| ≤ Ωb * (L + bbar * (T.nbg m τ').sigma κc + Kn * Rd) ^ a)
    (hOm0 : ∀ s ∈ Icc w0 τ',
      |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
          (T.pl.P m).thetaSeed s| ≤ Ω0)
    (hxiinv : ∀ s ∈ Icc w0 τ', ‖R.xi (T.pl.P m).N s‖⁻¹ ≤ ξi)
    (hν : (T.nbg m τ').nu κc (T.pl.P m).N ≤ νm) (hNprev : 0 < T.pl.N (m - 1))
    (husm : ∀ s ∈ Icc w0 τ', ContDiffAt ℝ ∞ (fun s ↦ T.pl.uL m s 0) s) :
    ∀ j' ≤ i + 1, ∀ t ∈ Icc w0 τ',
      ‖iteratedDerivWithin j' (fun s ↦ T.pl.uL m s 0) (Icc w0 τ') t‖ ≤
        (L + bbar * (T.nbg m τ').sigma κc + Kn * Rd) ^ j' *
          (2 * (C * Real.log (T.pl.P m).N ^ C * (νm * (32 * (T.pl.P m).thetaPark)) * (T.pl.P m).N ^
            (-2 + (T.pl.P m).β) +
            C * Real.log (T.pl.P m).N ^ C * (Ω0 + Ωb) * ξi * (Kn * SdN) +
            (C * Real.log (T.pl.P m).N ^ C) * (2 * Cδ) ^ (5 * i + 21) *
              (Kn * Sd * (T.pl.P m).N ^ (-(13 / 8 * (T.pl.P m).β))) *
              (νm * (T.pl.P m).thetaPark))) := by
  have hN1inv : 0 < (T.pl.N (m - 1))⁻¹ := inv_pos.2 hNprev
  have htIn : T.pl.tIn m < w0 := by linarith only [hN1inv, hw0]
  have hU : UniqueDiffOn ℝ (Icc w0 τ') := uniqueDiffOn_Icc hτ
  have hKR : 1 ≤ Kn * Rd := one_le_mul_of_one_le_of_one_le hKn hRd
  have hσ0 : 0 ≤ (T.nbg m τ').sigma κc := Real.sqrt_nonneg _
  have hL0 : 0 ≤ L := le_trans (le_of_lt hNprev) hNL
  have hrate0 : 0 ≤ L + bbar * (T.nbg m τ').sigma κc := by positivity
  set Lg : ℝ := L + bbar * (T.nbg m τ').sigma κc + Kn * Rd with hLg
  have hLg1 : 1 ≤ Lg := by rw [hLg]; linarith
  have hLgr : L + bbar * (T.nbg m τ').sigma κc ≤ Lg := by rw [hLg]; linarith
  have hRLg : Kn * Rd ≤ Lg := by rw [hLg]; linarith
  have hpowLg : ∀ a : ℕ, (Kn * Rd) ^ a ≤ Lg ^ a := fun a ↦ pow_le_pow_left₀ (by positivity) hRLg a
  set d : ℝ → R2 := fun s ↦ -T.nodeRel m s with hd
  have hdsm' : ∀ s ∈ Icc w0 τ', ContDiffAt ℝ ∞ d s := fun s hs ↦ (hdsm s hs).neg
  have hdOn : ContDiffOn ℝ ∞ d (Icc w0 τ') := fun s hs ↦ (hdsm' s hs).contDiffWithinAt
  have hdsup : ∀ s ∈ Icc w0 τ', ‖d s‖ ≤ δ0 := fun s hs ↦ by
    rw [hd, norm_neg]; exact hdist s ⟨htIn.le.trans hs.1, hs.2⟩
  have hδ₁ : 0 ≤ Kn * Sd := by positivity
  have hdrows : ∀ a ≤ i + 1, ∀ s ∈ Icc w0 τ', ‖iteratedDerivWithin a d (Icc w0 τ') s‖ ≤
      Kn * Sd * Lg ^ a := by
    intro a ha s hs
    rcases Nat.eq_zero_or_pos a with h0 | h1
    · subst h0; rw [iteratedDerivWithin_zero, pow_zero, mul_one]; exact (hdsup s hs).trans hδ01
    · rw [timeReg_layer_nodeVel_ring_aux_IciIcc' htIn.le hτ d s hs (hdsm' s hs) a]
      have hneg : d = -(T.nodeRel m) := rfl
      rw [hneg, iteratedDerivWithin_neg, norm_neg]
      refine (hnodeRel a h1 ha s hs).trans ?_
      have h2 : (Kn * Rd) ^ (a - 1) ≤ (Kn * Rd) ^ a := pow_le_pow_right₀ hKR (Nat.sub_le _ _)
      exact mul_le_mul_of_nonneg_left (h2.trans (hpowLg a)) hδ₁
  have hδN : 0 ≤ Kn * SdN := by positivity
  have hNrows : ∀ a ≤ i + 1, ∀ s ∈ Icc w0 τ',
      |iteratedDerivWithin a (fun s ↦ inner ℝ (R.xi (T.pl.P m).N s) (d s)) (Icc w0 τ') s| ≤
          Kn * SdN * Lg ^ a := by
    intro a ha s hs
    have hEq : Set.EqOn (fun s ↦ inner ℝ (R.xi (T.pl.P m).N s) (d s))
        (fun s ↦ -inner ℝ (T.pl.xi m s) (T.nodeRel m s)) (Icc w0 τ') := by
      intro s' hs'
      change inner ℝ (R.xi (T.pl.P m).N s') (d s') = -inner ℝ (T.pl.xi m s') (T.nodeRel m s')
      rw [← hxi s' ⟨htIn.le.trans hs'.1, hs'.2⟩, hd, inner_neg_right]
    rw [iteratedDerivWithin_congr hEq hs]
    have hneg : (fun s ↦ -inner ℝ (T.pl.xi m s) (T.nodeRel m s)) =
        -(fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s)) := rfl
    rw [hneg, iteratedDerivWithin_neg, abs_neg,
        timeReg_layer_nodeVel_ring_aux_IciIcc' htIn.le hτ _ s hs (hNsm s hs) a]
    exact (hnodeRelN a ha s hs).trans (mul_le_mul_of_nonneg_left (hpowLg a) hδN)
  have hOm' : ∀ a ≤ i + 1, ∀ s ∈ Icc w0 τ',
      |iteratedDerivWithin a (fun s ↦
          R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1))) (T.pl.P m).thetaSeed s)
        (Icc w0 τ') s| ≤ Ωb * Lg ^ a := fun a ha s hs ↦ by rw [hLg]; exact hOm a ha s hs
  have hV := hDV Lg hLg1 hLgr d δ0 (Kn * Sd) (Kn * SdN) Ωb hdOn hδ0 hsmall hdsup hδ₁ hδ01 Cδ hCδ
      habs hdrows hδN hNrows hΩb hOm'
  have hEq : ∀ k : Fin 2, Set.EqOn (fun s ↦ T.pl.uL m s 0 k)
      (fun s ↦ Layer.vLayer Kop Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s (d s) k) (Icc w0 τ') := by
    intro k s hs
    change T.pl.uL m s 0 k = Layer.vLayer Kop Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s (d s) k
    rw [hreal s ⟨htIn.le.trans hs.1, hs.2⟩ 0, zero_sub]
  intro j' hj' t ht
  have huOn : ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL m s 0) (Icc w0 τ') :=
    fun s hs ↦ (husm s hs).contDiffWithinAt
  have htE : t ∈ Icc (T.nbg m τ').tIn (T.nbg m τ').τ := ⟨htIn.le.trans ht.1, ht.2⟩
  have hgrow : R.growth t * (T.pl.P m).thetaSeed ≤ 32 * (T.pl.P m).thetaPark := (hAmp t htE).2
  have hgr0 : 0 ≤ R.growth t := (hAmp t htE).1
  have hNpos : 0 < (T.pl.P m).N := (T.pl.P m).N_pos
  have hθs : 0 ≤ (T.pl.P m).thetaSeed := (T.pl.P m).thetaSeed_pos.le
  have hθp : 0 ≤ (T.pl.P m).thetaPark := (T.pl.P m).thetaPark_pos.le
  have hlog : 0 ≤ Real.log (T.pl.P m).N :=
    Real.log_nonneg (le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hRH.gauge.N_ge)
  have hC0 : 0 ≤ C * Real.log (T.pl.P m).N ^ C := by have := Real.rpow_nonneg hlog C; nlinarith
  have hNe : 0 ≤ (T.pl.P m).N ^ (-2 + (T.pl.P m).β) := Real.rpow_nonneg hNpos.le _
  have hLgj : 0 ≤ Lg ^ j' := by positivity
  have hA1 : (T.nbg m τ').nu κc (T.pl.P m).N * (R.growth t * (T.pl.P m).thetaSeed) ≤
      νm * (32 * (T.pl.P m).thetaPark) :=
    mul_le_mul hν hgrow (by positivity) hνm
  have hA3 : (T.nbg m τ').nu κc (T.pl.P m).N * (T.pl.P m).thetaPark ≤ νm * (T.pl.P m).thetaPark :=
    mul_le_mul_of_nonneg_right hν hθp
  have hA2 :
      (|R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1))) (T.pl.P m).thetaSeed
      t| + (if 1 ≤ j' then Ωb else 0)) *
      ‖R.xi (T.pl.P m).N t‖⁻¹ * (Kn * SdN) ≤ (Ω0 + Ωb) * ξi * (Kn * SdN) := by
    have h1 : |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
        (T.pl.P m).thetaSeed
        t| + (if 1 ≤ j' then Ωb else 0) ≤ Ω0 + Ωb := by
      have := hOm0 t ht; split_ifs <;> linarith
    have h0 : 0 ≤ |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
        (T.pl.P m).thetaSeed t| + (if 1 ≤ j' then Ωb else 0) := by
      positivity
    have h2 := hxiinv t ht
    have h3 : 0 ≤ ‖R.xi (T.pl.P m).N t‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h3 (by positivity)) hδN
  have hbr : C * Real.log (T.pl.P m).N ^ C *
      ((T.nbg m τ').nu κc (T.pl.P m).N * (R.growth t * (T.pl.P m).thetaSeed)) *
          (T.pl.P m).N ^ (-2 + (T.pl.P m).β) +
        C * Real.log (T.pl.P m).N ^ C *
            (|R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
              (T.pl.P m).thetaSeed
              t| + (if 1 ≤ j' then Ωb else 0)) *
          ‖R.xi (T.pl.P m).N t‖⁻¹ * (Kn * SdN) +
        (C * Real.log (T.pl.P m).N ^ C) * (2 * Cδ) ^ (5 * i + 21) *
          (Kn * Sd * (T.pl.P m).N ^ (-(13 / 8 * (T.pl.P m).β))) *
          ((T.nbg m τ').nu κc (T.pl.P m).N * (T.pl.P m).thetaPark) ≤
      C * Real.log (T.pl.P m).N ^ C * (νm * (32 * (T.pl.P m).thetaPark)) * (T.pl.P m).N ^
        (-2 + (T.pl.P m).β) +
        C * Real.log (T.pl.P m).N ^ C * (Ω0 + Ωb) * ξi * (Kn * SdN) +
        (C * Real.log (T.pl.P m).N ^ C) * (2 * Cδ) ^ (5 * i + 21) *
          (Kn * Sd * (T.pl.P m).N ^ (-(13 / 8 * (T.pl.P m).β))) * (νm * (T.pl.P m).thetaPark) := by
    have e1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA1 hC0) hNe
    have e2 : C * Real.log (T.pl.P m).N ^ C *
            (|R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
              (T.pl.P m).thetaSeed
              t| + (if 1 ≤ j' then Ωb else 0)) *
          ‖R.xi (T.pl.P m).N t‖⁻¹ * (Kn * SdN) ≤ C * Real.log (T.pl.P m).N ^ C * (Ω0 + Ωb) * ξi *
            (Kn * SdN) := by
      have := mul_le_mul_of_nonneg_left hA2 hC0
      calc _ = C * Real.log (T.pl.P m).N ^ C *
            ((|R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
              (T.pl.P m).thetaSeed t| +
              (if 1 ≤ j' then Ωb else 0)) * ‖R.xi (T.pl.P m).N t‖⁻¹ * (Kn * SdN)) := by ring
        _ ≤ C * Real.log (T.pl.P m).N ^ C * ((Ω0 + Ωb) * ξi * (Kn * SdN)) := this
        _ = _ := by ring
    have e3 := mul_le_mul_of_nonneg_left hA3 (show 0 ≤ (C * Real.log (T.pl.P m).N ^ C) * (2 * Cδ) ^
        (5 * i + 21) * (Kn * Sd * (T.pl.P m).N ^ (-(13 / 8 * (T.pl.P m).β))) by
      have h1 : 0 ≤ (2 * Cδ) ^ (5 * i + 21) := by positivity
      have h2 : 0 ≤ Kn * Sd * (T.pl.P m).N ^ (-(13 / 8 * (T.pl.P m).β)) := by positivity
      exact mul_nonneg (mul_nonneg hC0 h1) h2)
    linarith only [e1, e2, e3]
  have hk : ∀ k : Fin 2, |(iteratedDerivWithin j' (fun s ↦ T.pl.uL m s 0) (Icc w0 τ') t) k| ≤
      Lg ^ j' * (C * Real.log (T.pl.P m).N ^ C * (νm * (32 * (T.pl.P m).thetaPark)) * (T.pl.P m).N ^
        (-2 + (T.pl.P m).β) +
        C * Real.log (T.pl.P m).N ^ C * (Ω0 + Ωb) * ξi * (Kn * SdN) +
        (C * Real.log (T.pl.P m).N ^ C) * (2 * Cδ) ^ (5 * i + 21) *
          (Kn * Sd * (T.pl.P m).N ^ (-(13 / 8 * (T.pl.P m).β))) * (νm * (T.pl.P m).thetaPark)) := by
    intro k
    rw [← timeReg_layer_nodeVel_ring_aux_comp _ _ hU j' t ht
        (huOn.of_le (by exact_mod_cast le_top)) k,
      iteratedDerivWithin_congr (hEq k) ht]
    have := mul_le_mul_of_nonneg_left hbr hLgj
    exact (hV j' hj' t ht k).trans this
  calc ‖iteratedDerivWithin j' (fun s ↦ T.pl.uL m s 0) (Icc w0 τ') t‖
      ≤ |(iteratedDerivWithin j' (fun s ↦ T.pl.uL m s 0) (Icc w0 τ') t) 0| +
          |(iteratedDerivWithin j' (fun s ↦ T.pl.uL m s 0) (Icc w0 τ') t) 1| :=
            norm_le_abs_add_abs _
    _ ≤ _ := by have h0 := hk 0; have h1 := hk 1; rw [hLg] at h0 h1; linarith only [h0, h1]

/-- Rows of the recipe rotation rate from those of the conjugation factor and of `Omega`. -/
theorem timeReg_layer_nodeVel_ring_aux_OmegaR (ΩR ΩT cF : ℝ → ℝ)
    (w0 τ' σ0 A B Lg : ℝ) (n : ℕ)
    (hτ : w0 < τ') (hLg : 1 ≤ Lg)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hσ0 : |σ0| ≤ 1)
    (hid : ∀ s ∈ Icc w0 τ', ΩR s = σ0 * (cF s * ΩT s))
    (hcF : ContDiffOn ℝ ∞ cF (Icc w0 τ')) (hΩT : ContDiffOn ℝ ∞ ΩT (Icc w0 τ'))
    (hcFr : ∀ a ≤ n, ∀ s ∈ Icc w0 τ', |iteratedDerivWithin a cF (Icc w0 τ') s| ≤ A * Lg ^ a)
    (hΩTr : ∀ a ≤ n, ∀ s ∈ Icc w0 τ', |iteratedDerivWithin a ΩT (Icc w0 τ') s| ≤ B * Lg ^ a) :
    ∀ a ≤ n, ∀ s ∈ Icc w0 τ', |iteratedDerivWithin a ΩR (Icc w0 τ') s| ≤
      (2 ^ n * A * B) * Lg ^ a := by
  intro a ha s hs
  have hU : UniqueDiffOn ℝ (Icc w0 τ') := uniqueDiffOn_Icc hτ
  have hEq : Set.EqOn ΩR (fun s ↦ σ0 * (cF s * ΩT s)) (Icc w0 τ') := fun s hs ↦ hid s hs
  rw [iteratedDerivWithin_congr hEq hs]
  have hprod : ContDiffWithinAt ℝ (a : ℕ∞) (fun s ↦ cF s * ΩT s) (Icc w0 τ') s :=
    ((hcF s hs).mul (hΩT s hs)).of_le (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_const_mul hs hU σ0 hprod, abs_mul]
  have hm := Layer.trow_O10_aux_leib1 hτ cF ΩT hcF hΩT n A B Lg hA hLg hcFr hΩTr a ha s hs
  have h2 : (2 : ℝ) ^ a ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) ha
  calc |σ0| * |iteratedDerivWithin a (fun s ↦ cF s * ΩT s) (Icc w0 τ') s| ≤
        1 * (2 ^ a * A * B * Lg ^ a) :=
        mul_le_mul hσ0 hm (abs_nonneg _) zero_le_one
    _ ≤ (2 ^ n * A * B) * Lg ^ a := by
        rw [one_mul]
        have : 2 ^ a * A * B * Lg ^ a ≤ 2 ^ n * A * B * Lg ^ a := by
          have hAB : 0 ≤ A * B * Lg ^ a := by positivity
          nlinarith
        linarith

/-- Arithmetic of the pinned node velocity size `σ N^(-2+7β/4) G`. -/
theorem timeReg_layer_nodeVel_ring_aux_numP_real (N β G σ κ envU C Kσ U Kn Cδ cΩ A4 cσ : ℝ)
    (n : ℕ) (hcσ : 0 < cσ)
    (hN : Real.exp 1 ≤ N) (hβ : 0 < β) (hβle : β ≤ 1 / 80) (hG : 1 ≤ G) (hκ : 0 < κ)
    (hσlo : cσ * N ^ (β / 2) ≤ σ) (hσhi : σ ≤ Kσ * Real.sqrt G * N ^ (β / 2)) (hKσ : 0 ≤ Kσ)
    (henv1 : 1 ≤ envU) (henvU : envU ≤ U * N ^ (β / 8)) (hU : 1 ≤ U)
    (habs : C * Real.log N ^ C ≤ N ^ (β / 16)) (hKn : 1 ≤ Kn) (hCδ : 1 ≤ Cδ) (hcΩ : 0 ≤ cΩ)
    (hA4 : 1 ≤ A4) :
    2 * (C * Real.log N ^ C * (N * Real.sqrt (κ / A4) * (32 * N ^ (-1 + β))) * N ^ (-2 + β) +
        C * Real.log N ^ C * (cΩ * σ + cΩ * σ) * (Real.sqrt 2 / N) *
          (Kn * (σ ^ 2 * N ^ (-1 + 11 / 16 * β))) +
        (C * Real.log N ^ C) * (2 * Cδ) ^ (5 * n + 21) *
          (Kn * (envU * N ^ (-2 + 2 * β) * G +
            σ * N ^ (-2 + 7 / 4 * β) * G) * N ^ (-(13 / 8 * β))) *
          (N * Real.sqrt (κ / A4) * N ^ (-1 + β))) ≤
      (64 * Real.sqrt κ / cσ + 4 * Real.sqrt 2 * cΩ * Kn * Kσ ^ 2 + 2 * (2 * Cδ) ^ (5 * n + 21) *
        Kn * (Real.sqrt κ + U * Real.sqrt κ / cσ)) *
        (σ * N ^ (-2 + 7 / 4 * β) * G) := by
  have hN1 : (1 : ℝ) < N := lt_of_lt_of_le (by have := Real.add_one_le_exp (1 : ℝ); linarith) hN
  have hN0 : 0 < N := by linarith
  have hN1' : (1 : ℝ) ≤ N := hN1.le
  have hsκ : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have hσ0 : 0 < σ :=
    lt_of_lt_of_le
        (by have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < N) (β/2); positivity) hσlo
  have hG0 : 0 < G := by linarith
  have hp : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  have hmono : ∀ a b : ℝ, a ≤ b → N ^ a ≤ N ^ b :=
    fun a b hab ↦ Real.rpow_le_rpow_of_exponent_le hN1' hab
  have hadd : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have hA40 : 0 < A4 := by linarith
  have hνθ : N * Real.sqrt (κ / A4) * N ^ (-1 + β) ≤ Real.sqrt κ * N ^ β := by
    have h1 : Real.sqrt (κ / A4) ≤ Real.sqrt κ :=
      Real.sqrt_le_sqrt (by rw [div_le_iff₀ hA40]; nlinarith [hκ.le])
    have h2 : N * N ^ (-1 + β) = N ^ β := by
      rw [mul_comm, ← Real.rpow_add_one hN0.ne']; ring_nf
    calc N * Real.sqrt (κ / A4) * N ^ (-1 + β) = Real.sqrt (κ / A4) * (N * N ^ (-1 + β)) := by ring
      _ ≤ Real.sqrt κ * (N * N ^ (-1 + β)) :=
        mul_le_mul_of_nonneg_right h1 (by have := hp (-1 + β); positivity)
      _ = Real.sqrt κ * N ^ β := by rw [h2]
  have hνθ0 : 0 ≤ N * Real.sqrt (κ / A4) * N ^ (-1 + β) := by have := hp (-1 + β); positivity
  set P : ℝ := σ * N ^ (-2 + 7 / 4 * β) * G with hP
  have hP0 : 0 < P := by rw [hP]; have := hp (-2 + 7 / 4 * β); positivity
  have hPlo : cσ * N ^ (-2 + 9 / 4 * β) ≤ P := by
    rw [hP]
    have h1 : cσ * N ^ (β / 2) * N ^ (-2 + 7 / 4 * β) ≤ σ * N ^ (-2 + 7 / 4 * β) :=
      mul_le_mul_of_nonneg_right hσlo (hp _).le
    have h2 : N ^ (β / 2) * N ^ (-2 + 7 / 4 * β) = N ^ (-2 + 9 / 4 * β) := by rw [hadd]; ring_nf
    have h3 : σ * N ^ (-2 + 7 / 4 * β) ≤ σ * N ^ (-2 + 7 / 4 * β) * G :=
      le_mul_of_one_le_right (by have := hp (-2 + 7/4*β); positivity) hG
    calc cσ * N ^ (-2 + 9 / 4 * β) = cσ * N ^ (β / 2) * N ^ (-2 + 7 / 4 * β) := by rw [← h2]; ring
      _ ≤ _ := h1.trans h3
  have hT1 :
      2 * (C * Real.log N ^ C * (N * Real.sqrt (κ / A4) * (32 * N ^ (-1 + β))) * N ^ (-2 + β)) ≤
      (64 * Real.sqrt κ / cσ) * P := by
    have e1 : C * Real.log N ^ C * (N * Real.sqrt (κ / A4) * (32 * N ^ (-1 + β))) * N ^ (-2 + β)
        = 32 * (C * Real.log N ^ C) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β)) * N ^
          (-2 + β) := by ring
    rw [e1]
    have e2 : 32 * (C * Real.log N ^ C) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β)) * N ^ (-2 + β) ≤
        32 * N ^ (β / 16) * (Real.sqrt κ * N ^ β) * N ^ (-2 + β) := by
      have := mul_le_mul habs hνθ hνθ0 (hp _).le
      have h0 : 0 ≤ N ^ (-2 + β) := (hp _).le
      nlinarith [h0, this]
    have e3 : 32 * N ^ (β / 16) * (Real.sqrt κ * N ^ β) * N ^ (-2 + β) =
        32 * Real.sqrt κ * N ^ (-2 + 33 / 16 * β) := by
      have : N ^ (β / 16) * N ^ β * N ^ (-2 + β) = N ^ (-2 + 33 / 16 * β) := by
        rw [hadd, hadd]; ring_nf
      calc _ = 32 * Real.sqrt κ * (N ^ (β / 16) * N ^ β * N ^ (-2 + β)) := by ring
        _ = _ := by rw [this]
    have e4 : N ^ (-2 + 33 / 16 * β) ≤ N ^ (-2 + 9 / 4 * β) := hmono _ _ (by linarith)
    have e5 : 32 * Real.sqrt κ * N ^ (-2 + 33 / 16 * β) ≤ 32 * Real.sqrt κ * N ^ (-2 + 9 / 4 * β) :=
      mul_le_mul_of_nonneg_left e4 (by positivity)
    have e6 : 32 * (C * Real.log N ^ C) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β)) * N ^ (-2 + β) ≤
        32 * Real.sqrt κ * N ^ (-2 + 9 / 4 * β) := by
      linarith
    have e7 : N ^ (-2 + 9 / 4 * β) ≤ P / cσ := by rw [le_div_iff₀ hcσ]; linarith [hPlo]
    have e8 : 32 * Real.sqrt κ * N ^ (-2 + 9 / 4 * β) ≤ 32 * Real.sqrt κ * (P / cσ) :=
      mul_le_mul_of_nonneg_left e7 (by positivity)
    have e9 : 2 * (32 * Real.sqrt κ * (P / cσ)) = (64 * Real.sqrt κ / cσ) * P := by field_simp; ring
    linarith [e6, e8, e9]
  have hT2 : 2 * (C * Real.log N ^ C * (cΩ * σ + cΩ * σ) * (Real.sqrt 2 / N) *
      (Kn * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)))) ≤
      (4 * Real.sqrt 2 * cΩ * Kn * Kσ ^ 2) * P := by
    have hσ2 : σ ^ 2 ≤ Kσ ^ 2 * G * N ^ β := by
      have h0 : 0 ≤ Kσ * Real.sqrt G * N ^ (β / 2) := by positivity
      have := pow_le_pow_left₀ hσ0.le hσhi 2
      have hsq : (N ^ (β / 2)) ^ 2 = N ^ β := by grind
      have e : (Kσ * Real.sqrt G * N ^ (β / 2)) ^ 2 = Kσ ^ 2 * G * N ^ β := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hG0.le, hsq]
      linarith [this, e.le, e.ge]
    have hinv : Real.sqrt 2 / N = Real.sqrt 2 * N ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, div_eq_mul_inv]
    have e1 : 2 * (C * Real.log N ^ C * (cΩ * σ + cΩ * σ) * (Real.sqrt 2 / N) *
        (Kn * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)))) =
        4 * Real.sqrt 2 * cΩ * Kn *
          ((C * Real.log N ^ C) * (σ ^ 2) * (N ^ (-1 : ℝ) * N ^ (-1 + 11 / 16 * β))) * σ := by
      grind
    rw [e1, hadd, show (-1 : ℝ) + (-1 + 11 / 16 * β) = -2 + 11 / 16 * β by ring]
    have e2 : (C * Real.log N ^ C) * σ ^ 2 * N ^ (-2 + 11 / 16 * β) ≤
        N ^ (β / 16) * (Kσ ^ 2 * G * N ^ β) * N ^ (-2 + 11 / 16 * β) := by
      have := mul_le_mul habs hσ2 (by positivity) (hp _).le
      exact mul_le_mul_of_nonneg_right this (hp _).le
    have e3 : N ^ (β / 16) * (Kσ ^ 2 * G * N ^ β) * N ^ (-2 + 11 / 16 * β) =
        Kσ ^ 2 * G * N ^ (-2 + 7 / 4 * β) := by
      have : N ^ (β / 16) * N ^ β * N ^ (-2 + 11 / 16 * β) = N ^ (-2 + 7 / 4 * β) := by
        rw [hadd, hadd]; ring_nf
      calc _ = Kσ ^ 2 * G * (N ^ (β / 16) * N ^ β * N ^ (-2 + 11 / 16 * β)) := by ring
        _ = _ := by rw [this]
    have e4 : (C * Real.log N ^ C) * σ ^ 2 * N ^ (-2 + 11 / 16 * β) * σ ≤ Kσ ^ 2 * P := by
      rw [hP]
      have := mul_le_mul_of_nonneg_right (e2.trans e3.le) hσ0.le
      calc _ ≤ Kσ ^ 2 * G * N ^ (-2 + 7 / 4 * β) * σ := this
        _ = Kσ ^ 2 * (σ * N ^ (-2 + 7 / 4 * β) * G) := by ring
    have h0 : 0 ≤ 4 * Real.sqrt 2 * cΩ * Kn := by positivity
    calc 4 * Real.sqrt 2 * cΩ * Kn * ((C * Real.log N ^ C) * σ ^ 2 * N ^ (-2 + 11 / 16 * β)) * σ
        = 4 * Real.sqrt 2 * cΩ * Kn *
          ((C * Real.log N ^ C) * σ ^ 2 * N ^ (-2 + 11 / 16 * β) * σ) := by ring
      _ ≤ 4 * Real.sqrt 2 * cΩ * Kn * (Kσ ^ 2 * P) := mul_le_mul_of_nonneg_left e4 h0
      _ = _ := by ring
  have hT3 : 2 * ((C * Real.log N ^ C) * (2 * Cδ) ^ (5 * n + 21) *
        (Kn * (envU * N ^ (-2 + 2 * β) * G + P) * N ^ (-(13 / 8 * β))) *
        (N * Real.sqrt (κ / A4) * N ^ (-1 + β))) ≤
          (2 * (2 * Cδ) ^ (5 * n + 21) * Kn * (Real.sqrt κ + U * Real.sqrt κ / cσ)) * P := by
    have hE0 : 0 ≤ (2 * Cδ) ^ (5 * n + 21) := by positivity
    have hs : (C * Real.log N ^ C) * N ^ (-(13 / 8 * β)) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β)) ≤
        Real.sqrt κ := by
      have h1 := mul_le_mul habs hνθ hνθ0 (hp _).le
      have h2 : N ^ (β / 16) * (Real.sqrt κ * N ^ β) * N ^ (-(13 / 8 * β)) =
          Real.sqrt κ * N ^ (-(9 / 16) * β) := by
        have : N ^ (β / 16) * N ^ β * N ^ (-(13 / 8 * β)) = N ^ (-(9 / 16) * β) := by
          rw [hadd, hadd]; ring_nf
        calc _ = Real.sqrt κ * (N ^ (β / 16) * N ^ β * N ^ (-(13 / 8 * β))) := by ring
          _ = _ := by rw [this]
      have h3 : N ^ (-(9 / 16) * β) ≤ 1 := by
        have := hmono (-(9/16) * β) 0 (by nlinarith); rwa [Real.rpow_zero] at this
      calc (C * Real.log N ^ C) * N ^ (-(13 / 8 * β)) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β))
          = (C * Real.log N ^ C) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β)) * N ^
            (-(13 / 8 * β)) := by ring
        _ ≤ N ^ (β / 16) * (Real.sqrt κ * N ^ β) * N ^ (-(13 / 8 * β)) :=
          mul_le_mul_of_nonneg_right h1 (hp _).le
        _ = Real.sqrt κ * N ^ (-(9 / 16) * β) := h2
        _ ≤ Real.sqrt κ * 1 := mul_le_mul_of_nonneg_left h3 hsκ.le
        _ = Real.sqrt κ := mul_one _
    have he : (C * Real.log N ^ C) * (envU * N ^ (-2 + 2 * β) * G) * N ^ (-(13 / 8 * β)) *
        (N * Real.sqrt (κ / A4) * N ^ (-1 + β)) ≤
        (U * Real.sqrt κ / cσ) * P := by
      have h1 : (C * Real.log N ^ C) * envU ≤ N ^ (β / 16) * (U * N ^ (β / 8)) :=
        mul_le_mul habs henvU (by linarith) (hp _).le
      have h2 : (C * Real.log N ^ C) * (envU * N ^ (-2 + 2 * β) * G) * N ^ (-(13 / 8 * β)) *
          (N * Real.sqrt (κ / A4) * N ^ (-1 + β))
          ≤ (N ^ (β / 16) * (U * N ^ (β / 8))) * (N ^ (-2 + 2 * β) * G) * N ^ (-(13 / 8 * β)) *
            (Real.sqrt κ * N ^ β) := by
        have a1 : (C * Real.log N ^ C) * (envU * N ^ (-2 + 2 * β) * G) =
            ((C * Real.log N ^ C) * envU) * (N ^ (-2 + 2 * β) * G) := by ring
        rw [a1]
        have a2 : 0 ≤ N ^ (-2 + 2 * β) * G := by have := hp (-2 + 2*β); positivity
        have a3 := mul_le_mul_of_nonneg_right h1 a2
        have a4 := mul_le_mul_of_nonneg_right a3 (hp (-(13 / 8 * β))).le
        exact mul_le_mul a4 hνθ hνθ0
            (by have := hp (β/16); have := hp (β/8); have := hp (-(13/8*β)); positivity)
      have h3 : (N ^ (β / 16) * (U * N ^ (β / 8))) * (N ^ (-2 + 2 * β) * G) * N ^ (-(13 / 8 * β)) *
          (Real.sqrt κ * N ^ β)
          = U * Real.sqrt κ * G * N ^ (-2 + 25 / 16 * β) := by
        have : N ^ (β / 16) * N ^ (β / 8) * N ^ (-2 + 2 * β) * N ^ (-(13 / 8 * β)) * N ^ β =
            N ^ (-2 + 25 / 16 * β) := by
          rw [hadd, hadd, hadd, hadd]; ring_nf
        calc _ = U * Real.sqrt κ * G *
              (N ^ (β / 16) * N ^ (β / 8) * N ^ (-2 + 2 * β) * N ^
                (-(13 / 8 * β)) * N ^ β) := by ring
          _ = _ := by rw [this]
      have h4 : N ^ (-2 + 25 / 16 * β) ≤ N ^ (-2 + 9 / 4 * β) := hmono _ _ (by linarith)
      have h5 : U * Real.sqrt κ * G * N ^ (-2 + 25 / 16 * β) ≤
          U * Real.sqrt κ * G * N ^ (-2 + 9 / 4 * β) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have hPloG : cσ * N ^ (-2 + 9 / 4 * β) * G ≤ P := by
        rw [hP]
        have a1 : cσ * N ^ (β / 2) * N ^ (-2 + 7 / 4 * β) ≤ σ * N ^ (-2 + 7 / 4 * β) :=
          mul_le_mul_of_nonneg_right hσlo (hp _).le
        have a2 : N ^ (β / 2) * N ^ (-2 + 7 / 4 * β) = N ^ (-2 + 9 / 4 * β) := by rw [hadd]; ring_nf
        calc cσ * N ^ (-2 + 9 / 4 * β) * G = (cσ * N ^ (β / 2) * N ^ (-2 + 7 / 4 * β)) *
              G := by rw [← a2]; ring
          _ ≤ (σ * N ^ (-2 + 7 / 4 * β)) * G := mul_le_mul_of_nonneg_right a1 hG0.le
      have h6 : U * Real.sqrt κ * G * N ^ (-2 + 9 / 4 * β) ≤ (U * Real.sqrt κ / cσ) * P := by
        have := mul_le_mul_of_nonneg_left hPloG (show 0 ≤ U * Real.sqrt κ / cσ by positivity)
        calc U * Real.sqrt κ * G * N ^ (-2 + 9 / 4 * β) =
              (U * Real.sqrt κ / cσ) * (cσ * N ^ (-2 + 9 / 4 * β) * G) := by field_simp
          _ ≤ _ := this
      exact h2.trans (h3.le.trans (h5.trans h6))
    have hsP : (C * Real.log N ^ C) * P * N ^ (-(13 / 8 * β)) *
        (N * Real.sqrt (κ / A4) * N ^ (-1 + β)) ≤ Real.sqrt κ * P := by
      have := mul_le_mul_of_nonneg_left hs hP0.le
      calc _ = P * ((C * Real.log N ^ C) * N ^ (-(13 / 8 * β)) *
            (N * Real.sqrt (κ / A4) * N ^ (-1 + β))) := by ring
        _ ≤ P * Real.sqrt κ := this
        _ = _ := by ring
    have hsum : (C * Real.log N ^ C) *
        (Kn * (envU * N ^ (-2 + 2 * β) * G + P) * N ^ (-(13 / 8 * β))) *
          (N * Real.sqrt (κ / A4) * N ^ (-1 + β)) ≤
            Kn * ((U * Real.sqrt κ / cσ) * P + Real.sqrt κ * P) := by
      have e : (C * Real.log N ^ C) *
          (Kn * (envU * N ^ (-2 + 2 * β) * G + P) * N ^ (-(13 / 8 * β))) *
          (N * Real.sqrt (κ / A4) * N ^ (-1 + β)) =
          Kn * ((C * Real.log N ^ C) * (envU * N ^ (-2 + 2 * β) * G) * N ^ (-(13 / 8 * β)) *
            (N * Real.sqrt (κ / A4) * N ^ (-1 + β)) +
            (C * Real.log N ^ C) * P * N ^ (-(13 / 8 * β)) *
              (N * Real.sqrt (κ / A4) * N ^ (-1 + β))) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (add_le_add he hsP) (by linarith)
    have := mul_le_mul_of_nonneg_left hsum hE0
    calc 2 * ((C * Real.log N ^ C) * (2 * Cδ) ^ (5 * n + 21) *
          (Kn * (envU * N ^ (-2 + 2 * β) * G + P) * N ^ (-(13 / 8 * β))) *
          (N * Real.sqrt (κ / A4) * N ^ (-1 + β)))
        = 2 * ((2 * Cδ) ^ (5 * n + 21) * ((C * Real.log N ^ C) *
            (Kn * (envU * N ^ (-2 + 2 * β) * G + P) * N ^ (-(13 / 8 * β))) *
            (N * Real.sqrt (κ / A4) * N ^ (-1 + β)))) := by ring
      _ ≤ 2 * ((2 * Cδ) ^ (5 * n + 21) *
          (Kn * ((U * Real.sqrt κ / cσ) * P + Real.sqrt κ * P))) := by linarith [this]
      _ = (2 * (2 * Cδ) ^ (5 * n + 21) * Kn * (Real.sqrt κ + U * Real.sqrt κ / cσ)) * P := by ring
  have e : (64 * Real.sqrt κ / cσ + 4 * Real.sqrt 2 * cΩ * Kn * Kσ ^ 2 +
      2 * (2 * Cδ) ^ (5 * n + 21) * Kn * (Real.sqrt κ + U * Real.sqrt κ / cσ)) * P =
      (64 * Real.sqrt κ / cσ) * P + (4 * Real.sqrt 2 * cΩ * Kn * Kσ ^ 2) * P +
        (2 * (2 * Cδ) ^ (5 * n + 21) * Kn * (Real.sqrt κ + U * Real.sqrt κ / cσ)) * P := by ring
  rw [e]
  linarith [hT1, hT2, hT3]

end SolutionConstruction
end Ring
end EulerBlowup
