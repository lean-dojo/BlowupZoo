/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Layer.Stage.Corrector.TimeDerivative

/-!
# Decay of the layer velocity

Above a threshold the vorticity of the pieces and of the layer are smooth and vanish off the ball
of radius `γ* ℓ` (`uLayer_decay_smooth_aux`). With `PotentialTheoryR2`, the velocity of the layer
decays like `C / (1 + |x| ^ 2)` and is square integrable at every time of the stage
(`uLayer_decay`). The vorticity, the velocity and the corrector of the layer, with
`corrector_small`, are in `BoussinesqBlowup.Layer.Stage.Corrector.NonstationaryPhase` and
`BoussinesqBlowup.Layer.Stage.Corrector.TimeDerivative`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer
variable {κ : ℝ} {M : ℕ} {B : Background}

/-- Above a threshold, the vorticity of the pieces and of the layer are smooth and vanish off the
ball of radius `γ* ℓ` together with the support of `χ_c`. -/
theorem uLayer_decay_smooth_aux (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ∀ t ∈ Icc B.tIn B.τ, ContDiff ℝ ∞ (omegaPieces Pr p R Nprev t) ∧
        ContDiff ℝ ∞ (omegaLayer Pr p R Nprev t) ∧
        (∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell) ∪ tsupport Pr.χc,
          omegaLayer Pr p R Nprev t x = 0) := by
  obtain ⟨N0, hN0⟩ := piece_smooth Pr β Cg
  refine ⟨N0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH t ht
  have hsm := hN0 p hpβ hpN R K Nprev hG hH
  have hXs := uLayer_decay_X_aux R t
  have h1 : ContDiff ℝ ∞ (omegaPieces Pr p R Nprev t) := by
    unfold omegaPieces
    refine ContDiff.sum fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      have hz : (fun x ↦ Pres2.realOm R.X p.N (piece Pr p R Nprev 0) t x) = fun _ ↦ 0 := by
        funext x; simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
      rw [hz]; exact contDiff_const
    · unfold Pres2.realOm
      refine ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦ ?_
      obtain ⟨-, ⟨hs, -⟩, -⟩ := hsm j hpos t ht l q
      exact hs.mul (Real.contDiff_cos.comp ((contDiff_const.mul hXs).add contDiff_const))
  have h2 : ContDiff ℝ ∞ (omegaLayer Pr p R Nprev t) := by
    unfold omegaLayer
    exact h1.add (contDiff_const.mul Pr.hχc.smooth)
  refine ⟨h1, h2, fun x hx ↦ ?_⟩
  rw [Set.mem_union, not_or] at hx
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
  have hzero : omegaPieces Pr p R Nprev t x = 0 := by
    unfold omegaPieces
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
    · unfold Pres2.realOm
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      have hx' : x ∉ tsupport ((piece Pr p R Nprev j).om.g l q t) := fun h ↦
        hx.1 (Metric.ball_subset_closedBall (hball ((hsp j hpos l q).2.1 h)))
      rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]
  unfold omegaLayer
  rw [hzero, image_eq_zero_of_notMem_tsupport hx.2, mul_zero, add_zero]

/-- Above a threshold, with `PotentialTheoryR2`, the velocity of the layer decays like
`C/(1 + |x|²)` and is square integrable at every time of the stage. The mean zero correction is what
makes the decay faster than `1/|x|`. -/
theorem uLayer_decay (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → PotentialTheoryR2 →
      ∀ t ∈ Icc B.tIn B.τ,
        (∃ C : ℝ, ∀ x : R2, ‖uLayer Pr p R Nprev t x‖ ≤ C / (1 + ‖x‖ ^ 2)) ∧
        MemLp (uLayer Pr p R Nprev t) 2 volume := by
  obtain ⟨N0, hN0⟩ := uLayer_decay_smooth_aux Pr β Cg
  obtain ⟨N8, hN8⟩ := corrector_meanZero Pr β Cg
  refine ⟨max N0 N8, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hP t ht
  obtain ⟨-, hζs, hzero⟩ := hN0 p hpβ ((le_max_left _ _).trans hpN) R K Nprev hG hH t ht
  have hmean := hN8 p hpβ ((le_max_right _ _).trans hpN) R K Nprev hG hH t ht
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : R2)).1 Pr.hχc.compact.isCompact.isBounded
  set ρ : ℝ := |p.gammaStar * p.ell| + |r| + 1 with hρdef
  have hρ : 0 < ρ := by positivity
  have hsupp : tsupport (omegaLayer Pr p R Nprev t) ⊆ Metric.ball (0 : R2) ρ := by
    have hK : IsClosed (Metric.closedBall (0 : R2) (p.gammaStar * p.ell) ∪ tsupport Pr.χc) :=
      Metric.isClosed_closedBall.union (isClosed_tsupport _)
    refine (closure_minimal (fun x hx ↦ by_contra fun h' ↦
        (Function.mem_support.mp hx) (hzero x h'))
      hK).trans ?_
    refine Set.union_subset (Metric.closedBall_subset_ball
        (by rw [hρdef]; linarith [le_abs_self (p.gammaStar * p.ell), abs_nonneg r]))
        (hr.trans (Metric.ball_subset_ball
          (by rw [hρdef]; linarith [le_abs_self r, abs_nonneg (p.gammaStar * p.ell)])))
  have hcs : HasCompactSupport (omegaLayer Pr p R Nprev t) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ρ) (isClosed_tsupport _)
      (hsupp.trans Metric.ball_subset_closedBall)
  obtain ⟨Mb, hMb⟩ := hζs.continuous.bounded_above_of_compact_support hcs
  have hM : ∀ y, |omegaLayer Pr p R Nprev t y| ≤ Mb := fun y ↦ by
    simpa [Real.norm_eq_abs] using hMb y
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0)
  constructor
  · obtain ⟨C2, hC2⟩ := biotSavart_decay_two hP ρ hρ
    have hfar := hC2 _ hζs hsupp hmean Mb hM
    have hnear := biotSavart_sup hP ρ hρ _ hζs hsupp Mb hM
    refine ⟨max (2 * ρ * Mb * (1 + (2 * ρ) ^ 2))
        (max C2 0 * Mb * (1 + ((2 * ρ)⁻¹) ^ 2)), fun x ↦ ?_⟩
    unfold uLayer
    have hden : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rcases le_or_gt (2 * ρ) ‖x‖ with hx | hx
    · have ha : 0 < ‖x‖ := by linarith
      have h1 : 1 ≤ ‖x‖ * (2 * ρ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
      have key : 1 / ‖x‖ ^ 2 ≤ (1 + ((2 * ρ)⁻¹) ^ 2) / (1 + ‖x‖ ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) hden]
        nlinarith [h1, sq_nonneg (‖x‖ * (2 * ρ)⁻¹)]
      calc ‖biotSavart (omegaLayer Pr p R Nprev t) x‖ ≤ C2 * Mb / ‖x‖ ^ 2 := hfar x hx
        _ ≤ max C2 0 * Mb / ‖x‖ ^ 2 := by gcongr; exact le_max_left _ _
        _ = max C2 0 * Mb * (1 / ‖x‖ ^ 2) := by ring
        _ ≤ max C2 0 * Mb * ((1 + ((2 * ρ)⁻¹) ^ 2) / (1 + ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left key (mul_nonneg (le_max_right _ _) hMb0)
        _ = max C2 0 * Mb * (1 + ((2 * ρ)⁻¹) ^ 2) / (1 + ‖x‖ ^ 2) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hden.le
    · have hx2 : ‖x‖ ^ 2 ≤ (2 * ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx.le 2
      calc ‖biotSavart (omegaLayer Pr p R Nprev t) x‖ ≤ 2 * ρ * Mb := hnear x
        _ = 2 * ρ * Mb * (1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) := by field_simp
        _ ≤ 2 * ρ * Mb * (1 + (2 * ρ) ^ 2) / (1 + ‖x‖ ^ 2) := by gcongr
        _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) hden.le
  · obtain ⟨Cm, hCm⟩ := biotSavart_memLp hP ρ hρ
    exact (hCm _ hζs hsupp hmean Mb hM).1

end Layer
end BoussinesqBlowup
