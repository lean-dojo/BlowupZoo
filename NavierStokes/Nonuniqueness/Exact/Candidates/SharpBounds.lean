/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.Nonuniqueness
import FloatLib.Tactic.Interval

/-!
# Theorem 2 for the data of November 2026 with the sharper bounds of Section 4.5

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Theorem 2 (p. 4), Propositions 1
and 2 (p. 6) and Sections 4.5.2 and 4.5.3 (pp. 45-47).

## Motivation

`November.exists_profileEigenpair` (`Exact/Candidates/Nonuniqueness.lean`) gives the profile and
the eigenpair of Theorem 2 with the bounds of Propositions 1 and 2:
`‖U‖_{L²} ⩽ 2 (1 + 4.29) / a^U · ε_U`, `‖v‖_{L²} + |λ| ⩽ 1700 (ε_v + ε_U)` and `λ̃ < 0`. The
arithmetic of Sections 4.5.2 and 4.5.3 gives sharper numbers on the way: `‖U‖_{L²} < 0.000487`
(4.95), `‖∇U‖_{L²} < 0.000445` (4.96), `|λ| < 0.00243` (4.103) and `λ̃ < -0.1106` (Step 6,
p. 47). Do they hold for the same `U`, `v` and `λ`?

## The idea

Yes. The proof of `propositions_of_printed` (`Exact/Candidates/EigenpairPerturbation.lean`)
proves (4.95) and (4.96) for `U = U₁ + G^U U₁` and then weakens them, and the proof of
`Eigenpair.Fields.exists_eigenpairPerturbation` (`Exact/Eigenpair/Conclusion.lean`) drops the
bound `η_v ‖v₁‖²_{L²} + ‖∇v₁‖²_{L²} ⩽ R_v²` of the correction `v₁`, the ball of (4.101). These
facts live inside existential statements, so this module runs the two proofs again and keeps
them. On the ball, (4.61) with `ε₅ < 0.00188` (4.100) gives `|λ_lin| < 0.00241` (4.102); with
`|λ_con| < 0.0000142` (4.99) this is `|λ| < 0.00243` (4.103), and with `λ̄ ⩽ -0.1131` (4.67) it
gives `λ̃ = λ̄ + λ < -0.1106` (Step 6). The numbers are theorems of
`Exact/Constants/Eigenpair.lean`.

## Main results

All four are about **one example**, the data of November 2026.

* `November.eigenpairBound_le`: the constant of Proposition 2 at the November inputs is at most
  `1700`, the arithmetic at the end of `propositions_of_printed` (p. 47), from (4.67).
* `November.abs_lamLin_le`: (4.53) for the November fields, a step of `propositions_of_printed`.
* `November.NumericalBounds.exists_profileEigenpair_sharp`: from `NumericalBounds`, the
  conclusion of `NumericalBounds.exists_profileEigenpair` and the four bounds, for the same `U`,
  `v` and `λ`.
* `November.exists_profileEigenpair_sharp`: the same with no hypothesis.

An `example` checks that the last gives the statement of `November.exists_profileEigenpair`.

## Relations

Uses `November.exists_correction`, `eigenFields`, `eigenInputs_certified`, `le_finiteRankForm_odd`
(`Exact/Candidates/`), `Eigenpair.Fields.exists_correction`,
`Eigenpair.Fields.eigenpairPerturbationEquation`, `Eigenpair.direction`,
`Eigenpair.eigenpairPerturbation_of_correction` (`Exact/Eigenpair/`),
`profileEigenpair_and_ne_zero` (`Exact/Regularity/ProfileEigenpair.lean`) and `abs_lamCon_lt`,
`abs_lamLin_lt`, `abs_lamCon_add_lamLin_lt`, `lam_add_lt_and_neg`
(`Exact/Constants/Eigenpair.lean`). Nothing uses it. The proofs of the first three repeat most
of the proof of `propositions_of_printed`, in three parts so that each stays within the default
heartbeat limit, and the third also repeats the end of the proof of
`Eigenpair.Fields.exists_eigenpairPerturbation`; `exists_profileEigenpair` keeps the bounds that the
paper prints, and this module states the sharper ones beside it.

## What stays open

Nothing is assumed. The bounds `|λ_con| < 0.0000142` and `|λ_lin| < 0.00241` are steps of the
proof, not conclusions: `λ_con` and `λ_lin` do not occur in the statement.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open NavierStokes.SpectralProfile PDE PDE.Fluid.Stokes.Ball
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Topology Matrix

namespace NavierStokes.Nonuniqueness.Exact.November

open Eigenpair

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

/-- **The constant of Proposition 2 for the November data is at most `1700`** (p. 47), the last
step of `propositions_of_printed`. For every `ε₅ < 0.00188` and every `λ_con` with
`|λ_con| < 0.0000142`, the bound `(1 + Θ_φ) N₀ / √η_v + |λ_con| + (M₅ + ε₅ / √η_v) N₀` of
`Eigenpair.eigenpairPerturbation_of_correction` at `eigenInputs`, with
`N₀ = ε̂ / (2 ((ã - η_v b^v) (b^v - c^v / (2 √η_v)))^{1/2}) < 0.000131`, is at most
`1700 (ε_v + ε_U)`. Of the printed bounds only (4.67) is assumed, through
`eigenInputs_certified`. -/
theorem eigenpairBound_le (h67 : EigenvalueLe) {ε₅ lcon : ℝ} (hε₅lt : ε₅ < 188 / 10 ^ 5)
    (hlcon : |lcon| < 142 / 10 ^ 7) :
    (1 + eigenInputs.Θφ) / √etaV * (eigenInputs.epsHat / (2 * √((aTilde aV eigenInputs.Θs
        eigenInputs.M₅ ε₅ etaV RV - etaV * bV) * (bV - cV / (2 * √etaV))))) + |lcon| +
      (eigenInputs.M₅ + ε₅ / √etaV) * (eigenInputs.epsHat / (2 * √((aTilde aV eigenInputs.Θs
        eigenInputs.M₅ ε₅ etaV RV - etaV * bV) * (bV - cV / (2 * √etaV))))) ≤
      1700 * (epsV + epsU) := by
  have ht := eigenInputs_certified h67
  obtain ⟨hN₀, -⟩ := output_lt (aTilde_gt ht hε₅lt) (epsHat_lt ht)
  have hN₀0 : 0 ≤ eigenInputs.epsHat / (2 * √((aTilde aV eigenInputs.Θs eigenInputs.M₅ ε₅ etaV RV -
      etaV * bV) * (bV - cV / (2 * √etaV)))) := div_nonneg (epsHat_nonneg ht) (by positivity)
  have hsqrt : (48 / 100 : ℝ) ≤ √etaV := Real.le_sqrt_of_sq_le (by rw [etaV]; interval)
  have hr : 1 / √etaV ≤ 100 / 48 := by
    rw [div_le_div_iff₀ (by linarith) (by interval)]
    linarith
  have hr0 : 0 ≤ 1 / √etaV := by positivity
  have hΘφ : eigenInputs.Θφ = 521 / 10 := rfl
  have hM₅ : eigenInputs.M₅ = 15 := rfl
  generalize eigenInputs.epsHat / (2 * √((aTilde aV eigenInputs.Θs eigenInputs.M₅ ε₅ etaV RV -
      etaV * bV) * (bV - cV / (2 * √etaV)))) = N₀ at hN₀ hN₀0 ⊢
  rw [hΘφ, hM₅, div_eq_mul_one_div (1 + 521 / 10 : ℝ), div_eq_mul_one_div ε₅]
  generalize 1 / √etaV = r at hr hr0 ⊢
  have h1 : (1 + 521 / 10 : ℝ) * r * N₀ ≤ (1 + 521 / 10) * (100 / 48) * (131 / 10 ^ 6) := by
    gcongr
  have h2 : (15 + ε₅ * r) * N₀ ≤ (15 + 188 / 10 ^ 5 * (100 / 48)) * (131 / 10 ^ 6) := by
    gcongr
  have h3 := abs_nonneg lcon
  norm_num [epsV, epsU] at h1 h2 ⊢
  linarith

/-- **(4.53) for the November fields** (p. 39), a step of `propositions_of_printed`. For every
divergence-free `U₁ ∈ H¹(ℝ³)³` and every odd divergence-free `w ∈ H¹(ℝ³)³` orthogonal to `v̄`, the
functional `λ_lin((I + G^v) ·)` of `eigenFields U₁` satisfies
`|λ_lin(w)| ⩽ (M₅ + ε₅ / √η_v) (η_v ‖w‖²_{L²} + ‖∇w‖²_{L²})^{1/2}`, with `ε₅` the bound (4.52) at
the norms of `U = U₁ + G^U U₁`. The part without `U` is the dual bound (4.87) at the mass weight
`0.23187 ⩽ η_v`; the part with `U` is (4.52) with (4.68), (4.69) and (4.81). -/
theorem abs_lamLin_le (h67 : EigenvalueLe) (h68 : NormVbarLe) (h69 : NormGradVbarLe)
    (h81 : OddAmplificationLe) (h87 : EigenvalueFunctionalLe) (U₁ : H)
    (hU₁div : Stationary.divergenceCLM U₁ = 0) (w : H) (hwodd : w ∈ oddSectorH1)
    (hdiv : Stationary.divergenceCLM w = 0)
    (horth : ⟪Stationary.massCLM w, Stationary.massCLM vbarH1⟫ = 0) :
    |(eigenFields U₁ hU₁div).lamLin w| ≤ (eigenInputs.M₅ +
        eigenInputs.eps5 ‖Stationary.massCLM (U₁ + GEvenH1 U₁)‖
          ‖Stationary.gradientCLM (U₁ + GEvenH1 U₁)‖ / √etaV) *
      √(etaV * ‖Stationary.massCLM w‖ ^ 2 + ‖Stationary.gradientCLM w‖ ^ 2) := by
  have ht := eigenInputs_certified h67
  rw [Fields.lamLin_apply]
  refine Eigenpair.abs_add_le_mul_sqrt (by rw [etaV]; interval) (mul_nonneg
    (by linarith [ht.Θφ_nonneg]) (add_nonneg (mul_nonneg ht.dvSup_nonneg (norm_nonneg _))
      (mul_nonneg ht.vSup_nonneg (norm_nonneg _)))) ?_ ?_
  · have horth' : ∫ x, ⟪Stationary.representative w x, vbar x⟫ = 0 := by
      rw [← horth]
      exact (Stationary.inner_massCLM_eq_integral (Stationary.memLp_representative w)
        memLp_vbar (ae_eq_refl _) representative_vbarH1_ae).symm
    have h1 : ⟪(eigenFields U₁ hU₁div).h0,
        Stationary.massCLM (w + (eigenFields U₁ hU₁div).G w)⟫ =
          ∫ x, ⟪g0 x, Stationary.representative w x⟫ := inner_massField_h0_add_GOddH1 w
    rw [h1]
    exact abs_le_mul_sqrt_of_weight_le (by rw [etaV]; interval)
      (by rw [eigenInputs, EigenpairInputs.printed]; interval) (h87 w hwodd hdiv horth')
  · have hS : ∀ᵐ x ∂(volume : Measure (ℝ^3)),
        ‖Stationary.representative vbarH1 x‖ ≤ eigenInputs.vSup :=
      ae_norm_representative_vbarH1_le h68
    have hL : ∀ᵐ x ∂(volume : Measure (ℝ^3)),
        √(∑ k, ∑ i, Stationary.gradientRepresentative vbarH1 x k i ^ 2) ≤ eigenInputs.dvSup :=
      sqrt_sum_sq_gradientRepresentative_vbarH1_le h69
    have h421 : ∀ w : H, ‖Stationary.massCLM (GOddH1 w)‖ ≤
        eigenInputs.Θφ * ‖Stationary.massCLM w‖ := fun w ↦ norm_massCLM_GOddH1_le h81 w
    exact Eigenpair.abs_lamLinU_add_G_le (U₁ + GEvenH1 U₁) vbarH1 GOddH1 hS hL h421 w

namespace NumericalBounds

variable (h : NumericalBounds)
include h

/-- **Theorem 2 for the November data with the sharper bounds of Section 4.5, from the printed
numbers** (arXiv:2509.25116v3, p. 4 and pp. 45-47). There are `U`, `v ∈ H¹(ℝ³)³` and `λ` with
the conclusion of `NumericalBounds.exists_profileEigenpair`: `(smoothProfile Ū U, v̄ + v, λ̄ + λ)`
has the conclusion of Theorem 2, `ṽ = v̄ + v ≠ 0`, and `U` and `(λ, v)` have the conclusions of
Propositions 1 and 2 with the constants `2 (1 + 4.29) / a^U` and `1700`. Moreover
`‖U‖_{L²} < 0.000487` (4.95), `‖∇U‖_{L²} < 0.000445` (4.96), `|λ| < 0.00243` (4.103) and
`λ̃ = λ̄ + λ < -0.1106` (Step 6, p. 47).

`U = U₁ + G^U U₁` and `(λ, v) = (λ_lin(v₁) + λ_con, v₁ + G^v v₁)` are built as in
`NumericalBounds.exists_profileEigenpair`. The bound of `λ` is (4.102) on the ball
`η_v ‖v₁‖² + ‖∇v₁‖² ⩽ R_v²` of (4.101) that `Eigenpair.Fields.exists_correction` gives, with
(4.99) and (4.100). -/
theorem exists_profileEigenpair_sharp :
    ∃ (U v : H) (lam : ℝ),
      ProfileEigenpair (smoothProfile Ubar U) (vbarH1 + v) (lambdaBar + lam) datum ∧
          vbarH1 + v ≠ 0 ∧
      ProfilePerturbation Ubar profile.stationaryResidual epsU (2 * (1 + 429 / 100) / aU) U ∧
      EigenpairPerturbation Ubar U lambdaBar vbarH1
          (eigenResidual vbar qbar lambdaBar) epsU epsV 1700 lam v ∧
      ‖Stationary.massCLM U‖ < 487 / 10 ^ 6 ∧ ‖Stationary.gradientCLM U‖ < 445 / 10 ^ 6 ∧
      |lam| < 243 / 10 ^ 5 ∧ lambdaBar + lam < -(1106 / 10 ^ 4) := by
  have hsmall := h.small
  obtain ⟨h65, h66, h67, h68, h69, h70, h71, h72, h74, h75, h76, h77, h78, h79, h80, h81, h82,
    h83, h84, h85, h86, h87, hΘs⟩ := h
  -- From here to `hc`, the proof of `propositions_of_printed`, with (4.53) as `abs_lamLin_le`.
  obtain ⟨U₁, hU₁even, -, hfam, hU₁div, h116⟩ :=
    November.exists_correction h65 h70 h71 h72 h74 h76 h77 h79 h80 h84 h85 h86
  have hs := ProfileInputs.printed_certified
  have ht := eigenInputs_certified h67
  -- The norms of `U = U₁ + G^U U₁`, by (4.44), (4.95) and (4.96).
  obtain ⟨hN, hgU⟩ := Profile.norm_add_G_le profileFields.ballProblems
    (Θφ := ProfileInputs.printed.Θφ) (Θdφ := ProfileInputs.printed.Θdφ)
    (fun w ↦ norm_massCLM_GEvenH1_le h79 w) (fun w ↦ norm_gradientCLM_GEvenH1_le h80 w) U₁
  have h95 := hfam (1 + ProfileInputs.printed.Θφ) 0 (by linarith [hs.Θφ_nonneg]) le_rfl
  rw [zero_mul, add_zero] at h95
  have h96 := hfam ProfileInputs.printed.Θdφ 1 hs.Θdφ_nonneg zero_le_one
  rw [one_mul] at h96
  have hUnorm : ‖Stationary.massCLM (U₁ + GEvenH1 U₁)‖ < 487 / 10 ^ 6 :=
    (hN.trans h95).trans_lt (JU_correction_lt hs)
  have hg : ‖Stationary.gradientCLM (U₁ + GEvenH1 U₁)‖ < 445 / 10 ^ 6 :=
    (hgU.trans h96).trans_lt (JU_correction_grad_lt hs)
  -- The feedback `ε₅` of (4.52), bounded by (4.100).
  have hε₅lt : eigenInputs.eps5 ‖Stationary.massCLM (U₁ + GEvenH1 U₁)‖
      ‖Stationary.gradientCLM (U₁ + GEvenH1 U₁)‖ < 188 / 10 ^ 5 :=
    ((eps5_le (s := ProfileInputs.printed) ht hN hgU).trans
      (hfam _ _ (pFeedback_nonneg hs ht) (qFeedback_nonneg ht))).trans_lt (JU_pFeedback_qFeedback_lt
          hs ht)
  have hε₅0 : 0 ≤ eigenInputs.eps5 ‖Stationary.massCLM (U₁ + GEvenH1 U₁)‖
      ‖Stationary.gradientCLM (U₁ + GEvenH1 U₁)‖ :=
    mul_nonneg (by linarith [ht.Θφ_nonneg]) (add_nonneg
      (mul_nonneg ht.dvSup_nonneg (norm_nonneg _)) (mul_nonneg ht.vSup_nonneg (norm_nonneg _)))
  -- The bounds of `v̄`, of `G^v` and of its quadratic form.
  have hS : ∀ᵐ x ∂(volume : Measure (ℝ^3)),
      ‖Stationary.representative vbarH1 x‖ ≤ eigenInputs.vSup :=
    ae_norm_representative_vbarH1_le h68
  have hL : ∀ᵐ x ∂(volume : Measure (ℝ^3)),
      √(∑ k, ∑ i, Stationary.gradientRepresentative vbarH1 x k i ^ 2) ≤ eigenInputs.dvSup :=
    sqrt_sum_sq_gradientRepresentative_vbarH1_le h69
  have h421 : ∀ w : H, ‖Stationary.massCLM (GOddH1 w)‖ ≤
      eigenInputs.Θφ * ‖Stationary.massCLM w‖ := fun w ↦ norm_massCLM_GOddH1_le h81 w
  have h421' : ∀ w : H, ‖Stationary.gradientCLM (GOddH1 w)‖ ≤
      eigenInputs.Θdφ * ‖Stationary.massCLM w‖ := fun w ↦ norm_gradientCLM_GOddH1_le h82 w
  have hΘs' : ∀ w : H, |⟪Stationary.massCLM (w + GOddH1 w), Stationary.massCLM w⟫| ≤
      eigenInputs.Θs * ‖Stationary.massCLM w‖ ^ 2 :=
    fun w ↦ abs_inner_massCLM_add_GOddH1_le hΘs w
  -- (4.99) and the coefficients (4.56).
  have hlcon : |lamCon (U₁ + GEvenH1 U₁) vbarH1| < 142 / 10 ^ 7 :=
    abs_lamCon_lt ht (abs_lamCon_le_of_norm_eq_one _ _ hS norm_massCLM_vbarH1) hg
  have hco := coefficients ht SobolevSpace.Inequalities.sobolevProductConstantThree_pos.le le_rfl
    (norm_nonneg (Stationary.gradientCLM (U₁ + GEvenH1 U₁))) hg hlcon
  -- (4.53): the dual bound (4.87) for the part without `U`, and (4.52) for the part with `U`.
  have h453 := abs_lamLin_le h67 h68 h69 h81 h87 U₁ hU₁div
  -- (4.58): the load, with (4.66), (4.83) and the bound (4.43) of `U₁`.
  have h458 : ∀ z : H, |(eigenFields U₁ hU₁div).forcing z| ≤
      eigenInputs.epsHat * ‖Stationary.massCLM z‖ := fun z ↦
    (eigenFields U₁ hU₁div).abs_forcing_le U₁ (GEvenH1 U₁) rfl
      ((Selfsimilar.norm_massField (eigenResidual vbar qbar lambdaBar)
        (memLp_eigenResidual lambdaBar)).le.trans
          (ENNReal.toReal_le_of_le_ofReal (by rw [epsV]; interval) h66))
      hS hL (fun z ↦ abs_convectionTrilinear_GEvenH1_le h83 U₁ z)
      (hfam _ _ (add_nonneg ht.dvSup_nonneg ht.ΘF_nonneg) ht.vSup_nonneg) z
  have hc : Continuous Ubar := profile.locallyLipschitz_cartesianVelocity.continuous
  -- The proof of `Eigenpair.Fields.exists_eigenpairPerturbation` for `eigenFields U₁ hU₁div`,
  -- with the ball bound `hR` of the correction `v₁` kept.
  have h7 := eigenpairBoundedMapping_of_lt ht hε₅lt (epsHat_nonneg ht) (epsHat_lt ht)
  have hM₅0 : 0 ≤ eigenInputs.M₅ := by rw [eigenInputs, EigenpairInputs.printed]; interval
  obtain ⟨v₁, hodd, hdiv, horth, hR, hN₁, htested⟩ := (eigenFields U₁ hU₁div).exists_correction
    hc.aestronglyMeasurable (hc.norm.pow 2).locallyIntegrable h7 (by rw [cV]; interval) hM₅0 hε₅0
    hco ht.Θφ_nonneg ht.Θdφ_nonneg le_rfl le_rfl h421 h421' hΘs'
    (fun ρ hρ u hu ↦ le_finiteRankForm_odd h70 h71 h72 h75 h76 h78 hρ u hu) h453
    (mul_nonneg (by linarith [ht.Θφ_nonneg]) (add_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg ht.dvSup_nonneg (norm_nonneg _))) (mul_nonneg ht.vSup_nonneg (norm_nonneg _))))
    (fun w ↦ (eigenFields U₁ hU₁div).abs_lamLin_le_mass hS hL h421 w) h458
  replace horth : ⟪Stationary.massCLM v₁, Stationary.massCLM vbarH1⟫ = 0 := horth
  -- `v = v₁ + G^v v₁` is odd, divergence-free and orthogonal to `v̄`.
  have hGodd : GOddH1 v₁ ∈ oddSectorH1 := by
    change finiteRankCorrection qOddL2 phiOddH1 v₁ ∈ oddSectorH1
    rw [finiteRankCorrection_apply]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (phiOddH1_mem_oddSectorH1 j)
  have hvdiv : Stationary.divergenceCLM (v₁ + GOddH1 v₁) = 0 := by
    rw [map_add, hdiv, zero_add]
    exact divergenceCLM_finiteRankCorrection divergenceCLM_phiOddH1 v₁
  have hvorth : ⟪Stationary.massCLM (v₁ + GOddH1 v₁), Stationary.massCLM vbarH1⟫ = 0 := by
    rw [map_add, inner_add_left, horth, zero_add]
    change ⟪Stationary.massCLM (finiteRankCorrection qOddL2 phiOddH1 v₁), _⟫ = 0
    rw [finiteRankCorrection_apply, map_sum, sum_inner]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [map_smul, inner_smul_left, inner_massCLM_phiOddH1_vbarH1 j, mul_zero]
  have hE := eigenpairPerturbation_of_correction (eigenFields U₁ hU₁div).lamLin qOddL2 phiOddH1
    (lamCon (U₁ + GEvenH1 U₁) vbarH1) (epsU := epsU) (epsv := epsV) h7 hM₅0 hε₅0
    (epsHat_nonneg ht) ht.Θφ_nonneg (by rw [epsV, epsU]; interval) divergenceCLM_phiOddH1
    inner_massCLM_phiOddH1_vbarH1 h421 le_rfl hdiv horth hN₁ (h453 v₁ hodd hdiv horth)
    ((eigenFields U₁ hU₁div).eigenpairPerturbationEquation (memLp_eigenResidual lambdaBar) rfl
      profile.cartesianVelocityTop profile.cartesianVelocityTop_ae hc
      (fun x hx ↦ (profile.contDiffAt_cartesianVelocity hx).of_le (by simp))
      (fun x hx ↦ profile.divergence_cartesianVelocity hx)
      (fun i j ↦ (profile.memLp_partialDeriv_cartesianVelocity_component profile_scale_pos
        (p := 2) (by norm_num) i j).locallyIntegrable (by norm_num))
      profile.isEvenAxisymmetric_cartesianVelocity
      (add_mem hU₁even (finiteRankCorrection_mem_evenSectorH1 phiEvenH1_mem_evenSectorH1 U₁))
      vbarH1_mem_oddSectorH1 divergenceCLM_vbarH1 phiOddH1_mem_oddSectorH1 weakEigenResidual
      inner_fOddL2 hodd hdiv htested fun hclass ↦
        direction (memLp_eigenResidual lambdaBar) profile.cartesianVelocityTop
          profile.cartesianVelocityTop_ae hc (eigenFields U₁ hU₁div).U_div vbarH1_mem_oddSectorH1
          divergenceCLM_vbarH1 norm_massCLM_vbarH1 inner_massField_eigenResidual_vbarH1
          weakEigenResidual (fun φ hφ _ ↦ weakForm_vbar_eq_inner_h0
            profile.cartesianVelocityTop profile.cartesianVelocityTop_ae φ hφ)
          (add_mem hodd hGodd) hvdiv hvorth ((eigenFields U₁ hU₁div).lamLin_apply v₁)
          fun χ hχ hχodd hχorth ↦ hclass ⟨χ, hχ, hχodd, hχorth⟩)
  -- (4.102) on the ball of (4.101), and (4.103).
  have hball : √(etaV * ‖Stationary.massCLM v₁‖ ^ 2 + ‖Stationary.gradientCLM v₁‖ ^ 2) ≤ RV :=
    Real.sqrt_le_iff.mpr ⟨by rw [RV]; interval, hR⟩
  have hlin := abs_lamLin_lt ht ((h453 v₁ hodd hdiv horth).trans (mul_le_mul_of_nonneg_left
    hball (add_nonneg hM₅0 (div_nonneg hε₅0 (Real.sqrt_nonneg _))))) hε₅lt
  have hlam : |(eigenFields U₁ hU₁div).lamLin v₁ + lamCon (U₁ + GEvenH1 U₁) vbarH1| <
      243 / 10 ^ 5 := by
    rw [add_comm]
    exact abs_lamCon_add_lamLin_lt hlcon hlin
  -- Propositions 1 and 2 with the constants of `propositions_of_printed`.
  have hP1 : ProfilePerturbation Ubar profile.stationaryResidual epsU (2 * (1 + 429 / 100) / aU)
      (U₁ + GEvenH1 U₁) :=
    ⟨(eigenFields U₁ hU₁div).U_div, h116, hUnorm.le.trans (by rw [aU, epsU]; interval)⟩
  have hP2 : EigenpairPerturbation Ubar (U₁ + GEvenH1 U₁) lambdaBar vbarH1
      (eigenResidual vbar qbar lambdaBar) epsU epsV 1700
      ((eigenFields U₁ hU₁div).lamLin v₁ + lamCon (U₁ + GEvenH1 U₁) vbarH1) (v₁ + GOddH1 v₁) := by
    refine ⟨hE.divergenceFree, hE.eigenpairPerturbationEquation, hE.orthogonal,
      hE.norm_add_abs_le.trans ?_⟩
    rw [div_mul_cancel₀ _ (by norm_num [epsV, epsU])]
    exact eigenpairBound_le h67 hε₅lt hlcon
  -- Theorem 2 is Propositions 1 to 4 together, and Step 6 is (4.67) with (4.103).
  obtain ⟨h3, hv⟩ := profileEigenpair_and_ne_zero profile_Ubar weakProfileResidual hP1 hP2
    weakEigenResidual divergenceCLM_vbarH1 norm_massCLM_vbarH1 hsmall
  exact ⟨_, _, _, h3, hv, hP1, hP2, hUnorm, hg, hlam, (lam_add_lt_and_neg ht hlam).1⟩

end NumericalBounds

/-- **Theorem 2 of Hou, Wang and Yang for the November data with the sharper bounds of
Section 4.5** (arXiv:2509.25116v3, p. 4 and pp. 45-47), with no hypothesis. There are `U`, `v`
and `λ` with the conclusion of `exists_profileEigenpair` and moreover `‖U‖_{L²} < 0.000487`
(4.95), `‖∇U‖_{L²} < 0.000445` (4.96), `|λ| < 0.00243` (4.103) and `λ̃ = λ̄ + λ < -0.1106`
(Step 6, p. 47). This is `NumericalBounds.exists_profileEigenpair_sharp` at `numericalBounds`. -/
theorem exists_profileEigenpair_sharp :
    ∃ (U v : H) (lam : ℝ),
      ProfileEigenpair (smoothProfile Ubar U) (vbarH1 + v) (lambdaBar + lam) datum ∧
          vbarH1 + v ≠ 0 ∧
      ProfilePerturbation Ubar profile.stationaryResidual epsU (2 * (1 + 429 / 100) / aU) U ∧
      EigenpairPerturbation Ubar U lambdaBar vbarH1
          (eigenResidual vbar qbar lambdaBar) epsU epsV 1700 lam v ∧
      ‖Stationary.massCLM U‖ < 487 / 10 ^ 6 ∧ ‖Stationary.gradientCLM U‖ < 445 / 10 ^ 6 ∧
      |lam| < 243 / 10 ^ 5 ∧ lambdaBar + lam < -(1106 / 10 ^ 4) :=
  numericalBounds.exists_profileEigenpair_sharp

/- The sharp statement gives the statement of `exists_profileEigenpair`: drop the last four
conjuncts. -/
example : type_of% @exists_profileEigenpair :=
  let ⟨U, v, lam, h1, h2, h3, h4, _⟩ := exists_profileEigenpair_sharp
  ⟨U, v, lam, h1, h2, h3, h4⟩

end NavierStokes.Nonuniqueness.Exact.November
