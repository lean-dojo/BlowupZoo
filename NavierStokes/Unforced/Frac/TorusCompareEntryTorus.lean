/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusStepCompare
public import NavierStokes.Unforced.Torus.CompareStatements
public import NavierStokes.Unforced.Torus.SeqOps
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers

/-!
# The matrix entries of the linearized problem on the torus, in closed form

## Motivation

The comparison of the torus with `ℝ³` is made entry by entry in a lower triangular matrix.
This module computes the entries on the torus for the fractional heat flow as explicit
integrals, the proposition `FracTorusEntryFormula`. It serves the analogue with fractional
dissipation of the comparison step of the torus chain (question `unforced`).

## The idea

The entry `fracTorusEntry` is the source produced on step `m` by the shell data `ζ_m`,
carried through `j` shift steps and restricted at the scale of step `m + j`. The source is
`∑ₗ ∫ wₗ(σ) fracLambdaTorus α φₗ b μ_m (s - σ) ζ_m(σ) dσ`, where `fracLambdaTorus` is
`-μ^(-1/(4α))` times the torus source operator applied to the advected shell data. The torus
heat flow at the time `μ t` carries the source operator at `τ` to the one at `t + τ`. With
the closed form of the shift chain, the entry is `θ^(-j)` times the sum over `l` of the
integrals of the restricted source at the time `1 - σ - λʲ (1 - s)`, multiplied by
`(λʲ)^κ`, over `[0, s]` for `j = 0` and over the whole step for `j ≥ 1`. The factor
`(λ^κ/θ)ʲ` of the chain is split as `θ^(-j) (λʲ)^κ`.

## Main results

* **all** `Breakdown.Periodic.fracTorusEntryFormula`: for `α > 1` the proposition
  `FracTorusEntryFormula α` holds, for `0 < T ≤ 1`, `1/2 ≤ λ < 1`, `θ > 0`, `b > 0` with
  `√(simScale α T) b ≤ 1/8` and every approximant. Hypotheses: `FracTorusChainFormula α`,
  `FracTorusLambdaFormula α`, `FracTorusLambdaBound α`, `FracTorusForceAlgebra α`,
  `FracSourceOpExists α`.
* **all** `Breakdown.Periodic.TorusCompareEntryTorus.Internal.heat_sourceOp`,
  `Breakdown.Periodic.TorusCompareEntryTorus.Internal.heat_lambdaTorus`: for `μ > 0`,
  `t ≥ 0`, `τ > 0`, the heat flow at `μ t` maps `fracSourceOp α μ τ A` to
  `fracSourceOp α μ (t + τ) A`, and the same for `fracLambdaTorus`.
* **general lemma** `Breakdown.Periodic.TorusCompareEntryTorus.Internal.lambda_integrable`: the
  integrand of the source is integrable on `[0, u]` for `0 ≤ u ≤ 1`.
* **general lemma** `Breakdown.Periodic.TorusCompareEntryTorus.Internal.entry_pointwise`: the
  pointwise identity that moves the heat operator and the scalars through the restriction.
* and 5 further lemmas.

## Relations

The entries and the statement are in `NavierStokes.Unforced.Frac.StTorusStepCompare`. The
hypotheses are proved in `NavierStokes.Unforced.Frac.TorusCompareChain`,
`NavierStokes.Unforced.Frac.TorusCompareLambda`, `NavierStokes.Unforced.Frac.TorusShellLambda`,
`NavierStokes.Unforced.Frac.TorusForce` and `NavierStokes.Unforced.Frac.TorusSource`.
`NavierStokes.Unforced.Frac.TorusCompareWindow` uses the formula, through
`NavierStokes.Unforced.Frac.TorusBlowupExports`.

The module uses the shared lemmas `Breakdown.Periodic.fracSourceOp_eq_fracTorusForce` of
`NavierStokes.Unforced.Frac.StTorusShell`.

## What stays open

Nothing inside the module: the formula is an identity, given five propositions that other
modules prove.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

noncomputable section

namespace Breakdown.Periodic

namespace TorusCompareEntryTorus.Internal

theorem heat_sourceOp {α : ℝ} (hF : FracTorusForceAlgebra α) (hE : FracSourceOpExists α) {μ t τ : ℝ}
    (hμ : 0 < μ) (ht : 0 ≤ t) (hτ : 0 < τ) (A : Freq.L2R) :
    fracTorusHeat α (μ * t) (fracSourceOp α μ τ A) = fracSourceOp α μ (t + τ) A := by
  rw [fracSourceOp_eq_fracTorusForce hE hμ, fracSourceOp_eq_fracTorusForce hE hμ,
    hF.2.1 (μ * τ) (μ * (t + τ)) (mul_pos hμ hτ) (by nlinarith),
    show μ * (t + τ) - μ * τ = μ * t by ring]

theorem heat_lambdaTorus {α : ℝ} (hF : FracTorusForceAlgebra α) (hE : FracSourceOpExists α)
    (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ) {μ t τ : ℝ} (hμ : 0 < μ)
    (ht : 0 ≤ t) (hτ : 0 < τ) (ζ : ShellData) :
    fracTorusHeat α (μ * t) (fracLambdaTorus α φ hφ b μ τ ζ) = fracLambdaTorus α φ hφ b μ (t + τ) ζ := by
  simp only [fracLambdaTorus, neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_neg, map_smul]
  rw [heat_sourceOp hF hE hμ ht hτ]

theorem lambdaTorus_continuousOn {α : ℝ} (hF : FracTorusForceAlgebra α) (hE : FracSourceOpExists α)
    (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ) {μ : ℝ} (hμ : 0 < μ) (ζ : ShellData) :
    ContinuousOn (fun τ => fracLambdaTorus α φ hφ b μ τ ζ) (Ioi 0) := by
  have e : (fun τ => fracLambdaTorus α φ hφ b μ τ ζ) = fun τ =>
      -((μ ^ (-(1 / (4 * α)))) • fracTorusForce α (μ * τ)
        (fun x => ((advectShell φ hφ b ζ : Freq.L2R) : Space → Space) (simCoord (simScale α μ) x))) := by
    funext τ
    simp only [fracLambdaTorus, neg_apply, smul_apply,
      ContinuousLinearMap.comp_apply]
    rw [fracSourceOp_eq_fracTorusForce hE hμ]
  have hc : ContinuousOn (fun τ : ℝ => fracTorusForce α (μ * τ)
      (fun x => ((advectShell φ hφ b ζ : Freq.L2R) : Space → Space) (simCoord (simScale α μ) x))) (Ioi 0) :=
    (hF.2.2 _).comp (continuous_const.mul continuous_id).continuousOn fun τ hτ => mul_pos hμ hτ
  rw [e]
  exact (hc.const_smul (μ ^ (-(1 / (4 * α))))).neg

theorem lambda_integrable {α : ℝ} (hα : 1 < α) (hF : FracTorusForceAlgebra α)
    (hE : FracSourceOpExists α) (hB : FracTorusLambdaBound α) {L b : ℝ} (A : Approximant L b) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hμ : IsShellScale (simScale α μ) b) (n : ℕ) (l : Fin A.terms)
    (ζ : Piece ShellData L) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    IntervalIntegrable (fun σ => extendPiece (A.weight n l) σ •
      fracLambdaTorus α (A.field n l) (A.isTest n l) b μ (u - σ) (extendPiece ζ σ)) volume 0 u := by
  obtain ⟨C, hC0, hC⟩ := hB
  have hK0 : 0 ≤ C * ‖Freq.embedX (A.field n l)‖ := mul_nonneg hC0 (norm_nonneg _)
  have hexp : -(3 / 4 : ℝ) ≤ -(3 / (4 * α)) := by
    have h1 : 3 / (4 * α) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  have hΛ : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ‖fracLambdaTorus α (A.field n l) (A.isTest n l) b μ τ‖ ≤
      (C * ‖Freq.embedX (A.field n l)‖) * τ ^ (-(3 / 4 : ℝ)) := by
    intro τ hτ hτ1
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK0 (rpow_nonneg hτ.le _)) fun ζ => ?_
    have hr : τ ^ (-(3 / (4 * α))) ≤ τ ^ (-(3 / 4 : ℝ)) := rpow_le_rpow_of_exponent_ge hτ hτ1 hexp
    calc _ ≤ C * τ ^ (-(3 / (4 * α))) * ‖Freq.embedX (A.field n l)‖ * ‖ζ‖ :=
          hC _ (A.isTest n l) b μ τ hμ0 hμ1 hμ hτ ((mul_le_of_le_one_left hτ.le hμ1).trans hτ1) ζ
      _ ≤ C * τ ^ (-(3 / 4 : ℝ)) * ‖Freq.embedX (A.field n l)‖ * ‖ζ‖ := by gcongr
      _ = _ := by ring
  have h := SeqOps.Internal.convKernel_integrable
    (fun τ => fracLambdaTorus α (A.field n l) (A.isTest n l) b μ τ) (A.weight n l) hK0 hΛ
    (fun ζ => lambdaTorus_continuousOn hF hE _ _ _ hμ0 ζ) ζ u hu hu1
  have h2 := (h.comp_sub_left u).symm
  simp only [sub_zero, sub_self] at h2
  simpa only [SeqOps.Internal.convKernel, sub_sub_cancel] using h2

theorem entry_pointwise {α : ℝ} (hF : FracTorusForceAlgebra α) (hE : FracSourceOpExists α)
    (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ) {μ μ' c d θ' w t τ τ' : ℝ}
    (hμ : 0 < μ) (ht : 0 ≤ t) (hτ : 0 < τ) (hτ' : t + τ = τ') (hc : c = θ' * d) (ζ : ShellData) :
    w • ((restrictTorus μ' b).comp (c • fracTorusHeat α (μ * t))) (fracLambdaTorus α φ hφ b μ τ ζ) =
      θ' • (w • restrictTorus μ' b (d • -((μ ^ (-(1 / (4 * α)))) •
        fracSourceOp α μ τ' (advectShell φ hφ b ζ)))) := by
  show w • restrictTorus μ' b (c • fracTorusHeat α (μ * t) (fracLambdaTorus α φ hφ b μ τ ζ)) = _
  rw [heat_lambdaTorus hF hE φ hφ b hμ ht hτ, hτ', hc, map_smul, map_smul, smul_smul, smul_smul, smul_smul]
  simp only [fracLambdaTorus, neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply]
  congr 1
  ring

end TorusCompareEntryTorus.Internal

open TorusCompareEntryTorus.Internal in
theorem fracTorusEntryFormula (α : ℝ) (hα : 1 < α) (hCh : FracTorusChainFormula α hα)
    (hL : FracTorusLambdaFormula α) (hB : FracTorusLambdaBound α) (hF : FracTorusForceAlgebra α)
    (hE : FracSourceOpExists α) : FracTorusEntryFormula α hα := by
  intro T lam θ hT hT1 hl hl1 b A hlt hl2 hθ hb hTb ζ m j s
  have hL0 : 0 < 1 - lam := by linarith
  have hL1 : 1 - lam ≤ 1 := by linarith
  have hμ0 := stepScale_pos hT hl m
  have hμ1 := stepScale_le_one hT1 hl hl1 m
  have hsh : IsShellScale (simScale α (stepScale T lam m)) b := isShellScale_sim hα hT hT1 hl hl1 hb hTb m
  have hy := hL (1 - lam) b T lam A hL0 hL1 hT hT1 hl hl1 hb hTb ζ m
  have push : ∀ (Φ : V →L[ℝ] ShellData) (u : ℝ), 0 ≤ u → u ≤ 1 →
      Φ (∑ l, ∫ σ in (0 : ℝ)..u, extendPiece (A.weight m l) σ •
        fracLambdaTorus α (A.field m l) (A.isTest m l) b (stepScale T lam m) (u - σ) (extendPiece (ζ m) σ)) =
      ∑ l, ∫ σ in (0 : ℝ)..u, extendPiece (A.weight m l) σ •
        Φ (fracLambdaTorus α (A.field m l) (A.isTest m l) b (stepScale T lam m) (u - σ)
          (extendPiece (ζ m) σ)) := by
    intro Φ u hu hu1
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm Φ
      (lambda_integrable hα hF hE hB A hμ0 hμ1 hsh m l (ζ m) hu hu1)]
    simp only [map_smul]
  have hyL : pieceEnd (1 - lam) (fracTorusLambda α A T lam ζ m) = ∑ l, ∫ σ in (0 : ℝ)..(1 - lam),
      extendPiece (A.weight m l) σ •
        fracLambdaTorus α (A.field m l) (A.isTest m l) b (stepScale T lam m) ((1 - lam) - σ)
          (extendPiece (ζ m) σ) :=
    (pieceEnd_eq hL0.le _).trans (hy ⟨1 - lam, hL0.le, le_rfl⟩)
  have e1 : ∀ i : ℕ, shiftChain (fracTorusStep α hα T lam θ hT hT1 hl hl1) m (m + (i + 1))
      (fracTorusLambda α A T lam ζ m) s =
      ((lam ^ dilExponent α / θ) ^ (i + 1) •
        fracTorusHeat α (stepScale T lam m * (lam ^ (i + 1) * (s : ℝ) + lam - lam ^ (i + 1))))
        (pieceEnd (1 - lam) (fracTorusLambda α A T lam ζ m)) :=
    fun i => hCh T lam θ hT hT1 hl hl1 hlt (fracTorusLambda α A T lam ζ m) m i s
  rw [Finset.smul_sum]
  unfold fracTorusEntry
  rcases j with _ | i
  · refine (congrArg (restrictTorus (simScale α (stepScale T lam m)) b)
      ((congrArg (fun f : Piece V (1 - lam) →L[ℝ] Piece V (1 - lam) => f (fracTorusLambda α A T lam ζ m) s)
        (shiftChain_self (fracTorusStep α hα T lam θ hT hT1 hl hl1) m)).trans (hy s))).trans ?_
    refine (push _ s s.2.1 (s.2.2.trans hL1)).trans ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pow_zero (θ⁻¹), one_smul, ite_eq_left rfl]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    have e : (1 : ℝ) - σ - 1 * (1 - (s : ℝ)) = s - σ := by ring
    simp only [pow_zero lam, one_rpow, one_smul, e, add_zero]
    simp only [fracLambdaTorus, neg_apply, smul_apply,
      ContinuousLinearMap.comp_apply]
  · have ht : 0 ≤ lam ^ (i + 1) * (s : ℝ) + lam - lam ^ (i + 1) := by
      have h1 : lam ^ (i + 1) ≤ lam := pow_le_of_le_one hl.le hl1 (Nat.succ_ne_zero i)
      have h2 : 0 ≤ lam ^ (i + 1) * (s : ℝ) := mul_nonneg (pow_nonneg hl.le _) s.2.1
      linarith
    refine (congrArg (restrictTorus (simScale α (stepScale T lam (m + (i + 1)))) b) ((e1 i).trans
      (congrArg (⇑((lam ^ dilExponent α / θ) ^ (i + 1) •
        fracTorusHeat α (stepScale T lam m * (lam ^ (i + 1) * (s : ℝ) + lam - lam ^ (i + 1))))) hyL))).trans ?_
    refine (push ((restrictTorus (simScale α (stepScale T lam (m + (i + 1)))) b).comp
      ((lam ^ dilExponent α / θ) ^ (i + 1) •
      fracTorusHeat α (stepScale T lam m * (lam ^ (i + 1) * (s : ℝ) + lam - lam ^ (i + 1)))))
      (1 - lam) hL0.le hL1).trans ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ite_eq_right (Nat.succ_ne_zero i), ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 - lam)] with σ hne hmem
    rw [uIoc_of_le hL0.le] at hmem
    have hτ : 0 < 1 - lam - σ := sub_pos.2 (lt_of_le_of_ne hmem.2 hne)
    have e2 : lam ^ (i + 1) * (s : ℝ) + lam - lam ^ (i + 1) + (1 - lam - σ) =
        1 - σ - lam ^ (i + 1) * (1 - s) := by ring
    exact entry_pointwise hF hE _ _ _ hμ0 ht hτ e2 (rpow_div_pow_eq_inv_pow_mul hl.le (i + 1)) _

end Breakdown.Periodic
