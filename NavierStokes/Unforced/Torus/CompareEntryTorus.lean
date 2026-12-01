/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.CompareStatements
public import NavierStokes.Unforced.Torus.ChainTorus
public import NavierStokes.Unforced.Torus.SeqOps
public import NavierStokes.Unforced.Torus.ShellTorusBase
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers

/-!
# The entries of the torus Neumann series in shell data

On the torus, the entry from step `m` to step `m + j` of
`torusRestrict ∘ (1 - torusShift)⁻¹ ∘ torusLambda A` is a time integral of the same shape as on
`ℝ³`, with `sourceOp` at the scale `T λᵐ` in place of `heatDivFree`.
`Breakdown.Periodic.torusEntryFormula` proves this closed form, `TorusEntryFormula`, from
`TorusChainFormula`, `TorusLambdaFormula` and `TorusLambdaBound`. It holds for `0 < T ≤ 1`,
`1/2 ≤ λ < 1`, `θ > 0` and `b > 0` with `√T b ≤ 1/8`. `NavierStokes.Unforced.Torus.CompareFinal`
passes the formula to `Breakdown.Periodic.windowBound`.

## Motivation

The operator `torusRestrict ∘ (1 - torusShift)⁻¹ ∘ torusLambda A` of the linearized problem on
the torus is a lower triangular matrix on sequences of shell data. What is its entry from step
`m` to step `m + j`? This module writes it as a time integral, the proposition
`Breakdown.Periodic.TorusEntryFormula`, in the same shape as the whole-space entry. It serves
the comparison step of the torus chain (question `unforced`).

## The idea

On the torus the source on step `m` at the time `s` is
`∑ₗ ∫₀ˢ wₗ(σ) lambdaTorus φₗ b μ_m (s - σ) ζ_m(σ) dσ`, with `μ_m = T λᵐ` and
`lambdaTorus φ b μ τ ζ = -μ^(-1/4) sourceOp μ τ (advectShell φ b ζ)`. The operator
`sourceOp μ τ` takes a field given in the variable `y = (x - c)/√μ`, places it in the cell,
projects it on divergence-free fields and applies the heat flow for the time `μ τ`. The closed
form of the torus shift chain applies `(λ^(1/4)/θ)ʲ heat(μ_m (λʲ s + λ - λʲ))` to the end
value, and `heat(μ t) lambdaTorus(τ) = lambdaTorus(t + τ)`. So the entry is `θ^(-j)` times the
sum over `l` of the integrals of `wₗ(σ) restrictTorus μ_{m+j} b` applied to
`λ^(j/4) (-μ_m^(-1/4) sourceOp μ_m (1 - σ - λʲ(1 - s)) (advectShell φₗ b ζ_m(σ)))`, over
`[0, s]` for `j = 0` and over the whole step for `j ≥ 1`.

## Main results

* **all** `Breakdown.Periodic.torusEntryFormula`: for `0 < T ≤ 1`, `1/2 ≤ λ < 1`, `θ > 0`,
  `b > 0` with `√T b ≤ 1/8`, every approximant `A`, shell sequence `ζ`, indices `m`, `j` and
  time `s`, the entry `torusEntry … b A ζ m (m + j) s` is given by the formula above.
  Hypotheses: `TorusChainFormula`, `TorusLambdaFormula`, `TorusLambdaBound`.
* **all** `Breakdown.Periodic.CompareEntryTorus.Internal.heat_lambdaTorus`:
  `heat (μ t) (lambdaTorus φ b μ τ ζ) = lambdaTorus φ b μ (t + τ) ζ` for `μ > 0`, `t ≥ 0` and
  `τ > 0`.
* **all** `Breakdown.Periodic.CompareEntryTorus.Internal.lambda_integrable`: for a shell scale
  `μ` the integrand of the source is integrable on `[0, u]` for `0 ≤ u ≤ 1`.
* **all** `Breakdown.Periodic.CompareEntryTorus.Internal.entry_pointwise`: the integrand of
  the entry after one heat operator, written with `sourceOp`.
* and 3 further lemmas.

## Relations

`Breakdown.Periodic.torusEntry` and the propositions are defined in
`NavierStokes.Unforced.Torus.CompareStatements`. The hypotheses are proved by
`Breakdown.Periodic.torusChainFormula`, `Breakdown.Periodic.torusLambdaFormula` and
`Breakdown.Periodic.torusLambdaBound`; the proof uses the lemmas on `lambdaTorus` of
`NavierStokes.Unforced.Torus.ChainTorus`. `NavierStokes.Unforced.Torus.CompareFinal` passes
the formula to `Breakdown.Periodic.windowBound`.

## What stays open

Nothing inside the module: an identity for every approximant, from propositions proved in
other modules.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

noncomputable section

namespace Breakdown.Periodic

namespace CompareEntryTorus.Internal

/-- If `TorusLambdaBound` holds, the integrand of the torus source of one term of an approximant is
integrable on `[0, u]` for `0 ≤ u ≤ 1`. The integrand is `σ ↦ extendPiece (A.weight n l) σ •
lambdaTorus (A.field n l) b μ (u - σ) (extendPiece ζ σ)`, for an approximant `A`, a shell scale `μ`
for the radius `b` (`IsShellScale μ b`) and a piece `ζ` of shell data. -/
theorem lambda_integrable (hB : TorusLambdaBound) {L b : ℝ} (A : Approximant L b) {μ : ℝ}
    (hμ : IsShellScale μ b) (n : ℕ) (l : Fin A.terms) (ζ : Piece ShellData L) {u : ℝ} (hu : 0 ≤ u)
    (hu1 : u ≤ 1) :
    IntervalIntegrable (fun σ => extendPiece (A.weight n l) σ •
      lambdaTorus (A.field n l) (A.isTest n l) b μ (u - σ) (extendPiece ζ σ)) volume 0 u := by
  obtain ⟨C, hC0, hC⟩ := hB
  have hK0 : 0 ≤ C * ‖Freq.embedX (A.field n l)‖ := mul_nonneg hC0 (norm_nonneg _)
  have hΛ : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ‖lambdaTorus (A.field n l) (A.isTest n l) b μ τ‖ ≤
      (C * ‖Freq.embedX (A.field n l)‖) * τ ^ (-(3 / 4 : ℝ)) := by
    intro τ hτ hτ1
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK0 (rpow_nonneg hτ.le _)) fun ζ => ?_
    calc _ ≤ _ := hC _ (A.isTest n l) b μ τ hμ hτ ((mul_le_of_le_one_left hτ.le hμ.2.1).trans hτ1) ζ
      _ = _ := by ring
  have h := SeqOps.Internal.convKernel_integrable
    (fun τ => lambdaTorus (A.field n l) (A.isTest n l) b μ τ) (A.weight n l) hK0 hΛ
    (fun ζ => ChainTorus.Internal.lambdaTorus_continuousOn _ _ _ hμ.1 ζ) ζ u hu hu1
  have h2 := (h.comp_sub_left u).symm
  simp only [sub_zero, sub_self] at h2
  simpa only [SeqOps.Internal.convKernel, sub_sub_cancel] using h2

open ShellTorus.Internal in
/-- `heat (μ t) (lambdaTorus φ b μ τ ζ) = lambdaTorus φ b μ (t + τ) ζ` for a test field `φ`,
`μ > 0`, `t ≥ 0` and `τ > 0`. -/
theorem heat_lambdaTorus (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ) {μ t τ : ℝ} (hμ : 0 < μ)
    (ht : 0 ≤ t) (hτ : 0 < τ) (ζ : ShellData) :
    heat (μ * t) (lambdaTorus φ hφ b μ τ ζ) = lambdaTorus φ hφ b μ (t + τ) ζ := by
  rw [ChainTorus.Internal.lambdaTorus_eq_heat φ hφ b hμ hτ (by linarith : τ ≤ t + τ),
    lambdaTorus_apply, sourceOp_apply hμ, map_neg, map_smul,
    show μ * (t + τ) - μ * τ = μ * t by ring]

open ShellTorus.Internal in
/-- The integrand of an entry of the torus Neumann series after one heat operator, written with
`sourceOp`. For a test field `φ`, `μ > 0`, `t ≥ 0`, `τ > 0` and `c = θ' d`, `w • restrictTorus μ' b
(c • heat (μ t) (lambdaTorus φ b μ τ ζ)) = θ' • (w • restrictTorus μ' b (d • -(μ^(-1/4) • sourceOp μ
(t + τ) (advectShell φ b ζ))))`. -/
theorem entry_pointwise (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ) {μ μ' c d θ' w t τ τ' : ℝ}
    (hμ : 0 < μ) (ht : 0 ≤ t) (hτ : 0 < τ) (hτ' : t + τ = τ') (hc : c = θ' * d) (ζ : ShellData) :
    w • ((restrictTorus μ' b).comp (c • heat (μ * t))) (lambdaTorus φ hφ b μ τ ζ) =
      θ' • (w • restrictTorus μ' b (d • -((μ ^ (-(1 / 4 : ℝ))) •
        sourceOp μ τ' (advectShell φ hφ b ζ)))) := by
  show w • restrictTorus μ' b (c • heat (μ * t) (lambdaTorus φ hφ b μ τ ζ)) = _
  rw [heat_lambdaTorus φ hφ b hμ ht hτ, hτ', hc, map_smul, map_smul, smul_smul, smul_smul, smul_smul,
    lambdaTorus_apply]
  congr 1
  ring

end CompareEntryTorus.Internal

open CompareEntryTorus.Internal ChainTorus.Internal ShellTorus.Internal in
/-- If `TorusChainFormula`, `TorusLambdaFormula` and `TorusLambdaBound` hold, the entries of the
torus Neumann series have the closed form `TorusEntryFormula`. The entry
`torusEntry … b A ζ m (m + j) s` is `θ^(-j)` times the sum over `l` of the integrals over `σ` of
`A.weight m l σ • restrictTorus μ' b (lam^(j/4) • -(μ^(-1/4) • sourceOp μ (1 - σ - lam^j (1 - s))
(advectShell (A.field m l) b (ζ m σ))))`, with `μ = stepScale T lam m` and
`μ' = stepScale T lam (m + j)`, over `[0, s]` for `j = 0` and over `[0, 1 - lam]` for `j ≥ 1`. This
is for `0 < T ≤ 1`, `1/2 ≤ lam < 1`, `θ > 0`, `b > 0` with `√T b ≤ 1/8` and every approximant `A`.
-/
theorem torusEntryFormula (hCh : TorusChainFormula) (hL : TorusLambdaFormula) (hB : TorusLambdaBound) :
    TorusEntryFormula := by
  intro hK T lam θ hT hT1 hl hl1 b A hlt hl2 hθ hb hTb ζ m j s
  have hL0 : 0 < 1 - lam := by linarith
  have hL1 : 1 - lam ≤ 1 := by linarith
  have hsh : IsShellScale (stepScale T lam m) b := isShellScale_step hT hT1 hl hl1 hb hTb m
  have hy := hL (1 - lam) b T lam A hL0 hL1 hT hT1 hl hl1 hb hTb ζ m
  have push : ∀ (Φ : V →L[ℝ] ShellData) (u : ℝ), 0 ≤ u → u ≤ 1 →
      Φ (∑ l, ∫ σ in (0 : ℝ)..u, extendPiece (A.weight m l) σ •
        lambdaTorus (A.field m l) (A.isTest m l) b (stepScale T lam m) (u - σ) (extendPiece (ζ m) σ)) =
      ∑ l, ∫ σ in (0 : ℝ)..u, extendPiece (A.weight m l) σ •
        Φ (lambdaTorus (A.field m l) (A.isTest m l) b (stepScale T lam m) (u - σ)
          (extendPiece (ζ m) σ)) := by
    intro Φ u hu hu1
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm Φ (lambda_integrable hB A hsh m l (ζ m) hu hu1)]
    simp only [map_smul]
  have hyU : ∀ (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1 - lam),
      pieceEnd (1 - lam) (torusLambda A T lam ζ m) = torusLambda A T lam ζ m ⟨u, hu, hu1⟩ →
      pieceEnd (1 - lam) (torusLambda A T lam ζ m) = ∑ l, ∫ σ in (0 : ℝ)..u, extendPiece (A.weight m l) σ •
        lambdaTorus (A.field m l) (A.isTest m l) b (stepScale T lam m) (u - σ) (extendPiece (ζ m) σ) :=
    fun u hu hu1 h => h.trans (hy ⟨u, hu, hu1⟩)
  have hyL := hyU (1 - lam) hL0.le le_rfl (pieceEnd_eq hL0.le _)
  have e1 : ∀ i : ℕ, shiftChain (torusStep hK T lam θ hT hT1 hl hl1) m (m + (i + 1))
      (torusLambda A T lam ζ m) s =
      ((lam ^ (1 / 4 : ℝ) / θ) ^ (i + 1) •
        heat (stepScale T lam m * (lam ^ (i + 1) * (s : ℝ) + lam - lam ^ (i + 1))))
        (pieceEnd (1 - lam) (torusLambda A T lam ζ m)) :=
    fun i => hCh hK T lam θ hT hT1 hl hl1 hlt (torusLambda A T lam ζ m) m i s
  rw [Finset.smul_sum]
  unfold torusEntry
  rcases j with _ | i
  · refine (congrArg (restrictTorus (stepScale T lam m) b)
      ((congrArg (fun f : Piece V (1 - lam) →L[ℝ] Piece V (1 - lam) => f (torusLambda A T lam ζ m) s)
        (shiftChain_self (torusStep hK T lam θ hT hT1 hl hl1) m)).trans (hy s))).trans ?_
    refine (push _ s s.2.1 (s.2.2.trans hL1)).trans ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pow_zero (θ⁻¹), one_smul, ite_eq_left rfl]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    simp only []
    have e : (1 : ℝ) - σ - 1 * (1 - (s : ℝ)) = s - σ := by ring
    simp only [pow_zero lam, one_rpow, one_smul]
    simp only [e]
    rfl
  · have ht : 0 ≤ lam ^ (i + 1) * (s : ℝ) + lam - lam ^ (i + 1) := by
      have h1 : lam ^ (i + 1) ≤ lam := pow_le_of_le_one hl.le hl1 (Nat.succ_ne_zero i)
      have h2 : 0 ≤ lam ^ (i + 1) * (s : ℝ) := mul_nonneg (pow_nonneg hl.le _) s.2.1
      linarith
    refine (congrArg (restrictTorus (stepScale T lam (m + (i + 1))) b) ((e1 i).trans
      (congrArg (⇑((lam ^ (1 / 4 : ℝ) / θ) ^ (i + 1) •
        heat (stepScale T lam m * (lam ^ (i + 1) * (s : ℝ) + lam - lam ^ (i + 1))))) hyL))).trans ?_
    refine (push ((restrictTorus (stepScale T lam (m + (i + 1))) b).comp ((lam ^ (1 / 4 : ℝ) / θ) ^ (i + 1) •
      heat (stepScale T lam m * (lam ^ (i + 1) * (s : ℝ) + lam - lam ^ (i + 1))))) (1 - lam) hL0.le hL1).trans ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ite_eq_right (Nat.succ_ne_zero i), ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 - lam)] with σ hne hmem
    rw [uIoc_of_le hL0.le] at hmem
    have hτ : 0 < 1 - lam - σ := sub_pos.2 (lt_of_le_of_ne hmem.2 hne)
    have e2 : lam ^ (i + 1) * (s : ℝ) + lam - lam ^ (i + 1) + (1 - lam - σ) =
        1 - σ - lam ^ (i + 1) * (1 - s) := by ring
    exact entry_pointwise _ _ _ hsh.1 ht hτ e2 (rpow_div_pow_eq_inv_pow_mul hl.le (i + 1)) _

end Breakdown.Periodic
