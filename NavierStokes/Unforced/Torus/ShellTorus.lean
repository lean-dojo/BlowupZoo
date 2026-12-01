/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.ShellTorusProduct
public import NavierStokes.Unforced.Torus.ShellTorusTransplant
public import NavierStokes.Unforced.Torus.ShellTorusPhi
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# On the torus the linearized term with a transplanted test field factors through shell data

On the torus, the bilinear term with a transplanted test field
`a = μ^(1/4) toV (transplantField μ φ)` factors through the same shell data as on `ℝ³`, with the
same bound `τ^(-3/4)`. `Breakdown.Periodic.torusFactor` proves `2 μ^(3/4) kernel (μ τ) a z =
lambdaTorus φ b μ τ (restrictTorus μ b z)` from `TransplantSmooth` and `FreqTrSeriesSpec`.
`Breakdown.Periodic.torusLambdaBound` proves `‖lambdaTorus φ b μ τ ζ‖ ≤ C τ^(-3/4) ‖embedX φ‖ ‖ζ‖`
for `μ τ ≤ 1` from `TrigHs`, `Freq.GradSixDecay` and `Freq.EmbedNorm`.
`NavierStokes.Unforced.Torus.Main` passes both to `Breakdown.Periodic.torusChainEq`, and the bound
also to `Breakdown.Periodic.operatorNormBounds`.

## Motivation

Does the bilinear term of the torus with a transplanted test field factor through the same
shell data as on `ℝ³`, with the same bound `τ^(-3/4)`? This is the torus half of the
comparison of the two linearized problems (question `unforced`). It serves the chain `torus`.

## The idea

Let `a = μ^(1/4) toV (transplantField μ φ)` for a test field `φ` with support in the ball of
radius `b`. The coefficients `advCoef a z + advCoef z a` are the Fourier coefficients of the
field `(a·∇)z + (z·∇)a`, read through the series of `z`. On the cell this field is `μ⁻¹` times
the advection term of the shell data of `z`, taken at the self-similar coordinate. Comparing
Fourier coefficients gives the factorization. For the bound, the norm of `sourceOp μ τ A` is
computed by duality against a field with an `L³` bound of size `(μ τ)^(-3/4)`; the change of
variables to the ball gives `‖sourceOp μ τ A‖ ≤ C μ^(1/4) τ^(-3/4) ‖A‖_{L^{3/2}}`. The
advection term is bounded in `L^{3/2}` by `C ‖embed φ‖ ‖ζ‖`.

## Main results

* **all** `Breakdown.Periodic.torusFactor`: the proposition `TorusFactor`: for every test field
  `φ` with support in the ball of radius `b`, every shell scale `(μ, b)`, every `τ > 0` and
  every `z` in `V`, `2 μ^(3/4) kernel (μ τ) (a, z) = lambdaTorus φ b μ τ (restrictTorus μ b z)`
  with `a` as above. Hypotheses: `TransplantSmooth` and `FreqTrSeriesSpec`.
* **all** `Breakdown.Periodic.torusLambdaBound`: the proposition `TorusLambdaBound`:
  `‖lambdaTorus φ b μ τ ζ‖ ≤ C τ^(-3/4) ‖embed φ‖ ‖ζ‖` for every shell scale, `τ > 0` and
  `μ τ ≤ 1`. Hypotheses: `TrigHs`, `Freq.GradSixDecay` and `Freq.EmbedNorm`.
* **all** `Breakdown.Periodic.ShellTorus.Internal.advCoef_transplant`: the identity of Fourier
  coefficients behind the factorization.
* **all** `Breakdown.Periodic.ShellTorus.Internal.sourceOp_threeHalves`: the bound of
  `sourceOp μ τ A` by the `L^{3/2}` norm of `A`, for `A` that vanishes outside the ball.

And one further lemma on powers of `μ`.

## Relations

The module combines `Breakdown.Periodic.ShellTorus.Internal.advCoef_product` of
`NavierStokes.Unforced.Torus.ShellTorusProduct`,
`Breakdown.Periodic.ShellTorus.Internal.productField_transplant` of
`NavierStokes.Unforced.Torus.ShellTorusTransplant` and
`Breakdown.Periodic.ShellTorus.Internal.phiField_bound` of
`NavierStokes.Unforced.Torus.ShellTorusPhi`. The propositions are defined in
`NavierStokes.Unforced.Torus.StatementsShell`. `NavierStokes.Unforced.Torus.Main` uses the two
theorems for the chain identity on the torus and for the operator norm bounds.

## What stays open

The hypotheses named above are arguments of the theorems. They are proved in
`NavierStokes.Unforced.Torus.Transplant`, `NavierStokes.Unforced.Torus.TrigHs` and the folder
`FreqTr`. Nothing else is assumed.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace ShellTorus.Internal

/-- With a transplanted test field, the advection coefficients come from the advection term of shell
data. For a test field `φ` with support in the ball of radius `b`, `IsShellScale μ b`,
`a = μ^(1/4) toV (transplantField μ φ)` and `z` in `V`, `advCoef a z k + advCoef z a k` is `μ⁻¹`
times the Fourier coefficient at `k` of `x ↦ advectShell φ b (restrictTorus μ b z) (simCoord μ x)`,
given `TransplantSmooth` and `FreqTrSeriesSpec`. The proof turns the left side into coefficients of
a product field with `Breakdown.Periodic.ShellTorus.Internal.advCoef_product` and identifies that
field on the cell with `Breakdown.Periodic.ShellTorus.Internal.productField_transplant`. -/
theorem advCoef_transplant (hT : TransplantSmooth) (hF : FreqTrSeriesSpec)
    (φ : Space → Space) (hφ : IsTestField φ) (b μ : ℝ) (hμ : IsShellScale μ b)
    (hsupp : tsupport φ ⊆ Metric.closedBall 0 b) (z : V) (k : Lattice) :
    advCoef ((μ ^ (1 / 4 : ℝ)) • toV (transplantField μ φ)) z k +
        advCoef z ((μ ^ (1 / 4 : ℝ)) • toV (transplantField μ φ)) k =
      μ⁻¹ • freqTrCoef (fun x => (advectShell φ hφ b (restrictTorus μ b z) : Space → Space)
        (simCoord μ x)) k := by
  obtain ⟨hTs, hTp, hTd, -⟩ := hT φ μ b hφ.1 hφ.2.2 hμ hsupp
  have hf : ContDiff ℝ ∞ (fun x => μ ^ (1 / 4 : ℝ) • transplantField μ φ x) := hTs.const_smul _
  have hp : IsPeriodic (fun x => μ ^ (1 / 4 : ℝ) • transplantField μ φ x) := fun i x => by
    simp only [hTp i x]
  have hd : ∀ x, divergenceAt (fun x => μ ^ (1 / 4 : ℝ) • transplantField μ φ x) x = 0 := fun x => by
    rw [divergenceAt_scale, hTd x, mul_zero]
  have ha : ∀ k, coeff ((μ ^ (1 / 4 : ℝ)) • toV (transplantField μ φ)) k =
      freqTrCoef (fun x => μ ^ (1 / 4 : ℝ) • transplantField μ φ x) k := fun k => by
    rw [Breakdown.Periodic.Internal.coeff_smul, (hF _ hTs hTp hTd).1 k, freqTrCoef_scale]
  rw [advCoef_product hF hf hp hd _ z ha k, ← freqTrCoef_scale]
  exact freqTrCoef_congr (productField_transplant hT φ hφ b μ hμ hsupp z) k

/-- If `TrigHs` holds, the source operator satisfies
`‖sourceOp μ τ A‖ ≤ C μ^(1/4) τ^(-3/4) ‖A‖_{L^(3/2)}`. The constant `C ≥ 0` works for every `μ` and
`b` with `IsShellScale μ b`, every `τ > 0` with `μ τ ≤ 1` and every `A` in `L²` that vanishes almost
everywhere outside the ball of radius `b`. The proof is a duality argument: for
`u = sourceOp μ τ A`, `‖u‖²` is the integral over the cell of `A ∘ simCoord μ` against
`phiField (μ τ) u` by `Breakdown.Periodic.ShellTorus.Internal.norm_sq_forceV`, which
`Breakdown.Periodic.ShellTorus.Internal.pairing_transplant` and
`Breakdown.Periodic.ShellTorus.Internal.phiField_bound` bound by
`μ ‖A‖_{L^(3/2)} C (μ τ)^(-3/4) ‖u‖`. -/
theorem sourceOp_threeHalves (hTS : TrigHs) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ b τ : ℝ, IsShellScale μ b → 0 < τ → μ * τ ≤ 1 → ∀ A : Freq.L2R,
      (∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b → (A : Space → Space) y = 0) →
        ‖sourceOp μ τ A‖ ≤
          C * μ ^ (1 / 4 : ℝ) * τ ^ (-(3 / 4 : ℝ)) * (eLpNorm (A : Space → Space) (3 / 2) volume).toReal := by
  obtain ⟨C, hC0, hC⟩ := phiField_bound hTS
  refine ⟨C, hC0, fun μ b τ hμ hτ hμτ A hA => ?_⟩
  have hμ0 : 0 < μ := hμ.1
  have hs : 0 < μ * τ := mul_pos hμ0 hτ
  rw [sourceOp_apply hμ0]
  obtain ⟨hmem, hbd⟩ := hC (μ * τ) hs hμτ (forceV (μ * τ) fun x => (A : Space → Space) (simCoord μ x))
  obtain ⟨hint, hpair⟩ := pairing_transplant μ b hμ A hA _ hmem
  have hsq := norm_sq_forceV hs _ hint
  set u := forceV (μ * τ) fun x => (A : Space → Space) (simCoord μ x) with hu
  set a := (eLpNorm (A : Space → Space) (3 / 2) volume).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hsp : 0 ≤ (μ * τ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hs.le _
  have key : ‖u‖ * ‖u‖ ≤ (μ * a * C * (μ * τ) ^ (-(3 / 4 : ℝ))) * ‖u‖ := by
    rw [← sq, hsq]
    refine (le_abs_self _).trans (hpair.trans ?_)
    calc μ * a * (eLpNorm (phiField (μ * τ) u) 3 (volume.restrict cell)).toReal
        ≤ μ * a * (C * (μ * τ) ^ (-(3 / 4 : ℝ)) * ‖u‖) :=
          mul_le_mul_of_nonneg_left hbd (mul_nonneg hμ0.le ha0)
      _ = (μ * a * C * (μ * τ) ^ (-(3 / 4 : ℝ))) * ‖u‖ := by ring
  have hK : ‖u‖ ≤ μ * a * C * (μ * τ) ^ (-(3 / 4 : ℝ)) := by
    rcases (norm_nonneg u).eq_or_lt with h | h
    · rw [← h]
      positivity
    · exact le_of_mul_le_mul_right key h
  have e1 : (μ * τ) ^ (-(3 / 4 : ℝ)) = μ ^ (-(3 / 4 : ℝ)) * τ ^ (-(3 / 4 : ℝ)) :=
    Real.mul_rpow hμ0.le hτ.le
  have e2 : μ * μ ^ (-(3 / 4 : ℝ)) = μ ^ (1 / 4 : ℝ) := by
    calc μ * μ ^ (-(3 / 4 : ℝ)) = μ ^ (1 : ℝ) * μ ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
      _ = μ ^ ((1 : ℝ) + -(3 / 4 : ℝ)) := (Real.rpow_add hμ0 _ _).symm
      _ = μ ^ (1 / 4 : ℝ) := by norm_num
  calc ‖u‖ ≤ μ * a * C * (μ * τ) ^ (-(3 / 4 : ℝ)) := hK
    _ = C * (μ * μ ^ (-(3 / 4 : ℝ))) * τ ^ (-(3 / 4 : ℝ)) * a := by rw [e1]; ring
    _ = C * μ ^ (1 / 4 : ℝ) * τ ^ (-(3 / 4 : ℝ)) * a := by rw [e2]

end ShellTorus.Internal

open ShellTorus.Internal

/-- On the torus, the bilinear term with a transplanted test field factors through shell data. This
is `TorusFactor`, from `TransplantSmooth` and `FreqTrSeriesSpec` (`TorusSeriesSmooth` is not used):
for a test field `φ` with support in the ball of radius `b`, `IsShellScale μ b`, `τ > 0` and `z` in
`V`, `2 μ^(3/4) kernel (μ τ) (μ^(1/4) toV (transplantField μ φ)) z = lambdaTorus φ b μ τ
(restrictTorus μ b z)`. The proof compares Fourier coefficients with
`Breakdown.Periodic.coeff_injective`: `Breakdown.Periodic.coeff_kernel` and
`Breakdown.Periodic.coeff_forceV` write out the two sides, and
`Breakdown.Periodic.ShellTorus.Internal.advCoef_transplant` matches them. -/
theorem torusFactor (_hS : TorusSeriesSmooth) (hT : TransplantSmooth) (hF : FreqTrSeriesSpec) :
    TorusFactor := by
  intro φ hφ b μ hμ hsupp τ hτ z
  have hμ0 : 0 < μ := hμ.1
  have hs : 0 < μ * τ := mul_pos hμ0 hτ
  apply coeff_injective
  intro k
  rw [lambdaTorus_apply, coeff_neg_vec, Breakdown.Periodic.Internal.coeff_smul, Breakdown.Periodic.Internal.coeff_smul, sourceOp_apply hμ0,
    coeff_forceV hs, coeff_kernel _ hs, advCoef_transplant hT hF φ hφ b μ hμ hsupp z k,
    Breakdown.Periodic.Internal.divFree_smul, smul_smul, smul_smul, ← neg_smul, smul_smul]
  congr 1
  rw [← rpow_three_quarters_mul_inv hμ0]
  ring

/-- From `TrigHs` and two properties of the realization on `ℝ³`, `lambdaTorus` is bounded by
`C τ^(-3/4) ‖embedX φ‖ ‖ζ‖`. This is `TorusLambdaBound`, for every test field `φ`,
`IsShellScale μ b`, `τ > 0` with `μ τ ≤ 1` and all shell data `ζ`, and the two properties are
`Freq.GradSixDecay` and `Freq.EmbedNorm`. The proof combines
`Breakdown.Periodic.ShellTorus.Internal.sourceOp_threeHalves`, which bounds `sourceOp μ τ A` by
`C₂ μ^(1/4) τ^(-3/4) ‖A‖_{L^(3/2)}`, with
`Breakdown.Periodic.ShellTorus.Internal.advectShell_threeHalves`, which bounds the advection term in
`L^(3/2)` by `C₁ ‖embedX φ‖ ‖ζ‖`, and the factor `μ^(-1/4)` of `lambdaTorus` cancels `μ^(1/4)`. -/
theorem torusLambdaBound (hTS : TrigHs) (hG : Freq.GradSixDecay) (hE : Freq.EmbedNorm) :
    TorusLambdaBound := by
  obtain ⟨C1, hC1, h1⟩ := advectShell_threeHalves hG hE
  obtain ⟨C2, hC2, h2⟩ := sourceOp_threeHalves hTS
  refine ⟨C2 * C1, mul_nonneg hC2 hC1, ?_⟩
  intro φ hφ b μ τ hμ hτ hμτ ζ
  have hμ0 : 0 < μ := hμ.1
  have hq : 0 < μ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hμ0 _
  have hA := h2 μ b τ hμ hτ hμτ _ (advectShell_ae_zero φ hφ b ζ)
  have hB := h1 φ hφ b ζ
  have ht : 0 ≤ τ ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hτ.le _
  rw [lambdaTorus_apply, norm_neg, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hμ0.le _)]
  calc μ ^ (-(1 / 4 : ℝ)) * ‖sourceOp μ τ (advectShell φ hφ b ζ)‖
      ≤ μ ^ (-(1 / 4 : ℝ)) * (C2 * μ ^ (1 / 4 : ℝ) * τ ^ (-(3 / 4 : ℝ)) *
          (eLpNorm (advectShell φ hφ b ζ : Space → Space) (3 / 2) volume).toReal) :=
        mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg hμ0.le _)
    _ = C2 * τ ^ (-(3 / 4 : ℝ)) *
          (eLpNorm (advectShell φ hφ b ζ : Space → Space) (3 / 2) volume).toReal := by
        rw [Real.rpow_neg hμ0.le]
        field_simp
    _ ≤ C2 * τ ^ (-(3 / 4 : ℝ)) * (C1 * ‖Freq.embedX φ‖ * ‖ζ‖) :=
        mul_le_mul_of_nonneg_left hB (mul_nonneg hC2 ht)
    _ = C2 * C1 * τ ^ (-(3 / 4 : ℝ)) * ‖Freq.embedX φ‖ * ‖ζ‖ := by ring

end Breakdown.Periodic
