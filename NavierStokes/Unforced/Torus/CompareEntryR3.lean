/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.CompareStatements
public import NavierStokes.Unforced.Torus.SeqOps
public import PDE.Analysis.Complex.Definitions

/-!
# The entries of the whole-space Neumann series in shell data

On `ℝ³`, the entry from step `m` to step `m + j` of the operator
`r3Restrict ∘ (1 - r3Shift)⁻¹ ∘ r3Lambda A` is a time integral of heat operators applied to the
advection term. `Breakdown.Periodic.r3EntryFormula` proves this closed form, `R3EntryFormula`, from
`R3ChainFormula`, `R3LambdaFormula`, `HeatDivFreeShift`, `HeatDivFreeContinuous` and
`R3LambdaBound`. The integral runs over `[0, s]` for `j = 0` and over the whole step for `j ≥ 1`,
with a factor `θ^(-j)` and a dilation by `λʲ`. `NavierStokes.Unforced.Torus.CompareFinal` passes the
formula to `Breakdown.Periodic.windowBound`.

## Motivation

The operator `r3Restrict ∘ (1 - r3Shift)⁻¹ ∘ r3Lambda A` of the whole-space linearized problem
is a lower triangular matrix on sequences of shell data. What is its entry from step `m` to
step `m + j`? This module writes it as a time integral of heat operators applied to the
advection term, the proposition `Breakdown.Periodic.R3EntryFormula`. It serves the comparison
step of the torus chain (question `unforced`).

## The idea

The entry `r3Entry` is the source produced on step `m` by the shell data `ζ_m`, carried
through `j` shift steps and restricted to the ball of radius `b`. On step `m` the source at
the time `s` is `∑ₗ ∫₀ˢ wₗ(σ) lambdaR3 φₗ b (s - σ) ζ_m(σ) dσ`, with
`lambdaR3 φ b τ ζ = -heatDivFree τ (advectShell φ b ζ)`. For `j ≥ 1` the closed form of the
shift chain applies a dilation by `λʲ` and a heat operator to the end value of the source. The
heat operator moves inside the integral and adds to the time of `heatDivFree`
(`HeatDivFreeShift`). The entry is `θ^(-j)` times the sum over `l` of the integrals of
`wₗ(σ) restrictR3 b (dilX(λʲ)(-heatDivFree(1 - σ - λʲ(1 - s))(advectShell φₗ b ζ_m(σ))))`,
over `[0, s]` for `j = 0` and over the whole step for `j ≥ 1`.

## Main results

* **all** `Breakdown.Periodic.r3EntryFormula`: for every framework `F` on `Freq.X` with
  `F.K = Freq.bilinX`, `F.G = Freq.heatX`, `F.D = Freq.dilX`, for `P > 0`, `k > 0` with step
  length at most `1/2`, `θ > 0`, `b > 0`, every approximant `A`, shell sequence `ζ`, indices
  `m`, `j` and time `s`, the entry `r3Entry F P k θ b A ζ m (m + j) s` is given by the formula
  above. Hypotheses: `R3ChainFormula`, `R3LambdaFormula`, `HeatDivFreeShift`,
  `HeatDivFreeContinuous`, `R3LambdaBound`.
* **all** `Breakdown.Periodic.CompareEntryR3.Internal.succ_entry`: the case `j = i + 1`, for a
  piece whose end value is the source integral over the whole step.
* **all** `Breakdown.Periodic.CompareEntryR3.Internal.lambdaR3_opNorm_le`: from
  `R3LambdaBound`, `‖lambdaR3 φ b τ‖ ≤ C ‖embedX φ‖ τ^(-3/4)` for all `τ > 0`.
* **all** `Breakdown.Periodic.CompareEntryR3.Internal.lambdaR3_continuousOn`,
  `Breakdown.Periodic.CompareEntryR3.Internal.integrand_intervalIntegrable`: continuity of
  `τ ↦ lambdaR3 φ b τ ζ` on `(0, ∞)`, and integrability of the integrand on `[0, u]` for
  `0 ≤ u ≤ 1`.
* **all** `Breakdown.Periodic.CompareEntryR3.Internal.map_lambda_sum`: a bounded linear map
  commutes with the sum over the terms and the time integral of the source.
* and 3 further lemmas.

## Relations

`Breakdown.Periodic.r3Entry` and the propositions are defined in
`NavierStokes.Unforced.Torus.CompareStatements`. The hypotheses are proved by
`Breakdown.Periodic.r3ChainFormula`, `Breakdown.Periodic.r3LambdaFormula`,
`Breakdown.Periodic.heatDivFreeShift` and `Breakdown.Periodic.heatDivFreeContinuous`; the
integrability lemma of `NavierStokes.Unforced.Torus.SeqOps` is used.
`NavierStokes.Unforced.Torus.CompareFinal` passes the formula to
`Breakdown.Periodic.windowBound`.

## What stays open

Nothing inside the module: an identity for every approximant, from propositions proved in
other modules.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Periodic

namespace CompareEntryR3.Internal

theorem lambdaR3_apply (φ : Space → Space) (hφ : IsTestField φ) (b τ : ℝ) (ζ : ShellData) :
    lambdaR3 φ hφ b τ ζ = -(Freq.heatDivFree τ (advectShell φ hφ b ζ)) := by
  simp only [lambdaR3, neg_apply, ContinuousLinearMap.comp_apply]

/-- If `R3LambdaBound` holds, there is `C ≥ 0` with `‖lambdaR3 φ b τ‖ ≤ C ‖embedX φ‖ τ^(-3/4)` for
every test field `φ`, every `b` and all `τ > 0`. The norm on the left is the operator norm. -/
theorem lambdaR3_opNorm_le (hB : R3LambdaBound) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (φ : Space → Space) (hφ : IsTestField φ) (b τ : ℝ), 0 < τ →
      ‖lambdaR3 φ hφ b τ‖ ≤ C * ‖Freq.embedX φ‖ * τ ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := hB
  refine ⟨C, hC, fun φ hφ b τ hτ => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hC (norm_nonneg _)) (Real.rpow_nonneg hτ.le _)) fun ζ => ?_
  calc ‖lambdaR3 φ hφ b τ ζ‖ ≤ C * τ ^ (-(3 / 4 : ℝ)) * ‖Freq.embedX φ‖ * ‖ζ‖ := h φ hφ b τ hτ ζ
    _ = C * ‖Freq.embedX φ‖ * τ ^ (-(3 / 4 : ℝ)) * ‖ζ‖ := by ring

theorem lambdaR3_continuousOn (hC : HeatDivFreeContinuous) (φ : Space → Space) (hφ : IsTestField φ)
    (b : ℝ) (ζ : ShellData) : ContinuousOn (fun τ => lambdaR3 φ hφ b τ ζ) (Ioi 0) := by
  simp only [lambdaR3_apply]
  exact (hC _).neg

theorem integrand_intervalIntegrable (hC : HeatDivFreeContinuous) (hB : R3LambdaBound) {L : ℝ}
    (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ) (w : C(Icc (0 : ℝ) L, ℝ))
    (ζ : Piece ShellData L) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    IntervalIntegrable (fun σ => extendPiece w σ • lambdaR3 φ hφ b (u - σ) (extendPiece ζ σ))
      volume 0 u := by
  obtain ⟨C, hC0, hCb⟩ := lambdaR3_opNorm_le hB
  have h := SeqOps.Internal.convKernel_integrable (fun τ => lambdaR3 φ hφ b τ) w
    (C := C * ‖Freq.embedX φ‖) (mul_nonneg hC0 (norm_nonneg _))
    (fun τ hτ _ => hCb φ hφ b τ hτ) (lambdaR3_continuousOn hC φ hφ b) ζ u hu hu1
  have h2 := (h.comp_sub_left u).symm
  simp only [sub_self, sub_zero] at h2
  simp only [SeqOps.Internal.convKernel, sub_sub_cancel] at h2
  exact h2

/-- If `HeatDivFreeContinuous` and `R3LambdaBound` hold, a bounded linear map `M` on `Freq.X`
commutes with the sum over `l` and the time integral of the source. That is, `M (∑ₗ ∫₀ᵘ wₗ(σ) • Λₗ(u
- σ) ζ_m(σ) dσ) = ∑ₗ ∫₀ᵘ wₗ(σ) • M (Λₗ(u - σ) ζ_m(σ)) dσ` for `0 ≤ u ≤ 1`. Here `wₗ = A.weight m l`,
`Λₗ(τ)` is `lambdaR3` of the field `A.field m l` at the radius `b` and the time `τ`, and `ζ_m` is
the shell data of the step `m`. -/
theorem map_lambda_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hC : HeatDivFreeContinuous) (hB : R3LambdaBound) {L b : ℝ} (A : Approximant L b)
    (ζ : ShellSeq L) (m : ℕ) (M : Freq.X →L[ℝ] E) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    M (∑ l, ∫ σ in (0 : ℝ)..u, extendPiece (A.weight m l) σ •
        lambdaR3 (A.field m l) (A.isTest m l) b (u - σ) (extendPiece (ζ m) σ)) =
      ∑ l, ∫ σ in (0 : ℝ)..u, extendPiece (A.weight m l) σ •
        M (lambdaR3 (A.field m l) (A.isTest m l) b (u - σ) (extendPiece (ζ m) σ)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm M
    (integrand_intervalIntegrable hC hB _ _ b _ _ hu hu1)]
  simp only [map_smul]

set_option maxHeartbeats 400000 in
/-- `R3ChainFormula`, `HeatDivFreeShift`, `HeatDivFreeContinuous` and `R3LambdaBound` imply a
formula for `restrictR3 b` of a shift chain over `i + 1` steps. If the piece `y` ends at the source
integral `∑ₗ ∫₀ᴸ wₗ(σ) • lambdaR3 φₗ b (L - σ) ζ_m(σ) dσ`, the chain from `m` to `m + i + 1`
restricts at `s` to `θ^(-(i+1)) ∑ₗ ∫₀ᴸ wₗ(σ) • restrictR3 b (dilX (λ^(i+1)) (-heatDivFree (1 - σ -
λ^(i+1) (1 - s)) (advectShell φₗ b ζ_m(σ)))) dσ`. Here `L = MildFramework.stepLength P k` is in
`(0, 1]`, `λ = e^(-P/k)`, `wₗ = A.weight m l`, `φₗ = A.field m l`, `F.G = Freq.heatX` and
`F.D = Freq.dilX`. -/
theorem succ_entry (hCh : R3ChainFormula) (hS : HeatDivFreeShift) (hC : HeatDivFreeContinuous)
    (hB : R3LambdaBound) (F : MildFramework Freq.X) (hG : F.G = Freq.heatX) (hD : F.D = Freq.dilX)
    (P : ℝ) (k : ℕ) (θ b : ℝ) (A : Approximant (MildFramework.stepLength P k) b) (hP : 0 < P)
    (hk : 0 < k) (hL0 : 0 < MildFramework.stepLength P k) (hL1 : MildFramework.stepLength P k ≤ 1)
    (ζ : ShellSeq (MildFramework.stepLength P k)) (m i : ℕ)
    (s : Icc (0 : ℝ) (MildFramework.stepLength P k)) (y : Piece Freq.X (MildFramework.stepLength P k))
    (hy : y ⟨MildFramework.stepLength P k, hL0.le, le_rfl⟩ =
        ∑ l, ∫ σ in (0 : ℝ)..MildFramework.stepLength P k, extendPiece (A.weight m l) σ •
          lambdaR3 (A.field m l) (A.isTest m l) b (MildFramework.stepLength P k - σ)
            (extendPiece (ζ m) σ)) :
    restrictR3 b (shiftChain (r3Step F P k θ) m (m + i + 1) y s) = (θ⁻¹) ^ (i + 1) • ∑ l,
        ∫ σ in (0 : ℝ)..MildFramework.stepLength P k,
          extendPiece (A.weight m l) σ • restrictR3 b (Freq.dilX (Real.exp (-(P / k)) ^ (i + 1))
            (-(Freq.heatDivFree (1 - σ - Real.exp (-(P / k)) ^ (i + 1) * (1 - s))
              (advectShell (A.field m l) (A.isTest m l) b (extendPiece (ζ m) σ))))) := by
  have hlam0 : 0 < Real.exp (-(P / k)) := Real.exp_pos _
  have hlam1 : Real.exp (-(P / k)) ≤ 1 := by
    have : 0 < MildFramework.stepLength P k := hL0
    simp only [MildFramework.stepLength] at this
    linarith
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have ht0 : 0 ≤ Real.exp (-(P / k)) ^ (i + 1) * s + Real.exp (-(P / k)) -
      Real.exp (-(P / k)) ^ (i + 1) := by
    have h1 : Real.exp (-(P / k)) ^ (i + 1) ≤ Real.exp (-(P / k)) :=
      pow_le_of_le_one hlam0.le hlam1 (Nat.succ_ne_zero i)
    have h2 : 0 ≤ Real.exp (-(P / k)) ^ (i + 1) * s := mul_nonneg (pow_nonneg hlam0.le _) hs0
    linarith
  have heq : ∀ σ : ℝ, Real.exp (-(P / k)) ^ (i + 1) * s + Real.exp (-(P / k)) -
      Real.exp (-(P / k)) ^ (i + 1) + (MildFramework.stepLength P k - σ) =
        1 - σ - Real.exp (-(P / k)) ^ (i + 1) * (1 - s) := by
    intro σ
    simp only [MildFramework.stepLength]
    ring
  rw [hCh F hG hD P k θ hP hk y m i s, (restrictR3 b).map_smul, pieceEnd_eq hL0.le, hy]
  refine congrArg (fun v => (θ⁻¹) ^ (i + 1) • v) ?_
  rw [show ∀ x, restrictR3 b (Freq.dilX (Real.exp (-(P / k)) ^ (i + 1))
      (Freq.heatX (Real.exp (-(P / k)) ^ (i + 1) * s + Real.exp (-(P / k)) -
        Real.exp (-(P / k)) ^ (i + 1)) x)) =
      ((restrictR3 b).comp ((Freq.dilX (Real.exp (-(P / k)) ^ (i + 1))).comp
        (Freq.heatX (Real.exp (-(P / k)) ^ (i + 1) * s + Real.exp (-(P / k)) -
          Real.exp (-(P / k)) ^ (i + 1))))) x from fun _ => rfl,
    map_lambda_sum hC hB A ζ m _ hL0.le hL1]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hne : ∀ᵐ σ ∂(volume : Measure ℝ), σ ≠ MildFramework.stepLength P k := by
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton, measure_singleton]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hne] with σ hσL hσ
  rw [Set.uIoc_of_le hL0.le] at hσ
  have hσ2 : σ < MildFramework.stepLength P k := lt_of_le_of_ne hσ.2 hσL
  have e1 : Freq.heatX (Real.exp (-(P / k)) ^ (i + 1) * s + Real.exp (-(P / k)) -
      Real.exp (-(P / k)) ^ (i + 1)) (lambdaR3 (A.field m l) (A.isTest m l) b
        (MildFramework.stepLength P k - σ) (extendPiece (ζ m) σ)) =
      -(Freq.heatDivFree (1 - σ - Real.exp (-(P / k)) ^ (i + 1) * (1 - s))
        (advectShell (A.field m l) (A.isTest m l) b (extendPiece (ζ m) σ))) := by
    rw [lambdaR3_apply, ContinuousLinearMap.map_neg, hS _ _ ht0 (sub_pos.2 hσ2), heq]
  exact congrArg (fun v => extendPiece (A.weight m l) σ • restrictR3 b
    (Freq.dilX (Real.exp (-(P / k)) ^ (i + 1)) v)) e1

end CompareEntryR3.Internal

set_option maxHeartbeats 400000 in
open CompareEntryR3.Internal in
/-- If `R3ChainFormula`, `R3LambdaFormula`, `HeatDivFreeShift`, `HeatDivFreeContinuous` and
`R3LambdaBound` hold, then `R3EntryFormula` holds. It writes `r3Entry F P k θ b A ζ m (m + j) s` as
`θ^(-j) ∑ₗ ∫ wₗ(σ) • restrictR3 b (dilX (λ^j) (-heatDivFree (1 - σ - λ^j (1 - s)) (advectShell φₗ b
ζ_m(σ)))) dσ`, over `[0, s]` for `j = 0` and over the whole step for `j ≥ 1`. Here `λ = e^(-P/k)`,
`wₗ = A.weight m l`, `φₗ = A.field m l`, `F.K = Freq.bilinX`, `F.G = Freq.heatX`, `F.D = Freq.dilX`,
and `P`, `k`, `θ`, `b` are positive with step length at most `1/2`. -/
theorem r3EntryFormula (hCh : R3ChainFormula) (hL : R3LambdaFormula) (hS : HeatDivFreeShift)
    (hC : HeatDivFreeContinuous) (hB : R3LambdaBound) : R3EntryFormula := by
  intro F _hK hG hD P k θ b A hP hk hL2 _hθ _hb ζ m j s
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hlam1 : Real.exp (-(P / k)) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (div_pos hP hk'))
  have hL0 : 0 < MildFramework.stepLength P k := by
    show 0 < 1 - Real.exp (-(P / k))
    linarith
  have hL1 : MildFramework.stepLength P k ≤ 1 := by linarith
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2.trans hL1
  rcases j with _ | i
  · have hD1 : Freq.dilX 1 = ContinuousLinearMap.id ℝ Freq.X := hD ▸ F.D_one
    rw [Nat.add_zero, r3Entry, shiftChain_self]
    simp only [pow_zero, one_smul, one_mul, ↓reduceIte]
    rw [ContinuousLinearMap.id_apply, hL _ b A hL0 hL1 ζ m s,
      map_lambda_sum hC hB A ζ m (restrictR3 b) hs0 hs1]
    refine Finset.sum_congr rfl fun l _ => intervalIntegral.integral_congr fun σ _ => ?_
    simp only [hD1, ContinuousLinearMap.id_apply, lambdaR3_apply]
    rw [show (1 : ℝ) - σ - (1 - s) = s - σ by ring]
  · show restrictR3 b (shiftChain (r3Step F P k θ) m (m + i + 1) (r3Lambda A ζ m) s) = _
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    exact succ_entry hCh hS hC hB F hG hD P k θ b A hP hk hL0 hL1 ζ m i s _ (hL _ b A hL0 hL1 ζ m _)

end Breakdown.Periodic
