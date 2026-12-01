/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsSmooth
public import NavierStokes.Unforced.Torus.Basic
public import NavierStokes.Unforced.Torus.FreqTrSeries
public import PDE.Analysis.Complex.Definitions

/-!
# The forced mild equation on the torus: the source term and its statements

The approximate solution solves the Navier–Stokes equations with a residual on the right side, so we
need the mild form of a forced equation. The central definition is `Breakdown.Periodic.forceV`: for
`τ > 0`, `forceV τ F` is the element of `V` with the coefficients
`heatFactor τ k • divFree k (freqTrCoef F k)`, the heat flow for the time `τ` of the divergence-free
part of `F`. `Breakdown.Periodic.IsForcedMildOnIcc` adds the integral of `forceV (t - s) (F s)` to
the Duhamel formula. `NavierStokes.Unforced.Torus.ApproxResidual` uses both, and
`NavierStokes.Unforced.Torus.ShellDefs` builds `sourceOp` from `forceV`.

## Motivation

The approximate solution on the torus solves the Navier–Stokes equations with a residual on
the right side. To measure the residual in the mild equation one needs the mild form of a
forced equation. This module defines the source term in `V` and states two facts about it
(question `unforced`), for the residual estimate of the chain `torus`.

## The idea

For a field `F` on the cell and a time `τ > 0`, the source term `forceV τ F` is the heat flow
for the time `τ` applied to the divergence-free part of `F`: its `k`-th coefficient is the
projection of the coefficient of `F` onto vectors orthogonal to `k`, times the heat factor.
The sequence is in `ℓ²` because the heat factor is square summable against the weight, and it
has the symmetry and the divergence condition of `V`. A forced mild solution adds the
integral of `forceV (t - s) (F s)` to the Duhamel formula.

## Main results

* **definition** `Breakdown.Periodic.forceSeq`, `Breakdown.Periodic.forceV`: the weighted
  coefficients of the source term, and the source term as an element of `V`; both are zero
  for `τ ≤ 0`.
* **all** `Breakdown.Periodic.memℓp_forceSeq`, `Breakdown.Periodic.forceSeq_mem`: for every
  `τ` and every `F` the sequence is square summable and lies in the subspace of `V`.
* **definition** `Breakdown.Periodic.IsForcedMildOnIcc`: `u` is continuous on `[a, b]` and
  satisfies the Duhamel formula with the kernel term and the source term.
* **definition** `Breakdown.Periodic.IsForcedPeriodicSolution`: `u` and `p` are smooth on
  `[a, b] × ℝ³`, `F` is continuous, all three are periodic, `u` is divergence free, and
  `∂ₜu + (u·∇)u - Δu + ∇p = F` for `a < t < b`.
* **definition** `Breakdown.Periodic.ForcedPeriodicIsMild`: every forced periodic solution
  gives a forced mild solution `t ↦ toV (u t)`.
* **definition** `Breakdown.Periodic.ForceSmoothing`: there is `C > 0` with
  `‖forceV τ F‖ ≤ C τ^(-1/2) ‖F‖_{L²(cell)}` for `0 < τ ≤ 1` and `F` continuous and periodic.
* **general lemma** `Breakdown.Periodic.Force.Internal.sq_norm_forceSeq_le`: for `τ > 0`,
  `‖forceSeq τ F k‖² ≤ 4 ‖freqTrCoef F k‖² weight k (heatFactor τ k)²`.

And seven further lemmas on characters, conjugation and the projection.

* **general lemma** `Breakdown.Periodic.coeff_forceV`, in the last section of the file: basic facts
  that several modules use. Each has its own docstring.

## Relations

The module uses the definitions of `NavierStokes.Unforced.Torus.StatementsSmooth` and lemmas
of `NavierStokes.Unforced.Torus.Basic` and `NavierStokes.Unforced.Torus.FreqTrSeries`. The two
propositions are proved by `Breakdown.Periodic.forcedPeriodicIsMild` of
`NavierStokes.Unforced.Torus.Forced` and `Breakdown.Periodic.forceSmoothing` of
`NavierStokes.Unforced.Torus.ForceSmoothing`. `NavierStokes.Unforced.Torus.ApproxResidual`
uses them, and `NavierStokes.Unforced.Torus.ShellDefs` builds `sourceOp` from `forceV`. That
the projection `divFree k c` is orthogonal to `k` is
`Breakdown.Periodic.Internal.divPairing_divFree` of `NavierStokes.Unforced.Torus.Lattice`.

## What stays open

Nothing is assumed in the lemmas. The two propositions are only stated here.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

def forceSeq (τ : ℝ) (F : Space → Space) (k : Lattice) : Coef :=
  if 0 < τ then (Real.sqrt (weight k) * heatFactor τ k) • divFree k (freqTrCoef F k) else 0

namespace Force.Internal

theorem character_neg_mul (k : Lattice) (x : Space) : character (-k) x * character k x = 1 := by
  rw [FreqTrSeries.Internal.character_neg, Complex.conj_mul', norm_character]
  simp

theorem integrableOn_character_smul (k : Lattice) {G : Space → Coef} (hG : IntegrableOn G cell) :
    IntegrableOn (fun x => character k x • G x) cell := by
  refine Integrable.mono hG
    ((continuous_character k).aestronglyMeasurable.smul hG.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul, norm_character, one_mul]

theorem integral_apply {G : Space → Coef} (hG : IntegrableOn G cell) (i : Fin 3) :
    (∫ x in cell, G x).ofLp i = ∫ x in cell, (G x).ofLp i := by
  have h := (EuclideanSpace.proj (𝕜 := ℂ) i).integral_comp_comm hG
  change EuclideanSpace.proj (𝕜 := ℂ) i _ = _
  rw [← h]
  rfl

theorem freqTrCoef_neg_apply (F : Space → Space) (k : Lattice) (i : Fin 3) :
    (freqTrCoef F (-k)).ofLp i = starRingEnd ℂ ((freqTrCoef F k).ofLp i) := by
  by_cases hI : IntegrableOn (fun x => complexify (F x)) cell
  · unfold freqTrCoef
    rw [integral_apply (integrableOn_character_smul _ hI), integral_apply (integrableOn_character_smul _ hI),
      ← integral_conj]
    congr 1
    funext x
    simp only [PiLp.smul_apply, smul_eq_mul, map_mul, FreqTrSeries.Internal.character_neg]
    congr 1
    simp [complexify]
  · have h0 : ∀ m : Lattice, freqTrCoef F m = 0 := by
      intro m
      unfold freqTrCoef
      refine integral_undef fun h => hI ?_
      refine (integrableOn_character_smul (-m) h).congr_fun (fun x _ => ?_) measurableSet_cell
      dsimp only
      rw [smul_smul, character_neg_mul, one_smul]
    rw [h0, h0]
    simp

theorem divFree_neg_apply (k : Lattice) {c d : Coef} (hd : ∀ i, d.ofLp i = starRingEnd ℂ (c.ofLp i)) (i : Fin 3) :
    (divFree (-k) d).ofLp i = starRingEnd ℂ ((divFree k c).ofLp i) := by
  unfold divFree
  by_cases hk : k = 0
  · rw [ite_eq_left (neg_eq_zero.mpr hk), ite_eq_left hk, hd]
  · rw [ite_eq_right (fun h => hk (neg_eq_zero.mp h)), ite_eq_right hk]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, map_sub, map_mul, map_div₀, hd, divPairing,
      latVec, Breakdown.Periodic.freq_neg, norm_neg, Complex.conj_ofReal, map_sum, Pi.neg_apply,
      Int.cast_neg, map_intCast]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring

theorem norm_forceSeq_le {τ : ℝ} (hτ : 0 < τ) (F : Space → Space) (k : Lattice) :
    ‖forceSeq τ F k‖ ≤ Real.sqrt (weight k) * heatFactor τ k * (2 * ‖freqTrCoef F k‖) := by
  unfold forceSeq
  rw [ite_eq_left hτ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Internal.heatFactor_nonneg _ _))]
  exact mul_le_mul_of_nonneg_left (Breakdown.Periodic.Internal.norm_divFree_le _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (Internal.heatFactor_nonneg _ _))

/-- For `τ > 0`, `‖forceSeq τ F k‖² ≤ 4 ‖freqTrCoef F k‖² weight k (heatFactor τ k)²`. -/
theorem sq_norm_forceSeq_le {τ : ℝ} (hτ : 0 < τ) (F : Space → Space) (k : Lattice) :
    ‖forceSeq τ F k‖ ^ 2 ≤ 4 * ‖freqTrCoef F k‖ ^ 2 * (weight k * heatFactor τ k ^ 2) := by
  have h := norm_forceSeq_le hτ F k
  have h0 : 0 ≤ ‖forceSeq τ F k‖ := norm_nonneg _
  calc ‖forceSeq τ F k‖ ^ 2 ≤ (Real.sqrt (weight k) * heatFactor τ k * (2 * ‖freqTrCoef F k‖)) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = 4 * ‖freqTrCoef F k‖ ^ 2 * (weight k * heatFactor τ k ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Breakdown.Periodic.Internal.weight_pos k).le]
        ring

end Force.Internal

theorem memℓp_forceSeq (τ : ℝ) (F : Space → Space) : Memℓp (forceSeq τ F) 2 := by
  by_cases hτ : 0 < τ
  · rw [memℓp_gen_iff (by norm_num)]
    set A := ∫ x in cell, ‖complexify (F x)‖
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((Breakdown.Periodic.Internal.summable_weight_heat hτ).mul_left (4 * A ^ 2))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine (Force.Internal.sq_norm_forceSeq_le hτ F k).trans ?_
    have hA : ‖freqTrCoef F k‖ ≤ A := FreqTrSeries.Internal.norm_freqTrCoef_le k
    have hw : 0 ≤ weight k * heatFactor τ k ^ 2 :=
      mul_nonneg (Breakdown.Periodic.Internal.weight_pos k).le (sq_nonneg _)
    gcongr
  · have h : forceSeq τ F = 0 := funext fun k => ite_eq_right hτ
    rw [h]
    exact zero_memℓp

theorem forceSeq_mem (τ : ℝ) (F : Space → Space) :
    (⟨forceSeq τ F, memℓp_forceSeq τ F⟩ : Seq) ∈ fieldSpace := by
  change (∀ k i, (forceSeq τ F (-k)).ofLp i = starRingEnd ℂ ((forceSeq τ F k).ofLp i)) ∧
    ∀ k, divPairing k (forceSeq τ F k) = 0
  refine ⟨fun k i => ?_, fun k => ?_⟩
  · unfold forceSeq
    split_ifs with hτ
    · rw [Breakdown.Periodic.weight_neg, heatFactor_neg, PiLp.smul_apply, PiLp.smul_apply,
        Force.Internal.divFree_neg_apply k (Force.Internal.freqTrCoef_neg_apply F k)]
      simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
    · simp
  · unfold forceSeq
    split_ifs with hτ
    · rw [Breakdown.Periodic.divPairing_smul, Breakdown.Periodic.Internal.divPairing_divFree, mul_zero]
    · simp [divPairing]

def forceV (τ : ℝ) (F : Space → Space) : V := ⟨⟨forceSeq τ F, memℓp_forceSeq τ F⟩, forceSeq_mem τ F⟩

/-- The curve `u` in `V` is a mild solution on `[a, b]` of the equation on the torus with the force
`F`. That is, `u` is continuous on `[a, b]` and `u t = heat (t - a) (u a) + ∫ₐᵗ kernel (t - s) (u s)
(u s) ds + ∫ₐᵗ forceV (t - s) (F s) ds` for `t` in `[a, b]`, with both integrands integrable on
`[a, t]`. -/
def IsForcedMildOnIcc (u : ℝ → V) (F : ℝ → Space → Space) (a b : ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧
    ∀ t ∈ Icc a b, IntervalIntegrable (fun s => kernel (t - s) (u s) (u s)) volume a t ∧
      IntervalIntegrable (fun s => forceV (t - s) (F s)) volume a t ∧
      u t = heat (t - a) (u a) + (∫ s in a..t, kernel (t - s) (u s) (u s)) +
        ∫ s in a..t, forceV (t - s) (F s)

/-- `u` and `p` are smooth on `[a, b] × ℝ³`, `F` is continuous, all three are periodic, `u` is
divergence free, and `∂ₜu + (u·∇)u - Δu + ∇p = F` for `a < t < b`. -/
def IsForcedPeriodicSolution (u : ℝ → Space → Space) (p : ℝ → Space → ℝ) (F : ℝ → Space → Space)
    (a b : ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2) (Icc a b ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => p z.1 z.2) (Icc a b ×ˢ univ) ∧
    ContinuousOn (fun z : ℝ × Space => F z.1 z.2) (Icc a b ×ˢ univ) ∧
    (∀ t ∈ Icc a b, IsPeriodic (u t) ∧ IsPeriodic (p t) ∧ IsPeriodic (F t)) ∧
    (∀ t ∈ Icc a b, ∀ x, divergenceAt (u t) x = 0) ∧
    ∀ t ∈ Ioo a b, ∀ x, deriv (fun τ => u τ x) t + advectionAt (u t) x - sumSecondPartialsAt (u t) x
      + gradientAt (p t) x = F t x

/-- The proposition that every forced periodic solution gives a forced mild solution on the torus.
In symbols, `a < b` and `IsForcedPeriodicSolution u p F a b` imply
`IsForcedMildOnIcc (fun t => toV (u t)) F a b`. -/
def ForcedPeriodicIsMild : Prop :=
  ∀ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ) (F : ℝ → Space → Space) (a b : ℝ), a < b →
    IsForcedPeriodicSolution u p F a b → IsForcedMildOnIcc (fun t => toV (u t)) F a b

/-- The proposition that there is `C > 0` with
`‖forceV τ F‖ ≤ C τ^(-1/2) (∫ x in cell, ‖F x‖²)^(1/2)` for `0 < τ ≤ 1` and `F` continuous and
periodic. -/
def ForceSmoothing : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ F : Space → Space, Continuous F → IsPeriodic F →
    ‖forceV τ F‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * Real.sqrt (∫ x in cell, ‖F x‖ ^ 2)

end Breakdown.Periodic

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Periodic

open MeasureTheory Set Real in
open scoped ENNReal ContDiff in
/-- For `s > 0`, a field `F` on `ℝ³` and a lattice point `k`,
`coeff (forceV s F) k = heatFactor s k • divFree k (freqTrCoef F k)`. The entry at `k` of
the sequence of `forceV s F` carries the factor `√(weight k)`, which `coeff` removes. -/
theorem coeff_forceV {s : ℝ} (hs : 0 < s) (F : Space → Space) (k : Lattice) :
    coeff (forceV s F) k = heatFactor s k • divFree k (freqTrCoef F k) := by
  show (Real.sqrt (weight k))⁻¹ • forceSeq s F k = _
  rw [forceSeq, ite_eq_left hs, smul_smul, ← mul_assoc, inv_mul_cancel₀ (Internal.sqrt_weight_pos k).ne', one_mul]

end Breakdown.Periodic
