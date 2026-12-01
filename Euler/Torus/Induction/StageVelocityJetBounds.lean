/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveStageVelocityJetBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Induction.StageConstruction

/-!
# Derivatives of a stage from its frequency support: Bernstein bounds and the first half of (7.6)

A stage `U_n` of the induction has frequencies at most `2 λ_n^5` and size at most `λ_n`, so
Bernstein's inequality bounds all its space derivatives, with the same constants for all stages.
`TorusEuler.InductiveEulerStage.exists_velocity_jet_bounds` gives constants `R m ≥ 0` such that
every stage with `λ_n ≥ 1` satisfies `|∇^k U_n| ≤ R m (λ_n^9)^k` for `1 ≤ k ≤ m` on its whole slab.
`TorusEuler.InductiveEulerStage.exists_velocity_gradient_bound` gives `N ≥ 1` such that
`|∇U_n| ≤ λ_n^9` when `λ_n ≥ N`. `Euler.Torus.Hierarchy.StageCoefficientCaps`,
`Euler.Torus.Induction.StageMeanBounds` and `Euler.Torus.Induction.LaterWaveSelection` use these
bounds.

## Motivation

A stage `U_n` of Theorem 7.1 of the paper is the parent of the next step, and Section 5 asks a
parent for one number `D` with `‖∇U‖ ≤ D`, as in (5.1), and with all its derivatives bounded by
powers of `D`. Section 7.1 gets this from (T1) and (T2): the stage has frequencies at most
`2 λ_n⁵` and size at most `λ_n`, so the Bernstein inequality (B.1) of Lemma B.1 bounds its
derivatives, and `D = λ_n⁹` serves. Which constants do these bounds have, and are they the same
for all stages? This module states them in the three forms that the steps use.

## The idea

A field on the torus with Fourier coefficients only at frequencies of size at most `4Λ` and with
supremum at most `A` has derivative of order `k` at most `K_k A Λᵏ`, with constants `K_k` that
depend on a fixed cutoff function only. For a stage take `Λ = λ_n⁵` and `A = λ_n`. This gives
`|∇ᵏU_n| ≤ K_k λ_n^(5k+1)` on the whole slab. For `k ≥ 1` the exponent `5k + 1` is at most `9k`,
so the derivatives through the order `m` are at most `R_m (λ_n⁹)ᵏ`, where `R_m` is the sum of
the `K_k` for `k ≤ m`. For the gradient, `K₁ λ_n⁶ ≤ λ_n⁷ ≤ λ_n⁹` as soon as `λ_n ≥ max 1 K₁`.
These are the spatial Bernstein bounds for the derivatives of a stage of the induction.

## Main results

* **family** `TorusEuler.InductiveEulerStage.exists_velocity_bernstein_bounds`: there are
  constants `K_k ≥ 0` such that every stage `U_n` of every schedule with `λ_n ≥ 1` satisfies
  `|∇ᵏU_n(t, x)| ≤ K_k λ_n^(5k+1)` for every `k`, every time of its slab and every point.
* **family** `TorusEuler.InductiveEulerStage.exists_velocity_jet_bounds`: there are constants
  `R_m ≥ 0` such that every such stage satisfies `|∇ᵏU_n(t, x)| ≤ R_m (λ_n⁹)ᵏ` for
  `1 ≤ k ≤ m`.
* **family** `TorusEuler.InductiveEulerStage.exists_velocity_gradient_bound`: there is `N ≥ 1`
  such that every stage with `λ_n ≥ N` satisfies `|∇U_n(t, x)| ≤ λ_n⁹` on its slab. This is the
  first bound of (7.6).

## Relations

The module applies `TorusEuler.exists_bandBernsteinJetBounds`
(`Euler.Torus.Flow.ParentResidualEstimates`) to the fields `velocity_band` and `velocity_bound`
of `TorusEuler.InductiveEulerStage`. The second theorem is a corollary of the first, and the
third of the first at `k = 1`.

The bounds of the second theorem are the hypothesis on the derivatives of the parent in the
coefficient bounds of Proposition 5.1 (`TorusEuler.exists_parent_coefficientJetBounds`). They are
used by `TorusEuler.InductiveEulerStage.exists_stageCoefficientCaps`
(`Euler.Torus.Hierarchy.StageCoefficientCaps`), by
`TorusEuler.InductiveEulerStage.exists_onSlab_meanSeminormBound` and
`TorusEuler.InductiveEulerStage.exists_stagePressureGeometryCaps` of this folder, by the
selection of a later wave (`Euler.Torus.Induction.LaterWaveSelection`, which also uses the third
theorem), and by modules of the folders `Launch/` and `Terminal/`. The first theorem is used by
`TorusEuler.InductiveEulerStage.exists_velocity_bernstein_bounds_through_depth`
(`Euler.Torus.Hierarchy.PhysicalVelocityBounds`).

## What stays open

The constants `K_k` and `R_m` and the threshold `N` are not computed. The second bound of (7.6),
for the time derivative of the gradient, is not here: it needs the equation for `∂ₜU_n` and is
proved in `Euler.Torus.Induction.ParentVelocityEstimates`. The bounds are for the stage on its
own slab; nothing is said about times outside it.
-/

@[expose] public section

open Set

namespace TorusEuler.InductiveEulerStage

/-- The velocity band and amplitude bound give the spatial derivative scale
of the actual stage, uniformly on the closed slab: there are constants `K k ≥ 0` such that for
every stage `s` of index `n` of every schedule with `λ = P.frequency n ≥ 1`, every `k`, every
time `t` of its slab and every point `x`, the derivative of order `k` of the velocity satisfies
`‖Dᵏ(s.velocity t)(x)‖ ≤ K k * λ ^ (5 * k + 1)`. This turns (T1) and (T2) of Theorem 7.1 into
bounds for all derivatives, with constants that do not depend on the stage. The proof applies the
Bernstein bound `TorusEuler.exists_bandBernsteinJetBounds` with the frequency scale `λ⁵` and the
size `λ`: each derivative costs `λ⁵`. -/
theorem exists_velocity_bernstein_bounds :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {activation : ℝ}
        (s : InductiveEulerStage P n activation), 1 ≤ P.frequency n →
        ∀ k : ℕ, ∀ t ∈ Icc 0 (P.slab n activation), ∀ x : Vec3,
          ‖iteratedFDeriv ℝ k (s.velocity t) x‖ ≤ K k * (P.frequency n) ^ (5 * k + 1) := by
  obtain ⟨K, hK, hBernstein⟩ := exists_bandBernsteinJetBounds
  refine ⟨K, hK, ?_⟩
  intro P n activation s hfreq k t ht x
  let freq := P.frequency n
  have hpos : 0 < freq := zero_lt_one.trans_le hfreq
  have hband : RealTorusFourierBand (4 * freq ^ 5) (s.torusVelocity t) :=
    fun j hj => s.velocity_band t ht j <|
      (show 2 * freq ^ 5 ≤ 4 * freq ^ 5 from
        mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hpos.le _)).trans_lt hj
  calc
    ‖iteratedFDeriv ℝ k (s.velocity t) x‖ ≤ K k * freq * (freq ^ 5) ^ k :=
      (hBernstein (s.torusVelocity t) (D := freq ^ 5) (A := freq)
        (pow_pos hpos _) hpos.le (s.velocity_bound t ht) hband).2 k x
    _ = K k * freq ^ (5 * k + 1) := by rw [pow_add, pow_one, pow_mul]; ring

/-- At the coframe scale D = frequency^9, the actual parent velocity satisfies
the uniform derivative hypotheses of the coefficient estimates: there are constants `R m ≥ 0`
such that for every stage `s` of index `n` of every schedule with `λ = P.frequency n ≥ 1`, all
`1 ≤ k ≤ m`, every time `t` of its slab and every point `x`,
`‖Dᵏ(s.velocity t)(x)‖ ≤ R m * (λ ^ 9) ^ k`. This is the form in which Proposition 5.1 and the
estimates for the mean and the pressure take the frequency support of a parent, with `D = λ⁹`.
The proof uses `exists_velocity_bernstein_bounds`, the inequality `5 * k + 1 ≤ 9 * k` for
`k ≥ 1`, and `R m` equal to the sum of the Bernstein constants through the order `m`. -/
theorem exists_velocity_jet_bounds :
    ∃ R : ℕ → ℝ, (∀ m, 0 ≤ R m) ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {activation : ℝ}
        (s : InductiveEulerStage P n activation), 1 ≤ P.frequency n →
        ∀ m k : ℕ, 1 ≤ k → k ≤ m → ∀ t ∈ Icc 0 (P.slab n activation), ∀ x : Vec3,
          ‖iteratedFDeriv ℝ k (s.velocity t) x‖ ≤ R m * ((P.frequency n) ^ 9) ^ k := by
  obtain ⟨K, hK, hBernstein⟩ := exists_velocity_bernstein_bounds
  let R (m : ℕ) := ∑ i ∈ Finset.range (m + 1), K i
  refine ⟨R, fun m => Finset.sum_nonneg fun i _ => hK i, ?_⟩
  intro P n activation s hfreq m k hk hkm t ht x
  have hR : K k ≤ R m :=
    Finset.single_le_sum (fun i _ => hK i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))
  have hExp : 5 * k + 1 ≤ 9 * k := by omega
  calc
    ‖iteratedFDeriv ℝ k (s.velocity t) x‖ ≤ K k * (P.frequency n) ^ (5 * k + 1) :=
      hBernstein s hfreq k t ht x
    _ ≤ R m * (P.frequency n) ^ (9 * k) :=
      mul_le_mul hR (pow_le_pow_right₀ hfreq hExp)
        (pow_nonneg (zero_le_one.trans hfreq) _) (Finset.sum_nonneg fun i _ => hK i)
    _ = R m * ((P.frequency n) ^ 9) ^ k := by rw [pow_mul]

/-- A single frequency threshold puts the first derivative below the parent
coframe scale on the entire actual stage slab: there is a number `N ≥ 1` such that for every
stage `s` of index `n` of every schedule with `λ = P.frequency n ≥ N`, every time `t` of its slab
and every point `x`, `‖∇(s.velocity t)(x)‖ ≤ λ ^ 9`. This is the first bound of (7.6) of the
paper, which makes the stage a parent with `D = λ⁹` in (5.1); the selection of a later wave uses
it. The proof takes `N = max 1 (K 1)` for the Bernstein constant of the order one, so that
`K 1 * λ ^ 6 ≤ λ ^ 7 ≤ λ ^ 9`. -/
theorem exists_velocity_gradient_bound :
    ∃ N : ℝ, 1 ≤ N ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {activation : ℝ}
        (s : InductiveEulerStage P n activation), N ≤ P.frequency n →
        ∀ t ∈ Icc 0 (P.slab n activation), ∀ x : Vec3,
          ‖fderiv ℝ (s.velocity t) x‖ ≤ (P.frequency n) ^ 9 := by
  obtain ⟨K, _, hK⟩ := exists_velocity_bernstein_bounds
  refine ⟨max 1 (K 1), le_max_left _ _, ?_⟩
  intro P n activation s hf t ht x
  let freq := P.frequency n
  have hFreq : 1 ≤ freq := (le_max_left (1 : ℝ) (K 1)).trans hf
  have hK₁ : K 1 ≤ freq := (le_max_right (1 : ℝ) (K 1)).trans hf
  have hGrad : ‖fderiv ℝ (s.velocity t) x‖ ≤ K 1 * freq ^ 6 := by
    simpa only [norm_iteratedFDeriv_one, Nat.reduceMul, Nat.reduceAdd] using hK s hFreq 1 t ht x
  calc
    _ ≤ K 1 * freq ^ 6 := hGrad
    _ ≤ freq * freq ^ 6 := mul_le_mul_of_nonneg_right hK₁ (pow_nonneg (zero_le_one.trans hFreq) _)
    _ = freq ^ 7 := by ring
    _ ≤ freq ^ 9 := pow_le_pow_right₀ hFreq (by decide)

end TorusEuler.InductiveEulerStage
