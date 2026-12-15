/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.Operator
public import PDE.Analysis.Evolution.FiniteRankResponse.Separated
public import Upstream.PDEAtlas.Analysis.Evolution.FiniteRankResponse.OrderZero
import BoussinesqBlowup.Boundary.Analysis.EnergyControl

/-!
# The Duhamel bounds of Part I (5.85)-(5.90)

## Motivation

How large can the finite-rank part `Ŵ₂` be while the coefficients of the modes are bounded? This
module proves the bounds that take the coefficients out of the time integrals (step 2 of the
outline, the finite-rank split; the bounds are used in steps 4 and 5; question `bb-steps`).

## The idea

The finite-rank part is a Duhamel sum `Ŵ₂(t) = ∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds`. The scalar
coefficients `a_m` depend on the solution; the approximate space-time solutions `F̂_m` of the modes
do not. Chen and Hou bound the finite-rank part and the residual operator by separating the
scalar coefficients from the precomputed time integrals of the approximate solutions (Part I,
Section 5.8 and Remark 5.7): with `|a_m(s)| ≤ c_m E_*` on `[0, t]` (5.89),

`|Ŵ₂(t)| ≤ E_* ∑_m c_m ∫₀^∞ |F̂_m(s)| ds`, and
`|𝓡(t)| ≤ E_* ∑_m c_m (|F̂_m(0) - F̄_m| + ∫₀^∞ |(∂_t - 𝓛)F̂_m(s)| ds + |F̂_m(T_m) - F̂_m(T_m⁻)|)`

pointwise (5.90), uniformly in `t`. This module proves the first bound and that a weighted sup
norm or a weighted Hölder seminorm of a sum is at most the sum of the norms. The bound of the
residual operator itself is in `FiniteRank/LocalResidualOperator.lean`, for its local part.

The argument also works for spatial derivatives when the approximate solutions have a separated
representation `F̂_m(t, x) = ∑_k c_{m,k}(t) f_{m,k}(x)`: then the derivatives commute with the
time integral at every point where the spatial states `f_{m,k}` are smooth of that order.

## Main results

* `ofReal_abs_integral_mul_le`: the scalar step, `|∫₀ᵗ a(s) G(t - s) ds| ≤ C ∫₀^∞ |G|` when
  `|a| ≤ C` on `[0, t]` (all functions `a`, `G`).
* `FiniteRankData.ofReal_abs_duhamelSum_le`: the pointwise bound (5.90) at order zero of the
  Duhamel sum `∑_m ∫₀ᵗ b_m(s) F̂_m(t - s) ds` for any coefficient functions `b`, the finite-rank
  part `Ŵ₂` of 2D Boussinesq and of 3D Euler (all finite-rank data, all coefficients bounded on
  `[0, t]`).
* `FiniteRankData.abs_duhamelSum_lt_of_budgets`: the check of (D.18) by the budgets of the
  modes, `∑_m c_m ∫₀^∞ |F̂_{m,j}| < 100` at every point of the quadrant gives `|Ŵ₂(t, x)| < 100 E`
  there for coefficients with `|a_m| ≤ c_m E` (all finite-rank data, all tables).
* `FiniteRankData.abs_duhamelSum_lt_of_supNormOn_lt`: if the sup bound in (D.18) holds for every
  allowed coefficient family, it gives the pointwise history bound (all finite-rank data).
* `FiniteRankData.abs_duhamelSum_lt`: `|Ŵ₂(t, x)| < 100 E_*` on the quadrant, the bound (D.18)
  used in (5.124) and (6.92) (all data with the hypothesis `SpaceTimeCertificates`).
* `modeNorm_sum_le`: each of the three norms `‖· φ_j‖`, `‖· φ_{g,j}‖` and `[· ψ_j]_{g_j}` of the
  energy is subadditive (all functions).
* `FiniteRankData.SeparatedSolution.ofReal_norm_iteratedFDeriv_duhamelSum_le` and
  `FiniteRankData.SeparatedSolution.norm_iteratedFDeriv_duhamelSum_le`: (5.90) for the
  derivatives of the Duhamel sum at every point where the spatial states are smooth of that
  order, with general constants and against the derivative budgets (all separated
  representations).
* `FiniteRankData.SeparatedSolution.ofReal_abs_partialDeriv_duhamelSum_le` and
  `FiniteRankData.SeparatedSolution.abs_partialDeriv_duhamelSum_le`: the same for the first
  derivatives in the coordinate directions, against the directional budgets (all separated
  representations).

## Relations

The Duhamel sum is `FiniteRankData.duhamelSum` (`Interfaces/FiniteRank.lean`). The scalar step is
`PDE.Analysis.Evolution.enorm_responseIntegral_le` of PDEAtlas. Each statement with budgets
(`FiniteRankData.abs_duhamelSum_lt_of_budgets`, `norm_iteratedFDeriv_duhamelSum_le`,
`abs_partialDeriv_duhamelSum_le`) is a corollary of the statement with general constants `C_m`
before it, by the fields `derivative_le` and `partialDerivative_le` of `SpaceTimeBounds`.
`FiniteRankData.abs_duhamelSum_lt` uses `SpaceTimeBounds.orderZero_lt`, a test of the fixed modes.
Part I (D.18) bounds the assembled bootstrap field; its method (5.90) is uniform in the
history, as `FiniteRankData.abs_duhamelSum_lt_of_budgets` shows for a strict order-zero table.

Later modules use these bounds as follows. `FiniteRank/CoefficientBounds.lean` inserts the
coefficient bounds of the bootstrap. `Stability/SplitNonlinearBounds.lean` and
`Stability/FiniteRankStability.lean` keep `Ŵ₂` and its derivatives within the tables of the
budgets. `Stability/ModeIntegrals.lean` and `Stability/ScalarComponents.lean` use the scalar
bound `ofReal_abs_integral_mul_le`. For 3D Euler,
`EulerBlowup/Boundary/Stability/FiniteRankSpan.lean` uses
`FiniteRankData.ofReal_abs_duhamelSum_le` and the norm lemmas.

## What stays open

The coefficient bounds `|a_m(s)| ≤ C_m` are hypotheses of every statement here; under the
bootstrap assumption they are proved in `SplitHistory.IsSplit.coefficientBounds`. The time
integrals of the approximate solutions are not computed: their tables and the inequality (D.18)
are the hypothesis `SpaceTimeCertificates`, which the bundle provides (`Certificates.spaceTime`).
The reduction of the printed `‖Ŵ₂ᵢ‖_{L^∞} < 100 E_*` to finitely many checks of the budgets on
cells of a mesh is not formalized.
The derivative bounds say nothing at a point where a spatial state is not smooth of the order.

## References

Chen and Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with
smooth data I: Analysis*, arXiv:2210.07191, (5.85)-(5.90), Remark 5.7, (6.92) and (D.18).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set PDE.Analysis.Evolution
open scoped ENNReal Interval NNReal

set_option linter.missingDocs true

/-- A coefficient bounded by `C` on `[0, t]` bounds the scalar Duhamel integral
`∫₀ᵗ a(s) G(t - s) ds` by `C ∫₀^∞ |G|`. -/
theorem ofReal_abs_integral_mul_le {a G : ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t)
    (ha : ∀ s ∈ Icc 0 t, |a s| ≤ C) :
    ENNReal.ofReal |∫ s in 0..t, a s * G (t - s)| ≤
      ENNReal.ofReal C * ∫⁻ τ in Ioi 0, ENNReal.ofReal |G τ| := by
  have h := enorm_responseIntegral_le (fun τ ↦ ContinuousLinearMap.toSpanSingleton ℝ (G τ)) ht
    (a := a) (C := C) (fun s hs ↦ by simpa using ha s hs)
  simp only [responseIntegral_toSpanSingleton, smul_eq_mul] at h
  rw [← Real.norm_eq_abs, ofReal_norm]
  refine h.trans_eq ?_
  congr 1
  refine lintegral_congr fun τ ↦ ?_
  rw [← ofReal_norm, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]

/-- **Part I (5.90) for a Duhamel sum, order zero.** If `|a_m(s)| ≤ C_m` on `[0, t]`, then
`|∑_m ∫₀ᵗ a_m(s) F̂_m(t - s, x) ds| ≤ ∑_m C_m ∫₀^∞ |F̂_m(s, x)| ds` in each component. It matters
because the right side does not depend on the solution: the coefficients are separated from the
approximate solutions. Proof: the triangle inequality over the modes and
`ofReal_abs_integral_mul_le` for each mode. -/
theorem FiniteRankData.ofReal_abs_duhamelSum_le {D : FiniteRankData} {a : D.Mode → ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) {C : D.Mode → ℝ} (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m) (j : Fin 3)
    (x : ℝ^2) :
    ENNReal.ofReal |(D.duhamelSum a t).component j x| ≤
      ∑ m, ENNReal.ofReal (C m) *
        ∫⁻ τ in Ioi 0, ENNReal.ofReal |(D.solution m τ).component j x| := by
  rw [FiniteRankData.duhamelSum, PerturbationState.sum_component, Finset.sum_apply]
  refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ abs_nonneg _]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [duhamel_component]
  exact ofReal_abs_integral_mul_le (G := fun τ ↦ (D.solution m τ).component j x) ht (hC m)

/-- **The check of (D.18) by the budgets of the modes.** If nonnegative tables `B_{m,j}` bound the
time integrals `∫₀^∞ |F̂_{m,j}(t, x)| dt` on the quadrant and `∑_m c_m B_{m,j}(x) < 100` at every
point of it, then for `E > 0` and `|a_m(s)| ≤ c_m E` on `[0, t]` (5.89) every component of the
Duhamel sum `∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds` is below `100 E` on the quadrant. This is how Part I
checks (D.18), with the piecewise bounds (5.90) of `Ŵ₂`; with the budgets of
`SpaceTimeBounds.derivative_le` at order zero it gives the field
`SpaceTimeBounds.orderZero_lt` by `FiniteRankData.orderZero_lt_iff`. Proof: the order-zero bound
`FiniteRankData.ofReal_abs_duhamelSum_le` and the tables. -/
theorem FiniteRankData.abs_duhamelSum_lt_of_budgets {D : FiniteRankData} {c : D.Mode → ℝ}
    {B : D.Mode → Fin 3 → ℝ^2 → ℝ}
    (hB : ∀ m j, ∀ x ∈ quadrant,
      ∫⁻ τ in Ioi 0, ENNReal.ofReal |(D.solution m τ).component j x| ≤ ENNReal.ofReal (B m j x))
    (hB₀ : ∀ m j x, 0 ≤ B m j x) (hsum : ∀ j, ∀ x ∈ quadrant, ∑ m, c m * B m j x < 100)
    {a : D.Mode → ℝ → ℝ} {t E : ℝ} (ht : 0 ≤ t) (hE : 0 < E)
    (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ c m * E) (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    |(D.duhamelSum a t).component j x| < 100 * E := by
  have hc : ∀ m, 0 ≤ c m := fun m ↦ nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hC m 0 ⟨le_rfl, ht⟩)) hE
  have h := FiniteRankData.ofReal_abs_duhamelSum_le ht hC j x
  have hle : ∑ m, ENNReal.ofReal (c m * E) *
      ∫⁻ τ in Ioi 0, ENNReal.ofReal |(D.solution m τ).component j x| ≤
      ENNReal.ofReal (E * ∑ m, c m * B m j x) := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun m _ ↦
      mul_nonneg hE.le (mul_nonneg (hc m) (hB₀ m j x))]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [show E * (c m * B m j x) = c m * E * B m j x by ring,
      ENNReal.ofReal_mul (mul_nonneg (hc m) hE.le)]
    gcongr
    exact hB m j x hx
  have hlt : E * ∑ m, c m * B m j x < 100 * E := by
    rw [mul_comm E]
    exact mul_lt_mul_of_pos_right (hsum j x hx) hE
  have := (h.trans hle).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt)
  rwa [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at this

/-- **The sup-norm form of (D.18) gives the field.** Part I states (D.18) as
`‖Ŵ₂ᵢ‖_{L^∞} < 100 E_*` for the coefficients of the bootstrap. If for every level `E > 0`,
time `t ≥ 0` and coefficients with `|a_m(s)| ≤ c_m E` on `[0, t]` the sup norm of each component
of the Duhamel sum on the upper half-plane is below `100 E`, then these coefficients give
`|Ŵ₂(t, x)| < 100 E` at every point of the quadrant. A strict sup bound implies this pointwise
bound; even with the same constant, strict pointwise bounds need not imply a strict sup bound. -/
theorem FiniteRankData.abs_duhamelSum_lt_of_supNormOn_lt {D : FiniteRankData} {c : D.Mode → ℝ}
    (h : ∀ (a : D.Mode → ℝ → ℝ) (t E : ℝ), 0 ≤ t → 0 < E →
      (∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ c m * E) →
      ∀ j, supNormOn upperHalfPlane ((D.duhamelSum a t).component j) < ENNReal.ofReal (100 * E))
    (a : D.Mode → ℝ → ℝ) (t E : ℝ) (ht : 0 ≤ t) (hE : 0 < E)
    (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ c m * E) (j : Fin 3) (x : ℝ^2) (hx : x ∈ quadrant) :
    |(D.duhamelSum a t).component j x| < 100 * E := by
  have hle : ‖(D.duhamelSum a t).component j x‖ₑ ≤
      supNormOn upperHalfPlane ((D.duhamelSum a t).component j) :=
    le_iSup₂ (f := fun y (_ : y ∈ upperHalfPlane) ↦ ‖(D.duhamelSum a t).component j y‖ₑ) x hx.2
  have := hle.trans_lt (h a t E ht hE hC j)
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at this

/-- At a fixed component, point and time, order zero is an exact test over all bounded histories:
coefficients may follow discontinuous signs. For the actual bootstrap history it is sufficient. -/
theorem FiniteRankData.orderZero_lt_iff {P : FrozenProfile} {D : FiniteRankData}
    {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b) {t K : ℝ} (ht : 0 ≤ t)
    {c : D.Mode → ℝ} (hc : ∀ m, 0 ≤ c m) (j : Fin 3) (x : ℝ^2) :
    (∀ a : D.Mode → ℝ → ℝ, (∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ c m) →
      |(D.duhamelSum a t).component j x| < K) ↔
    ∑ m, c m * (∫ s in 0..t, |(D.solution m s).component j x|) < K := by
  simp only [FiniteRankData.duhamelSum, PerturbationState.sum_component, Finset.sum_apply,
    duhamel_component]
  exact forall_abs_sum_response_lt_iff ht hc fun m ↦
    (hs.hasDerivWithJump m j x).intervalIntegrable ht

/-- The jointly weighted strict margin of the infinite-time mode tables gives the fixed-mode
order-zero certificate without testing a coefficient history. -/
theorem FiniteRankData.orderZero_lt_of_budgets {P : FrozenProfile} {D : FiniteRankData}
    {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b) {c : D.Mode → ℝ} (hc : ∀ m, 0 ≤ c m)
    {B : D.Mode → Fin 3 → ℝ^2 → ℝ} (hB : ∀ m j, ∀ x ∈ quadrant,
      ∫⁻ τ in Ioi 0, ENNReal.ofReal |(D.solution m τ).component j x| ≤ ENNReal.ofReal (B m j x))
    (hB₀ : ∀ m j x, 0 ≤ B m j x) (hsum : ∀ j, ∀ x ∈ quadrant, ∑ m, c m * B m j x < 100)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    ∑ m, c m * (∫ s in 0..t, |(D.solution m s).component j x|) < 100 := by
  apply (D.orderZero_lt_iff hs ht hc j x).1
  intro a ha
  simpa using D.abs_duhamelSum_lt_of_budgets hB hB₀ hsum ht (by norm_num : (0 : ℝ) < 1)
    (a := a) (by simpa using ha) j hx

/-- **The bound (D.18) of the finite-rank part.** With the space-time certificates, `E > 0` and
`|a_m(s)| ≤ c_m E` on `[0, t]` (5.89), every component of the Duhamel sum
`∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds` is below `100 E` on the quadrant. It is used for the closeness to
the profile (5.124), where `W = W₁ + Ŵ₂`. Scale the fixed-mode order-zero test by `E`. -/
theorem FiniteRankData.abs_duhamelSum_lt {P : FrozenProfile} {D : FiniteRankData}
    {strainDamping : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D strainDamping b)
    {a : D.Mode → ℝ → ℝ} {t E : ℝ} (ht : 0 ≤ t) (hE : 0 < E)
    (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ b.coefficient m * E)
    (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    |(D.duhamelSum a t).component j x| < 100 * E := by
  have hc m := (abs_nonneg _).trans (hC m 0 ⟨le_rfl, ht⟩)
  have h := mul_lt_mul_of_pos_right
    (hb.orderZero_lt (fun m ↦ nonneg_of_mul_nonneg_left (hc m) hE) t ht j x hx) hE
  apply (D.orderZero_lt_iff hb.toSpaceTimeSpec ht hc j x).2 _ a hC
  simpa only [Finset.sum_mul, mul_right_comm (b.coefficient _) E] using h

/-! ### The norms of the energy on sums and time integrals -/

/-- The weighted sup norm is at most `c` exactly when `|f(x) ρ(x)| ≤ c` at every point of the
quadrant. -/
theorem weightedNorm_le_iff {f ρ : ℝ^2 → ℝ} {c : ℝ≥0∞} :
    weightedNorm f ρ ≤ c ↔ ∀ x ∈ quadrant, ‖f x * ρ x‖ₑ ≤ c := by
  simp only [weightedNorm, supNormOn, iSup_le_iff]

/-- The weighted sup norm is subadditive. -/
theorem weightedNorm_add_le (f g ρ : ℝ^2 → ℝ) :
    weightedNorm (f + g) ρ ≤ weightedNorm f ρ + weightedNorm g ρ :=
  weightedNorm_le_iff.2 fun x hx ↦ by
    rw [Pi.add_apply, add_mul]
    exact (eNorm_add_le _ _).trans
      (add_le_add (enorm_le_weightedNorm hx) (enorm_le_weightedNorm hx))

/-- The weighted sup norm of `c f` is at most `|c|` times that of `f`. -/
theorem weightedNorm_smul_le (c : ℝ) (f ρ : ℝ^2 → ℝ) :
    weightedNorm (c • f) ρ ≤ ‖c‖ₑ * weightedNorm f ρ :=
  weightedNorm_le_iff.2 fun x hx ↦ by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, eNorm_mul]
    exact mul_le_mul' le_rfl (enorm_le_weightedNorm hx)

/-- The weighted sup norm of the zero function is zero. -/
theorem weightedNorm_zero (ρ : ℝ^2 → ℝ) : weightedNorm 0 ρ = 0 :=
  le_antisymm (weightedNorm_le_iff.2 fun x _ ↦ by simp) zero_le

/-- The weighted sup norm of a Duhamel integral is at most `C` times the time integral of the
weighted sup norms, when the coefficient is bounded by `C` on `[0, t]`. -/
theorem weightedNorm_integral_mul_le {a : ℝ → ℝ} {F : ℝ → ℝ^2 → ℝ} {t C : ℝ} (ht : 0 ≤ t)
    (ha : ∀ s ∈ Icc 0 t, |a s| ≤ C) (ρ : ℝ^2 → ℝ) :
    weightedNorm (fun x ↦ ∫ s in 0..t, a s * F (t - s) x) ρ ≤
      ENNReal.ofReal C * ∫⁻ τ in Ioi 0, weightedNorm (F τ) ρ :=
  weightedNorm_le_iff.2 fun x hx ↦ by
    rw [← intervalIntegral.integral_mul_const]
    simp_rw [mul_assoc]
    rw [Real.eNorm_eq_ofReal_abs]
    refine (ofReal_abs_integral_mul_le (G := fun τ ↦ F τ x * ρ x) ht ha).trans ?_
    gcongr with τ
    rw [← Real.eNorm_eq_ofReal_abs]
    exact enorm_le_weightedNorm hx

/-- The weighted Hölder seminorm is subadditive. -/
theorem weightedHolder_add_le (i : Fin 3) (f g : ℝ^2 → ℝ) :
    weightedHolder i (f + g) ≤ weightedHolder i f + weightedHolder i g := by
  have : (fun x ↦ (f + g) x * holderWeight i x) =
      (fun x ↦ f x * holderWeight i x) + fun x ↦ g x * holderWeight i x := by
    funext x
    simp [add_mul]
  rw [weightedHolder, this]
  exact HolderSpace.weightedSeminorm_add_le

/-- The weighted Hölder seminorm of `c f` is at most `|c|` times that of `f`. -/
theorem weightedHolder_smul_le (i : Fin 3) (c : ℝ) (f : ℝ^2 → ℝ) :
    weightedHolder i (c • f) ≤ ‖c‖ₑ * weightedHolder i f := by
  have : (fun x ↦ (c • f) x * holderWeight i x) = c • fun x ↦ f x * holderWeight i x := by
    funext x
    simp [mul_assoc]
  rw [weightedHolder, this]
  exact HolderSpace.weightedSeminorm_smul_le c

/-- The weighted Hölder seminorm of the zero function is zero. -/
theorem weightedHolder_zero (i : Fin 3) : weightedHolder i 0 = 0 := by
  have : (fun x ↦ (0 : ℝ^2 → ℝ) x * holderWeight i x) = fun _ ↦ 0 := by
    funext x
    simp
  rw [weightedHolder, this, HolderSpace.weightedSeminorm_const]

private theorem weightedSeminorm_integral_mul_le {V : Type*} [Sub V] {a : ℝ → ℝ}
    {F : ℝ → V → ℝ} {t C : ℝ} (ht : 0 ≤ t) (ha : ∀ s ∈ Icc 0 t, |a s| ≤ C)
    (hint : ∀ x, IntervalIntegrable (fun s ↦ a s * F (t - s) x) volume 0 t)
    (ρ g : V → ℝ) (S : Set V) :
    HolderSpace.weightedSeminorm g S (fun x ↦ (∫ s in 0..t, a s * F (t - s) x) * ρ x) ≤
      ENNReal.ofReal C * ∫⁻ τ in Ioi 0, HolderSpace.weightedSeminorm g S (fun y ↦ F τ y * ρ y) := by
  refine HolderSpace.weightedSeminorm_le_iff.2 fun x hx z hz ↦ ?_
  have hdiff : (∫ s in 0..t, a s * F (t - s) x) * ρ x -
      (∫ s in 0..t, a s * F (t - s) z) * ρ z =
      ∫ s in 0..t, a s * (F (t - s) x * ρ x - F (t - s) z * ρ z) := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub ((hint x).mul_const _) ((hint z).mul_const _)]
    congr 1
    funext s
    ring
  rw [edist_dist, Real.dist_eq, hdiff]
  have hC0 : ENNReal.ofReal (g (x - z)) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ENNReal.ofReal |∫ s in 0..t,
          a s * (F (t - s) x * ρ x - F (t - s) z * ρ z)| *
        ENNReal.ofReal (g (x - z))
      ≤ ENNReal.ofReal C * (∫⁻ τ in Ioi 0, ENNReal.ofReal
          |F τ x * ρ x - F τ z * ρ z|) *
          ENNReal.ofReal (g (x - z)) := by
        gcongr
        exact ofReal_abs_integral_mul_le
          (G := fun τ ↦ F τ x * ρ x - F τ z * ρ z) ht ha
    _ = ENNReal.ofReal C * ∫⁻ τ in Ioi 0, ENNReal.ofReal
          |F τ x * ρ x - F τ z * ρ z| *
          ENNReal.ofReal (g (x - z)) := by
        rw [mul_assoc, lintegral_mul_const' _ _ hC0]
    _ ≤ ENNReal.ofReal C * ∫⁻ τ in Ioi 0,
          HolderSpace.weightedSeminorm g S (fun y ↦ F τ y * ρ y) := by
        gcongr with τ
        have := HolderSpace.edist_mul_le_weightedSeminorm (g := g)
          (f := fun y ↦ F τ y * ρ y) hx hz
        rwa [edist_dist, Real.dist_eq] at this

/-- The weighted Hölder seminorm of a Duhamel integral is at most `C` times the time integral
of the seminorms, when the coefficient is bounded by `C` on `[0, t]` and the integrands are
integrable. -/
theorem weightedHolder_integral_mul_le {a : ℝ → ℝ} {F : ℝ → ℝ^2 → ℝ} {t C : ℝ} (ht : 0 ≤ t)
    (ha : ∀ s ∈ Icc 0 t, |a s| ≤ C)
    (hint : ∀ x, IntervalIntegrable (fun s ↦ a s * F (t - s) x) volume 0 t) (i : Fin 3) :
    weightedHolder i (fun x ↦ ∫ s in 0..t, a s * F (t - s) x) ≤
      ENNReal.ofReal C * ∫⁻ τ in Ioi 0, weightedHolder i (F τ) :=
  weightedSeminorm_integral_mul_le ht ha hint (holderWeight i) (holderGap i) quadrant

/-- Each of the three norms of the residual operator is subadditive. Proof: by cases, from the same
fact for the weighted sup norm and for the weighted Hölder seminorm. -/
theorem modeNorm_add_le (n j : Fin 3) (f g : ℝ^2 → ℝ) :
    modeNorm n j (f + g) ≤ modeNorm n j f + modeNorm n j g := by
  fin_cases n
  · exact weightedNorm_add_le f g _
  · exact weightedNorm_add_le f g _
  · exact weightedHolder_add_le j f g

/-- Each of the three norms of `c f` is at most `|c|` times that norm of `f`. -/
theorem modeNorm_smul_le (n j : Fin 3) (c : ℝ) (f : ℝ^2 → ℝ) :
    modeNorm n j (c • f) ≤ ‖c‖ₑ * modeNorm n j f := by
  fin_cases n
  · exact weightedNorm_smul_le c f _
  · exact weightedNorm_smul_le c f _
  · exact weightedHolder_smul_le j c f

/-- Each of the three norms of the zero function is zero. -/
theorem modeNorm_zero (n j : Fin 3) : modeNorm n j 0 = 0 := by
  fin_cases n
  · exact weightedNorm_zero _
  · exact weightedNorm_zero _
  · exact weightedHolder_zero j

/-- Each of the three norms of a finite sum is at most the sum of the norms of the terms. -/
theorem modeNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ^2 → ℝ) (n j : Fin 3) :
    modeNorm n j (∑ i ∈ s, f i) ≤ ∑ i ∈ s, modeNorm n j (f i) :=
  Finset.le_sum_of_subadditive (modeNorm n j) (modeNorm_zero n j).le (modeNorm_add_le n j) s f

/-- Each of the three norms of a Duhamel integral `∫₀ᵗ a(s) F(t - s) ds` is at most `C` times the
time integral of that norm of `F`, when the coefficient is bounded by `C` on `[0, t]` and the
integrands are integrable. -/
theorem modeNorm_integral_mul_le {a : ℝ → ℝ} {F : ℝ → ℝ^2 → ℝ} {t C : ℝ} (ht : 0 ≤ t)
    (ha : ∀ s ∈ Icc 0 t, |a s| ≤ C)
    (hint : ∀ x, IntervalIntegrable (fun s ↦ a s * F (t - s) x) volume 0 t) (n j : Fin 3) :
    modeNorm n j (fun x ↦ ∫ s in 0..t, a s * F (t - s) x) ≤
      ENNReal.ofReal C * ∫⁻ τ in Ioi 0, modeNorm n j (F τ) := by
  fin_cases n
  · exact weightedNorm_integral_mul_le ht ha _
  · exact weightedNorm_integral_mul_le ht ha _
  · exact weightedHolder_integral_mul_le ht ha hint j

/-! ### Spatial derivatives -/

/-- **Part I (5.90) for the derivatives of a Duhamel sum.** For a separated representation whose
spatial states are `Cⁿ` at the point `x`, if `|a_m(s)| ≤ C_m` and `a_m` is continuous on `[0, t]`,
then `|∇ⁿŴ₂(t, x)| ≤ ∑_m C_m ∫₀^∞ |∇ⁿF̂_m(s, x)| ds` in each component of
`Ŵ₂(t) = ∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds`. Spline states of order six are
`C⁴` everywhere and `C⁵` off their knot lines, so this gives the orders up to four at every point
and the fifth order off the knots. At a knot the fifth derivatives of `C^{4,1}` states are not
additive (`max(z, 0)⁵` and `z⁵ - max(z, 0)⁵`), and no bound there follows from this one. Proof:
for a separated representation the Duhamel integral is a finite sum of scalar time integrals
times spatial states, so the derivative passes under the integral
(`enorm_iteratedFDeriv_integral_smul_le`). -/
theorem FiniteRankData.SeparatedSolution.ofReal_norm_iteratedFDeriv_duhamelSum_le
    {D : FiniteRankData} (R : D.SeparatedSolution) {n : ℕ} {a : D.Mode → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) {C : D.Mode → ℝ} (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) (j : Fin 3)
    {x : ℝ^2} (hreg : ∀ m k, ContDiffAt ℝ n ((R.field m k).component j) x) :
    ENNReal.ofReal ‖iteratedFDeriv ℝ n ((D.duhamelSum a t).component j) x‖ ≤
      ∑ m, ENNReal.ofReal (C m) *
        ∫⁻ τ in Ioi 0, ENNReal.ofReal ‖iteratedFDeriv ℝ n ((D.solution m τ).component j) x‖ := by
  have hint : ∀ m k, IntervalIntegrable (fun r ↦ a m r * R.coeff m k (t - r)) volume 0 t :=
    fun m k ↦ intervalIntegrable_mul_kernel ht (R.aestronglyMeasurable_coeff m k t)
      (R.bounded_coeff m k t) (hc m)
  have hsep : ∀ m, ∀ τ ∉ (∅ : Set ℝ), 0 ≤ τ → ∀ y ∈ (univ : Set (ℝ^2)),
      (D.solution m τ).component j y = ∑ k, R.coeff m k τ • (R.field m k).component j y := by
    intro m τ _ _ y _
    rw [R.solution_eq, PerturbationState.sum_component, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [PerturbationState.smul_component]; rfl
  have hcomp : (D.duhamelSum a t).component j =
      ∑ m, fun y ↦ ∫ s in 0..t, a m s • (D.solution m (t - s)).component j y := by
    funext y
    rw [FiniteRankData.duhamelSum, PerturbationState.sum_component, Finset.sum_apply,
      Finset.sum_apply]
    exact Finset.sum_congr rfl fun m _ ↦ duhamel_component _ _ _ _ _
  rw [hcomp, iteratedFDeriv_sum_apply fun m _ ↦ contDiffAt_integral_smul ht countable_empty
    Filter.univ_mem (hsep m) (hreg m) (hint m), ofReal_norm]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  refine (enorm_iteratedFDeriv_integral_smul_le ht countable_empty Filter.univ_mem (hsep m)
    (hreg m) (hint m) (hC m)).trans_eq ?_
  congr 1
  exact lintegral_congr fun τ ↦ (ofReal_norm _).symm

/-- **Part I (5.90) for the derivatives of a Duhamel sum with the space-time budgets.** For a
separated representation with spatial states `Cⁿ` at a point `x` of the quadrant (`n ≤ 2`),
nonnegative coefficient budgets `c_m`, `E ≥ 0` and `|a_m(s)| ≤ c_m E` on `[0, t]`,
`|∇ⁿŴ₂(t, x)| ≤ E ∑_m c_m b_m(n, x)` with the derivative budgets `b_m` of
`SpaceTimeBounds.derivative_le`, for `Ŵ₂(t) = ∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds`. The right side is a
table, which the bootstrap compares with the tables of the nonlinear terms. Proof: the bound
with general constants, then the budgets of the time integrals. -/
theorem FiniteRankData.SeparatedSolution.norm_iteratedFDeriv_duhamelSum_le
    {P : FrozenProfile} {D : FiniteRankData} (R : D.SeparatedSolution) {strainDamping : ℝ}
    {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D strainDamping b)
    (hcb : ∀ m, 0 ≤ b.coefficient m) (n : Fin 3) {a : D.Mode → ℝ → ℝ} {t E : ℝ}
    (ht : 0 ≤ t) (hE : 0 ≤ E) (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ b.coefficient m * E)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) (j : Fin 3)
    {x : ℝ^2} (hx : x ∈ quadrant)
    (hreg : ∀ m k, ContDiffAt ℝ (n : ℕ) ((R.field m k).component j) x) :
    ‖iteratedFDeriv ℝ n ((D.duhamelSum a t).component j) x‖ ≤
      E * ∑ m, b.coefficient m * b.derivative m j n x := by
  have h := R.ofReal_norm_iteratedFDeriv_duhamelSum_le ht hC hc j hreg
  have hsum : ∑ m, ENNReal.ofReal (b.coefficient m * E) *
      ∫⁻ τ in Ioi 0, ENNReal.ofReal ‖iteratedFDeriv ℝ n ((D.solution m τ).component j) x‖ ≤
      ENNReal.ofReal (E * ∑ m, b.coefficient m * b.derivative m j n x) := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun m _ ↦
      mul_nonneg hE (mul_nonneg (hcb m) (hb.derivative_nonneg m j n x))]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [show E * (b.coefficient m * b.derivative m j n x) =
      b.coefficient m * E * b.derivative m j n x by ring,
      ENNReal.ofReal_mul (mul_nonneg (hcb m) hE)]
    gcongr
    refine le_of_eq_of_le ?_ (hb.derivative_le m j n x hx)
    exact lintegral_congr fun τ ↦ ofReal_norm _
  have hnn : 0 ≤ E * ∑ m, b.coefficient m * b.derivative m j n x :=
    mul_nonneg hE (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hcb m) (hb.derivative_nonneg m j n x))
  exact (ENNReal.ofReal_le_ofReal_iff hnn).1 (h.trans hsum)

/-- **Part I (5.90) for the partial derivatives of a Duhamel sum.** For a separated representation
whose spatial states are `C¹` at the point `x`, if `|a_m(s)| ≤ C_m` and `a_m` is continuous on
`[0, t]`, then `|∂ₗŴ₂(t, x)| ≤ ∑_m C_m ∫₀^∞ |∂ₗF̂_m(s, x)| ds` in each component and each
coordinate direction `l`, for `Ŵ₂(t) = ∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds`. The bound of one
coordinate derivative is sharper than the bound of the full gradient where that derivative
vanishes. Proof: as for the full derivative, applied to the direction `e_l`. -/
theorem FiniteRankData.SeparatedSolution.ofReal_abs_partialDeriv_duhamelSum_le
    {D : FiniteRankData} (R : D.SeparatedSolution) (l : Fin 2) {a : D.Mode → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) {C : D.Mode → ℝ} (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) (j : Fin 3)
    {x : ℝ^2} (hreg : ∀ m k, ContDiffAt ℝ 1 ((R.field m k).component j) x) :
    ENNReal.ofReal |(∂[l] ((D.duhamelSum a t).component j)) x| ≤
      ∑ m, ENNReal.ofReal (C m) *
        ∫⁻ τ in Ioi 0, ENNReal.ofReal |(∂[l] ((D.solution m τ).component j)) x| := by
  set v : Fin 1 → ℝ^2 := fun _ ↦ EuclideanSpace.single l 1
  have hv : ∀ f : ℝ^2 → ℝ, (∂[l] f) x = iteratedFDeriv ℝ 1 f x v := fun f ↦ by
    rw [iteratedFDeriv_one_apply]
    rfl
  have hint : ∀ m k, IntervalIntegrable (fun r ↦ a m r * R.coeff m k (t - r)) volume 0 t :=
    fun m k ↦ intervalIntegrable_mul_kernel ht (R.aestronglyMeasurable_coeff m k t)
      (R.bounded_coeff m k t) (hc m)
  have hsep : ∀ m, ∀ τ ∉ (∅ : Set ℝ), 0 ≤ τ → ∀ y ∈ (univ : Set (ℝ^2)),
      (D.solution m τ).component j y = ∑ k, R.coeff m k τ • (R.field m k).component j y := by
    intro m τ _ _ y _
    rw [R.solution_eq, PerturbationState.sum_component, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [PerturbationState.smul_component]; rfl
  have hcomp : (D.duhamelSum a t).component j =
      ∑ m, fun y ↦ ∫ s in 0..t, a m s • (D.solution m (t - s)).component j y := by
    funext y
    rw [FiniteRankData.duhamelSum, PerturbationState.sum_component, Finset.sum_apply,
      Finset.sum_apply]
    exact Finset.sum_congr rfl fun m _ ↦ duhamel_component _ _ _ _ _
  have hreg' : ∀ m k, ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) ((R.field m k).component j) x :=
    fun m k ↦ by exact_mod_cast hreg m k
  rw [hv, hcomp, iteratedFDeriv_sum_apply fun m _ ↦
    contDiffAt_integral_smul ht countable_empty Filter.univ_mem (hsep m) (hreg' m) (hint m),
    sum_apply, ← Real.norm_eq_abs, ofReal_norm]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  refine (enorm_iteratedFDeriv_integral_smul_apply_le v ht countable_empty Filter.univ_mem
    (hsep m) (hreg' m) (hint m) (hC m)).trans_eq ?_
  congr 1
  refine lintegral_congr fun τ ↦ ?_
  rw [hv, ← Real.norm_eq_abs, ofReal_norm]

/-- **Part I (5.90) for the partial derivatives of a Duhamel sum with the space-time budgets.** For
a separated representation with spatial states `C¹` at a point `x` of the quadrant, nonnegative
coefficient budgets `c_m`, `E ≥ 0` and `|a_m(s)| ≤ c_m E` on `[0, t]`,
`|∂ₗŴ₂(t, x)| ≤ E ∑_m c_m b_m(l, x)` with the directional budgets `b_m` of
`SpaceTimeBounds.partialDerivative_le`, for `Ŵ₂(t) = ∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds`. The
directional tables can vanish at the axis, where the decaying weights are large. Proof: the
bound with general constants, then the budgets of the time integrals. -/
theorem FiniteRankData.SeparatedSolution.abs_partialDeriv_duhamelSum_le
    {P : FrozenProfile} {D : FiniteRankData} (R : D.SeparatedSolution) {strainDamping : ℝ}
    {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D strainDamping b)
    (hcb : ∀ m, 0 ≤ b.coefficient m) (l : Fin 2) {a : D.Mode → ℝ → ℝ} {t E : ℝ}
    (ht : 0 ≤ t) (hE : 0 ≤ E) (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ b.coefficient m * E)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) (j : Fin 3)
    {x : ℝ^2} (hx : x ∈ quadrant)
    (hreg : ∀ m k, ContDiffAt ℝ 1 ((R.field m k).component j) x) :
    |(∂[l] ((D.duhamelSum a t).component j)) x| ≤
      E * ∑ m, b.coefficient m * b.partialDerivative m j l x := by
  have h := R.ofReal_abs_partialDeriv_duhamelSum_le l ht hC hc j hreg
  have hsum : ∑ m, ENNReal.ofReal (b.coefficient m * E) *
      ∫⁻ τ in Ioi 0, ENNReal.ofReal |(∂[l] ((D.solution m τ).component j)) x| ≤
      ENNReal.ofReal (E * ∑ m, b.coefficient m * b.partialDerivative m j l x) := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun m _ ↦
      mul_nonneg hE (mul_nonneg (hcb m) (hb.partialDerivative_le m j l x hx).2)]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [show E * (b.coefficient m * b.partialDerivative m j l x) =
      b.coefficient m * E * b.partialDerivative m j l x by ring,
      ENNReal.ofReal_mul (mul_nonneg (hcb m) hE)]
    gcongr
    refine le_of_eq_of_le ?_ (hb.partialDerivative_le m j l x hx).1
    exact lintegral_congr fun τ ↦ by rw [← Real.norm_eq_abs, ofReal_norm]
  have hnn : 0 ≤ E * ∑ m, b.coefficient m * b.partialDerivative m j l x :=
    mul_nonneg hE (Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hcb m) (hb.partialDerivative_le m j l x hx).2)
  exact (ENNReal.ofReal_le_ofReal_iff hnn).1 (h.trans hsum)

end Boussinesq.BoundaryBlowup
