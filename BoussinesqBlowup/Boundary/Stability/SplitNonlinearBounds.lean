/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.NonlinearTables
public import BoussinesqBlowup.Boundary.Stability.NonlinearModes
public import BoussinesqBlowup.Boundary.Stability.PoissonErrorVelocity
public import BoussinesqBlowup.Boundary.Stability.StrainForcing
public import BoussinesqBlowup.Boundary.Interfaces.Bundle
public import BoussinesqBlowup.Boundary.Stability.StrainRegularity
public import BoussinesqBlowup.Boundary.Stability.RelaxedTables

/-!
# The nonlinear bounds along a split history

## Motivation

The bootstrap takes as a hypothesis that the nonlinear pieces of the forcing are within the
tables of the budgets. Why does this hold along a split, while the energy is below `E_*`? This
module proves it from the bundle (step 4 of the outline, the bootstrap; question `bb-steps`).

## The idea

The bootstrap of Part I, Lemma A.2 uses that, along every split of an admissible history and while
the running maximum of `E₄` is below `E_*`, the nonlinear and velocity pieces of the forcing are
within the tables of the budgets (`SplitHistory.IsNonlinearBounded`). This module proves it from
the bundle, whose field `NumericalBounds.nonlinearTables` bounds the tables by the formulas of
`Interfaces/NonlinearTables.lean`, and the bounds `|a_m| ≤ c_m E_*` of the coefficients of the
modes.

The argument has three steps. The coefficient bounds (5.88) hold under the bootstrap assumption:
the functionals of the velocity approximation are bounded by the energy, the strain by (5.81),
and the nonlinear functionals by (5.83). With them the finite-rank part and its stream are
within their tables, by the bounds (5.89) of the time integrals of the modes through the
separated representation. Then the state of the split satisfies the facts
(`NonlinearTableState`) from which `Stability/NonlinearTables.lean` bounds every piece.

## Main results

* `Certificates.nonlinearTableInputs`: the velocity hypotheses of the nonlinear tables from the
  bundle (all profiles with `P.Spec` and all bundles); `NonlinearTableInputs.relax`: they hold
  for the relaxed forcing budget too.
* `Certificates.nonlinearTableState_of_coefficients`: the facts of the nonlinear tables for a
  finite-rank part with coefficients within `q` times their bounds, `q ≥ 1`, with the tables of
  `Ŵ₂` multiplied by `q` (all bundles, all coefficient functions continuous on `[0, t]`).
* `SplitHistory.IsSplit.nonlinearTableState`: the facts at one time of the split, the case
  `q = 1` (all splits of admissible histories with `E₄ ≤ E_*` and the coefficient bounds).
* `SplitHistory.IsSplit.isNonlinearBounded`: the nonlinear bounds at one time, given the
  coefficient bounds (the same scope).
* `SplitHistory.IsSplit.abs_coefficient_le`: the coefficient bounds (5.88) along the split, with
  the strain bound (5.81) from the regularity of the strain pairings (all splits of admissible
  histories, under the bootstrap assumption).
* `SplitHistory.IsSplit.nonlinearBounded`: the nonlinear bounds from the bundle alone (the same
  scope).

## Relations

The pieces are bounded in `Stability/NonlinearTables.lean`, and the bounds of `Ŵ₂` and of its
derivatives by the tables are those of `FiniteRank/Bounds.lean` with the field
`NumericalBounds.range_ge`. The coefficient bounds use
`VelocityCertificates.abs_functional_le` (`FiniteRank/CoefficientBounds.lean`), the strain bound
of `Stability/StrainForcing.lean` with `SplitHistory.IsSplit.isStrainRegular`
(`Stability/StrainRegularity.lean`), and
`FrozenProfile.Spec.abs_nonlinearFunctional_perturbation_lt` (`Stability/NonlinearModes.lean`).
The bounds of the velocity of the Poisson error are from `Stability/PoissonErrorVelocity.lean`,
and the scaled budgets from `Stability/RelaxedTables.lean`.
`SplitHistory.IsSplit.nonlinearBounded` is `isNonlinearBounded` with `abs_coefficient_le` and the
field `NumericalBounds.nonlinearTables`.

`Stability/FiniteRankStability.lean` uses `SplitHistory.IsSplit.nonlinearBounded` for the
hypotheses of the bootstrap. For 3D Euler, `EulerBlowup/Boundary/Stability/PlanarTables.lean`
uses `Certificates.nonlinearTableState_of_coefficients` with `q > 1`, and
`EulerBlowup/Boundary/Stability/FarXiForcing.lean` uses the velocity hypotheses.

## What stays open

The bundle is a hypothesis: the comparisons of the tables with their formulas
(`NumericalBounds.nonlinearTables`), the velocity bounds and the time integrals of the modes are
not computed. The bounds are proved while the running maximum of `E₄` is below `E_*`; that this
stays so is the bootstrap.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.81), (5.83), (5.88)-(5.89),
  (5.92)-(5.114), Appendix D.1, and its Supplementary material I, Sections 8.1-8.5.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set PDE.Hyperbolic.Transport
open HalfPlane (lifeSpan Icc_subset_lifeSpan)
open PDE (partialDerivWithin)
open scoped ENNReal NNReal

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **The velocity hypotheses of the nonlinear tables from the bundle.** -/
theorem Certificates.nonlinearTableInputs (hP : P.Spec) (C : Certificates P D B) :
    NonlinearTableInputs P D.approx B.velocity B.poissonError B.forcing where
  velocity := C.velocity
  gamma_le := C.velocityGamma_le
  remainder := C.velocityRemainder
  functional_nonneg i := (C.coefficient_ge.1 i).1
  poissonError := C.poissonError
  poissonVelocity g y hy := (ENNReal.ofReal_le_ofReal_iff ((C.forcing_nonneg y hy).2.1 g)).1
    ((hP.supWeight_remainder_poissonErrorRemainder_le C.velocity C.residual C.poissonError g
      hy).trans (C.poissonVelocity_ge g y hy))
  poissonHolder f i a ha c hc hac hne := by
    have h := hP.holderQuotient_remainder_poissonErrorRemainder_le C.velocity C.residual
      C.poissonError f i ha hc hac hne
    have hmax : ∀ r : ℝ, ENNReal.ofReal r = ENNReal.ofReal (max r 0) := fun r ↦ by
      rcases le_total r 0 with h0 | h0
      · rw [max_eq_right h0, ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_zero]
      · rw [max_eq_left h0]
    simp only [hmax (B.velocity.localHolder _ _ _ _ _), hmax (B.poissonError.holderRegion _ _ _),
      hmax (B.velocity.localHolderSingular _ _ _ _), hmax (B.poissonError.holderSingular _ _),
      ← ENNReal.ofReal_mul (le_max_right _ _)] at h
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦
        mul_nonneg (le_max_right _ _) (le_max_right _ _),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (le_max_right _ _) (le_max_right _ _))
        (mul_nonneg (le_max_right _ _) (le_max_right _ _))] at h
    have hQ : 0 ≤ poissonQuotientBound B.velocity B.poissonError f i a c :=
      add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (le_max_right _ _) (le_max_right _ _))
        (mul_nonneg (le_max_right _ _) (le_max_right _ _))
    have hpos : 0 < ‖a - c‖ ^ (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) _
    change ENNReal.ofReal _ ≤
      ENNReal.ofReal (poissonQuotientBound B.velocity B.poissonError f i a c) at h
    rw [ENNReal.ofReal_le_ofReal_iff hQ, div_le_iff₀ hpos] at h
    exact h

/-- The velocity hypotheses for the relaxed forcing budget: they read only the tables of the
velocity remainder and of the Poisson error, which `ForcingBudget.relax` keeps. -/
theorem NonlinearTableInputs.relax {A : VelocityApproximation} {v : VelocityBudget A}
    {e : PoissonErrorBudget v} {bf : ForcingBudget} (I : NonlinearTableInputs P A v e bf)
    (q : ℝ) : NonlinearTableInputs P A v e (bf.relax q) :=
  ⟨I.velocity, I.gamma_le, I.remainder, I.functional_nonneg, I.poissonError, I.poissonVelocity,
    I.poissonHolder⟩

namespace SplitHistory

variable {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞} {cl cω cθ : ℝ → ℝ}
  {S : SplitHistory P D}

/-- Below the running maximum the energy is below `E_*`. -/
theorem energy_le_of_runningMax_lt {t s : ℝ} (hs : s ∈ Icc 0 t)
    (hmax : runningMax S.energy t < ENNReal.ofReal energyThreshold) :
    energy₄ (S.remainder s) (S.perturbation s) ≤ ENNReal.ofReal energyThreshold :=
  (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy s) s hs).trans hmax.le

/-- From a bound `ofReal |q| ≤ ofReal b` with `0 ≤ b`, `|q| ≤ b`. -/
private theorem abs_le_of_ofReal_le {q b : ℝ} (hb : 0 ≤ b)
    (h : ENNReal.ofReal |q| ≤ ENNReal.ofReal b) : |q| ≤ b :=
  (ENNReal.ofReal_le_ofReal_iff hb).1 h

/-- **The facts of the nonlinear tables for a finite-rank part with coefficients within `q`
times their group bounds.** For coefficient functions `a` continuous on `[0, t]` with
`|a_m| ≤ q c_m E_*` there, `q ≥ 1`, a state `W₁` with `E₄(W₁, W) ≤ E_*`, an odd vorticity and a
half-plane stream `ψ₁`, the Duhamel stream `ψ₂ = ∑_m ∫₀ᵗ a_m(s) Ψ̂_m(t - s) ds`, `ψ = ψ₁ + ψ₂` and
the strain identity `u_x(ψ)(0) = c_ω(ω)`, the finite-rank part `Ŵ₂ = ∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds`
and the streams satisfy the facts of the nonlinear tables with the tables of `Ŵ₂` and of the
velocity of `ψ₂` multiplied by `q`: every such table is linear in the coefficients. With `q = 1`
this is the Boussinesq split (`SplitHistory.IsSplit.nonlinearTableState`); the coefficients of the
3D Euler split need `q = 1 + O(δ)`. -/
theorem _root_.Boussinesq.BoundaryBlowup.Certificates.nonlinearTableState_of_coefficients
    (C : Certificates P D B)
    {bn : NonlinearTableBudget}
    (L : NonlinearTableCertificates P D B.velocity B.poissonError B.spaceTime B.forcing
      B.finiteRankNonlinear B.nonlinearHolder bn)
    {q : ℝ} (hq : 1 ≤ q) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (ha : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ q * (B.spaceTime.coefficient m * energyThreshold))
    {W₁ W : PerturbationState} {ψ₁ ψ : ℝ^2 → ℝ}
    (hE : energy₄ W₁ W ≤ ENNReal.ofReal energyThreshold) (hodd : IsTangentiallyOdd W₁.omega)
    (hψ₁ : IsHalfPlaneStream W₁.omega ψ₁)
    (hψ : ∀ y, ψ y = ψ₁ y + (∑ m, streamDuhamel (a m) (D.solutionStream m) t) y)
    (hstrain : streamStrain ψ = strainAtOrigin W.omega) :
    NonlinearTableState (B.finiteRankNonlinear.scale q) (bn.scale q) W₁ W (D.duhamelSum a t) ψ₁
      (∑ m, streamDuhamel (a m) (D.solutionStream m) t) ψ := by
  obtain ⟨R, hfield, -, -, hstream⟩ := C.separated.exists_separated
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hE0 := energyThreshold_pos.le
  have hqE : 0 ≤ q * energyThreshold := mul_nonneg hq0 hE0
  have hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ B.spaceTime.coefficient m * (q * energyThreshold) :=
    fun m s hs ↦ (ha m s hs).trans_eq (by ring)
  have hstr : ∀ m k, ContDiffOn ℝ 2 (R.stream m k) {x | 0 ≤ x 1} := fun m k ↦
    (R.contDiff_stream m k).contDiffOn
  have hfld : ∀ j m k, ContDiffOn ℝ 2 ((R.field m k).component j) {x | 0 ≤ x 1} := fun j m k ↦
    ((hfield m k j).of_le (by norm_num)).contDiffOn
  have hψ₂ := R.sum_streamDuhamel_eq ht hc
  have hW₂ : ∀ j, (D.duhamelSum a t).component j =
      fun x ↦ ∑ m, ∑ k, R.remainderCoeff a m k t * (R.field m k).component j x := fun j ↦
    R.duhamelSum_component_eq ht hc j
  have hder (n : Fin 3) (j : Fin 3) {y : ℝ^2} (hy : y ∈ quadrant) :=
    R.norm_iteratedFDeriv_duhamelSum_le C.spaceTime C.coefficient_nonneg n ht hqE hC hc j
      hy fun m k ↦ ((hfield m k j).of_le
        (by exact_mod_cast (show (n : ℕ) ≤ 3 by have := n.isLt; omega))).contDiffAt
  -- the time integrals of the modes
  have hmode : ∀ {Q : (ℝ^2 → ℝ) → ℝ}, IsLinearOnC2 Q →
      ∀ (f : ∀ m, Fin (R.size m) → ℝ^2 → ℝ), (∀ m k, ContDiffOn ℝ 2 (f m k) {x | 0 ≤ x 1}) →
      ∀ (G : D.Mode → ℝ → ℝ^2 → ℝ), (∀ m τ, G m τ = fun x ↦ ∑ k, R.coeff m k τ * f m k x) →
      ∀ b : ℝ, 0 ≤ b → (∑ m, ENNReal.ofReal (B.spaceTime.coefficient m * energyThreshold) *
        ∫⁻ τ in Ioi 0, ENNReal.ofReal |Q (G m τ)| ≤ ENNReal.ofReal b) →
      |Q (fun x ↦ ∑ m, ∑ k, R.remainderCoeff a m k t * f m k x)| ≤ q * b := by
    intro Q hQ f hf G hG b hb hL
    refine abs_le_of_ofReal_le (mul_nonneg hq0 hb)
      ((R.ofReal_abs_combination_le hQ f hf ht ha hc).trans ?_)
    have e : ∀ m, ENNReal.ofReal (q * (B.spaceTime.coefficient m * energyThreshold)) =
        ENNReal.ofReal q * ENNReal.ofReal (B.spaceTime.coefficient m * energyThreshold) :=
      fun m ↦ ENNReal.ofReal_mul hq0
    simp only [e, mul_assoc]
    rw [← Finset.mul_sum, ENNReal.ofReal_mul hq0]
    refine mul_le_mul' le_rfl (le_of_eq_of_le (Finset.sum_congr rfl fun m _ ↦ ?_) hL)
    simp only [hG]
  refine ⟨hE, hodd, hψ₁, R.isHalfPlaneStream_duhamelSum hstream ht hc, hψ, hstrain,
    fun f y hy ↦ ?_, fun f x hx z hz hxz hne ↦ ?_, fun j ↦ ?_, fun j y hy ↦ ?_, fun j l y hy ↦ ?_,
    fun j n x hx z hz hxz hne y hy ↦ ?_, fun j y hy ↦ ?_, fun j x hx z hz hxz hne ↦ ?_⟩
  · rw [hψ₂]
    exact hmode (isLinearOnC2_strainFreeVelocity f y) R.stream hstr _ R.solutionStream_eq' _
      (L.finiteVelocity_ge f y hy).2 (L.finiteVelocity_ge f y hy).1
  · rw [hψ₂]
    exact hmode ((isLinearOnC2_strainFreeVelocity f x).sub (isLinearOnC2_strainFreeVelocity f z))
      R.stream hstr _ R.solutionStream_eq' _
      (L.finiteVelocityIncrement_ge f x hx z hz hxz hne).2
      (L.finiteVelocityIncrement_ge f x hx z hz hxz hne).1
  · rw [hW₂ j]
    exact ContDiff.sum fun m _ ↦ ContDiff.sum fun k _ ↦ contDiff_const.mul (hfield m k j)
  · have h0 := hder 0 j hy
    rw [show ((0 : Fin 3) : ℕ) = 0 from rfl, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    refine h0.trans ?_
    rw [FiniteRankNonlinearBudget.scale_range, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using (C.range_ge j y hy).1) hq0
  · have h1 := R.abs_partialDeriv_duhamelSum_le C.spaceTime C.coefficient_nonneg l ht hqE
      hC hc j hy fun m k ↦ ((hfield m k j).of_le (by norm_num)).contDiffAt
    rw [PDE.partialDerivWithin_of_mem_nhds l
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy.2)]
    refine h1.trans ?_
    rw [FiniteRankNonlinearBudget.scale_rangeDeriv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using (C.range_ge j y hy).2 l) hq0
  · have hyq : y ∈ quadrant := convex_quadrant.segment_subset hx hz hy
    have hn : ((![1, 2] n : Fin 3) : ℕ) = (![1, 2] n : ℕ) := by fin_cases n <;> rfl
    have hd := hder (![1, 2] n) j hyq
    rw [hn] at hd
    refine hd.trans ?_
    rw [NonlinearTableBudget.scale_derivativeMax, mul_assoc]
    exact mul_le_mul_of_nonneg_left (L.derivativeMax_ge j n x hx z hz hxz hne y hy) hq0
  · rw [strainFlowTerm_component_eq, hW₂ j]
    exact hmode (isLinearOnC2_strainFlowScalar j y) (fun m k ↦ (R.field m k).component j)
      (hfld j) _ (fun m τ ↦ R.solution_component_eq m τ j) _ (L.strainFlow_ge j y hy).2
      (L.strainFlow_ge j y hy).1
  · rw [strainFlowTerm_component_eq, strainFlowTerm_component_eq, hW₂ j]
    exact hmode (((isLinearOnC2_strainFlowScalar j x).mul_const (holderWeight j x)).sub
      ((isLinearOnC2_strainFlowScalar j z).mul_const (holderWeight j z)))
      (fun m k ↦ (R.field m k).component j) (hfld j) _
      (fun m τ ↦ R.solution_component_eq m τ j) _
      (L.strainFlowIncrement_ge j x hx z hz hxz hne).2
      (L.strainFlowIncrement_ge j x hx z hz hxz hne).1

/-- **The facts of the nonlinear tables along a split** at a time `t` of the horizon with
`E₄ ≤ E_*` and `|a_m| ≤ c_m E_*` on `[0, t]`: the split stream, the strain identity, and the
bounds of the velocity of `Ψ̂₂`, of `Ŵ₂`, its derivatives and its strain flow, from the separated
representation of the modes, the time integrals bounded in `NonlinearTableCertificates` and the
range tables of the bundle (`Certificates.nonlinearTableState_of_coefficients` with `q = 1`). -/
theorem IsSplit.nonlinearTableState (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    {bn : NonlinearTableBudget}
    (L : NonlinearTableCertificates P D B.velocity B.poissonError B.spaceTime B.forcing
      B.finiteRankNonlinear B.nonlinearHolder bn)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hE : energy₄ (S.remainder t) (S.perturbation t) ≤ ENNReal.ofReal energyThreshold)
    (hcoef : ∀ m, ∀ s ∈ Icc 0 t,
      |S.coefficient m s| ≤ B.spaceTime.coefficient m * energyThreshold) :
    NonlinearTableState B.finiteRankNonlinear bn (S.remainder t) (S.perturbation t)
      (S.finiteRankPart t) (S.remainderStream t) (finiteRankStream P D S.remainder S.perturbation t)
      (S.stream t) := by
  have hsplit := hS.isSplitState hP C h hT₀ ht
  have hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (S.remainder s) (S.perturbation s) m)
      (Icc 0 t) := fun m ↦ (hS.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.2)
  have H := C.nonlinearTableState_of_coefficients L le_rfl ht.1 hc
    (fun m s hs ↦ (hcoef m s hs).trans_eq (one_mul _).symm) hE hsplit.odd hsplit.stream
    (fun y ↦ by simp [SplitHistory.remainderStream, finiteRankStream]) hsplit.strain
  rw [FiniteRankNonlinearBudget.scale_one, NonlinearTableBudget.scale_one] at H
  exact H

/-- **The nonlinear bounds at one time of a split**: under the bootstrap assumption
`runningMax E₄ < E_*` and the coefficient bounds `|a_m| ≤ c_m E_*` on `[0, t]`, the ratios, the
gradient and the strain-free velocity of the combined velocity, the strain flow of `Ŵ₂` and the
transport, stretching, finite-rank and increment pieces of the nonlinear Hölder forcing are within
the tables of `B`, given the certificates `L` of the nonlinear tables. -/
theorem IsSplit.isNonlinearBounded (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    {bn : NonlinearTableBudget}
    (L : NonlinearTableCertificates P D B.velocity B.poissonError B.spaceTime B.forcing
      B.finiteRankNonlinear B.nonlinearHolder bn)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hmax : runningMax S.energy t < ENNReal.ofReal energyThreshold)
    (hcoef : ∀ m, ∀ s ∈ Icc 0 t,
      |S.coefficient m s| ≤ B.spaceTime.coefficient m * energyThreshold) :
    S.IsNonlinearBounded B t := by
  have St := hS.nonlinearTableState hP C L h hT₀ ht
    (energy_le_of_runningMax_lt ⟨ht.1, le_rfl⟩ hmax) hcoef
  have I := C.nonlinearTableInputs hP
  refine ⟨fun x hx ↦ St.abs_transportRatio_le hP I L hx, fun x hx ↦
    ⟨St.abs_strainFreeGradient_le hP I L 0 hx, St.abs_strainFreeGradient_le hP I L 1 hx,
      St.abs_strainFreeGradient_le hP I L 2 hx⟩, fun x hx ↦
    ⟨St.abs_strainFreeVelocity_le hP I L 0 hx, St.abs_strainFreeVelocity_le hP I L 1 hx⟩,
    fun x hx j ↦ St.strainFlow_le j x hx, fun j x hx z hz hxz hne ↦
    (St.holderTransport_le hP I L j hx hz hxz hne).trans (L.holderTransport_ge j x hx z hz hxz hne),
    fun j x hx z hz hxz hne ↦
    (St.holderStretch_le hP I L j hx hz hxz hne).trans (L.holderStretch_ge j x hx z hz hxz hne),
    fun j x hx z hz hxz hne ↦ (St.holderFiniteRank_le hP I L j hx hz hxz hne).trans
      (L.holderFiniteRank_ge j x hx z hz hxz hne), fun x hx z hz hxz hne ↦ ?_⟩
  obtain ⟨h₀, h₁⟩ := St.abs_modifiedVelocity_sub_le hP I L hx hz hxz hne
  exact ⟨h₀.trans (L.velocityIncrement_ge x hx z hz hxz hne 0),
    h₁.trans (L.velocityIncrement_ge x hx z hz hxz hne 1)⟩

/-- **The coefficient bounds (5.88) along a split**: on `[0, t]`, while the running maximum of
`E₄` is below `E_*`, `|a_m| ≤ c_m E_*` for every mode, from the bounds of the functionals of the
velocity approximation, the strain bound (5.81) with the integrability of the strain pairing
(`SplitHistory.IsSplit.isStrainRegular`) and the bounds (5.83) of the nonlinear functionals. -/
theorem IsSplit.abs_coefficient_le (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hmax : runningMax S.energy t < ENNReal.ofReal energyThreshold) :
    ∀ m, ∀ s ∈ Icc 0 t, |S.coefficient m s| ≤ B.spaceTime.coefficient m * energyThreshold := by
  intro m s hs
  have hs' : s ∈ Icc 0 S.horizon := ⟨hs.1, hs.2.trans ht.2⟩
  have hsL : s ∈ lifeSpan T := Icc_subset_lifeSpan hT₀ hs'
  have hE := energy_le_of_runningMax_lt hs hmax
  have hE0 := energyThreshold_pos.le
  have hsplit := hS.isSplitState hP C h hT₀ hs'
  have hreg := hS.isStrainRegular hP C h hT₀ hs' isStrainWeight_one 0
  exact FiniteRankData.abs_coefficient_le C hE0
    (fun i ↦ C.velocity.abs_functional_le hE0 hsplit.odd hE i (C.coefficient_ge.1 i).1)
    (C.strain.abs_strainAtOrigin_le hE0 hE (by simpa using hreg.pairing))
    (fun k ↦ (hP.abs_nonlinearFunctional_perturbation_lt C.scalar (h.contDiff_vorticity hsL)
      (h.contDiff_temperature hsL) hE0 le_rfl hE k).le) m

/-- **The nonlinear bounds along a split from the bundle**: under the bootstrap assumption
`runningMax E₄ < E_*`, the nonlinear and velocity pieces are within the tables of `B`, with the
hypotheses on the nonlinear tables of the bundle and the coefficient bounds (5.88). This is the
hypothesis on the nonlinear forcing that the bootstrap uses. Proof: `isNonlinearBounded` with
`abs_coefficient_le`. -/
theorem IsSplit.nonlinearBounded (hS : S.IsSplit) (hP : P.Spec) (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T S.sol cl cω cθ) (hT₀ : S.horizon ∈ lifeSpan T)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hmax : runningMax S.energy t < ENNReal.ofReal energyThreshold) :
    S.IsNonlinearBounded B t :=
  hS.isNonlinearBounded hP C C.nonlinearTables h hT₀ ht hmax
    (hS.abs_coefficient_le hP C h hT₀ ht hmax)

end SplitHistory

end Boussinesq.BoundaryBlowup
