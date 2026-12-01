/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import BoussinesqBlowup.StageStep.StepRecords.RunFacts.ParkingTime

public import BoussinesqBlowup.SolutionConstruction.ForceSum
import CAS.CEGA
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The staircase and the gradient readout

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `StaircaseFacts`: The staircase facts of a tower: `t 0 = 0`, strictly increasing times below
  `Tstar` converging to it, positive flat values, and `Aflat (n + 1) ≥ q^n Aflat n` eventually for
  every `q`.
* `staircaseOf`: The staircase of a tower, with steps at the parking times and heights the flat
  values.
* `staircase_facts_Apos_aux`: The flat values of a tower with the shared specification are positive.
* `stage_eq`: The stage of the staircase is `k` on `[t k, t (k + 1))`.
* `designed_theta_fin_aux_opnorm`: The gradient vector of a linear form has norm at most the norm of
  the form.
* `growing_site_grad_two_points_aux_exp3`: `e^3 ≤ 21`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace SolutionConstruction

open Layer Tower PDE

variable {κ : ℝ} {Pr : Profiles}

/-- The staircase facts of a tower: `t 0 = 0`, strictly increasing times below `Tstar` converging to
it, positive flat values, and `Aflat (n + 1) ≥ q^n Aflat n` eventually for every `q`. -/
structure StaircaseFacts (T : TowerData κ Pr) : Prop where
  /-- The tower starts at time `0`. -/
  t_zero : T.t 0 = 0
  /-- The parking times strictly increase. -/
  t_strictMono : StrictMono T.t
  /-- Every parking time is below `Tstar`. -/
  t_lt : ∀ n, T.t n < T.Tstar
  /-- The parking times converge to `Tstar`. -/
  t_tendsto : Tendsto T.t atTop (𝓝 T.Tstar)
  /-- The flat values are positive. -/
  A_pos : ∀ n, 0 < T.Aflat n
  /-- The flat values grow faster than any geometric sequence. -/
  superexp : ∀ q : ℝ, ∀ᶠ n in atTop, T.Aflat (n + 1) ≥ q ^ n * T.Aflat n

/-- The staircase of a tower, with steps at the parking times and heights the flat values. -/
@[expose] def staircaseOf (T : TowerData κ Pr) (h : StaircaseFacts T) : Staircase T.Tstar :=
  ⟨T.t, T.Aflat, h.t_zero, h.t_strictMono, h.t_lt, h.t_tendsto, h.A_pos, h.superexp⟩

/-- The flat values of a tower with the shared specification are positive. -/
theorem staircase_facts_Apos_aux (NStar : ℝ → ℝ)
    (T : TowerData κ Pr) (hT : TowerSpecCore NStar T) (n : ℕ) : 0 < T.Aflat n :=
  (hT.state (n + 1) (by omega)).Aflat_pos n (by omega)

/-- The stage of the staircase is `k` on `[t k, t (k + 1))`. -/
theorem stage_eq (T : TowerData κ Pr) (h : StaircaseFacts T) (k : ℕ) (τ : ℝ)
    (hτ : τ ∈ Ico (T.t k) (T.t (k + 1))) :
    (staircaseOf T h).stage τ = k := by
  unfold Staircase.stage
  have hmono : StrictMono (staircaseOf T h).t := h.t_strictMono
  have ht : (staircaseOf T h).t = T.t := rfl
  rw [ht] at hmono ⊢
  have hset : {n : ℕ | T.t n ≤ τ} = Set.Iic k := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · intro hn
      by_contra hlt
      push Not at hlt
      have : T.t (k + 1) ≤ T.t n := hmono.monotone (by omega)
      linarith [hτ.2]
    · intro hn
      exact (hmono.monotone hn).trans hτ.1
  rw [hset]
  exact csSup_Iic

/-- The gradient vector of a linear form has norm at most the norm of the form. -/
theorem designed_theta_fin_aux_opnorm (L : R2 →L[ℝ] ℝ) :
    ‖(L (e 0)) • (e 0 : R2) + (L (e 1)) • e 1‖ ≤ ‖L‖ := by
  set v : R2 := (L (e 0)) • (e 0 : R2) + (L (e 1)) • e 1 with hv
  have hv0 : v 0 = L (e 0) := by simp [hv, e]
  have hv1 : v 1 = L (e 1) := by simp [hv, e]
  have hLv : L v = ‖v‖ ^ 2 := by
    have hdec := eq_smul_e_add_smul_e v
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hv0, ← hv1]
    rw [EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]; ring
  by_cases h0 : v = 0
  · rw [h0, norm_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖v‖ := norm_pos_iff.2 h0
    have h1 : ‖v‖ ^ 2 ≤ ‖L‖ * ‖v‖ := by
      rw [← hLv]; exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using L.le_opNorm v)
    nlinarith

/-- `e^3 ≤ 21`. -/
theorem growing_site_grad_two_points_aux_exp3 : Real.exp 3 ≤ 21 := by cega

end SolutionConstruction
end BoussinesqBlowup
