/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Design.Statement.StageAnalysis
public import AffineCore.Skeleton.Statement.StageAnalysis.Identities
import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Proofs.StageAnalysis.TiltRates
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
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
import Mathlib.Topology.Sheaves.Init

/-!
# Lemma 4.1 (iii): the amplitude laws in polar form

We prove `PolarLawsStatement`: in polar form `a_j = calG_j / (N_j ‖ζ_j‖)` and
`b_j = N_j ‖ζ_j‖ sin φ_j`, the vorticity moves at `-Aamp_j sin φ_j`, `log(-Θ_j)` at
`-calG_j Ω_j / Aamp_j`, the slope obeys its Riccati law and the normalised pair its linear system.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace StageAnalysis

namespace PolarLawsStatement

/-- Under clause (d) of Lemma S every layer frequency `N_j` with `j ≥ 1` is nonzero. -/
private theorem N_ne_zero {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {S : SkeletonReadout} (hd : VorticityScaleBounds W P ε N1 S) {j : ℕ} (hj : 1 ≤ j) : N
        P N1 j ≠ 0 := by
  intro hN
  obtain ⟨_, hup, _⟩ := hd.2.2.2.1 j hj
  have hσ : 0 < S.sigma j := hd.2.2.2.2.2 j
  rw [hN, Real.zero_rpow (by unfold beta; norm_num), mul_zero] at hup
  nlinarith

/-- In polar form `v = ‖v‖ e(φ)`, the perpendicular is `‖v‖ e(φ)^⊥`. -/
private theorem perp_of_polar {v : R2} {φ : ℝ} (h : v = ‖v‖ • Mat2.unitAt φ) :
    Mat2.perp v = ‖v‖ • Mat2.perp (Mat2.unitAt φ) := by
  have := congrArg Mat2.perp h
  rw [Mat2.perp_smul] at this
  exact this

/-- In polar form, `-⟨ζ_j^⊥, Gbelow⟩ = ‖ζ_j‖ calG_j`, the numerator of the coefficient `a_j`. -/
theorem numerator (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {j : ℕ} (hj : 1 ≤ j) (t : ℝ)
    (hζ : S.zeta j t = ‖S.zeta j t‖ • Mat2.unitAt (S.phi j t)) :
    -(inner ℝ (Mat2.perp (S.zeta j t)) (S.Gbelow P N1 k j t)) =
      ‖S.zeta j t‖ * S.calG P N1 k j t := by
  unfold SkeletonReadout.Gbelow SkeletonReadout.calG
  rw [inner_neg_right, neg_neg, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [inner_smul_right, perp_of_polar hζ, inner_smul_left,
    AffineCore.SkeletonReadout.ehat_eq_unitAt_tilt,
      Skeleton.StageAux.ReadoutAlong.inner_perp_unitAt_unitAt_eq_sin]
  unfold SkeletonReadout.thetaPair
  rw [StageAnalysis.TiltRatesStatement.tilt_eq S hj]
  simp only [RCLike.conj_to_real]
  ring

end PolarLawsStatement

open StageAnalysis.PolarLawsStatement in
/-- For every readout with the facts of Lemma S, part (iii) of Lemma 4.1 holds. -/
theorem PolarLawsStatement.proof : PolarLawsStatement := by
  intro W P ε N1 k S _ _ hS j hj t ht
  have hloop := hS.loop
  have hc := hS.c
  have hd := hS.d
  obtain ⟨_, hlaws, _, _⟩ := hloop.1 j hj
  obtain ⟨_, _, hΘ', hΩ'⟩ := hlaws t ht
  obtain ⟨_, hct⟩ := hc j hj
  obtain ⟨hζφ, _, _, _, _, _, _, _, _, hΘneg, _⟩ := hct t ht
  have hσ : 0 < S.sigma (j - 1) := hd.2.2.2.2.2 (j - 1)
  have hNne : N P N1 j ≠ 0 := N_ne_zero hd hj
  have hσne : S.sigma (j - 1) ≠ 0 := hσ.ne'
  have hΘne : S.Theta j t ≠ 0 := hΘneg.ne
  have hPne : S.Pamp j t ≠ 0 := by change -S.Theta j t ≠ 0; exact neg_ne_zero.2 hΘne
  have hj0 : j ≠ 0 := by omega
  have hnum := numerator S P N1 k hj t hζφ
  have hz0 := Skeleton.StageAux.ReadoutAlong.readout_zeta_one_of_tilt hζφ
  have hA : S.Aamp P N1 j t = N P N1 j * ‖S.zeta j t‖ * S.Pamp j t := by
    unfold SkeletonReadout.Aamp; rw [ite_eq_right hj0]
  have hP : S.Pamp j t = -S.Theta j t := rfl
  have h1 : S.acoef P N1 k j t = S.calG P N1 k j t / (N P N1 j * ‖S.zeta j t‖) := by
    unfold SkeletonReadout.acoef
    rw [hnum]
    by_cases hz : ‖S.zeta j t‖ = 0
    · rw [hz]; simp
    · field_simp
  have h2 : S.bcoef P N1 j t = N P N1 j * ‖S.zeta j t‖ * Real.sin (S.phi j t) := by
    unfold SkeletonReadout.bcoef
    rw [hz0]; ring
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_⟩
  · refine hΩ'.congr_deriv ?_
    rw [h2, hA, hP]; ring
  · have hPd : HasDerivWithinAt (S.Pamp j) (-(S.acoef P N1 k j t * S.Omega j t)) (S.Iwin j) t := by
      have hfun : S.Pamp j = fun s ↦ -S.Theta j s := rfl
      rw [hfun]
      exact hΘ'.neg
    refine (hPd.log hPne).congr_deriv ?_
    rw [h1, hA]
    by_cases hz : ‖S.zeta j t‖ = 0
    · rw [hz]; simp
    · field_simp
  · have hfun : S.slope j = fun s ↦ S.Omega j s / S.Theta j s := rfl
    rw [hfun]
    refine (hΩ'.div hΘ' hΘne).congr_deriv ?_
    field_simp
  · refine hΘ'.congr_deriv ?_
    unfold SkeletonReadout.ahat SkeletonReadout.OmegaHat
    rw [h1]
    by_cases hz : ‖S.zeta j t‖ = 0
    · rw [hz]; simp
    · field_simp
  · have hfun : S.OmegaHat P N1 j = fun s ↦ S.sigma (j - 1) * S.Omega j s / N P N1 j := rfl
    rw [hfun]
    refine ((hΩ'.const_mul (S.sigma (j - 1))).div_const (N P N1 j)).congr_deriv ?_
    unfold SkeletonReadout.bhat SkeletonReadout.bcoef
    field_simp

end StageAnalysis
end AffineCore
