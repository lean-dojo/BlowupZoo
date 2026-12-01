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
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Gauge.Construction.TimeRegularity.TransferWindows
import BoussinesqBlowup.ReducedSystem.Prufer
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
# Lemma 4.1 (vi): the relative tilt and the blend angle

We prove `RelTiltLawsStatement`: the relative tilt `ϑ_m` moves at `-E1 - Ω_{m-1} sin^2 ϑ_m`,
`log ‖ζ_m‖` at `E2 + Ω_{m-1} sin ϑ_m cos ϑ_m`, `E1` factors through `sin ϑ_m`, and during the blend
the angle of layer `m - 1` moves at the blend weight times its own term plus `Fblend`.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace StageAnalysis

namespace RelTiltLawsStatement

/-- Under the facts of Lemma S the ramp of an older layer `1 ≤ i < n` is `1` on the window of layer
`n`. -/
private theorem ramp_one {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {i n : ℕ}
    (hi : 1 ≤ i) (hin : i < n) {t : ℝ} (ht : t ∈ S.Iwin n) : S.ramp P N1 k i t = 1 := by
  have hti : t ∈ S.Iwin i := TimeRegularity.TransferAux.transfer_Iwin_subset_Iwin hS hi hin.le ht
  apply hS.ramp_eq_one hi hti
  have hrampA := hS.ramp_inside_growth hi
  obtain ⟨_, h2, h3, h4, _⟩ := hS.times_chain hi
  have := AffineCore.TimeRegularity.SizesZ2Closed.tIn_mono hS (q := i + 1)
      (l := n) (by omega) (by omega)
  linarith [ht.1]

/-- The blend window of a stage lies inside the window of its layer. -/
private theorem Blwin_sub {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    S.Blwin m ⊆ S.Iwin m := by
  intro t ht
  obtain ⟨h1, _, h3, _, h5, _⟩ := hS.times_chain hm
  exact ⟨h1.le.trans ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩

/-- `sin(a - b) cos a - cos(a - b) sin a = -sin b`. -/
private theorem sin_shift (a b : ℝ) :
    Real.sin (a - b) * Real.cos a - Real.cos (a - b) * Real.sin a = -Real.sin b := by
  rw [Real.sin_sub, Real.cos_sub]
  linear_combination (-Real.sin b) * Real.sin_sq_add_cos_sq a

end RelTiltLawsStatement

open StageAnalysis.RelTiltLawsStatement in
/-- For every readout with the facts of Lemma S that satisfies parts (i) to (v) of Lemma 4.1, part
(vi) holds. -/
theorem RelTiltLawsStatement.proof : RelTiltLawsStatement := by
  intro W P ε N1 k S _ _ hS _ hii _ hiv _ m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hsub : S.Iwin (n + 2) ⊆ S.Iwin (n + 1) :=
    TimeRegularity.TransferAux.transfer_Iwin_subset_Iwin hS (by omega) (by omega)
  have hdec : ∀ t ∈ S.Iwin (n + 2),
      S.SigmaK P N1 k (n + 2) t - S.SigmaK P N1 k (n + 1) t =
        S.E1 (n + 2) t + S.Omega (n + 1) t * Real.sin (S.vartheta (n + 2) t) ^ 2 ∧
      S.rhoDotExpr P N1 k (n + 2) t =
        S.E2 (n + 2) t + S.Omega (n + 1) t * Real.sin (S.vartheta (n + 2) t) *
          Real.cos (S.vartheta (n + 2) t) := by
    intro t ht
    have hw : ∀ i ∈ Finset.Ico 1 (n + 2), S.ramp P N1 k i t = 1 := fun i hi ↦
      ramp_one hS (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2 ht
    have hw' : ∀ i ∈ Finset.Ico 1 (n + 1), S.ramp P N1 k i t = 1 := fun i hi ↦
      hw i (Finset.Ico_subset_Ico_right (by omega) hi)
    have hθ : S.thetaPair (n + 1) (n + 2) t = S.vartheta (n + 2) t := rfl
    have hIcc : Finset.Ico 1 (n + 1) = Finset.Icc 1 (n + 2 - 2) := by rfl
    constructor
    · unfold SkeletonReadout.SigmaK SkeletonReadout.E1
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), hw (n + 1) (by simp), hθ, ← hIcc]
      have h21 : n + 2 - 1 = n + 1 := by omega
      simp only [h21]
      have hsplit : ∑ i ∈ Finset.Ico 1 (n + 1),
          S.ramp P N1 k i t * S.Omega i t * Real.sin (S.thetaPair i (n + 2) t) ^ 2 =
          ∑ i ∈ Finset.Ico 1 (n + 1), S.Omega i t * Real.sin (S.thetaPair i (n + 2) t) ^ 2 := by
        refine Finset.sum_congr rfl (fun i hi ↦ ?_)
        rw [hw' i hi]; ring
      have hsplit' : ∑ i ∈ Finset.Ico 1 (n + 1),
          S.ramp P N1 k i t * S.Omega i t * Real.sin (S.thetaPair i (n + 1) t) ^ 2 =
          ∑ i ∈ Finset.Ico 1 (n + 1), S.Omega i t * Real.sin (S.thetaPair i (n + 1) t) ^ 2 := by
        refine Finset.sum_congr rfl (fun i hi ↦ ?_)
        rw [hw' i hi]; ring
      have hR : ∑ i ∈ Finset.Ico 1 (n + 1), S.Omega i t *
            (Real.sin (S.thetaPair i (n + 2) t) ^ 2 - Real.sin (S.thetaPair i (n + 1) t) ^ 2) =
          ∑ i ∈ Finset.Ico 1 (n + 1), S.Omega i t * Real.sin (S.thetaPair i (n + 2) t) ^ 2 -
            ∑ i ∈ Finset.Ico 1 (n + 1), S.Omega i t * Real.sin (S.thetaPair i (n + 1) t) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ ↦ by ring)
      rw [hsplit, hsplit', hR]
      ring
    · unfold SkeletonReadout.rhoDotExpr SkeletonReadout.E2
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), hw (n + 1) (by simp), hθ, ← hIcc]
      have : ∑ i ∈ Finset.Ico 1 (n + 1), S.ramp P N1 k i t * S.Omega i t *
            Real.sin (S.thetaPair i (n + 2) t) * Real.cos (S.thetaPair i (n + 2) t) =
          ∑ i ∈ Finset.Ico 1 (n + 1),
            S.Omega i t * Real.sin (S.thetaPair i (n + 2) t) *
              Real.cos (S.thetaPair i (n + 2) t) := by
        refine Finset.sum_congr rfl (fun i hi ↦ ?_)
        rw [hw' i hi]; ring
      rw [this]
      ring
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨hdec1, hdec2⟩ := hdec t ht
    have hφ2 := (hii.1 (n + 2) (by omega) t ht).2
    have hφ1 := ((hii.1 (n + 1) (by omega) t (hsub ht)).2).mono hsub
    have hρ := (hii.1 (n + 2) (by omega) t ht).1
    refine ⟨?_, ?_, ?_⟩
    · have hfun : S.vartheta (n + 2) = fun s ↦ S.phi (n + 2) s - S.phi (n + 1) s := by rfl
      have key : HasDerivWithinAt (fun s ↦ S.phi (n + 2) s - S.phi (n + 1) s)
          (-S.E1 (n + 2) t - S.Omega (n + 2 - 1) t * Real.sin (S.vartheta (n + 2) t) ^ 2)
          (S.Iwin (n + 2)) t := by
        refine (hφ2.sub hφ1).congr_deriv ?_
        rw [show n + 2 - 1 = n + 1 by omega]
        linear_combination (-1 : ℝ) * hdec1
      rw [hfun]
      exact key
    · refine hρ.congr_deriv ?_
      rw [show n + 2 - 1 = n + 1 by omega]
      exact hdec2
    · unfold SkeletonReadout.E1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [ReducedSystem.prufer_unique_aux2]
      have : S.thetaPair i (n + 2) t - S.thetaPair i (n + 2 - 1) t = S.vartheta (n + 2) t := by
        unfold SkeletonReadout.thetaPair SkeletonReadout.vartheta
        ring
      rw [this]
      ring
  · intro t htB
    have hm1 : 1 ≤ n + 2 := by omega
    have ht : t ∈ S.Iwin (n + 2) := Blwin_sub hS hm1 htB
    have ht1 : t ∈ S.Iwin (n + 1) := hsub ht
    obtain ⟨hdec1, hdec2⟩ := hdec t ht
    have hφ1 := ((hii.1 (n + 1) (by omega) t ht1).2).mono hsub
    obtain ⟨_, hblend, _⟩ := hS.loop.2.2 (n + 2) hm1
    have hψ := hblend t htB
    have hF1 := (hiv.1 (n + 1) (by omega) t ht1).2.1
    have hF2 := (hiv.1 (n + 2) (by omega) t ht).2.1
    have hcos2 : Real.cos (S.phi (n + 2) t) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo (abs_lt.1 (hS.zeta_polar hm1 ht).2)).ne'
    have hcos1 : Real.cos (S.phi (n + 1) t) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo (abs_lt.1 (hS.zeta_polar (by omega) ht1).2)).ne'
    have hshift : Real.sin (S.vartheta (n + 2) t) * Real.cos (S.phi (n + 2) t) -
        Real.cos (S.vartheta (n + 2) t) * Real.sin (S.phi (n + 2) t) =
          -Real.sin (S.phi (n + 1) t) := by
      have : S.vartheta (n + 2) t = S.phi (n + 2) t - S.phi (n + 1) t := by rfl
      rw [this]
      exact sin_shift _ _
    refine hφ1.congr_deriv ?_
    rw [show n + 2 - 1 = n + 1 by omega] at hψ ⊢
    unfold SkeletonReadout.Fblend SkeletonReadout.E3
    rw [show n + 2 - 1 = n + 1 by omega, hψ, hF1, hF2, hdec2, Real.tan_eq_sin_div_cos,
      Real.tan_eq_sin_div_cos]
    have hE1 : S.E1 (n + 2) t = S.SigmaK P N1 k (n + 2) t - S.SigmaK P N1 k (n + 1) t -
        S.Omega (n + 1) t * Real.sin (S.vartheta (n + 2) t) ^ 2 := by linarith [hdec1]
    rw [hE1]
    field_simp
    linear_combination (S.etaBlend P N1 k (n + 2) t * S.Omega (n + 1) t *
      Real.sin (S.vartheta (n + 2) t) * Real.cos (S.phi (n + 1) t)) * hshift

end StageAnalysis
end AffineCore
