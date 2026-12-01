/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.Transfer
import PDE.Analysis.Calculus.FaaDiBrunoBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Lemma 4.19 (ii): `sin` and `cos` of a controlled angle

If the derivatives of order `1 ≤ k ≤ n` of a smooth angle `φ` are at most `C_k P^k`, then `sin φ`
and `cos φ` are `P`-controlled with size `1` and constants `C'` (`SinCosControlStatement.proof`).
The constants are the Bell-type sums `bellSeq C` over ordered partitions: Mathlib's Faà di Bruno
formula (`iteratedDerivWithin_comp_eq_sum_orderedFinpartition`) writes each derivative of `sin φ`
or `cos φ` as a sum over ordered partitions, and the derivatives of `sin` and `cos` are at most `1`.
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace TimeRegularity

open Ladders

namespace SinCosControlStatement

/-- The constants `∑_c ∏_j C_{|c_j|}` over the ordered partitions `c` of `k`. -/
def bellSeq (C : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ c : OrderedFinpartition k, ∏ j, C (c.partSize j)

/-- `bellSeq` of a constant sequence is a constant sequence. -/
private theorem isConstSeq_bellSeq {C : ℕ → ℝ} (hC : IsConstSeq C) : IsConstSeq (bellSeq C) := by
  intro k
  have hterm : ∀ c : OrderedFinpartition k, 1 ≤ ∏ j, C (c.partSize j) := fun c ↦
    calc (1 : ℝ) = ∏ _j : Fin c.length, (1 : ℝ) := Finset.prod_const_one.symm
      _ ≤ ∏ j, C (c.partSize j) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j _ ↦ hC (c.partSize j)
  have hnonneg : ∀ c ∈ (Finset.univ : Finset (OrderedFinpartition k)),
      0 ≤ ∏ j, C (c.partSize j) := fun c _ ↦ zero_le_one.trans (hterm c)
  exact (hterm (OrderedFinpartition.atomic k)).trans
    (Finset.single_le_sum hnonneg (Finset.mem_univ (OrderedFinpartition.atomic k)))

/-- Faà di Bruno bound: if `g` is smooth with every derivative at most `1` and `φ` has
`|φ^(k)| ≤ C_k P^k` for `1 ≤ k ≤ n`, then `g ∘ φ` is `P`-controlled to order `n` with size `1` and
constants `bellSeq C`. -/
private theorem isPiControlled_comp {C : ℕ → ℝ} {n : ℕ} {t₁ T P : ℝ} {phi g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg_le : ∀ (r : ℕ) (x : ℝ), |iteratedDeriv r g x| ≤ 1)
    (hphi : ContDiffOn ℝ ∞ phi (Ico t₁ T))
    (hb : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ t ∈ Ico t₁ T,
      ‖iteratedDerivWithin k phi (Ico t₁ T) t‖ ≤ C k * P ^ k) :
    IsPiControlled (bellSeq C) n t₁ T (fun t ↦ g (phi t)) 1 P := by
  refine ⟨hg.comp_contDiffOn hphi, ?_⟩
  intro k hk t ht
  have hfdb : iteratedDerivWithin k (fun t ↦ g (phi t)) (Ico t₁ T) t =
      ∑ c : OrderedFinpartition k, iteratedDerivWithin c.length g univ (phi t) *
        ∏ j, iteratedDerivWithin (c.partSize j) phi (Ico t₁ T) t :=
    iteratedDerivWithin_comp_eq_sum_orderedFinpartition hg.contDiffAt.contDiffWithinAt
      (hphi t ht) uniqueDiffOn_univ (uniqueDiffOn_Ico t₁ T) ht (mapsTo_univ _ _)
      (by exact_mod_cast le_top)
  rw [hfdb, Real.norm_eq_abs, mul_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ c : OrderedFinpartition k, |iteratedDerivWithin c.length g univ (phi t) *
          ∏ j, iteratedDerivWithin (c.partSize j) phi (Ico t₁ T) t|
      ≤ ∑ c : OrderedFinpartition k, (∏ j, C (c.partSize j)) * P ^ k := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [abs_mul, Finset.abs_prod]
        have hout : |iteratedDerivWithin c.length g univ (phi t)| ≤ 1 := by cas
        have hin : ∏ j, |iteratedDerivWithin (c.partSize j) phi (Ico t₁ T) t| ≤
            (∏ j, C (c.partSize j)) * P ^ k :=
          calc ∏ j, |iteratedDerivWithin (c.partSize j) phi (Ico t₁ T) t|
              ≤ ∏ j, (C (c.partSize j) * P ^ (c.partSize j)) :=
                Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ by
                  have h := hb (c.partSize j) (c.partSize_pos j) ((c.partSize_le j).trans hk) t ht
                  rwa [Real.norm_eq_abs] at h
            _ = (∏ j, C (c.partSize j)) * P ^ k := by
                rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, PDE.Analysis.sum_partSize]
        calc |iteratedDerivWithin c.length g univ (phi t)| *
              ∏ j, |iteratedDerivWithin (c.partSize j) phi (Ico t₁ T) t|
            ≤ 1 * ((∏ j, C (c.partSize j)) * P ^ k) :=
              mul_le_mul hout hin (Finset.prod_nonneg fun j _ ↦ abs_nonneg _) zero_le_one
          _ = (∏ j, C (c.partSize j)) * P ^ k := one_mul _
    _ = bellSeq C k * P ^ k := by rw [bellSeq, Finset.sum_mul]

end SinCosControlStatement

open TimeRegularity.SinCosControlStatement in
/-- Lemma 4.19 (ii), with `C' = bellSeq C`. -/
theorem SinCosControlStatement.proof : SinCosControlStatement := by
  intro C hC
  refine ⟨bellSeq C, isConstSeq_bellSeq hC, ?_⟩
  intro n t₁ T P phi hphi hb
  exact ⟨isPiControlled_comp Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one hphi hb,
    isPiControlled_comp Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one hphi hb⟩

end TimeRegularity

end AffineCore
