/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Proofs.TimeRegularity.PairAngleSizes

public import AffineCore.Skeleton.Statement.StageAnalysis.OldStrain
import AffineCore.Framework.ODE.Along
import AffineCore.Framework.ODE.Solution
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Proofs.StageAnalysis.TiltRates
import CAS.CEGA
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Lemma 4.13 (a): the tilts of the older layers

We prove Lemma 4.13 (a) on the family readouts, `oldStrainAngles_familyReadout`: during a later
stage, every older layer keeps a negative tilt `phi j` in a window proportional to the tilt scale of
the next layer, and the base angle `psi` stays within `1 ± ε` of `s*`. The first layer is turned
only by the stirring, so `arcsin (ehat 0 0) + psi` is constant along any solution
(`arcsin_ehat_add_psi_eq`), and the angles between layers telescope into the relative tilts
`vartheta`. `oldStrainAngles_of_windows` does the arithmetic on a readout once these facts are in
place.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace OldStrainMains

open StageAnalysis Skeleton.StageAux
/-- No strain acts on the first layer: its strain sum is `0`. -/
private theorem sigmaIdx_zero {m : ℕ} (eta : ℝ → ℝ) (P : Planting (m + 1)) (t : ℝ)
    (y : StageState (m + 1)) :
    Readings.SigmaIdx eta P t y (0 : Fin (m + 1)) = 0 := by
  unfold Readings.SigmaIdx
  refine Finset.sum_eq_zero (fun k _ ↦ ?_)
  rw [ite_eq_right (Fin.not_lt_zero k)]

/-- Along a solution of a stage field, `arcsin (ehat 0 0) + psi` has zero derivative wherever the
first covector points upward. -/
private theorem hasDerivAt_arcsin_ehat_add_psi {m : ℕ} {eta : ℝ → ℝ} {P : Planting (m + 1)}
    {u : ℝ → StageState (m + 1) → ℝ} {U : Set (StageState (m + 1))} {a b : ℝ}
    {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
    (hζ2 : 0 < Readings.zeta P (x t) 0 1) :
    HasDerivAt (fun s ↦ Real.arcsin (Readings.ehat P (x s) 0 0) + (x s).psi) 0 t := by
  have h := (Along.hasDerivAt_tilt hx ht 0 hζ2).add (Along.hasDerivAt_psi hx ht)
  refine h.congr_deriv ?_
  rw [sigmaIdx_zero]
  ring

/-- Along a solution on `[a, b]` with the first covector nonzero and upward inside, the sum
`arcsin (ehat 0 0) + psi` keeps its initial value. -/
private theorem arcsin_ehat_add_psi_eq {m : ℕ} {eta : ℝ → ℝ} {P : Planting (m + 1)}
    {u : ℝ → StageState (m + 1) → ℝ} {U : Set (StageState (m + 1))} {a b : ℝ}
    {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x)
    (hζ : ∀ s ∈ Icc a b, Readings.zeta P (x s) 0 ≠ 0)
    (hζ2 : ∀ s ∈ Ioo a b, 0 < Readings.zeta P (x s) 0 1) :
    ∀ s ∈ Icc a b, Real.arcsin (Readings.ehat P (x s) 0 0) + (x s).psi =
      Real.arcsin (Readings.ehat P (x a) 0 0) + (x a).psi :=
  ODE.eq_of_hasDerivAt_zero ((Along.continuousOn_tilt hx 0 hζ).add (Along.continuousOn_psi hx))
    (fun s hs ↦ hasDerivAt_arcsin_ehat_add_psi hx hs (hζ2 s hs))

/-- The arithmetic of Lemma 4.13 (a) on a readout: from the windows on the relative tilts and on the
tilt of layer `m - 1`, every older layer `j ≤ m - 2` has
`phi j = phi (m - 1) - thetaPair j (m - 1) < 0` with `-phi j` in
`[clo sc (j + 1) - δφ, 3/2 chi sc (j + 1)]`, and `psi` lies within `1 ± ε` of `s*`. -/
private theorem oldStrainAngles_of_windows (S : SkeletonReadout) (sc : ℕ → ℝ) {m : ℕ} (hm : 2 ≤ m)
    (t : ℝ) (ε εs clo chi sStar δφ : ℝ)
    (hchi : 2 ≤ chi) (hεs : 0 ≤ εs) (hε4 : ε ≤ 1 / 4)
    (hsc : ∀ l : ℕ, 1 ≤ l → l ≤ m → 0 ≤ sc l) (hs1 : sc 1 = sStar)
    (hlo : ∀ l : ℕ, 2 ≤ l → l ≤ m - 1 → clo * sc l ≤ S.vartheta l t)
    (hhi : ∀ l : ℕ, 2 ≤ l → l ≤ m → S.vartheta l t ≤ chi * sc l)
    (hnn : 0 ≤ S.vartheta m t)
    (htail : ∀ j n : ℕ, 1 ≤ j → j ≤ n → n ≤ m → (∑ l ∈ Finset.Ioc j n, sc l) ≤ εs * sc j)
    (hs2 : chi * sc 2 ≤ εs * sStar)
    (h01 : S.thetaPair 0 1 t = sStar)
    (hφ : |S.phi (m - 1) t| ≤ δφ) (hδφ : δφ ≤ 2 * εs * sStar) (D : ℝ) (hDlo : D ≤ clo / 2)
    (hDhi : D ≤ chi / 4) (hδφ' : ∀ kk : ℕ, 1 ≤ kk → kk ≤ m - 2 → δφ ≤ D * sc (kk + 1))
    (hscpos : ∀ l : ℕ, 2 ≤ l → l ≤ m → 0 < sc l) (hclo' : 0 < clo)
    (hθ0 : 3 / 2 * εs ≤ ε) (hψ : 7 / 2 * εs ≤ ε) :
    (∀ i j : ℕ, i < j → j ≤ m → S.thetaPair i j t = ∑ l ∈ Finset.Ioc i j, S.vartheta l t) ∧
    (∀ i j : ℕ, 1 ≤ i → i < j → j ≤ m → ¬(i = m - 1 ∧ j = m) →
      clo * sc (i + 1) ≤ S.thetaPair i j t ∧ S.thetaPair i j t ≤ chi * (1 + ε) * sc (i + 1)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ m → sStar ≤ S.thetaPair 0 j t ∧ S.thetaPair 0 j t ≤ (1 + ε) * sStar) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ m - 2 →
      S.phi j t = S.phi (m - 1) t - S.thetaPair j (m - 1) t ∧ S.phi j t < 0 ∧
      clo * sc (j + 1) - δφ ≤ -S.phi j t ∧ -S.phi j t ≤ (3 / 2 * chi) * sc (j + 1)) ∧
    (1 - ε) * sStar ≤ S.psi t ∧ S.psi t ≤ (1 + ε) * sStar := by
  have hεsε : εs ≤ ε := by linarith
  have hclo : 0 ≤ clo := by positivity
  have hvnn : ∀ l : ℕ, 2 ≤ l → l ≤ m → 0 ≤ S.vartheta l t := by
    intro l hl hlm
    rcases Nat.lt_or_ge l m with h | h
    · exact le_trans (mul_nonneg hclo (hsc l (by omega) hlm)) (hlo l hl (by omega))
    · have : l = m := by omega
      rw [this]; exact hnn
  have hchi0 : 0 ≤ chi := by linarith
  have c2s : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ m → ¬(i = m - 1 ∧ j = m) →
      clo * sc (i + 1) ≤ S.thetaPair i j t ∧ S.thetaPair i j t ≤ chi * (1 + εs) * sc (i + 1) := by
    intro i j hi hij hjm hne
    rw [TimeRegularity.SizesZ7Closed.thetaPair_eq_sum S i j hij.le t]
    have hmem : i + 1 ∈ Finset.Ioc i j := by simp [Finset.mem_Ioc]; omega
    have hsplit : Finset.Ioc i j = insert (i + 1) (Finset.Ioc (i + 1) j) := by grind
    have hnot : i + 1 ∉ Finset.Ioc (i + 1) j := by simp
    constructor
    · have hi1 : i + 1 ≤ m - 1 := by omega
      refine le_trans (hlo (i + 1) (by omega) hi1) ?_
      exact Finset.single_le_sum (fun l hl ↦ hvnn l (by simp [Finset.mem_Ioc] at hl; omega)
        (by simp [Finset.mem_Ioc] at hl; omega)) hmem
    · rw [hsplit, Finset.sum_insert hnot]
      have h1 : S.vartheta (i + 1) t ≤ chi * sc (i + 1) := hhi _ (by omega) (by omega)
      have h2 : ∑ l ∈ Finset.Ioc (i + 1) j, S.vartheta l t ≤
          chi * ∑ l ∈ Finset.Ioc (i + 1) j, sc l := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun l hl ↦ hhi l (by simp [Finset.mem_Ioc] at hl; omega)
          (by simp [Finset.mem_Ioc] at hl; omega))
      have h3 := htail (i + 1) j (by omega) (by omega) hjm
      have h4 : chi * ∑ l ∈ Finset.Ioc (i + 1) j, sc l ≤ chi * (εs * sc (i + 1)) :=
        mul_le_mul_of_nonneg_left h3 hchi0
      nlinarith
  have c2 : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ m → ¬(i = m - 1 ∧ j = m) →
      clo * sc (i + 1) ≤ S.thetaPair i j t ∧ S.thetaPair i j t ≤ chi * (1 + ε) * sc (i + 1) := by
    intro i j hi hij hjm hne
    obtain ⟨h1, h2⟩ := c2s i j hi hij hjm hne
    have h5 : chi * (1 + εs) * sc (i + 1) ≤ chi * (1 + ε) * sc (i + 1) := by
      have hs := hsc (i + 1) (by omega) (by omega)
      have : chi * (1 + εs) ≤ chi * (1 + ε) := mul_le_mul_of_nonneg_left (by linarith) hchi0
      exact mul_le_mul_of_nonneg_right this hs
    exact ⟨h1, h2.trans h5⟩
  have c3 : ∀ j : ℕ, 1 ≤ j → j ≤ m → sStar ≤ S.thetaPair 0 j t ∧
      S.thetaPair 0 j t ≤ (1 + ε) * sStar := by
    intro j hj hjm
    have hsum : S.thetaPair 0 j t = sStar + ∑ q ∈ Finset.Icc 2 j, S.vartheta q t := by
      rw [TimeRegularity.SizesZ7Closed.thetaPair_eq_sum S 0 j (by omega) t, ← h01,
        TimeRegularity.SizesZ7Closed.thetaPair_eq_sum S 0 1 (by omega) t]
      have h1 : Finset.Ioc 0 1 = {1} := by decide
      have hsplit : Finset.Ioc 0 j = insert 1 (Finset.Icc 2 j) := by
        ext q; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot : (1 : ℕ) ∉ Finset.Icc 2 j := by simp
      rw [hsplit, Finset.sum_insert hnot, h1, Finset.sum_singleton]
    have hnn' : 0 ≤ ∑ q ∈ Finset.Icc 2 j, S.vartheta q t :=
      Finset.sum_nonneg (fun q hq ↦ hvnn q (by simp [Finset.mem_Icc] at hq; omega)
        (by simp [Finset.mem_Icc] at hq; omega))
    have hup : ∑ q ∈ Finset.Icc 2 j, S.vartheta q t ≤ 3 / 2 * εs * sStar := by
      rcases Nat.lt_or_ge j 2 with hj2 | hj2
      · have : Finset.Icc 2 j = ∅ := by ext q; simp; omega
        rw [this, Finset.sum_empty]
        have : 0 ≤ εs * sStar := by nlinarith [hsc 2 (by omega) hm, hs2]
        nlinarith
      · have hsplit : Finset.Icc 2 j = insert 2 (Finset.Ioc 2 j) := by grind
        have hnot : (2 : ℕ) ∉ Finset.Ioc 2 j := by simp
        rw [hsplit, Finset.sum_insert hnot]
        have h1 : S.vartheta 2 t ≤ chi * sc 2 := hhi 2 le_rfl hm
        have h2 : ∑ l ∈ Finset.Ioc 2 j, S.vartheta l t ≤ chi * ∑ l ∈ Finset.Ioc 2 j, sc l := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun l hl ↦ hhi l (by simp [Finset.mem_Ioc] at hl; omega)
            (by simp [Finset.mem_Ioc] at hl; omega))
        have h3 := htail 2 j (by omega) hj2 hjm
        have h4 : chi * ∑ l ∈ Finset.Ioc 2 j, sc l ≤ chi * (εs * sc 2) :=
          mul_le_mul_of_nonneg_left h3 hchi0
        have h5 : εs * (chi * sc 2) ≤ εs * (εs * sStar) := mul_le_mul_of_nonneg_left hs2 hεs
        have h7 : 0 ≤ εs * sStar := by nlinarith [hsc 2 (by omega) hm]
        nlinarith
    refine ⟨by linarith, ?_⟩
    have : 3 / 2 * εs * sStar ≤ ε * sStar := by
      have h7 : 0 ≤ sStar := by rw [← hs1]; exact hsc 1 le_rfl (by omega)
      nlinarith
    linarith
  refine
      ⟨fun i j hij _ ↦ TimeRegularity.SizesZ7Closed.thetaPair_eq_sum S i j hij.le t, c2, c3, ?_, ?_⟩
  · intro j hj hjm
    have heq : S.phi j t = S.phi (m - 1) t - S.thetaPair j (m - 1) t := by
      unfold SkeletonReadout.thetaPair
      rw [StageAnalysis.TiltRatesStatement.tilt_eq S hj,
          StageAnalysis.TiltRatesStatement.tilt_eq S (by omega)]
      ring
    obtain ⟨hθlo, hθhi⟩ := c2s j (m - 1) hj (by omega) (by omega) (by omega)
    obtain ⟨hφ1, hφ2⟩ := abs_le.1 hφ
    have hδ := hδφ' j hj hjm
    have hscj := hscpos (j + 1) (by omega) (by omega)
    have hDs : D * sc (j + 1) ≤ clo / 2 * sc (j + 1) := mul_le_mul_of_nonneg_right hDlo hscj.le
    have hDs' : D * sc (j + 1) ≤ chi / 4 * sc (j + 1) := mul_le_mul_of_nonneg_right hDhi hscj.le
    refine ⟨heq, ?_, by linarith, ?_⟩
    · rw [heq]
      have : 0 < clo / 2 * sc (j + 1) := by positivity
      linarith
    · rw [heq]
      have : chi * (1 + εs) * sc (j + 1) + chi / 4 * sc (j + 1) ≤ 3 / 2 * chi * sc (j + 1) := by
        nlinarith
      linarith
  · have hψeq : S.psi t = S.thetaPair 0 (m - 1) t - S.phi (m - 1) t := by
      unfold SkeletonReadout.thetaPair
      rw [StageAnalysis.TiltRatesStatement.tilt_eq S (by omega), Bridge.tilt_zero]
      ring
    obtain ⟨hθlo, _⟩ := c3 (m - 1) (by omega) (by omega)
    obtain ⟨hφ1, hφ2⟩ := abs_le.1 hφ
    have h7 : 0 ≤ sStar := by rw [← hs1]; exact hsc 1 le_rfl (by omega)
    have hup : S.thetaPair 0 (m - 1) t ≤ (1 + 3 / 2 * εs) * sStar := by
      have hsum : S.thetaPair 0 (m - 1) t = sStar + ∑ q ∈ Finset.Icc 2 (m - 1), S.vartheta q t := by
        rw [TimeRegularity.SizesZ7Closed.thetaPair_eq_sum S 0 (m - 1) (by omega) t, ← h01,
          TimeRegularity.SizesZ7Closed.thetaPair_eq_sum S 0 1 (by omega) t]
        have h1 : Finset.Ioc 0 1 = {1} := by decide
        have hsplit : Finset.Ioc 0 (m - 1) = insert 1 (Finset.Icc 2 (m - 1)) := by
          ext q; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]; omega
        have hnot : (1 : ℕ) ∉ Finset.Icc 2 (m - 1) := by simp
        rw [hsplit, Finset.sum_insert hnot, h1, Finset.sum_singleton]
      rcases Nat.lt_or_ge (m - 1) 2 with hj2 | hj2
      · have : Finset.Icc 2 (m - 1) = ∅ := by ext q; simp; omega
        rw [hsum, this, Finset.sum_empty]; nlinarith
      · have hsplit : Finset.Icc 2 (m - 1) = insert 2 (Finset.Ioc 2 (m - 1)) := by grind
        have hnot : (2 : ℕ) ∉ Finset.Ioc 2 (m - 1) := by simp
        rw [hsum, hsplit, Finset.sum_insert hnot]
        have h1 : S.vartheta 2 t ≤ chi * sc 2 := hhi 2 le_rfl (by omega)
        have h2 : ∑ l ∈ Finset.Ioc 2 (m - 1), S.vartheta l t ≤
            chi * ∑ l ∈ Finset.Ioc 2 (m - 1), sc l := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun l hl ↦ hhi l (by simp [Finset.mem_Ioc] at hl; omega)
            (by simp [Finset.mem_Ioc] at hl; omega))
        have h3 := htail 2 (m - 1) (by omega) hj2 (by omega)
        have h4 : chi * ∑ l ∈ Finset.Ioc 2 (m - 1), sc l ≤ chi * (εs * sc 2) :=
          mul_le_mul_of_nonneg_left h3 hchi0
        have h5 : εs * (chi * sc 2) ≤ εs * (εs * sStar) := mul_le_mul_of_nonneg_left hs2 hεs
        nlinarith
    rw [hψeq]
    have hlow : 2 * εs * sStar ≤ ε * sStar := by nlinarith [h7, hψ, hεs]
    have hupp : 7 / 2 * εs * sStar ≤ ε * sStar := mul_le_mul_of_nonneg_right hψ h7
    constructor
    · linarith [hθlo, hφ2, hδφ, hlow]
    · linarith [hup, hφ1, hδφ, hupp]

/-- With the stage times ordered and chained up to `m`, the first planting time is at most
`tIn m`. -/
private theorem tIn_one_le_tIn (S : SkeletonReadout) {m : ℕ} (hm : 1 ≤ m)
    (htimes : ∀ n : ℕ, 1 ≤ n → n < m →
      S.tIn n < S.tA n ∧ S.tA n < S.tOne n ∧ S.tOne n < S.tB n ∧ S.tB n = S.tIn (n + 1)) :
    S.tIn 1 ≤ S.tIn m := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hm with h | h
    · rw [← h]
    · have hn : 1 ≤ n := by omega
      obtain ⟨h1, h2, h3, h4⟩ := htimes n hn (Nat.lt_succ_self n)
      have := ih hn (fun n' h1' h2' ↦ htimes n' h1' (by omega))
      linarith

/-- Lemma 4.13 (a) on the family readout of layer `n + 1` with kick `lam`, up to `t'`, in standing
and under the dominations `3/2 ≤ kTheta0`, `7/2 ≤ kPsi` and `8 (Cphi + Cvth) εs ≤ cvth`. -/
theorem oldStrainAngles_familyReadout (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (hW : W.Valid) (hP : P.Admissible)
    (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl) (hεs : 0 < εs) (hSm : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma) (n : ℕ) (lam t' : ℝ)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam))
    (hdom1 : 3 / 2 ≤ L.kTheta0) (hdom2 : 7 / 2 ≤ L.kPsi)
    (hneg : 8 * (W.Cphi + W.Cvth) * εs ≤ W.cvth) :
    OldStrainAngles W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t' := by
  intro hm hJ hH hB t ht
  have hHs := hH.1
  have hTin : (Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1) =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n := by rfl
  have hTb : (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) =
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n := by rfl
  have hTin' : (Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1) =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin :=
    hTin.trans (Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n).1
  have hw : ∀ s ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1)) t',
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤ s ∧
        s ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n := fun s hs ↦
    ⟨hTin ▸ hs.1, hTb ▸ (hs.2.trans hJ.2.1)⟩
  have hσ : (Protocol.familyReadout W P N1 k (n + 1) lam).sigma =
      (Protocol.readout W P N1 k).sigma :=
    (Protocol.familyReadout_times W P N1 k (n + 1) lam).2.2.2.2.2.2
  have hsT : ∀ j : ℕ, (Protocol.familyReadout W P N1 k (n + 1) lam).sTilt P N1 k j =
      tiltAlong P N1 k (Protocol.readout W P N1 k).sigma j := fun j ↦ by rfl
  have hvp : ∀ j : ℕ, (Protocol.familyReadout W P N1 k (n + 1) lam).varpi P N1 k j =
      tiltAmpAlong P N1 k (Protocol.readout W P N1 k).sigma j := fun j ↦ by rfl
  have hB1 : BootBB1 W P ε N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t :=
    hB.1 t ht
  have hB2 := (hB.2 t ht).2.1
  unfold BootBB1 at hB1
  simp only [Nat.add_sub_cancel, hsT, hvp] at hB1 hB2
  obtain ⟨hφn, _, hϑ0, hϑhi, _⟩ := hB1
  have hclock : SchedClockLaw W P N1 (Protocol.readout W P N1 k).sigma (n + 1 - 1) := by
    rw [Nat.add_sub_cancel]
    refine ⟨hHs.sigma_zero, fun j hj hjn ↦ ⟨hHs.sigma_pos j (by omega), ?_⟩⟩
    exact hHs.clock_all j hj (by omega)
  obtain ⟨_, _, hS3, hS4, hS5, _⟩ := hsched (n + 1) hclock
  have hεsε : εs ≤ ε := hSm.epss_le_eps
  have hε4 : ε ≤ 1 / 4 := (hεle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hcv := hW.cvth_pos
  have hCv := hW.Cvth_gt
  have hcv23 := hW.cvth_lt
  have hs1 : tiltAlong P N1 k (Protocol.readout W P N1 k).sigma 1 = P.sStar := by rfl
  have hspos : ∀ l : ℕ, 2 ≤ l → l ≤ n + 1 →
      0 < tiltAlong P N1 k (Protocol.readout W P N1 k).sigma l := fun l hl hln ↦ (hS3.1 l hl hln).1
  have hsc : ∀ l : ℕ, 1 ≤ l → l ≤ n + 1 →
      0 ≤ tiltAlong P N1 k (Protocol.readout W P N1 k).sigma l := by
    intro l hl hln
    rcases Nat.lt_or_ge l 2 with h | h
    · have : l = 1 := by omega
      rw [this, hs1]; exact hP.sStar_pos.le
    · exact (hspos l h hln).le
  obtain ⟨hsn1pos, _, hϖeq, _, _, _, hϖs⟩ := hS3.1 (n + 1) (by omega) le_rfl
  have hs2 := (hS3.1 2 le_rfl (by omega)).2.2.2.2.2.1
  have hLpos := (hS5.1 (n + 1) (by omega) le_rfl).1
  have hϖpos : 0 < tiltAmpAlong P N1 k (Protocol.readout W P N1 k).sigma (n + 1) := by cas
  have hCC : 0 ≤ W.Cphi + W.Cvth := by
    by_contra hcon
    push Not at hcon
    have : 2 * (W.Cphi + W.Cvth) *
        tiltAmpAlong P N1 k (Protocol.readout W P N1 k).sigma (n + 1) < 0 := by
      nlinarith
    linarith [abs_nonneg ((Protocol.familyReadout W P N1 k (n + 1) lam).phi n t)]
  have hδφ : 2 * (W.Cphi + W.Cvth) * tiltAmpAlong P N1 k (Protocol.readout W P N1 k).sigma (n + 1) ≤
      2 * εs * P.sStar := by nlinarith [hϖs, hϖpos, hCv]
  have h01 : (Protocol.familyReadout W P N1 k (n + 1) lam).thetaPair 0 1 t = P.sStar := by
    have ht'b : t' ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
      have := hJ.2.1; rwa [hTb] at this
    have hx := hsol.mono le_rfl ht'b
    have hJ' : ∀ s ∈ Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin t',
        s ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1)) t' := fun s hs ↦
      ⟨by rw [hTin']; exact hs.1, hs.2⟩
    have hPeq : (Protocol.Readout.stageOut (Protocol.protocolData W.CS P N1 k) n).P =
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P :=
      (Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n).2.2.2.2.2.2
    have hzeta : ∀ s ∈ Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
        t',
        (Protocol.familyReadout W P N1 k (n + 1) lam).zeta 1 s =
          Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
            ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
                (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
                  lam s) 0 := by
      intro s hs
      have hz := Bridge.familyReadout_zeta_eq W P N1 k lam (hw s (hJ' s hs)) (0 : Fin (n + 1))
      rw [hPeq] at hz
      simpa only [Fin.val_zero, zero_add] using hz
    have htheta : ∀ s ∈ Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k)
        n).tin t',
        (Protocol.familyReadout W P N1 k (n + 1) lam).thetaPair 0 1 s =
          Real.arcsin (Readings.ehat (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1
              k) n).P
            ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
                (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
                  lam s) 0 0) +
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
                (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
                  lam s).psi := by
      intro s hs
      have hφ := Bridge.familyReadout_phi_eq W P N1 k lam (hw s (hJ' s hs)) (0 : Fin (n + 1))
      have hψ := Bridge.familyReadout_psi_eq W P N1 k lam (hw s (hJ' s hs))
      rw [hPeq] at hφ
      simp only [Fin.val_zero, zero_add] at hφ
      rw [Bridge.thetaPair_zero_succ, hφ, hψ]
    have hζ : ∀ s ∈ Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin t',
        Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
                lam s) 0 ≠ 0 := by
      intro s hs h0
      have hm := (hx.mem s hs) (0 : Fin (n + 1))
      have hth := ReadoutAlong.thresholds_protocolData W.CS P N1 k
      have := hm.2.1
      rw [h0, norm_zero] at this
      exact absurd this (not_lt.2 hth.len)
    have hζ2 : ∀ s ∈ Ioo (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin t',
        0 < Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
                lam s) 0 1 := by
      intro s hs
      have hsI : s ∈ Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
          t' :=
        Ioo_subset_Icc_self hs
      have h2 := ((hB.2 s (hJ' s hsI)).2.1 1 le_rfl (by omega)).2.2
      rw [hzeta s hsI] at h2
      exact lt_trans (by norm_num) h2
    have htI : t ∈ Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin t' :=
      ⟨by rw [← hTin']; exact ht.1, ht.2⟩
    have hconst := arcsin_ehat_add_psi_eq hx hζ hζ2 t htI
    have htinI : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin ∈
        Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin t' :=
      ⟨le_rfl, htI.1.trans htI.2⟩
    rw [htheta t htI, hconst, ← htheta _ htinI]
    have h1n := tIn_one_le_tIn (Protocol.familyReadout W P N1 k (n + 1) lam)
      (m := n + 1) (by omega) hHs.times
    have hv :=
      hHs.vartheta_one ((Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1)) ⟨h1n, le_rfl⟩
    rw [Bridge.vartheta_one, ← Bridge.thetaPair_zero_succ, hTin'] at hv
    exact hv
  have core := oldStrainAngles_of_windows (Protocol.familyReadout W P N1 k (n + 1) lam)
    (tiltAlong P N1 k (Protocol.readout W P N1 k).sigma) hm t ε εs
    (1 / 2 * W.cvth) (2 * W.Cvth) P.sStar
    (2 * (W.Cphi + W.Cvth) * tiltAmpAlong P N1 k (Protocol.readout W P N1 k).sigma (n + 1))
    (by linarith) hεs.le hε4 hsc hs1
  have core2 := core (fun l hl hln ↦ (hB2 l (by omega) (by omega)).1)
    (fun l hl hln ↦ by grind)
    hϑ0
  have core3 := core2 hS4 hs2 h01
  have hφn' : |(Protocol.familyReadout W P N1 k (n + 1) lam).phi (n + 1 - 1) t| ≤
      2 * (W.Cphi + W.Cvth) * tiltAmpAlong P N1 k (Protocol.readout W P N1 k).sigma (n + 1) := by
    grind
  have core4 := core3 hφn' hδφ (2 * (W.Cphi + W.Cvth) * εs) (by linarith) (by linarith)
  have core5 := core4
    (by
      intro kk hkk hkk2
      have hkk2' : kk ≤ n - 1 := by omega
      have hϖn : tiltAmpAlong P N1 k (Protocol.readout W P N1 k).sigma (n + 1) ≤
          εs * tiltAlong P N1 k (Protocol.readout W P N1 k).sigma n := by
        have := hS3.2.1 (n + 1) (by omega) le_rfl
        simpa only [Nat.add_sub_cancel] using this
      have hsn : tiltAlong P N1 k (Protocol.readout W P N1 k).sigma n ≤
          tiltAlong P N1 k (Protocol.readout W P N1 k).sigma (kk + 1) := by
        rcases Nat.lt_or_ge (kk + 1) n with h | h
        · have ht' := hS4 (kk + 1) n (by omega) h.le (by omega)
          have hmem : n ∈ Finset.Ioc (kk + 1) n := by simp [Finset.mem_Ioc]; omega
          have hle := Finset.single_le_sum
            (f := fun l ↦ tiltAlong P N1 k (Protocol.readout W P N1 k).sigma l)
            (fun l hl ↦ hsc l (by simp [Finset.mem_Ioc] at hl; omega)
              (by simp [Finset.mem_Ioc] at hl; omega)) hmem
          have hk1 := hsc (kk + 1) (by omega) (by omega)
          have : εs * tiltAlong P N1 k (Protocol.readout W P N1 k).sigma (kk + 1) ≤
              tiltAlong P N1 k (Protocol.readout W P N1 k).sigma (kk + 1) := by nlinarith
          exact le_trans (le_trans hle ht') this
        · have : kk + 1 = n := by omega
          rw [this]
      have h1 : tiltAmpAlong P N1 k (Protocol.readout W P N1 k).sigma (n + 1) ≤
          εs * tiltAlong P N1 k (Protocol.readout W P N1 k).sigma (kk + 1) :=
        hϖn.trans (mul_le_mul_of_nonneg_left hsn hεs.le)
      calc 2 * (W.Cphi + W.Cvth) * tiltAmpAlong P N1 k (Protocol.readout W P N1 k).sigma (n + 1)
          ≤ 2 * (W.Cphi + W.Cvth) *
              (εs * tiltAlong P N1 k (Protocol.readout W P N1 k).sigma (kk + 1)) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = 2 * (W.Cphi + W.Cvth) * εs *
              tiltAlong P N1 k (Protocol.readout W P N1 k).sigma (kk + 1) := by linarith)
  have hθ0' : 3 / 2 * εs ≤ ε := (mul_le_mul_of_nonneg_right hdom1 hεs.le).trans hSm.theta0_eps
  have hψ' : 7 / 2 * εs ≤ ε := (mul_le_mul_of_nonneg_right hdom2 hεs.le).trans hSm.psi_eps
  have hclo' : (0 : ℝ) < 1 / 2 * W.cvth := by positivity
  have hmain := core5 hspos hclo' hθ0' hψ'
  have h32 : 3 / 2 * (2 * W.Cvth) = 3 * W.Cvth := by ring
  simp only [h32] at hmain
  simpa only [Nat.add_sub_cancel, hsT, hvp] using hmain

end OldStrainMains
end StageAux
end Skeleton
end AffineCore
