/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Leaves.ConstsOfLetters
public import AffineCore.Skeleton.Framework.StageAux.OldStrainSteer
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Proofs.Leaves.SteerOlderLayersUpper
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.OldTerms.Windows
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The drift rate of the previous layer in the steer

During the steer the log length `rho` of the covector of the previous layer drifts at the rate
`rhoRatePrev`, a sum over the older layers of their vorticity bounds times the tilt bands between
them and the previous layer. In standing, `rhoRatePrev_le` bounds it by
`4 CW Cvth (1 + εs)/(1 - εs) σ_{j-2} s_{j-1}`: the tilt tails are dominated by their first term
(`tilt_tail_le`) and so is the mixed sum of clocks times tilts (`mixed_sum_le`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerRateBounds

open BoxesGeneric OldStrainSteer Leaves Protocol

/-- In standing the vorticity bound of the old layers is at most `2 CW`. -/
theorem omOldMax_ofLetters_le (d : LeafData) (hst : GenStanding d) :
    omOldMax d.cS.carried ≤ 2 * d.W.CW := by
  rw [hst.hcSeq]
  change max |d.W.cW / 2| |2 * d.W.CW| ≤ 2 * d.W.CW
  have h1 := hst.hW.cW_pos
  have h2 := hst.hW.cW_lt
  have h3 := hst.hW.CW_gt
  have h4 := hst.hW.vbar_gt
  refine max_le ?_ ?_
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]

/-- In standing the upper window of the old relative tilts is `2 Cvth`. -/
theorem vthOldHiA_ofLetters (d : LeafData) (hst : GenStanding d) :
    d.cS.carried.vthOldHiA = 2 * d.W.Cvth := by
  rw [hst.hcSeq]; rfl

/-- In standing the tilt facts `SchedS4` hold at layer `j + 1`. -/
private theorem sched_S4_rec (d : LeafData) (hst : GenStanding d) :
    SchedS4 d.epsS (d.S.sTilt d.P d.N1 d.k) (d.j + 1) :=
  ScheduleFacts.S4 hst.hschedF (RecoverGTop.clockLaw_of d hst hst.hCdef)

/-- In standing the facts `sched_S14` on clocks, tilts and rates hold at layer `j + 1`. -/
theorem sched_S14_rec (d : LeafData) (hst : GenStanding d) :
    sched_S14 d.P d.epsS d.N1 d.k d.S.sigma (d.S.sTilt d.P d.N1 d.k) (d.S.Gam d.P d.N1 d.k)
      (SkeletonReadout.Lam d.P d.N1 d.k) (d.j + 1) :=
  ScheduleFacts.S14 hst.hschedF (RecoverGTop.clockLaw_of d hst hst.hCdef)

/-- In standing, for `i + 2 ≤ j`, the tilt scales of the layers `i + 2, ..., j - 1` add up to at
most `εs s_{i+1}`. -/
private theorem tilt_tail_le (d : LeafData) (hst : GenStanding d) {i : ℕ} (hi : i + 2 ≤ d.j) :
    ∑ l ∈ Finset.Ioc (i + 1) (d.j - 1), tiltScaleAt d.pd l ≤ d.epsS * tiltScaleAt d.pd (i + 1) := by
  have h := SchedS4.tail (sched_S4_rec d hst) (j := i + 2) (n := d.j) (by omega) hi (by omega)
  rw [Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq] at h
  refine le_trans (le_of_eq ?_) h
  have : Finset.Ioc (i + 2) d.j = (Finset.Ioc (i + 1) (d.j - 1)).map ⟨fun l ↦ l + 1,
      add_left_injective 1⟩ := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hx; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩; exact ⟨by omega, by omega⟩
  rw [this, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq]

/-- In standing, for `j ≥ 2`, `(1 - εs) Σ_{k < j-1} σ_k s_{k+1} ≤ s_{j-1} σ_{j-2}`. -/
private theorem mixed_sum_le (d : LeafData) (hst : GenStanding d) (hj : 2 ≤ d.j) :
    (1 - d.epsS) * ∑ k ∈ Finset.range (d.j - 1), sigAt d.pd k * tiltScaleAt d.pd (k + 1) ≤
      tiltScaleAt d.pd (d.j - 1) * sigAt d.pd (d.j - 2) := by
  have h := ((sched_S14_rec d hst).1 (d.j + 1) (by omega) le_rfl).2.2.2.2.1
  have hsj : d.S.sTilt d.P d.N1 d.k (d.j + 1 - 1) = tiltScaleAt d.pd (d.j - 1) := by
    rw [show d.j + 1 - 1 = (d.j - 1) + 1 by omega,
        Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq]
  have hσj : d.S.sigma (d.j + 1 - 2) = sigAt d.pd (d.j - 2) := by
    rw [show d.j + 1 - 2 = (d.j - 2) + 1 by omega,
        Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq]
  rw [hsj, hσj] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [show d.j + 1 - 2 = d.j - 1 by omega]
  have : Finset.Icc 1 (d.j - 1) = (Finset.range (d.j - 1)).map ⟨fun k ↦ k + 1,
      add_left_injective 1⟩ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro hx; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨by omega, by omega⟩
  rw [this, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq,
      Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq]

/-- `rhoRatePrev` rewritten as a sum over `range (j + 1)`. -/
private theorem rhoRatePrev_eq_range (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) :
    rhoRatePrev c pd j = ∑ k ∈ Finset.range (j + 1), if k < j - 1 then
      omOldMax c.carried * |sigAt pd k| *
        ∑ l ∈ Finset.range (j + 1),
          (if k < l ∧ l ≤ j - 1 then c.carried.vthOldHiA * tiltScaleAt pd l
          else 0)
      else 0 := by
  unfold rhoRatePrev
  rw [Finset.sum_range (fun k ↦ if k < j - 1 then omOldMax c.carried * |sigAt pd k| *
    ∑ l ∈ Finset.range (j + 1), (if k < l ∧ l ≤ j - 1 then c.carried.vthOldHiA * tiltScaleAt pd l
      else 0) else 0)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (k < prevIdx j) ↔ (k.val < j - 1) := by rw [Fin.lt_def]; simp [prevIdx]
  simp only [hk]
  split_ifs
  · congr 1
    rw [Finset.sum_range (fun l ↦ if k.val < l ∧ l ≤ j - 1 then
      c.carried.vthOldHiA * tiltScaleAt pd l else 0)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl : (k < l ∧ l ≤ prevIdx j) ↔ (k.val < l.val ∧ l.val ≤ j - 1) := by rfl
    simp only [hl]
  · rfl

/-- For `k < j - 1`, the inner sum of `a s_l` over `k < l ≤ j - 1` is `a` times the sum over
`Ioc k (j - 1)`. -/
private theorem inner_sum_eq (pd : ProtocolData) (j k : ℕ) (a : ℝ) (hk : k < j - 1) :
    ∑ l ∈ Finset.range (j + 1), (if k < l ∧ l ≤ j - 1 then a * tiltScaleAt pd l else 0) =
      a * ∑ l ∈ Finset.Ioc k (j - 1), tiltScaleAt pd l := by
  rw [Finset.mul_sum, ← Finset.sum_filter]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  omega

/-- In standing the drift rate of the previous layer is at most
`4 CW Cvth (1 + εs)/(1 - εs) σ_{j-2} s_{j-1}`. -/
theorem rhoRatePrev_le (d : LeafData) (hst : GenStanding d) :
    rhoRatePrev d.cS d.pd d.j ≤
      4 * d.W.CW * d.W.Cvth * ((1 + d.epsS) / (1 - d.epsS)) * sigAt d.pd (d.j - 2) *
        tiltScaleAt d.pd (d.j - 1) := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hεs2 := hst.hsmall.epss_le_half
  have hCW : 0 ≤ d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCv : 0 ≤ d.W.Cvth := by linarith [hst.hW.Cvth_gt]
  have hσ0 : ∀ i : ℕ, i + 1 ≤ d.j → 0 ≤ sigAt d.pd i := fun i hi ↦ (hst.boxFacts.scales.sig i hi).le
  have hs0 : ∀ l : ℕ, l ≤ d.j → 0 ≤ tiltScaleAt d.pd l :=
    fun l hl ↦ (hst.boxFacts.scales.tilt l hl).le
  have hom := omOldMax_ofLetters_le d hst
  have hvt := vthOldHiA_ofLetters d hst
  have hfrac : 0 ≤ (1 + d.epsS) / (1 - d.epsS) := div_nonneg (by linarith) (by linarith)
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · rw [rhoRatePrev_eq_range]
    have : ∑ k ∈ Finset.range (d.j + 1), (if k < d.j - 1 then
        omOldMax d.cS.carried * |sigAt d.pd k| *
          ∑ l ∈ Finset.range (d.j + 1), (if k < l ∧ l ≤ d.j - 1 then
            d.cS.carried.vthOldHiA * tiltScaleAt d.pd l else 0) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right (by omega)]
    rw [this]
    have h1 : 0 ≤ sigAt d.pd (d.j - 2) := by rw [show d.j - 2 = 0 by omega]; exact hσ0 0 (by omega)
    have h2 : 0 ≤ tiltScaleAt d.pd (d.j - 1) := hs0 _ (by omega)
    positivity
  · rw [rhoRatePrev_eq_range]
    have hterm : ∀ k ∈ Finset.range (d.j + 1), (if k < d.j - 1 then
        omOldMax d.cS.carried * |sigAt d.pd k| *
          ∑ l ∈ Finset.range (d.j + 1), (if k < l ∧ l ≤ d.j - 1 then
            d.cS.carried.vthOldHiA * tiltScaleAt d.pd l else 0) else 0) ≤
        (if k < d.j - 1 then 4 * d.W.CW * d.W.Cvth * (1 + d.epsS) *
          (sigAt d.pd k * tiltScaleAt d.pd (k + 1)) else 0) := by
      intro k _
      by_cases hk : k < d.j - 1
      · rw [ite_eq_left hk, ite_eq_left hk, inner_sum_eq d.pd d.j k _ hk, hvt]
        have hσk : 0 ≤ sigAt d.pd k := hσ0 k (by omega)
        rw [abs_of_nonneg hσk]
        have hsplit : ∑ l ∈ Finset.Ioc k (d.j - 1), tiltScaleAt d.pd l =
            tiltScaleAt d.pd (k + 1) + ∑ l ∈ Finset.Ioc (k + 1) (d.j - 1), tiltScaleAt d.pd l := by
          rw [← Finset.sum_Ioc_consecutive _ (Nat.le_succ k) (by omega : k + 1 ≤ d.j - 1),
            show Finset.Ioc k (k + 1) = {k + 1} by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega,
            Finset.sum_singleton]
        have htail : ∑ l ∈ Finset.Ioc k (d.j - 1), tiltScaleAt d.pd l ≤
            (1 + d.epsS) * tiltScaleAt d.pd (k + 1) := by
          rw [hsplit]
          have := tilt_tail_le d hst (i := k) (by omega)
          linarith
        have hsum0 : 0 ≤ ∑ l ∈ Finset.Ioc k (d.j - 1), tiltScaleAt d.pd l :=
          Finset.sum_nonneg fun l hl ↦ hs0 l (by simp [Finset.mem_Ioc] at hl; omega)
        calc omOldMax d.cS.carried * sigAt d.pd k *
              (2 * d.W.Cvth * ∑ l ∈ Finset.Ioc k (d.j - 1), tiltScaleAt d.pd l)
            ≤ 2 * d.W.CW * sigAt d.pd k *
              (2 * d.W.Cvth * ((1 + d.epsS) * tiltScaleAt d.pd (k + 1))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hom hσk)
                (mul_le_mul_of_nonneg_left htail (by positivity)) (by positivity) (by positivity)
          _ = 4 * d.W.CW * d.W.Cvth * (1 + d.epsS) * (sigAt d.pd k * tiltScaleAt d.pd (k + 1)) := by
              linarith
      · rw [ite_eq_right hk, ite_eq_right hk]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_filter]
    have hfilter : (Finset.range (d.j + 1)).filter (fun k ↦ k < d.j - 1) =
        Finset.range (d.j - 1) := by
      grind
    rw [hfilter, ← Finset.mul_sum]
    have hmix := mixed_sum_le d hst hj2
    have h1e : 0 < 1 - d.epsS := by linarith
    have hS : ∑ k ∈ Finset.range (d.j - 1), sigAt d.pd k * tiltScaleAt d.pd (k + 1) ≤
        tiltScaleAt d.pd (d.j - 1) * sigAt d.pd (d.j - 2) / (1 - d.epsS) := by
      rw [le_div_iff₀ h1e]; linarith
    calc 4 * d.W.CW * d.W.Cvth * (1 + d.epsS) *
          ∑ k ∈ Finset.range (d.j - 1), sigAt d.pd k * tiltScaleAt d.pd (k + 1)
        ≤ 4 * d.W.CW * d.W.Cvth * (1 + d.epsS) *
          (tiltScaleAt d.pd (d.j - 1) * sigAt d.pd (d.j - 2) / (1 - d.epsS)) :=
            mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 4 * d.W.CW * d.W.Cvth * ((1 + d.epsS) / (1 - d.epsS)) * sigAt d.pd (d.j - 2) *
          tiltScaleAt d.pd (d.j - 1) := by ring

end SteerRateBounds
end StageAux
end Skeleton
end AffineCore
