/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.GenUpToB
public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The (H4) rows of a generic stage from its statements

We turn the (H4) statements of a stage into the two rows of `CoefficientBoundsUpTo`:
`h4Static_of_statements` gives the clauses of stage `m` itself (coefficients, tracking, rates, hit
time, planting, steer masses), and `h4Tail_of_statements` the tail clauses of an earlier stage `i`
up to `tB m`. The tolerances `kX εs` of the statements are relaxed to `ε` through `SmallEnough`.
-/

public section

noncomputable section

open Set MeasureTheory


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenRowsH4

/-- Membership in the relative window of tolerance `δ` implies membership with any `ε ≥ δ`. -/
theorem relTol_mem_mono {δ ε x : ℝ} (hδ : δ ≤ ε) (h : (Window.relTol δ).Mem x) :
    (Window.relTol ε).Mem x := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by change 1 - ε ≤ x; linarith [show 1 - δ ≤ x from h1],
      by change x ≤ 1 + ε; linarith [show x ≤ 1 + δ from h2]⟩

/-- The scaled relative window is monotone in the tolerance for a nonnegative scale. -/
theorem relTol_memScaled_mono {δ ε c x : ℝ} (hδ : δ ≤ ε) (hc : 0 ≤ c)
    (h : (Window.relTol δ).MemScaled c x) :
    (Window.relTol ε).MemScaled c x := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (1 - δ) * c ≤ x := h1
  have h2' : x ≤ (1 + δ) * c := h2
  refine ⟨?_, ?_⟩
  · change (1 - ε) * c ≤ x
    nlinarith
  · change x ≤ (1 + ε) * c
    nlinarith

/-- An interval integrable function is integrable on the closed interval. -/
private theorem integrableOn_Icc_of_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ}
    (h : IntervalIntegrable f volume a b) : IntegrableOn f (Icc a b) volume := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact h.1

/-- For `a ≤ b` the integral over `Icc a b` is the interval integral from `a` to `b`. -/
private theorem setIntegral_Icc_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Icc a b, f t = ∫ t in a..b, f t := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

/-- The static (H4) row `GenUpToB.H4Static` of stage `m ≥ 2` from the coefficient, tracking, rate,
hit, planting and steer mass statements of the stage. -/
theorem h4Static_of_statements (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (ε εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (hm : 2 ≤ m)
    (hSE : StageAnalysis.SmallEnough W L P ε εs) (hΛ1 : 0 < P.Lambda1)
    (htimes : (Protocol.readout W P N1 k).tIn m ≤ (Protocol.readout W P N1 k).tA m ∧
      (Protocol.readout W P N1 k).tA m ≤ (Protocol.readout W P N1 k).tB m)
    (hΓ : 0 ≤ (Protocol.readout W P N1 k).Gam P N1 k m) (hLpos : 0 < logGain P N1 k m)
    (hcoeff : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tA m),
      0 < (Protocol.readout W P N1 k).acoef P N1 k m t ∧
      0 < (Protocol.readout W P N1 k).bcoef P N1 m t ∧
      (Window.relTol (L.kGamma * εs)).MemScaled ((Protocol.readout W P N1 k).Gam P N1 k m)
        (Real.sqrt ((Protocol.readout W P N1 k).acoef P N1 k m t *
          (Protocol.readout W P N1 k).bcoef P N1 m t)) ∧
      (Window.relTol (L.kEigen * εs)).Mem
        ((N P N1 m / (Protocol.readout W P N1 k).sigma (m - 1)) /
          Real.sqrt ((Protocol.readout W P N1 k).bcoef P N1 m t /
            (Protocol.readout W P N1 k).acoef P N1 k m t)))
    (htrack : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tA m),
      (Window.relTol (L.kTrack * εs)).Mem
        ((Protocol.readout W P N1 k).slope m t /
          Real.sqrt ((Protocol.readout W P N1 k).bcoef P N1 m t /
            (Protocol.readout W P N1 k).acoef P N1 k m t)))
    (hrates : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tA m),
      ∃ da db : ℝ,
      HasDerivWithinAt ((Protocol.readout W P N1 k).acoef P N1 k m) da
        (Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tA m)) t ∧
      HasDerivWithinAt ((Protocol.readout W P N1 k).bcoef P N1 m) db
        (Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tA m)) t ∧
      |da / (Protocol.readout W P N1 k).acoef P N1 k m t| +
          |db / (Protocol.readout W P N1 k).bcoef P N1 m t| ≤
        2 * L.kLogCoef * εs * (Protocol.readout W P N1 k).Gam P N1 k m / logGain P N1 k m ∧
      (m ≤ 2 → da = 0 ∧ db = 0))
    (hhit : (Protocol.readout W P N1 k).tA m - (Protocol.readout W P N1 k).tIn m ≤
          (1 + L.kTau * εs) * (logGain P N1 k m / (Protocol.readout W P N1 k).Gam P N1 k m))
    (hplant : (Protocol.readout W P N1 k).Omega m ((Protocol.readout W P N1 k).tIn m) =
      Real.sqrt ((Protocol.readout W P N1 k).bcoef P N1 m ((Protocol.readout W P N1 k).tIn m) /
        (Protocol.readout W P N1 k).acoef P N1 k m ((Protocol.readout W P N1 k).tIn m)) *
        (Protocol.readout W P N1 k).Theta m ((Protocol.readout W P N1 k).tIn m))
    (hmass : IntervalIntegrable (fun t ↦ |(Protocol.readout W P N1 k).ahat P N1 k m t|) volume
        ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tB m) ∧
      IntervalIntegrable (fun t ↦ |(Protocol.readout W P N1 k).bhat m t|) volume
        ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tB m) ∧
      (∫ t in ((Protocol.readout W P N1 k).tA m)..((Protocol.readout W P N1 k).tB m),
          |(Protocol.readout W P N1 k).ahat P N1 k m t|) ≤ 2 + L.kSteerMass * εs ∧
      (∫ t in ((Protocol.readout W P N1 k).tA m)..((Protocol.readout W P N1 k).tB m),
          |(Protocol.readout W P N1 k).bhat m t|) ≤ 2 + P.cLam * (1 + L.kSteerMass * εs)) :
    GenUpToB.H4Static W P ε N1 k (Protocol.readout W P N1 k) m := by
  have hm1 : m ≠ 1 := by omega
  obtain ⟨h01, h13⟩ := htimes
  have hge := hSE.gamma_eps
  have hee := hSE.eigen_eps
  have hte := hSE.track_eps
  have hlc := hSE.logCoef_eps
  have hτ := hSE.tau_eps
  have hsm := hSE.steerMass_window
  have htin_mem : (Protocol.readout W P N1 k).tIn m ∈
      Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tA m) :=
    ⟨le_rfl, h01⟩
  refine ⟨fun t ht ↦ ?_, ?_, hplant, ?_, fun h1 ↦ absurd h1 hm1, ?_, ?_⟩
  · obtain ⟨ha, hb, hG, hE⟩ := hcoeff t ht
    obtain ⟨da, db, hda, hdb, hsum, hz⟩ := hrates t ht
    refine ⟨ha, hb, relTol_memScaled_mono hge hΓ hG, relTol_mem_mono hte (htrack t ht),
        relTol_mem_mono hee hE,
      da, db, hda, hdb, le_trans hsum ?_, hz⟩
    have : 2 * L.kLogCoef * εs * (Protocol.readout W P N1 k).Gam P N1 k m / logGain P N1 k m =
        (2 * L.kLogCoef * εs) * ((Protocol.readout W P N1 k).Gam P N1 k m / logGain P N1 k m) := by
          ring
    rw [this, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hlc (div_nonneg hΓ hLpos.le)
  · calc (Protocol.readout W P N1 k).tA m - (Protocol.readout W P N1 k).tIn m ≤ _ := hhit
      _ ≤ (1 + ε) * (logGain P N1 k m / (Protocol.readout W P N1 k).Gam P N1 k m) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hLpos.le hΓ)
      _ = (1 + ε) * logGain P N1 k m / (Protocol.readout W P N1 k).Gam P N1 k m := by ring
  · exact relTol_mem_mono hee (hcoeff _ htin_mem).2.2.2
  · obtain ⟨hIa, hIb, -, -⟩ := hmass
    exact integrableOn_Icc_of_intervalIntegrable (hIa.add hIb)
  · obtain ⟨hIa, hIb, hA, hB⟩ := hmass
    rw [setIntegral_Icc_eq_intervalIntegral h13, intervalIntegral.integral_add hIa hIb]
    have hinv : 0 ≤ P.Lambda1⁻¹ := inv_nonneg.mpr hΛ1.le
    linarith

/-- The tail (H4) row of an earlier stage `i` up to `tB m` from its hold facts and the schedule
bound on the tail mass. -/
theorem h4Tail_of_statements (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (m i : ℕ) (hi : 1 ≤ i) (him : i + 1 ≤ m)
    (hSE : StageAnalysis.SmallEnough W L P ε εs)
    (htimes : (Protocol.readout W P N1 k).tB i ≤ (Protocol.readout W P N1 k).tA (i + 1) ∧
      (Protocol.readout W P N1 k).tA (i + 1) ≤ (Protocol.readout W P N1 k).tB m)
    (hsin0 : 0 ≤ Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k i))
    (hsinCh : (1 + L.kHoldMass * εs) * Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k i) ≤ W.Ch)
    (hHi : StageAnalysis.HoldAfterLanding L P εs N1 k (Protocol.readout W P N1 k) i)
    (hHvii : StageAnalysis.HoldTails L P N1 k (Protocol.readout W P N1 k) m)
    (hsched : L.kTail * ((Protocol.readout W P N1 k).sTilt P N1 k i /
      SkeletonReadout.L P N1 k (i + 1) +
        (Protocol.readout W P N1 k).sTilt P N1 k (i + 1)) +
      L.kTail * ((Protocol.readout W P N1 k).sTilt P N1 k i +
        (Protocol.readout W P N1 k).sTilt P N1 k (i + 1)) *
        (Protocol.readout W P N1 k).sigma (i - 1) *
        ∑ n ∈ Finset.Ico (i + 2) (m + 1), ((Protocol.readout W P N1 k).sigma (n - 2))⁻¹ ≤
          4 * L.kTail * εs) :
    GenUpToB.H4Tail W P ε N1 k (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tB m) i := by
  obtain ⟨hb1, hb2⟩ := htimes
  obtain ⟨hhold, hIhold, hmhold⟩ := hHi
  obtain ⟨hItail, -, -, hcum⟩ := hHvii i hi him
  have hte := hSE.tail_eps
  have htw := hSE.tail_window
  have hhm := hSE.holdMass_eps
  have hsub : Ico ((Protocol.readout W P N1 k).tA (i + 1)) ((Protocol.readout W P N1 k).tB m) ⊆
      Icc ((Protocol.readout W P N1 k).tA (i + 1)) ((Protocol.readout W P N1 k).tB m) :=
    fun t ht ↦ ⟨ht.1, ht.2.le⟩
  have hIcc : IntegrableOn (fun t ↦ |(Protocol.readout W P N1 k).ahat P N1 k i t| +
      |(Protocol.readout W P N1 k).bhat i t|)
      (Icc ((Protocol.readout W P N1 k).tA (i + 1)) ((Protocol.readout W P N1 k).tB m)) volume :=
    integrableOn_Icc_of_intervalIntegrable hItail
  have hnn : ∀ t, 0 ≤ |(Protocol.readout W P N1 k).ahat P N1 k i t| +
      |(Protocol.readout W P N1 k).bhat i t| :=
    fun t ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hle_cum :
      ∫ t in Ico ((Protocol.readout W P N1 k).tA (i + 1)) ((Protocol.readout W P N1 k).tB m),
      (|(Protocol.readout W P N1 k).ahat P N1 k i t| + |(Protocol.readout W P N1 k).bhat i t|) ≤
        4 * L.kTail * εs := by
    calc _ ≤ ∫ t in Icc ((Protocol.readout W P N1 k).tA (i + 1)) ((Protocol.readout W P N1 k).tB m),
          (|(Protocol.readout W P N1 k).ahat P N1 k i t| +
            |(Protocol.readout W P N1 k).bhat i t|) :=
          setIntegral_mono_set hIcc (Filter.Eventually.of_forall hnn)
            (Filter.Eventually.of_forall hsub)
      _ = _ := setIntegral_Icc_eq_intervalIntegral hb2
      _ ≤ _ := hcum
      _ ≤ 4 * L.kTail * εs := hsched
  refine ⟨fun t ht ↦ ?_, integrableOn_Icc_of_intervalIntegrable hIhold, ?_, ?_, hIcc.mono_set hsub,
    hle_cum.trans hte, hle_cum.trans htw⟩
  · obtain ⟨-, hz, -, hΩ, -, hbh⟩ := hhold t ht
    exact ⟨hz, hΩ, hbh⟩
  · rw [setIntegral_Icc_eq_intervalIntegral hb1]; exact hmhold.trans hsinCh
  · rw [setIntegral_Icc_eq_intervalIntegral hb1]
    refine hmhold.trans ?_
    have : L.kHoldMass * εs * Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k i) ≤
        ε * Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k i) :=
          mul_le_mul_of_nonneg_right hhm hsin0
    nlinarith

end GenRowsH4
end StageAux
end Skeleton
end AffineCore
