/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.ReadoutDict
public import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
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
import Mathlib.Topology.Sheaves.Init

/-!
# The ramp of the layer below at a planting

Under `HypH` at stage `n + 2`, the layer below the newest has finished its ramp when stage `n + 1`
starts: its ramp is `1` from the planting time on.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace PlantingSlopeAt

open Protocol

/-- Under `HypH` at stage `n + 2` and for an admissible design, the ramp of the layer below the
newest in stage `n + 1` is `1` at every time from the planting of that stage on. -/
theorem ramp_parent_eq_one_of_le {C : StageAnalysis.HypConsts} {W : StageWindows}
    {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (hH : StageAnalysis.HypH C P N1 k (readout W P N1 k) (n + 2)) (hP : P.Admissible) {t : ℝ}
    (ht : Readout.tIn (protocolData W.CS P N1 k) (n + 1) ≤ t) :
    Readings.ramp (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P
      t (BoxesGrowth.prevIdx (n + 1)) = 1 := by
  have hidx : (BoxesGrowth.prevIdx (n + 1) : Fin (n + 2)) = ⟨n, by omega⟩ :=
    Fin.ext (by simp [BoxesGrowth.prevIdx])
  unfold Readings.ramp
  rw [hidx, ← InitGeneric.stageOut_P_eq, ReadoutDict.stageOut_P_Gam_eq,
      ReadoutDict.stageOut_P_tin_eq,
    ← ReadoutDict.readout_Gam_succ W P N1 k n, ← Bridge.readout_tIn_succ W P N1 k n]
  rw [← Bridge.readout_tIn_succ W P N1 k (n + 1)] at ht
  obtain ⟨ hΓ, hramp ⟩ := hH.ramp_done (n + 1) (by omega) (by omega)
  obtain ⟨ h1, h2, h3, h4 ⟩ := hH.times (n + 1) (by omega) (by omega)
  apply hP.eta_one
  have hlen : ((readout W P N1 k).Gam P N1 k (n + 1))⁻¹ ≤ t - (readout W P N1 k).tIn (n + 1) := by
    linarith
  calc (1 : ℝ) = (readout W P N1 k).Gam P N1 k (n + 1) *
        ((readout W P N1 k).Gam P N1 k (n + 1))⁻¹ := by
        grind
    _ ≤ (readout W P N1 k).Gam P N1 k (n + 1) * (t - (readout W P N1 k).tIn (n + 1)) :=
        mul_le_mul_of_nonneg_left hlen hΓ.le

/-- The ramp of the layer below the newest is `1` at the planting time of stage `n + 1`. -/
theorem ramp_parent_eq_one {C : StageAnalysis.HypConsts} {W : StageWindows} {P : DesignParams}
    {N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} (hH : StageAnalysis.HypH C P N1 k (readout W P N1 k) (n + 2))
    (hP : P.Admissible) :
    Readings.ramp (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) (n + 1)).P
      (Readout.tIn (protocolData W.CS P N1 k) (n + 1)) (Fin.last n).castSucc = 1 :=
  ramp_parent_eq_one_of_le hH hP le_rfl

end PlantingSlopeAt
end StageAux
end Skeleton
end AffineCore
