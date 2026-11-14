/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Bridge
public import AffineCore.Skeleton.Framework.StageAux.ReadoutNumbering
import AffineCore.Skeleton.Framework.PlantBridge
import CAS.Continuum.Interval.Inclusion.Elementary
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
# Readout of the vorticity on one stage window

Short names for the protocol data, setup, trajectory and end time of stage `j`, and the readout of
the vorticity on the window `[tin, tb]` of that stage (`readout_Omega_eq_on_window`), used when the
carried rate bounds are transported from the stage trajectory to the readout.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CarryRates

open Protocol Protocol.StageSetup

/-- The protocol data of the letters, `protocolData W.CS P N1 k`. -/
abbrev pdL (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) : ProtocolData :=
  Protocol.protocolData W.CS P N1 k

/-- The stage setup of stage `j` for the letters. -/
abbrev ssL (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ) :
    StageSetup j :=
  Readout.stageSetup (pdL W P N1 k) j

/-- The trajectory of stage `j` at time `t`. -/
abbrev trL (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ) (t : ℝ) :
    StageState (j + 1) :=
  (ssL W P N1 k j).traj (pdL W P N1 k).pr (pdL W P N1 k).th t

/-- The end time `tb` of stage `j`. -/
abbrev tbL (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ) : ℝ :=
  (ssL W P N1 k j).tb (pdL W P N1 k).pr (pdL W P N1 k).th

/-- If the stage index is `j` on `[tIn j, tIn (j + 1))` and `j + 1` at `tIn (j + 1)`, then on
`[tin, tb]` the readout vorticity of layer `i + 1` is that of layer `i` of the trajectory of stage
`j`. -/
theorem readout_Omega_eq_on_window (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {j : ℕ}
    (hidx : ∀ t ∈ Ico (Readout.tIn (pdL W P N1 k) j) (Readout.tIn (pdL W P N1 k) (j + 1)),
      Readout.stageIndex (pdL W P N1 k) t = j)
    (hidxb : Readout.stageIndex (pdL W P N1 k) (Readout.tIn (pdL W P N1 k) (j + 1)) = j + 1)
    (i : Fin (j + 1)) :
    ∀ t ∈ Icc (ssL W P N1 k j).tin (tbL W P N1 k j),
      (Protocol.readout W P N1 k).Omega (i.val + 1) t = (trL W P N1 k j t).Omega i := by
  intro t ht
  obtain ⟨htin, _, _, htb, _, htraj, _⟩ := Bridge.stage_times_eq (pdL W P N1 k) j
  change _ = ((ssL W P N1 k j).traj (pdL W P N1 k).pr (pdL W P N1 k).th t).Omega i
  rw [← htraj]
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · have hI : Readout.stageIndex (pdL W P N1 k) t = j :=
      hidx t ⟨htin ▸ ht.1, by rw [Protocol.tIn_succ, htb]; exact hlt⟩
    exact Bridge.readout_Omega_eq W P N1 k hI i
  · rw [Protocol.tIn_succ] at hidxb
    rw [heq]
    change (Protocol.readout W P N1 k).Omega (i.val + 1)
        ((ssL W P N1 k j).tb (pdL W P N1 k).pr (pdL W P N1 k).th) =
      ((Readout.stageOut (pdL W P N1 k) j).traj
        ((ssL W P N1 k j).tb (pdL W P N1 k).pr (pdL W P N1 k).th)).Omega i
    rw [← htb]
    exact Bridge.readout_Omega_at_tB W P N1 k hidxb i

/-- The readout window of layer `j + 1` runs from the planting time to the end time of stage `j`. -/
theorem readout_window_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (j : ℕ) :
    (Protocol.readout W P N1 k).tIn (j + 1) = (ssL W P N1 k j).tin ∧
      (Protocol.readout W P N1 k).tIn (j + 1 + 1) = tbL W P N1 k j := by
  constructor
  · rw [ReadoutNumbering.readout_tIn_setup W P N1 k (Nat.succ_pos j), Nat.succ_sub_one]
  · rw [← ReadoutNumbering.readout_tB_eq_tIn_next W P N1 k (Nat.succ_pos j),
      ReadoutNumbering.readout_tB_setup W P N1 k (Nat.succ_pos j), Nat.succ_sub_one]

end CarryRates
end StageAux
end Skeleton
end AffineCore
