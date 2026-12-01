/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Skeleton.Framework.StageAux.CloseLanding
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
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
# Landing values of the top layer

The landed values of the top layer at the end of stage `n`, read through the readout at
`tIn (n + 2)` from the statement `landingValues`: exact landing (`Ω = 0`, `ζ 0 = 0`, zero tilt), `ρ`
in its landing window, the anchors of the relative tilt and of the previous vorticity, the amplitude
in the gain window around `N^{-7/8}` and the gradient ratio near one. With the clock step, the new
clock size lies in its window and is separated from the previous one (`clock_new`, `clock_sep`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CloseLandingValues

open Protocol Protocol.StageSetup StageAnalysis

/-- The planting of stage `n`. -/
abbrev landedPlanting (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) :
    Planting (n + 1) :=
  (Readout.stageSetup (protocolData W.CS P N1 k) n).P

/-- The end state of stage `n`, the trajectory at `tb`. -/
abbrev landedState (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) :
    StageState (n + 1) :=
  (Readout.stageSetup (protocolData W.CS P N1 k) n).traj (protocolData W.CS P N1 k).pr
    (protocolData W.CS P N1 k).th
    ((Readout.stageSetup (protocolData W.CS P N1 k) n).tb (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th)

/-- At `tIn (n + 2)` the readout covector and tilt of layer `n + 1` are those of the top layer of
the landed state. -/
private theorem readout_top_tIn_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tIn (protocolData W.CS P N1 k) (n + 1)) = n + 1) :
    (readout W P N1 k).Omega (n + 1) ((readout W P N1 k).tIn (n + 1 + 1)) =
        (landedState W P N1 k n).Omega (Fin.last n) ∧
      (readout W P N1 k).Theta (n + 1) ((readout W P N1 k).tIn (n + 1 + 1)) =
        (landedState W P N1 k n).Theta (Fin.last n) ∧
      (readout W P N1 k).zeta (n + 1) ((readout W P N1 k).tIn (n + 1 + 1)) =
        Readings.zeta (landedPlanting W P N1 k n) (landedState W P N1 k n) (Fin.last n) ∧
      (readout W P N1 k).phi (n + 1) ((readout W P N1 k).tIn (n + 1 + 1)) =
        Real.arcsin ((Readings.ehat (landedPlanting W P N1 k n) (landedState W P N1 k n)
          (Fin.last n)) 0) := by
  have h1 := CloseLanding.readout_Omega_tIn_succ W P N1 k hidx (Fin.last n)
  have h2 := CloseLanding.readout_Theta_tIn_succ W P N1 k hidx (Fin.last n)
  have h3 := CloseLanding.readout_zeta_tIn_succ W P N1 k hidx (Fin.last n)
  have h4 := CloseLanding.readout_phi_tIn_succ W P N1 k hidx (Fin.last n)
  rw [Fin.val_last] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- At `tIn (n + 2)` the readout vorticity and tilt of layer `n` are those of the previous layer of
the landed state. -/
theorem readout_parent_tIn_succ (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} (hn : 1 ≤ n)
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tIn (protocolData W.CS P N1 k) (n + 1)) = n + 1) :
    (readout W P N1 k).Omega n ((readout W P N1 k).tIn (n + 1 + 1)) =
        (landedState W P N1 k n).Omega ⟨n - 1, by omega⟩ ∧
      (readout W P N1 k).phi n ((readout W P N1 k).tIn (n + 1 + 1)) =
        Real.arcsin ((Readings.ehat (landedPlanting W P N1 k n) (landedState W P N1 k n)
          ⟨n - 1, by omega⟩) 0) := by
  have h1 := CloseLanding.readout_Omega_tIn_succ W P N1 k hidx ⟨n - 1, by omega⟩
  have h2 := CloseLanding.readout_phi_tIn_succ W P N1 k hidx ⟨n - 1, by omega⟩
  have hv : (⟨n - 1, by omega⟩ : Fin (n + 1)).val + 1 = n := by simp; omega
  rw [hv] at h1 h2
  exact ⟨h1, h2⟩

/-- From the landing values, the top layer of the landed state has `Ω = 0`, `ζ 0 = 0` and zero
tilt. -/
theorem land_exact {W : StageWindows} {L : StageLetters} {P : DesignParams} {εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ}
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tIn (protocolData W.CS P N1 k) (n + 1)) = n + 1)
    (hLV : LandingValues W L P εs N1 k (readout W P N1 k) (n + 1)) :
    (landedState W P N1 k n).Omega (Fin.last n) = 0 ∧
      (Readings.zeta (landedPlanting W P N1 k n) (landedState W P N1 k n) (Fin.last n)) 0 = 0 ∧
      Real.arcsin ((Readings.ehat (landedPlanting W P N1 k n) (landedState W P N1 k n)
        (Fin.last n)) 0) = 0 := by
  have hB : (readout W P N1 k).tB (n + 1) = (readout W P N1 k).tIn (n + 1 + 1) := rfl
  obtain ⟨⟨hO, hz, hφ⟩, -⟩ := hLV
  obtain ⟨e1, -, e3, e4⟩ := readout_top_tIn_succ W P N1 k hidx
  rw [hB] at hO hz hφ
  rw [e1] at hO; rw [e3] at hz; rw [e4] at hφ
  exact ⟨hO, hz, hφ⟩

/-- From the landing values, `log |ζ|` of the landed top layer lies in `[rhoLandLo, rhoLandHi]`. -/
theorem land_rho {W : StageWindows} {L : StageLetters} {P : DesignParams} {εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ}
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tIn (protocolData W.CS P N1 k) (n + 1)) = n + 1)
    (hLV : LandingValues W L P εs N1 k (readout W P N1 k) (n + 1)) :
    (HypConsts.ofLetters W L P εs).rhoLandLo ≤
        Real.log ‖Readings.zeta (landedPlanting W P N1 k n) (landedState W P N1 k n) (Fin.last n)‖ ∧
      Real.log ‖Readings.zeta (landedPlanting W P N1 k n) (landedState W P N1 k n) (Fin.last n)‖ ≤
        (HypConsts.ofLetters W L P εs).rhoLandHi := by
  have hB : (readout W P N1 k).tB (n + 1) = (readout W P N1 k).tIn (n + 1 + 1) := rfl
  obtain ⟨-, -, hρ, -⟩ := hLV
  obtain ⟨-, -, e3, -⟩ := readout_top_tIn_succ W P N1 k hidx
  unfold SkeletonReadout.rho at hρ
  rw [hB, e3] at hρ
  exact hρ

/-- From the landing values, the relative tilt of the landed top layer is at least
`varthetaLandLo s`. -/
theorem vartheta_anchor {W : StageWindows} {L : StageLetters} {P : DesignParams} {εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tIn (protocolData W.CS P N1 k) (n + 1)) = n + 1)
    (hLV : LandingValues W L P εs N1 k (readout W P N1 k) (n + 1)) :
    (HypConsts.ofLetters W L P εs).varthetaLandLo * (readout W P N1 k).sTilt P N1 k (n + 1) ≤
      Real.arcsin ((Readings.ehat (landedPlanting W P N1 k n) (landedState W P N1 k n)
          (Fin.last n)) 0) -
        Real.arcsin ((Readings.ehat (landedPlanting W P N1 k n) (landedState W P N1 k n)
          ⟨n - 1, by omega⟩) 0) := by
  have hB : (readout W P N1 k).tB (n + 1) = (readout W P N1 k).tIn (n + 1 + 1) := rfl
  obtain ⟨-, -, -, ⟨hϑ, -, -⟩, -⟩ := hLV
  obtain ⟨-, -, -, e4⟩ := readout_top_tIn_succ W P N1 k hidx
  obtain ⟨-, e2⟩ := readout_parent_tIn_succ W P N1 k hn hidx
  rw [ReadoutAlong.readout_vartheta_eq_phi_sub _ (by omega), Nat.add_sub_cancel, hB, e4, e2] at hϑ
  exact hϑ

/-- From the landing values, the vorticity of the previous layer at landing lies in
`[OmegaLandLo σ_n, OmegaLandHi σ_n]`. -/
theorem Omega_anchor {W : StageWindows} {L : StageLetters} {P : DesignParams} {εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tIn (protocolData W.CS P N1 k) (n + 1)) = n + 1)
    (hLV : LandingValues W L P εs N1 k (readout W P N1 k) (n + 1)) :
    (HypConsts.ofLetters W L P εs).OmegaLandLo * (readout W P N1 k).sigma n ≤
        (landedState W P N1 k n).Omega ⟨n - 1, by omega⟩ ∧
      (landedState W P N1 k n).Omega ⟨n - 1, by omega⟩ ≤
        (HypConsts.ofLetters W L P εs).OmegaLandHi * (readout W P N1 k).sigma n := by
  have hB : (readout W P N1 k).tB (n + 1) = (readout W P N1 k).tIn (n + 1 + 1) := rfl
  obtain ⟨-, ⟨hlo, hhi, -⟩, -⟩ := hLV
  obtain ⟨e1, -⟩ := readout_parent_tIn_succ W P N1 k hn hidx
  rw [Nat.add_sub_cancel, hB, e1] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- From the landing values, the amplitude of the landed top layer lies in
`[gainLo, gainHi] N^{-7/8}`. -/
theorem land_gain {W : StageWindows} {L : StageLetters} {P : DesignParams} {εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ}
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tIn (protocolData W.CS P N1 k) (n + 1)) = n + 1)
    (hLV : LandingValues W L P εs N1 k (readout W P N1 k) (n + 1)) :
    (HypConsts.ofLetters W L P εs).gainLo * (N P N1 (n + 1)) ^ (-(7 : ℝ) / 8) ≤
        Readings.Pamp (landedState W P N1 k n) (Fin.last n) ∧
      Readings.Pamp (landedState W P N1 k n) (Fin.last n) ≤
        (HypConsts.ofLetters W L P εs).gainHi * (N P N1 (n + 1)) ^ (-(7 : ℝ) / 8) := by
  have hB : (readout W P N1 k).tB (n + 1) = (readout W P N1 k).tIn (n + 1 + 1) := rfl
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hlo, hhi⟩⟩ := hLV
  obtain ⟨-, e2, -, -⟩ := readout_top_tIn_succ W P N1 k hidx
  unfold SkeletonReadout.Pamp at hlo hhi
  rw [hB, e2] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- From the landing values, the gradient ratio `N |ζ| Pamp / σ²` of the landed top layer lies in
`[1 - aTolLand, 1]`. -/
theorem land_Aratio {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ}
    (hidx : Readout.stageIndex (protocolData W.CS P N1 k)
      (Readout.tIn (protocolData W.CS P N1 k) (n + 1)) = n + 1)
    (hCS : ClockStep W L P ε εs N1 k (readout W P N1 k) (n + 1)) :
    1 - (HypConsts.ofLetters W L P εs).aTolLand ≤
        N P N1 (n + 1) *
            ‖Readings.zeta (landedPlanting W P N1 k n) (landedState W P N1 k n) (Fin.last n)‖ *
            Readings.Pamp (landedState W P N1 k n) (Fin.last n) /
          (readout W P N1 k).sigma (n + 1) ^ 2 ∧
      N P N1 (n + 1) *
            ‖Readings.zeta (landedPlanting W P N1 k n) (landedState W P N1 k n) (Fin.last n)‖ *
            Readings.Pamp (landedState W P N1 k n) (Fin.last n) /
          (readout W P N1 k).sigma (n + 1) ^ 2 ≤ 1 := by
  have hB : (readout W P N1 k).tB (n + 1) = (readout W P N1 k).tIn (n + 1 + 1) := rfl
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hlo, hhi⟩, -⟩ := hCS
  obtain ⟨-, e2, e3, -⟩ := readout_top_tIn_succ W P N1 k hidx
  unfold SkeletonReadout.Aamp SkeletonReadout.Pamp at hlo hhi
  rw [ite_eq_right (Nat.succ_ne_zero n), hB, e2, e3] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- From the clock step, the new clock size satisfies `clockLo N^β ≤ σ_{n+1}² ≤ clockHi N^β`. -/
theorem clock_new {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} (hNβ : 0 ≤ (N P N1 (n + 1)) ^ beta) (hK : 0 ≤ 1 + L.kClock * εs)
    (hclock : W.cSig ≤ (1 - L.kAmpLand * εs) * Real.exp (1 + I0) ∧
      (1 + L.kClock * εs) * ((3 / 2 + L.kAmpLand * εs) * Real.exp (1 + W.vbar + L.kAmpLand * εs)) ≤
        W.CSig)
    (hCS : ClockStep W L P ε εs N1 k (readout W P N1 k) (n + 1)) :
    (HypConsts.ofLetters W L P εs).clockLo * (N P N1 (n + 1)) ^ beta ≤
        (readout W P N1 k).sigma (n + 1) ^ 2 ∧
      (readout W P N1 k).sigma (n + 1) ^ 2 ≤
        (HypConsts.ofLetters W L P εs).clockHi * (N P N1 (n + 1)) ^ beta := by
  obtain ⟨-, -, ⟨hAlo, hAhi⟩, -, ⟨-, -, hσlo, hσhi, -, -⟩, -⟩ := hCS
  constructor
  · calc (HypConsts.ofLetters W L P εs).clockLo * N P N1 (n + 1) ^ beta
        ≤ (1 - L.kAmpLand * εs) * Real.exp (1 + I0) * N P N1 (n + 1) ^ beta :=
          mul_le_mul_of_nonneg_right hclock.1 hNβ
      _ ≤ _ := hAlo.trans hσlo
  · calc (readout W P N1 k).sigma (n + 1) ^ 2
        ≤ (1 + L.kClock * εs) *
            ((3 / 2 + L.kAmpLand * εs) * Real.exp (1 + W.vbar + L.kAmpLand * εs) *
              N P N1 (n + 1) ^ beta) := hσhi.trans (mul_le_mul_of_nonneg_left hAhi hK)
      _ = (1 + L.kClock * εs) *
            ((3 / 2 + L.kAmpLand * εs) * Real.exp (1 + W.vbar + L.kAmpLand * εs)) *
              N P N1 (n + 1) ^ beta := by ring
      _ ≤ (HypConsts.ofLetters W L P εs).clockHi * N P N1 (n + 1) ^ beta :=
          mul_le_mul_of_nonneg_right hclock.2 hNβ

/-- From the clock step, `σ_n ≤ sigmaSep σ_{n+1}` and `σ_n³ ≤ σ_{n+1}`. -/
theorem clock_sep {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} (hCS : ClockStep W L P ε εs N1 k (readout W P N1 k) (n + 1)) :
    (readout W P N1 k).sigma n ≤
        (HypConsts.ofLetters W L P εs).sigmaSep * (readout W P N1 k).sigma (n + 1) ∧
      (readout W P N1 k).sigma n ^ 3 ≤ (readout W P N1 k).sigma (n + 1) := by
  obtain ⟨-, -, -, -, -, ⟨hsep, -, hcube⟩⟩ := hCS
  rw [Nat.add_sub_cancel] at hsep hcube
  exact ⟨hsep, hcube⟩

end CloseLandingValues
end StageAux
end Skeleton
end AffineCore
