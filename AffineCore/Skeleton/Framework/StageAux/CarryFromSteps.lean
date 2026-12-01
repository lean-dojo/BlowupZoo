/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
public import AffineCore.Skeleton.Framework.StageAux.CloseStep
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
import Mathlib.Topology.Sheaves.Init

/-!
# The carried facts of a stage from the hold steps of Lemma S

`carryFacts_of_steps'` assembles `CloseStep.CarryFacts`, the facts about the older layers that the
induction carries from stage `m` to stage `m + 1`, from the hold steps `HoldOlderLayers`,
`HoldLayerBelow`, `HoldLengths` and the landing values. Each lemma reads one field off a step:
monotonicity and rate bounds for `Ω` and `ρ`, `log Pamp` and the gradient ratio, the tilts of the
past layers, the relative tilts, the rigid first layer, and the past vorticity. All on the window
`[tIn m, tIn (m + 1)]`.
-/

public section

noncomputable section

open Set MeasureTheory

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CarryFromSteps

open StageAnalysis

/-- When `tB m = tIn (m + 1)`, the window `Wwin m` is `[tIn m, tIn (m + 1)]`. -/
private theorem Wwin_eq {S : SkeletonReadout} {m : ℕ} (hB : S.tB m = S.tIn (m + 1)) :
    S.Wwin m = Icc (S.tIn m) (S.tIn (m + 1)) := by
  change Icc (S.tIn m) (S.tB m) = _
  rw [hB]

/-- From `HoldOlderLayers`: the vorticity of each old layer `j ≤ m - 2` is monotone on the stage
window. -/
private theorem Omega_monotone {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (hii : HoldOlderLayers W L P ε εs N1 k S m) (hB : S.tB m = S.tIn (m + 1)) :
    ∀ j, 1 ≤ j → j ≤ m - 2 → MonotoneOn (S.Omega j) (Icc (S.tIn m) (S.tIn (m + 1))) := by
  intro j hj hjm
  rw [← Wwin_eq hB]
  exact (hii.1 j hj hjm).2.1

/-- From `HoldOlderLayers`: the increase of `Ω_j` since `tB (j + 1)` is at most `omegaRate` times
the elapsed time. -/
private theorem Omega_incr {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hii : HoldOlderLayers W L P ε εs N1 k S m)
    (hB : S.tB m = S.tIn (m + 1)) :
    ∀ j, 1 ≤ j → j ≤ m - 2 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
      S.Omega j t - S.Omega j (S.tB (j + 1)) ≤
        (HypConsts.ofLetters W L P εs).omegaRate S.sigma (S.sTilt P N1 k) j *
          (t - S.tB (j + 1)) := by
  intro j hj hjm t ht
  rw [← Wwin_eq hB] at ht
  exact ((hii.1 j hj hjm).2.2 t ht).1

/-- From `HoldOlderLayers`: `ρ` of each layer `j ≤ m - 1` is monotone on the stage window. -/
private theorem rho_monotone {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hii : HoldOlderLayers W L P ε εs N1 k S m)
    (hB : S.tB m = S.tIn (m + 1)) :
    ∀ j, 1 ≤ j → j ≤ m - 1 → MonotoneOn (S.rho j) (Icc (S.tIn m) (S.tIn (m + 1))) := by
  intro j hj hjm
  rw [← Wwin_eq hB]
  exact (hii.2.1 j hj hjm).1

/-- From `HoldOlderLayers`: the increase of `ρ_j` since `tB j` is at most `rhoRate` times the
elapsed time. -/
private theorem rho_incr {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hii : HoldOlderLayers W L P ε εs N1 k S m)
    (hB : S.tB m = S.tIn (m + 1)) :
    ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
      S.rho j t - S.rho j (S.tB j) ≤
        (HypConsts.ofLetters W L P εs).rhoRate S.sigma (S.sTilt P N1 k) j * (t - S.tB j) := by
  intro j hj hjm t ht
  rw [← Wwin_eq hB] at ht
  exact ((hii.2.1 j hj hjm).2 t ht).1

/-- From `HoldOlderLayers`: the amplitude `Pamp_j` of each layer `j ≤ m - 1` stays positive on the
stage window. -/
private theorem P_pos_after {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hii : HoldOlderLayers W L P ε εs N1 k S m)
    (hB : S.tB m = S.tIn (m + 1)) :
    ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)), 0 < S.Pamp j t := by
  intro j hj hjm t ht
  rw [← Wwin_eq hB] at ht
  exact ((hii.2.1 j hj hjm).2 t ht).2.2.2.1

/-- From `HoldOlderLayers`: `|log (Pamp_j / Pamp_j(tB j))|` is at most `logPRate` times the elapsed
time. -/
private theorem logP {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hii : HoldOlderLayers W L P ε εs N1 k S m)
    (hB : S.tB m = S.tIn (m + 1)) :
    ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
      |Real.log (S.Pamp j t / S.Pamp j (S.tB j))| ≤
        (HypConsts.ofLetters W L P εs).logPRate S.sigma (S.sTilt P N1 k) j * (t - S.tB j) := by
  intro j hj hjm t ht
  rw [← Wwin_eq hB] at ht
  exact ((hii.2.1 j hj hjm).2 t ht).2.2.2.2.2.1

/-- From `HoldOlderLayers`: the gradient ratio of each layer `j ≤ m - 1` moves at most `aRate` times
the elapsed time since `tB j`. -/
private theorem Aratio_old {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hii : HoldOlderLayers W L P ε εs N1 k S m)
    (hB : S.tB m = S.tIn (m + 1)) :
    ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
      |S.Aamp P N1 j t / S.sigma j ^ 2 - S.Aamp P N1 j (S.tB j) / S.sigma j ^ 2| ≤
        (HypConsts.ofLetters W L P εs).aRate S.sigma (S.sTilt P N1 k) j * (t - S.tB j) := by
  intro j hj hjm t ht
  rw [← Wwin_eq hB] at ht
  exact ((hii.2.1 j hj hjm).2 t ht).2.2.2.2.2.2.2.2.1

/-- From `HoldOlderLayers`: the tilt of each layer `j ≤ m - 2` is at most `phiPast s_{j+1}`. -/
private theorem past_phi {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hii : HoldOlderLayers W L P ε εs N1 k S m)
    (hB : S.tB m = S.tIn (m + 1)) :
    ∀ j, 1 ≤ j → j ≤ m - 2 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
      |S.phi j t| ≤ (HypConsts.ofLetters W L P εs).phiPast * S.sTilt P N1 k (j + 1) := by
  intro j hj hjm t ht
  rw [← Wwin_eq hB] at ht
  exact ((hii.1 j hj hjm).1 t ht).2

/-- From `HoldOlderLayers`: the relative tilt of each layer `2 ≤ j ≤ m - 1` is at most
`(1 + varthetaUpTol) s_j`. -/
private theorem vartheta_upper_old {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (hii : HoldOlderLayers W L P ε εs N1 k S m) (hB : S.tB m = S.tIn (m + 1)) :
    ∀ j, 2 ≤ j → j ≤ m - 1 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
      S.vartheta j t ≤ (1 + (HypConsts.ofLetters W L P εs).varthetaUpTol) * S.sTilt P N1 k j := by
  intro j hj hjm t ht
  rw [← Wwin_eq hB] at ht
  exact (hii.2.2.1 j hj hjm).1 t ht

/-- From `HoldOlderLayers`: the relative tilt of each layer `2 ≤ j ≤ m - 1` is antitone on the stage
window. -/
private theorem vartheta_antitone {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (hii : HoldOlderLayers W L P ε εs N1 k S m) (hB : S.tB m = S.tIn (m + 1)) :
    ∀ j, 2 ≤ j → j ≤ m - 1 → AntitoneOn (S.vartheta j) (Icc (S.tIn m) (S.tIn (m + 1))) := by
  intro j hj hjm
  rw [← Wwin_eq hB]
  exact (hii.2.2.1 j hj hjm).2.1

/-- From `HoldOlderLayers`: the relative tilt of each layer `2 ≤ j ≤ m - 1` falls at most at the
logarithmic rate `c1 σ_{j-1} s_j + c2 s_{j-1} σ_{j-2}`. -/
private theorem vartheta_lograte {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (hii : HoldOlderLayers W L P ε εs N1 k S m) (hB : S.tB m = S.tIn (m + 1)) :
    ∀ j, 2 ≤ j → j ≤ m - 1 → ∀ t t', S.tIn m ≤ t → t ≤ t' → t' ≤ S.tIn (m + 1) →
      S.vartheta j t ≤ S.vartheta j t' * Real.exp
        (((HypConsts.ofLetters W L P εs).c1 * S.sigma (j - 1) * S.sTilt P N1 k j +
          (if 3 ≤ j then (HypConsts.ofLetters W L P εs).c2 * S.sTilt P N1 k (j - 1) *
            S.sigma (j - 2) else 0)) * (t' - t)) := by
  intro j hj hjm t t' h1 h2 h3
  rw [← hB] at h3
  exact (hii.2.2.1 j hj hjm).2.2 t t' h1 h2 h3

/-- From `HoldOlderLayers`: the relative tilt of the first layer is `s*` on the stage window. -/
private theorem vartheta_one {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hii : HoldOlderLayers W L P ε εs N1 k S m)
    (hB : S.tB m = S.tIn (m + 1)) :
    ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)), S.vartheta 1 t = P.sStar := by
  intro t ht
  rw [← Wwin_eq hB] at ht
  exact hii.2.2.2.2 t ht

/-- From `HoldLengths`: the covector of the first layer has length one on the stage window. -/
private theorem rigid_base {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hvi : HoldLengths W L P ε εs N1 k S m)
    (hB : S.tB m = S.tIn (m + 1)) :
    ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)), ‖S.zeta 1 t‖ = 1 := by
  intro t ht
  rw [← Wwin_eq hB] at ht
  exact hvi.1 t ht

/-- From `HoldOlderLayers`: the relative tilt of every layer `2 ≤ j ≤ m` is at most
`(1 + varthetaUpTol) s_j`. -/
private theorem vartheta_upper {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (hii : HoldOlderLayers W L P ε εs N1 k S m) (hB : S.tB m = S.tIn (m + 1)) :
    ∀ j, 2 ≤ j → j ≤ m → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
      S.vartheta j t ≤ (1 + (HypConsts.ofLetters W L P εs).varthetaUpTol) * S.sTilt P N1 k j := by
  intro j hj hjm t ht
  rcases Nat.lt_or_ge j m with hlt | hge
  · exact vartheta_upper_old hii hB j hj (by omega) t ht
  · have hjm' : j = m := le_antisymm hjm hge
    subst hjm'
    rw [← Wwin_eq hB] at ht
    exact hii.2.2.2.1 t ht

/-- From the landing values: at `tIn (m + 1)` the tilt of layer `m - 1` is at most `phiPast s_m`. -/
private theorem past_phi_land {W : StageWindows} {L : StageLetters} {P : DesignParams} {εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hLV : LandingValues W L P εs N1 k S m)
    (hB : S.tB m = S.tIn (m + 1)) :
    |S.phi (m - 1) (S.tIn (m + 1))| ≤
      (HypConsts.ofLetters W L P εs).phiPast * S.sTilt P N1 k m := by
  rw [← hB]
  exact (hLV.2.2.2.1).2.1

/-- From `HoldLayerBelow`: the vorticity of layer `m - 1` is at most `OmegaPast σ_{m-1}` on the
stage window. -/
private theorem past_Omega {W : StageWindows} {L : StageLetters} {P : DesignParams} {εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} (hiii : HoldLayerBelow W L P εs N1 k S m)
    (hB : S.tB m = S.tIn (m + 1)) :
    ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
      |S.Omega (m - 1) t| ≤ (HypConsts.ofLetters W L P εs).OmegaPast * S.sigma (m - 1) := by
  intro t ht
  rw [← Wwin_eq hB] at ht
  exact hiii.2.2.2.2 t ht

/-- The carried facts `CloseStep.CarryFacts` at stage `m`, with the constants chosen from the
letters, from the hold steps, the landing values and the bounds on the shear mass of layer
`m - 1`. -/
theorem carryFacts_of_steps' {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (hii : HoldOlderLayers W L P ε εs N1 k S m) (hiii : HoldLayerBelow W L P εs N1 k S m)
    (hvi : HoldLengths W L P ε εs N1 k S m) (hLV : LandingValues W L P εs N1 k S m)
    (hB : S.tB m = S.tIn (m + 1))
    (hsm : IntervalIntegrable (fun u ↦ |S.Omega (m - 1) u|) volume (S.tIn m) (S.tB m) ∧
      (∫ u in (S.tOne m)..(S.tB m), |S.Omega (m - 1) u|) * Real.sin (S.sTilt P N1 k m) ≤
        1 / 2 + (HypConsts.ofLetters W L P εs).shearMassTol ∧
      (∫ u in (S.tIn m)..(S.tOne m), |S.Omega (m - 1) u|) * Real.sin (S.sTilt P N1 k m) ≤
        (HypConsts.ofLetters W L P εs).shearMassTol) :
    CloseStep.CarryFacts (HypConsts.ofLetters W L P εs) P N1 k S m where
  vartheta_upper := vartheta_upper hii hB
  vartheta_antitone := vartheta_antitone hii hB
  vartheta_lograte := vartheta_lograte hii hB
  vartheta_one := vartheta_one hii hB
  Omega_monotone := Omega_monotone hii hB
  Omega_incr := Omega_incr hii hB
  rho_monotone := rho_monotone hii hB
  rho_incr := rho_incr hii hB
  P_pos_after := P_pos_after hii hB
  logP := logP hii hB
  Aratio_old := Aratio_old hii hB
  past_phi := past_phi hii hB
  past_phi_land := past_phi_land hLV hB
  past_Omega := past_Omega hiii hB
  rigid_base := rigid_base hvi hB
  shear_mass := hsm

end CarryFromSteps
end StageAux
end Skeleton
end AffineCore
