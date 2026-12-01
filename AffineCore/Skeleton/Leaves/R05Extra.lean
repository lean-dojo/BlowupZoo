/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.OldStrain

/-!
# Closed forms of part (d) of Lemma 4.13

Part (d) of Lemma 4.13 is the recovery during the steer. Its closed forms quantify over every datum
in standing with admissible orders and schedule facts, every stage, every kick in `[0, lamMax]`,
every path and every time: `OldStrainDriftAlongStatement` for the newest layer and
`OlderLayersDriftAlongStatement` for the older layers, read through `readoutOfCurve`.
-/

public section

open Real Set MeasureTheory Filter Topology
open scoped ContDiff


namespace AffineCore
namespace StageAnalysis

/-- Part (d) of Lemma 4.13 for every datum in standing, every stage `n + 1`, kick
`lam ∈ [0, lamMax]`, path `x` and time `c`. -/
@[expose] def OldStrainDriftAlongStatement : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦ KAdmissible P k →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
    ∀ (n : ℕ) (lam : ℝ), lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)) →
    ∀ (x : ℝ → StageState (n + 1)) (c : ℝ),
      OldStrainDriftAlong W L P ε εs N1 k (Protocol.readout W P N1 k) n lam x c

/-- The same recovery for the older layers, with the readout of the path `x` through
`readoutOfCurve`. -/
@[expose] def OlderLayersDriftAlongStatement : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦ KAdmissible P k →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
    ∀ (n : ℕ) (lam : ℝ), lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)) →
    ∀ (x : ℝ → StageState (n + 1)) (c : ℝ),
  let S := Protocol.readout W P N1 k
  let R := Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x
  1 ≤ n →
  S.sigma = (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).sigma →
  S.tIn = (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).tIn →
  S.tA = (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).tA →
  S.tOne = (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).tOne →
  S.tB = (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).tB →
  x (S.tIn (n + 1)) = (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).x0 →
  (∀ j : ℕ, j ≤ n + 1 →
    (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).M j
        (S.tIn (n + 1)) = S.M j (S.tIn (n + 1)) ∧
    (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).Theta j
        (S.tIn (n + 1)) = S.Theta j (S.tIn (n + 1)) ∧
    (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).Omega j
        (S.tIn (n + 1)) = S.Omega j (S.tIn (n + 1))) →
  (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).psi (S.tIn (n + 1)) =
    S.psi (S.tIn (n + 1)) →
  ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
      (S.tIn (n + 1)) c x →
  hypH W L P ε εs N1 k S (n + 1) →
  S.tIn (n + 1) ≤ c → c - S.tIn (n + 1) ≤ 2 * (W.CS / S.sigma (n + 1 - 2)) →
  (∀ t ∈ Icc (S.tIn (n + 1)) c,
    (∀ j : ℕ, 1 ≤ j → j ≤ n + 1 - 2 →
      1 / 2 * W.cW * R.sigma j ≤ R.Omega j t ∧ R.Omega j t ≤ 2 * W.CW * R.sigma j ∧
      (Window.relTol (2 * ε)).Mem (R.Aamp P N1 j t / R.sigma j ^ 2)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ n + 1 - 1 →
      1 / 2 * W.cvth * R.sTilt P N1 k j ≤ R.vartheta j t ∧
      R.vartheta j t ≤ 2 * W.Cvth * R.sTilt P N1 k j) ∧
    (2 ≤ n → |R.phi (n + 1 - 1) t| ≤ W.cvth / 4 * R.sTilt P N1 k (n + 1 - 1))) →
  ∀ t ∈ Icc (S.tIn (n + 1)) c,
    (∀ j : ℕ, 1 ≤ j → j + 1 ≤ n →
      S.Omega j (S.tIn (n + 1)) ≤ R.Omega j t ∧
      R.Omega j t - S.Omega j (S.tB (j + 1)) ≤
        L.kOmRate * S.sigma j ^ 2 * S.sTilt P N1 k (j + 1) * (t - S.tB (j + 1)) ∧
      (1 / 3 - L.kOmegaLand * εs) * S.sigma j ≤ R.Omega j t ∧
      R.Omega j t ≤
        (1 + W.vbar + L.kOmegaLand * εs) * S.sigma j +
          L.kOmRate * S.sigma j ^ 2 * S.sTilt P N1 k (j + 1) * (t - S.tB (j + 1)) ∧
      1 - L.kAmpHold * εs ≤ R.Aamp P N1 j t / S.sigma j ^ 2 ∧
      R.Aamp P N1 j t / S.sigma j ^ 2 ≤ 1 + L.kAmpHold * εs ∧
      0 < R.Pamp j t ∧
      |Real.log (R.Pamp j t / S.Pamp j (S.tB j))| ≤
        L.kLogPRate * (S.sigma (j - 1) ^ 2 * S.sTilt P N1 k j / S.sigma j) * (t - S.tB j)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ n →
      0 ≤ R.rho j t - S.rho j (S.tIn (n + 1)) ∧
      R.rho j t - S.rho j (S.tB j) ≤
        L.kRhoRate * S.sTilt P N1 k j * S.sigma (j - 1) * (t - S.tB j)) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ n →
      (2 / 3 - L.kVarthetaFloor * εs) * S.sTilt P N1 k j ≤ R.vartheta j t ∧
      R.vartheta j t ≤ S.vartheta j (S.tIn (n + 1))) ∧
    R.vartheta 1 t = P.sStar

end StageAnalysis
end AffineCore
