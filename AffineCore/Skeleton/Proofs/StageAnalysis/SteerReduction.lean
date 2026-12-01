/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Reduction

/-!
# Lemma 4.14 from its parts

We prove `SteerReductionStatement`, Lemma 4.14 along every member of the kick family, as the
conjunction of the recovery part `R0` and the model parts `M1` to `M4`, each taken as a hypothesis
in its closed form `SteerReduction*Statement`.
-/

public section

namespace AffineCore.StageAnalysis

/-- Lemma 4.14 holds along the kick family once its five parts `R0`, `M1`, `M2`, `M3` and `M4`
do. -/
theorem SteerReductionStatement.proof (hR0 : SteerReductionAnglesStatement)
    (hM1 : SteerReductionLengthStatement)
    (hM2 : SteerReductionVorticityStatement) (hM3 : SteerReductionSlopeStatement)
    (hM4 : SteerReductionAmplitudeStatement) :
    SteerReductionStatement :=
  fun W L P ε εs N1 k hW hL hD hP hC hε hε' hεs hSm hk hSF m lam t' hND ↦
    ⟨hR0 W L P ε εs N1 k hW hL hD hP hC hε hε' hεs hSm hk hSF m lam t' hND,
      hM1 W L P ε εs N1 k hW hL hD hP hC hε hε' hεs hSm hk hSF m lam t' hND,
      hM2 W L P ε εs N1 k hW hL hD hP hC hε hε' hεs hSm hk hSF m lam t' hND,
      hM3 W L P ε εs N1 k hW hL hD hP hC hε hε' hεs hSm hk hSF m lam t' hND,
      hM4 W L P ε εs N1 k hW hL hD hP hC hε hε' hεs hSm hk hSF m lam t' hND⟩

end AffineCore.StageAnalysis
