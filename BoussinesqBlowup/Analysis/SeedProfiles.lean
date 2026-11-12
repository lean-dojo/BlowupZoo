/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Analysis.Kit

/-!
# Seed profiles

`IsSeedProfile` describes the envelope a layer starts from: smooth with support in the unit disc,
with values in `[0, 1]`, equal to one on the disc of radius one half, and even in each coordinate
separately.
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BoussinesqBlowup.Analysis

/-- A seed profile: smooth with support in the unit disc, values in `[0, 1]`, equal to one on the
disc of radius `1/2`, and even in each coordinate separately. -/
structure IsSeedProfile (f : ℝ^2 → ℝ) : Prop where
  /-- The profile is smooth with closed support inside the open unit disc. -/
  smooth : SmoothCompactSupportInBall f
  /-- The profile takes values in `[0, 1]`. -/
  range : ∀ x, 0 ≤ f x ∧ f x ≤ 1
  /-- The profile equals one on the closed disc of radius `1/2`. -/
  eq_one : ∀ x : ℝ^2, ‖x‖ ≤ 1/2 → f x = 1
  /-- The profile is even in the first coordinate. -/
  even1 : ∀ x : ℝ^2, f (!₂[-(x 0), x 1]) = f x
  /-- The profile is even in the second coordinate. -/
  even2 : ∀ x : ℝ^2, f (!₂[x 0, -(x 1)]) = f x

end BoussinesqBlowup.Analysis
