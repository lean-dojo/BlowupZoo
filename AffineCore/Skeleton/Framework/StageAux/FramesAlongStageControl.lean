/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Skeleton.Framework.StageAux.FrameAlongRun

/-!
# Continuity of the strain along a stage run

The strain `Dbelow` evaluated along a solution of the stage field is continuous in time when the
control is continuous on the regularity domain: for any such control
(`continuousOn_Dbelow_of_solvesOn`), for the growth control (`continuousOn_Dbelow_growth`) and for
the steering control (`continuousOn_Dbelow_field`). These are the continuity hypotheses of Lemma
4.4.
-/

public section

noncomputable section

open Set

open scoped ContDiff

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace FramesAlongStageControl

/-- A control continuous on the regularity domain is continuous along a continuous path in
`Uopen`. -/
private theorem continuousOn_along {m : ℕ} {P : Planting m} {th : StageField.Thresholds}
    {u : ℝ → StageState m → ℝ}
    (hu : ContinuousOn (fun p : ℝ × StageState m ↦ u p.1 p.2) (Regularity.W P th))
    {a b : ℝ} {x : ℝ → StageState m} (hx : ContinuousOn x (Icc a b))
    (hU : ∀ s ∈ Icc a b, x s ∈ StageField.Uopen th P) :
    ContinuousOn (fun s ↦ u s (x s)) (Icc a b) :=
  hu.comp (continuousOn_id.prodMk hx) fun s hs ↦ Regularity.mem_W.2 (hU s hs)

/-- The growth control is continuous along a continuous path in `Uopen` for a smooth ramp
profile. -/
theorem continuousOn_growthControl_along {m : ℕ} {pr : SteerProfiles} {P : Planting m}
    {th : StageField.Thresholds} (hth : th.Nonneg) (hη : ContDiff ℝ ∞ pr.eta)
    {a b : ℝ} {x : ℝ → StageState m} (hx : ContinuousOn x (Icc a b))
    (hU : ∀ s ∈ Icc a b, x s ∈ StageField.Uopen th P) :
    ContinuousOn (fun s ↦ StageField.growthControl pr P s (x s)) (Icc a b) := by
  unfold StageField.growthControl
  exact continuousOn_along (u := fun t y ↦ Readings.feedback pr.eta P t y (m - 1))
    (Regularity.contDiffOn_feedback (P := P) hth hη (m - 1) (by omega)).continuousOn hx hU

/-- Along a solution of the stage field in `Uopen` with a continuous control, `Dbelow` is
continuous. -/
private theorem continuousOn_Dbelow_of_solvesOn {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {th : StageField.Thresholds} (hth : th.Nonneg) (hη : Continuous eta)
    {u : ℝ → StageState m → ℝ}
    (hu : ContinuousOn (fun p : ℝ × StageState m ↦ u p.1 p.2) (Regularity.W P th))
    {U : Set (StageState m)} (hUU : U ⊆ StageField.Uopen th P) {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (j : ℕ) :
    ContinuousOn (fun s ↦ Readings.Dbelow eta P s (x s) (u s (x s)) j) (Icc a b) :=
  FrameAlongRun.continuousOn_Dbelow_along hη hx j
    (continuousOn_along hu hx.cont fun s hs ↦ hUU (hx.mem s hs))
    fun k _ s hs ↦
      Regularity.zeta_ne (p := (s, x s)) hth (Regularity.mem_W.2 (hUU (hx.mem s hs))) k

/-- Along a solution of the growth field in `Uopen`, `Dbelow` is continuous. -/
theorem continuousOn_Dbelow_growth {m : ℕ} {pr : SteerProfiles} {P : Planting m}
    {th : StageField.Thresholds} (hth : th.Nonneg) (hη : ContDiff ℝ ∞ pr.eta)
    {U : Set (StageState m)} (hUU : U ⊆ StageField.Uopen th P) {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.growthField pr P) U a b x) (j : ℕ) :
    ContinuousOn (fun s ↦ Readings.Dbelow pr.eta P s (x s)
      (StageField.growthControl pr P s (x s)) j)
      (Icc a b) := by
  have hu : ContinuousOn (fun p : ℝ × StageState m ↦ StageField.growthControl pr P p.1 p.2)
      (Regularity.W P th) := by
    unfold StageField.growthControl
    exact (Regularity.contDiffOn_feedback (P := P) hth hη (m - 1) (by omega)).continuousOn
  exact continuousOn_Dbelow_of_solvesOn (u := StageField.growthControl pr P) hth hη.continuous hu
    hUU hx j

/-- Along a solution of the steering field in `Uopen`, `Dbelow` is continuous. -/
theorem continuousOn_Dbelow_field {m : ℕ} {pr : SteerProfiles} {P : Planting m}
    {th : StageField.Thresholds} (c : StageClock) (F : StageFrozen) (hth : th.Nonneg)
    (hη : ContDiff ℝ ∞ pr.eta) (hη2 : ContDiff ℝ ∞ pr.eta2)
    {U : Set (StageState m)} (hUU : U ⊆ StageField.Uopen th P) {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.field pr P c F) U a b x) (j : ℕ) :
    ContinuousOn (fun s ↦ Readings.Dbelow pr.eta P s (x s) (StageField.control pr P c F s (x s)) j)
      (Icc a b) :=
  continuousOn_Dbelow_of_solvesOn (u := StageField.control pr P c F) hth hη.continuous
    (Regularity.contDiffOn_control (P := P) c F hth hη hη2).continuousOn hUU hx j

end FramesAlongStageControl
end StageAux
end Skeleton
end AffineCore

end
