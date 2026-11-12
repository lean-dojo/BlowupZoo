/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates

/-!
# The expansion of the normal gradient: statements

We name the statements about the growth phase of a generic stage, read for leaf data `d` along a
growth run `x` (`Along`: a solution of the growth field from the planted state in the assumed growth
bands). The normal gradient `calGState` seen by the new layer (the base and each layer below, times
the sine of its angle to the new layer) is close to the previous layer's gradient times the sine of
the relative tilt, and the four inputs `I1` to `I4` state the pieces: the previous gradient ratio
near one, the old layers' contribution small, the relative tilt in `[(1 - K εs) s, s]`, the covector
length near one. The conclusions are windows for `calGState` (`GWindowAlong`), for the rate
`sqrt (a b)` (`GammaWindowAlong`), for the slope `u*` (`UstarWindowAlong`) and for the ratio of
`N / σ` to `u*` (`EigenRatioAlong`), and the claims `TrackingClaim` and `HitTauClaim` used for the
hit time.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GExpansion

open BoxesGrowth Protocol Leaves GrowthReadings RecoverGTop

/-- The constant `1 + 8 Cvth` of the old-layer term in the growth-rate expansion. -/
@[expose] def K_og (W : LemmaSWindows) : ℝ := 1 + 8 * W.Cvth



/-- `x` is a growth run of stage `j` up to `c`: it solves the growth field from the planted state,
stays in the assumed growth bands and satisfies the recovered growth conditions `GrowthRecAt` at
every time. -/
@[expose] def Along (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) : Prop :=
  ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin c x ∧
    x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0 ∧
    (∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c, ((recordOf d).gBoxes d.pd d.j).InAssumed
      (x t)) ∧
    (∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c, RecoverGTop.GrowthRecAt d (x t))

/-- Input 1: along the run the gradient ratio `Aamp_prev / σ²` of the previous layer is within
`KA εs` of one. -/
@[expose] def I1 (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) (KA : ℝ) : Prop :=
  ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    |Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1,
      by omega⟩ / sigJ d ^ 2 - 1| ≤ KA * d.epsS

/-- Input 2: along the run `calGState` differs from `Aamp_prev sin (relTilt)` by at most
`Kog εs σ² s`, the contribution of the older layers. -/
@[expose] def I2 (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) (Kog : ℝ) : Prop :=
  ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    |GrowthReadings.calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) -
        Readings.Aamp (Readout.stageSetup d.pd d.j).P (x t) ⟨d.j - 1, by omega⟩ *
          Real.sin (relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j))| ≤
      Kog * d.epsS * (sigJ d ^ 2 * sAngG d)

/-- Input 3: along the run the relative tilt of the new layer lies in `[(1 - KE1CS εs) s, s]`. -/
@[expose] def I3 (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) (KE1CS : ℝ) : Prop :=
  ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    (1 - KE1CS * d.epsS) * sAngG d ≤ relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) ∧
      relTilt (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j) ≤ sAngG d

/-- Input 4: along the run the covector length of the new layer lies in
`[e^{-Krho εs}, e^{Krho εs}]`. -/
@[expose] def I4 (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) (Krho : ℝ) : Prop :=
  ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    Real.exp (-(Krho * d.epsS)) ≤ ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t)
      (Fin.last d.j)‖ ∧
      ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)‖ ≤ Real.exp
        (Krho * d.epsS)

/-- Along the run `calGState / (σ² sin s)` lies in `[1 - K εs, 1 + K εs]`. -/
@[expose] def GWindowAlong (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) (K : ℝ) : Prop :=
  ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    1 - K * d.epsS ≤
        GrowthReadings.calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
          (Fin.last d.j) /
          (sigJ d ^ 2 * Real.sin (sAngG d)) ∧
      GrowthReadings.calGState d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) /
          (sigJ d ^ 2 * Real.sin (sAngG d)) ≤ 1 + K * d.epsS

/-- The claim that a run with inputs `I1`, `I2`, `I3` and `(KA + KE1CS + 2 Kog) εs ≤ 1/2` satisfies
`GWindowAlong` with constant `KA + KE1CS + 2 Kog`. -/
@[expose]
def GWindowClaim (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) (KA KE1CS Kog : ℝ) : Prop :=
  Along d c x → I1 d c x KA → I2 d c x Kog → I3 d c x KE1CS →
    (KA + KE1CS + 2 * Kog) * d.epsS ≤ 1 / 2 → GWindowAlong d c x (KA + KE1CS + 2 * Kog)

/-- `u` lies within the factor `1 ± ν` of `u*`. -/
@[expose] def TrackingClaim (nu u ustar : ℝ) : Prop := (1 - nu) * ustar ≤ u ∧ u ≤ (1 + nu) * ustar

/-- The hit-time claim: the rate is within `1 ± Kg εs` of `Γ`, the hit time `τ` within `1 ± 2 Kg εs`
of `L / Γ` and at least `1/Γ`, and `τ + (2 + 1/L)/Γ ≤ (1 + Klen εs) / σ''`. -/
@[expose] def HitTauClaim (Kg Klen εs Γ L σpp rate τ : ℝ) : Prop :=
  ((1 - Kg * εs) * Γ ≤ rate ∧ rate ≤ (1 + Kg * εs) * Γ) ∧
  ((1 - 2 * Kg * εs) * (L / Γ) ≤ τ ∧ τ ≤ (1 + 2 * Kg * εs) * (L / Γ)) ∧
  Γ⁻¹ ≤ τ ∧
  τ + (2 + L⁻¹) / Γ ≤ (1 + Klen * εs) / σpp

/-- Along the run `sqrt (a b)` lies within `1 ± Kgam εs` of `σ sin s`. -/
@[expose]
def GammaWindowAlong (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) (Kgam : ℝ) : Prop :=
  ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    (1 - Kgam * d.epsS) * (sigJ d * Real.sin (sAngG d)) ≤
        Real.sqrt (Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
          (Fin.last d.j) *
          Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)) ∧
      Real.sqrt (Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) *
          Readings.bcoef (Readout.stageSetup d.pd d.j).P (x t) (Fin.last d.j)) ≤
        (1 + Kgam * d.epsS) * (sigJ d * Real.sin (sAngG d))

/-- Along the run the slope `u*` lies within `1 ± Ku εs` of `N |ζ| / σ`. -/
@[expose]
def UstarWindowAlong (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) (Ku : ℝ) : Prop :=
  ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    (1 - Ku * d.epsS) * (NTopG d * ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t)
      (Fin.last d.j)‖ / sigJ d) ≤
        Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) ∧
      Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t) (Fin.last d.j) ≤
        (1 + Ku * d.epsS) * (NTopG d * ‖Readings.zeta (Readout.stageSetup d.pd d.j).P (x t)
          (Fin.last d.j)‖ / sigJ d)

/-- Along the run `(N / σ) / u*` lies within `1 ± Ke εs` of one. -/
@[expose]
def EigenRatioAlong (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) (Ke : ℝ) : Prop :=
  ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    1 - Ke * d.epsS ≤
        (NTopG d / sigJ d) / Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
          (Fin.last d.j) ∧
      (NTopG d / sigJ d) / Readings.ustar d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t (x t)
        (Fin.last d.j) ≤
        1 + Ke * d.epsS

end GExpansion
end StageAux
end Skeleton
end AffineCore
