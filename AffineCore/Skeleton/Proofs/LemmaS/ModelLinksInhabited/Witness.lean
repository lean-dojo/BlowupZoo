/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.LemmaS.ModelLinks

/-!
# Witness stage letters for the model links

We define the witness stage letters `modelLinksInhabitedWit`: each letter `kX` is set to its witness
value `modelLinksInhabitedK*`, the maximum of `1` and every lower bound that `Dominates` or a link
puts on it. The constants `K` of the parts of Lemma 4.15 enter through `ModelLinksInhabitedKs`. We
prove that the witness letters are valid (`wit_valid`) and dominate the windows and the design
(`wit_dominates`), with the floors `kEpsA_ge`, `kChi1_ge`, `kRed_ge` and the like used by the links.
-/

public section

noncomputable section

open Set Real MeasureTheory

namespace AffineCore
namespace LemmaS

namespace ModelLinksInhabited

/-- The constants `K` of the estimates of Lemma 4.15 that the witness letters must absorb, one for
each link of `ModelLinks` that carries a constant. -/
structure ModelLinksInhabitedKs where
  /-- The constant of the `landingW` estimate, the landed vorticity in `[1/3 - K δ, 1 + v̄ + K δ]`,
  absorbed by `kOmegaLand`, `kWitness` and `kDsym`. -/
  landingW : ℝ
  /-- The constant of the `rhoSteer` estimate, the covector length in the steer,
  `log χ ∈ [-K δ, log(3/2) + K δ]`, absorbed by `kRhoLand`. -/
  rhoSteer : ℝ
  /-- The constant of the `landingGain` estimate, the gain of the steer, absorbed by `kGain`,
  `kGainAll` and `kAmpLand`. -/
  landingGain : ℝ
  /-- The constant of the `mu` estimate, the kick window at the landing, absorbed by `kMu`. -/
  mu : ℝ
  /-- The constant of the `endSign` estimate, the signs of the landing function at no kick and at
  the largest kick, with `K δ` below `1/2` and below `cLam - v̄`. -/
  endSign : ℝ
  /-- The constant of the `C1` estimate, (C1), `W ≥ -K δ` before the kick, absorbed by
  `kOmegaPrev`. -/
  C1 : ℝ
  /-- The constant of the `C2` estimate, (C2), `χ/χ₁ ≥ 1 - K δ` before the kick, absorbed by `kChi`
  and `kPhiSteer`. -/
  C2 : ℝ
  /-- The constant of the `C3` estimate, (C3), the upper bounds on `W` before the kick, absorbed by
  `kOmegaLand`. -/
  C3 : ℝ
  /-- The constant of the `C5` estimate, (C5), the bounds on `ksteer`, absorbed by `kSteerMass`. -/
  C5 : ℝ
  /-- The constant of the `C11` estimate, (C11), the upper bounds on `W` during the kick, absorbed
  by `kOmegaPrev` and `kDsym`. -/
  C11 : ℝ
  /-- The constant of the `C12` estimate, (C12), `χ/χ₁ ∈ [1 - K δ, 3/2 + K δ]` during the kick,
  absorbed by `kChi`, the tilt letters `kVarthetaLand`, `kVarthetaHi`, `kVarthetaFloor` and
  `kAmpLand`. -/
  C12 : ℝ
  /-- The constant of the `C13` estimate, (C13), the monotone decrease and bounds of `v` during the
  kick, absorbed by `kOmegaPrev`, `kVsteer` and `kDsym`. -/
  C13 : ℝ
  /-- The constant of the `C14` estimate, (C14), `log P` within `K δ` of its value at clock `1`
  during the kick, absorbed by `kGainAll`. -/
  C14 : ℝ
  /-- The constant of the `steerMass` estimate, the steer masses, absorbed by `kSteerMass` and
  `kDsym`, with the smallness of the growth and blend drifts that the steer mass needs. -/
  steerMass : ℝ

/-- Witness value of `kClock`, the relative gap between the new scale `σ_m²` and the landed gradient
`A_m`: the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKClock : ℝ := max 1 (max (1) (((max 1 (2)))))
/-- Witness value `max 1 ((9 / 2) * W.Cvth)` of `kOmRate`, the rate bound for the vorticity of an
older layer in units of `σ_j² s_{j+1}`. -/
def modelLinksInhabitedKOmRate (W : LemmaSWindows) : ℝ := max 1 ((9 / 2) * W.Cvth)
/-- Witness value of `kOmegaIncr`, the growth of the vorticity of an older layer during a stage, in
units of `s_{j+1} σ_j`: the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKOmegaIncr (W : LemmaSWindows) : ℝ :=
  max 1 (max ((3 / 2) * (3 * W.Cvth) * W.CT) ((modelLinksInhabitedKOmRate W) * W.CT))
/-- Witness value `max 1 (10 * W.CW * W.Cvth)` of `kRhoRate`, the rate bound for `log |ζ_j|` in
units of `s_j σ_{j-1}`. -/
def modelLinksInhabitedKRhoRate (W : LemmaSWindows) : ℝ := max 1 (10 * W.CW * W.Cvth)
/-- Witness value of `kRhoIncr`, the growth of `log |ζ_j|` of an older layer since its landing, in
units of `s_j`: the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKRhoIncr (W : LemmaSWindows) : ℝ :=
  max 1 ((modelLinksInhabitedKRhoRate W) * W.CT)
/-- Witness value `max 1 (1 / 2 + 15 / 2 * W.Cvth)` of `kCalG`, the bound on the growth coefficients
`𝒢_j` in units of `σ_{j-1}² s_j`. -/
def modelLinksInhabitedKCalG (W : LemmaSWindows) : ℝ := max 1 (1 / 2 + 15 / 2 * W.Cvth)
/-- Witness value of `kLogPRate`, the rate bound for the log amplitude of an older layer: the
maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKLogPRate (W : LemmaSWindows) : ℝ :=
  max 1 (2 * (modelLinksInhabitedKCalG W) * max (2 * W.CW) (max (2 * W.CWall) (W.vbar + 3 / 2)))
/-- Witness value of `kLogPHold`, the drift of the log amplitude of an older layer, in units of
`εs s_j`: the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKLogPHold (W : LemmaSWindows) : ℝ :=
  max 1 (max (2 * (modelLinksInhabitedKCalG W) *
      max (2 * W.CW) (max (2 * W.CWall) (W.vbar + 3 / 2)) * W.CT)
      ((modelLinksInhabitedKLogPRate W) * W.CT))
/-- Witness value of `kKappa`, the tolerance of `κ` below `sin s_m`: the maximum of `1` and the
lower bounds the proof puts on it. -/
def modelLinksInhabitedKKappa (W : LemmaSWindows) : ℝ :=
  max 1 (max ((modelLinksInhabitedKRhoRate W) * W.CS)
      (max ((modelLinksInhabitedKRhoIncr W) + (modelLinksInhabitedKRhoRate W) * W.CT)
        ((modelLinksInhabitedKRhoIncr W) + 2 * ((modelLinksInhabitedKRhoRate W) * W.CT))))
/-- Witness value of `kARate`, the rate bound for the gradient ratio of an older layer: the maximum
of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKARate (W : LemmaSWindows) : ℝ :=
  max 1 (2 * ((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKLogPRate W)))
/-- Witness value of `kEpsA`, the bound on the relative deviation `epsA` of the gradient of the
layer below: the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKEpsA (W : LemmaSWindows) : ℝ :=
  max 1 (max ((modelLinksInhabitedKClock) + 2 * (modelLinksInhabitedKRhoRate W) * W.CS +
      8 * (modelLinksInhabitedKCalG W) * W.CWall * W.CS) ((modelLinksInhabitedKClock) +
      4 * (modelLinksInhabitedKRhoIncr W) + 4 * (modelLinksInhabitedKARate W) * W.CT))
/-- Witness value `max 1 (40 * W.CW * W.Cvth ^ 2)` of `kE1`, the bound on the error term `E1` in
units of `s_m 𝔰_m`. -/
def modelLinksInhabitedKE1 (W : LemmaSWindows) : ℝ := max 1 (40 * W.CW * W.Cvth ^ 2)
/-- Witness value of `kF`, the bound on the blend remainder `Fblend`: the maximum of `1` and the
lower bounds the proof puts on it. -/
def modelLinksInhabitedKF (W : LemmaSWindows) : ℝ :=
  max 1 ((modelLinksInhabitedKE1 W) + 4 * (W.Cvth + 1) * (modelLinksInhabitedKRhoRate W))
/-- Witness value of `kBlendPrev`, the size of the layer below during the blend, within
`kBlendPrev εs` of flat: the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKBlendPrev (W : LemmaSWindows) : ℝ :=
  max 1 (3 * Real.exp 1 * (modelLinksInhabitedKF W))
/-- Witness value `max 1 (88 * W.CW * W.Cvth ^ 2 * W.CS)` of `kGrowthDrift`, the drift of the tilt
and of the length of the newest covector during growth. -/
def modelLinksInhabitedKGrowthDrift (W : LemmaSWindows) : ℝ :=
  max 1 (88 * W.CW * W.Cvth ^ 2 * W.CS)
/-- Witness value of `kBlendDrift`, the drift of the newest layer during the blend: the maximum of
`1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKBlendDrift (W : LemmaSWindows) : ℝ :=
  max 1 (((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKE1 W)) +
      (4 * W.Cvth + 8 * W.Cvth ^ 2 + 1) * (modelLinksInhabitedKBlendPrev W) +
      (modelLinksInhabitedKGrowthDrift W))
/-- Witness value of `kChi1`, the tolerance of the covector length `χ₁` at the start of the steer
around one: the maximum of `1` and the lower bounds the proof puts on it. -/
def kChi1 (W : LemmaSWindows) : ℝ :=
  max 1 (2 * ((modelLinksInhabitedKGrowthDrift W) + (modelLinksInhabitedKBlendDrift W)))
/-- Witness value of `kE4`, the bound on the relative error `e4` of the horizontal component at the
start of the steer: the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKE4 (W : LemmaSWindows) : ℝ :=
  max 1 (max (4 * (modelLinksInhabitedKBlendPrev W))
      (2 * ((kChi1 W) + (modelLinksInhabitedKBlendDrift W))))
/-- Witness value `max 1 (4 * W.Cvth + 2)` of `kOldGrad`, the bound on the older gradient seen by
the newest layer, in units of `εs σ_{m-1}² s_m`. -/
def kOldGrad (W : LemmaSWindows) : ℝ := max 1 (4 * W.Cvth + 2)
/-- Witness value of `kRed`, the tolerance of the coefficients of the read-off steer model around
their model values: the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKRed (W : LemmaSWindows) (P : DesignParams) : ℝ :=
  max 1 (max ((modelLinksInhabitedKKappa W) * (1 + W.Cvth ^ 2) + 2 * W.Cvth ^ 2)
      (max ((modelLinksInhabitedKEpsA W) + (modelLinksInhabitedKKappa W) +
        (modelLinksInhabitedKEpsA W) * (modelLinksInhabitedKKappa W))
      (max (2 * (modelLinksInhabitedKKappa W))
        (max ((modelLinksInhabitedKKappa W) + (modelLinksInhabitedKE4 W) +
          (modelLinksInhabitedKKappa W) * (modelLinksInhabitedKE4 W))
      (max (4 * (modelLinksInhabitedKKappa W) + (modelLinksInhabitedKE4 W) +
        2 * (modelLinksInhabitedKKappa W) * (modelLinksInhabitedKE4 W))
      (max (6 * (modelLinksInhabitedKRhoRate W))
        (max (4 * (2 * W.Cphi + 4 * W.Cvth) ^ 2 + 32 * W.Cvth ^ 2 * (1 + P.cLam * P.H2))
          (max (4 * (kOldGrad W))
            (max (16 * (W.Cvth + 1) * P.cLam * P.H2)
              (16 * (W.Cvth + 1) * P.cLam * P.H2 + 51))))))))))
/-- Witness value of `kW0`, the bound on the normalized vorticity `W` of the layer below at the
start of the steer: the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKW0 (W : LemmaSWindows) : ℝ := max 1 ((modelLinksInhabitedKBlendPrev W))
/-- Witness value of `kLogCoef`, the bound on the logarithmic derivatives of the coefficients `a`
and `b`: the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKLogCoef (W : LemmaSWindows) (P : DesignParams) : ℝ :=
  max 1 (max (16384 * W.CW * W.Cvth ^ 2)
      (16000 * W.CW + 1600 * (modelLinksInhabitedKBlendPrev W) + 720 * P.H1p +
        9000 * W.CW * W.Cvth))
/-- Witness value of `kTrack`, the relative tolerance of the slope `Ω/Θ` around the growing mode
`√(b/a)`: the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKTrack (W : LemmaSWindows) (P : DesignParams) : ℝ :=
  max 1 ((modelLinksInhabitedKLogCoef W P))
/-- Witness value of `kGyr`, the relative tolerance of `𝒢_m` around `A_{m-1} κ` during growth: the
maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKGyr (W : LemmaSWindows) : ℝ :=
  max 1 (max ((modelLinksInhabitedKEpsA W) + 2 * (modelLinksInhabitedKGrowthDrift W) + 16)
      (2 * (modelLinksInhabitedKEpsA W) + 4 * (modelLinksInhabitedKRhoIncr W) +
        6 * (modelLinksInhabitedKGrowthDrift W) + 32 * W.Cvth + 6))
/-- Witness value of `kEigen`, the relative tolerance of `√(b/a)` around `N_m e^ρ / σ_{m-1}` and
`N_m / σ_{m-1}`: the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKEigen (W : LemmaSWindows) : ℝ :=
  max 1 (max (2 * (modelLinksInhabitedKEpsA W) + 4 * (modelLinksInhabitedKGrowthDrift W) +
      8 * (((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKE1 W)) +
        (4 * W.Cvth + 8 * W.Cvth ^ 2) * (modelLinksInhabitedKBlendPrev W)) +
      3 * (modelLinksInhabitedKF W) + 8) (16 * (modelLinksInhabitedKEpsA W) +
      48 * (modelLinksInhabitedKRhoIncr W) +
      64 * (modelLinksInhabitedKGrowthDrift W) + 256 * W.Cvth + 40))
/-- Witness value of `kV0`, the tolerance of the normalized slope `v` at the start of the steer
around one: the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKV0 (W : LemmaSWindows) (P : DesignParams) : ℝ :=
  max 1 (max ((modelLinksInhabitedKTrack W P) + (modelLinksInhabitedKBlendDrift W) +
      (modelLinksInhabitedKGyr W) + (modelLinksInhabitedKTrack W P) *
      (modelLinksInhabitedKBlendDrift W) + (modelLinksInhabitedKTrack W P) *
      (modelLinksInhabitedKGyr W) + (modelLinksInhabitedKBlendDrift W) *
      (modelLinksInhabitedKGyr W) + (modelLinksInhabitedKTrack W P) *
      (modelLinksInhabitedKBlendDrift W) * (modelLinksInhabitedKGyr W))
      (((1 + (modelLinksInhabitedKLogCoef W P)) * (1 + (modelLinksInhabitedKEigen W)) *
        (1 + 2 * (modelLinksInhabitedKGyr W)) * (1 + 2 * (kChi1 W))) - 1))
/-- Witness value of `kRhoLand`, the tolerance of `log |ζ|` at a landing, the band
`[-kRhoLand εs, log(3/2) + kRhoLand εs]`: the maximum of `1` and the lower bounds the proof puts on
it. -/
@[expose] def modelLinksInhabitedKRhoLand (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1 (κ.rhoSteer * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)))
/-- Witness value of `kVarthetaLand`, the tolerance of the landed relative tilt, at least
`(2/3 - kVarthetaLand εs) s_m`: the maximum of `1` and the lower bounds the proof puts on it. -/
@[expose] def modelLinksInhabitedKVarthetaLand (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1 ((modelLinksInhabitedKKappa W) + (kChi1 W) + 1 +
      κ.C12 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)))
/-- Witness value of `kChi`, the tolerance of the band of `χ / χ₁` during the steer: the maximum of
`1` and the lower bounds the proof puts on it. -/
@[expose]
def modelLinksInhabitedKChi (W : LemmaSWindows) (P : DesignParams) (κ : ModelLinksInhabitedKs) :
    ℝ :=
  max 1 (max (3 * (kChi1 W))
      (max
        (2 *
          (6 * (((modelLinksInhabitedKBlendPrev W) +
            8 * ((modelLinksInhabitedKE4 W) +
              2 * (4 * ((modelLinksInhabitedKRhoIncr W) +
                2 * ((modelLinksInhabitedKRhoRate W) * W.CT)))) +
            (48 * P.cLam * P.H2 * W.Cvth ^ 2 + 16 * (W.Cphi + 2 * W.Cvth) ^ 2)) +
      2 * (modelLinksInhabitedKRhoRate W)) + 2 * (kChi1 W) +
      (modelLinksInhabitedKBlendPrev W) + 3 * (modelLinksInhabitedKRhoRate W) +
      ((2 * ((modelLinksInhabitedKEpsA W) + 4 * (modelLinksInhabitedKARate W) * W.CT)) +
        4 * (4 * ((modelLinksInhabitedKRhoIncr W) +
          2 * ((modelLinksInhabitedKRhoRate W) * W.CT))) + (modelLinksInhabitedKE4 W) +
        2 * (kChi1 W) +
        4 * ((modelLinksInhabitedKBlendPrev W) +
          8 * ((modelLinksInhabitedKE4 W) +
            2 * (4 * ((modelLinksInhabitedKRhoIncr W) +
              2 * ((modelLinksInhabitedKRhoRate W) * W.CT)))) +
          (48 * P.cLam * P.H2 * W.Cvth ^ 2 + 16 * (W.Cphi + 2 * W.Cvth) ^ 2)) +
        6 * (modelLinksInhabitedKRhoRate W)) / 2 +
      (48 * P.cLam * P.H2 * W.Cvth ^ 2 + 16 * (W.Cphi + 2 * W.Cvth) ^ 2) / 2 +
      2 * (3 + P.cLam) + W.Cvth ^ 2))
        (max ((κ.C2 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
          (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P))) * 3)
      ((κ.C12 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P))) * 3))))
/-- Witness value of `kVarthetaHi`, the tolerance of the relative tilt above the stage tilt,
`ϑ ≤ (1 + kVarthetaHi εs) s`: the maximum of `1` and the lower bounds the proof puts on it. -/
@[expose] def modelLinksInhabitedKVarthetaHi (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1 (max (16 * (modelLinksInhabitedKChi W P κ) + 8 * (kChi1 W) + 1)
      (max
        (2 * (4 * ((modelLinksInhabitedKRhoIncr W) +
          2 * (modelLinksInhabitedKRhoRate W) * W.CT) +
      2 * (((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKE1 W)) +
        (4 * W.Cvth + 8 * W.Cvth ^ 2) * (modelLinksInhabitedKBlendPrev W)) +
      4 * (modelLinksInhabitedKChi W P κ) + 2 * (modelLinksInhabitedKGrowthDrift W)) + 2)
        ((modelLinksInhabitedKKappa W) + 1 +
          κ.C12 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
            (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)))))
/-- Witness value `max 1 (20 * W.CW * W.Cvth)` of `kVarthetaRate`, the rate constant of the decay of
the relative tilts of older layers. -/
def modelLinksInhabitedKVarthetaRate (W : LemmaSWindows) : ℝ := max 1 (20 * W.CW * W.Cvth)
/-- Witness value of `kOmegaLand`, the tolerance of the landed vorticity of the layer below, in
`[1/3, 1 + v̄]` times `σ`: the maximum of `1` and the lower bounds the proof puts on it. -/
@[expose] def modelLinksInhabitedKOmegaLand (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1 (max (κ.landingW * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendPrev W))
      (κ.C3 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendPrev W)))
/-- Witness value of `kAmpHold`, the tolerance of the gradients of older layers around `σ_j²`: the
maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKAmpHold (W : LemmaSWindows) : ℝ :=
  max 1 (max ((modelLinksInhabitedKClock) + 2 * (modelLinksInhabitedKRhoIncr W) +
      2 * (modelLinksInhabitedKLogPHold W))
      (max ((modelLinksInhabitedKClock) + (modelLinksInhabitedKARate W) * W.CT)
        ((modelLinksInhabitedKEpsA W))))
/-- Witness value of `kSigmaSum`, the bound on the strain sums `Σ_j` by the sum of `σ_i s_{i+1}²`:
the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKSigmaSum (W : LemmaSWindows) (P : DesignParams) : ℝ :=
  max 1 (max (16 * W.Cvth ^ 2 * (W.CW + W.CWall + 1)) (60 * W.CW * W.Cvth ^ 2 +
      16 * W.CWall * W.Cvth * (W.Cphi + W.Cvth) +
      16 * P.H1p * (W.Cphi + 2 * W.Cvth) + 8 * P.cLam * P.H2p))
/-- Witness value of `kSigmaEps`, the bound on the strain sums `Σ_j` in units of `εs Γ_m / L_m`: the
maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKSigmaEps (W : LemmaSWindows) (P : DesignParams) : ℝ :=
  max 1 ((modelLinksInhabitedKSigmaSum W P))
/-- Witness value of `kVarthetaFloor`, the tolerance of the floor `(2/3 - kVarthetaFloor εs) s_j` of
the relative tilts: the maximum of `1` and the lower bounds the proof puts on it. -/
@[expose] def modelLinksInhabitedKVarthetaFloor (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1 (max ((modelLinksInhabitedKVarthetaLand W P κ) +
      2 * (modelLinksInhabitedKVarthetaRate W) * W.CT)
      (max (2 * ((modelLinksInhabitedKRhoIncr W) + 2 * (modelLinksInhabitedKRhoRate W) * W.CT) +
        (((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKE1 W)) +
          (4 * W.Cvth + 8 * W.Cvth ^ 2) * (modelLinksInhabitedKBlendPrev W)) +
        2 * (modelLinksInhabitedKChi W P κ) + 2 * (modelLinksInhabitedKGrowthDrift W) + 2)
      ((modelLinksInhabitedKKappa W) + 1 +
        κ.C12 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
          (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)))))
/-- Witness value of `kGamma`, the relative tolerance of `√(ab)` around the rate `Γ_m`: the maximum
of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKGamma (W : LemmaSWindows) : ℝ :=
  max 1 (max ((modelLinksInhabitedKEpsA W) +
      3 * (modelLinksInhabitedKGrowthDrift W) + 16 * W.Cvth + 3)
      (5 * (modelLinksInhabitedKGrowthDrift W) +
        8 * (((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKE1 W)) +
          (4 * W.Cvth + 8 * W.Cvth ^ 2) * (modelLinksInhabitedKBlendPrev W)) +
        3 * (modelLinksInhabitedKF W) + 2 * (modelLinksInhabitedKEpsA W) + 6))
/-- Witness value of `kGrowthRate`, the relative tolerance of the growth rate `a Ω/Θ` around `Γ_m`:
the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKGrowthRate (W : LemmaSWindows) (P : DesignParams) : ℝ :=
  max 1 (2 * (modelLinksInhabitedKGamma W) + 4 * (modelLinksInhabitedKLogCoef W P) + 1)
/-- Witness value of `kTau`, the relative tolerance of the growth time around `L_m / Γ_m`: the
maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKTau (W : LemmaSWindows) (P : DesignParams) : ℝ :=
  max 1 (max (2 * (4 * (modelLinksInhabitedKGrowthDrift W) + (modelLinksInhabitedKLogCoef W P) +
      (modelLinksInhabitedKEigen W) + (modelLinksInhabitedKEpsA W) + 26))
      (2 * (modelLinksInhabitedKGrowthRate W P)))
/-- Witness value of `kTopPair`, the tolerance in the bound
`|Ω_m| ≤ (1 + kTopPair εs) N_m P_m / σ_{m-1}`: the maximum of `1` and the lower bounds the proof
puts on it. -/
def modelLinksInhabitedKTopPair (W : LemmaSWindows) (P : DesignParams) : ℝ :=
  max 1 (max (2 * (modelLinksInhabitedKLogCoef W P) + 5 * (modelLinksInhabitedKGrowthDrift W) +
      8 * (((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKE1 W)) +
        (4 * W.Cvth + 8 * W.Cvth ^ 2) * (modelLinksInhabitedKBlendPrev W)) +
      4 * (modelLinksInhabitedKF W) + 2 * (modelLinksInhabitedKEpsA W) + 6)
      (max (((1 + (modelLinksInhabitedKLogCoef W P)) * (1 + (modelLinksInhabitedKEigen W)) *
        (1 + (modelLinksInhabitedKGyr W))) - 1) (8 * (modelLinksInhabitedKLogCoef W P) +
      2 * (modelLinksInhabitedKEigen W) + 4 * (modelLinksInhabitedKGyr W) +
      6 * (modelLinksInhabitedKEpsA W) + 24 * (modelLinksInhabitedKGrowthDrift W) +
      12 * (modelLinksInhabitedKRhoIncr W) + 96 * W.Cvth + 16)))
/-- Witness value of `kStageLen`, the relative tolerance of the length of a later stage: the maximum
of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKStageLen (W : LemmaSWindows) (P : DesignParams) : ℝ :=
  max 1 (max (4 * (modelLinksInhabitedKGrowthRate W P) + 8)
      (2 * (modelLinksInhabitedKTau W P) + 2))
/-- Witness value of `kBlendGain`, the tolerance of the log gain of the blend around one: the
maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKBlendGain (W : LemmaSWindows) (P : DesignParams) : ℝ :=
  max 1 ((modelLinksInhabitedKGamma W) + (modelLinksInhabitedKTrack W P) +
      (modelLinksInhabitedKGamma W) * (modelLinksInhabitedKTrack W P))
/-- Witness value of `kZetaLen`, the tolerance of the band `[1, 3/2]` of the covector lengths: the
maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKZetaLen (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1 (max ((modelLinksInhabitedKChi W P κ))
      (max (max (kChi1 W)
        (3 * ((modelLinksInhabitedKRhoLand W P κ) +
          max (modelLinksInhabitedKRhoIncr W) ((modelLinksInhabitedKRhoRate W) * W.CS))))
      (4 * (modelLinksInhabitedKChi W P κ))))
/-- Witness value of `kPhiSteer`, the tolerance of the bound on the polar angles during the steer:
the maximum of `1` and the lower bounds the proof puts on it. -/
@[expose] def modelLinksInhabitedKPhiSteer (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1 (max ((1 + 4 * (modelLinksInhabitedKChi W P κ) + 6 / (P.cLam * P.H2)) *
      (8 + 2 * (P.cLam * P.H2) + 4 * (modelLinksInhabitedKChi W P κ) * (P.cLam * P.H2)) +
      16 * (modelLinksInhabitedKChi W P κ) + 8 * (kChi1 W) + 1)
      (κ.C2 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKE4 W) + (modelLinksInhabitedKKappa W)))
/-- Witness value of `kPsi`, the tolerance of the angle `ψ` around `s*`: the maximum of `1` and the
lower bounds the proof puts on it. -/
def modelLinksInhabitedKPsi (W : LemmaSWindows) (P : DesignParams) (κ : ModelLinksInhabitedKs) :
    ℝ :=
  max 1 (max (3 / 2 + (modelLinksInhabitedKBlendPrev W) / 2 + (P.cLam * P.H2 + 1) *
      (1 + (modelLinksInhabitedKPhiSteer W P κ) / 2) / 2) (7 / 2))
/-- Witness value of `kRhoSteer`, the tolerance of the band of `log |ζ_m|` during the steer: the
maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKRhoSteer (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1 (8 * (modelLinksInhabitedKChi W P κ) + 4 * (kChi1 W))
/-- Witness value of `kGainAll`, the tolerance of the log gain since the hit during the steer: the
maximum of `1` and the lower bounds the proof puts on it. -/
@[expose] def modelLinksInhabitedKGainAll (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1
      (max (κ.landingGain * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendGain W P))
      (κ.C14 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P))))
/-- Witness value of `kOmegaPrev`, the tolerance of the band `[0, 1 + cLam] σ_{m-1}` of the
vorticity below during the steer: the maximum of `1` and the lower bounds the proof puts on it. -/
@[expose] def modelLinksInhabitedKOmegaPrev (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1 (max ((modelLinksInhabitedKBlendPrev W))
      (max (2 * ((modelLinksInhabitedKBlendPrev W) +
        8 * ((modelLinksInhabitedKE4 W) +
          2 * (4 * ((modelLinksInhabitedKRhoIncr W) +
            2 * ((modelLinksInhabitedKRhoRate W) * W.CT)))) +
        (48 * P.cLam * P.H2 * W.Cvth ^ 2 + 16 * (W.Cphi + 2 * W.Cvth) ^ 2)))
      (max (2 * ((modelLinksInhabitedKBlendPrev W) +
        (2 * ((modelLinksInhabitedKEpsA W) + 4 * (modelLinksInhabitedKARate W) * W.CT)) +
        4 * (4 * ((modelLinksInhabitedKRhoIncr W) +
          2 * ((modelLinksInhabitedKRhoRate W) * W.CT))) + (modelLinksInhabitedKE4 W) +
        2 * (kChi1 W) +
        4 * ((modelLinksInhabitedKBlendPrev W) +
          8 * ((modelLinksInhabitedKE4 W) +
            2 * (4 * ((modelLinksInhabitedKRhoIncr W) +
              2 * ((modelLinksInhabitedKRhoRate W) * W.CT)))) +
          (48 * P.cLam * P.H2 * W.Cvth ^ 2 + 16 * (W.Cphi + 2 * W.Cvth) ^ 2)) +
        6 * (modelLinksInhabitedKRhoRate W) +
        (48 * P.cLam * P.H2 * W.Cvth ^ 2 + 16 * (W.Cphi + 2 * W.Cvth) ^ 2) + 9 +
        P.cLam *
        (2 * ((2 * ((modelLinksInhabitedKEpsA W) + 4 * (modelLinksInhabitedKARate W) * W.CT)) +
          3 * (4 * ((modelLinksInhabitedKRhoIncr W) +
            2 * ((modelLinksInhabitedKRhoRate W) * W.CT)))) +
      12 * (((modelLinksInhabitedKBlendPrev W) +
        8 * ((modelLinksInhabitedKE4 W) +
          2 * (4 * ((modelLinksInhabitedKRhoIncr W) +
            2 * ((modelLinksInhabitedKRhoRate W) * W.CT)))) +
        (48 * P.cLam * P.H2 * W.Cvth ^ 2 + 16 * (W.Cphi + 2 * W.Cvth) ^ 2)) +
      2 * (modelLinksInhabitedKRhoRate W)))))
      (max ((κ.C1 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendPrev W)) * 3)
      (max ((κ.C11 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P))) * 3)
      ((κ.C13 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P))) * 3))))))
/-- Witness value of `kVsteer`, the tolerance in the bound on `|Ω_m|` by `cv` during the steer: the
maximum of `1` and the lower bounds the proof puts on it. -/
@[expose] def modelLinksInhabitedKVsteer (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1 (max ((kChi1 W))
      (κ.C13 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P))))
/-- Witness value of `kMu`, the tolerance of the lower edge of the kick strength,
`λ_m ≥ (1/2 - kMu εs) L_m sin s_m`: the maximum of `1` and the lower bounds the proof puts on it. -/
@[expose]
def modelLinksInhabitedKMu (W : LemmaSWindows) (P : DesignParams) (κ : ModelLinksInhabitedKs) :
    ℝ :=
  max 1 (κ.mu * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)))
/-- Witness value of `kGain`, the tolerance of the log gain of a later stage, in `[1 + I0, 1 + v̄]`:
the maximum of `1` and the lower bounds the proof puts on it. -/
@[expose] def modelLinksInhabitedKGain (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1 (κ.landingGain * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendGain W P))
/-- Witness value of `kSteerMass`, the tolerance of the coefficient mass `∫ |â|` of the blend and
steer above `2`: the maximum of `1` and the lower bounds the proof puts on it. -/
@[expose] def modelLinksInhabitedKSteerMass (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1 (max (κ.C5 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) + 1)
      (κ.steerMass * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      2 * (modelLinksInhabitedKEpsA W) +
      9 * (2 * (modelLinksInhabitedKGrowthDrift W) + (modelLinksInhabitedKBlendDrift W)) +
      3 * (kOldGrad W) + 2 * (modelLinksInhabitedKBlendPrev W) +
      (modelLinksInhabitedKE4 W) + 4 * (kChi1 W) +
      (modelLinksInhabitedKGamma W) + 2))
/-- Witness value of `kWitness`, the tolerance of the feedback and the core vorticity at a landing:
the maximum of `1` and the lower bounds the proof puts on it. -/
@[expose] def modelLinksInhabitedKWitness (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1 (κ.landingW * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
      (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKSigmaEps W P))
/-- Witness value of `kAmpLand`, the tolerance of the band of the landed gradient against `N_m^β`:
the maximum of `1` and the lower bounds the proof puts on it. -/
@[expose] def modelLinksInhabitedKAmpLand (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1 (max (2 * (kChi1 W))
      (max ((modelLinksInhabitedKRhoLand W P κ) + (modelLinksInhabitedKGain W P κ))
        (max
          ((κ.landingGain * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
            (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (modelLinksInhabitedKBlendGain W P) + (kChi1 W)) * 2)
          ((κ.C12 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
            (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)) +
      (kChi1 W)) * 2))))
/-- Witness value of `kCalGsharp`, the tolerance of the sharp bound
`𝒢_q ≤ (1 + kCalGsharp εs) σ_{q-1} Γ_q`: the maximum of `1` and the lower bounds the proof puts on
it. -/
def modelLinksInhabitedKCalGsharp (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1 ((modelLinksInhabitedKAmpHold W) + 2 * (modelLinksInhabitedKVarthetaHi W P κ) +
      (modelLinksInhabitedKSigmaEps W P) + 2)
/-- Witness value of `kHoldMass`, the tolerance of the coefficient mass of the hold above `sin s_m`:
the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKHoldMass (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1
      (max (1)
        (max (2 * ((modelLinksInhabitedKGyr W) + (modelLinksInhabitedKTau W P) +
          2 * (modelLinksInhabitedKZetaLen W P κ) + 2))
      (2 * ((modelLinksInhabitedKCalGsharp W P κ) + (modelLinksInhabitedKTau W P) +
        2 * (modelLinksInhabitedKZetaLen W P κ) + 2))))
/-- Witness value of `kTail`, the constant of the tail masses of the coefficients of older layers:
the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKTail (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1
      (max (2 * ((5 * (1 + (modelLinksInhabitedKGyr W) / 2)) / W.zetaLo +
        W.zetaHi * ((modelLinksInhabitedKBlendPrev W) / 2 + 3 * (P.cLam * P.H2 + 1) *
          (1 + (modelLinksInhabitedKPhiSteer W P κ) / 2)) +
        (4 + 2 * (modelLinksInhabitedKStageLen W P)) *
        ((1 + (modelLinksInhabitedKGyr W) / 2) / W.zetaLo + 3 * W.zetaHi * W.Cvth)))
      (2 * ((5 * (1 + (modelLinksInhabitedKCalGsharp W P κ) / 2)) / W.zetaLo +
        W.zetaHi * ((modelLinksInhabitedKBlendPrev W) / 2 + 3 * (P.cLam * P.H2 + 1) *
          (1 + (modelLinksInhabitedKPhiSteer W P κ) / 2)) +
        (4 + 2 * (modelLinksInhabitedKStageLen W P)) *
        ((1 + (modelLinksInhabitedKCalGsharp W P κ) / 2) / W.zetaLo + 3 * W.zetaHi * W.Cvth))))
/-- Witness value of `kDsym`, the tolerance of the masses of the symmetric strain and of the
vorticity below: the maximum of `1` and the lower bounds the proof puts on it. -/
@[expose] def modelLinksInhabitedKDsym (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) : ℝ :=
  max 1 (max ((modelLinksInhabitedKBlendPrev W))
      (max ((κ.landingW * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P))) * 3)
      (max ((κ.C11 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P))) * 3)
      (max ((κ.C13 * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P))) * 3)
      (κ.steerMass * (1 + (modelLinksInhabitedKRed W P) + (kChi1 W) +
        (modelLinksInhabitedKW0 W) + (modelLinksInhabitedKV0 W P)))))))
/-- Witness value `max 1 (5 / 2)` of `kD`, the constant of the frame bound on the integral of the
symmetric strain. -/
def modelLinksInhabitedKD : ℝ := max 1 (5 / 2)
/-- Witness value of `kDev`, a letter above `kBlendPrev` and the drift and slope letters of growth
and blend: the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKDev (W : LemmaSWindows) (P : DesignParams) : ℝ :=
  max 1
      (max (1) (max ((modelLinksInhabitedKBlendPrev W))
        (max (4 * ((modelLinksInhabitedKGrowthDrift W) +
          (((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKE1 W)) +
            (4 * W.Cvth + 8 * W.Cvth ^ 2) * (modelLinksInhabitedKBlendPrev W))))
      (8 * ((modelLinksInhabitedKLogCoef W P) + (modelLinksInhabitedKEigen W) +
        (modelLinksInhabitedKGrowthDrift W) +
        (((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKE1 W)) +
          (4 * W.Cvth + 8 * W.Cvth ^ 2) * (modelLinksInhabitedKBlendPrev W))) + 2))))
/-- Witness value of `kPsiG`, the second-order tolerance of `ψ` in the growth boxes,
`(kPsi + kPsiG εs) εs`: the maximum of `1` and the lower bounds the proof puts on it. -/
def modelLinksInhabitedKPsiG (W : LemmaSWindows) : ℝ :=
  max 1 (max (168 * W.CW * W.zetaHi * W.CS) (336 * W.CW * W.CS))

/-- The witness stage letters: each letter `kX` is `modelLinksInhabitedKX` (for `kE23`, `kOldGrad`,
`kChi1`, `kZeta2`, `kTheta0` and `kOldAmp`, the constant of the same name), built from the windows,
the design and the constants `κ` of Lemma 4.15. -/
@[expose]
def modelLinksInhabitedWit (W : LemmaSWindows) (P : DesignParams) (κ : ModelLinksInhabitedKs) :
    StageLetters :=
  { kClock := modelLinksInhabitedKClock
    kOmegaIncr := modelLinksInhabitedKOmegaIncr W
    kRhoIncr := modelLinksInhabitedKRhoIncr W
    kLogPHold := modelLinksInhabitedKLogPHold W
    kRhoLand := modelLinksInhabitedKRhoLand W P κ
    kVarthetaLand := modelLinksInhabitedKVarthetaLand W P κ
    kVarthetaHi := modelLinksInhabitedKVarthetaHi W P κ
    kVarthetaRate := modelLinksInhabitedKVarthetaRate W
    kOmegaLand := modelLinksInhabitedKOmegaLand W P κ
    kAmpHold := modelLinksInhabitedKAmpHold W
    kE23 := modelLinksInhabitedKRhoRate W
    kE1 := modelLinksInhabitedKE1 W
    kSigmaSum := modelLinksInhabitedKSigmaSum W P
    kSigmaEps := modelLinksInhabitedKSigmaEps W P
    kOldGrad := kOldGrad W
    kF := modelLinksInhabitedKF W
    kCalG := modelLinksInhabitedKCalG W
    kRhoRate := modelLinksInhabitedKRhoRate W
    kVarthetaFloor := modelLinksInhabitedKVarthetaFloor W P κ
    kEpsA := modelLinksInhabitedKEpsA W
    kKappa := modelLinksInhabitedKKappa W
    kGrowthDrift := modelLinksInhabitedKGrowthDrift W
    kGyr := modelLinksInhabitedKGyr W
    kGamma := modelLinksInhabitedKGamma W
    kEigen := modelLinksInhabitedKEigen W
    kLogCoef := modelLinksInhabitedKLogCoef W P
    kTrack := modelLinksInhabitedKTrack W P
    kGrowthRate := modelLinksInhabitedKGrowthRate W P
    kTau := modelLinksInhabitedKTau W P
    kTopPair := modelLinksInhabitedKTopPair W P
    kStageLen := modelLinksInhabitedKStageLen W P
    kBlendPrev := modelLinksInhabitedKBlendPrev W
    kBlendDrift := modelLinksInhabitedKBlendDrift W
    kBlendGain := modelLinksInhabitedKBlendGain W P
    kChi1 := kChi1 W
    kW0 := modelLinksInhabitedKW0 W
    kV0 := modelLinksInhabitedKV0 W P
    kE4 := modelLinksInhabitedKE4 W
    kRed := modelLinksInhabitedKRed W P
    kZeta2 := zeta2 W P κ
    kRhoSteer := modelLinksInhabitedKRhoSteer W P κ
    kChi := modelLinksInhabitedKChi W P κ
    kPhiSteer := modelLinksInhabitedKPhiSteer W P κ
    kGainAll := modelLinksInhabitedKGainAll W P κ
    kOmegaPrev := modelLinksInhabitedKOmegaPrev W P κ
    kVsteer := modelLinksInhabitedKVsteer W P κ
    kMu := modelLinksInhabitedKMu W P κ
    kGain := modelLinksInhabitedKGain W P κ
    kSteerMass := modelLinksInhabitedKSteerMass W P κ
    kWitness := modelLinksInhabitedKWitness W P κ
    kTheta0 := theta0 W P κ
    kAmpLand := modelLinksInhabitedKAmpLand W P κ
    kOldAmp := (max 1 (2))
    kHoldMass := modelLinksInhabitedKHoldMass W P κ
    kTail := modelLinksInhabitedKTail W P κ
    kDsym := modelLinksInhabitedKDsym W P κ
    kD := modelLinksInhabitedKD
    kZetaLen := modelLinksInhabitedKZetaLen W P κ
    kPsi := modelLinksInhabitedKPsi W P κ
    kOmRate := modelLinksInhabitedKOmRate W
    kLogPRate := modelLinksInhabitedKLogPRate W
    kARate := modelLinksInhabitedKARate W
    kCalGsharp := modelLinksInhabitedKCalGsharp W P κ
    kDev := modelLinksInhabitedKDev W P
    kPsiG := modelLinksInhabitedKPsiG W }
where
  /-- Witness value of `kTheta0`, the tolerance of the tilt from the base above `s*`: the maximum of
  `1` and the lower bounds the proof puts on it. -/
  theta0 (W : LemmaSWindows) (P : DesignParams)
      (κ : ModelLinksInhabitedKs) : ℝ :=
    max 1 (max (1 + (modelLinksInhabitedKVarthetaHi W P κ)) (3 / 2))
  /-- Witness value of `kZeta2`, the tolerance of the vertical covector components below one:
  the maximum of `1` and the lower bounds the proof puts on it. -/
  zeta2 (W : LemmaSWindows) (P : DesignParams)
      (κ : ModelLinksInhabitedKs) : ℝ :=
    max 1 (max (2 * (modelLinksInhabitedKChi W P κ) + (kChi1 W) +
        5 * (1 + P.cLam * P.H2) ^ 2) ((modelLinksInhabitedKZetaLen W P κ) +
        (((theta0 W P κ) + (modelLinksInhabitedKPsi W P κ)) * P.sStar) ^
        2 + 5 * W.Cvth))

/-- Every witness letter is positive, so the witness letters are valid. -/
theorem wit_valid (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    (modelLinksInhabitedWit W P κ).Valid where
    kClock_pos := by
      change (0 : ℝ) < modelLinksInhabitedKClock; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kOmegaIncr_pos := by
      change (0 : ℝ) < modelLinksInhabitedKOmegaIncr W
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kRhoIncr_pos := by
      change (0 : ℝ) < modelLinksInhabitedKRhoIncr W
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kLogPHold_pos := by
      change (0 : ℝ) < modelLinksInhabitedKLogPHold W
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kRhoLand_pos := by
      change (0 : ℝ) < modelLinksInhabitedKRhoLand W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kVarthetaLand_pos := by
      change (0 : ℝ) < modelLinksInhabitedKVarthetaLand W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kVarthetaHi_pos := by
      change (0 : ℝ) < modelLinksInhabitedKVarthetaHi W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kVarthetaRate_pos := by
      change (0 : ℝ) < modelLinksInhabitedKVarthetaRate W
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kOmegaLand_pos := by
      change (0 : ℝ) < modelLinksInhabitedKOmegaLand W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kAmpHold_pos := by
      change (0 : ℝ) < modelLinksInhabitedKAmpHold W
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kE23_pos := by
      change (0 : ℝ) < modelLinksInhabitedKRhoRate W; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kE1_pos := by
      change (0 : ℝ) < modelLinksInhabitedKE1 W; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kSigmaSum_pos := by
      change (0 : ℝ) < modelLinksInhabitedKSigmaSum W P
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kSigmaEps_pos := by
      change (0 : ℝ) < modelLinksInhabitedKSigmaEps W P
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kOldGrad_pos := by
      change (0 : ℝ) < kOldGrad W
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kF_pos := by
      change (0 : ℝ) < modelLinksInhabitedKF W; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kCalG_pos := by
      change (0 : ℝ) < modelLinksInhabitedKCalG W; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kRhoRate_pos := by
      change (0 : ℝ) < modelLinksInhabitedKRhoRate W
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kVarthetaFloor_pos := by
      change (0 : ℝ) < modelLinksInhabitedKVarthetaFloor W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kEpsA_pos := by
      change (0 : ℝ) < modelLinksInhabitedKEpsA W; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kKappa_pos := by
      change (0 : ℝ) < modelLinksInhabitedKKappa W; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kGrowthDrift_pos := by
      change (0 : ℝ) < modelLinksInhabitedKGrowthDrift W
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kGyr_pos := by
      change (0 : ℝ) < modelLinksInhabitedKGyr W; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kGamma_pos := by
      change (0 : ℝ) < modelLinksInhabitedKGamma W; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kEigen_pos := by
      change (0 : ℝ) < modelLinksInhabitedKEigen W; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kLogCoef_pos := by
      change (0 : ℝ) < modelLinksInhabitedKLogCoef W P
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kTrack_pos := by
      change (0 : ℝ) < modelLinksInhabitedKTrack W P
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kGrowthRate_pos := by
      change (0 : ℝ) < modelLinksInhabitedKGrowthRate W P
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kTau_pos := by
      change (0 : ℝ) < modelLinksInhabitedKTau W P; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kTopPair_pos := by
      change (0 : ℝ) < modelLinksInhabitedKTopPair W P
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kStageLen_pos := by
      change (0 : ℝ) < modelLinksInhabitedKStageLen W P
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kBlendPrev_pos := by
      change (0 : ℝ) < modelLinksInhabitedKBlendPrev W
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kBlendDrift_pos := by
      change (0 : ℝ) < modelLinksInhabitedKBlendDrift W
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kBlendGain_pos := by
      change (0 : ℝ) < modelLinksInhabitedKBlendGain W P
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kChi1_pos := by
      change (0 : ℝ) < kChi1 W; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kW0_pos := by
      change (0 : ℝ) < modelLinksInhabitedKW0 W; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kV0_pos := by
      change (0 : ℝ) < modelLinksInhabitedKV0 W P; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kE4_pos := by
      change (0 : ℝ) < modelLinksInhabitedKE4 W; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kRed_pos := by
      change (0 : ℝ) < modelLinksInhabitedKRed W P; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kZeta2_pos := by
      change (0 : ℝ) < modelLinksInhabitedWit.zeta2 W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kRhoSteer_pos := by
      change (0 : ℝ) < modelLinksInhabitedKRhoSteer W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kChi_pos := by
      change (0 : ℝ) < modelLinksInhabitedKChi W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kPhiSteer_pos := by
      change (0 : ℝ) < modelLinksInhabitedKPhiSteer W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kGainAll_pos := by
      change (0 : ℝ) < modelLinksInhabitedKGainAll W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kOmegaPrev_pos := by
      change (0 : ℝ) < modelLinksInhabitedKOmegaPrev W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kVsteer_pos := by
      change (0 : ℝ) < modelLinksInhabitedKVsteer W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kMu_pos := by
      change (0 : ℝ) < modelLinksInhabitedKMu W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kGain_pos := by
      change (0 : ℝ) < modelLinksInhabitedKGain W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kSteerMass_pos := by
      change (0 : ℝ) < modelLinksInhabitedKSteerMass W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kWitness_pos := by
      change (0 : ℝ) < modelLinksInhabitedKWitness W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kTheta0_pos := by
      change (0 : ℝ) < modelLinksInhabitedWit.theta0 W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kAmpLand_pos := by
      change (0 : ℝ) < modelLinksInhabitedKAmpLand W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kOldAmp_pos := by
      change (0 : ℝ) < (max 1 (2)); exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kHoldMass_pos := by
      change (0 : ℝ) < modelLinksInhabitedKHoldMass W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kTail_pos := by
      change (0 : ℝ) < modelLinksInhabitedKTail W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kDsym_pos := by
      change (0 : ℝ) < modelLinksInhabitedKDsym W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kD_pos := by
      change (0 : ℝ) < modelLinksInhabitedKD; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kZetaLen_pos := by
      change (0 : ℝ) < modelLinksInhabitedKZetaLen W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kPsi_pos := by
      change (0 : ℝ) < modelLinksInhabitedKPsi W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kOmRate_pos := by
      change (0 : ℝ) < modelLinksInhabitedKOmRate W
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kLogPRate_pos := by
      change (0 : ℝ) < modelLinksInhabitedKLogPRate W
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kARate_pos := by
      change (0 : ℝ) < modelLinksInhabitedKARate W; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kCalGsharp_pos := by
      change (0 : ℝ) < modelLinksInhabitedKCalGsharp W P κ
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kDev_pos := by
      change (0 : ℝ) < modelLinksInhabitedKDev W P; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    kPsiG_pos := by
      change (0 : ℝ) < modelLinksInhabitedKPsiG W; exact lt_of_lt_of_le one_pos (le_max_left _ _)

/-- The witness letters dominate the windows and the design: each clause of `Dominates` holds
because the letter is a maximum that contains the required lower bound. -/
theorem wit_dominates (W : LemmaSWindows) (P : DesignParams)
    (κ : ModelLinksInhabitedKs) :
    (modelLinksInhabitedWit W P κ).Dominates W P where
    kBlendPrev_dom := by
      change 3 * Real.exp 1 * (modelLinksInhabitedKF W) ≤ modelLinksInhabitedKBlendPrev W
      exact le_trans (le_rfl) (le_max_right _ _)
    kBlendDrift_dom := by
      change ((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKE1 W)) +
          (4 * W.Cvth + 8 * W.Cvth ^ 2 + 1) * (modelLinksInhabitedKBlendPrev W) +
          (modelLinksInhabitedKGrowthDrift W) ≤ modelLinksInhabitedKBlendDrift W
      exact le_trans (le_rfl) (le_max_right _ _)
    kBlendGain_dom := by
      change (modelLinksInhabitedKGamma W) + (modelLinksInhabitedKTrack W P) +
          (modelLinksInhabitedKGamma W) * (modelLinksInhabitedKTrack W P) ≤
          modelLinksInhabitedKBlendGain W P
      exact le_trans (le_rfl) (le_max_right _ _)
    kChi1_dom := by
      change 2 * ((modelLinksInhabitedKGrowthDrift W) + (modelLinksInhabitedKBlendDrift W)) ≤
          kChi1 W
      exact le_trans (le_rfl) (le_max_right _ _)
    kW0_dom := by
      change (modelLinksInhabitedKBlendPrev W) ≤ modelLinksInhabitedKW0 W
      exact le_trans (le_rfl) (le_max_right _ _)
    kE4_dom := by
      change 4 * (modelLinksInhabitedKBlendPrev W) ≤ modelLinksInhabitedKE4 W
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kV0_dom := by
      change (modelLinksInhabitedKTrack W P) + (modelLinksInhabitedKBlendDrift W) +
          (modelLinksInhabitedKGyr W) + (modelLinksInhabitedKTrack W P) *
          (modelLinksInhabitedKBlendDrift W) + (modelLinksInhabitedKTrack W P) *
          (modelLinksInhabitedKGyr W) + (modelLinksInhabitedKBlendDrift W) *
          (modelLinksInhabitedKGyr W) + (modelLinksInhabitedKTrack W P) *
          (modelLinksInhabitedKBlendDrift W) * (modelLinksInhabitedKGyr W) ≤
          modelLinksInhabitedKV0 W P
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kZetaLen_dom := by
      change (modelLinksInhabitedKChi W P κ) ≤ modelLinksInhabitedKZetaLen W P κ
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kOmegaPrev_dom := by
      change (modelLinksInhabitedKBlendPrev W) ≤ modelLinksInhabitedKOmegaPrev W P κ
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kOmegaIncr_dom := by
      change (3 / 2) * (3 * W.Cvth) * W.CT ≤ modelLinksInhabitedKOmegaIncr W
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kRhoIncr_dom := by
      change (modelLinksInhabitedKRhoRate W) * W.CT ≤ modelLinksInhabitedKRhoIncr W
      exact le_trans (le_rfl) (le_max_right _ _)
    kLogPHold_dom := by
      change 2 * (modelLinksInhabitedKCalG W) *
          max (2 * W.CW) (max (2 * W.CWall) (W.vbar + 3 / 2)) * W.CT ≤
          modelLinksInhabitedKLogPHold W
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kAmpHold_dom := by
      change (modelLinksInhabitedKClock) + 2 * (modelLinksInhabitedKRhoIncr W) +
          2 * (modelLinksInhabitedKLogPHold W) ≤ modelLinksInhabitedKAmpHold W
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kVarthetaFloor_dom := by
      change (modelLinksInhabitedKVarthetaLand W P κ) +
          2 * (modelLinksInhabitedKVarthetaRate W) *
          W.CT ≤ modelLinksInhabitedKVarthetaFloor W P κ
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kEpsA_dom := by
      change (modelLinksInhabitedKClock) + 2 * (modelLinksInhabitedKRhoRate W) * W.CS +
          8 * (modelLinksInhabitedKCalG W) * W.CWall * W.CS ≤ modelLinksInhabitedKEpsA W
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kKappa_dom := by
      change (modelLinksInhabitedKRhoRate W) * W.CS ≤ modelLinksInhabitedKKappa W
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kHoldMass_dom1 := by
      change 1 ≤ modelLinksInhabitedKHoldMass W P κ
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kOmRate_dom := by
      change (9 / 2) * W.Cvth ≤ modelLinksInhabitedKOmRate W
      exact le_trans (le_rfl) (le_max_right _ _)
    kLogPRate_dom := by
      change 2 * (modelLinksInhabitedKCalG W) *
          max (2 * W.CW) (max (2 * W.CWall) (W.vbar + 3 / 2)) ≤ modelLinksInhabitedKLogPRate W
      exact le_trans (le_rfl) (le_max_right _ _)
    kOmegaIncr_dom2 := by
      change (modelLinksInhabitedKOmRate W) * W.CT ≤ modelLinksInhabitedKOmegaIncr W
      exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)
    kLogPHold_dom2 := by
      change (modelLinksInhabitedKLogPRate W) * W.CT ≤ modelLinksInhabitedKLogPHold W
      exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)
    kE23_dom := by
      change 10 * W.CW * W.Cvth ≤ modelLinksInhabitedKRhoRate W
      exact le_trans (le_rfl) (le_max_right _ _)
    kE1_dom := by
      change 40 * W.CW * W.Cvth ^ 2 ≤ modelLinksInhabitedKE1 W
      exact le_trans (le_rfl) (le_max_right _ _)
    kSigmaSum_dom := by
      change 16 * W.Cvth ^ 2 * (W.CW + W.CWall + 1) ≤ modelLinksInhabitedKSigmaSum W P
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kSigmaEps_dom := by
      change (modelLinksInhabitedKSigmaSum W P) ≤ modelLinksInhabitedKSigmaEps W P
      exact le_trans (le_rfl) (le_max_right _ _)
    kOldGrad_dom := by
      change 4 * W.Cvth + 2 ≤ kOldGrad W
      exact le_trans (le_rfl) (le_max_right _ _)
    kF_dom := by
      change (modelLinksInhabitedKE1 W) + 4 * (W.Cvth + 1) * (modelLinksInhabitedKRhoRate W) ≤
          modelLinksInhabitedKF W
      exact le_trans (le_rfl) (le_max_right _ _)
    kD_dom := by
      change 5 / 2 ≤ modelLinksInhabitedKD
      exact le_trans (le_rfl) (le_max_right _ _)
    kDsym_dom1 := by
      change (modelLinksInhabitedKBlendPrev W) ≤ modelLinksInhabitedKDsym W P κ
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kRed_dom_c1 := by
      change (modelLinksInhabitedKKappa W) * (1 + W.Cvth ^ 2) + 2 * W.Cvth ^ 2 ≤
          modelLinksInhabitedKRed W P
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kRed_dom_c2 := by
      change (modelLinksInhabitedKEpsA W) + (modelLinksInhabitedKKappa W) +
          (modelLinksInhabitedKEpsA W) * (modelLinksInhabitedKKappa W) ≤
          modelLinksInhabitedKRed W P
      exact le_trans (le_max_of_le_right (le_max_left _ _)) (le_max_right _ _)
    kRed_dom_c3 := by
      change 2 * (modelLinksInhabitedKKappa W) ≤ modelLinksInhabitedKRed W P
      exact le_trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) (le_max_right _ _)
    kRed_dom_c4 := by
      change (modelLinksInhabitedKKappa W) + (modelLinksInhabitedKE4 W) +
          (modelLinksInhabitedKKappa W) * (modelLinksInhabitedKE4 W) ≤
          modelLinksInhabitedKRed W P
      exact le_trans (le_max_of_le_right
          (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))) (le_max_right _ _)
    kRed_dom_d3 := by
      change 4 * (modelLinksInhabitedKKappa W) + (modelLinksInhabitedKE4 W) +
          2 * (modelLinksInhabitedKKappa W) * (modelLinksInhabitedKE4 W) ≤
          modelLinksInhabitedKRed W P
      exact le_trans (le_max_of_le_right
          (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
          (le_max_right _ _)
    kRed_dom_d1 := by
      change 6 * (modelLinksInhabitedKRhoRate W) ≤ modelLinksInhabitedKRed W P
      exact le_trans (le_max_of_le_right
          (le_max_of_le_right (le_max_of_le_right
            (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))) (le_max_right _ _)
    kRed_dom_d2 := by
      change 4 * (2 * W.Cphi + 4 * W.Cvth) ^ 2 + 32 * W.Cvth ^ 2 * (1 + P.cLam * P.H2) ≤
          modelLinksInhabitedKRed W P
      exact le_trans (le_max_of_le_right
          (le_max_of_le_right (le_max_of_le_right
            (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))))
          (le_max_right _ _)
    kRed_dom_d4 := by
      change 4 * (kOldGrad W) ≤ modelLinksInhabitedKRed W P
      exact le_trans (le_max_of_le_right
          (le_max_of_le_right (le_max_of_le_right
            (le_max_of_le_right (le_max_of_le_right
              (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))))) (le_max_right _ _)
    kARate_dom := by
      change 2 * ((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKLogPRate W)) ≤
          modelLinksInhabitedKARate W
      exact le_trans (le_rfl) (le_max_right _ _)
    kCalG_dom := by
      change 1 / 2 + 15 / 2 * W.Cvth ≤ modelLinksInhabitedKCalG W
      exact le_trans (le_rfl) (le_max_right _ _)
    kRhoRate_dom := by
      change 10 * W.CW * W.Cvth ≤ modelLinksInhabitedKRhoRate W
      exact le_trans (le_rfl) (le_max_right _ _)
    kVarthetaRate_dom := by
      change 20 * W.CW * W.Cvth ≤ modelLinksInhabitedKVarthetaRate W
      exact le_trans (le_rfl) (le_max_right _ _)
    kTail_dom := by
      change 2 * ((5 * (1 + (modelLinksInhabitedKGyr W) / 2)) / W.zetaLo +
          W.zetaHi * ((modelLinksInhabitedKBlendPrev W) / 2 + 3 * (P.cLam * P.H2 + 1) *
            (1 + (modelLinksInhabitedKPhiSteer W P κ) / 2)) +
          (4 + 2 * (modelLinksInhabitedKStageLen W P)) *
          ((1 + (modelLinksInhabitedKGyr W) / 2) / W.zetaLo + 3 * W.zetaHi * W.Cvth)) ≤
          modelLinksInhabitedKTail W P κ
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kTheta0_dom2 := by
      change 1 + (modelLinksInhabitedKVarthetaHi W P κ) ≤ modelLinksInhabitedWit.theta0 W P κ
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kPsi_dom2 := by
      change 3 / 2 + (modelLinksInhabitedKBlendPrev W) / 2 + (P.cLam * P.H2 + 1) *
          (1 + (modelLinksInhabitedKPhiSteer W P κ) / 2) / 2 ≤ modelLinksInhabitedKPsi W P κ
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kTheta0_dom := by
      change 3 / 2 ≤ modelLinksInhabitedWit.theta0 W P κ
      exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)
    kPsi_dom := by
      change 7 / 2 ≤ modelLinksInhabitedKPsi W P κ
      exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)
    kRhoSteer_dom := by
      change 8 * (modelLinksInhabitedKChi W P κ) + 4 * (kChi1 W) ≤
          modelLinksInhabitedKRhoSteer W P κ
      exact le_trans (le_rfl) (le_max_right _ _)
    kZeta2_dom := by
      change 2 * (modelLinksInhabitedKChi W P κ) + (kChi1 W) +
          5 * (1 + P.cLam * P.H2) ^ 2 ≤ modelLinksInhabitedWit.zeta2 W P κ
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kVarthetaHi_dom := by
      change 16 * (modelLinksInhabitedKChi W P κ) + 8 * (kChi1 W) + 1 ≤
          modelLinksInhabitedKVarthetaHi W P κ
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kPhiSteer_dom := by
      change (1 + 4 * (modelLinksInhabitedKChi W P κ) + 6 / (P.cLam * P.H2)) *
          (8 + 2 * (P.cLam * P.H2) + 4 * (modelLinksInhabitedKChi W P κ) * (P.cLam * P.H2)) +
          16 * (modelLinksInhabitedKChi W P κ) + 8 * (kChi1 W) + 1 ≤
          modelLinksInhabitedKPhiSteer W P κ
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kHoldMass_dom2 := by
      change 2 * ((modelLinksInhabitedKGyr W) + (modelLinksInhabitedKTau W P) +
          2 * (modelLinksInhabitedKZetaLen W P κ) + 2) ≤ modelLinksInhabitedKHoldMass W P κ
      exact le_trans (le_max_of_le_right (le_max_left _ _)) (le_max_right _ _)
    kAmpHold_dom2 := by
      change (modelLinksInhabitedKClock) + (modelLinksInhabitedKARate W) * W.CT ≤
          modelLinksInhabitedKAmpHold W
      exact le_trans (le_max_of_le_right (le_max_left _ _)) (le_max_right _ _)
    kChi1_share := by
      change 3 * (kChi1 W) ≤ modelLinksInhabitedKChi W P κ
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kRed_dom_vfloor := by
      change 16 * (W.Cvth + 1) * P.cLam * P.H2 ≤ modelLinksInhabitedKRed W P
      exact le_trans (le_max_of_le_right
          (le_max_of_le_right (le_max_of_le_right
            (le_max_of_le_right (le_max_of_le_right
              (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))))))
          (le_max_right _ _)
    kRed_dom_vfloor_b := by
      change 16 * (W.Cvth + 1) * P.cLam * P.H2 + 51 ≤ modelLinksInhabitedKRed W P
      exact le_trans (le_max_of_le_right
          (le_max_of_le_right (le_max_of_le_right
            (le_max_of_le_right (le_max_of_le_right
              (le_max_of_le_right (le_max_of_le_right
                (le_max_of_le_right (le_max_of_le_right (le_rfl)))))))))) (le_max_right _ _)
    one_le_kClock := by
      change 1 ≤ modelLinksInhabitedKClock
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kLogCoef_le_kTrack := by
      change (modelLinksInhabitedKLogCoef W P) ≤ modelLinksInhabitedKTrack W P
      exact le_trans (le_rfl) (le_max_right _ _)
    kCalGsharp_dom := by
      change (modelLinksInhabitedKAmpHold W) + 2 * (modelLinksInhabitedKVarthetaHi W P κ) +
          (modelLinksInhabitedKSigmaEps W P) + 2 ≤ modelLinksInhabitedKCalGsharp W P κ
      exact le_trans (le_rfl) (le_max_right _ _)
    kGrowthDrift_dom := by
      change 88 * W.CW * W.Cvth ^ 2 * W.CS ≤ modelLinksInhabitedKGrowthDrift W
      exact le_trans (le_rfl) (le_max_right _ _)
    kZetaLen_dom2 := by
      change max (kChi1 W)
          (3 * ((modelLinksInhabitedKRhoLand W P κ) +
            max (modelLinksInhabitedKRhoIncr W) ((modelLinksInhabitedKRhoRate W) * W.CS))) ≤
          modelLinksInhabitedKZetaLen W P κ
      exact le_trans (le_max_of_le_right (le_max_left _ _)) (le_max_right _ _)
    kKappa_dom2 := by
      change (modelLinksInhabitedKRhoIncr W) + (modelLinksInhabitedKRhoRate W) * W.CT ≤
          modelLinksInhabitedKKappa W
      exact le_trans (le_max_of_le_right (le_max_left _ _)) (le_max_right _ _)
    kGyr_dom := by
      change (modelLinksInhabitedKEpsA W) + 2 * (modelLinksInhabitedKGrowthDrift W) + 16 ≤
          modelLinksInhabitedKGyr W
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kAmpLand_chi1 := by
      change 2 * (kChi1 W) ≤ modelLinksInhabitedKAmpLand W P κ
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kV0_dom2 := by
      change (1 + (modelLinksInhabitedKLogCoef W P)) * (1 + (modelLinksInhabitedKEigen W)) *
          (1 + 2 * (modelLinksInhabitedKGyr W)) * (1 + 2 * (kChi1 W)) ≤
          1 + modelLinksInhabitedKV0 W P
      have h : ((1 + (modelLinksInhabitedKLogCoef W P)) * (1 + (modelLinksInhabitedKEigen W)) *
          (1 + 2 * (modelLinksInhabitedKGyr W)) * (1 + 2 * (kChi1 W))) - 1 ≤
          modelLinksInhabitedKV0 W P := le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)
      linarith
    kLogCoef_dom := by
      change 16384 * W.CW * W.Cvth ^ 2 ≤ modelLinksInhabitedKLogCoef W P
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kOmegaPrev_dom2 := by
      change 2 * ((modelLinksInhabitedKBlendPrev W) +
          8 * ((modelLinksInhabitedKE4 W) +
            2 * (4 * ((modelLinksInhabitedKRhoIncr W) +
              2 * ((modelLinksInhabitedKRhoRate W) * W.CT)))) +
          (48 * P.cLam * P.H2 * W.Cvth ^ 2 + 16 * (W.Cphi + 2 * W.Cvth) ^ 2)) ≤
          modelLinksInhabitedKOmegaPrev W P κ
      exact le_trans (le_max_of_le_right (le_max_left _ _)) (le_max_right _ _)
    kOmegaPrev_dom3 := by
      change 2 * ((modelLinksInhabitedKBlendPrev W) +
          (2 * ((modelLinksInhabitedKEpsA W) + 4 * (modelLinksInhabitedKARate W) * W.CT)) +
          4 * (4 * ((modelLinksInhabitedKRhoIncr W) +
            2 * ((modelLinksInhabitedKRhoRate W) * W.CT))) + (modelLinksInhabitedKE4 W) +
          2 * (kChi1 W) +
          4 * ((modelLinksInhabitedKBlendPrev W) +
            8 * ((modelLinksInhabitedKE4 W) +
              2 * (4 * ((modelLinksInhabitedKRhoIncr W) +
                2 * ((modelLinksInhabitedKRhoRate W) * W.CT)))) +
            (48 * P.cLam * P.H2 * W.Cvth ^ 2 + 16 * (W.Cphi + 2 * W.Cvth) ^ 2)) +
          6 * (modelLinksInhabitedKRhoRate W) +
          (48 * P.cLam * P.H2 * W.Cvth ^ 2 + 16 * (W.Cphi + 2 * W.Cvth) ^ 2) + 9 +
          P.cLam *
          (2 *
            ((2 * ((modelLinksInhabitedKEpsA W) + 4 * (modelLinksInhabitedKARate W) * W.CT)) +
              3 * (4 * ((modelLinksInhabitedKRhoIncr W) +
                2 * ((modelLinksInhabitedKRhoRate W) * W.CT)))) +
            12 * (((modelLinksInhabitedKBlendPrev W) +
              8 * ((modelLinksInhabitedKE4 W) +
                2 * (4 * ((modelLinksInhabitedKRhoIncr W) +
                  2 * ((modelLinksInhabitedKRhoRate W) * W.CT)))) +
              (48 * P.cLam * P.H2 * W.Cvth ^ 2 + 16 * (W.Cphi + 2 * W.Cvth) ^ 2)) +
          2 * (modelLinksInhabitedKRhoRate W)))) ≤ modelLinksInhabitedKOmegaPrev W P κ
      exact le_trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) (le_max_right _ _)
    kChi_dom2 := by
      change 2 *
          (6 * (((modelLinksInhabitedKBlendPrev W) +
            8 * ((modelLinksInhabitedKE4 W) +
              2 * (4 * ((modelLinksInhabitedKRhoIncr W) +
                2 * ((modelLinksInhabitedKRhoRate W) * W.CT)))) +
            (48 * P.cLam * P.H2 * W.Cvth ^ 2 + 16 * (W.Cphi + 2 * W.Cvth) ^ 2)) +
          2 * (modelLinksInhabitedKRhoRate W)) + 2 * (kChi1 W) +
          (modelLinksInhabitedKBlendPrev W) + 3 * (modelLinksInhabitedKRhoRate W) +
          ((2 * ((modelLinksInhabitedKEpsA W) + 4 * (modelLinksInhabitedKARate W) * W.CT)) +
            4 * (4 * ((modelLinksInhabitedKRhoIncr W) +
              2 * ((modelLinksInhabitedKRhoRate W) * W.CT))) + (modelLinksInhabitedKE4 W) +
            2 * (kChi1 W) +
            4 * ((modelLinksInhabitedKBlendPrev W) +
              8 * ((modelLinksInhabitedKE4 W) +
                2 * (4 * ((modelLinksInhabitedKRhoIncr W) +
                  2 * ((modelLinksInhabitedKRhoRate W) * W.CT)))) +
              (48 * P.cLam * P.H2 * W.Cvth ^ 2 + 16 * (W.Cphi + 2 * W.Cvth) ^ 2)) +
            6 * (modelLinksInhabitedKRhoRate W)) / 2 +
          (48 * P.cLam * P.H2 * W.Cvth ^ 2 + 16 * (W.Cphi + 2 * W.Cvth) ^ 2) / 2 +
          2 * (3 + P.cLam) + W.Cvth ^ 2) ≤ modelLinksInhabitedKChi W P κ
      exact le_trans (le_max_of_le_right (le_max_left _ _)) (le_max_right _ _)
    one_le_kDev := by
      change 1 ≤ modelLinksInhabitedKDev W P
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kDev_dom_blendPrev := by
      change (modelLinksInhabitedKBlendPrev W) ≤ modelLinksInhabitedKDev W P
      exact le_trans (le_max_of_le_right (le_max_left _ _)) (le_max_right _ _)
    kDev_dom_drift := by
      change 4 * ((modelLinksInhabitedKGrowthDrift W) +
          (((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKE1 W)) +
            (4 * W.Cvth + 8 * W.Cvth ^ 2) * (modelLinksInhabitedKBlendPrev W))) ≤
          modelLinksInhabitedKDev W P
      exact le_trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) (le_max_right _ _)
    kDev_dom_slope := by
      change 8 * ((modelLinksInhabitedKLogCoef W P) + (modelLinksInhabitedKEigen W) +
          (modelLinksInhabitedKGrowthDrift W) +
          (((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKE1 W)) +
            (4 * W.Cvth + 8 * W.Cvth ^ 2) * (modelLinksInhabitedKBlendPrev W))) + 2 ≤
          modelLinksInhabitedKDev W P
      exact le_trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_rfl))))
          (le_max_right _ _)
    kTau_dom := by
      change 2 * (4 * (modelLinksInhabitedKGrowthDrift W) + (modelLinksInhabitedKLogCoef W P) +
          (modelLinksInhabitedKEigen W) + (modelLinksInhabitedKEpsA W) + 26) ≤
          modelLinksInhabitedKTau W P
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kEpsA_dom2 := by
      change (modelLinksInhabitedKClock) + 4 * (modelLinksInhabitedKRhoIncr W) +
          4 * (modelLinksInhabitedKARate W) * W.CT ≤ modelLinksInhabitedKEpsA W
      exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)
    kZeta2_dom3 := by
      change (modelLinksInhabitedKZetaLen W P κ) +
          (((modelLinksInhabitedWit.theta0 W P κ) + (modelLinksInhabitedKPsi W P κ)) * P.sStar) ^
          2 + 5 * W.Cvth ≤ modelLinksInhabitedWit.zeta2 W P κ
      exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)
    kAmpHold_dom3 := by
      change (modelLinksInhabitedKEpsA W) ≤ modelLinksInhabitedKAmpHold W
      exact le_trans (le_max_of_le_right (le_max_of_le_right (le_rfl))) (le_max_right _ _)
    kKappa_dom3 := by
      change (modelLinksInhabitedKRhoIncr W) + 2 * ((modelLinksInhabitedKRhoRate W) * W.CT) ≤
          modelLinksInhabitedKKappa W
      exact le_trans (le_max_of_le_right (le_max_of_le_right (le_rfl))) (le_max_right _ _)
    kE4_dom2 := by
      change 2 * ((kChi1 W) + (modelLinksInhabitedKBlendDrift W)) ≤
          modelLinksInhabitedKE4 W
      exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)
    kLogCoef_domB := by
      change 16000 * W.CW + 1600 * (modelLinksInhabitedKBlendPrev W) + 720 * P.H1p +
          9000 * W.CW * W.Cvth ≤ modelLinksInhabitedKLogCoef W P
      exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)
    kEigen_domB := by
      change 2 * (modelLinksInhabitedKEpsA W) + 4 * (modelLinksInhabitedKGrowthDrift W) +
          8 * (((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKE1 W)) +
            (4 * W.Cvth + 8 * W.Cvth ^ 2) * (modelLinksInhabitedKBlendPrev W)) +
          3 * (modelLinksInhabitedKF W) + 8 ≤ modelLinksInhabitedKEigen W
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kSigmaSum_dom2 := by
      change 60 * W.CW * W.Cvth ^ 2 + 16 * W.CWall * W.Cvth * (W.Cphi + W.Cvth) +
          16 * P.H1p * (W.Cphi + 2 * W.Cvth) + 8 * P.cLam * P.H2p ≤
          modelLinksInhabitedKSigmaSum W P
      exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)
    kChi1_le_kVsteer := by
      change (kChi1 W) ≤ modelLinksInhabitedKVsteer W P κ
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kHoldMass_dom3 := by
      change 2 * ((modelLinksInhabitedKCalGsharp W P κ) + (modelLinksInhabitedKTau W P) +
          2 * (modelLinksInhabitedKZetaLen W P κ) + 2) ≤ modelLinksInhabitedKHoldMass W P κ
      exact le_trans (le_max_of_le_right (le_max_of_le_right (le_rfl))) (le_max_right _ _)
    kTail_dom2 := by
      change 2 * ((5 * (1 + (modelLinksInhabitedKCalGsharp W P κ) / 2)) / W.zetaLo +
          W.zetaHi * ((modelLinksInhabitedKBlendPrev W) / 2 + 3 * (P.cLam * P.H2 + 1) *
            (1 + (modelLinksInhabitedKPhiSteer W P κ) / 2)) +
          (4 + 2 * (modelLinksInhabitedKStageLen W P)) *
          ((1 + (modelLinksInhabitedKCalGsharp W P κ) / 2) / W.zetaLo + 3 * W.zetaHi * W.Cvth)) ≤
          modelLinksInhabitedKTail W P κ
      exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)
    kGyr_domG := by
      change 2 * (modelLinksInhabitedKEpsA W) + 4 * (modelLinksInhabitedKRhoIncr W) +
          6 * (modelLinksInhabitedKGrowthDrift W) + 32 * W.Cvth + 6 ≤ modelLinksInhabitedKGyr W
      exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)
    kGamma_domG := by
      change (modelLinksInhabitedKEpsA W) + 3 * (modelLinksInhabitedKGrowthDrift W) +
          16 * W.Cvth + 3 ≤ modelLinksInhabitedKGamma W
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kEigen_domG := by
      change 16 * (modelLinksInhabitedKEpsA W) + 48 * (modelLinksInhabitedKRhoIncr W) +
          64 * (modelLinksInhabitedKGrowthDrift W) + 256 * W.Cvth + 40 ≤
          modelLinksInhabitedKEigen W
      exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)
    au_dom := by
      change 2 * (modelLinksInhabitedKGamma W) + 4 * (modelLinksInhabitedKLogCoef W P) + 1 ≤
          modelLinksInhabitedKGrowthRate W P
      exact le_trans (le_rfl) (le_max_right _ _)
    kStageLen_domG := by
      change 4 * (modelLinksInhabitedKGrowthRate W P) + 8 ≤ modelLinksInhabitedKStageLen W P
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kGamma_domB := by
      change 5 * (modelLinksInhabitedKGrowthDrift W) +
          8 * (((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKE1 W)) +
            (4 * W.Cvth + 8 * W.Cvth ^ 2) * (modelLinksInhabitedKBlendPrev W)) +
          3 * (modelLinksInhabitedKF W) + 2 * (modelLinksInhabitedKEpsA W) + 6 ≤
          modelLinksInhabitedKGamma W
      exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)
    kTopPair_domB := by
      change 2 * (modelLinksInhabitedKLogCoef W P) + 5 * (modelLinksInhabitedKGrowthDrift W) +
          8 * (((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKE1 W)) +
            (4 * W.Cvth + 8 * W.Cvth ^ 2) * (modelLinksInhabitedKBlendPrev W)) +
          4 * (modelLinksInhabitedKF W) + 2 * (modelLinksInhabitedKEpsA W) + 6 ≤
          modelLinksInhabitedKTopPair W P
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kStageLen_dom2 := by
      change 2 * (modelLinksInhabitedKTau W P) + 2 ≤ modelLinksInhabitedKStageLen W P
      exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)
    kTopPair_domP := by
      change (1 + (modelLinksInhabitedKLogCoef W P)) * (1 + (modelLinksInhabitedKEigen W)) *
          (1 + (modelLinksInhabitedKGyr W)) ≤ 1 + modelLinksInhabitedKTopPair W P
      have h : ((1 + (modelLinksInhabitedKLogCoef W P)) * (1 + (modelLinksInhabitedKEigen W)) *
          (1 + (modelLinksInhabitedKGyr W))) - 1 ≤ modelLinksInhabitedKTopPair W P :=
        le_trans (le_max_of_le_right (le_max_left _ _)) (le_max_right _ _)
      linarith
    kTopPair_dom := by
      change 8 * (modelLinksInhabitedKLogCoef W P) + 2 * (modelLinksInhabitedKEigen W) +
          4 * (modelLinksInhabitedKGyr W) + 6 * (modelLinksInhabitedKEpsA W) +
          24 * (modelLinksInhabitedKGrowthDrift W) + 12 * (modelLinksInhabitedKRhoIncr W) +
          96 * W.Cvth + 16 ≤ modelLinksInhabitedKTopPair W P
      exact le_trans (le_max_of_le_right (le_max_of_le_right (le_rfl))) (le_max_right _ _)
    kOldAmp_dom := by
      change 2 ≤ (max 1 (2))
      exact le_trans (le_rfl) (le_max_right _ _)
    kTau_domG := by
      change 2 * (modelLinksInhabitedKGrowthRate W P) ≤ modelLinksInhabitedKTau W P
      exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)
    kPsiG_dom := by
      change 168 * W.CW * W.zetaHi * W.CS ≤ modelLinksInhabitedKPsiG W
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    kClock_domOld := by
      change ((max 1 (2))) ≤ modelLinksInhabitedKClock
      exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)
    kZetaLen_dom3 := by
      change 4 * (modelLinksInhabitedKChi W P κ) ≤ modelLinksInhabitedKZetaLen W P κ
      exact le_trans (le_max_of_le_right (le_max_of_le_right (le_rfl))) (le_max_right _ _)
    kAmpLand_dom := by
      change (modelLinksInhabitedKRhoLand W P κ) + (modelLinksInhabitedKGain W P κ) ≤
          modelLinksInhabitedKAmpLand W P κ
      exact le_trans (le_max_of_le_right (le_max_left _ _)) (le_max_right _ _)
    kVarthetaHi_dom2 := by
      change 2 * (4 * ((modelLinksInhabitedKRhoIncr W) +
          2 * (modelLinksInhabitedKRhoRate W) * W.CT) +
          2 * (((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKE1 W)) +
            (4 * W.Cvth + 8 * W.Cvth ^ 2) * (modelLinksInhabitedKBlendPrev W)) +
          4 * (modelLinksInhabitedKChi W P κ) + 2 * (modelLinksInhabitedKGrowthDrift W)) + 2 ≤
          modelLinksInhabitedKVarthetaHi W P κ
      exact le_trans (le_max_of_le_right (le_max_left _ _)) (le_max_right _ _)
    kVarthetaFloor_dom2 := by
      change 2 * ((modelLinksInhabitedKRhoIncr W) +
          2 * (modelLinksInhabitedKRhoRate W) * W.CT) +
          (((modelLinksInhabitedKRhoRate W) + (modelLinksInhabitedKE1 W)) +
            (4 * W.Cvth + 8 * W.Cvth ^ 2) * (modelLinksInhabitedKBlendPrev W)) +
          2 * (modelLinksInhabitedKChi W P κ) + 2 * (modelLinksInhabitedKGrowthDrift W) + 2 ≤
          modelLinksInhabitedKVarthetaFloor W P κ
      exact le_trans (le_max_of_le_right (le_max_left _ _)) (le_max_right _ _)
    kPsiG_dom2 := by
      change 336 * W.CW * W.CS ≤ modelLinksInhabitedKPsiG W
      exact le_trans (le_max_of_le_right (le_rfl)) (le_max_right _ _)

/-- The witness value of `kEpsA` is at least `1`. -/
theorem kEpsA_ge (W : LemmaSWindows) : 1 ≤ modelLinksInhabitedKEpsA W :=
  le_max_left _ _
/-- The witness value of `kGrowthDrift` is at least `1`. -/
theorem kGrowthDrift_ge (W : LemmaSWindows) :
    1 ≤ modelLinksInhabitedKGrowthDrift W := le_max_left _ _
/-- The witness value of `kBlendDrift` is at least `1`. -/
theorem kBlendDrift_ge (W : LemmaSWindows) :
    1 ≤ modelLinksInhabitedKBlendDrift W := le_max_left _ _
/-- The witness value of `kChi1` is at least `1`. -/
theorem kChi1_ge (W : LemmaSWindows) : 1 ≤ kChi1 W :=
  le_max_left _ _
/-- The witness value of `kW0` is at least `1`. -/
theorem kW0_ge (W : LemmaSWindows) : 1 ≤ modelLinksInhabitedKW0 W :=
  le_max_left _ _
/-- The witness value of `kV0` is at least `1`. -/
theorem kV0_ge (W : LemmaSWindows) (P : DesignParams) :
    1 ≤ modelLinksInhabitedKV0 W P := le_max_left _ _
/-- The witness value of `kRed` is at least `1`. -/
theorem kRed_ge (W : LemmaSWindows) (P : DesignParams) :
    1 ≤ modelLinksInhabitedKRed W P := le_max_left _ _

end ModelLinksInhabited
end LemmaS
end AffineCore
