/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Windows
public import AffineCore.Design.Statement.Readout
public import AffineCore.Design.Statement.Protocol.Protocol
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
# The protocol of the construction and its readout

Fixes the protocol that Theorem 1 runs. `Protocol.scheduleOf` gives stage `m` its tilt, rates,
kick range, frequency `N_m`, seed, target `N_m^(β - 1)` and the lengths of the blend and the steer
from the design, `N₁`, the derivative counts `k` and the two last gradient scales.
`Protocol.protocolData` combines it with the profiles of the design, the thresholds
`thresholdsOfRecord` and an initial history at time `1`, when the swap of the profile is over.
`Protocol.readout` reads the run into a `SkeletonReadout`, and `Protocol.familyReadout` does the
same with the kick of one stage replaced by an arbitrary strength `l`, so that the steps of Lemma S
can be stated along every member of the kick family.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Protocol

/-- The inputs of stage number `m` given the two last gradient scales `sPrev` and `sLast`. With
the log gain `L = (k_m + 5 + β) log N_m`, the tilt is `s*` for `m ≤ 1` and `L sPrev / sLast`
after, the rate is `Γ = sLast sin s`, the steering rate `Λ` is `Λ₁` and then `L`, the kick range
is `[0, c_Λ Λ sin s]`, the seed is `-N_m^(-(k_m + 6))` and the target `N_m^(β - 1)`. The blend
lasts one unit of the clock and the steer `1 + 1 / Λ`, and the growth horizon is
`CS (L + 2 + 1 / Λ) / Γ` for `m ≤ 1` and `CS / sPrev` after. -/
@[expose] def scheduleOf (CS : ℝ) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    (sPrev sLast : ℝ) : StageInputs :=
  { sAngle := stageTilt P m (logGain P N1 k m) sPrev sLast
    Gam := stageRate P m (logGain P N1 k m) sPrev sLast
    Lam := steerRate P m (logGain P N1 k m)
    lamMax := steerRange P m (logGain P N1 k m) sPrev sLast
    Nlay := N P N1 m
    seed := thetaSeed P N1 k m
    target := (N P N1 m) ^ (beta - 1)
    horizon := if m ≤ 1 then
        CS * (logGain P N1 k m + 1 + (1 + 1 / steerRate P m (logGain P N1 k m))) /
          stageRate P m (logGain P N1 k m) sPrev sLast
      else CS / sPrev
    blendLen := 1
    steerLen := 1 + 1 / steerRate P m (logGain P N1 k m) }

/-- The thresholds of the protocol: determinants above `1/2`, covector lengths above `1/4` and
vertical components of the two newest covectors above `1/8`. -/
@[expose] def thresholdsOfRecord : StageField.Thresholds := ⟨1 / 2, 1 / 4, 1 / 8⟩

/-- The protocol data of the construction: the profiles `η`, `η₂` of the design, the thresholds of
record, the schedule `scheduleOf`, and the initial history at time `1` with no layers, base
amplitude `A₀` and gradient scale `σ₀`. -/
@[expose] def protocolData (CS : ℝ) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) : ProtocolData :=
  { pr := ⟨P.eta, P.eta2⟩
    th := thresholdsOfRecord
    schedule := scheduleOf CS P N1 k
    H0 := initialHistory 1 P.A0 P.sigma0 }

/-- The time `t` lies in the window `[t_in, t_b]` of stage `m - 1`, the stage that plants the layer
numbered `m`, and `m > 0`. -/
@[expose] def FamActive (pd : ProtocolData) (m : ℕ) (t : ℝ) : Prop :=
  0 < m ∧ Readout.tIn pd (m - 1) ≤ t ∧ t ≤ Readout.tB pd (m - 1)

open Classical in
/-- The stirring angle when the stage of the layer numbered `m` is run with kick `l`: inside that
stage's window it follows the trajectory with kick `l`, elsewhere the protocol. -/
@[expose] def psiWith (pd : ProtocolData) (m : ℕ) (l : ℝ) (t : ℝ) : ℝ :=
  if FamActive pd m t then ((Readout.stageSetup pd (m - 1)).family pd.pr pd.th l t).psi
  else Protocol.psi pd.pr pd.th pd.schedule pd.H0 t

open Classical in
/-- The rate of the stirring angle when the stage of the layer numbered `m` is run with kick `l`:
the angle component of that stage's field with kick `l` inside its window, `0` before the first
stage, and the field of the running stage with its chosen kick elsewhere. -/
@[expose] def psidotWith (pd : ProtocolData) (m : ℕ) (l : ℝ) (t : ℝ) : ℝ :=
  if FamActive pd m t then
    ((Readout.stageSetup pd (m - 1)).fieldAt pd.pr pd.th l t
      ((Readout.stageSetup pd (m - 1)).family pd.pr pd.th l t)).psi
  else if t < pd.H0.tin then 0 else
    ((Readout.stageSetup pd (Readout.stageIndex pd t)).fieldAt pd.pr pd.th
        ((Readout.stageSetup pd (Readout.stageIndex pd t)).lam pd.pr pd.th)
        t (Protocol.stateAt pd.pr pd.th pd.schedule pd.H0 t)).psi

open Classical in
/-- The layer numbered `j` at time `t` when the stage of the layer numbered `m` is run with kick
`l`, with the identity flow map and zero amplitudes for `j = 0`. -/
@[expose] def layerWith (pd : ProtocolData) (m : ℕ) (l : ℝ) (j : ℕ) (t : ℝ) : Layer :=
  if h : FamActive pd m t ∧ 0 < j ∧ j - 1 < m - 1 + 1 then
    ((Readout.stageSetup pd (m - 1)).family pd.pr pd.th l t).layer ⟨j - 1, h.2.2⟩
  else if 0 < j then Protocol.layerAt pd.pr pd.th pd.schedule pd.H0 (j - 1) t
  else Layer.mk (ContinuousLinearMap.id ℝ R2) 0 0

/-- The planted unit vector of the layer numbered `j`, and `e₁` for `j = 0`. -/
@[expose]
def pCovNo (pd : ProtocolData) (j : ℕ) : R2 := if j = 0 then e 1 else Readout.pCov pd (j - 1)

/-- The skeleton readout of the protocol with the kick of stage number `m` replaced by `l`. Layers
are numbered from `1`, entry `0` is the base, and for `m = 0` nothing is replaced. -/
@[expose]
def readoutWith (P : DesignParams) (pd : ProtocolData) (m : ℕ) (l : ℝ) : SkeletonReadout :=
  { psi := psiWith pd m l
    psidot := psidotWith pd m l
    M := fun j t ↦ (layerWith pd m l j t).M
    Minv := fun j t ↦ Mat2.transpose (Mat2.cotrans (layerWith pd m l j t).M)
    zeta := fun j t ↦ Mat2.cotrans (layerWith pd m l j t).M (pCovNo pd j)
    phi :=
      fun j t ↦ Real.arcsin ((Mat2.unitVec (Mat2.cotrans (layerWith pd m l j t).M (pCovNo pd j))) 0)
    Theta := fun j t ↦ (layerWith pd m l j t).Theta
    Omega := fun j t ↦ (layerWith pd m l j t).Omega
    p := pCovNo pd
    lam := fun n ↦ if n = 0 then 0 else if n = m then l else Readout.lam pd (n - 1)
    tIn := fun n ↦ if n = 0 then 0 else Readout.tIn pd (n - 1)
    tA := fun n ↦ if n = 0 then 0 else Readout.tA pd (n - 1)
    tOne := fun n ↦ if n = 0 then 0 else Readout.tOne pd (n - 1)
    tB := fun n ↦ if n = 0 then 0 else Readout.tB pd (n - 1)
    Tstar := Readout.Tstar pd
    sigma := fun n ↦ if n = 0 then P.sigma0 else Readout.sigma pd (n - 1) }

/-- The skeleton readout of the protocol run with the design `P`, the first frequency `N1` and the
derivative counts `k`. -/
@[expose]
def readout (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) : SkeletonReadout :=
  readoutWith P (protocolData W.CS P N1 k) 0 0

/-- The skeleton readout of the protocol with the kick of stage number `m` replaced by `l`. -/
@[expose]
def familyReadout (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (l : ℝ) :
    SkeletonReadout :=
  readoutWith P (protocolData W.CS P N1 k) m l

/-- No stage of the protocol run with `P`, `N1` and `k` falls back to a default. -/
@[expose]
def NoDefaultBranchOf (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) : Prop :=
  NoDefaultBranch (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
    (protocolData W.CS P N1 k).schedule (protocolData W.CS P N1 k).H0

end Protocol
end AffineCore
