/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.RunBoxes
public import AffineCore.Skeleton.Framework.StageAux.SlopeRatio
public import AffineCore.Skeleton.Statement.StageAnalysis.HypShape
public import AffineCore.Design.Statement.Protocol.Instance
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
import Mathlib.Tactic.Basify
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Box lists of the blend and steer phases

The bootstrap boxes that a generic stage `j` carries through its blend phase `[ta, t1]` and its
steer phase `[t1, tb]`. Each box is a `BoxSpec`: an observable of the stage state with an assumed
band and a strictly narrower recovered band. In the constant bundles a field ending in `A` is an
assumed edge and one ending in `R` the matching recovered edge. The blend list `blendList` follows
the tilts of the top two layers, the relative tilt of the top layer, the vorticity of the previous
layer, the drift of `ρ`, the amplitude and slope of the top layer and the angle `ψ`. The steer list
`steerList` adds the covector length and the ratio `|ζ| / chi1` of the top layer and the normalised
vorticity `W = Ω_prev / σ`. Both lists end with `carriedSegments`, the boxes for the older layers,
and both use the compact set `confine`.

The strictness of the bands (`BlendStrict`, `SteerStrict`), the positivity of the stage scales
(`ScalesPos`) and the budgets that tie the recovered edges to the error size `εs` (`BlendBudget`,
`SteerBudget`, `CarryBudget`) go into `LeafFacts`.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.BoxesGeneric

open AffineCore.Protocol AffineCore.Protocol.StageSetup

/-- The tilt of layer `i`: the arcsine of the horizontal coordinate of the unit covector
`ζ_i / |ζ_i|`, its angle from the vertical. -/
@[expose]
def tiltIdx {m : ℕ} (P : Planting (m + 1)) (x : StageState (m + 1)) (i : Fin (m + 1)) : ℝ :=
  Real.arcsin ((Mat2.unitVec (Readings.zeta P x i)) 0)

/-- The relative tilt of layer `i`: its tilt minus the tilt of the layer below it, and for the
lowest layer its tilt minus the tilt `-ψ` of the base. -/
@[expose]
def varthetaIdx {m : ℕ} (P : Planting (m + 1)) (x : StageState (m + 1)) (i : Fin (m + 1)) : ℝ :=
  if h : i.val = 0 then tiltIdx P x i - (-x.psi)
  else tiltIdx P x i - tiltIdx P x ⟨i.val - 1, by omega⟩

/-- The index `m - 1` of the previous layer among the `m + 1` layers of stage `m`. -/
@[expose] def prevIdx (m : ℕ) : Fin (m + 1) := ⟨m - 1, by omega⟩

/-- The stage setup of stage `j` of the protocol `pd`. -/
@[expose] def setupAt (pd : ProtocolData) (j : ℕ) : StageSetup j := Readout.stageSetup pd j

/-- The clock size `σ_i` left by stage `i` of the protocol. -/
@[expose] def sigAt (pd : ProtocolData) (i : ℕ) : ℝ := Readout.sigma pd i

/-- The tilt angle `s` of stage `i`, read from its inputs. Tilt boxes are scaled by it. -/
@[expose] def tiltScaleAt (pd : ProtocolData) (i : ℕ) : ℝ := (Readout.stageSetup pd i).inp.sAngle

/-- The steering scale `ϖ = Λ s` of stage `j`, the steer rate times the tilt. -/
@[expose] def varpiAt (pd : ProtocolData) (j : ℕ) : ℝ :=
  (Readout.stageSetup pd j).inp.Lam * (Readout.stageSetup pd j).inp.sAngle

/-- The growing-mode slope `u* = sqrt(b/a)` of the new layer of stage `j`, evaluated at the planted
state. -/
@[expose] def ustarAt (pd : ProtocolData) (j : ℕ) : ℝ :=
  Readings.ustar pd.pr.eta (setupAt pd j).P (setupAt pd j).tin (setupAt pd j).x0 (Fin.last j)

/-- The tilt `s*` of the first stage. -/
@[expose] def sStarAt (pd : ProtocolData) : ℝ := Readout.tiltS pd 0

/-- The box for the angle `ψ`: assumed band `(1 ± tolA) s*` and recovered band `(1 ± tolR) s*`. -/
@[expose] def psiSpec (pd : ProtocolData) (j : ℕ) (tolA tolR : ℝ) : Boxes.BoxSpec j :=
  { f := fun x ↦ x.psi,
    lo := (1 - tolA) * sStarAt pd, hi := (1 + tolA) * sStarAt pd,
    lo' := (1 - tolR) * sStarAt pd, hi' := (1 + tolR) * sStarAt pd }

/-- The planted amplitude `-Θ` of the new layer of stage `j`. -/
@[expose]
def seedAmpAt (pd : ProtocolData) (j : ℕ) : ℝ := Readings.Pamp (setupAt pd j).x0 (Fin.last j)

/-- Constants of the compact set `confine` in which every phase keeps the stage state: bounds on the
covector lengths and vertical components, the flow maps, the amplitudes and the angle `ψ`. -/
structure ConfineConsts where
  /-- Lower bound on every covector length in `confine`. -/
  lenLo : ℝ
  /-- Upper bound on every covector length in `confine`. -/
  lenHi : ℝ
  /-- Lower bound on the vertical covector component of the top two layers in `confine`. -/
  z2Lo : ℝ
  /-- Flow map bound in `confine`: `‖M_i‖ ≤ frameK / s_i`. -/
  frameK : ℝ
  /-- Cap on `|Θ|` of the old layers in `confine`. -/
  thetaMax : ℝ
  /-- Cap on `|Ω_i| / σ_i` of the old layers in `confine`. -/
  omegaK : ℝ
  /-- Cap on `|Θ|` of the top layer in units of the target amplitude. -/
  thetaTopK : ℝ
  /-- Cap on `|Ω|` of the top layer in units of `N target / σ_{j-1}`. -/
  omTopK : ℝ
  /-- Cap on `|ψ|` in `confine`. -/
  psiMax : ℝ

/-- Cap on `|Θ_i|` in `confine`: `thetaTopK` times the target amplitude for the top layer and
`thetaMax` for the older ones. -/
@[expose] def thetaCap (cc : ConfineConsts) (pd : ProtocolData) (j : ℕ) (i : Fin (j + 1)) : ℝ :=
  if i.val = j then cc.thetaTopK * (setupAt pd j).inp.target else cc.thetaMax

/-- Cap on `|Ω_i|` in `confine`: `omTopK N target / σ_{j-1}` for the top layer and `omegaK σ_i` for
the older layers. -/
@[expose] def omegaCap (cc : ConfineConsts) (pd : ProtocolData) (j : ℕ) (i : Fin (j + 1)) : ℝ :=
  if i.val = j then
    cc.omTopK * (setupAt pd j).inp.Nlay * (setupAt pd j).inp.target / sigAt pd (j - 1)
  else cc.omegaK * sigAt pd i

/-- The compact set of stage states used by every phase of stage `j`: `|ψ| ≤ psiMax`, and for each
layer `det M = 1`, `‖M‖ ≤ frameK / s_i`, `|Θ|` and `|Ω|` below their caps, `lenLo ≤ |ζ| ≤ lenHi`,
`ζ 1 ≥ 1/8`, and `ζ 1 ≥ z2Lo` for the top two layers. -/
@[expose] def confine (cc : ConfineConsts) (pd : ProtocolData) (j : ℕ) : Set (StageState (j + 1)) :=
  {x | |x.psi| ≤ cc.psiMax ∧ ∀ i : Fin (j + 1),
    Mat2.det (x.M i) = 1 ∧ ‖x.M i‖ ≤ cc.frameK / tiltScaleAt pd i ∧
    |x.Theta i| ≤ thetaCap cc pd j i ∧ |x.Omega i| ≤ omegaCap cc pd j i ∧
    cc.lenLo ≤ ‖Readings.zeta (setupAt pd j).P x i‖ ∧
    ‖Readings.zeta (setupAt pd j).P x i‖ ≤ cc.lenHi ∧
    (1 / 8 : ℝ) ≤ (Readings.zeta (setupAt pd j).P x i) 1 ∧
    (j ≤ i.val + 1 → cc.z2Lo ≤ (Readings.zeta (setupAt pd j).P x i) 1)}

/-- Edges of the boxes for the older layers that every phase carries along: relative tilts,
vorticities and gradient ratios of the layers below the previous one, and the `ρ` drift and gradient
ratio of the previous layer. -/
structure CarriedConsts where
  /-- Assumed lower edge of the old relative tilts, in units of `s_i`. -/
  vthOldLoA : ℝ
  /-- Assumed upper edge of the old relative tilts, in units of `s_i`. -/
  vthOldHiA : ℝ
  /-- Recovered lower edge of the old relative tilts, in units of `s_i`. -/
  vthOldLoR : ℝ
  /-- Recovered upper edge of the old relative tilts, in units of `s_i`. -/
  vthOldHiR : ℝ
  /-- Assumed lower edge of the old vorticities, in units of `σ_i`. -/
  omOldLoA : ℝ
  /-- Assumed upper edge of the old vorticities, in units of `σ_i`. -/
  omOldHiA : ℝ
  /-- Recovered lower edge of the old vorticities, in units of `σ_i`. -/
  omOldLoR : ℝ
  /-- Recovered upper edge of the old vorticities, in units of `σ_i`. -/
  omOldHiR : ℝ
  /-- Assumed tolerance of the old gradient ratios around one. -/
  aOldTolA : ℝ
  /-- Recovered tolerance of the old gradient ratios around one. -/
  aOldTolR : ℝ
  /-- Assumed bound on the `ρ` drift of the previous layer. -/
  rhoDriftPrevA : ℝ
  /-- Recovered bound on the `ρ` drift of the previous layer. -/
  rhoDriftPrevR : ℝ
  /-- Assumed tolerance of the previous gradient ratio around one. -/
  aPrevTolA : ℝ
  /-- Recovered tolerance of the previous gradient ratio around one. -/
  aPrevTolR : ℝ

/-- Box for the drift of `ρ = log |ζ|` of the previous layer since the start of the stage. -/
@[expose] def specRhoDriftPrev (c : CarriedConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ Readings.rho (setupAt pd j).P x (prevIdx j) -
      Readings.rho (setupAt pd j).P (setupAt pd j).x0 (prevIdx j),
    lo := -c.rhoDriftPrevA, hi := c.rhoDriftPrevA, lo' := -c.rhoDriftPrevR, hi' := c.rhoDriftPrevR }

/-- Box for the gradient ratio `Aamp / σ_{j-1}²` of the previous layer, assumed in
`1 ± aPrevTolA`. -/
@[expose] def specAratioPrev (c : CarriedConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ Readings.Aamp (setupAt pd j).P x (prevIdx j) / sigAt pd (j - 1) ^ 2,
    lo := 1 - c.aPrevTolA, hi := 1 + c.aPrevTolA, lo' := 1 - c.aPrevTolR, hi' := 1 + c.aPrevTolR }

/-- Box for the relative tilt of the older layer `i`, in units of its tilt scale `s_i`. -/
@[expose] def specVarthetaAll (c : CarriedConsts) (pd : ProtocolData) (j : ℕ) (i : Fin j) :
    Boxes.BoxSpec j :=
  { f := fun x ↦ varthetaIdx (setupAt pd j).P x i.castSucc,
    lo := c.vthOldLoA * tiltScaleAt pd i, hi := c.vthOldHiA * tiltScaleAt pd i,
    lo' := c.vthOldLoR * tiltScaleAt pd i, hi' := c.vthOldHiR * tiltScaleAt pd i }

/-- Box for the vorticity `Ω_i` of an older layer `i < j - 1`, in units of `σ_i`. -/
@[expose] def spec_OmegaOld (c : CarriedConsts) (pd : ProtocolData) (j : ℕ) (i : Fin (j - 1)) :
    Boxes.BoxSpec j :=
  { f := fun x ↦ x.Omega ⟨i.val, by omega⟩,
    lo := c.omOldLoA * sigAt pd i, hi := c.omOldHiA * sigAt pd i,
    lo' := c.omOldLoR * sigAt pd i, hi' := c.omOldHiR * sigAt pd i }

/-- Box for the gradient ratio `Aamp_i / σ_i²` of an older layer `i < j - 1`, assumed in
`1 ± aOldTolA`. -/
@[expose] def spec_AratioOld (c : CarriedConsts) (pd : ProtocolData) (j : ℕ) (i : Fin (j - 1)) :
    Boxes.BoxSpec j :=
  { f := fun x ↦ Readings.Aamp (setupAt pd j).P x ⟨i.val, by omega⟩ / sigAt pd i ^ 2,
    lo := 1 - c.aOldTolA, hi := 1 + c.aOldTolA, lo' := 1 - c.aOldTolR, hi' := 1 + c.aOldTolR }

/-- The boxes of the older layers: the vorticity and gradient ratio of every layer below the
previous one and the relative tilt of every layer below the top. -/
@[expose]
def carriedSegments (c : CarriedConsts) (pd : ProtocolData) (j : ℕ) : List (Boxes.BoxSpec j) :=
  (List.finRange (j - 1)).map (spec_OmegaOld c pd j) ++
    (List.finRange (j - 1)).map (spec_AratioOld c pd j) ++
    (List.finRange j).map (specVarthetaAll c pd j)

section Blend

/-- Edges of the blend boxes of a stage, together with the constants of `confine` and of the carried
boxes. -/
structure BlendBoxConsts where
  /-- Constants of the compact set `confine` of the blend. -/
  conf : ConfineConsts
  /-- Edges of the carried boxes of the older layers in the blend. -/
  carried : CarriedConsts

  /-- Assumed bound on the previous tilt, in units of `s_j`. -/
  phiPrevA : ℝ
  /-- Recovered bound on the previous tilt, in units of `s_j`. -/
  phiPrevR : ℝ

  /-- Coefficient of `ϖ` in the assumed bound on the top tilt. -/
  phiTopVarpiA : ℝ
  /-- Coefficient of `s_j` in the assumed bound on the top tilt. -/
  phiTopSA : ℝ
  /-- Recovered lower edge of the top tilt, in units of `s_j`. -/
  phiTopLoR : ℝ
  /-- Recovered upper edge of the top tilt, in units of `s_j`. -/
  phiTopHiR : ℝ

  /-- Assumed drift of the top relative tilt from its value at `ta`, in units of `s_j`. -/
  vthTopDriftA : ℝ
  /-- Recovered drift of the top relative tilt from its value at `ta`, in units of `s_j`. -/
  vthTopDriftR : ℝ

  /-- Assumed bound on the previous vorticity, in units of `σ_{j-1}`. -/
  omPrevA : ℝ
  /-- Recovered bound on the previous vorticity, in units of `σ_{j-1}`. -/
  omPrevR : ℝ

  /-- Assumed drift of `ρ` of the top layer since `ta`. -/
  rhoTopDriftA : ℝ
  /-- Recovered drift of `ρ` of the top layer since `ta`. -/
  rhoTopDriftR : ℝ

  /-- Assumed lower edge of the top amplitude over the target. -/
  pTopLoA : ℝ
  /-- Assumed upper edge of the top amplitude over the target. -/
  pTopHiA : ℝ
  /-- Recovered lower edge of the top amplitude over the target. -/
  pTopLoR : ℝ
  /-- Recovered upper edge of the top amplitude over the target. -/
  pTopHiR : ℝ

  /-- Assumed tolerance of the slope ratio around one. -/
  slopeMu : ℝ
  /-- Recovered lower edge of the slope ratio. -/
  rLoR : ℝ
  /-- Recovered upper edge of the slope ratio. -/
  rHiR : ℝ

  /-- Assumed relative tolerance of `ψ` around `s*`. -/
  psiTolA : ℝ
  /-- Recovered relative tolerance of `ψ` around `s*`. -/
  psiTolR : ℝ

/-- The state at the start of the blend phase, the growth flow at the hit time `ta`. -/
@[expose] def blendStart (pd : ProtocolData) (j : ℕ) : StageState (j + 1) :=
  (setupAt pd j).virtualGrowth pd.pr pd.th ((setupAt pd j).ta pd.pr pd.th)

/-- Blend box for the tilt of the previous layer, in units of the tilt `s_j`. -/
@[expose] def specPhiPrevB (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ tiltIdx (setupAt pd j).P x (prevIdx j),
    lo := -(c.phiPrevA * tiltScaleAt pd j), hi := c.phiPrevA * tiltScaleAt pd j,
    lo' := -(c.phiPrevR * tiltScaleAt pd j), hi' := c.phiPrevR * tiltScaleAt pd j }

/-- Blend box for the tilt of the top layer: assumed within `phiTopVarpiA ϖ + phiTopSA s` of zero,
recovered in `[phiTopLoR s, phiTopHiR s]`. -/
@[expose] def specPhiTopB (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ tiltIdx (setupAt pd j).P x (Fin.last j),
    lo := -(c.phiTopVarpiA * varpiAt pd j + c.phiTopSA * tiltScaleAt pd j),
    hi := c.phiTopVarpiA * varpiAt pd j + c.phiTopSA * tiltScaleAt pd j,
    lo' := c.phiTopLoR * tiltScaleAt pd j, hi' := c.phiTopHiR * tiltScaleAt pd j }

/-- Blend box for the relative tilt of the top layer, within `vthTopDriftA s` (assumed) and
`vthTopDriftR s` (recovered) of its value at the start of the blend. -/
@[expose] def specVarthetaTopB (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ varthetaIdx (setupAt pd j).P x (Fin.last j),
    lo := varthetaIdx (setupAt pd j).P (blendStart pd j) (Fin.last j) -
      c.vthTopDriftA * tiltScaleAt pd j,
    hi := varthetaIdx (setupAt pd j).P (blendStart pd j) (Fin.last j) +
      c.vthTopDriftA * tiltScaleAt pd j,
    lo' := varthetaIdx (setupAt pd j).P (blendStart pd j) (Fin.last j) -
      c.vthTopDriftR * tiltScaleAt pd j,
    hi' := varthetaIdx (setupAt pd j).P (blendStart pd j) (Fin.last j) +
      c.vthTopDriftR * tiltScaleAt pd j }

/-- Blend box for the vorticity of the previous layer, in units of `σ_{j-1}`. -/
@[expose] def specOmegaPrevB (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ x.Omega (prevIdx j),
    lo := -(c.omPrevA * sigAt pd (j - 1)), hi := c.omPrevA * sigAt pd (j - 1),
    lo' := -(c.omPrevR * sigAt pd (j - 1)), hi' := c.omPrevR * sigAt pd (j - 1) }

/-- Blend box for the drift of `ρ` of the top layer since the start of the blend. -/
@[expose] def specRhoDriftTopB (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ Readings.rho (setupAt pd j).P x (Fin.last j) -
      Readings.rho (setupAt pd j).P (blendStart pd j) (Fin.last j),
    lo := -c.rhoTopDriftA, hi := c.rhoTopDriftA, lo' := -c.rhoTopDriftR, hi' := c.rhoTopDriftR }

/-- Blend box for the amplitude `-Θ` of the top layer divided by the target amplitude. -/
@[expose] def specPampTopB (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ Readings.Pamp x (Fin.last j) / (setupAt pd j).inp.target,
    lo := c.pTopLoA, hi := c.pTopHiA, lo' := c.pTopLoR, hi' := c.pTopHiR }

/-- Blend box for the slope ratio `Ω / (u*₀ Θ)` of the top layer, assumed in `1 ± slopeMu` and
recovered in `[rLoR, rHiR]`. -/
@[expose] def specSlopeRatioB (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := SlopeRatio.slopeRatio (ustarAt pd j) (seedAmpAt pd j) (Fin.last j),
    lo := 1 - c.slopeMu, hi := 1 + c.slopeMu, lo' := c.rLoR, hi' := c.rHiR }

/-- Blend box for the angle `ψ` around `s*`. -/
@[expose] def specPsiB (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  psiSpec pd j c.psiTolA c.psiTolR

/-- The list of blend boxes of stage `j`: ten boxes for the top two layers and `ψ`, then the carried
boxes of the older layers. -/
@[expose] def blendList (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : List (Boxes.BoxSpec j) :=
  [specPhiPrevB c pd j, specPhiTopB c pd j, specVarthetaTopB c pd j, specOmegaPrevB c pd j,
    specRhoDriftTopB c pd j, specRhoDriftPrev c.carried pd j, specAratioPrev c.carried pd j,
    specPampTopB c pd j, specSlopeRatioB c pd j, specPsiB c pd j] ++
    carriedSegments c.carried pd j

/-- The compact set of the blend boxes, `confine` with the blend constants. -/
@[expose] def blendC (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : Set (StageState (j + 1)) :=
  confine c.conf pd j

/-- The blend boxes of stage `j` as a `Boxes` record. -/
@[expose] def blendBoxes (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes j :=
  Boxes.ofList (blendList c pd j) (blendC c pd j)

/-- A state lies in the assumed bands of the blend boxes exactly when every box of `blendList` holds
its assumed band there. -/
theorem blendBoxes_inAssumed_iff (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ)
    (x : StageState (j + 1)) :
    (blendBoxes c pd j).InAssumed x ↔ ∀ b ∈ blendList c pd j, b.lo ≤ b.f x ∧ b.f x ≤ b.hi :=
  Boxes.ofList_inAssumed _ _ x

/-- The box `specPhiPrevB` belongs to `blendList`. -/
theorem spec_phiPrevB_mem (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specPhiPrevB c pd j ∈ blendList c pd j := by unfold blendList; simp

/-- The box `specPhiTopB` belongs to `blendList`. -/
theorem spec_phiTopB_mem (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specPhiTopB c pd j ∈ blendList c pd j := by unfold blendList; simp

/-- The box `specVarthetaTopB` belongs to `blendList`. -/
theorem spec_varthetaTopB_mem (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specVarthetaTopB c pd j ∈ blendList c pd j := by unfold blendList; simp

/-- The box `specOmegaPrevB` belongs to `blendList`. -/
theorem spec_OmegaPrevB_mem (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specOmegaPrevB c pd j ∈ blendList c pd j := by unfold blendList; simp

/-- The box `specRhoDriftTopB` belongs to `blendList`. -/
theorem spec_rhoDriftTopB_mem (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specRhoDriftTopB c pd j ∈ blendList c pd j := by unfold blendList; simp

/-- The carried box `specRhoDriftPrev` belongs to `blendList`. -/
theorem spec_rhoDriftPrev_mem_blend (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specRhoDriftPrev c.carried pd j ∈ blendList c pd j := by unfold blendList; simp

/-- The carried box `specAratioPrev` belongs to `blendList`. -/
theorem spec_AratioPrev_mem_blend (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specAratioPrev c.carried pd j ∈ blendList c pd j := by unfold blendList; simp

/-- The box `specPampTopB` belongs to `blendList`. -/
theorem spec_PampTopB_mem (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specPampTopB c pd j ∈ blendList c pd j := by unfold blendList; simp

/-- The box `specSlopeRatioB` belongs to `blendList`. -/
theorem spec_slopeRatioB_mem (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specSlopeRatioB c pd j ∈ blendList c pd j := by unfold blendList; simp

/-- The box `specPsiB` belongs to `blendList`. -/
theorem spec_psiB_mem (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specPsiB c pd j ∈ blendList c pd j := by unfold blendList; simp

/-- Each carried vorticity box `spec_OmegaOld i` belongs to `blendList`. -/
theorem spec_OmegaOld_mem_blend (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ)
    (i : Fin (j - 1)) : spec_OmegaOld c.carried pd j i ∈ blendList c pd j := by
  unfold blendList carriedSegments
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  exact Or.inr (Or.inl (Or.inl ⟨i, rfl⟩))

/-- Each carried gradient ratio box `spec_AratioOld i` belongs to `blendList`. -/
theorem spec_AratioOld_mem_blend (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ)
    (i : Fin (j - 1)) : spec_AratioOld c.carried pd j i ∈ blendList c pd j := by
  unfold blendList carriedSegments
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  exact Or.inr (Or.inl (Or.inr ⟨i, rfl⟩))

/-- Each carried relative tilt box `specVarthetaAll i` belongs to `blendList`. -/
theorem spec_varthetaAll_mem_blend (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ)
    (i : Fin j) : specVarthetaAll c.carried pd j i ∈ blendList c pd j := by
  unfold blendList carriedSegments
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  exact Or.inr (Or.inr ⟨i, rfl⟩)

/-- In the assumed bands of the blend boxes, each box of `blendList` holds its assumed band. -/
theorem bound_of_inAssumed_blend {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    {x : StageState (j + 1)} (h : (blendBoxes c pd j).InAssumed x) {b : Boxes.BoxSpec j}
    (hb : b ∈ blendList c pd j) : b.lo ≤ b.f x ∧ b.f x ≤ b.hi :=
  (blendBoxes_inAssumed_iff c pd j x).1 h b hb

/-- Entry `8` of `blendList` is the slope ratio box `specSlopeRatioB`. -/
theorem blendList_get_eight (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ)
    (h : 8 < (blendList c pd j).length) :
    (blendList c pd j).get ⟨8, h⟩ = specSlopeRatioB c pd j := by rfl

end Blend

section Steer

/-- Edges of the steer boxes of a stage, together with the constants of `confine` and of the carried
boxes. -/
structure SteerBoxConsts where
  /-- Constants of the compact set `confine` of the steer. -/
  conf : ConfineConsts
  /-- Edges of the carried boxes of the older layers in the steer. -/
  carried : CarriedConsts

  /-- Assumed bound on the previous tilt, in units of `ϖ`. -/
  phiPrevA : ℝ
  /-- Recovered bound on the previous tilt, in units of `ϖ`. -/
  phiPrevR : ℝ

  /-- Coefficient of `ϖ` in the assumed bound on the top tilt. -/
  phiTopVarpiA : ℝ
  /-- Coefficient of `s_j` in the assumed bound on the top tilt. -/
  phiTopSA : ℝ
  /-- Coefficient of `ϖ` in the recovered bound on the top tilt. -/
  phiTopVarpiR : ℝ
  /-- Coefficient of `s_j` in the recovered bound on the top tilt. -/
  phiTopSR : ℝ

  /-- Assumed lower edge of the top relative tilt, in units of `s_j`. -/
  vthTopLoA : ℝ
  /-- Assumed upper edge of the top relative tilt, in units of `s_j`. -/
  vthTopHiA : ℝ
  /-- Recovered lower edge of the top relative tilt, in units of `s_j`. -/
  vthTopLoR : ℝ
  /-- Recovered upper edge of the top relative tilt, in units of `s_j`. -/
  vthTopHiR : ℝ

  /-- Assumed lower edge of the previous vorticity, in units of `σ_{j-1}`. -/
  omPrevLoA : ℝ
  /-- Assumed upper edge of the previous vorticity, in units of `σ_{j-1}`. -/
  omPrevHiA : ℝ
  /-- Recovered lower edge of the previous vorticity, in units of `σ_{j-1}`. -/
  omPrevLoR : ℝ
  /-- Recovered upper edge of the previous vorticity, in units of `σ_{j-1}`. -/
  omPrevHiR : ℝ

  /-- Assumed lower edge of the top covector length. -/
  lenLoA : ℝ
  /-- Assumed upper edge of the top covector length. -/
  lenHiA : ℝ
  /-- Recovered lower edge of the top covector length. -/
  lenLoR : ℝ
  /-- Recovered upper edge of the top covector length. -/
  lenHiR : ℝ

  /-- Assumed lower edge of `|ζ| / chi1`. -/
  chiRatLoA : ℝ
  /-- Assumed upper edge of `|ζ| / chi1`. -/
  chiRatHiA : ℝ
  /-- Recovered lower edge of `|ζ| / chi1`. -/
  chiRatLoR : ℝ
  /-- Recovered upper edge of `|ζ| / chi1`. -/
  chiRatHiR : ℝ
  /-- Assumed lower edge of the sharp box for `|ζ| / chi1`. -/
  chiSharpLoA : ℝ
  /-- Assumed upper edge of the sharp box for `|ζ| / chi1`. -/
  chiSharpHiA : ℝ
  /-- Recovered lower edge of the sharp box for `|ζ| / chi1`. -/
  chiSharpLoR : ℝ
  /-- Recovered upper edge of the sharp box for `|ζ| / chi1`. -/
  chiSharpHiR : ℝ

  /-- Assumed lower edge of `W = Ω_prev / σ_{j-1}`. -/
  wLoA : ℝ
  /-- Assumed upper edge of `W`, shared with the sharp box. -/
  wHiA : ℝ
  /-- Recovered lower edge of `W`. -/
  wLoR : ℝ
  /-- Recovered upper edge of `W`, shared with the sharp box. -/
  wHiR : ℝ
  /-- Assumed lower edge of the sharp box for `W`. -/
  wSharpLoA : ℝ
  /-- Recovered lower edge of the sharp box for `W`. -/
  wSharpLoR : ℝ

  /-- Assumed lower edge of the top amplitude over the target. -/
  pTopLoA : ℝ
  /-- Assumed upper edge of the top amplitude over the target. -/
  pTopHiA : ℝ
  /-- Recovered lower edge of the top amplitude over the target. -/
  pTopLoR : ℝ
  /-- Recovered upper edge of the top amplitude over the target. -/
  pTopHiR : ℝ

  /-- Assumed relative tolerance of `ψ` around `s*`. -/
  psiTolA : ℝ
  /-- Recovered relative tolerance of `ψ` around `s*`. -/
  psiTolR : ℝ

/-- The length `chi1 = |ζ(t1)|` of the top covector at the start of the steer. -/
@[expose] def steerChi1 (pd : ProtocolData) (j : ℕ) : ℝ := (setupAt pd j).chi1 pd.pr pd.th

/-- Steer box for the tilt of the previous layer, in units of the steering scale `ϖ`. -/
@[expose] def specPhiPrevS (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ tiltIdx (setupAt pd j).P x (prevIdx j),
    lo := -(c.phiPrevA * varpiAt pd j), hi := c.phiPrevA * varpiAt pd j,
    lo' := -(c.phiPrevR * varpiAt pd j), hi' := c.phiPrevR * varpiAt pd j }

/-- Steer box for the tilt of the top layer, within `phiTopVarpi ϖ + phiTopS s` of zero. -/
@[expose] def specPhiTopS (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ tiltIdx (setupAt pd j).P x (Fin.last j),
    lo := -(c.phiTopVarpiA * varpiAt pd j + c.phiTopSA * tiltScaleAt pd j),
    hi := c.phiTopVarpiA * varpiAt pd j + c.phiTopSA * tiltScaleAt pd j,
    lo' := -(c.phiTopVarpiR * varpiAt pd j + c.phiTopSR * tiltScaleAt pd j),
    hi' := c.phiTopVarpiR * varpiAt pd j + c.phiTopSR * tiltScaleAt pd j }

/-- Steer box for the relative tilt of the top layer, in units of the tilt `s`. -/
@[expose] def specVarthetaTopS (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ varthetaIdx (setupAt pd j).P x (Fin.last j),
    lo := c.vthTopLoA * tiltScaleAt pd j, hi := c.vthTopHiA * tiltScaleAt pd j,
    lo' := c.vthTopLoR * tiltScaleAt pd j, hi' := c.vthTopHiR * tiltScaleAt pd j }

/-- Steer box for the vorticity of the previous layer, in units of `σ_{j-1}`. -/
@[expose] def specOmegaPrevS (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ x.Omega (prevIdx j),
    lo := c.omPrevLoA * sigAt pd (j - 1), hi := c.omPrevHiA * sigAt pd (j - 1),
    lo' := c.omPrevLoR * sigAt pd (j - 1), hi' := c.omPrevHiR * sigAt pd (j - 1) }

/-- Steer box for the covector length `|ζ|` of the top layer. -/
@[expose] def specZetaLenTopS (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ ‖Readings.zeta (setupAt pd j).P x (Fin.last j)‖,
    lo := c.lenLoA, hi := c.lenHiA, lo' := c.lenLoR, hi' := c.lenHiR }

/-- Steer box for the ratio `|ζ| / chi1` of the top covector length to its value at `t1`. -/
@[expose] def specChiRatio (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ ‖Readings.zeta (setupAt pd j).P x (Fin.last j)‖ / steerChi1 pd j,
    lo := c.chiRatLoA, hi := c.chiRatHiA, lo' := c.chiRatLoR, hi' := c.chiRatHiR }

/-- Steer box for the normalised vorticity `W = Ω_prev / σ_{j-1}` of the previous layer. -/
@[expose] def specWnorm (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ x.Omega (prevIdx j) / sigAt pd (j - 1),
    lo := c.wLoA, hi := c.wHiA, lo' := c.wLoR, hi' := c.wHiR }

/-- The sharp steer box for `|ζ| / chi1`, with the narrower edges `chiSharp*`. -/
@[expose]
def specChiRatioSharp (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ ‖Readings.zeta (setupAt pd j).P x (Fin.last j)‖ / steerChi1 pd j,
    lo := c.chiSharpLoA, hi := c.chiSharpHiA, lo' := c.chiSharpLoR, hi' := c.chiSharpHiR }

/-- The sharp steer box for `W = Ω_prev / σ_{j-1}`, with the lower edges `wSharp*` and the upper
edges of `specWnorm`. -/
@[expose] def specWnormSharp (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ x.Omega (prevIdx j) / sigAt pd (j - 1),
    lo := c.wSharpLoA, hi := c.wHiA, lo' := c.wSharpLoR, hi' := c.wHiR }

/-- Steer box for the amplitude `-Θ` of the top layer divided by the target amplitude. -/
@[expose] def specPampTop (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  { f := fun x ↦ Readings.Pamp x (Fin.last j) / (setupAt pd j).inp.target,
    lo := c.pTopLoA, hi := c.pTopHiA, lo' := c.pTopLoR, hi' := c.pTopHiR }

/-- Steer box for the angle `ψ` around `s*`. -/
@[expose] def specPsiS (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes.BoxSpec j :=
  psiSpec pd j c.psiTolA c.psiTolR

/-- The list of steer boxes of stage `j`: thirteen boxes for the top two layers and `ψ`, then the
carried boxes of the older layers. -/
@[expose] def steerList (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : List (Boxes.BoxSpec j) :=
  [specPhiPrevS c pd j, specPhiTopS c pd j, specVarthetaTopS c pd j, specOmegaPrevS c pd j,
    specZetaLenTopS c pd j, specRhoDriftPrev c.carried pd j, specAratioPrev c.carried pd j,
    specChiRatio c pd j, specWnorm c pd j, specChiRatioSharp c pd j, specWnormSharp c pd j,
    specPampTop c pd j, specPsiS c pd j] ++
    carriedSegments c.carried pd j

/-- The compact set of the steer boxes, `confine` with the steer constants. -/
@[expose] def steerC (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : Set (StageState (j + 1)) :=
  confine c.conf pd j

/-- The steer boxes of stage `j` as a `Boxes` record. -/
@[expose] def steerBoxes (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : Boxes j :=
  Boxes.ofList (steerList c pd j) (steerC c pd j)

/-- A state lies in the assumed bands of the steer boxes exactly when every box of `steerList` holds
its assumed band there. -/
private theorem steerBoxes_inAssumed_iff (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ)
    (x : StageState (j + 1)) :
    (steerBoxes c pd j).InAssumed x ↔ ∀ b ∈ steerList c pd j, b.lo ≤ b.f x ∧ b.f x ≤ b.hi :=
  Boxes.ofList_inAssumed _ _ x

/-- The box `specPhiPrevS` belongs to `steerList`. -/
theorem spec_phiPrevS_mem (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specPhiPrevS c pd j ∈ steerList c pd j := by unfold steerList; simp

/-- The box `specPhiTopS` belongs to `steerList`. -/
theorem spec_phiTopS_mem (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specPhiTopS c pd j ∈ steerList c pd j := by unfold steerList; simp

/-- The box `specVarthetaTopS` belongs to `steerList`. -/
theorem spec_varthetaTopS_mem (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specVarthetaTopS c pd j ∈ steerList c pd j := by unfold steerList; simp

/-- The box `specOmegaPrevS` belongs to `steerList`. -/
theorem spec_OmegaPrevS_mem (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specOmegaPrevS c pd j ∈ steerList c pd j := by unfold steerList; simp

/-- The box `specZetaLenTopS` belongs to `steerList`. -/
theorem spec_zetaLenTopS_mem (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specZetaLenTopS c pd j ∈ steerList c pd j := by unfold steerList; simp

/-- The carried box `specRhoDriftPrev` belongs to `steerList`. -/
theorem spec_rhoDriftPrev_mem_steer (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specRhoDriftPrev c.carried pd j ∈ steerList c pd j := by unfold steerList; simp

/-- The carried box `specAratioPrev` belongs to `steerList`. -/
theorem spec_AratioPrev_mem_steer (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specAratioPrev c.carried pd j ∈ steerList c pd j := by unfold steerList; simp

/-- The box `specChiRatio` belongs to `steerList`. -/
theorem spec_chiRatio_mem (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specChiRatio c pd j ∈ steerList c pd j := by unfold steerList; simp

/-- The box `specWnorm` belongs to `steerList`. -/
theorem spec_Wnorm_mem (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specWnorm c pd j ∈ steerList c pd j := by unfold steerList; simp

/-- The box `specChiRatioSharp` belongs to `steerList`. -/
theorem spec_chiRatioSharp_mem (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specChiRatioSharp c pd j ∈ steerList c pd j := by unfold steerList; simp

/-- The box `specPampTop` belongs to `steerList`. -/
theorem spec_PampTop_mem (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specPampTop c pd j ∈ steerList c pd j := by unfold steerList; simp

/-- The box `specPsiS` belongs to `steerList`. -/
theorem spec_psiS_mem (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) :
    specPsiS c pd j ∈ steerList c pd j := by unfold steerList; simp

/-- Each carried vorticity box `spec_OmegaOld i` belongs to `steerList`. -/
theorem spec_OmegaOld_mem_steer (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ)
    (i : Fin (j - 1)) : spec_OmegaOld c.carried pd j i ∈ steerList c pd j := by
  unfold steerList carriedSegments
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  exact Or.inr (Or.inl (Or.inl ⟨i, rfl⟩))

/-- Each carried gradient ratio box `spec_AratioOld i` belongs to `steerList`. -/
theorem spec_AratioOld_mem_steer (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ)
    (i : Fin (j - 1)) : spec_AratioOld c.carried pd j i ∈ steerList c pd j := by
  unfold steerList carriedSegments
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  exact Or.inr (Or.inl (Or.inr ⟨i, rfl⟩))

/-- Each carried relative tilt box `specVarthetaAll i` belongs to `steerList`. -/
theorem spec_varthetaAll_mem_steer (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ)
    (i : Fin j) : specVarthetaAll c.carried pd j i ∈ steerList c pd j := by
  unfold steerList carriedSegments
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  exact Or.inr (Or.inr ⟨i, rfl⟩)

/-- In the assumed bands of the steer boxes, each box of `steerList` holds its assumed band. -/
theorem bound_of_inAssumed_steer {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {x : StageState (j + 1)} (h : (steerBoxes c pd j).InAssumed x) {b : Boxes.BoxSpec j}
    (hb : b ∈ steerList c pd j) : b.lo ≤ b.f x ∧ b.f x ≤ b.hi :=
  (steerBoxes_inAssumed_iff c pd j x).1 h b hb

/-- The steer list of stage `j` has `13 + (j - 1) + (j - 1) + j` boxes. -/
theorem length_steerList (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) :
    (steerList c pd j).length = 13 + ((j - 1) + (j - 1) + j) := by
  simp [steerList, carriedSegments]
  omega

/-- Entry `5` of `steerList` is the carried box `specRhoDriftPrev`. -/
theorem steerList_get_five (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ)
    (h : 5 < (steerList c pd j).length) :
    (steerList c pd j).get ⟨5, h⟩ = specRhoDriftPrev c.carried pd j := by rfl

/-- Entry `6` of `steerList` is the carried box `specAratioPrev`. -/
theorem steerList_get_six (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ)
    (h : 6 < (steerList c pd j).length) :
    (steerList c pd j).get ⟨6, h⟩ = specAratioPrev c.carried pd j := by rfl

/-- Entry `8` of `steerList` is the normalised vorticity box `specWnorm`. -/
theorem steerList_get_eight (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ)
    (h : 8 < (steerList c pd j).length) :
    (steerList c pd j).get ⟨8, h⟩ = specWnorm c pd j := by rfl

/-- Entry `10` of `steerList` is the sharp box `specWnormSharp`. -/
theorem steerList_get_ten (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ)
    (h : 10 < (steerList c pd j).length) :
    (steerList c pd j).get ⟨10, h⟩ = specWnormSharp c pd j := by rfl

/-- Entry `11` of `steerList` is the top amplitude box `specPampTop`. -/
theorem steerList_get_eleven (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ)
    (h : 11 < (steerList c pd j).length) :
    (steerList c pd j).get ⟨11, h⟩ = specPampTop c pd j := by rfl

end Steer

section Validity

/-- The recovered bands of the carried boxes lie strictly inside the assumed ones. -/
structure CarriedStrict (c : CarriedConsts) : Prop where
  /-- The recovered lower relative-tilt edge of the older layers is strictly above the assumed
  edge. -/
  vthOldLo : c.vthOldLoA < c.vthOldLoR
  /-- The recovered upper relative-tilt edge of the older layers is strictly below the assumed
  edge. -/
  vthOldHi : c.vthOldHiR < c.vthOldHiA
  /-- The recovered lower older-layer vorticity edge is strictly above the assumed edge. -/
  omOldLo : c.omOldLoA < c.omOldLoR
  /-- The recovered upper older-layer vorticity edge is strictly below the assumed edge. -/
  omOldHi : c.omOldHiR < c.omOldHiA
  /-- The recovered older-layer gradient-ratio tolerance is strictly smaller than the assumed
  tolerance. -/
  aOld : c.aOldTolR < c.aOldTolA
  /-- The recovered previous-layer log-length drift tolerance is strictly smaller than the
  assumed one. -/
  rhoDriftPrev : c.rhoDriftPrevR < c.rhoDriftPrevA
  /-- The recovered previous-layer gradient-ratio tolerance is strictly smaller than the assumed
  tolerance. -/
  aPrev : c.aPrevTolR < c.aPrevTolA

/-- The recovered bands of the steer boxes lie strictly inside the assumed ones (the `ϖ` part of the
top tilt box only weakly), with `chiSharpLoA > 0` and `aPrevTolA < 1`. -/
structure SteerStrict (c : SteerBoxConsts) : Prop where
  /-- The carried older-layer bands have strictly narrower recovered edges. -/
  carried : CarriedStrict c.carried
  /-- The recovered previous-layer tilt tolerance is strictly smaller than the assumed
  tolerance. -/
  phiPrev : c.phiPrevR < c.phiPrevA
  /-- The recovered steering-scale coefficient in the top tilt bound does not exceed the assumed
  coefficient. -/
  phiTopVarpi : c.phiTopVarpiR ≤ c.phiTopVarpiA
  /-- The recovered tilt-scale coefficient in the top tilt bound is strictly smaller than the
  assumed coefficient. -/
  phiTopS : c.phiTopSR < c.phiTopSA
  /-- The recovered lower top relative-tilt edge is strictly above the assumed edge. -/
  vthTopLo : c.vthTopLoA < c.vthTopLoR
  /-- The recovered upper top relative-tilt edge is strictly below the assumed edge. -/
  vthTopHi : c.vthTopHiR < c.vthTopHiA
  /-- The recovered lower previous-layer vorticity edge is strictly above the assumed edge. -/
  omPrevLo : c.omPrevLoA < c.omPrevLoR
  /-- The recovered upper previous-layer vorticity edge is strictly below the assumed edge. -/
  omPrevHi : c.omPrevHiR < c.omPrevHiA
  /-- The recovered covector-length floor is strictly above the assumed floor. -/
  lenLo : c.lenLoA < c.lenLoR
  /-- The recovered covector-length ceiling is strictly below the assumed ceiling. -/
  lenHi : c.lenHiR < c.lenHiA
  /-- The recovered lower covector-length ratio is strictly above the assumed ratio. -/
  chiRatLo : c.chiRatLoA < c.chiRatLoR
  /-- The recovered upper covector-length ratio is strictly below the assumed ratio. -/
  chiRatHi : c.chiRatHiR < c.chiRatHiA
  /-- The recovered sharp lower covector-length ratio is strictly above the assumed ratio. -/
  chiSharpLo : c.chiSharpLoA < c.chiSharpLoR
  /-- The recovered sharp upper covector-length ratio is strictly below the assumed ratio. -/
  chiSharpHi : c.chiSharpHiR < c.chiSharpHiA
  /-- The recovered lower normalized-shear edge is strictly above the assumed edge. -/
  wLo : c.wLoA < c.wLoR
  /-- The recovered upper normalized-shear edge is strictly below the assumed edge. -/
  wHi : c.wHiR < c.wHiA
  /-- The recovered sharp lower normalized-shear edge is strictly above the assumed edge. -/
  wSharpLo : c.wSharpLoA < c.wSharpLoR
  /-- The recovered amplitude-ratio floor is strictly above the assumed floor. -/
  pTopLo : c.pTopLoA < c.pTopLoR
  /-- The recovered amplitude-ratio ceiling is strictly below the assumed ceiling. -/
  pTopHi : c.pTopHiR < c.pTopHiA
  /-- The assumed sharp lower covector-length ratio is positive. -/
  chiSharpLoA_pos : 0 < c.chiSharpLoA
  /-- The assumed previous-layer gradient-ratio tolerance is strictly below one. -/
  aPrevTolA_lt_one : c.carried.aPrevTolA < 1
  /-- The recovered relative angle tolerance is strictly smaller than the assumed tolerance. -/
  psiTol : c.psiTolR < c.psiTolA

/-- The recovered bands of the blend boxes lie strictly inside the assumed ones, with `slopeMu > 0`
and `aPrevTolR ≤ 1`. -/
structure BlendStrict (c : BlendBoxConsts) : Prop where
  /-- The carried older-layer bands have strictly narrower recovered edges. -/
  carried : CarriedStrict c.carried
  /-- The recovered previous-layer tilt tolerance is strictly smaller than the assumed
  tolerance. -/
  phiPrev : c.phiPrevR < c.phiPrevA
  /-- The assumed steering-scale contribution to the top tilt bound is nonnegative. -/
  phiTopVarpiA_nonneg : 0 ≤ c.phiTopVarpiA
  /-- The recovered lower top-tilt coefficient is strictly above `-phiTopSA`. -/
  phiTopLo : -c.phiTopSA < c.phiTopLoR
  /-- The recovered upper top-tilt coefficient is strictly below `phiTopSA`. -/
  phiTopHi : c.phiTopHiR < c.phiTopSA
  /-- The recovered top relative-tilt drift tolerance is strictly smaller than the assumed one. -/
  vthTopDrift : c.vthTopDriftR < c.vthTopDriftA
  /-- The recovered previous-layer vorticity tolerance is strictly smaller than the assumed one. -/
  omPrev : c.omPrevR < c.omPrevA
  /-- The recovered top log-length drift tolerance is strictly smaller than the assumed one. -/
  rhoTopDrift : c.rhoTopDriftR < c.rhoTopDriftA
  /-- The recovered amplitude-ratio floor is strictly above the assumed floor. -/
  pTopLo : c.pTopLoA < c.pTopLoR
  /-- The recovered amplitude-ratio ceiling is strictly below the assumed ceiling. -/
  pTopHi : c.pTopHiR < c.pTopHiA
  /-- The recovered slope-ratio floor lies strictly above `1-slopeMu`. -/
  slopeLo : 1 - c.slopeMu < c.rLoR
  /-- The recovered slope-ratio ceiling lies strictly below `1+slopeMu`. -/
  slopeHi : c.rHiR < 1 + c.slopeMu
  /-- The assumed relative slope-ratio tolerance is positive. -/
  slopeMu_pos : 0 < c.slopeMu
  /-- The recovered previous-layer gradient-ratio tolerance is at most one. -/
  aPrevTolR_le_one : c.carried.aPrevTolR ≤ 1
  /-- The recovered relative angle tolerance is strictly smaller than the assumed tolerance. -/
  psiTol : c.psiTolR < c.psiTolA

/-- The set `confine` lies inside the open set `Uopen` of the stage: `detLo < 1`, `lenLo` and `z2Lo`
of the thresholds below those of `confine`. -/
structure ConfineInside (th : StageField.Thresholds) (cc : ConfineConsts) : Prop where
  /-- The determinant cutoff is strictly below the conserved value one. -/
  det : th.detLo < 1
  /-- The compact covector-length floor lies strictly above the nondegeneracy cutoff. -/
  len : th.lenLo < cc.lenLo
  /-- The compact vertical-component floor lies strictly above the nondegeneracy cutoff. -/
  z2 : th.z2Lo < cc.z2Lo

/-- Positivity of the scales of stage `j`: the tilts `s_i`, the clock sizes `σ_i` of the earlier
stages, `ϖ`, `u*` and the seed amplitude, and `s*`. -/
structure ScalesPos (pd : ProtocolData) (j : ℕ) : Prop where
  /-- Every tilt scale through stage `j` is positive. -/
  tilt : ∀ i : ℕ, i ≤ j → 0 < tiltScaleAt pd i
  /-- Every clock scale with `i+1 ≤ j` is positive. -/
  sig : ∀ i : ℕ, i + 1 ≤ j → 0 < sigAt pd i
  /-- The steering scale `Λ*s` of stage `j` is positive. -/
  varpi : 0 < varpiAt pd j
  /-- The planted growing-mode slope of the newest layer is positive. -/
  ustar_pos : 0 < ustarAt pd j
  /-- The planted amplitude `-Θ` of the newest layer is positive. -/
  seedAmp_pos : 0 < seedAmpAt pd j
  /-- The initial-stage tilt is positive. -/
  sStar_pos : 0 < sStarAt pd

end Validity

section LeafFacts

/-- Rate constants that turn the error size `εs` into the drift allowed in the recovered blend and
steer bands. -/
structure CoreConsts where
  /-- Rate constant of the previous tilt forcing, in `phiPrevR ≥ e kF εs`. -/
  kF : ℝ
  /-- Drift constant of the top relative tilt in the blend. -/
  kE1 : ℝ
  /-- Drift constant of `ρ` of the top layer in the blend. -/
  kE23 : ℝ
  /-- Recovered previous vorticity edge carried in from the growth. -/
  cGomPrevR : ℝ

  /-- Rate constant of the `ρ` drift of the previous layer in the steer. -/
  rhoRateS : ℝ
  /-- Rate constant of the previous gradient ratio drift in the steer. -/
  aRateS : ℝ

/-- Budget for the blend boxes: the recovered edges of the previous tilt, the previous vorticity,
the top relative tilt and the `ρ` drift absorb the drifts `kF εs`, `kE1 εs`, `kE23 εs` and the
coupling through `Cvth`. -/
structure BlendBudget (W : StageWindows) (cB : BlendBoxConsts) (K : CoreConsts) (epsS : ℝ) :
    Prop where

  /-- The assumed previous-layer tilt allowance is nonnegative. -/
  phiPrevA_nonneg : 0 ≤ cB.phiPrevA
  /-- The recovered previous-layer tilt allowance is nonnegative. -/
  phiPrevR_nonneg : 0 ≤ cB.phiPrevR
  /-- The recovered previous-layer vorticity allowance is nonnegative. -/
  omPrevR_nonneg : 0 ≤ cB.omPrevR
  /-- The recovered drift allowance for the top relative tilt is nonnegative. -/
  vthTopDriftR_nonneg : 0 ≤ cB.vthTopDriftR
  /-- The recovered top log-length drift allowance is nonnegative. -/
  rhoTopDriftR_nonneg : 0 ≤ cB.rhoTopDriftR

  /-- The feedback coefficient `8*Cvth*phiPrevA` is at most one half. -/
  phiPrev_loop : 8 * W.Cvth * cB.phiPrevA ≤ 1 / 2
  /-- The tilt error `kF*epsS` is at most one half. -/
  phiPrev_small : K.kF * epsS ≤ 1 / 2
  /-- The exponential tilt error bound fits in the recovered previous-layer allowance. -/
  phiPrev_budget : Real.exp 1 * K.kF * epsS ≤ cB.phiPrevR

  /-- The growth contribution and tilt-induced vorticity error fit in `omPrevR`. -/
  omPrev_budget : K.cGomPrevR + 2 * (1 + cB.carried.aPrevTolA) * cB.phiPrevR ≤ cB.omPrevR

  /-- The direct tilt error and previous-layer vorticity contribution fit in the top
  relative-tilt drift allowance. -/
  vthTop_budget : K.kE1 * epsS + (2 * W.Cvth) ^ 2 * 2 * cB.omPrevR ≤ cB.vthTopDriftR

  /-- The direct log-length error and previous-layer vorticity contribution fit in the top drift
  allowance. -/
  rhoTop_budget : K.kE23 * epsS + 2 * W.Cvth * 2 * cB.omPrevR ≤ cB.rhoTopDriftR

  /-- The assumed lower edge of the top amplitude-to-target ratio is positive. -/
  pTopLoA_pos : 0 < cB.pTopLoA

/-- Sign conditions on the steer edges: positive lower edges for the covector length, the ratio and
the amplitude, `chiRatLoA < 1 < chiRatHiA` and `wLoA < 0 < wHiA`. -/
structure SteerBudget (W : StageWindows) (cS : SteerBoxConsts) (K : CoreConsts) (epsS : ℝ) :
    Prop where

  /-- The recovered previous-layer tilt allowance is nonnegative. -/
  phiPrevR_nonneg : 0 ≤ cS.phiPrevR
  /-- The recovered lower covector-length edge is positive. -/
  lenLoR_pos : 0 < cS.lenLoR

  /-- The assumed lower covector-length ratio is positive. -/
  chiRatLoA_pos : 0 < cS.chiRatLoA
  /-- The assumed lower covector-length ratio lies below its initial value one. -/
  chiRatLoA_lt_one : cS.chiRatLoA < 1
  /-- The assumed upper covector-length ratio lies above its initial value one. -/
  one_lt_chiRatHiA : 1 < cS.chiRatHiA
  /-- The assumed lower normalized-shear edge is negative. -/
  wLoA_neg : cS.wLoA < 0
  /-- The assumed upper normalized-shear edge is positive. -/
  wHiA_pos : 0 < cS.wHiA

  /-- The assumed lower amplitude-to-target ratio is positive. -/
  pTopLoA_pos : 0 < cS.pTopLoA

/-- The carried bands of the previous layer recovered in the blend, widened by the steer drift
`rhoRateS εs` and the factor `exp (aRateS εs)`, fit inside the steer recovered bands. -/
structure CarryBudget (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts) (epsS : ℝ) :
    Prop where
  /-- The blend log-length drift plus the steer drift budget fits in the steer allowance. -/
  rhoDriftPrev : cB.carried.rhoDriftPrevR + K.rhoRateS * epsS ≤ cS.carried.rhoDriftPrevR
  /-- Exponential growth during the steer keeps the upper gradient ratio inside its recovered
  band. -/
  aPrev_hi : (1 + cB.carried.aPrevTolR) * Real.exp (K.aRateS * epsS) ≤ 1 + cS.carried.aPrevTolR
  /-- Exponential decay during the steer keeps the lower gradient ratio inside its recovered
  band. -/
  aPrev_lo : 1 - cS.carried.aPrevTolR ≤ (1 - cB.carried.aPrevTolR) * Real.exp (-(K.aRateS * epsS))

/-- Scale conditions of the steer boxes at stage `j`: the recovered top tilt and relative tilt fit
inside the recovered previous tilt band, and the relative tilt band stays within `[-π/2, π/2]`. -/
structure SteerScaleBudget (pd : ProtocolData) (cS : SteerBoxConsts) (j : ℕ) : Prop where
  /-- The recovered top tilt plus the upper top relative tilt fits in the previous-layer tilt
  allowance. -/
  phiPrev_lo : cS.phiTopVarpiR * varpiAt pd j + (cS.phiTopSR + cS.vthTopHiR) * tiltScaleAt pd j ≤
    cS.phiPrevR * varpiAt pd j
  /-- The recovered top tilt minus the lower top relative tilt fits in the previous-layer tilt
  allowance. -/
  phiPrev_hi : cS.phiTopVarpiR * varpiAt pd j + (cS.phiTopSR - cS.vthTopLoR) * tiltScaleAt pd j ≤
    cS.phiPrevR * varpiAt pd j
  /-- The scaled assumed lower top relative tilt lies above `-π/2`. -/
  vthTopLo_ge : -(Real.pi / 2) ≤ cS.vthTopLoA * tiltScaleAt pd j
  /-- The scaled assumed upper top relative tilt lies below `π/2`. -/
  vthTopHi_le : cS.vthTopHiA * tiltScaleAt pd j ≤ Real.pi / 2

/-- Everything about the blend and steer constants that the generic stage leaves use at stage `j`:
the budgets, the strict nesting of bands, positive scales and `confine` inside the open set. -/
structure LeafFacts (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (C : StageAnalysis.HypConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (epsS : ℝ) (j : ℕ) : Prop where
  /-- The stage error size is nonnegative. -/
  epsS_nonneg : 0 ≤ epsS
  /-- The blend error terms fit within their recovered box allowances. -/
  blend : BlendBudget W cB K epsS
  /-- The steer box edges have the signs and unit comparisons required by the recovery
  estimates. -/
  steer : SteerBudget W cS K epsS
  /-- The older-layer bounds survive the drift from the blend into the steer. -/
  carry : CarryBudget cB cS K epsS
  /-- The steering and tilt scales place the recovered tilt bands inside the previous-layer and
  angle bounds. -/
  steerScale : SteerScaleBudget (Protocol.protocolData W.CS P N1 k) cS j
  /-- The protocol tilt, clock, steering, planted slope and amplitude scales are positive where
  required. -/
  scales : ScalesPos (Protocol.protocolData W.CS P N1 k) j
  /-- The blend recovered bands lie strictly inside their assumed bands. -/
  strictB : BlendStrict cB
  /-- The steer recovered bands lie strictly inside their assumed bands. -/
  strictS : SteerStrict cS
  /-- The blend compact-set floors lie above the nondegeneracy cutoffs. -/
  insideB : ConfineInside (Protocol.protocolData W.CS P N1 k).th cB.conf
  /-- The steer compact-set floors lie above the nondegeneracy cutoffs. -/
  insideS : ConfineInside (Protocol.protocolData W.CS P N1 k).th cS.conf

end LeafFacts

end AffineCore.Skeleton.StageAux.BoxesGeneric
