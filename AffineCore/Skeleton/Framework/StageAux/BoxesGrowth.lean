/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.Regularity
public import AffineCore.Skeleton.Framework.StageAux.SlopeRatio
import AffineCore.Skeleton.Framework.StageAux.BoxesWF
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Box list of the growth phase

The bootstrap boxes of the growth phase `[tin, ta]` of a stage. `specs` lists nine boxes for the top
two layers and the angle `ψ` (tilts, relative tilt, previous vorticity, covector length of the new
layer, `ρ` drift and gradient ratio of the previous layer, slope ratio, `ψ`), then the boxes of the
older layers. The edges come from the constant bundle `Consts` (assumed edges end in `A`, recovered
ones in `R`) and from the stage scales frozen at planting, `Frozen`, read off the protocol by
`Frozen.ofStage`. The compact set is `confining`, written with the adjugate `adjT` so that it is
visibly closed.

We also prove what `StageLeaves` needs of these boxes: `confining` is compact and lies in the open
set `Uopen` (`isCompact_confining`, `confining_subset_Uopen`), every observable is continuous there
(`specs_continuousOn`), and strict constants give strictly nested bands (`specs_strict`). Together
these give `growthBoxes_wellFormed_of`. `inAssumed_iff` and `inRecovered_iff` unfold the two band
conditions.
-/

public section

noncomputable section

open Set BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace BoxesGrowth

open Protocol Protocol.StageSetup Protocol.StageSetup.Boxes
open scoped ContDiff

/-- The adjugate transpose of a 2 by 2 matrix, written entrywise. It equals the cotransform of a
matrix of determinant one. -/
@[expose] def adjT (M : Mat2) : Mat2 :=
  Mat2.ofEntries (Mat2.entry M 1 1) (-(Mat2.entry M 1 0)) (-(Mat2.entry M 0 1)) (Mat2.entry M 0 0)

/-- For `det M = 1` the cotransform `Mat2.cotrans M` is the adjugate transpose `adjT M`. -/
theorem cotrans_eq_adjT {M : Mat2} (h : Mat2.det M = 1) : Mat2.cotrans M = adjT M := by
  unfold Mat2.cotrans adjT
  rw [h, inv_one, one_smul]

/-- The tilt of layer `i`: the arcsine of the horizontal coordinate of its unit covector `ehat`. -/
@[expose] def tiltChart {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m) : ℝ :=
  Real.arcsin ((Readings.ehat P x i) 0)

/-- The relative tilt of layer `i`: its tilt minus the tilt of the layer below, and for the lowest
layer its tilt plus `ψ`. -/
@[expose] def relTilt {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m) : ℝ :=
  if h :
    i.val =
    0 then tiltChart P x i + x.psi else tiltChart P x i - tiltChart P x ⟨i.val - 1, by omega⟩

/-- The gradient ratio `Aamp_i / sig_i²` of layer `i` against a given clock size. -/
@[expose]
def ampRatio {m : ℕ} (P : Planting m) (sig : Fin m → ℝ) (x : StageState m) (i : Fin m) : ℝ :=
  Readings.Aamp P x i / sig i ^ 2

/-- Scales of a stage frozen at its planting time: the steering scale `ϖ`, the tilts `s_i` and clock
sizes `σ_i` of all layers, the initial `ρ` of the previous layer, the slope `u*₀` and amplitude of
the planted layer, and the caps used by `confining`. -/
structure Frozen (n : ℕ) where
  /-- The steering scale `ϖ = Λ s` of the stage. -/
  varpi : ℝ
  /-- The tilt `s_i` of each layer. -/
  s : Fin (n + 1) → ℝ
  /-- The clock size `σ_i` of each layer. -/
  sig : Fin (n + 1) → ℝ
  /-- `ρ` of the previous layer at planting. -/
  rho0 : ℝ

  /-- The growing-mode slope `u*₀` of the new layer at planting. -/
  ustar0 : ℝ
  /-- The planted amplitude `-Θ` of the new layer. -/
  seedAmp : ℝ
  /-- Cap on the flow map norm of each layer in `confining`. -/
  normCap : Fin (n + 1) → ℝ
  /-- Cap on `|Θ_i|` in `confining`. -/
  ThetaCap : Fin (n + 1) → ℝ
  /-- Cap on `|Ω_i|` in `confining`. -/
  OmegaCap : Fin (n + 1) → ℝ

/-- Edges of the growth boxes and constants of the compact set `confining`. Fields ending in `A` are
assumed edges, those ending in `R` recovered edges, and `psiCap`, `lenLoC`, `lenHiC`, `z2C` bound
`ψ`, the covector lengths and their vertical components in `confining`. -/
structure Consts where
  /-- Assumed bound on the previous tilt, in units of `ϖ`. -/
  phiPrevA : ℝ
  /-- Recovered bound on the previous tilt, in units of `ϖ`. -/
  phiPrevR : ℝ
  /-- Coefficient of `ϖ` in the assumed bound on the new tilt. -/
  phiTopA1 : ℝ
  /-- Coefficient of `s` in the assumed bound on the new tilt. -/
  phiTopA2 : ℝ
  /-- Coefficient of `ϖ` in the recovered bound on the new tilt. -/
  phiTopR1 : ℝ
  /-- Coefficient of `s` in the recovered bound on the new tilt. -/
  phiTopR2 : ℝ
  /-- Assumed lower edge of the new relative tilt, in units of `s`. -/
  vthTopLoA : ℝ
  /-- Recovered lower edge of the new relative tilt, in units of `s`. -/
  vthTopLoR : ℝ
  /-- Recovered upper edge of the new relative tilt, in units of `s`. -/
  vthTopHiR : ℝ
  /-- Assumed upper edge of the new relative tilt, in units of `s`. -/
  vthTopHiA : ℝ
  /-- Assumed lower edge of the previous vorticity, as `-OmPrevLoA σ`. -/
  OmPrevLoA : ℝ
  /-- Recovered lower edge of the previous vorticity, as `-OmPrevLoR σ`. -/
  OmPrevLoR : ℝ
  /-- Recovered upper edge of the previous vorticity, in units of `σ`. -/
  OmPrevHiR : ℝ
  /-- Assumed upper edge of the previous vorticity, in units of `σ`. -/
  OmPrevHiA : ℝ
  /-- Assumed lower edge of the new covector length. -/
  chiLoA : ℝ
  /-- Recovered lower edge of the new covector length. -/
  chiLoR : ℝ
  /-- Recovered upper edge of the new covector length. -/
  chiHiR : ℝ
  /-- Assumed upper edge of the new covector length. -/
  chiHiA : ℝ
  /-- Assumed lower edge of the previous `ρ` drift, in units of its tilt. -/
  rhoDriftLoA : ℝ
  /-- Recovered lower edge of the previous `ρ` drift, in units of its tilt. -/
  rhoDriftLoR : ℝ
  /-- Recovered upper edge of the previous `ρ` drift, in units of its tilt. -/
  rhoDriftHiR : ℝ
  /-- Assumed upper edge of the previous `ρ` drift, in units of its tilt. -/
  rhoDriftHiA : ℝ
  /-- Assumed lower edge of the old vorticities, in units of `σ_i`. -/
  OmOldLoA : ℝ
  /-- Recovered lower edge of the old vorticities, in units of `σ_i`. -/
  OmOldLoR : ℝ
  /-- Recovered upper edge of the old vorticities, in units of `σ_i`. -/
  OmOldHiR : ℝ
  /-- Assumed upper edge of the old vorticities, in units of `σ_i`. -/
  OmOldHiA : ℝ
  /-- Assumed tolerance of the old gradient ratios around one. -/
  aOldA : ℝ
  /-- Recovered tolerance of the old gradient ratios around one. -/
  aOldR : ℝ
  /-- Assumed lower edge of the lower relative tilts, in units of `s_i`. -/
  vthOldLoA : ℝ
  /-- Recovered lower edge of the lower relative tilts, in units of `s_i`. -/
  vthOldLoR : ℝ
  /-- Recovered upper edge of the lower relative tilts, in units of `s_i`. -/
  vthOldHiR : ℝ
  /-- Assumed upper edge of the lower relative tilts, in units of `s_i`. -/
  vthOldHiA : ℝ
  /-- Assumed tolerance of the previous gradient ratio around one. -/
  aPrevA : ℝ
  /-- Recovered tolerance of the previous gradient ratio around one. -/
  aPrevR : ℝ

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
  /-- Cap on `|ψ|` in `confining`. -/
  psiCap : ℝ
  /-- Lower bound on the covector lengths in `confining`. -/
  lenLoC : ℝ
  /-- Upper bound on the covector lengths in `confining`. -/
  lenHiC : ℝ
  /-- Lower bound on the vertical covector component of the top two layers in `confining`. -/
  z2C : ℝ

/-- Positivity of the frozen scales: `ϖ`, the tilts, the clock sizes of the earlier stages, `u*₀`
and the seed amplitude. -/
structure Frozen.Pos {n : ℕ} (F : Frozen n) : Prop where
  /-- The frozen steering scale is positive. -/
  varpi_pos : 0 < F.varpi
  /-- Every frozen layer tilt is positive. -/
  s_pos : ∀ i, 0 < F.s i

  /-- The clock scales of layers preceding the newest layer are positive. -/
  sig_pos : ∀ i : Fin (n + 1), i.val + 1 ≤ n → 0 < F.sig i
  /-- The planted growing-mode slope is positive. -/
  ustar0_pos : 0 < F.ustar0
  /-- The planted amplitude `-Theta` is positive. -/
  seedAmp_pos : 0 < F.seedAmp

/-- The recovered edges of the growth boxes lie strictly inside the assumed ones (the `ϖ` part of
the top tilt box only weakly), with `slopeMu > 0`. -/
structure Consts.Strict (c : Consts) : Prop where
  /-- The recovered previous-tilt coefficient is strictly inside its assumed edge. -/
  phiPrev : c.phiPrevR < c.phiPrevA
  /-- The recovered steering-scale coefficient does not exceed the assumed one. -/
  phiTop1 : c.phiTopR1 ≤ c.phiTopA1
  /-- The recovered stage-tilt coefficient is strictly below the assumed one. -/
  phiTop2 : c.phiTopR2 < c.phiTopA2
  /-- The available steering-scale coefficient margin is nonnegative. -/
  phiTopR1_nonneg : 0 ≤ c.phiTopA1 - c.phiTopR1
  /-- The recovered lower edge of the newest relative tilt improves the assumed edge. -/
  vthTopLo : c.vthTopLoA < c.vthTopLoR
  /-- The recovered upper edge of the newest relative tilt improves the assumed edge. -/
  vthTopHi : c.vthTopHiR < c.vthTopHiA
  /-- The recovered negative-vorticity allowance is smaller than the assumed one. -/
  OmPrevLo : c.OmPrevLoR < c.OmPrevLoA
  /-- The recovered previous-vorticity upper edge improves the assumed edge. -/
  OmPrevHi : c.OmPrevHiR < c.OmPrevHiA
  /-- The recovered covector-length lower edge improves the assumed edge. -/
  chiLo : c.chiLoA < c.chiLoR
  /-- The recovered covector-length upper edge improves the assumed edge. -/
  chiHi : c.chiHiR < c.chiHiA
  /-- The recovered logarithmic-length drift has a strictly better lower edge. -/
  rhoDriftLo : c.rhoDriftLoA < c.rhoDriftLoR
  /-- The recovered logarithmic-length drift has a strictly better upper edge. -/
  rhoDriftHi : c.rhoDriftHiR < c.rhoDriftHiA
  /-- The recovered lower vorticity coefficient of older layers improves its edge. -/
  OmOldLo : c.OmOldLoA < c.OmOldLoR
  /-- The recovered upper vorticity coefficient of older layers improves its edge. -/
  OmOldHi : c.OmOldHiR < c.OmOldHiA
  /-- The recovered gradient-ratio tolerance for older layers is strictly smaller. -/
  aOld : c.aOldR < c.aOldA
  /-- The recovered lower relative-tilt edge for older layers is strictly larger. -/
  vthOldLo : c.vthOldLoA < c.vthOldLoR
  /-- The recovered upper relative-tilt edge for older layers is strictly smaller. -/
  vthOldHi : c.vthOldHiR < c.vthOldHiA
  /-- The recovered previous-layer gradient-ratio tolerance is strictly smaller. -/
  aPrev : c.aPrevR < c.aPrevA
  /-- The assumed slope-ratio tolerance is positive. -/
  slopeMu_pos : 0 < c.slopeMu
  /-- The recovered lower slope-ratio edge lies above `1 - slopeMu`. -/
  rLo : 1 - c.slopeMu < c.rLoR
  /-- The recovered upper slope-ratio edge lies below `1 + slopeMu`. -/
  rHi : c.rHiR < 1 + c.slopeMu
  /-- The recovered steering-angle tolerance is strictly smaller. -/
  psiTol : c.psiTolR < c.psiTolA

section Specs

/-- The index `n - 1` of the previous layer among the `n + 1` layers of stage `n`. -/
@[expose] def prevIdx (n : ℕ) : Fin (n + 1) := ⟨n - 1, by omega⟩

/-- Growth box for the tilt of the previous layer, in units of the steering scale `ϖ`. -/
@[expose] def boxPhiPrev (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n) : BoxSpec n :=
  ⟨fun x ↦ tiltChart P x (prevIdx n), -(c.phiPrevA * F.varpi), c.phiPrevA * F.varpi,
    -(c.phiPrevR * F.varpi), c.phiPrevR * F.varpi⟩

/-- Growth box for the tilt of the new layer, within `phiTopA1 ϖ + phiTopA2 s` of zero. -/
@[expose] def boxPhiTop (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n) : BoxSpec n :=
  ⟨fun x ↦ tiltChart P x (Fin.last n),
    -(c.phiTopA1 * F.varpi + c.phiTopA2 * F.s (Fin.last n)), c.phiTopA1 * F.varpi +
      c.phiTopA2 * F.s (Fin.last n),
    -(c.phiTopR1 * F.varpi + c.phiTopR2 * F.s (Fin.last n)), c.phiTopR1 * F.varpi +
      c.phiTopR2 * F.s (Fin.last n)⟩

/-- Growth box for the relative tilt of the new layer, in units of its tilt `s`. -/
@[expose]
def boxVarthetaTop (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n) : BoxSpec n :=
  ⟨fun x ↦ relTilt P x (Fin.last n), c.vthTopLoA * F.s (Fin.last n), c.vthTopHiA * F.s (Fin.last n),
    c.vthTopLoR * F.s (Fin.last n), c.vthTopHiR * F.s (Fin.last n)⟩

/-- Growth box for the vorticity of the previous layer, in units of its clock size `σ`. -/
@[expose] def boxOmegaPrev (c : Consts) {n : ℕ} (F : Frozen n) : BoxSpec n :=
  ⟨fun x ↦ x.Omega (prevIdx n), -(c.OmPrevLoA * F.sig (prevIdx n)), c.OmPrevHiA * F.sig (prevIdx n),
    -(c.OmPrevLoR * F.sig (prevIdx n)), c.OmPrevHiR * F.sig (prevIdx n)⟩

/-- Growth box for the covector length `|ζ|` of the new layer, assumed in `[chiLoA, chiHiA]` and
recovered in `[chiLoR, chiHiR]`. -/
@[expose] def boxZetaLenTop (c : Consts) {n : ℕ} (P : Planting (n + 1)) : BoxSpec n :=
  ⟨fun x ↦ ‖Readings.zeta P x (Fin.last n)‖, c.chiLoA, c.chiHiA, c.chiLoR, c.chiHiR⟩

/-- Growth box for the drift of `ρ` of the previous layer from its planted value, in units of its
tilt. -/
@[expose]
def boxRhoDriftPrev (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n) : BoxSpec n :=
  ⟨fun x ↦ Readings.rho P x (prevIdx n) - F.rho0,
    c.rhoDriftLoA * F.s (prevIdx n), c.rhoDriftHiA * F.s (prevIdx n),
    c.rhoDriftLoR * F.s (prevIdx n), c.rhoDriftHiR * F.s (prevIdx n)⟩

/-- Growth box for the gradient ratio `Aamp / σ²` of the previous layer, assumed in `1 ± aPrevA`. -/
@[expose]
def boxAratioPrev (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n) : BoxSpec n :=
  ⟨fun x ↦ ampRatio P F.sig x (prevIdx n), 1 - c.aPrevA, 1 + c.aPrevA, 1 - c.aPrevR, 1 + c.aPrevR⟩

/-- Growth box for the slope ratio `Ω / (u*₀ Θ)` of the new layer, assumed in `1 ± slopeMu`. -/
@[expose] def boxSlopeRatio (c : Consts) {n : ℕ} (F : Frozen n) : BoxSpec n :=
  ⟨SlopeRatio.slopeRatio F.ustar0 F.seedAmp (Fin.last n), 1 - c.slopeMu,
    1 + c.slopeMu, c.rLoR, c.rHiR⟩

/-- The tilt of the first layer, the reference `s*` for the angle `ψ`. -/
@[expose] def sOne {n : ℕ} (F : Frozen n) : ℝ := F.s ⟨0, Nat.succ_pos n⟩

/-- Growth box for the angle `ψ`, in `(1 ± psiTol) s*`. -/
@[expose] def boxPsi (c : Consts) {n : ℕ} (F : Frozen n) : BoxSpec n :=
  ⟨fun x ↦ x.psi, (1 - c.psiTolA) * sOne F, (1 + c.psiTolA) * sOne F,
    (1 - c.psiTolR) * sOne F, (1 + c.psiTolR) * sOne F⟩

/-- Growth box for the vorticity of an older layer `i`, in units of its clock size `σ_i`. -/
@[expose] def boxOmegaOld (c : Consts) {n : ℕ} (F : Frozen n) (i : Fin (n + 1)) : BoxSpec n :=
  ⟨fun x ↦ x.Omega i, c.OmOldLoA * F.sig i, c.OmOldHiA * F.sig i, c.OmOldLoR * F.sig i,
    c.OmOldHiR * F.sig i⟩

/-- Growth box for the gradient ratio of an older layer `i`, assumed in `1 ± aOldA`. -/
@[expose] def boxAratioOld (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n)
    (i : Fin (n + 1)) : BoxSpec n :=
  ⟨fun x ↦ ampRatio P F.sig x i, 1 - c.aOldA, 1 + c.aOldA, 1 - c.aOldR, 1 + c.aOldR⟩

/-- Growth box for the relative tilt of a lower layer `i`, in units of its tilt `s_i`. -/
@[expose] def boxVarthetaAll (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n)
    (i : Fin (n + 1)) : BoxSpec n :=
  ⟨fun x ↦ relTilt P x i, c.vthOldLoA * F.s i, c.vthOldHiA * F.s i,
    c.vthOldLoR * F.s i, c.vthOldHiR * F.s i⟩

/-- The layer `min i n` as an element of `Fin (n + 1)`. -/
def layerIdx (n i : ℕ) : Fin (n + 1) := ⟨min i n, by omega⟩

/-- For `i ≤ n` the layer `layerIdx n i` is `i`. -/
theorem layerIdx_val {n i : ℕ} (h : i ≤ n) : (layerIdx n i).val = i := by
  change min i n = i
  exact Nat.min_eq_left h

/-- The layers `0, ..., n - 2` below the previous one. -/
def oldLayers (n : ℕ) : List (Fin (n + 1)) := (List.range (n - 1)).map (layerIdx n)

/-- The layers `0, ..., n - 1` below the new one. -/
def lowerLayers (n : ℕ) : List (Fin (n + 1)) := (List.range n).map (layerIdx n)

/-- The growth box list of stage `n`: nine boxes for the top two layers and `ψ`, then the vorticity
and gradient ratio of each older layer and the relative tilt of each lower layer. -/
@[expose] def specs (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n) : List (BoxSpec n) :=
  [boxPhiPrev c P F, boxPhiTop c P F, boxVarthetaTop c P F, boxOmegaPrev c F, boxZetaLenTop c P,
    boxRhoDriftPrev c P F, boxAratioPrev c P F, boxSlopeRatio c F, boxPsi c F] ++
  ((List.range (n - 1)).map (fun i ↦ boxOmegaOld c F (layerIdx n i)) ++
    (List.range (n - 1)).map (fun i ↦ boxAratioOld c P F (layerIdx n i)) ++
    (List.range n).map (fun i ↦ boxVarthetaAll c P F (layerIdx n i)))

end Specs

/-- The compact set of the growth boxes: `|ψ| ≤ psiCap` and, for each layer, `det M = 1`, `‖M‖`
below its cap, the length and vertical component of `adjT M p` in range, and `|Θ|`, `|Ω|` below
their caps. -/
@[expose] def confining (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n) :
    Set (StageState (n + 1)) :=
  {x | |x.psi| ≤ c.psiCap ∧ ∀ i : Fin (n + 1),
    Mat2.det (x.M i) = 1 ∧ ‖x.M i‖ ≤ F.normCap i ∧
    c.lenLoC ≤ ‖adjT (x.M i) (P.p i)‖ ∧ ‖adjT (x.M i) (P.p i)‖ ≤ c.lenHiC ∧
    ((1 / 8 : ℝ) ≤ (adjT (x.M i) (P.p i)) 1 ∧ (n ≤ i.val + 1 → c.z2C ≤ (adjT (x.M i) (P.p i)) 1)) ∧
    |x.Theta i| ≤ F.ThetaCap i ∧ |x.Omega i| ≤ F.OmegaCap i}

/-- The growth boxes as a `Boxes` record, with the list `specs` and the set `confining`. -/
@[expose] def growthBoxes (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n) : Boxes n :=
  Boxes.ofList (specs c P F) (confining c P F)

/-- Coefficients of the caps in `Frozen.ofStage` (flow map norms, amplitudes and vorticities of old
and new layers) and of the length bound `taMaxG` of the growth phase. -/
structure CapConsts where
  /-- Flow map cap of the first layer. -/
  normCapOne : ℝ
  /-- Flow map cap coefficient of the later layers, in `normCapCoef / s_i`. -/
  normCapCoef : ℝ
  /-- Factor on the planted amplitude in the cap on `|Θ|` of an old layer. -/
  ThetaOldCoef : ℝ
  /-- Exponent coefficient in the cap `|seed| e^{ThetaTopCoef Γ horizon}` on `|Θ|` of the new
  layer. -/
  ThetaTopCoef : ℝ
  /-- Cap on `|Ω_i| / σ_i` of the old layers. -/
  OmOldCoef : ℝ
  /-- Factor in the cap on `|Ω|` of the new layer, in units of `N |Θ cap| / σ_{j-1}`. -/
  OmTopCoef : ℝ
  /-- Coefficient of the growth time bound `taMaxG = taMaxCoef Λ / Γ`. -/
  taMaxCoef : ℝ

/-- The frozen scales of stage `j` read off the protocol: `ϖ = Λ s`, the tilts and clock sizes of
all stages, the planted `ρ`, `u*` and seed amplitude, and the caps built from `CapConsts`. -/
@[expose] def Frozen.ofStage (k : CapConsts) (pd : ProtocolData) (j : ℕ) : Frozen j where
  varpi := (Readout.inputs pd j).Lam * (Readout.inputs pd j).sAngle
  s := fun i ↦ Readout.tiltS pd i.val
  sig := fun i ↦ Readout.sigma pd i.val
  rho0 := Readings.rho (Readout.stageSetup pd j).P (Readout.stageSetup pd j).x0 (prevIdx j)
  ustar0 := Readings.ustar pd.pr.eta (Readout.stageSetup pd j).P (Readout.stageSetup pd j).tin
    (Readout.stageSetup pd j).x0 (Fin.last j)
  seedAmp := Readings.Pamp (Readout.stageSetup pd j).x0 (Fin.last j)
  normCap := fun i ↦ if i.val = 0 then k.normCapOne else k.normCapCoef / Readout.tiltS pd i.val
  ThetaCap := fun i ↦ if i.val = j then
      |(Readout.inputs pd j).seed| *
        Real.exp (k.ThetaTopCoef * (Readout.inputs pd j).Gam * (Readout.inputs pd j).horizon)
    else k.ThetaOldCoef * Readings.Pamp (Readout.stageSetup pd j).x0 i
  OmegaCap := fun i ↦ if i.val = j then
      k.OmTopCoef * (Readout.inputs pd j).Nlay *
        (|(Readout.inputs pd j).seed| *
          Real.exp (k.ThetaTopCoef * (Readout.inputs pd j).Gam * (Readout.inputs pd j).horizon)) /
        Readout.sigma pd (j - 1)
    else k.OmOldCoef * Readout.sigma pd i.val

/-- The constants of the growth boxes: the edges `box` and the cap coefficients `cap`. -/
structure GrowthBoxConsts where
  /-- The box edges and the constants of `confining`. -/
  box : Consts
  /-- The cap coefficients of `Frozen.ofStage`. -/
  cap : CapConsts

/-- The previous tilt box `boxPhiPrev` at stage `j` of the protocol. -/
@[expose] def specPhiPrev (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) : BoxSpec j :=
  boxPhiPrev c.box (Readout.stageSetup pd j).P (Frozen.ofStage c.cap pd j)

/-- The new layer's tilt box `boxPhiTop` at stage `j` of the protocol. -/
@[expose] def specPhiTop (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) : BoxSpec j :=
  boxPhiTop c.box (Readout.stageSetup pd j).P (Frozen.ofStage c.cap pd j)

/-- The relative tilt box `boxVarthetaTop` at stage `j` of the protocol. -/
@[expose] def specVthTop (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) : BoxSpec j :=
  boxVarthetaTop c.box (Readout.stageSetup pd j).P (Frozen.ofStage c.cap pd j)

/-- The previous vorticity box `boxOmegaPrev` at stage `j` of the protocol. -/
@[expose] def specOmPrev (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) : BoxSpec j :=
  boxOmegaPrev c.box (Frozen.ofStage c.cap pd j)

/-- The covector length box `boxZetaLenTop` at stage `j` of the protocol. -/
@[expose] def specChi (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) : BoxSpec j :=
  boxZetaLenTop c.box (Readout.stageSetup pd j).P

/-- The `ρ` drift box `boxRhoDriftPrev` at stage `j` of the protocol. -/
@[expose] def specRhoDrift (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) : BoxSpec j :=
  boxRhoDriftPrev c.box (Readout.stageSetup pd j).P (Frozen.ofStage c.cap pd j)

/-- The previous gradient ratio box `boxAratioPrev` at stage `j` of the protocol. -/
@[expose] def specAPrev (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) : BoxSpec j :=
  boxAratioPrev c.box (Readout.stageSetup pd j).P (Frozen.ofStage c.cap pd j)

/-- The slope ratio box `boxSlopeRatio` at stage `j` of the protocol. -/
@[expose] def specSlopeRatio (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) : BoxSpec j :=
  boxSlopeRatio c.box (Frozen.ofStage c.cap pd j)

/-- The angle box `boxPsi` at stage `j` of the protocol. -/
@[expose] def specPsi (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) : BoxSpec j :=
  boxPsi c.box (Frozen.ofStage c.cap pd j)

/-- The relative tilt box of lower layer `i` at stage `j` of the protocol. -/
@[expose] def specVthOld (c : GrowthBoxConsts) (pd : ProtocolData) (j i : ℕ) : BoxSpec j :=
  boxVarthetaAll c.box (Readout.stageSetup pd j).P (Frozen.ofStage c.cap pd j) (layerIdx j i)

/-- The vorticity box of older layer `i` at stage `j` of the protocol. -/
@[expose] def specOmOld (c : GrowthBoxConsts) (pd : ProtocolData) (j i : ℕ) : BoxSpec j :=
  boxOmegaOld c.box (Frozen.ofStage c.cap pd j) (layerIdx j i)

/-- The gradient ratio box of older layer `i` at stage `j` of the protocol. -/
@[expose] def specAOld (c : GrowthBoxConsts) (pd : ProtocolData) (j i : ℕ) : BoxSpec j :=
  boxAratioOld c.box (Readout.stageSetup pd j).P (Frozen.ofStage c.cap pd j) (layerIdx j i)

/-- The growth box list `specs` at stage `j` of the protocol. -/
@[expose] def growthList (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) : List (BoxSpec j) :=
  specs c.box (Readout.stageSetup pd j).P (Frozen.ofStage c.cap pd j)

/-- `growthList` unfolds to `specs` with the planting and frozen scales of stage `j`. -/
theorem growthList_eq (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) :
    growthList c pd j = specs c.box (Readout.stageSetup pd j).P (Frozen.ofStage c.cap pd j) := by
  rfl

/-- `growthList` written out box by box with the stage `j` names `specPhiPrev`, ...,
`specVthOld`. -/
theorem growthList_literal (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) :
    growthList c pd j =
      [specPhiPrev c pd j, specPhiTop c pd j, specVthTop c pd j, specOmPrev c pd j,
        specChi c pd j, specRhoDrift c pd j, specAPrev c pd j, specSlopeRatio c pd j,
          specPsi c pd j] ++
      ((List.range (j - 1)).map (specOmOld c pd j) ++ (List.range (j - 1)).map (specAOld c pd j) ++
        (List.range j).map (specVthOld c pd j)) := by rfl

/-- The compact set `confining` at stage `j` of the protocol. -/
@[expose]
def growthC (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) : Set (StageState (j + 1)) :=
  confining c.box (Readout.stageSetup pd j).P (Frozen.ofStage c.cap pd j)

/-- The bound `taMaxCoef Λ / Γ` on the length of the growth phase of stage `j`. -/
@[expose] def taMaxG (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) : ℝ :=
  c.cap.taMaxCoef * (Readout.inputs pd j).Lam / (Readout.inputs pd j).Gam

/-- The growth boxes of stage `j` are `Boxes.ofList` of `growthList` with the set `growthC`. -/
theorem growthBoxes_ofStage (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) :
    growthBoxes c.box (Readout.stageSetup pd j).P (Frozen.ofStage c.cap pd j) =
      Boxes.ofList (growthList c pd j) (growthC c pd j) := by rfl

/-- `adjT M p` in coordinates. -/
private theorem adjT_apply (M : Mat2) (p : R2) :
    adjT M p = (Mat2.entry M 1 1 * p 0 - Mat2.entry M 1 0 * p 1) • e 0 +
      (Mat2.entry M 0 0 * p 1 - Mat2.entry M 0 1 * p 0) • e 1 := by
  unfold adjT
  obtain ⟨ h0, h1 ⟩ := Mat2.ofEntries_apply (Mat2.entry M 1 1) (-(Mat2.entry M 1 0))
      (-(Mat2.entry M 0 1))
    (Mat2.entry M 0 0) p
  apply Mat2.ext_coord
  · rw [h0]; simp [e]; ring
  · rw [h1]; simp [e]; ring

/-- Each entry of the flow map of layer `i` is continuous in the stage state. -/
private theorem continuous_entry_layer {n : ℕ} (i : Fin n) (a b : Fin 2) :
    Continuous (fun x : StageState n ↦ Mat2.entry (x.M i) a b) :=
  (Mat2.contDiff_entry a b).continuous.comp (StageState.continuous_M i)

/-- The vector `adjT (M i) (p i)` is continuous in the stage state. -/
private theorem continuous_adjT_layer {n : ℕ} (P : Planting n) (i : Fin n) :
    Continuous (fun x : StageState n ↦ adjT (x.M i) (P.p i)) := by
  have h : (fun x : StageState n ↦ adjT (x.M i) (P.p i)) = fun x ↦
      (Mat2.entry (x.M i) 1 1 * (P.p i) 0 - Mat2.entry (x.M i) 1 0 * (P.p i) 1) • e 0 +
        (Mat2.entry (x.M i) 0 0 * (P.p i) 1 - Mat2.entry (x.M i) 0 1 * (P.p i) 0) • e 1 :=
    funext fun x ↦ adjT_apply _ _
  rw [h]
  exact ((((continuous_entry_layer i 1 1).mul continuous_const).sub
    ((continuous_entry_layer i 1 0).mul continuous_const)).smul continuous_const).add
    ((((continuous_entry_layer i 0 0).mul continuous_const).sub
    ((continuous_entry_layer i 0 1).mul continuous_const)).smul continuous_const)

/-- The set `confining` is closed. -/
private theorem isClosed_confining (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n) :
    IsClosed (confining c P F) := by
  have hrepr : confining c P F =
      {x | |x.psi| ≤ c.psiCap} ∩ ⋂ i : Fin (n + 1),
        ({x | Mat2.det (x.M i) = 1} ∩ {x | ‖x.M i‖ ≤ F.normCap i} ∩
          {x | c.lenLoC ≤ ‖adjT (x.M i) (P.p i)‖} ∩ {x | ‖adjT (x.M i) (P.p i)‖ ≤ c.lenHiC} ∩
          {x | (1 / 8 : ℝ) ≤ (adjT (x.M i) (P.p i)) 1 ∧
            (n ≤ i.val + 1 → c.z2C ≤ (adjT (x.M i) (P.p i)) 1)} ∩
          {x | |x.Theta i| ≤ F.ThetaCap i} ∩ {x | |x.Omega i| ≤ F.OmegaCap i}) := by
    ext x
    simp only [confining, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨ h0, h ⟩
      exact ⟨h0, fun i ↦ ⟨⟨⟨⟨⟨⟨(h i).1, (h i).2.1⟩, (h i).2.2.1⟩, (h i).2.2.2.1⟩, (h i).2.2.2.2.1⟩,
        (h i).2.2.2.2.2.1⟩, (h i).2.2.2.2.2.2⟩⟩
    · rintro ⟨ h0, h ⟩
      exact ⟨h0, fun i ↦ ⟨(h i).1.1.1.1.1.1, (h i).1.1.1.1.1.2, (h i).1.1.1.1.2, (h i).1.1.1.2,
        (h i).1.1.2, (h i).1.2, (h i).2⟩⟩
  rw [hrepr]
  have hco : ∀ i : Fin (n + 1), Continuous (fun x : StageState (n + 1) ↦
      (adjT (x.M i) (P.p i)) 1) :=
    fun i ↦ (PiLp.continuous_apply 2 _ 1).comp (continuous_adjT_layer P i)
  have hchart : ∀ i : Fin (n + 1), IsClosed {x : StageState (n + 1) |
      (1 / 8 : ℝ) ≤ (adjT (x.M i) (P.p i)) 1 ∧
      (n ≤ i.val + 1 → c.z2C ≤ (adjT (x.M i) (P.p i)) 1)} := by
    intro i
    by_cases hi : n ≤ i.val + 1
    · simp only [hi, forall_true_left]
      exact (isClosed_le continuous_const (hco i)).inter (isClosed_le continuous_const (hco i))
    · simp only [hi, IsEmpty.forall_iff, and_true]
      exact isClosed_le continuous_const (hco i)
  refine (isClosed_le (continuous_abs.comp StageState.continuous_psi) continuous_const).inter
    (isClosed_iInter fun i ↦ ?_)
  refine ((((((isClosed_eq (Mat2.continuous_det.comp (StageState.continuous_M i))
      continuous_const).inter
    (isClosed_le (StageState.continuous_M i).norm continuous_const)).inter
    (isClosed_le continuous_const (continuous_adjT_layer P i).norm)).inter
    (isClosed_le (continuous_adjT_layer P i).norm continuous_const)).inter
    (hchart i)).inter
    (isClosed_le (continuous_abs.comp (StageState.continuous_Theta i)) continuous_const)).inter
    (isClosed_le (continuous_abs.comp (StageState.continuous_Omega i)) continuous_const)

/-- The set `confining` is compact (closed and bounded). -/
private theorem isCompact_confining (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n) :
    IsCompact (confining c P F) := by
  set K : Set (StageState (n + 1)) := Icc (-c.psiCap) c.psiCap ×ˢ Set.pi univ (fun i : Fin (n + 1) ↦
    Metric.closedBall (0 : Mat2) (F.normCap i) ×ˢ
      (Icc (-(F.ThetaCap i)) (F.ThetaCap i) ×ˢ Icc (-(F.OmegaCap i)) (F.OmegaCap i))) with hK
  have hKc : IsCompact K := by
    rw [hK]
    exact isCompact_Icc.prod (isCompact_univ_pi fun i ↦
      (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc))
  refine hKc.of_isClosed_subset (isClosed_confining c P F) ?_
  intro x hx
  obtain ⟨ hpsi, h ⟩ := hx
  refine ⟨abs_le.1 hpsi, fun i _ ↦ ⟨?_, abs_le.1 (h i).2.2.2.2.2.1, abs_le.1 (h i).2.2.2.2.2.2⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (h i).2.1

/-- On `confining` each covector `ζ_i` equals `adjT (M i) (p i)`, since the flow maps have
determinant one. -/
theorem zeta_eq_adjT_of_mem_confining {c : Consts} {n : ℕ} {P : Planting (n + 1)} {F : Frozen n}
    {x : StageState (n + 1)} (hx : x ∈ confining c P F) (i : Fin (n + 1)) :
    Readings.zeta P x i = adjT (x.M i) (P.p i) := by
  unfold Readings.zeta
  rw [cotrans_eq_adjT (hx.2 i).1]

/-- `confining` lies in the open set `Uopen th P` when `detLo < 1` and the length and vertical
thresholds of `th` are below `lenLoC` and `z2C`. -/
private theorem confining_subset_Uopen (c : Consts) {n : ℕ} (th : StageField.Thresholds)
    (P : Planting (n + 1))
    (F : Frozen n) (hdet : th.detLo < 1) (hlen : th.lenLo < c.lenLoC) (hz2 : th.z2Lo < c.z2C) :
    confining c P F ⊆ StageField.Uopen th P := by
  intro x hx i
  have hz' := zeta_eq_adjT_of_mem_confining hx i
  obtain ⟨ -, h ⟩ := hx
  obtain ⟨ hd, -, hlo, -, hz, -, - ⟩ := h i
  refine ⟨by rw [hd]; exact hdet, ?_, fun hi ↦ ?_⟩
  · rw [hz']; exact hlen.trans_le hlo
  · rw [hz']; exact hz2.trans_le (hz.2 (by omega))

/-- The growth boxes are well formed on `Uopen` once their bands are strictly nested, their
observables continuous on `Uopen`, and `confining` inside `Uopen`. -/
private theorem growthBoxes_wellFormed (c : Consts) {n : ℕ} (th : StageField.Thresholds)
    (P : Planting (n + 1))
    (F : Frozen n) (hstrict : ∀ b ∈ specs c P F, b.lo < b.lo' ∧ b.hi' < b.hi)
    (hcont : ∀ b ∈ specs c P F, ContinuousOn b.f (StageField.Uopen th P))
    (hdet : th.detLo < 1) (hlen : th.lenLo < c.lenLoC) (hz2 : th.z2Lo < c.z2C) :
    (growthBoxes c P F).WellFormed (StageField.Uopen th P) :=
  Boxes.ofList_wellFormed _ _ hcont (fun b hb ↦ (hstrict b hb).1) (fun b hb ↦ (hstrict b hb).2)
    (isCompact_confining c P F) (confining_subset_Uopen c th P F hdet hlen hz2)

/-- Membership in `specs`: one of the nine named boxes, a relative tilt box of a lower layer, or a
vorticity or gradient ratio box of an older layer. -/
theorem mem_specs {c : Consts} {n : ℕ} {P : Planting (n + 1)} {F : Frozen n} {b : BoxSpec n} :
    b ∈ specs c P F ↔
      (b = boxPhiPrev c P F ∨ b = boxPhiTop c P F ∨ b = boxVarthetaTop c P F ∨
        b = boxOmegaPrev c F ∨
        b = boxZetaLenTop c P ∨ b = boxRhoDriftPrev c P F ∨ b = boxAratioPrev c P F ∨
        b = boxSlopeRatio c F ∨
        b = boxPsi c F) ∨
      ((∃ i ∈ lowerLayers n, b = boxVarthetaAll c P F i) ∨
        (∃ i ∈ oldLayers n, b = boxOmegaOld c F i ∨ b = boxAratioOld c P F i)) := by
  unfold specs lowerLayers oldLayers
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map]
  constructor
  · rintro (h | ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨_, ⟨i, hi, rfl⟩, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨_, ⟨i, hi, rfl⟩, Or.inr rfl⟩)
    · exact Or.inr (Or.inl ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
  · rintro (h | (⟨_, ⟨i, hi, rfl⟩, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl | rfl⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨i, hi, rfl⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨i, hi, rfl⟩))

/-- A layer is among `oldLayers n` exactly when `i + 2 ≤ n`. -/
theorem mem_oldLayers {n : ℕ} {i : Fin (n + 1)} : i ∈ oldLayers n ↔ i.val + 2 ≤ n := by
  unfold oldLayers
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [List.mem_range] at ha
    rw [layerIdx_val (by omega)]
    omega
  · intro h
    refine ⟨i.val, List.mem_range.2 (by omega), Fin.ext ?_⟩
    exact layerIdx_val (by omega)

/-- A layer is among `lowerLayers n` exactly when `i + 1 ≤ n`. -/
theorem mem_lowerLayers {n : ℕ} {i : Fin (n + 1)} : i ∈ lowerLayers n ↔ i.val + 1 ≤ n := by
  unfold lowerLayers
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [List.mem_range] at ha
    rw [layerIdx_val (by omega)]
    omega
  · intro h
    refine ⟨i.val, List.mem_range.2 (by omega), Fin.ext ?_⟩
    exact layerIdx_val (by omega)

/-- Strict constants and positive frozen scales make every growth box strictly nested, for
`n ≥ 1`. -/
theorem specs_strict {c : Consts} {n : ℕ} (P : Planting (n + 1)) {F : Frozen n}
    (hc : c.Strict) (hF : F.Pos)
    (hn : 1 ≤ n) : ∀ b ∈ specs c P F, b.lo < b.lo' ∧ b.hi' < b.hi := by
  intro b hb
  have hϖ := hF.varpi_pos
  have hprev : (prevIdx n).val + 1 ≤ n := by change n - 1 + 1 ≤ n; omega
  rcases mem_specs.1 hb with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      (⟨i, -, rfl⟩ | ⟨i, hio, (rfl | rfl)⟩)
  · have h := mul_lt_mul_of_pos_right hc.phiPrev hϖ
    exact ⟨neg_lt_neg h, h⟩
  · have hs := hF.s_pos (Fin.last n)
    have h1 := mul_le_mul_of_nonneg_right hc.phiTop1 hϖ.le
    have h2 := mul_lt_mul_of_pos_right hc.phiTop2 hs
    have h : c.phiTopR1 * F.varpi + c.phiTopR2 * F.s (Fin.last n) <
        c.phiTopA1 * F.varpi + c.phiTopA2 * F.s (Fin.last n) := by linarith
    exact ⟨neg_lt_neg h, h⟩
  · have hs := hF.s_pos (Fin.last n)
    exact ⟨mul_lt_mul_of_pos_right hc.vthTopLo hs, mul_lt_mul_of_pos_right hc.vthTopHi hs⟩
  · have hσ := hF.sig_pos (prevIdx n) hprev
    exact ⟨neg_lt_neg (mul_lt_mul_of_pos_right hc.OmPrevLo hσ),
        mul_lt_mul_of_pos_right hc.OmPrevHi hσ⟩
  · exact ⟨hc.chiLo, hc.chiHi⟩
  · have hs := hF.s_pos (prevIdx n)
    exact ⟨mul_lt_mul_of_pos_right hc.rhoDriftLo hs, mul_lt_mul_of_pos_right hc.rhoDriftHi hs⟩
  · have h := hc.aPrev
    simp only [boxAratioPrev]
    exact ⟨by linarith, by linarith⟩
  · exact ⟨hc.rLo, hc.rHi⟩
  · have hs : 0 < sOne F := hF.s_pos _
    have h := hc.psiTol
    simp only [boxPsi]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hs := hF.s_pos i
    exact ⟨mul_lt_mul_of_pos_right hc.vthOldLo hs, mul_lt_mul_of_pos_right hc.vthOldHi hs⟩
  · have hσ := hF.sig_pos i (by have := mem_oldLayers.1 hio; omega)
    exact ⟨mul_lt_mul_of_pos_right hc.OmOldLo hσ, mul_lt_mul_of_pos_right hc.OmOldHi hσ⟩
  · have h := hc.aOld
    simp only [boxAratioOld]
    exact ⟨by linarith, by linarith⟩

/-- The tilt of a layer is continuous on `Uopen` for nonnegative thresholds. -/
private theorem continuousOn_tiltChart {m : ℕ} (P : Planting m) {th : StageField.Thresholds}
    (hth : th.Nonneg)
    (i : Fin m) : ContinuousOn (fun x ↦ tiltChart P x i) (StageField.Uopen th P) :=
  BoxesWF.continuousOn_Uopen_arcsinTilt hth P i

/-- The relative tilt of a layer is continuous on `Uopen` for nonnegative thresholds. -/
theorem continuousOn_relTilt {m : ℕ} (P : Planting m) {th : StageField.Thresholds} (hth : th.Nonneg)
    (i : Fin m) : ContinuousOn (fun x ↦ relTilt P x i) (StageField.Uopen th P) := by
  unfold relTilt
  by_cases h : i.val = 0
  · simp only [dite_eq_left h]
    exact (continuousOn_tiltChart P hth i).add StageState.continuous_psi.continuousOn
  · simp only [dite_eq_right h]
    exact (continuousOn_tiltChart P hth i).sub (continuousOn_tiltChart P hth _)

/-- The gradient ratio of a layer is continuous on `Uopen` for nonnegative thresholds. -/
private theorem continuousOn_ampRatio {m : ℕ} (P : Planting m) (sig : Fin m → ℝ)
    {th : StageField.Thresholds}
    (hth : th.Nonneg) (i : Fin m) :
      ContinuousOn (fun x ↦ ampRatio P sig x i) (StageField.Uopen th P) :=
  (BoxesWF.continuousOn_Uopen_Aamp hth P i).div_const _

/-- Every observable of the growth list is continuous on `Uopen`, given positive frozen scales and
nonnegative thresholds. -/
private theorem specs_continuousOn (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n)
    (hF : F.Pos) {th : StageField.Thresholds} (hth : th.Nonneg) :
    ∀ b ∈ specs c P F, ContinuousOn b.f (StageField.Uopen th P) := by
  intro b hb
  rcases mem_specs.1 hb with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      (⟨i, -, rfl⟩ | ⟨i, -, (rfl | rfl)⟩)
  · exact continuousOn_tiltChart P hth _
  · exact continuousOn_tiltChart P hth _
  · exact continuousOn_relTilt P hth _
  · exact (StageState.continuous_Omega _).continuousOn
  · exact BoxesWF.continuousOn_Uopen_zetaNorm hth P _
  · exact (BoxesWF.continuousOn_Uopen_rho hth P _).sub continuousOn_const
  · exact continuousOn_ampRatio P F.sig hth _
  · exact (SlopeRatio.continuous_slopeRatio (ne_of_gt hF.ustar0_pos) hF.seedAmp_pos _).continuousOn
  · exact StageState.continuous_psi.continuousOn
  · exact continuousOn_relTilt P hth _
  · exact (StageState.continuous_Omega _).continuousOn
  · exact continuousOn_ampRatio P F.sig hth _

/-- The growth boxes are well formed on `Uopen` for `n ≥ 1`, strict constants, positive frozen
scales, nonnegative thresholds and `confining` inside `Uopen`. -/
theorem growthBoxes_wellFormed_of (c : Consts) {n : ℕ} (th : StageField.Thresholds)
    (P : Planting (n + 1))
    (F : Frozen n) (hn : 1 ≤ n) (hc : c.Strict) (hF : F.Pos) (hth : th.Nonneg)
    (hdet : th.detLo < 1) (hlen : th.lenLo < c.lenLoC) (hz2 : th.z2Lo < c.z2C) :
    (growthBoxes c P F).WellFormed (StageField.Uopen th P) :=
  growthBoxes_wellFormed c th P F (specs_strict P hc hF hn)
    (specs_continuousOn c P F hF hth) hdet hlen hz2

/-- The assumed bands of the growth boxes written out box by box. -/
theorem inAssumed_iff (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n)
    (x : StageState (n + 1)) :
    (growthBoxes c P F).InAssumed x ↔
      (-(c.phiPrevA * F.varpi) ≤ tiltChart P x (prevIdx n) ∧ tiltChart P x (prevIdx n) ≤
        c.phiPrevA * F.varpi) ∧
      (-(c.phiTopA1 * F.varpi + c.phiTopA2 * F.s (Fin.last n)) ≤ tiltChart P x (Fin.last n) ∧
        tiltChart P x (Fin.last n) ≤ c.phiTopA1 * F.varpi + c.phiTopA2 * F.s (Fin.last n)) ∧
      (c.vthTopLoA * F.s (Fin.last n) ≤ relTilt P x (Fin.last n) ∧
        relTilt P x (Fin.last n) ≤ c.vthTopHiA * F.s (Fin.last n)) ∧
      (-(c.OmPrevLoA * F.sig (prevIdx n)) ≤ x.Omega (prevIdx n) ∧
        x.Omega (prevIdx n) ≤ c.OmPrevHiA * F.sig (prevIdx n)) ∧
      (c.chiLoA ≤ ‖Readings.zeta P x (Fin.last n)‖ ∧ ‖Readings.zeta P x (Fin.last n)‖ ≤ c.chiHiA) ∧
      (c.rhoDriftLoA * F.s (prevIdx n) ≤ Readings.rho P x (prevIdx n) - F.rho0 ∧
        Readings.rho P x (prevIdx n) - F.rho0 ≤ c.rhoDriftHiA * F.s (prevIdx n)) ∧
      (1 - c.aPrevA ≤ ampRatio P F.sig x (prevIdx n) ∧
        ampRatio P F.sig x (prevIdx n) ≤ 1 + c.aPrevA) ∧
      (1 - c.slopeMu ≤ SlopeRatio.slopeRatio F.ustar0 F.seedAmp (Fin.last n) x ∧
        SlopeRatio.slopeRatio F.ustar0 F.seedAmp (Fin.last n) x ≤ 1 + c.slopeMu) ∧
      ((1 - c.psiTolA) * sOne F ≤ x.psi ∧ x.psi ≤ (1 + c.psiTolA) * sOne F) ∧
      (∀ i : Fin (n + 1), i.val + 2 ≤ n →
        (c.OmOldLoA * F.sig i ≤ x.Omega i ∧ x.Omega i ≤ c.OmOldHiA * F.sig i) ∧
        (1 - c.aOldA ≤ ampRatio P F.sig x i ∧ ampRatio P F.sig x i ≤ 1 + c.aOldA)) ∧
      (∀ i : Fin (n + 1), i.val + 1 ≤ n →
        c.vthOldLoA * F.s i ≤ relTilt P x i ∧ relTilt P x i ≤ c.vthOldHiA * F.s i) := by
  unfold growthBoxes
  rw [Boxes.ofList_inAssumed]
  constructor
  · intro h
    have h' : ∀ b, b ∈ specs c P F → b.lo ≤ b.f x ∧ b.f x ≤ b.hi := h
    refine ⟨h' _ (mem_specs.2 (Or.inl (Or.inl rfl))),
      h' _ (mem_specs.2 (Or.inl (Or.inr (Or.inl rfl)))),
      h' _ (mem_specs.2 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))),
      h' _ (mem_specs.2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
      h' _ (mem_specs.2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))),
      h' _ (mem_specs.2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))),
      h' _
        (mem_specs.2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))),
      h' _
        (mem_specs.2
          (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))),
      h' _
        (mem_specs.2
          (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))),
      fun i hi ↦ ⟨h' _ (mem_specs.2 (Or.inr (Or.inr ⟨i, mem_oldLayers.2 hi, Or.inl rfl⟩))),
        h' _ (mem_specs.2 (Or.inr (Or.inr ⟨i, mem_oldLayers.2 hi, Or.inr rfl⟩)))⟩,
      fun i hi ↦ h' _ (mem_specs.2 (Or.inr (Or.inl ⟨i, mem_lowerLayers.2 hi, rfl⟩)))⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hold, hlow⟩ b hb
    rcases mem_specs.1 hb with
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl | rfl⟩)
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact hlow i (mem_lowerLayers.1 hi)
    · exact (hold i (mem_oldLayers.1 hi)).1
    · exact (hold i (mem_oldLayers.1 hi)).2

/-- The recovered bands of the growth boxes written out box by box, together with membership in
`confining`. -/
theorem inRecovered_iff (c : Consts) {n : ℕ} (P : Planting (n + 1)) (F : Frozen n)
    (x : StageState (n + 1)) :
    (growthBoxes c P F).InRecovered x ↔
      x ∈ confining c P F ∧ (
      (-(c.phiPrevR * F.varpi) ≤ tiltChart P x (prevIdx n) ∧ tiltChart P x (prevIdx n) ≤
        c.phiPrevR * F.varpi) ∧
      (-(c.phiTopR1 * F.varpi + c.phiTopR2 * F.s (Fin.last n)) ≤ tiltChart P x (Fin.last n) ∧
        tiltChart P x (Fin.last n) ≤ c.phiTopR1 * F.varpi + c.phiTopR2 * F.s (Fin.last n)) ∧
      (c.vthTopLoR * F.s (Fin.last n) ≤ relTilt P x (Fin.last n) ∧
        relTilt P x (Fin.last n) ≤ c.vthTopHiR * F.s (Fin.last n)) ∧
      (-(c.OmPrevLoR * F.sig (prevIdx n)) ≤ x.Omega (prevIdx n) ∧
        x.Omega (prevIdx n) ≤ c.OmPrevHiR * F.sig (prevIdx n)) ∧
      (c.chiLoR ≤ ‖Readings.zeta P x (Fin.last n)‖ ∧ ‖Readings.zeta P x (Fin.last n)‖ ≤ c.chiHiR) ∧
      (c.rhoDriftLoR * F.s (prevIdx n) ≤ Readings.rho P x (prevIdx n) - F.rho0 ∧
        Readings.rho P x (prevIdx n) - F.rho0 ≤ c.rhoDriftHiR * F.s (prevIdx n)) ∧
      (1 - c.aPrevR ≤ ampRatio P F.sig x (prevIdx n) ∧
        ampRatio P F.sig x (prevIdx n) ≤ 1 + c.aPrevR) ∧
      (c.rLoR ≤ SlopeRatio.slopeRatio F.ustar0 F.seedAmp (Fin.last n) x ∧
        SlopeRatio.slopeRatio F.ustar0 F.seedAmp (Fin.last n) x ≤ c.rHiR) ∧
      ((1 - c.psiTolR) * sOne F ≤ x.psi ∧ x.psi ≤ (1 + c.psiTolR) * sOne F) ∧
      (∀ i : Fin (n + 1), i.val + 2 ≤ n →
        (c.OmOldLoR * F.sig i ≤ x.Omega i ∧ x.Omega i ≤ c.OmOldHiR * F.sig i) ∧
        (1 - c.aOldR ≤ ampRatio P F.sig x i ∧ ampRatio P F.sig x i ≤ 1 + c.aOldR)) ∧
      (∀ i : Fin (n + 1), i.val + 1 ≤ n →
        c.vthOldLoR * F.s i ≤ relTilt P x i ∧ relTilt P x i ≤ c.vthOldHiR * F.s i)) := by
  unfold growthBoxes
  rw [Boxes.ofList_inRecovered]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have h' : ∀ b, b ∈ specs c P F → b.lo' ≤ b.f x ∧ b.f x ≤ b.hi' := h
    refine ⟨h' _ (mem_specs.2 (Or.inl (Or.inl rfl))),
      h' _ (mem_specs.2 (Or.inl (Or.inr (Or.inl rfl)))),
      h' _ (mem_specs.2 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))),
      h' _ (mem_specs.2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
      h' _ (mem_specs.2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))),
      h' _ (mem_specs.2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))),
      h' _
        (mem_specs.2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))),
      h' _
        (mem_specs.2
          (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))),
      h' _
        (mem_specs.2
          (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))),
      fun i hi ↦ ⟨h' _ (mem_specs.2 (Or.inr (Or.inr ⟨i, mem_oldLayers.2 hi, Or.inl rfl⟩))),
        h' _ (mem_specs.2 (Or.inr (Or.inr ⟨i, mem_oldLayers.2 hi, Or.inr rfl⟩)))⟩,
      fun i hi ↦ h' _ (mem_specs.2 (Or.inr (Or.inl ⟨i, mem_lowerLayers.2 hi, rfl⟩)))⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hold, hlow⟩ b hb
    rcases mem_specs.1 hb with
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl | rfl⟩)
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact hlow i (mem_lowerLayers.1 hi)
    · exact (hold i (mem_oldLayers.1 hi)).1
    · exact (hold i (mem_oldLayers.1 hi)).2

end BoxesGrowth
end StageAux
end Skeleton
end AffineCore
