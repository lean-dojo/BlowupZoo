/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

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
import Mathlib.RingTheory.WittVector.IsPoly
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
# The skeleton readout of a curve of stage states

`Protocol.readoutOfCurve` turns any curve `x` of stage states with `m` layers into a
`SkeletonReadout`, with the times, kicks and gradient scales taken from a `CurveFrame`. Layers are
renumbered from `1`, since the number `0` stands for the base, and the number `0` and the numbers
beyond the last layer read the identity flow map with zero amplitudes. Part (d) of Lemma 4.13
(`OldStrainDriftAlongStatement`) reads an arbitrary solution of the stage field as a skeleton in
this way. The lemmas `readoutOfCurve_Theta` to `readoutOfCurve_phi` identify the entries at
number `i + 1` with the components of layer `i`, and `Protocol.frameOf` is the frame of the
protocol itself.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Protocol

/-- The data of a skeleton readout that do not come from the curve: the gradient scales, the stage
times, the kick strengths and the final time, indexed by stage number. -/
structure CurveFrame where
  /-- The gradient scale `σ_n` of each stage. -/
  sigma : ℕ → ℝ
  /-- The start time of each stage. -/
  tIn : ℕ → ℝ
  /-- The time `t_a` at which growth reaches its target. -/
  tA : ℕ → ℝ
  /-- The end `t_1` of the blend. -/
  tOne : ℕ → ℝ
  /-- The landing time `t_b`. -/
  tB : ℕ → ℝ
  /-- The kick strength of each stage. -/
  lam : ℕ → ℝ
  /-- The final time `T*`. -/
  Tstar : ℝ

/-- The layer numbered `j` of a stage state, that is layer `j - 1`, or the identity flow map with
zero amplitudes when `j = 0` or there is no such layer. -/
@[expose] def layerOfState {m : ℕ} (x : StageState m) (j : ℕ) : Layer :=
  if h : 0 < j ∧ j - 1 < m then x.layer ⟨j - 1, h.2⟩ else Layer.mk (ContinuousLinearMap.id ℝ R2) 0 0

/-- The planted unit vector of the layer numbered `j`, or `e₁` when `j = 0` or there is no such
layer. -/
def pOfPlanting {m : ℕ} (Pl : Planting m) (j : ℕ) : R2 :=
  if h : 0 < j ∧ j - 1 < m then Pl.p ⟨j - 1, h.2⟩ else e 1

/-- The skeleton readout of the curve `x`. The angle, flow maps, inverse flow maps `M⁻¹`, covectors
`M⁻ᵀ p`, tilts `arcsin (ê)₀` and amplitudes are read off `x` with layers numbered from `1`, the
rate of the angle is the given `psidot`, and the times, kicks and scales come from the frame. -/
@[expose] def readoutOfCurve (fr : CurveFrame) {m : ℕ} (Pl : Planting m) (x : ℝ → StageState m)
    (psidot : ℝ → ℝ := fun _ ↦ 0) : SkeletonReadout :=
  { psi := fun t ↦ (x t).psi
    psidot := psidot
    M := fun j t ↦ (layerOfState (x t) j).M
    Minv := fun j t ↦ Mat2.transpose (Mat2.cotrans (layerOfState (x t) j).M)
    zeta := fun j t ↦ Mat2.cotrans (layerOfState (x t) j).M (pOfPlanting Pl j)
    phi :=
      fun j t ↦
          Real.arcsin ((Mat2.unitVec (Mat2.cotrans (layerOfState (x t) j).M (pOfPlanting Pl j))) 0)
    Theta := fun j t ↦ (layerOfState (x t) j).Theta
    Omega := fun j t ↦ (layerOfState (x t) j).Omega
    p := pOfPlanting Pl
    lam := fr.lam
    tIn := fr.tIn
    tA := fr.tA
    tOne := fr.tOne
    tB := fr.tB
    Tstar := fr.Tstar
    sigma := fr.sigma }

/-- The layer numbered `i + 1` is layer `i`. -/
theorem layerOfState_eq {m : ℕ} (x : StageState m) (i : Fin m) :
    layerOfState x (i.val + 1) = x.layer i := by
  unfold layerOfState
  rw [dite_eq_left ⟨Nat.succ_pos _, by simp [i.isLt]⟩]
  congr 1

/-- The planted vector numbered `i + 1` is that of layer `i`. -/
theorem pOfPlanting_eq {m : ℕ} (Pl : Planting m) (i : Fin m) :
    pOfPlanting Pl (i.val + 1) = Pl.p i := by
  unfold pOfPlanting
  rw [dite_eq_left ⟨Nat.succ_pos _, by simp [i.isLt]⟩]
  congr 1

/-- The angle of the readout is the angle of the curve. -/
theorem readoutOfCurve_psi (fr : CurveFrame) {m : ℕ} (Pl : Planting m) (x : ℝ → StageState m)
    (u : ℝ → ℝ) (t : ℝ) :
    (readoutOfCurve fr Pl x u).psi t = (x t).psi := by rfl

/-- The temperature amplitude numbered `i + 1` in the readout is that of layer `i`. -/
theorem readoutOfCurve_Theta (fr : CurveFrame) {m : ℕ} (Pl : Planting m)
    (x : ℝ → StageState m) (u : ℝ → ℝ)
    (i : Fin m) (t : ℝ) : (readoutOfCurve fr Pl x u).Theta (i.val + 1) t = (x t).Theta i := by
  change (layerOfState (x t) (i.val + 1)).Theta = (x t).Theta i
  rw [layerOfState_eq]; rfl

/-- The vorticity amplitude numbered `i + 1` in the readout is that of layer `i`. -/
theorem readoutOfCurve_Omega (fr : CurveFrame) {m : ℕ} (Pl : Planting m)
    (x : ℝ → StageState m) (u : ℝ → ℝ)
    (i : Fin m) (t : ℝ) : (readoutOfCurve fr Pl x u).Omega (i.val + 1) t = (x t).Omega i := by
  change (layerOfState (x t) (i.val + 1)).Omega = (x t).Omega i
  rw [layerOfState_eq]; rfl

/-- The covector numbered `i + 1` in the readout is the covector `ζ_i` of layer `i`. -/
theorem readoutOfCurve_zeta (fr : CurveFrame) {m : ℕ} (Pl : Planting m)
    (x : ℝ → StageState m) (u : ℝ → ℝ)
    (i : Fin m) (t : ℝ) : (readoutOfCurve fr Pl x u).zeta (i.val + 1) t =
      Readings.zeta Pl (x t) i := by
  change Mat2.cotrans (layerOfState (x t) (i.val + 1)).M (pOfPlanting Pl (i.val + 1)) =
      Readings.zeta Pl (x t) i
  rw [layerOfState_eq, pOfPlanting_eq]; rfl

/-- The tilt numbered `i + 1` in the readout is `arcsin (ê_i)₀`. -/
theorem readoutOfCurve_phi (fr : CurveFrame) {m : ℕ} (Pl : Planting m)
    (x : ℝ → StageState m) (u : ℝ → ℝ)
    (i : Fin m) (t : ℝ) :
    (readoutOfCurve fr Pl x u).phi (i.val + 1) t = Real.arcsin ((Readings.ehat Pl (x t) i) 0) := by
  change Real.arcsin
      ((Mat2.unitVec (Mat2.cotrans (layerOfState (x t) (i.val + 1)).M
        (pOfPlanting Pl (i.val + 1)))) 0) = _
  rw [layerOfState_eq, pOfPlanting_eq]; rfl

/-- The frame of the protocol: entry `n + 1` holds the scales, times and kick of stage `n`, and
entry `0` holds the base scale `σ₀ = √A₀` with zero times and kick. -/
@[expose] def frameOf (P : DesignParams) (pd : ProtocolData) : CurveFrame :=
  { sigma := fun n ↦ if n = 0 then P.sigma0 else Readout.sigma pd (n - 1)
    tIn := fun n ↦ if n = 0 then 0 else Readout.tIn pd (n - 1)
    tA := fun n ↦ if n = 0 then 0 else Readout.tA pd (n - 1)
    tOne := fun n ↦ if n = 0 then 0 else Readout.tOne pd (n - 1)
    tB := fun n ↦ if n = 0 then 0 else Readout.tB pd (n - 1)
    lam := fun n ↦ if n = 0 then 0 else Readout.lam pd (n - 1)
    Tstar := Readout.Tstar pd }

end Protocol
end AffineCore
