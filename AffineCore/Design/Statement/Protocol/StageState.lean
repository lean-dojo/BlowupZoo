/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.Mat2
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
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
# The state of a stage

On the affine core a stage with `m` layers has finitely many real unknowns: the stirring angle `ψ`
of the base and, for each layer, a flow map `M_i` with a temperature amplitude `Θ_i` and a vorticity
amplitude `Ω_i` (`Layer`, `StageState`). We give their accessors, the planting of a new layer on top
(`StageState.plant`) and its removal (`StageState.restrict`), and the continuity and derivatives of
each component.
-/

public section

noncomputable section

open Set Filter Topology


namespace AffineCore

/-- The state of one layer on the core: its flow map `M`, its temperature amplitude `Θ` and its
vorticity amplitude `Ω`. -/
abbrev Layer := Mat2 × ℝ × ℝ

/-- The state of a stage with `m` layers: the stirring angle `ψ` of the base and the state of each
layer. -/
abbrev StageState (m : ℕ) := ℝ × (Fin m → Layer)

namespace Layer

/-- The flow map `M` of a layer. -/
@[expose] def M (ℓ : Layer) : Mat2 := ℓ.1

/-- The temperature amplitude `Θ` of a layer. -/
@[expose] def Theta (ℓ : Layer) : ℝ := ℓ.2.1

/-- The vorticity amplitude `Ω` of a layer. -/
@[expose] def Omega (ℓ : Layer) : ℝ := ℓ.2.2

/-- The layer with flow map `M` and amplitudes `Θ` and `Ω`. -/
@[expose] def mk (M : Mat2) (Θ Ω : ℝ) : Layer := (M, Θ, Ω)

/-- The flow map of `mk M Θ Ω` is `M`. -/
@[simp] theorem M_mk (M : Mat2) (Θ Ω : ℝ) : (mk M Θ Ω).M = M := by rfl
/-- The temperature amplitude of `mk M Θ Ω` is `Θ`. -/
@[simp] theorem Theta_mk (M : Mat2) (Θ Ω : ℝ) : (mk M Θ Ω).Theta = Θ := by rfl
/-- The vorticity amplitude of `mk M Θ Ω` is `Ω`. -/
@[simp] theorem Omega_mk (M : Mat2) (Θ Ω : ℝ) : (mk M Θ Ω).Omega = Ω := by rfl

/-- The flow map is a continuous function of the layer state. -/
theorem continuous_M : Continuous (M : Layer → Mat2) := continuous_fst
/-- The temperature amplitude is a continuous function of the layer state. -/
theorem continuous_Theta : Continuous (Theta : Layer → ℝ) := continuous_fst.comp continuous_snd
/-- The vorticity amplitude is a continuous function of the layer state. -/
theorem continuous_Omega : Continuous (Omega : Layer → ℝ) := continuous_snd.comp continuous_snd

end Layer

namespace StageState

/-- The stirring angle `ψ` of the base. -/
@[expose] def psi {m : ℕ} (x : StageState m) : ℝ := x.1

/-- The state of layer `i`. -/
@[expose] def layer {m : ℕ} (x : StageState m) (i : Fin m) : Layer := x.2 i

/-- The flow map `M_i` of layer `i`. -/
@[expose] def M {m : ℕ} (x : StageState m) (i : Fin m) : Mat2 := (x.2 i).M

/-- The temperature amplitude `Θ_i` of layer `i`. -/
@[expose] def Theta {m : ℕ} (x : StageState m) (i : Fin m) : ℝ := (x.2 i).Theta

/-- The vorticity amplitude `Ω_i` of layer `i`. -/
@[expose] def Omega {m : ℕ} (x : StageState m) (i : Fin m) : ℝ := (x.2 i).Omega

/-- The stirring angle is a continuous function of the stage state. -/
theorem continuous_psi {m : ℕ} : Continuous (psi : StageState m → ℝ) := continuous_fst
/-- The state of layer `i` is a continuous function of the stage state. -/
private theorem continuous_layer {m : ℕ} (i : Fin m) :
    Continuous (fun x : StageState m ↦ x.layer i) :=
  (continuous_apply i).comp continuous_snd
/-- The flow map of layer `i` is a continuous function of the stage state. -/
theorem continuous_M {m : ℕ} (i : Fin m) : Continuous (fun x : StageState m ↦ x.M i) :=
  Layer.continuous_M.comp (continuous_layer i)
/-- The temperature amplitude of layer `i` is a continuous function of the stage state. -/
theorem continuous_Theta {m : ℕ} (i : Fin m) : Continuous (fun x : StageState m ↦ x.Theta i) :=
  Layer.continuous_Theta.comp (continuous_layer i)
/-- The vorticity amplitude of layer `i` is a continuous function of the stage state. -/
theorem continuous_Omega {m : ℕ} (i : Fin m) : Continuous (fun x : StageState m ↦ x.Omega i) :=
  Layer.continuous_Omega.comp (continuous_layer i)

/-- Plants the layer `ℓ` on top: the result has `m + 1` layers, the same angle and older layers,
and `ℓ` as its newest layer. -/
@[expose] def plant {m : ℕ} (x : StageState m) (ℓ : Layer) : StageState (m + 1) :=
  (x.1, Fin.snoc x.2 ℓ)

/-- Keeps the angle and the first `n` layers of a stage state with `m ≥ n` layers. -/
@[expose] def restrict {m : ℕ} (n : ℕ) (h : n ≤ m) (x : StageState m) : StageState n :=
  (x.1, fun i ↦ x.2 (Fin.castLE h i))

/-- Planting a layer leaves the angle unchanged. -/
@[simp] theorem psi_plant {m : ℕ} (x : StageState m) (ℓ : Layer) : (x.plant ℓ).psi = x.psi := by rfl

/-- Planting a layer leaves the older layers unchanged. -/
theorem layer_plant_castSucc {m : ℕ} (x : StageState m) (ℓ : Layer) (i : Fin m) :
    (x.plant ℓ).layer i.castSucc = x.layer i := by
  simp [plant, layer, Fin.snoc_castSucc]

/-- The newest layer of `x.plant ℓ` is `ℓ`. -/
theorem layer_plant_last {m : ℕ} (x : StageState m) (ℓ : Layer) :
    (x.plant ℓ).layer (Fin.last m) = ℓ := by
  simp [plant, layer, Fin.snoc_last]

/-- Restriction leaves the angle unchanged. -/
@[simp] theorem psi_restrict {m : ℕ} (n : ℕ) (h : n ≤ m) (x : StageState m) :
    (restrict n h x).psi = x.psi := by rfl

/-- Forgetting the newest layer undoes planting it. -/
theorem restrict_plant {m : ℕ} (x : StageState m) (ℓ : Layer) :
    restrict m (Nat.le_succ m) (x.plant ℓ) = x := by
  refine Prod.ext rfl ?_
  funext i
  simp only [restrict, plant]
  have : Fin.castLE (Nat.le_succ m) i = i.castSucc := rfl
  rw [this, Fin.snoc_castSucc]

/-- If a curve of stage states has derivative `x'` at `t`, its angle has derivative `x'.psi`
there. -/
theorem hasDerivAt_psi {m : ℕ} {x : ℝ → StageState m} {x' : StageState m} {t : ℝ}
    (h : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ (x s).psi) x'.psi t := h.fst

/-- If a curve of stage states has derivative `x'` at `t`, the state of layer `i` has derivative
`x'.layer i` there. -/
private theorem hasDerivAt_layer {m : ℕ} {x : ℝ → StageState m} {x' : StageState m} {t : ℝ}
    (h : HasDerivAt x x' t)
    (i : Fin m) : HasDerivAt (fun s ↦ (x s).layer i) (x'.layer i) t := by
  have h2 : HasDerivAt (fun s ↦ (x s).2) x'.2 t := h.snd
  exact (hasDerivAt_pi.1 h2) i

/-- If a curve of stage states has derivative `x'` at `t`, the flow map of layer `i` has
derivative `x'.M i` there. -/
theorem hasDerivAt_M {m : ℕ} {x : ℝ → StageState m} {x' : StageState m} {t : ℝ}
    (h : HasDerivAt x x' t)
    (i : Fin m) : HasDerivAt (fun s ↦ (x s).M i) (x'.M i) t := (hasDerivAt_layer h i).fst

/-- If a curve of stage states has derivative `x'` at `t`, the temperature amplitude of layer `i`
has derivative `x'.Theta i` there. -/
theorem hasDerivAt_Theta {m : ℕ} {x : ℝ → StageState m} {x' : StageState m} {t : ℝ}
    (h : HasDerivAt x x' t)
    (i : Fin m) : HasDerivAt (fun s ↦ (x s).Theta i) (x'.Theta i) t :=
      (hasDerivAt_layer h i).snd.fst

/-- If a curve of stage states has derivative `x'` at `t`, the vorticity amplitude of layer `i`
has derivative `x'.Omega i` there. -/
theorem hasDerivAt_Omega {m : ℕ} {x : ℝ → StageState m} {x' : StageState m} {t : ℝ}
    (h : HasDerivAt x x' t)
    (i : Fin m) : HasDerivAt (fun s ↦ (x s).Omega i) (x'.Omega i) t :=
      (hasDerivAt_layer h i).snd.snd

/-- The stage state with angle `ψ` and layers `L`. -/
@[expose] def mk {m : ℕ} (ψ : ℝ) (L : Fin m → Layer) : StageState m := (ψ, L)

end StageState

example (m : ℕ) : CompleteSpace (StageState m) := inferInstance
example (m : ℕ) : FiniteDimensional ℝ (StageState m) := inferInstance

end AffineCore
