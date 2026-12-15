/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.Boussinesq.VorticityStream.Model
public import PDE.FDeriv.PartialDeriv
public import PDE.FDeriv.PartialDeriv.Within
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Defs.Filter
import PDE.FDeriv.PartialDeriv.OpenSet

/-!
# The perturbation state

## Motivation

In which variables is the perturbation of the profile measured, and what do "the jets at the
origin" and "vanishing to order `n`" mean for functions on the half-plane? (question
`bb-assumed`)

## The idea

Chen and Hou estimate the perturbation of the profile in the variables
`W = (ω, η, ξ) = (ω, θ_x, θ_y)` of Part I (2.16), and split it as `W = W₁ + Ŵ₂` (Part I
(4.14) and (4.21)). The components of `W₁` and `Ŵ₂` need not satisfy `∂_y η = ∂_x ξ` (Part I,
Remark 4.2), so a state is a triple of independent functions on `ℝ^2`.

The fields of the paper live on the closed upper half-plane. Two conventions make the
definitions independent of the values of a field below the boundary. The derivatives of the
temperature in `PerturbationState.ofScalars` are taken within the closed upper half-plane, where
the fields of the paper are smooth; ordinary derivatives at boundary points would depend on the
values below the boundary. The values at the origin are limits from the open upper half-plane
(`originLimit`); the jets `xDerivAtOrigin f = ∂_x f(0)`, `mixedDerivAtOrigin f = ∂_x ∂_y f(0)` and
`xxDerivAtOrigin f = ∂_x² f(0)` are built from it. These are the normalization traces and the
second-order Taylor coefficients `ω_xy(0)`, `η_xy(0) = θ_xxy(0)` and `ξ_xx(0)` of Part I (2.9),
(4.11), (4.12) and (5.80).

## Main results

* `PerturbationState`: a triple `(ω, η, ξ)` of functions `ℝ^2 → ℝ`, with the pointwise vector
  space structure and the components `component 0 = ω`, `component 1 = η`, `component 2 = ξ`
  (definition; `PerturbationState.component`, `PerturbationState.equivComponents`).
* `PerturbationState.ofScalars`: the state `(ω, θ_x, θ_y)` of a vorticity and a temperature
  (definition); `PerturbationState.ofScalars_eta_eqOn`, `PerturbationState.ofScalars_xi_eqOn`: on
  the open upper half-plane its components are ordinary derivatives (all `ω`, `θ`).
* `originLimit`, `xDerivAtOrigin`, `mixedDerivAtOrigin`, `xxDerivAtOrigin`: the limit at the
  origin from the open upper half-plane and the three jets (definitions); `originLimit_congr`,
  `mixedDerivAtOrigin_congr`, `xxDerivAtOrigin_congr`: they depend only on the values on the open
  upper half-plane (all pairs of functions that agree there).
* `PerturbationState.originJet`: `D²G(0) = (∂_xy G₁(0), ∂_xy G₂(0), ∂_xx G₃(0))`, the jets that
  the corrections near the origin of Part I (4.11), (5.100) remove (definition).
* `VanishesToOrder`: `f = O(|x|ⁿ)` at the origin on the closed upper half-plane (definition).

## Relations

The module uses the derivatives `PDE.partialDerivWithin` and the half-plane `upperHalfPlane` of
PDEAtlas. Every other module of `Interfaces/` uses `PerturbationState`: the energies
(`Interfaces/Energy.lean`), the profile (`Interfaces/Profile.lean`), the linearized operator and
the finite-rank part (`Interfaces/FiniteRank.lean`) and the statements
(`Interfaces/Statements.lean`). When a function is `C²` up to the boundary, the jets are
derivatives within the closed half-plane (`Stability/NonlinearJets.lean`).

## What stays open

This module has definitions and the congruence lemmas above. The limits are defined for every
function; that they are limits in the usual sense is proved where a field is regular.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- A perturbation state `W = (ω, η, ξ)` of Part I (2.16): the vorticity component `ω` and the
two temperature-gradient components `η` (for `θ_x`) and `ξ` (for `θ_y`). -/
@[ext]
structure PerturbationState where
  /-- The vorticity component `ω`. -/
  omega : ℝ^2 → ℝ
  /-- The component `η`, the horizontal temperature derivative `θ_x` for a full perturbation. -/
  eta : ℝ^2 → ℝ
  /-- The component `ξ`, the vertical temperature derivative `θ_y` for a full perturbation. -/
  xi : ℝ^2 → ℝ

namespace PerturbationState

/-- The components `W₁ = ω`, `W₂ = η`, `W₃ = ξ`, indexed from zero. -/
def component (W : PerturbationState) : Fin 3 → ℝ^2 → ℝ :=
  ![W.omega, W.eta, W.xi]

/-- A perturbation state is the same as its triple of components. -/
def equivComponents : PerturbationState ≃ (Fin 3 → ℝ^2 → ℝ) where
  toFun W := W.component
  invFun f := ⟨f 0, f 1, f 2⟩
  left_inv W := rfl
  right_inv f := by
    funext i
    fin_cases i <;> rfl

/-- Perturbation states form an additive commutative group: the operations are those of the triples
of components, carried over by `equivComponents`. -/
instance : AddCommGroup PerturbationState :=
  equivComponents.addCommGroup

/-- Perturbation states form a real vector space: a scalar multiplies every component. -/
instance : Module ℝ PerturbationState :=
  AddEquiv.module ℝ equivComponents.addEquiv

variable (W V : PerturbationState) (c : ℝ)

/-- The vorticity component of a sum of two states is the sum of their vorticity components. -/
@[simp] theorem add_omega : (W + V).omega = W.omega + V.omega := rfl

/-- The component `η` of a sum of two states is the sum of their components `η`. -/
@[simp] theorem add_eta : (W + V).eta = W.eta + V.eta := rfl

/-- The component `ξ` of a sum of two states is the sum of their components `ξ`. -/
@[simp] theorem add_xi : (W + V).xi = W.xi + V.xi := rfl

/-- The vorticity component of a difference of two states is the difference of their vorticity
components. -/
@[simp] theorem sub_omega : (W - V).omega = W.omega - V.omega := rfl
/-- The component `η` of a difference of two states is the difference of their components `η`. -/
@[simp] theorem sub_eta : (W - V).eta = W.eta - V.eta := rfl
/-- The component `ξ` of a difference of two states is the difference of their components `ξ`. -/
@[simp] theorem sub_xi : (W - V).xi = W.xi - V.xi := rfl

/-- The vorticity component of the zero state is zero. -/
@[simp] theorem zero_omega : (0 : PerturbationState).omega = 0 := rfl

/-- The component `η` of the zero state is zero. -/
@[simp] theorem zero_eta : (0 : PerturbationState).eta = 0 := rfl

/-- The component `ξ` of the zero state is zero. -/
@[simp] theorem zero_xi : (0 : PerturbationState).xi = 0 := rfl

/-- The vorticity component of the multiple `c W` is `c` times the vorticity component of `W`. -/
@[simp] theorem smul_omega : (c • W).omega = c • W.omega := rfl

/-- The component `η` of the multiple `c W` is `c` times the component `η` of `W`. -/
@[simp] theorem smul_eta : (c • W).eta = c • W.eta := rfl

/-- The component `ξ` of the multiple `c W` is `c` times the component `ξ` of `W`. -/
@[simp] theorem smul_xi : (c • W).xi = c • W.xi := rfl

/-- The component of index `0` is the vorticity component `ω`. -/
@[simp] theorem component_zero : W.component 0 = W.omega := rfl
/-- The component of index `1` is `η`. -/
@[simp] theorem component_one : W.component 1 = W.eta := rfl
/-- The component of index `2` is `ξ`. -/
@[simp] theorem component_two : W.component 2 = W.xi := rfl

/-- The state `(ω, θ_x, θ_y)` of a vorticity `ω` and a temperature `θ`, with the derivatives of
`θ` within the closed upper half-plane: on the closed half-plane the state depends only on the
values of `θ` there. -/
def ofScalars (vorticity temperature : ℝ^2 → ℝ) : PerturbationState where
  omega := vorticity
  eta := PDE.partialDerivWithin 0 temperature {x | 0 ≤ x 1}
  xi := PDE.partialDerivWithin 1 temperature {x | 0 ≤ x 1}

/-- On the open upper half-plane, `θ_x` of `ofScalars` is the ordinary derivative. Proof: the closed
half-plane is a neighbourhood of every interior point. -/
theorem ofScalars_eta_eqOn (ω θ : ℝ^2 → ℝ) :
    Set.EqOn (ofScalars ω θ).eta (∂[(0 : Fin 2)] θ) upperHalfPlane := fun _ hx ↦
  PDE.partialDerivWithin_of_mem_nhds 0 (Filter.mem_of_superset
    (isOpen_upperHalfPlane.mem_nhds hx) fun y (hy : 0 < y 1) ↦ (le_of_lt hy : 0 ≤ y 1))

/-- On the open upper half-plane, `θ_y` of `ofScalars` is the ordinary derivative. Proof: the closed
half-plane is a neighbourhood of every interior point. -/
theorem ofScalars_xi_eqOn (ω θ : ℝ^2 → ℝ) :
    Set.EqOn (ofScalars ω θ).xi (∂[(1 : Fin 2)] θ) upperHalfPlane := fun _ hx ↦
  PDE.partialDerivWithin_of_mem_nhds 1 (Filter.mem_of_superset
    (isOpen_upperHalfPlane.mem_nhds hx) fun y (hy : 0 < y 1) ↦ (le_of_lt hy : 0 ≤ y 1))

end PerturbationState

/-- The value at the origin of a function on the upper half-plane, as its limit from the open
upper half-plane. It does not depend on the values of `g` on or below the boundary, so the jets
below are independent of how a field defined on the closed half-plane is extended. -/
def originLimit (g : ℝ^2 → ℝ) : ℝ :=
  Filter.limUnder (nhdsWithin (0 : ℝ^2) upperHalfPlane) g

/-- The derivative `∂_x f(0)` at the origin, as a limit from the upper half-plane. -/
def xDerivAtOrigin (f : ℝ^2 → ℝ) : ℝ :=
  originLimit (∂[(0 : Fin 2)] f)

/-- The mixed derivative `∂_x ∂_y f(0)` at the origin, as a limit from the upper half-plane. -/
def mixedDerivAtOrigin (f : ℝ^2 → ℝ) : ℝ :=
  originLimit (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] f))

/-- The second horizontal derivative `∂_x² f(0)` at the origin, as a limit from the upper
half-plane. -/
def xxDerivAtOrigin (f : ℝ^2 → ℝ) : ℝ :=
  originLimit (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] f))

/-- The origin limit depends only on the values on the open upper half-plane. Proof: the limit is
taken along the neighbourhoods of the origin within the open half-plane. -/
theorem originLimit_congr {f g : ℝ^2 → ℝ} (h : Set.EqOn f g upperHalfPlane) :
    originLimit f = originLimit g := by
  unfold originLimit Filter.limUnder
  rw [Filter.map_congr (Filter.eventuallyEq_of_mem self_mem_nhdsWithin h)]

/-- The jet `∂_x ∂_y f(0)` depends only on the values on the open upper half-plane. Proof:
`originLimit_congr`; derivatives at interior points depend only on the values on the open
half-plane. -/
theorem mixedDerivAtOrigin_congr {f g : ℝ^2 → ℝ} (h : Set.EqOn f g upperHalfPlane) :
    mixedDerivAtOrigin f = mixedDerivAtOrigin g :=
  originLimit_congr (PDE.eqOn_partialDeriv isOpen_upperHalfPlane
    (PDE.eqOn_partialDeriv isOpen_upperHalfPlane h 1) 0)

/-- The jet `∂_x² f(0)` depends only on the values on the open upper half-plane. Proof:
`originLimit_congr`; derivatives at interior points depend only on the values on the open
half-plane. -/
theorem xxDerivAtOrigin_congr {f g : ℝ^2 → ℝ} (h : Set.EqOn f g upperHalfPlane) :
    xxDerivAtOrigin f = xxDerivAtOrigin g :=
  originLimit_congr (PDE.eqOn_partialDeriv isOpen_upperHalfPlane
    (PDE.eqOn_partialDeriv isOpen_upperHalfPlane h 0) 0)

namespace PerturbationState

/-- The second-order jets `D²G(0) = (∂_xy G₁(0), ∂_xy G₂(0), ∂_xx G₃(0))` of Part I (4.11), (5.100)
that the near-origin corrections remove, as limits from the open upper half-plane. -/
def originJet (G : PerturbationState) : Fin 3 → ℝ :=
  ![mixedDerivAtOrigin G.omega, mixedDerivAtOrigin G.eta, xxDerivAtOrigin G.xi]

end PerturbationState

/-- `f = O(|x|ⁿ)` at the origin on the closed upper half-plane. -/
def VanishesToOrder (n : ℕ) (f : ℝ^2 → ℝ) : Prop :=
  f =O[nhdsWithin (0 : ℝ^2) {x | 0 ≤ x 1}] (fun x ↦ ‖x‖ ^ n)

end Boussinesq.BoundaryBlowup
