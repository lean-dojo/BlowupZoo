/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.SiteIntegrals

import BoussinesqBlowup.Layer.Regularity.RecipeReg
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps
import BoussinesqBlowup.Layer.Regularity.RecipeRegDuhamel
public import BoussinesqBlowup.Layer.Regularity.RecipeRegFt.Vorticity
import BoussinesqBlowup.Lit.PotentialTheory
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Regularity of the pieces and the layer fields

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `reg_mainPiece_band`: The main piece has top index `1`, in temperature and vorticity.
* `reg_thetaLayer_pkg_aux1`: The support of a sum lies in the union of the supports.
* `reg_corrCoeff_aux1`: A function supported in the closed ball of radius `ρ` vanishes outside it.
* `reg_corrCoeff_aux2`: A continuous function with support in a closed ball is integrable.
* `reg_corrCoeff_aux3`: A `C^0` bound is a pointwise bound.
* `reg_corrCoeff_aux4`: Each member of a `SmoothFam` is continuous.
* `reg_uLayer_aux2`: The support of a difference lies in the union of the supports.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution

open Layer

/-- The main piece has top index `1`, in temperature and vorticity. -/
theorem reg_mainPiece_band (Pr : Profiles) (p : LayerParams) (B : Background) (κ : ℝ)
    (D : KinData p.M)
    (Nprev : ℝ) : (Raw.mainPiece Pr p B κ D Nprev).th.L = 1 ∧
    (Raw.mainPiece Pr p B κ D Nprev).om.L = 1 := by
  simp [Raw.mainPiece, Raw.solOp, Pres2.smulTime, Analysis.Pres.smulFun,
      seedMode, Analysis.Pres.zero]

/-- The support of a sum lies in the union of the supports. -/
theorem reg_thetaLayer_pkg_aux1 (f g : R2 → ℝ) : tsupport (fun x ↦ f x + g x) ⊆
    tsupport f ∪ tsupport g := by
  norm_num

/-- A function supported in the closed ball of radius `ρ` vanishes outside it. -/
theorem reg_corrCoeff_aux1 {f : R2 → ℝ} {ρ : ℝ} (h : tsupport f ⊆ closedBall (0 : R2) ρ) :
    ∀ x : R2, ρ < ‖x‖ → f x = 0 := by
  intro x hx
  apply image_eq_zero_of_notMem_tsupport
  intro hx'
  have := h hx'
  rw [mem_closedBall, dist_zero_right] at this
  linarith

/-- A continuous function with support in a closed ball is integrable. -/
theorem reg_corrCoeff_aux2 {f : R2 → ℝ} {ρ : ℝ} (hf : Continuous f)
    (h : tsupport f ⊆ closedBall (0 : R2) ρ) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport f) h)

/-- A `C^0` bound is a pointwise bound. -/
theorem reg_corrCoeff_aux3 {f : R2 → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : Analysis.cnorm 0 f ≤ ENNReal.ofReal C) (x : R2) :
    |f x| ≤ C := by
  simpa [iteratedPartialDeriv_word] using Analysis.abs_iterPartial_le_of_cnorm_le hC
      h [] (by simp) x

/-- Each member of a `SmoothFam` is continuous. -/
theorem reg_corrCoeff_aux4 {α : Type*} [TopologicalSpace α] {P : Set α} {f : α → R2 → ℝ}
    (hf : SmoothFam P univ f)
    {q : α} (hq : q ∈ P) : Continuous (f q) :=
  (contDiffOn_univ.1 (hf.smooth q hq)).continuous

/-- The support of a difference lies in the union of the supports. -/
theorem reg_uLayer_aux2 (f g : R2 → ℝ) : tsupport (fun x ↦ f x - g x) ⊆
    tsupport f ∪ tsupport g := by
  rw [tsupport, tsupport, tsupport, ← closure_union]
  exact closure_mono (Function.support_sub f g)

end Evolution
end BoussinesqBlowup
