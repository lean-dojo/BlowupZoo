/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.CompactifiedField
public import PDE.Fluid.NavierStokes.Stationary.Linearization
import PDE.FDeriv.Laplacian.Congruence
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The linearized operator of a finite-rank field as trigonometric tables

For a profile candidate `A` and a decaying finite-rank field `B` of the same scale `s`, the
field `L_A φ + ∇π` (`fieldOperator A B`, the stationary linearization at `A` plus the gradient
of the stored pressure of `B`) has, at the point of radius `s tan β` and polar angle `θ` off the
axis, the weighted frame components `(sin β / cos² β) ⟪e_k, L_A φ + ∇π⟫ = V_k + G_k`
(`inner_frame_fieldOperator`), with velocity tables `fieldOperatorTrig A B k` (drift, the two
convections and the vector Laplacian) and pressure tables `fieldPressureTrig A B k`.

The two parts have opposite parities in `β` about `π/2`: the velocity tables are even there, the
pressure tables odd, so their cross term is not of the form integrated by the quadrant rule. The
pressure table is `cos β` times the table `pressureQuotientTrig` of the cosine quotients
`cos ((2m+1) β) / cos β = (-1)^m (1 + 2 ∑_{1 ≤ i ≤ m} (-1)^i cos (2iβ))`
(`cos_mul_sum_cosQuotientCoeff`), and the pressure tables are `cos β` times the tables
`fieldPressureQuotientTrig` (`eval_fieldPressureTrig`), which are even about `π/2`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open SpectralProfile.CompactifiedTrig Set
open scoped Topology RealInnerProductSpace BigOperators

/-! ### The cosine quotients -/

/-- The coefficient of `cos (2iβ)` in `cos ((2m+1) β) / cos β`. -/
def cosQuotientCoeff (m i : ℕ) : ℤ :=
  if m < i then 0 else if i = 0 then (-1) ^ m else 2 * (-1) ^ (m - i)

/-- `cos ((2m+1) β) = cos β · ∑_{i ≤ m} cosQuotientCoeff m i · cos (2iβ)`. -/
theorem cos_mul_sum_cosQuotientCoeff (m : ℕ) (β : ℝ) :
    Real.cos β * ∑ i ∈ Finset.range (m + 1), (cosQuotientCoeff m i : ℝ) * Real.cos (2 * i * β) =
      Real.cos ((2 * m + 1) * β) := by
  induction m with
  | zero => simp [cosQuotientCoeff]
  | succ m ih =>
    have hc : ∀ i ∈ Finset.range (m + 1),
        (cosQuotientCoeff (m + 1) i : ℝ) = -(cosQuotientCoeff m i : ℝ) := by
      intro i hi
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      unfold cosQuotientCoeff
      simp only [show ¬(m + 1 < i) by omega, show ¬(m < i) by omega, ↓reduceIte]
      by_cases h0 : i = 0
      · simp [h0, pow_succ]
      · simp only [h0, ↓reduceIte, show m + 1 - i = m - i + 1 by omega]
        push_cast
        ring
    have htop : (cosQuotientCoeff (m + 1) (m + 1) : ℝ) = 2 := by
      simp [cosQuotientCoeff]
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun i hi ↦ by rw [hc i hi], htop]
    simp only [neg_mul, Finset.sum_neg_distrib]
    rw [mul_add, mul_neg, ih]
    have h2 : 2 * Real.cos β * Real.cos (2 * ((m + 1 : ℕ) : ℝ) * β) =
        Real.cos ((2 * ((m + 1 : ℕ) : ℝ) + 1) * β) + Real.cos ((2 * m + 1) * β) := by
      have e1 : (2 * ((m + 1 : ℕ) : ℝ) + 1) * β = 2 * ((m + 1 : ℕ) : ℝ) * β + β := by ring
      have e2 : (2 * (m : ℝ) + 1) * β = 2 * ((m + 1 : ℕ) : ℝ) * β - β := by push_cast; ring
      rw [e1, e2, Real.cos_add, Real.cos_sub]
      ring
    push_cast at h2 ⊢
    linear_combination h2

variable {R : Type} [Field R]

/-- The table of `∑_{m, l} a m l · (cos ((2m+1) β) / cos β) · cos (2lθ)`. -/
def pressureQuotientTable {M L : ℕ} (a : Fin M → Fin L → R) : TrigPoly2 (2 * M) (2 * L) R :=
  ∑ m : Fin M, ∑ l : Fin L, ∑ i : Fin M,
    monomial 0 0 ⟨2 * i, by omega⟩ ⟨2 * l, by omega⟩ (a m l * (cosQuotientCoeff m i : R))

/-- The pressure table is `cos β` times the quotient table. -/
theorem cos_mul_eval_pressureQuotientTable {M L : ℕ} (a : Fin M → Fin L → ℝ) (β θ : ℝ) :
    Real.cos β * (pressureQuotientTable a).eval β θ = (pressureTable a).eval β θ := by
  simp only [pressureQuotientTable, pressureTable, eval_sum, eval_monomial, trigMode_zero,
    Algebra.algebraMap_self, RingHom.id_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hsum : ∑ i : Fin M, a m l * (cosQuotientCoeff m i : ℝ) * Real.cos (((2 * i : ℕ) : ℝ) * β) *
      Real.cos (((2 * l : ℕ) : ℝ) * θ) = a m l * Real.cos (((2 * l : ℕ) : ℝ) * θ) *
        ∑ i ∈ Finset.range (m + 1), (cosQuotientCoeff m i : ℝ) * Real.cos (2 * i * β) := by
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ a m l * (cosQuotientCoeff m i : ℝ) *
      Real.cos (((2 * i : ℕ) : ℝ) * β) * Real.cos (((2 * l : ℕ) : ℝ) * θ)) M]
    have hm : m.1 + 1 ≤ M := m.isLt
    rw [← Finset.sum_range_add_sum_Ico _ hm]
    have hz : ∑ i ∈ Finset.Ico (m.1 + 1) M, a m l * (cosQuotientCoeff m i : ℝ) *
        Real.cos (((2 * i : ℕ) : ℝ) * β) * Real.cos (((2 * l : ℕ) : ℝ) * θ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have : m.1 < i := (Finset.mem_Ico.mp hi).1
        simp [cosQuotientCoeff, this]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  calc ∑ i : Fin M, Real.cos β * (a m l * (cosQuotientCoeff m i : ℝ) *
        Real.cos (((2 * i : ℕ) : ℝ) * β) * Real.cos (((2 * l : ℕ) : ℝ) * θ)) =
      Real.cos β * ∑ i : Fin M, a m l * (cosQuotientCoeff m i : ℝ) *
        Real.cos (((2 * i : ℕ) : ℝ) * β) * Real.cos (((2 * l : ℕ) : ℝ) * θ) := by
        rw [Finset.mul_sum]
    _ = a m l * Real.cos (((2 * m + 1 : ℕ) : ℝ) * β) * Real.cos (((2 * l : ℕ) : ℝ) * θ) := by
        rw [hsum]
        push_cast
        rw [← cos_mul_sum_cosQuotientCoeff]
        ring

/-- The weighted gradient of `cos β · Q`, divided by `cos β`, in frame components. -/
def pressureQuotientGradient {Mβ Mθ Nβ Nθ : ℕ} (s : R) (Q : TrigPoly2 Mβ Mθ R) :
    Fin 3 → TrigPoly2 Nβ Nθ R :=
  ![(1 / s) • (sinβ.mul (cosβ.mul Q.dβ) - (2 : R) • sinβ.mul (sinβ.mul Q)).resize,
    (1 / s) • Q.dθ.resize, 0]

/-- If `P = cos β · Q` at every point, the pressure-gradient tables of `P` are `cos β` times the
quotient-gradient tables of `Q`. -/
theorem eval_pressureGradient_eq_cos_mul {Mβ Mθ Kβ Kθ Nβ Nθ Nβ' Nθ' : ℕ} (s : ℝ)
    (P : TrigPoly2 Mβ Mθ ℝ) (Q : TrigPoly2 Kβ Kθ ℝ)
    (hPQ : ∀ β θ, P.eval β θ = Real.cos β * Q.eval β θ) (h₁ : Mβ + 2 ≤ Nβ) (h₂ : Mθ ≤ Nθ)
    (h₃ : Kβ + 2 ≤ Nβ') (h₄ : Kθ ≤ Nθ') (k : Fin 3) (β θ : ℝ) :
    (pressureGradient s P k : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      Real.cos β * (pressureQuotientGradient s Q k : TrigPoly2 Nβ' Nθ' ℝ).eval β θ := by
  have hfun : (fun t ↦ P.eval t θ) = fun t ↦ Real.cos t * Q.eval t θ := funext fun t ↦ hPQ t θ
  have hdβ : P.dβ.eval β θ = -Real.sin β * Q.eval β θ + Real.cos β * Q.dβ.eval β θ := by
    have h1 := hasDerivAt_eval_β P β θ
    have h2 := (Real.hasDerivAt_cos β).mul (hasDerivAt_eval_β Q β θ)
    rw [hfun] at h1
    rw [h1.unique h2]
  have hdθ : P.dθ.eval β θ = Real.cos β * Q.dθ.eval β θ := by
    have h1 := hasDerivAt_eval_θ P β θ
    have h2 := (hasDerivAt_eval_θ Q β θ).const_mul (Real.cos β)
    rw [show P.eval β = fun t ↦ Real.cos β * Q.eval β t from funext fun t ↦ hPQ β t] at h1
    exact h1.unique h2
  fin_cases k
  · simp (disch := omega) only [pressureGradient, pressureQuotientGradient, Fin.zero_eta,
      Matrix.cons_val_zero, eval_smul, eval_sub, eval_resize, eval_mul, eval_sinβ, eval_cosβ,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [hdβ, hPQ]
    ring
  · simp (disch := omega) only [pressureGradient, pressureQuotientGradient, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, eval_smul, eval_resize,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [hdθ]
    ring
  · simp [pressureGradient, pressureQuotientGradient]

variable {M L N₁ K₁ : ℕ}

namespace DecayingCoefficients

variable (A : SpectralProfile.CandidateCoefficients N₁ K₁) (B : DecayingCoefficients M L)

/-- The table of the stored pressure divided by `cos β`. -/
def pressureQuotientTrig : TrigPoly2 (2 * M) (2 * L) ℝ := pressureQuotientTable B.pressure

/-- The pressure table is `cos β` times its quotient table. -/
theorem eval_pressureTrig (β θ : ℝ) :
    B.pressureTrig.eval β θ = Real.cos β * B.pressureQuotientTrig.eval β θ :=
  (cos_mul_eval_pressureQuotientTable B.pressure β θ).symm

/-- The field `L_A φ + ∇π`: the stationary linearization at `A` of the velocity of `B` plus the
gradient of the stored pressure of `B`. -/
def fieldOperator (x : ℝ^3) : ℝ^3 :=
  stationaryVelocityLinearization A.cartesianVelocity B.cartesianVelocity x +
    gradient B.cartesianPressure x

/-- The weighted frame components of the velocity part `L_A φ` as tables in `(β, θ)`. -/
def fieldOperatorTrig (k : Fin 3) : TrigPoly2 (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) ℝ :=
  drift B.velocityTrig k + convection B.scale A.velocityTrig B.velocityTrig k +
    convection B.scale B.velocityTrig A.velocityTrig k -
    radialLaplacian B.scale B.velocityTrig k - angularLaplacian B.scale B.velocityTrig k

/-- The weighted frame components of the pressure gradient `∇π`, as tables of degree
`(Nβ, Nθ)`. -/
def fieldPressureTrig (Nβ Nθ : ℕ) (k : Fin 3) : TrigPoly2 Nβ Nθ ℝ :=
  pressureGradient B.scale B.pressureTrig k

/-- The pressure tables divided by `cos β`. -/
def fieldPressureQuotientTrig (Nβ Nθ : ℕ) (k : Fin 3) : TrigPoly2 Nβ Nθ ℝ :=
  pressureQuotientGradient B.scale B.pressureQuotientTrig k

/-- The pressure tables are `cos β` times the quotient tables. -/
theorem eval_fieldPressureTrig {Nβ Nθ Nβ' Nθ' : ℕ} (h₁ : 2 * M + 3 ≤ Nβ) (h₂ : 2 * L ≤ Nθ)
    (h₃ : 2 * M + 2 ≤ Nβ') (h₄ : 2 * L ≤ Nθ') (k : Fin 3) (β θ : ℝ) :
    (B.fieldPressureTrig Nβ Nθ k).eval β θ =
      Real.cos β * (B.fieldPressureQuotientTrig Nβ' Nθ' k).eval β θ :=
  eval_pressureGradient_eq_cos_mul B.scale B.pressureTrig B.pressureQuotientTrig
    B.eval_pressureTrig (by omega) h₂ h₃ h₄ k β θ

/-- At an off-axis point the weighted frame components of `L_A φ + ∇π` are the values of the
velocity tables plus the pressure tables, when `A` and `B` have the same positive scale. -/
theorem inner_frame_fieldOperator (hs : 0 < B.scale) (hA : A.scale = B.scale) {β θ : ℝ}
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 *
      ⟪frame θ φ k, fieldOperator A B (point (B.scale * Real.tan β) θ φ)⟫ =
      (fieldOperatorTrig A B k).eval β θ +
        (B.fieldPressureTrig (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) k).eval β θ := by
  set p := point (B.scale * Real.tan β) θ φ
  have hx : p ∉ symmetryAxis := point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ
  have hu := B.cartesianVelocity_eventuallyEq hx
  have hU := A.cartesianVelocity_eventuallyEq hx
  rw [hA] at hU
  have hP := B.cartesianPressure_eventuallyEq hx
  have hE : fieldOperator A B p =
      ((-(1 / 2) : ℝ) • (field B.scale B.velocityTrig p +
        fderiv ℝ (field B.scale B.velocityTrig) p p) +
      PDE.advectiveDerivative (field B.scale A.velocityTrig) (field B.scale B.velocityTrig) p +
      PDE.advectiveDerivative (field B.scale B.velocityTrig) (field B.scale A.velocityTrig) p -
      PDE.laplacian (field B.scale B.velocityTrig) p) +
      _root_.gradient (pressureField B.scale B.pressureTrig) p := by
    rw [fieldOperator, stationaryVelocityLinearization, PDE.advectiveDerivative,
      PDE.advectiveDerivative, PDE.advectiveDerivative, PDE.advectiveDerivative,
      hu.eq_of_nhds, hu.fderiv_eq, hU.eq_of_nhds, hU.fderiv_eq,
      EuclideanLaplacian.laplacian_congr_nhds hu, hP.gradient_eq]
  have hsup := B.velocityTrig_supported
  have hAsup := A.velocityTrig_supported
  rw [hE, inner_add_right, inner_sub_right, inner_add_right, inner_add_right, mul_add, mul_sub,
    mul_add, mul_add,
    inner_frame_drift (Nβ := 2 * N₁ + 2 * M + 6) (Nθ := 2 * K₁ + 2 * L + 1) hs hβ hθ φ
      B.velocityTrig (by omega) (by omega) k,
    inner_frame_convection (Nβ := 2 * N₁ + 2 * M + 6) (Nθ := 2 * K₁ + 2 * L + 1) hs hβ hθ φ
      hAsup.swirl_coeff_cos_θ hsup.swirl_coeff_cos_θ (by omega) (by omega) k,
    inner_frame_convection (Nβ := 2 * N₁ + 2 * M + 6) (Nθ := 2 * K₁ + 2 * L + 1) hs hβ hθ φ
      hsup.swirl_coeff_cos_θ hAsup.swirl_coeff_cos_θ (by omega) (by omega) k,
    inner_frame_laplacian (Nβ := 2 * N₁ + 2 * M + 6) (Nθ := 2 * K₁ + 2 * L + 1) hs hβ hθ φ
      hsup (by omega) (by omega) k,
    inner_frame_pressureGradient (Nβ := 2 * N₁ + 2 * M + 6) (Nθ := 2 * K₁ + 2 * L + 1) hs hβ hθ
      φ B.pressureTrig (by omega) (by omega) k]
  simp only [fieldOperatorTrig, fieldPressureTrig, eval_add, eval_sub]
  ring

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
