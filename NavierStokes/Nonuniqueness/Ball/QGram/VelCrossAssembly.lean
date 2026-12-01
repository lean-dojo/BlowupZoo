/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossTarget
public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.TableRule

/-!
# The ball integrals of `⟪Q ψ̄_a, F_b⟫` from the scaled cross kernel

For a kernel `K` holding the data of stored fields `B` (`IsVelData K B`), at a node of the rule
with `40` panels whose flag is `1`, the value `velCrossK K a b p i` of the pair `(a, b)` is within
`velCrossErr` of `-(8 π² / 512) ∫₀^π ⟪Q ψ̄_a, F_b⟫ sin θ` (`velCross_node_sub_le`), with the
frozen velocities `F_b = -σ B b`. Hence the node values `velCrossY K a b p i` of
`r² ∫₀^π ⟪Q ψ̄_a, F_b⟫ sin θ` with the errors `velCrossE p i` (`velCross_hy_of`), the value of the
rule against the weighted pair sums (`velCross_value_sub_le`) and the sum of the node errors
(`velCross_errSum_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball
open PDE.CoordinateSystems.Spherical NavierStokes.Nonuniqueness.Determinant
open NavierStokes.Nonuniqueness.FiniteRank (OddCoefficients)
open scoped RealInnerProductSpace

variable {K : ResidualKernel} {B : ℕ → OddCoefficients 300 150}

/-- The value of the pair `(a, b)` of the cross kernel at node `i` of panel `p`. -/
def velCrossK (K : ResidualKernel) (a b p i : ℕ) : ℝ :=
  slotValue (velCrossOut K p i) (2 * (a * 25 + b))

/-- The error of a pair value of the scaled cross kernel (`ω = 8`). -/
def velCrossErr : ℝ :=
  tableNodeErr (qRowsError / 8 + 601 / 2 / 2 ^ 52) oddPsiError (1 / 2 ^ 39 + 601 / 2 ^ 48) 2 0
    12 0 (1000 / 64) 8 8 37

/-- **The cross kernel at a node against the fields.** -/
theorem velCross_node_sub_le (hK : IsVelData K B) {p : ℕ} (hp : p < 40) (i : Fin 32)
    (hflag : slot 128 (2 * (25 * 25)) (velCrossOut K p i) = 1) (a : Fin 25) {b : ℕ}
    (hb : b < 25) :
    |velCrossK K a b p i + 8 * π ^ 2 / 512 * ∫ θ in (0 : ℝ)..π,
        ⟪compensatedOddEigenfunction publishedCompensation a
            (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0),
          ((-eigenvectorNormalization) • B b).cartesianVelocity
            (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0)⟫ * sin θ| ≤ velCrossErr := by
  obtain ⟨-, hv, huv⟩ := gramNode_spec (P := 40) hp i
  have hu := (gramNodeU_bounds p hp i i.isLt).1
  have h := velCrossNode_sub_le hK hu huv hflag a hb
  have hω : ((2 ^ 59 : ℕ) : ℝ) / 2 ^ 56 = 8 := by norm_num
  have hD : (1 : ℝ) + 3 * 1 * 12 + 642 * 0 = 37 := by norm_num
  rw [hω, hD] at h
  have hX : ∫ θ in (0 : ℝ)..π, (∑ i_1, tableTarget
        (fun s θ ↦ publishedCompensation.normalizedEntry s
          (gramNodeU p i * π / (2 * gramNodeV 40 i)) θ / 8) psiScale
        (fun θ I ↦ oddFrame a (32 * gramNodeU p i / gramNodeV 40 i) θ I) (fun _ _ ↦ 0) i_1 θ *
      tableTarget (fun s θ ↦ publishedCompensation.normalizedEntry s
          (gramNodeU p i * π / (2 * gramNodeV 40 i)) θ / 8)
        psiScale (fun _ _ ↦ 0)
          (fun i_2 θ ↦ velBallT B (gramNodeU p i) (gramNodeV 40 i) b i_2 θ / 64)
        i_1 θ) * sin θ =
      -(8 * π ^ 2 / 512) * ∫ θ in (0 : ℝ)..π,
        ⟪compensatedOddEigenfunction publishedCompensation a
            (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0),
          ((-eigenvectorNormalization) • B b).cartesianVelocity
            (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0)⟫ * sin θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral_congr_Ioo pi_pos.le fun θ hθ ↦ ?_
    have := sum_mul_velCrossX_eq hu huv a (hK.scale_eq b) hθ
    unfold velCrossXa velCrossXb at this
    rw [this]
    ring
  rw [hX] at h
  set I := ∫ θ in (0 : ℝ)..π,
    ⟪compensatedOddEigenfunction publishedCompensation a
        (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0),
      ((-eigenvectorNormalization) • B b).cartesianVelocity
        (point (32 * gramNodeU p i / gramNodeV 40 i) θ 0)⟫ * sin θ
  have h2 : |velCrossK K a b p i - -(8 * π ^ 2 / 512) * I| ≤ velCrossErr := h
  rw [show velCrossK K a b p i + 8 * π ^ 2 / 512 * I =
    velCrossK K a b p i - -(8 * π ^ 2 / 512) * I by ring]
  exact h2

/-- Undoing the cross kernel's negative scale multiplies a node error by 512 and by the radial
factor `r^2/(8*π^2)`. The squared radius makes the error multiplier nonnegative. -/
theorem abs_sq_mul_sub_neg512_le {r X K E : ℝ} (h : |K + 8 * π ^ 2 / 512 * X| ≤ E) :
    |r ^ 2 * X - -512 * (r ^ 2 * K / (8 * π ^ 2))| ≤ 512 * (r ^ 2 * E / (8 * π ^ 2)) := by
  have hπ : (0 : ℝ) < 8 * π ^ 2 := by positivity
  have hid : r ^ 2 * X - -512 * (r ^ 2 * K / (8 * π ^ 2)) =
      512 * (r ^ 2 / (8 * π ^ 2)) * (K + 8 * π ^ 2 / 512 * X) := by
    field_simp
    ring
  rw [hid, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 512 * (r ^ 2 / (8 * π ^ 2)))]
  calc 512 * (r ^ 2 / (8 * π ^ 2)) * |K + 8 * π ^ 2 / 512 * X| ≤
        512 * (r ^ 2 / (8 * π ^ 2)) * E := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The node values `r² ∫₀^π ⟪Q ψ̄_a, F_b⟫ sin θ ≈ -512 r² K / (8 π²)`. -/
def velCrossY (K : ResidualKernel) (a b p : ℕ) (i : Fin 32) : ℝ :=
  -512 * slotY (velCrossOut K) (2 * (a * 25 + b)) p i

/-- Their errors. -/
def velCrossE (p : ℕ) (i : Fin 32) : ℝ :=
  512 * (radialRule.panelNode 0 32 40 p i ^ 2 * velCrossErr / (8 * π ^ 2))

/-- **The node values of `r² ∫₀^π ⟪Q ψ̄_a, F_b⟫ sin θ` on the rule.** -/
theorem velCross_hy_of (hK : IsVelData K B)
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut K p i) = 1)
    (a : Fin 25) {b : ℕ} (hb : b < 25) : ∀ p < 40, ∀ i : Fin 32,
      |radialRule.panelNode 0 32 40 p i ^ 2 * (∫ θ in (0 : ℝ)..π,
          ⟪compensatedOddEigenfunction publishedCompensation a
              (point (radialRule.panelNode 0 32 40 p i) θ 0),
            ((-eigenvectorNormalization) • B b).cartesianVelocity
              (point (radialRule.panelNode 0 32 40 p i) θ 0)⟫ * sin θ) - velCrossY K a b p i| ≤
        velCrossE p i := by
  intro p hp i
  have h := velCross_node_sub_le hK hp i (hflags p hp i i.isLt) a hb
  rw [← panelNode_eq p hp i] at h
  unfold velCrossY slotY velCrossE
  exact abs_sq_mul_sub_neg512_le h

/-- The fixed 40-panel ball quadrature value is linear under a common real scalar on all node
values. -/
theorem ballQuadratureValue_const_mul (c : ℝ) (y : ℕ → Fin 32 → ℝ) :
    ballQuadratureValue radialRule 32 40 (fun p i ↦ c * y p i) =
      c * ballQuadratureValue radialRule 32 40 y := by
  unfold ballQuadratureValue
  rw [mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-- **The value of the rule** of the pair `(a, b)`. -/
theorem velCross_value_sub_le (K : ResidualKernel) (a b : ℕ) :
    |2 * π * ballQuadratureValue radialRule 32 40 (velCrossY K a b) -
      -512 * ((((tabPairSum (velCrossOut K) (2 * (a * 25 + b)) : ℤ) : ℝ) +
        π / 2 * (tabPairSum (velCrossOut K) (2 * (a * 25 + b) + 1) : ℤ) / 2 ^ 8) /
          (4 * π * 2 ^ 168))| ≤ 512 * (1280 * 2 ^ 24 / (4 * π * 2 ^ 65)) := by
  have h := slot_value_sub_le (velCrossOut K) (2 * (a * 25 + b))
  have e : ballQuadratureValue radialRule 32 40 (velCrossY K a b) =
      -512 * ballQuadratureValue radialRule 32 40 (slotY (velCrossOut K) (2 * (a * 25 + b))) :=
    ballQuadratureValue_const_mul (-512) _
  rw [e]
  set X := ballQuadratureValue radialRule 32 40 (slotY (velCrossOut K) (2 * (a * 25 + b)))
  set V := (((tabPairSum (velCrossOut K) (2 * (a * 25 + b)) : ℤ) : ℝ) +
    π / 2 * (tabPairSum (velCrossOut K) (2 * (a * 25 + b) + 1) : ℤ) / 2 ^ 8) / (4 * π * 2 ^ 168)
  rw [show 2 * π * (-512 * X) - -512 * V = -512 * (2 * π * X - V) by ring, abs_mul]
  rw [show |(-512 : ℝ)| = 512 by norm_num]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- The combined scaled cross-node error allowance is nonnegative, including all rounding and row
approximation terms. -/
theorem velCrossErr_nonneg : 0 ≤ velCrossErr := by
  unfold velCrossErr tableNodeErr tableRoundErr tableRowErr
  have := qRowsError_nonneg
  have := oddPsiError_nonneg
  positivity

/-- **The node errors on the rule.** -/
theorem velCross_errSum_le :
    ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * velCrossE p i ≤
      512 * velCrossErr * (10923 + 1280 / 2 ^ 65) / (8 * π ^ 2) := by
  have hπ := pi_pos
  have hwpos : ∀ i : Fin 32, (0 : ℝ) < radialRule.weight i := fun i ↦ by
    exact_mod_cast radialRule_weight_pos i
  have e : ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * velCrossE p i =
      512 * velCrossErr / (8 * π ^ 2) *
        ∑ x ∈ range 40 ×ˢ (univ : Finset (Fin 32)), tabWeight x := by
    rw [sum_product, mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_pos (hwpos i)]
    unfold velCrossE tabWeight
    field_simp
  rw [e]
  have h := sum_tabWeight_le
  have h0 : 0 ≤ 512 * velCrossErr / (8 * π ^ 2) := by
    have := velCrossErr_nonneg
    positivity
  calc _ ≤ 512 * velCrossErr / (8 * π ^ 2) * (10923 + 1280 / 2 ^ 65) :=
        mul_le_mul_of_nonneg_left h h0
    _ = _ := by ring

end NavierStokes.Nonuniqueness.Ball
