/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.ModeIntegrals
public import PDE.Fluid.Stokes.Ball.Orthogonality

/-!
# The mass matrix of the ball basis functions

The basis functions at distinct roots are orthogonal in `L²(B(0, R))`
(`integral_inner_besselBasis_eq_zero`), so the mass matrix of the ball basis is diagonal. Its
diagonal entries are radial integrals: the angular factors have the Legendre norms
`∫₀^π S_l² sin θ = 2 / (2l + 1)` and `∫₀^π S_l'² sin θ = 2l (l + 1) / (2l + 1)`
(`massAngularIntegral_self`), so `∫_{B(0,R)} |ψ|² = 2π ∫₀ᴿ f` (`integral_ball_inner_besselBasis`)
with `f(r) = r² (Y² 2 / (2l + 1) + X² 2l (l + 1) / (2l + 1))` for the meridional and
`f(r) = r² Z² 2l (l + 1) / (2l + 1)` for the azimuthal functions (`massRadialFunction_self`). The
diagonal entries are certified by closed forms at the roots: for the azimuthal functions in
`NavierStokes.Nonuniqueness.Ball.AzimuthalNorm`, for the meridional ones in
`NavierStokes.Nonuniqueness.Ball.MeridionalNorm`, and `4π R³ / 3` for the zero mode
(`integral_ball_norm_sq_zeroMode`).

## References

* *NIST Digital Library of Mathematical Functions*, Release 1.2.8,
  [dlmf.nist.gov](https://dlmf.nist.gov/). Equations (14.7.1), (14.7.8) and (14.17.6).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory Set Metric Real
open PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball
open scoped RealInnerProductSpace

/-- The factor between a basis function and its mode, away from the meridional root `α = 0`. -/
def basisModeConstant (R : ℝ) : ModeKind → ℕ → ℝ → ℝ
  | .meridional, l, α => meridionalBasisConstant l α * (R ^ (l - 1))⁻¹
  | .azimuthal, l, α => √(2 * α / π) * α ^ l * (R ^ l)⁻¹

/-- Away from the meridional root `α = 0` a basis function is a multiple of its mode. -/
theorem besselBasis_eq_smul_mode (R : ℝ) {k : ModeKind} {l : ℕ} {α : ℝ}
    (h : k = .azimuthal ∨ α ≠ 0) :
    besselBasis R k l α = basisModeConstant R k l α • mode R k l α := by
  cases k with
  | meridional =>
    have hα : α ≠ 0 := h.resolve_left (by simp)
    simp only [besselBasis, hα, ↓reduceIte, basisModeConstant]
  | azimuthal => rfl

/-- The inner product of two multiples of fields, integrated over a set. -/
private theorem integral_inner_smul_smul (s : Set (ℝ^3)) (a b : ℝ) (u v : ℝ^3 → ℝ^3) :
    ∫ x in s, ⟪(a • u) x, (b • v) x⟫ = a * b * ∫ x in s, ⟪u x, v x⟫ := by
  simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only; ring)

/-- Basis functions at distinct roots are orthogonal in `L²(B(0, R))`. -/
theorem integral_inner_besselBasis_eq_zero {R : ℝ} (hR : 0 < R) {k k' : ModeKind} {l l' : ℕ}
    {α α' : ℝ} (h : BasisParameters k l α) (h' : BasisParameters k' l' α')
    (hα : boundaryFunction k l α = 0) (hα' : boundaryFunction k' l' α' = 0) (h0 : 0 ≤ α)
    (h0' : 0 ≤ α') (hne : (k, l, α) ≠ (k', l', α')) :
    ∫ x in ball (0 : ℝ^3) R, ⟪besselBasis R k l α x, besselBasis R k' l' α' x⟫ = 0 := by
  by_cases hz : k = .meridional ∧ α = 0
  · obtain ⟨rfl, rfl⟩ := hz
    have hl : l = 1 := h.2.1 rfl
    by_cases hz' : k' = .meridional ∧ α' = 0
    · obtain ⟨rfl, rfl⟩ := hz'
      have hl' : l' = 1 := h'.2.1 rfl
      exact absurd (by rw [hl, hl']) hne
    · have hk' : k' = .azimuthal ∨ α' ≠ 0 := by
        cases k'
        · exact Or.inr fun h0 ↦ hz' ⟨rfl, h0⟩
        · exact Or.inl rfl
      rw [besselBasis_meridional_zero, besselBasis_eq_smul_mode R hk']
      by_cases hα0 : α' = 0
      · cases k' with
        | meridional => exact absurd ⟨rfl, hα0⟩ hz'
        | azimuthal =>
          have hc : basisModeConstant R .azimuthal l' α' = 0 := by
            simp [basisModeConstant, hα0]
          simp [hc]
      · have hzm := integral_inner_mode_zeroMode hR hα' hα0
        simp only [Pi.smul_apply, real_inner_smul_right]
        rw [integral_const_mul, show (fun x ↦ ⟪zeroMode x, mode R k' l' α' x⟫) =
          fun x ↦ ⟪mode R k' l' α' x, zeroMode x⟫ from funext fun x ↦ real_inner_comm _ _, hzm,
          mul_zero]
  · have hk : k = .azimuthal ∨ α ≠ 0 := by
      cases k
      · exact Or.inr fun h0 ↦ hz ⟨rfl, h0⟩
      · exact Or.inl rfl
    by_cases hz' : k' = .meridional ∧ α' = 0
    · obtain ⟨rfl, rfl⟩ := hz'
      rw [besselBasis_meridional_zero, besselBasis_eq_smul_mode R hk]
      by_cases hα0 : α = 0
      · cases k with
        | meridional => exact absurd ⟨rfl, hα0⟩ hz
        | azimuthal =>
          have hc : basisModeConstant R .azimuthal l α = 0 := by
            simp [basisModeConstant, hα0]
          simp [hc]
      · have hzm := integral_inner_mode_zeroMode hR hα hα0
        simp only [Pi.smul_apply, real_inner_smul_left]
        rw [integral_const_mul, hzm, mul_zero]
    · have hk' : k' = .azimuthal ∨ α' ≠ 0 := by
        cases k'
        · exact Or.inr fun h0 ↦ hz' ⟨rfl, h0⟩
        · exact Or.inl rfl
      rw [besselBasis_eq_smul_mode R hk, besselBasis_eq_smul_mode R hk',
        integral_inner_smul_smul, mode_orthogonal hR hα hα' h0 h0' hne, mul_zero]

/-- The angular mass integrals of a basis function: `2 / (2l + 1)` for `S_l` and
`2l (l + 1) / (2l + 1)` for `S_l'`. -/
theorem massAngularIntegral_self (k : ModeKind) (l : ℕ) (i : Fin 3) :
    massAngularIntegral k l k l i =
      match k with
      | .meridional => ![2 / (2 * (l : ℝ) + 1), 2 * l * (l + 1) / (2 * l + 1), 0] i
      | .azimuthal => ![0, 0, 2 * (l : ℝ) * (l + 1) / (2 * l + 1)] i := by
  have h1 := integral_legendre_mul_legendre_polarAngleMeasure l l
  have h2 := integral_sin_mul_derivative_legendre_polarAngleMeasure l l
  rw [integral_polarAngleMeasure_eq] at h1 h2
  simp only [↓reduceIte] at h1 h2
  have h1' : ∫ θ in (0 : ℝ)..π, zonalHarmonic l θ * zonalHarmonic l θ * sin θ =
      2 / (2 * (l : ℝ) + 1) := h1
  have h2' : ∫ θ in (0 : ℝ)..π, zonalHarmonicDeriv l θ * zonalHarmonicDeriv l θ * sin θ =
      2 * (l : ℝ) * (l + 1) / (2 * l + 1) := by
    rw [← h2]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [zonalHarmonicDeriv]
    ring
  cases k <;> fin_cases i <;>
    simp [massAngularIntegral, basisFrameAngular, h1', h2']

/-- The radial integrand of the norm of a basis function. -/
theorem massRadialFunction_self (R : ℝ) (k : ModeKind) (l : ℕ) (α r : ℝ) :
    massRadialFunction R k l α k l α r =
      r ^ 2 * match k with
        | .meridional => basisFrameRadial R .meridional l α r 0 ^ 2 * (2 / (2 * l + 1)) +
            basisFrameRadial R .meridional l α r 1 ^ 2 * (2 * l * (l + 1) / (2 * l + 1))
        | .azimuthal => basisFrameRadial R .azimuthal l α r 2 ^ 2 *
            (2 * l * (l + 1) / (2 * l + 1)) := by
  cases k <;>
    simp only [massRadialFunction, massAngularIntegral_self, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue] <;> ring

/-- The squared norm of the zero mode `e_z` on `B(0, R)` is the volume `4π R³ / 3`. -/
theorem integral_ball_norm_sq_zeroMode {R : ℝ} (hR : 0 < R) :
    ∫ x in ball (0 : ℝ^3) R, ⟪zeroMode x, zeroMode x⟫ = 4 * π * R ^ 3 / 3 := by
  have hp : BasisParameters .meridional 1 0 := ⟨le_rfl, fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩
  have h := integral_ball_inner_besselBasis hR hp hp
  rw [besselBasis_meridional_zero] at h
  rw [h]
  have hf : massRadialFunction R .meridional 1 0 .meridional 1 0 = fun r ↦ 2 * r ^ 2 := by
    funext r
    rw [massRadialFunction_self]
    simp only [basisFrameRadial, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
    ring
  rw [hf, intervalIntegral.integral_const_mul, integral_pow]
  ring

end NavierStokes.Nonuniqueness.Ball
