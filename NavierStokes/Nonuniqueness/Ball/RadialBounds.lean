/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.ModeIntegrals
public import PDE.Analysis.Calculus.IteratedDerivBound
import PDE.Analysis.SpecialFunctions.SphericalBessel.Bounds

/-!
# Derivative bounds for the radial integrands on the ball

The radial integrands of the ball pairings are products of the radial factors of the basis
functions, the radial trigonometric modes of the compensation matrix and `r²`. On `[0, R]` every
iterated derivative of the radial factor `i` of `besselBasis R k l α` is bounded by `aᵢ ρ ^ k` with
the amplitude `basisRadialAmplitude` (absolute values of the coefficients) and the rate
`ρ = (l + |α|) / R` (`iteratedDerivBoundOn_basisFrameRadial`): the spherical Bessel factors
`j_m (α r / R)` have `|d^k/dr^k| ≤ (|α| / R) ^ k` and the power `(r / R) ^ (l - 1)` has
`(l - 1) / R` as its rate. The radial modes of `Q` have rates at most `M π / 32`.

## Implementation notes

Section 7.5 bounds the `k`th derivative of `J_{l+1/2}(r) / √r` by `√2 / √(π (2k + 1)(2l + 1))`
through the plane-wave formula (7.3); for the spherical Bessel factors we use the plain bound
`|j_m⁽ᵏ⁾| ≤ 1`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Section 7.5: derivative bounds for the radial factors of the basis functions.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Set Real
open PDE.Analysis PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball NavierStokes.SpectralProfile
open scoped ContDiff

/-- The rate `(l + |α|) / R` of the radial factors of `besselBasis R k l α`. -/
def basisRadialRate (R : ℝ) (l : ℕ) (α : ℝ) : ℝ := (l + |α|) / R

/-- The amplitudes of the radial factors of `besselBasis R k l α`: sums of the absolute values
of their coefficients. -/
def basisRadialAmplitude : ModeKind → ℕ → ℝ → Fin 3 → ℝ
  | .meridional, l, α =>
      if α = 0 then ![1, 1, 0] else
        ![|l * besselBasisCoefficientA l α| +
            2 * |besselBasisCoefficientB l α * α / (2 * l + 1)|,
          |besselBasisCoefficientA l α| +
            |besselBasisCoefficientB l α * α / ((2 * l + 1) * (l * (l + 1)))| * (2 * l + 1), 0]
  | .azimuthal, _, α => ![0, 0, |√(2 * α / π)|]

/-- The radial derivative growth rate is nonnegative for positive ball radius. -/
theorem basisRadialRate_nonneg {R : ℝ} (hR : 0 < R) (l : ℕ) (α : ℝ) :
    0 ≤ basisRadialRate R l α :=
  div_nonneg (by positivity) hR.le

/-- The componentwise radial amplitude budget is nonnegative for every mode kind and degree. -/
theorem basisRadialAmplitude_nonneg (k : ModeKind) (l : ℕ) (α : ℝ) (i : Fin 3) :
    0 ≤ basisRadialAmplitude k l α i := by
  cases k with
  | meridional =>
    by_cases hα : α = 0 <;> fin_cases i <;>
      simp only [basisRadialAmplitude, hα, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> positivity
  | azimuthal => fin_cases i <;> simp [basisRadialAmplitude]

private theorem bound_bessel {R : ℝ} (hR : 0 < R) (m l : ℕ) (α : ℝ) :
    IteratedDerivBoundOn (fun r ↦ sphericalBesselJ m (α * (r / R))) (Icc 0 R)
      fun k ↦ 1 * basisRadialRate R l α ^ k := by
  have hfun : (fun r ↦ sphericalBesselJ m (α * (r / R))) =
      fun r ↦ sphericalBesselJ m (α / R * r) := by
    funext r
    ring_nf
  intro k x _
  rw [hfun]
  beta_reduce
  rw [one_mul]
  refine (abs_iteratedDeriv_sphericalBesselJ_comp_mul_le m k (α / R) x).trans ?_
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
  rw [abs_div, abs_of_pos hR, basisRadialRate]
  exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]) hR.le

private theorem bound_power {R : ℝ} (hR : 0 < R) (l : ℕ) (α : ℝ) :
    IteratedDerivBoundOn (fun r ↦ (r / R) ^ (l - 1)) (Icc 0 R)
      fun k ↦ 1 * basisRadialRate R l α ^ k := by
  have hfun : (fun r ↦ (r / R) ^ (l - 1)) = fun r ↦ (R ^ (l - 1))⁻¹ * r ^ (l - 1) := by
    funext r
    rw [div_pow]
    ring
  have hpow := (iteratedDerivBoundOn_pow hR (s := Icc 0 R)
    (fun x hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2) (l - 1)).const_mul (R ^ (l - 1))⁻¹
  rw [← hfun] at hpow
  refine hpow.mono fun k ↦ ?_
  rw [abs_of_pos (by positivity), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul,
    one_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [basisRadialRate]
  refine div_le_div_of_nonneg_right ?_ hR.le
  have : ((l - 1 : ℕ) : ℝ) ≤ l := by exact_mod_cast Nat.sub_le l 1
  linarith [abs_nonneg α]

/-- The radial factors of the basis functions have the bounds `aᵢ ρ ^ k` on `[0, R]`. -/
theorem iteratedDerivBoundOn_basisFrameRadial {R : ℝ} (hR : 0 < R) (k : ModeKind) (l : ℕ)
    (α : ℝ) (i : Fin 3) :
    IteratedDerivBoundOn (fun r ↦ basisFrameRadial R k l α r i) (Icc 0 R)
      fun n ↦ basisRadialAmplitude k l α i * basisRadialRate R l α ^ n := by
  have hρ := basisRadialRate_nonneg hR l α
  have hj (m : ℕ) : ContDiff ℝ ∞ fun r : ℝ ↦ sphericalBesselJ m (α * (r / R)) :=
    (contDiff_sphericalBesselJ m).comp (by fun_prop)
  have hp : ContDiff ℝ ∞ fun r : ℝ ↦ (r / R) ^ (l - 1) := by fun_prop
  have hconst (c : ℝ) : IteratedDerivBoundOn (fun _ ↦ c) (Icc 0 R)
      fun n ↦ |c| * basisRadialRate R l α ^ n :=
    (iteratedDerivBoundOn_const c _).mono fun n ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ le_rfl hρ n) (abs_nonneg c)
  cases k with
  | meridional =>
    by_cases hα : α = 0
    · subst hα
      fin_cases i <;>
        simp only [basisFrameRadial, basisRadialAmplitude, ↓reduceIte,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · exact (hconst 1).mono fun n ↦ by rw [abs_one]
      · exact (hconst 1).mono fun n ↦ by rw [abs_one]
      · exact (hconst 0).mono fun n ↦ by simp
    · fin_cases i
      · simp only [basisFrameRadial, basisRadialAmplitude, hα, ↓reduceIte, Fin.zero_eta,
          Matrix.cons_val_zero, basisRadialProfile]
        have h1 := (bound_power hR l α).const_mul (l * besselBasisCoefficientA l α)
        have h2 := ((bound_bessel hR (l - 1) l α).add (hj _) (hj _)
          (bound_bessel hR (l + 1) l α)).const_mul
            (besselBasisCoefficientB l α * α / (2 * l + 1))
        have h3 := h1.add (contDiff_const.mul hp) (contDiff_const.mul ((hj _).add (hj _))) h2
        refine (h3.congr (by funext r; ring)).mono fun n ↦ le_of_eq (by ring)
      · simp only [basisFrameRadial, basisRadialAmplitude, hα, ↓reduceIte, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_zero, basisPolarProfile]
        have h1 := (bound_power hR l α).const_mul (besselBasisCoefficientA l α)
        have h2 := (((bound_bessel hR (l - 1) l α).const_mul ((l : ℝ) + 1)).add
          (contDiff_const.mul (hj _)) (contDiff_const.mul (hj _))
          ((bound_bessel hR (l + 1) l α).const_mul (-(l : ℝ)))).const_mul
            (besselBasisCoefficientB l α * α / ((2 * l + 1) * (l * (l + 1))))
        have h3 := h1.add (contDiff_const.mul hp)
          (contDiff_const.mul ((contDiff_const.mul (hj _)).add (contDiff_const.mul (hj _)))) h2
        refine (h3.congr (by funext r; ring)).mono fun n ↦ le_of_eq ?_
        rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ l + 1), Nat.abs_cast]
        ring
      · simp only [basisFrameRadial, basisRadialAmplitude, hα, ↓reduceIte,
          Fin.reduceFinMk, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        exact (hconst 0).mono fun n ↦ by simp
  | azimuthal =>
    fin_cases i
    · simp only [basisFrameRadial, basisRadialAmplitude, Fin.zero_eta, Matrix.cons_val_zero]
      exact (hconst 0).mono fun n ↦ by simp
    · simp only [basisFrameRadial, basisRadialAmplitude, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      exact (hconst 0).mono fun n ↦ by simp
    · simp only [basisFrameRadial, basisRadialAmplitude, Fin.reduceFinMk, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, basisAzimuthalProfile]
      exact ((bound_bessel hR l l α).const_mul _).mono fun n ↦ le_of_eq (by ring)

/-- The coefficient `∑ₙ qₘₙ ∫₀^π aᵢ a'ⱼ Θₙ sin θ` of the `m`th radial mode in the angular
integral of the compensation pairing. -/
def compensationRadialCoefficient {M L : ℕ} (Q : CompensationCoefficients M L) (k : ModeKind)
    (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) (m : Fin M) : ℝ :=
  ∑ n : Fin L,
    Q.coefficient (compensationSlot i j) m n * compensationAngularIntegral k l k' l' i j n

/-- The radial integrand of the compensation pairing as a combination of the radial modes. -/
theorem compensationRadialFunction_eq {M L : ℕ} (Q : CompensationCoefficients M L)
    (k : ModeKind) (l : ℕ) (α : ℝ) (k' : ModeKind) (l' : ℕ) (α' r : ℝ) :
    compensationRadialFunction Q k l α k' l' α' r =
      r ^ 2 * ∑ i, ∑ j, basisFrameRadial 32 k l α r i * basisFrameRadial 32 k' l' α' r j *
        ∑ m : Fin M, compensationRadialCoefficient Q k l k' l' i j m *
          compensationRadialMode (compensationSlot i j) m (π * r / 64) := by
  simp only [compensationRadialFunction, compensationRadialCoefficient, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  refine congrArg _ (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_)
  ring

end NavierStokes.Nonuniqueness.Ball
