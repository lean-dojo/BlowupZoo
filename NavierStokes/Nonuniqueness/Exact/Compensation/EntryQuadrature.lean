/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.Calculus
public import NavierStokes.Nonuniqueness.Exact.Compensation.EntryIntegral
public import Upstream.SymLean.Continuum.Quadrature.NewtonCotesSeven
public import NavierStokes.Nonuniqueness.Exact.Numerics.Quadrature
public import CAS.Analysis.SpecialFunctions.Trigonometric.MultipleAngle
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.SphericalBessel.DerivativeBounds

/-!
# The seven-point rule for an entry of the matrix (6.6)

## Motivation

The entries `⟨ψ_k, Q ψ_j⟩_Ω` of the matrix (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) are computed "using numerical integration", which in Section 7.2 (p. 66) is the composite
seven-point rule with a remainder in the eighth derivative. What does the rule give for an
entry, once the integral in the polar angle is taken in closed form?

## The idea

An entry is `2π ∫₀^{R₀}` of the smooth function `Expansion.radialFunction`. The composite
seven-point rule on `N` panels, that is on `6N` subintervals of width `h = R₀ / (6N)`, has error
at most `(3/2800) R₀ h⁸ C` for a bound `C` of the eighth derivative on `[0, R₀]`.

## Main results

* `TrigFamily.abs_iteratedDeriv_mode_mul_le` (scope: all families, all orders): the derivatives
  of a scaled function of a family, with the frequency `TrigFamily.frequency` of
  `Compensation/Calculus.lean`.
* `Expansion.termDerivBound`, `Expansion.abs_iteratedDeriv_radialFunction_le` (scope: all
  expansions, all Bessel parameters, all orders): the derivatives of the radial function from
  bounds of the derivatives of the radial factors, by Leibniz's rule.
* `radialFactorBound`, `abs_iteratedDeriv_basisFrameRadial_le` (scope: all radii, both
  families, all degrees and parameters, all orders): the derivatives of the radial factors of a
  Bessel field on `[-R₀, R₀]`, from the bounds of Section 7.5.
* `Expansion.abs_integral_ball_sub_composite_le` (scope: all expansions with radial Dirichlet
  families, all Bessel fields, all `N ≥ 1`): the pairing of two Bessel fields is within
  `2π (3/2800) R₀ h⁸ C` of `2π` times the composite rule of the radial function.
* `Expansion.radialFunctionDerivBound`, `Expansion.abs_iteratedDeriv_radialFunction_le_bound`,
  `Expansion.abs_integral_ball_sub_composite_le_bound`: the same with `C` in closed form.
* `Expansion.radialFunctionDerivNormBound`, `Expansion.radialFunctionDerivBound_le_normBound`,
  `Expansion.abs_integral_ball_sub_composite_le_normBound`: a larger `C` with no angular
  integral in it. Each angular integral is replaced by the product of the norms of the two
  angular factors.

## Relations

The rule and its remainder are `CAS.Continuum.newtonCotesSevenRule.norm_integral_sub_composite_le`
(staged for SymLean), the form of Section 7.2 that `Numerics/Quadrature.lean` states for two
variables. Leibniz's bound is `Numerics.leibniz_bound_of_le`, and the derivatives of the cosines
and sines are `CAS.Analysis.abs_iteratedDeriv_cos_mul_le`, `abs_iteratedDeriv_sin_mul_le`. The
radial factors are level 8's `basisFrameRadial`, and their bound is
`PDE.Analysis.SpecialFunctions.abs_iteratedDeriv_sphericalBesselJ_add_monomial_le` (staged),
which `Numerics/Bessel.lean` uses for the printed factors `U^Y`, `U^X`, `U^Z` at radius `1`.
The radial function is that of `EntryIntegral`. For the November data the pairing is an entry of
the matrices of `Ball/MatrixProblem.lean` (`November.evenMatrixQ_apply_radial`); the authors'
grid of `18,001` radial nodes is `N = 3000`.

## What stays open

The values of the radial function at the nodes are not in Lean for the November data, and the
closed form of `C` is a finite sum that is not evaluated: it contains the angular integrals and
the coefficients `A`, `B` of the Bessel fields. The larger bound `radialFunctionDerivNormBound`
contains no angular integral; it is not evaluated either. The bound uses the sharp form of
Section 7.5 (`1/√(2(l ∓ 1) + 1)` for each of the two Bessel terms), as the authors' code
does.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): (6.6), p. 63; Section 7.2, p. 66.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real CAS.Continuum
open PDE.Fluid.Stokes.Ball NavierStokes.Nonuniqueness.Ball PDE.Analysis.SpecialFunctions
open scoped RealInnerProductSpace ContDiff

namespace NavierStokes.Nonuniqueness.Exact

namespace TrigFamily

/-- The `k`-th derivative of `s ↦ f_n(w s)` is at most `(frequency · w)^k` in absolute value,
for `w ≥ 0`. The function is `cos(ω w s)` or `sin(ω w s)` with the frequency `ω` of
`TrigFamily.frequency`. -/
theorem abs_iteratedDeriv_mode_mul_le (f : TrigFamily) (n k : ℕ) {w : ℝ} (hw : 0 ≤ w) (t : ℝ) :
    |iteratedDeriv k (fun s ↦ f.mode n (w * s)) t| ≤ (f.frequency n * w) ^ k := by
  have hω : 0 ≤ f.frequency n * w := mul_nonneg (f.frequency_mem n).1 hw
  have h : (fun s ↦ f.mode n (w * s)) = fun s ↦
      cond f.isSin (Real.sin (f.frequency n * w * s)) (Real.cos (f.frequency n * w * s)) := by
    funext s
    simp only [f.mode_eq_cond n, mul_assoc]
  rw [h]
  cases f.isSin
  · exact CAS.Analysis.abs_iteratedDeriv_cos_mul_le k _ t hω
  · exact CAS.Analysis.abs_iteratedDeriv_sin_mul_le k _ t hω

end TrigFamily

/-! ### The radial factors of a Bessel field -/

/-- The bound of the `k`-th derivative of `r ↦ a j_m(κ r) + b j_n(κ r) + c r^p` on `|r| ≤ ρ`:
`|κ|ᵏ/√(2k+1) (|a|/√(2m+1) + |b|/√(2n+1)) + |c| p(p-1)⋯(p-k+1) ρ^(p-k)`. -/
def besselMonomialBound (k m n p : ℕ) (a b c κ ρ : ℝ) : ℝ :=
  |κ| ^ k / √(2 * k + 1) * (|a| / √(2 * m + 1) + |b| / √(2 * n + 1)) +
    |c| * (p.descFactorial k * ρ ^ (p - k))

/-- **Bounds of the derivatives of the radial factors of a Bessel field** on `[-R₀, R₀]`
(Section 7.5): for the `Y` modes the two factors `U^Y`, `U^X` in their regular form, for the `Z`
modes the factor `U^Z`, and for the zero mode the constants `1, 1, 0`. -/
def radialFactorBound (R₀ : ℝ) (kind : ModeKind) (l : ℕ) (α : ℝ) (i : Fin 3) (k : ℕ) : ℝ :=
  match kind with
  | .meridional =>
    if α = 0 then (if k = 0 then (![1, 1, 0] : Fin 3 → ℝ) i else 0)
    else (![
      besselMonomialBound k (l - 1) (l + 1) (l - 1)
        (besselBasisCoefficientB l α * α / (2 * l + 1))
        (besselBasisCoefficientB l α * α / (2 * l + 1))
        (l * besselBasisCoefficientA l α / R₀ ^ (l - 1)) (α / R₀) R₀,
      besselMonomialBound k (l - 1) (l + 1) (l - 1)
        (besselBasisCoefficientB l α * α / ((2 * l + 1) * (l * (l + 1))) * (l + 1))
        (-(besselBasisCoefficientB l α * α / ((2 * l + 1) * (l * (l + 1))) * l))
        (besselBasisCoefficientA l α / R₀ ^ (l - 1)) (α / R₀) R₀,
      0] : Fin 3 → ℝ) i
  | .azimuthal =>
    (![0, 0, besselMonomialBound k l 0 0 √(2 * α / π) 0 0 (α / R₀) R₀] : Fin 3 → ℝ) i

/-- **The derivatives of the radial factors are bounded by `radialFactorBound`** on
`[-R₀, R₀]`, for every order: the factors are combinations of two spherical Bessel functions of
`α r / R₀` and a power of `r`. -/
theorem abs_iteratedDeriv_basisFrameRadial_le {R₀ : ℝ} (hR₀ : 0 < R₀) (kind : ModeKind) (l : ℕ)
    (α : ℝ) (i : Fin 3) (k : ℕ) {r : ℝ} (hr : |r| ≤ R₀) :
    |iteratedDeriv k (fun s ↦ basisFrameRadial R₀ kind l α s i) r| ≤
      radialFactorBound R₀ kind l α i k := by
  have hR := hR₀.ne'
  have hzero : |iteratedDeriv k (fun _ : ℝ ↦ (0 : ℝ)) r| ≤ 0 := by
    rw [iteratedDeriv_const]
    split_ifs <;> simp
  cases kind with
  | meridional =>
    by_cases hα : α = 0
    · -- the zero mode: constant factors
      have hfun : (fun s ↦ basisFrameRadial R₀ .meridional l α s i) =
          fun _ ↦ (![1, 1, 0] : Fin 3 → ℝ) i := by
        funext s
        simp [basisFrameRadial, hα]
      rw [hfun, iteratedDeriv_const]
      simp only [radialFactorBound, hα, ↓reduceIte]
      split_ifs with hk
      · exact le_of_eq (abs_of_nonneg (by fin_cases i <;> simp))
      · simp
    · simp only [radialFactorBound, hα, ↓reduceIte]
      fin_cases i
      · have hfun : (fun s ↦ basisFrameRadial R₀ .meridional l α s 0) = fun s ↦
            besselBasisCoefficientB l α * α / (2 * l + 1) *
                sphericalBesselJ (l - 1) (α / R₀ * s) +
              besselBasisCoefficientB l α * α / (2 * l + 1) *
                sphericalBesselJ (l + 1) (α / R₀ * s) +
            l * besselBasisCoefficientA l α / R₀ ^ (l - 1) * s ^ (l - 1) := by
          funext s
          simp only [basisFrameRadial, hα, ↓reduceIte, Matrix.cons_val_zero, basisRadialProfile]
          rw [div_pow, show α * (s / R₀) = α / R₀ * s by ring]
          ring
        exact (congrArg (fun f ↦ |iteratedDeriv k f r|) hfun).trans_le
          (abs_iteratedDeriv_sphericalBesselJ_add_monomial_le k (l - 1) (l + 1) (l - 1) _ _ _
            (α / R₀) hr)
      · have hfun : (fun s ↦ basisFrameRadial R₀ .meridional l α s 1) = fun s ↦
            besselBasisCoefficientB l α * α / ((2 * l + 1) * (l * (l + 1))) * (l + 1) *
                sphericalBesselJ (l - 1) (α / R₀ * s) +
              -(besselBasisCoefficientB l α * α / ((2 * l + 1) * (l * (l + 1))) * l) *
                sphericalBesselJ (l + 1) (α / R₀ * s) +
            besselBasisCoefficientA l α / R₀ ^ (l - 1) * s ^ (l - 1) := by
          funext s
          simp only [basisFrameRadial, hα, ↓reduceIte, Matrix.cons_val_one,
            Matrix.cons_val_zero, basisPolarProfile]
          rw [div_pow, show α * (s / R₀) = α / R₀ * s by ring]
          ring
        exact (congrArg (fun f ↦ |iteratedDeriv k f r|) hfun).trans_le
          (abs_iteratedDeriv_sphericalBesselJ_add_monomial_le k (l - 1) (l + 1) (l - 1) _ _ _
            (α / R₀) hr)
      · have hfun : (fun s ↦ basisFrameRadial R₀ .meridional l α s 2) = fun _ ↦ (0 : ℝ) := by
          funext s
          simp [basisFrameRadial, hα]
        exact (congrArg (fun f ↦ |iteratedDeriv k f r|) hfun).trans_le hzero
  | azimuthal =>
    simp only [radialFactorBound]
    fin_cases i
    · have hfun : (fun s ↦ basisFrameRadial R₀ .azimuthal l α s 0) = fun _ ↦ (0 : ℝ) := by
        funext s
        simp [basisFrameRadial]
      exact (congrArg (fun f ↦ |iteratedDeriv k f r|) hfun).trans_le hzero
    · have hfun : (fun s ↦ basisFrameRadial R₀ .azimuthal l α s 1) = fun _ ↦ (0 : ℝ) := by
        funext s
        simp [basisFrameRadial]
      exact (congrArg (fun f ↦ |iteratedDeriv k f r|) hfun).trans_le hzero
    · have hfun : (fun s ↦ basisFrameRadial R₀ .azimuthal l α s 2) = fun s ↦
          √(2 * α / π) * sphericalBesselJ l (α / R₀ * s) +
            0 * sphericalBesselJ 0 (α / R₀ * s) + 0 * s ^ 0 := by
        funext s
        simp only [basisFrameRadial, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          basisAzimuthalProfile]
        rw [show α * (s / R₀) = α / R₀ * s by ring]
        ring
      exact (congrArg (fun f ↦ |iteratedDeriv k f r|) hfun).trans_le
        (abs_iteratedDeriv_sphericalBesselJ_add_monomial_le k l 0 0 _ _ _ (α / R₀) hr)

/-- The bound `besselMonomialBound` is not negative on a nonnegative radius. -/
theorem besselMonomialBound_nonneg (k m n p : ℕ) (a b c κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ besselMonomialBound k m n p a b c κ ρ := by
  unfold besselMonomialBound
  positivity

/-- The bounds of the radial factors are not negative. -/
theorem radialFactorBound_nonneg {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (kind : ModeKind) (l : ℕ) (α : ℝ)
    (i : Fin 3) (k : ℕ) : 0 ≤ radialFactorBound R₀ kind l α i k := by
  cases kind with
  | meridional =>
    by_cases hα : α = 0
    · simp only [radialFactorBound, hα, ↓reduceIte]
      split_ifs
      · fin_cases i <;> simp
      · exact le_rfl
    · simp only [radialFactorBound, hα, ↓reduceIte]
      fin_cases i
      · exact besselMonomialBound_nonneg _ _ _ _ _ _ _ _ hR₀
      · exact besselMonomialBound_nonneg _ _ _ _ _ _ _ _ hR₀
      · simp
  | azimuthal =>
    simp only [radialFactorBound]
    fin_cases i
    · simp
    · simp
    · exact besselMonomialBound_nonneg _ _ _ _ _ _ _ _ hR₀

end NavierStokes.Nonuniqueness.Exact

namespace NavierStokes.Nonuniqueness.Exact.Expansion

variable {M L : ℕ} (Q : Expansion M L)


/-- The bound of the `N`-th derivative of one term `r² Rᵢ(r) R'ⱼ(r) f_m(π r / 2R₀)` of the radial
function, by Leibniz's rule: the sum over the ways `p` to distribute `N` derivatives among the
four factors of the multinomial coefficient times the bounds of the factors. -/
def termDerivBound (R₀ : ℝ) (N : ℕ) (B B' : ℕ → ℝ) (freq : ℝ) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Fin 4)).sym N, ((p : Multiset (Fin 4)).countPerms : ℝ) *
    (((2 : ℕ).descFactorial ((p : Multiset (Fin 4)).count 0) : ℝ) *
        R₀ ^ (2 - (p : Multiset (Fin 4)).count 0) *
      B ((p : Multiset (Fin 4)).count 1) * B' ((p : Multiset (Fin 4)).count 2) *
      freq ^ (p : Multiset (Fin 4)).count 3)

/-- **A bound of the derivatives of the radial function** (the form `F_t(f₁, …, f_m)` of
Section 7.2). Let `|r| ≤ R₀`, and let `B i b`, `B' j b` bound the derivatives of order `b ≤ N`
of the radial factors `Rᵢ`, `R'ⱼ` of the two Bessel fields at `r`. Then the `N`-th derivative of
the radial function at `r` is at most

`∑ᵢⱼ ∑ₘₙ |q_{mn}| |I_{ij,n}| termDerivBound R₀ N (B i) (B' j) (frequency_m · π / 2R₀)`. -/
theorem abs_iteratedDeriv_radialFunction_le {R₀ : ℝ} (hR₀ : 0 < R₀) (k : ModeKind) (l : ℕ)
    (α : ℝ) (k' : ModeKind) (l' : ℕ) (α' : ℝ) (N : ℕ) {r : ℝ} (hr : |r| ≤ R₀)
    {B B' : Fin 3 → ℕ → ℝ}
    (hB : ∀ i, ∀ b ≤ N, |iteratedDeriv b (fun s ↦ basisFrameRadial R₀ k l α s i) r| ≤ B i b)
    (hB' : ∀ j, ∀ b ≤ N,
      |iteratedDeriv b (fun s ↦ basisFrameRadial R₀ k' l' α' s j) r| ≤ B' j b) :
    |iteratedDeriv N (Q.radialFunction R₀ k l α k' l' α') r| ≤
      ∑ i, ∑ j, ∑ m : Fin M, ∑ n : Fin L,
        |Q.coefficient (compensationSlot i j) m n| * |Q.angularIntegral k l k' l' i j n| *
          termDerivBound R₀ N (B i) (B' j)
            ((Q.radial (compensationSlot i j)).frequency m * (π / (2 * R₀))) := by
  classical
  set w := π / (2 * R₀) with hw
  have hw0 : 0 ≤ w := by positivity
  -- the four factors of a term, and its coefficient
  set F : Fin 3 × Fin 3 × Fin M × Fin L → Fin 4 → ℝ → ℝ := fun p ↦
    ![fun s ↦ s ^ 2, fun s ↦ basisFrameRadial R₀ k l α s p.1,
      fun s ↦ basisFrameRadial R₀ k' l' α' s p.2.1,
      fun s ↦ (Q.radial (compensationSlot p.1 p.2.1)).mode p.2.2.1 (w * s)] with hF
  set c : Fin 3 × Fin 3 × Fin M × Fin L → ℝ := fun p ↦
    Q.coefficient (compensationSlot p.1 p.2.1) p.2.2.1 p.2.2.2 *
      Q.angularIntegral k l k' l' p.1 p.2.1 p.2.2.2 with hc
  have hfun : Q.radialFunction R₀ k l α k' l' α' =
      fun s ↦ ∑ p, c p * ∏ q : Fin 4, F p q s := by
    funext s
    simp only [radialFunction, Fintype.sum_prod_type, Fin.prod_univ_four, hF, hc,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show π * s / (2 * R₀) = w * s by rw [hw]; ring]
    ring
  have hsmooth (p : Fin 3 × Fin 3 × Fin M × Fin L) (q : Fin 4) : ContDiff ℝ N (F p q) := by
    fin_cases q
    · exact contDiff_id.pow 2
    · exact (contDiff_basisFrameRadial R₀ k l α p.1).of_le (by simp)
    · exact (contDiff_basisFrameRadial R₀ k' l' α' p.2.1).of_le (by simp)
    · exact (((Q.radial _).contDiff_mode _).comp (contDiff_const.mul contDiff_id)).of_le
        (by simp)
  have hprod (p : Fin 3 × Fin 3 × Fin M × Fin L) :
      ContDiff ℝ N fun s ↦ ∏ q : Fin 4, F p q s :=
    contDiff_prod fun q _ ↦ hsmooth p q
  rw [hfun, iteratedDeriv_fun_sum fun p _ ↦ (contDiff_const.mul (hprod p)).contDiffAt]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun m _ ↦
    Finset.sum_le_sum fun n _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, abs_mul, hc, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- Leibniz's rule for the four factors
  set Bd : Fin 4 → ℕ → ℝ :=
    ![fun a ↦ ((2 : ℕ).descFactorial a : ℝ) * R₀ ^ (2 - a), B i, B' j,
      fun a ↦ ((Q.radial (compensationSlot i j)).frequency m * w) ^ a] with hBd
  have hbound : ∀ q ∈ (Finset.univ : Finset (Fin 4)), ∀ a ≤ N,
      |iteratedDeriv a (F (i, j, m, n) q) r| ≤ Bd q a := by
    intro q _ a ha
    fin_cases q
    · change |iteratedDeriv a (fun s : ℝ ↦ s ^ 2) r| ≤
        ((2 : ℕ).descFactorial a : ℝ) * R₀ ^ (2 - a)
      rw [iteratedDeriv_pow, abs_mul, Nat.abs_cast, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg r) hr _) (Nat.cast_nonneg _)
    · exact hB i a ha
    · exact hB' j a ha
    · exact (Q.radial (compensationSlot i j)).abs_iteratedDeriv_mode_mul_le m a hw0 r
  have h := Numerics.leibniz_bound_of_le (u := Finset.univ) (f := F (i, j, m, n)) (n := N)
    (fun q _ ↦ hsmooth _ q) (x := r) (B := Bd) hbound
  refine h.trans (le_of_eq ?_)
  rw [termDerivBound]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fin.prod_univ_four, hBd]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]


/-- **An entry of (6.6) by the seven-point rule of Section 7.2.** Let `C` bound the eighth
derivative of the radial function on `[0, R₀]`. Then the pairing of two Bessel fields through
the expansion differs from `2π` times the composite seven-point rule of the radial function on
`N` panels by at most `2π (3/2800) R₀ h⁸ C` with `h = R₀ / (6N)`. -/
theorem abs_integral_ball_sub_composite_le (h : Q.RadialDirichlet) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {k k' : ModeKind} {l l' : ℕ} {α α' : ℝ} (hk : BasisParameters k l α)
    (hk' : BasisParameters k' l' α') {N : ℕ} (hN : 0 < N) {C : ℝ}
    (hC : ∀ r ∈ Icc (0 : ℝ) R₀, |iteratedDeriv 8 (Q.radialFunction R₀ k l α k' l' α') r| ≤ C) :
    |(∫ x in ball (0 : ℝ^3) R₀, ⟪besselBasis R₀ k l α x,
          Q.operator R₀ x (besselBasis R₀ k' l' α' x)⟫) -
        2 * π * uniformCompositeValue newtonCotesSevenRule
          (Q.radialFunction R₀ k l α k' l' α') N 0 R₀| ≤
      2 * π * (3 / 2800 * R₀ * (R₀ / (6 * N)) ^ 8 * C) := by
  have hsmooth : ContDiff ℝ 8 (Q.radialFunction R₀ k l α k' l' α') :=
    (Q.contDiff_radialFunction R₀ k l α k' l' α').of_le (by simp)
  have hrule := newtonCotesSevenRule.norm_integral_sub_composite_le hR₀ hN hsmooth.contDiffOn
    (C := C) fun r hr ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hR₀) hsmooth.contDiffAt hr,
        Real.norm_eq_abs]
      exact hC r hr
  rw [Real.norm_eq_abs, sub_zero] at hrule
  rw [Q.integral_ball_inner_besselBasis_operator_eq_radial h hR₀ hk hk', ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  exact mul_le_mul_of_nonneg_left hrule (by positivity)

/-- The bound of the `N`-th derivative of the radial function on `[-R₀, R₀]`, with the bounds
`radialFactorBound` of the radial factors: a finite sum in the coefficients of the expansion,
the angular integrals, the Bessel parameters and `R₀`. -/
def radialFunctionDerivBound (R₀ : ℝ) (k : ModeKind) (l : ℕ) (α : ℝ) (k' : ModeKind) (l' : ℕ)
    (α' : ℝ) (N : ℕ) : ℝ :=
  ∑ i, ∑ j, ∑ m : Fin M, ∑ n : Fin L,
    |Q.coefficient (compensationSlot i j) m n| * |Q.angularIntegral k l k' l' i j n| *
      termDerivBound R₀ N (radialFactorBound R₀ k l α i) (radialFactorBound R₀ k' l' α' j)
        ((Q.radial (compensationSlot i j)).frequency m * (π / (2 * R₀)))

/-- **The derivatives of the radial function, with no hypothesis**: on `[-R₀, R₀]` the `N`-th
derivative is at most `radialFunctionDerivBound`. -/
theorem abs_iteratedDeriv_radialFunction_le_bound {R₀ : ℝ} (hR₀ : 0 < R₀) (k : ModeKind)
    (l : ℕ) (α : ℝ) (k' : ModeKind) (l' : ℕ) (α' : ℝ) (N : ℕ) {r : ℝ} (hr : |r| ≤ R₀) :
    |iteratedDeriv N (Q.radialFunction R₀ k l α k' l' α') r| ≤
      Q.radialFunctionDerivBound R₀ k l α k' l' α' N :=
  Q.abs_iteratedDeriv_radialFunction_le hR₀ k l α k' l' α' N hr
    (fun i b _ ↦ abs_iteratedDeriv_basisFrameRadial_le hR₀ k l α i b hr)
    (fun j b _ ↦ abs_iteratedDeriv_basisFrameRadial_le hR₀ k' l' α' j b hr)

/-- **An entry of (6.6) by the seven-point rule, with its remainder in closed form.** The
pairing of two Bessel fields through the expansion differs from `2π` times the composite
seven-point rule of the radial function on `N` panels by at most
`2π (3/2800) R₀ h⁸ radialFunctionDerivBound(8)` with `h = R₀ / (6N)`. -/
theorem abs_integral_ball_sub_composite_le_bound (h : Q.RadialDirichlet) {R₀ : ℝ}
    (hR₀ : 0 < R₀) {k k' : ModeKind} {l l' : ℕ} {α α' : ℝ} (hk : BasisParameters k l α)
    (hk' : BasisParameters k' l' α') {N : ℕ} (hN : 0 < N) :
    |(∫ x in ball (0 : ℝ^3) R₀, ⟪besselBasis R₀ k l α x,
          Q.operator R₀ x (besselBasis R₀ k' l' α' x)⟫) -
        2 * π * uniformCompositeValue newtonCotesSevenRule
          (Q.radialFunction R₀ k l α k' l' α') N 0 R₀| ≤
      2 * π * (3 / 2800 * R₀ * (R₀ / (6 * N)) ^ 8 *
        Q.radialFunctionDerivBound R₀ k l α k' l' α' 8) :=
  Q.abs_integral_ball_sub_composite_le h hR₀ hk hk' hN fun r hr ↦
    Q.abs_iteratedDeriv_radialFunction_le_bound hR₀ k l α k' l' α' 8
      (abs_le.mpr ⟨by linarith [hr.1], hr.2⟩)

/-- The bound of a term is not negative when the bounds of its factors are not. -/
theorem termDerivBound_nonneg {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (N : ℕ) {B B' : ℕ → ℝ} (hB : ∀ a, 0 ≤ B a)
    (hB' : ∀ a, 0 ≤ B' a) {freq : ℝ} (hfreq : 0 ≤ freq) : 0 ≤ termDerivBound R₀ N B B' freq := by
  unfold termDerivBound
  refine Finset.sum_nonneg fun p _ ↦ ?_
  have h1 := hB ((p : Multiset (Fin 4)).count 1)
  have h2 := hB' ((p : Multiset (Fin 4)).count 2)
  positivity

/-- A bound of the `N`-th derivative of the radial function on `[-R₀, R₀]` with no angular
integral in it: `radialFunctionDerivBound` with every angular integral replaced by the product
of the norms of the two angular factors in `L²(sin θ dθ)`. It is a finite sum in the
coefficients of the expansion, the Bessel parameters, the degrees and `R₀`. -/
def radialFunctionDerivNormBound (R₀ : ℝ) (k : ModeKind) (l : ℕ) (α : ℝ) (k' : ModeKind) (l' : ℕ)
    (α' : ℝ) (N : ℕ) : ℝ :=
  ∑ i, ∑ j, ∑ m : Fin M,
    (∑ n : Fin L, |Q.coefficient (compensationSlot i j) m n|) *
      (√(massAngularIntegral k l k l i) * √(massAngularIntegral k' l' k' l' j)) *
      termDerivBound R₀ N (radialFactorBound R₀ k l α i) (radialFactorBound R₀ k' l' α' j)
        ((Q.radial (compensationSlot i j)).frequency m * (π / (2 * R₀)))

/-- The bound with the angular integrals is at most the bound with the norms of the angular
factors (`abs_angularIntegral_le_sqrt_mul_sqrt`). -/
theorem radialFunctionDerivBound_le_normBound {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (k : ModeKind) (l : ℕ)
    (α : ℝ) (k' : ModeKind) (l' : ℕ) (α' : ℝ) (N : ℕ) :
    Q.radialFunctionDerivBound R₀ k l α k' l' α' N ≤
      Q.radialFunctionDerivNormBound R₀ k l α k' l' α' N := by
  unfold radialFunctionDerivBound radialFunctionDerivNormBound
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
  have hT : 0 ≤ termDerivBound R₀ N (radialFactorBound R₀ k l α i)
      (radialFactorBound R₀ k' l' α' j)
      ((Q.radial (compensationSlot i j)).frequency m * (π / (2 * R₀))) :=
    termDerivBound_nonneg hR₀ N (radialFactorBound_nonneg hR₀ k l α i)
      (radialFactorBound_nonneg hR₀ k' l' α' j)
      (mul_nonneg ((Q.radial _).frequency_mem m).1 (by positivity))
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Q.abs_angularIntegral_le_sqrt_mul_sqrt k l k' l' i j n) (abs_nonneg _)) hT

/-- **An entry of (6.6) by the seven-point rule, with a remainder that needs no angular
integral.** The pairing of two Bessel fields through the expansion differs from `2π` times the
composite seven-point rule of the radial function on `N` panels by at most
`2π (3/2800) R₀ h⁸ radialFunctionDerivNormBound(8)` with `h = R₀ / (6N)`. -/
theorem abs_integral_ball_sub_composite_le_normBound (h : Q.RadialDirichlet) {R₀ : ℝ}
    (hR₀ : 0 < R₀) {k k' : ModeKind} {l l' : ℕ} {α α' : ℝ} (hk : BasisParameters k l α)
    (hk' : BasisParameters k' l' α') {N : ℕ} (hN : 0 < N) :
    |(∫ x in ball (0 : ℝ^3) R₀, ⟪besselBasis R₀ k l α x,
          Q.operator R₀ x (besselBasis R₀ k' l' α' x)⟫) -
        2 * π * uniformCompositeValue newtonCotesSevenRule
          (Q.radialFunction R₀ k l α k' l' α') N 0 R₀| ≤
      2 * π * (3 / 2800 * R₀ * (R₀ / (6 * N)) ^ 8 *
        Q.radialFunctionDerivNormBound R₀ k l α k' l' α' 8) := by
  refine (Q.abs_integral_ball_sub_composite_le_bound h hR₀ hk hk' hN).trans ?_
  have hc : (0 : ℝ) ≤ 3 / 2800 * R₀ * (R₀ / (6 * N)) ^ 8 := by positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Q.radialFunctionDerivBound_le_normBound hR₀.le k l α k' l' α' 8) hc) (by positivity)

end NavierStokes.Nonuniqueness.Exact.Expansion
