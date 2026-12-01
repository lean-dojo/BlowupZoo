/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.Quadrature
public import NavierStokes.Nonuniqueness.Ball.ApproximateEigenfunctions
public import NavierStokes.Nonuniqueness.Ball.QMatrix.RemainderBounds

/-!
# The radial integrand of the Gram matrix of compensated combinations

The Gram matrices of the fields `Q ψ̄_j` pair two compensated combinations of the ball basis
functions, `∫_{B(0,32)} ⟪Q ψ, Q ψ'⟫`. A combination `ψ = ∑ₐ wₐ besselBasis 32 kₐ lₐ αₐ` has the
meridian frame coefficients `∑ₐ wₐ Rₐⱼ(r) Sₐⱼ(θ)` (`combinationFrame`, `oddCombinationFrame`,
`evenCombinationFrame`), and the pairing is a radial integral (`integral_ball_gram_combination_eq`):
`∫_{B(0,32)} ⟪Q ψ, Q ψ'⟫ = 2π ∫₀³² f` with `f(r) = r² ∫₀^π ∑ᵢ (∑ⱼ Qᵢⱼ cⱼ) (∑ₖ Qᵢₖ dₖ) sin θ`
(`gramRadialFunction`).

Inside the ball the compensation matrix is its trigonometric expansion without the cutoff at
radius `32` (`gramMatrix`, `sphericalMatrix_eq_gramMatrix`), and `f` is defined with this
expansion, so that it is smooth on the whole line. Row `i` of `Q c` is the finite sum over
`p = (m, j, a, n)` of the radial factors `wₐ qₘₙ Rₐⱼ(r) ρₘ(π r / 64)` times the angular factors
`Sₐⱼ(θ) Θₙ(θ)` (`sum_gramMatrix_mul_combinationFrame`). The angular integral of the product of
two rows therefore separates into radial factors times the constant angular integrals of the
terms (`gramRadialFunction_combination_eq`), and `f` is smooth
(`contDiff_gramRadialFunction_combination`).

By the Cauchy-Schwarz inequality for `sin θ dθ` (`abs_integral_mul_mul_sin_le`) and `|Θₙ| ≤ 1`
the angular integrals of the terms are at most the products of the norms `‖Sₐⱼ‖` of the angular
factors of the basis functions (`abs_gramAngularIntegral_le`), with
`‖S_l‖² = 2 / (2l + 1)` and `‖S_l'‖² = 2 l (l + 1) / (2l + 1)`, both at most `l + 1`
(`angularNormSq_le`). They enter the amplitude `∑ₐ |wₐ| ∑ⱼ aₐⱼ ‖Sₐⱼ‖` of a combination, with the
amplitudes `aₐⱼ` of the derivative bounds of the radial factors (`gramAmplitude`), at most
`∑ₐ |wₐ| (∑ⱼ aₐⱼ) √(lₐ + 1)` (`gramAmplitude_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory Set Metric Real Finset
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical PDE.Analysis
open CAS.Analysis
open PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball NavierStokes.SpectralProfile
open scoped RealInnerProductSpace ContDiff

/-! ### The integrand -/

/-- The compensation matrix in the spherical frame without the cutoff at radius `32`: its
entries are the finite trigonometric expansions at `π r / 64` for every `r`. -/
def gramMatrix {M L : ℕ} (Q : CompensationCoefficients M L) (r θ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  symmetricMatrixFromSix fun s ↦ Q.normalizedEntry s (π * r / 64) θ

/-- Inside the ball of radius `32` the compensation matrix is the matrix without cutoff. -/
theorem sphericalMatrix_eq_gramMatrix {M L : ℕ} (Q : CompensationCoefficients M L) {r : ℝ}
    (hr : r ≤ 32) (θ : ℝ) : Q.sphericalMatrix r θ = gramMatrix Q r θ := by
  simp only [CompensationCoefficients.sphericalMatrix, CompensationCoefficients.sphericalEntry, hr,
    ↓reduceIte, gramMatrix]

/-- The radial integrand `r² ∫₀^π ∑ᵢ (∑ⱼ Qᵢⱼ cⱼ) (∑ₖ Qᵢₖ dₖ) sin θ` of the pairing `⟪Q u, Q v⟫`
of two fields with meridian frame coefficients `c`, `d`, with the matrix without cutoff. -/
def gramRadialFunction {M L : ℕ} (Q : CompensationCoefficients M L)
    (c d : ℝ → ℝ → Fin 3 → ℝ) (r : ℝ) : ℝ :=
  r ^ 2 * ∫ θ in (0 : ℝ)..π, (∑ i, (∑ j, gramMatrix Q r θ i j * c r θ j) *
    (∑ k, gramMatrix Q r θ i k * d r θ k)) * sin θ

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The meridian frame coefficients `∑ₐ wₐ Rₐⱼ(r) Sₐⱼ(θ)` of the combination
`∑ₐ wₐ besselBasis 32 kₐ lₐ αₐ`. -/
def combinationFrame (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (r θ : ℝ) (j : Fin 3) : ℝ :=
  ∑ a, w a * (basisFrameRadial 32 (k a) (l a) (α a) r j * basisFrameAngular (k a) (l a) θ j)

/-- The meridian frame coefficients of the odd combination `oddBasisCombination w α`. -/
def oddCombinationFrame (w α : Fin 1260 → ℝ) : ℝ → ℝ → Fin 3 → ℝ :=
  combinationFrame (fun i ↦ (oddMode i).kind) (fun i ↦ (oddMode i).degree) α w

/-- The meridian frame coefficients of the even combination `evenBasisCombination w α`. -/
def evenCombinationFrame (w α : Fin 1257 → ℝ) : ℝ → ℝ → Fin 3 → ℝ :=
  combinationFrame (fun i ↦ (evenMode i).kind) (fun i ↦ (evenMode i).degree) α w

/-! ### The ball integral -/

/-- A combination of basis functions is the frame combination of its coefficients at every
meridian point off the origin. -/
theorem combination_point_eq_frame {k : ι → ModeKind} {l : ι → ℕ} {α : ι → ℝ}
    (hP : ∀ a, BasisParameters (k a) (l a) (α a)) (w : ι → ℝ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    ∑ a, w a • besselBasis 32 (k a) (l a) (α a) (point r θ 0) =
      ∑ j, combinationFrame k l α w r θ j • frame θ 0 j := by
  simp only [besselBasis_point_eq_frame (by norm_num : (32 : ℝ) ≠ 0) (hP _) hr θ,
    combinationFrame, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

/-- Combinations of basis functions are equivariant under the rotations about the axis. -/
theorem isEquivariantUnderAxisRotation_combination (k : ι → ModeKind) (l : ι → ℕ)
    (α w : ι → ℝ) :
    IsEquivariantUnderAxisRotation fun x ↦ ∑ a, w a • besselBasis 32 (k a) (l a) (α a) x := by
  intro φ x
  have h (a : ι) := besselBasis_isEquivariantUnderAxisRotation 32 (k a) (l a) (α a) φ x
  simp only [h]
  rw [← coe_axialRotation, map_sum]
  simp only [map_smul]

/-- Combinations of basis functions are continuous. -/
theorem continuous_combination (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) :
    Continuous fun x ↦ ∑ a, w a • besselBasis 32 (k a) (l a) (α a) x := by
  refine continuous_finsetSum _ fun a _ ↦ ?_
  exact (continuous_besselBasis 32 (k a) (l a) (α a)).const_smul (w a)

/-- **The Gram entries as radial integrals.** For two combinations of basis functions,
`∫_{B(0,32)} ⟪Q ψ, Q ψ'⟫ = 2π ∫₀³² gramRadialFunction`. -/
theorem integral_ball_gram_combination_eq {M L : ℕ} (Q : CompensationCoefficients M L)
    {k : ι → ModeKind} {l : ι → ℕ} {α : ι → ℝ} (hP : ∀ a, BasisParameters (k a) (l a) (α a))
    (w : ι → ℝ) {k' : κ → ModeKind} {l' : κ → ℕ} {α' : κ → ℝ}
    (hP' : ∀ b, BasisParameters (k' b) (l' b) (α' b)) (w' : κ → ℝ) :
    ∫ x in ball (0 : ℝ^3) 32,
      ⟪Q.cartesianOperator x (∑ a, w a • besselBasis 32 (k a) (l a) (α a) x),
        Q.cartesianOperator x (∑ b, w' b • besselBasis 32 (k' b) (l' b) (α' b) x)⟫ =
      2 * π * ∫ r in (0 : ℝ)..32,
        gramRadialFunction Q (combinationFrame k l α w) (combinationFrame k' l' α' w') r := by
  rw [integral_ball_inner_cartesianOperator_cartesianOperator_eq_frame Q (by norm_num)
    (isEquivariantUnderAxisRotation_combination k l α w)
    (isEquivariantUnderAxisRotation_combination k' l' α' w')
    (integrableOn_inner_cartesianOperator_cartesianOperator Q (continuous_combination k l α w)
      (continuous_combination k' l' α' w') 32)
    (combinationFrame k l α w) (combinationFrame k' l' α' w')
    (fun r hr θ _ ↦ combination_point_eq_frame hP w hr.1.ne' θ)
    (fun r hr θ _ ↦ combination_point_eq_frame hP' w' hr.1.ne' θ)]
  congr 1
  refine intervalIntegral_congr_Ioo (by norm_num) fun r hr ↦ ?_
  simp only [gramRadialFunction, sphericalMatrix_eq_gramMatrix Q hr.2.le]

/-! ### Separation of the angular integral -/

/-- The integral of a product of two finite separated sums against `sin θ` on `(0, π)`. -/
theorem integral_sum_mul_sum_mul_sin {T T' : Type*} [Fintype T] [Fintype T'] (u : T → ℝ)
    (φ : T → ℝ → ℝ) (v : T' → ℝ) (ψ : T' → ℝ → ℝ) (hφ : ∀ t, Continuous (φ t))
    (hψ : ∀ t, Continuous (ψ t)) :
    ∫ θ in (0 : ℝ)..π, (∑ t, u t * φ t θ) * (∑ t', v t' * ψ t' θ) * sin θ =
      ∑ t, ∑ t', u t * v t' * ∫ θ in (0 : ℝ)..π, φ t θ * ψ t' θ * sin θ := by
  have hpt (θ : ℝ) : (∑ t, u t * φ t θ) * (∑ t', v t' * ψ t' θ) * sin θ =
      ∑ t, ∑ t', u t * v t' * (φ t θ * ψ t' θ * sin θ) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t' _ ↦ ?_
    ring
  have hc (t : T) (t' : T') : Continuous fun θ ↦ φ t θ * ψ t' θ * sin θ :=
    ((hφ t).mul (hψ t')).mul continuous_sin
  simp only [hpt]
  rw [intervalIntegral.integral_finsetSum fun t _ ↦
    (continuous_finsetSum _ fun t' _ ↦ (hc t t').const_mul _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun t' _ ↦
    ((hc t t').const_mul _).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun t' _ ↦ intervalIntegral.integral_const_mul _ _

/-- The radial factor `wₐ qₘₙ Rₐⱼ(r) ρₘ(π r / 64)` of the term `p = (m, j, a, n)` of row `i` of
`Q c`, with the stored entry at row `i`, column `j`. -/
def gramRadialTerm {M L : ℕ} (Q : CompensationCoefficients M L) (k : ι → ModeKind)
    (l : ι → ℕ) (α w : ι → ℝ) (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L) (r : ℝ) : ℝ :=
  w p.2.2.1 * Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2 *
    (basisFrameRadial 32 (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) r p.2.1 *
      compensationRadialMode (compensationSlot i p.2.1) p.1 (π * r / 64))

/-- The angular factor `Sₐⱼ(θ) Θₙ(θ)` of the term `p = (m, j, a, n)` of row `i` of `Q c`. -/
def gramAngularTerm {M L : ℕ} (k : ι → ModeKind) (l : ι → ℕ) (i : Fin 3)
    (p : Fin M × Fin 3 × ι × Fin L) (θ : ℝ) : ℝ :=
  basisFrameAngular (k p.2.2.1) (l p.2.2.1) θ p.2.1 *
    compensationAngularMode (compensationSlot i p.2.1) p.2.2.2 θ

/-- The angular integral `∫₀^π Sₐⱼ Θₙ S'_bₖ Θₙ' sin θ` of the terms `p`, `p'` of row `i`. -/
def gramAngularIntegral {M L : ℕ} (k : ι → ModeKind) (l : ι → ℕ) (k' : κ → ModeKind)
    (l' : κ → ℕ) (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L)
    (p' : Fin M × Fin 3 × κ × Fin L) : ℝ :=
  ∫ θ in (0 : ℝ)..π, gramAngularTerm k l i p θ * gramAngularTerm k' l' i p' θ * sin θ

omit [Fintype ι] in
/-- The angular factors of the terms are continuous. -/
theorem continuous_gramAngularTerm {M L : ℕ} (k : ι → ModeKind) (l : ι → ℕ) (i : Fin 3)
    (p : Fin M × Fin 3 × ι × Fin L) : Continuous (gramAngularTerm k l i p) :=
  (continuous_basisFrameAngular _ _ _).mul (contDiff_compensationAngularMode _ _).continuous

omit [Fintype ι] in
/-- The radial factors of the terms are smooth. -/
theorem contDiff_gramRadialTerm {M L : ℕ} (Q : CompensationCoefficients M L)
    (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L) :
    ContDiff ℝ ∞ (gramRadialTerm Q k l α w i p) := by
  unfold gramRadialTerm
  exact contDiff_const.mul ((contDiff_basisFrameRadial _ _ _ _ _).mul
    ((contDiff_compensationRadialMode _ _).comp (by fun_prop)))

/-- Row `i` of `Q c` for the frame coefficients of a combination, as a finite sum of radial
factors times angular factors. -/
theorem sum_gramMatrix_mul_combinationFrame {M L : ℕ} (Q : CompensationCoefficients M L)
    (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (i : Fin 3) (r θ : ℝ) :
    ∑ j, gramMatrix Q r θ i j * combinationFrame k l α w r θ j =
      ∑ p : Fin M × Fin 3 × ι × Fin L,
        gramRadialTerm Q k l α w i p r * gramAngularTerm k l i p θ := by
  simp only [gramMatrix, symmetricMatrixFromSix_apply, CompensationCoefficients.normalizedEntry,
    combinationFrame, Fintype.sum_prod_type, gramRadialTerm, gramAngularTerm, Finset.sum_mul,
    Finset.mul_sum]
  refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- **Separation of the Gram integrand.** The radial integrand of two combinations is
`r² ∑ᵢ ∑_{p, p'} uᵢₚ(r) vᵢₚ'(r) Iᵢₚₚ'` with the radial factors `gramRadialTerm` and the angular
integrals `gramAngularIntegral`. -/
theorem gramRadialFunction_combination_eq {M L : ℕ} (Q : CompensationCoefficients M L)
    (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (k' : κ → ModeKind) (l' : κ → ℕ)
    (α' w' : κ → ℝ) (r : ℝ) :
    gramRadialFunction Q (combinationFrame k l α w) (combinationFrame k' l' α' w') r =
      r ^ 2 * ∑ i, ∑ p : Fin M × Fin 3 × ι × Fin L, ∑ p' : Fin M × Fin 3 × κ × Fin L,
        gramRadialTerm Q k l α w i p r * gramRadialTerm Q k' l' α' w' i p' r *
          gramAngularIntegral k l k' l' i p p' := by
  unfold gramRadialFunction
  congr 1
  have hpt (θ : ℝ) : (∑ i, (∑ j, gramMatrix Q r θ i j * combinationFrame k l α w r θ j) *
      (∑ j, gramMatrix Q r θ i j * combinationFrame k' l' α' w' r θ j)) * sin θ =
      ∑ i, (∑ p : Fin M × Fin 3 × ι × Fin L,
        gramRadialTerm Q k l α w i p r * gramAngularTerm k l i p θ) *
        (∑ p' : Fin M × Fin 3 × κ × Fin L,
          gramRadialTerm Q k' l' α' w' i p' r * gramAngularTerm k' l' i p' θ) * sin θ := by
    rw [Finset.sum_mul]
    simp only [sum_gramMatrix_mul_combinationFrame]
  have hc (i : Fin 3) : Continuous fun θ ↦ (∑ p : Fin M × Fin 3 × ι × Fin L,
      gramRadialTerm Q k l α w i p r * gramAngularTerm k l i p θ) *
        (∑ p' : Fin M × Fin 3 × κ × Fin L,
          gramRadialTerm Q k' l' α' w' i p' r * gramAngularTerm k' l' i p' θ) * sin θ :=
    ((continuous_finsetSum _ fun p _ ↦ (continuous_gramAngularTerm k l i p).const_mul _).mul
      (continuous_finsetSum _ fun p _ ↦ (continuous_gramAngularTerm k' l' i p).const_mul _)).mul
        continuous_sin
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ,
    intervalIntegral.integral_finsetSum fun i _ ↦ (hc i).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun i _ ↦ integral_sum_mul_sum_mul_sin _ _ _ _
    (continuous_gramAngularTerm k l i) (continuous_gramAngularTerm k' l' i)

/-- **Smoothness.** The radial integrand of two combinations is smooth on the whole line. -/
theorem contDiff_gramRadialFunction_combination {M L : ℕ} (Q : CompensationCoefficients M L)
    (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (k' : κ → ModeKind) (l' : κ → ℕ)
    (α' w' : κ → ℝ) :
    ContDiff ℝ ∞ (gramRadialFunction Q (combinationFrame k l α w)
      (combinationFrame k' l' α' w')) := by
  rw [show gramRadialFunction Q (combinationFrame k l α w) (combinationFrame k' l' α' w') = _
    from funext (gramRadialFunction_combination_eq Q k l α w k' l' α' w')]
  exact (contDiff_id.pow 2).mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun p _ ↦
    ContDiff.sum fun p' _ ↦ ((contDiff_gramRadialTerm Q k l α w i p).mul
      (contDiff_gramRadialTerm Q k' l' α' w' i p')).mul contDiff_const)

/-- The radial integrand of two odd combinations is smooth on the whole line. -/
theorem contDiff_gramRadialFunction_oddCombination {M L : ℕ} (Q : CompensationCoefficients M L)
    (w w' α : Fin 1260 → ℝ) :
    ContDiff ℝ ∞ (gramRadialFunction Q (oddCombinationFrame w α) (oddCombinationFrame w' α)) :=
  contDiff_gramRadialFunction_combination Q _ _ α w _ _ α w'

/-- The radial integrand of two even combinations is smooth on the whole line. -/
theorem contDiff_gramRadialFunction_evenCombination {M L : ℕ}
    (Q : CompensationCoefficients M L) (w w' α : Fin 1257 → ℝ) :
    ContDiff ℝ ∞ (gramRadialFunction Q (evenCombinationFrame w α)
      (evenCombinationFrame w' α)) :=
  contDiff_gramRadialFunction_combination Q _ _ α w _ _ α w'

/-! ### Bounds of the angular integrals -/

/-- The Cauchy-Schwarz inequality for the weight `sin θ` on `(0, π)`. -/
theorem sq_integral_mul_mul_sin_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..π, f θ * g θ * sin θ) ^ 2 ≤
      (∫ θ in (0 : ℝ)..π, f θ ^ 2 * sin θ) * ∫ θ in (0 : ℝ)..π, g θ ^ 2 * sin θ := by
  set A := ∫ θ in (0 : ℝ)..π, f θ ^ 2 * sin θ
  set B := ∫ θ in (0 : ℝ)..π, f θ * g θ * sin θ
  set C := ∫ θ in (0 : ℝ)..π, g θ ^ 2 * sin θ
  have hnn (h : ℝ → ℝ) : 0 ≤ ∫ θ in (0 : ℝ)..π, h θ ^ 2 * sin θ :=
    intervalIntegral.integral_nonneg pi_pos.le fun θ hθ ↦
      mul_nonneg (sq_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have hC : 0 ≤ C := hnn g
  have key (t : ℝ) : 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    have h0 := hnn fun θ ↦ f θ - t * g θ
    have hpt : ∀ θ, (f θ - t * g θ) ^ 2 * sin θ =
        f θ ^ 2 * sin θ - 2 * t * (f θ * g θ * sin θ) + t ^ 2 * (g θ ^ 2 * sin θ) :=
      fun θ ↦ by ring
    have h1 : IntervalIntegrable (fun θ ↦ f θ ^ 2 * sin θ - 2 * t * (f θ * g θ * sin θ))
        volume 0 π := (by fun_prop : Continuous fun θ ↦
          f θ ^ 2 * sin θ - 2 * t * (f θ * g θ * sin θ)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun θ ↦ t ^ 2 * (g θ ^ 2 * sin θ)) volume 0 π :=
      (by fun_prop : Continuous fun θ ↦ t ^ 2 * (g θ ^ 2 * sin θ)).intervalIntegrable _ _
    have h3 : IntervalIntegrable (fun θ ↦ f θ ^ 2 * sin θ) volume 0 π :=
      (by fun_prop : Continuous fun θ ↦ f θ ^ 2 * sin θ).intervalIntegrable _ _
    have h4 : IntervalIntegrable (fun θ ↦ 2 * t * (f θ * g θ * sin θ)) volume 0 π :=
      (by fun_prop : Continuous fun θ ↦ 2 * t * (f θ * g θ * sin θ)).intervalIntegrable _ _
    simp only [hpt] at h0
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_sub h3 h4,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0
    exact h0
  rcases hC.eq_or_lt with h | h
  · have hB : B = 0 := by
      by_contra hB
      have h' := key ((A + 1) / (2 * B))
      have e : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp
      rw [← h, mul_zero, add_zero, e] at h'
      linarith
    rw [hB, ← h]
    simp
  · have h' := key (B / C)
    have e : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp
      ring
    rw [e, sub_nonneg, div_le_iff₀ h] at h'
    linarith

/-- `|∫₀^π f g sin θ| ≤ (∫₀^π f² sin θ)^(1/2) (∫₀^π g² sin θ)^(1/2)`. -/
theorem abs_integral_mul_mul_sin_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    |∫ θ in (0 : ℝ)..π, f θ * g θ * sin θ| ≤
      √(∫ θ in (0 : ℝ)..π, f θ ^ 2 * sin θ) * √(∫ θ in (0 : ℝ)..π, g θ ^ 2 * sin θ) := by
  rw [← Real.sqrt_mul (intervalIntegral.integral_nonneg pi_pos.le fun θ hθ ↦
    mul_nonneg (sq_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2))]
  exact Real.abs_le_sqrt (sq_integral_mul_mul_sin_le hf hg)

/-- The squared norm `∫₀^π Sⱼ² sin θ` of the angular factor `j` of a basis function. -/
def angularNormSq (k : ModeKind) (l : ℕ) (j : Fin 3) : ℝ :=
  ∫ θ in (0 : ℝ)..π, basisFrameAngular k l θ j ^ 2 * sin θ

omit [Fintype ι] in
/-- The angular factors of the terms have at most the norms of the angular factors of the
basis functions, since `|Θₙ| ≤ 1`. -/
theorem integral_gramAngularTerm_sq_le {M L : ℕ} (k : ι → ModeKind) (l : ι → ℕ) (i : Fin 3)
    (p : Fin M × Fin 3 × ι × Fin L) :
    ∫ θ in (0 : ℝ)..π, gramAngularTerm k l i p θ ^ 2 * sin θ ≤
      angularNormSq (k p.2.2.1) (l p.2.2.1) p.2.1 := by
  have hA := continuous_basisFrameAngular (k p.2.2.1) (l p.2.2.1) p.2.1
  have i1 : IntervalIntegrable (fun θ ↦ gramAngularTerm k l i p θ ^ 2 * sin θ) volume 0 π :=
    (((continuous_gramAngularTerm k l i p).pow 2).mul continuous_sin).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ ↦ basisFrameAngular (k p.2.2.1) (l p.2.2.1) θ p.2.1 ^ 2 *
      sin θ) volume 0 π := ((hA.pow 2).mul continuous_sin).intervalIntegrable _ _
  refine intervalIntegral.integral_mono_on pi_pos.le i1 i2 fun θ hθ ↦ ?_
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hΘ : compensationAngularMode (compensationSlot i p.2.1) p.2.2.2 θ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_compensationAngularMode_le_one _ _ _)
  unfold gramAngularTerm
  rw [mul_pow]
  calc basisFrameAngular (k p.2.2.1) (l p.2.2.1) θ p.2.1 ^ 2 *
        compensationAngularMode (compensationSlot i p.2.1) p.2.2.2 θ ^ 2 * sin θ
      ≤ basisFrameAngular (k p.2.2.1) (l p.2.2.1) θ p.2.1 ^ 2 * 1 * sin θ := by gcongr
    _ = _ := by ring

omit [Fintype ι] [Fintype κ] in
/-- The angular integrals of the terms are bounded by the norms of the angular factors. -/
theorem abs_gramAngularIntegral_le {M L : ℕ} (k : ι → ModeKind) (l : ι → ℕ)
    (k' : κ → ModeKind) (l' : κ → ℕ) (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L)
    (p' : Fin M × Fin 3 × κ × Fin L) :
    |gramAngularIntegral k l k' l' i p p'| ≤
      √(angularNormSq (k p.2.2.1) (l p.2.2.1) p.2.1) *
        √(angularNormSq (k' p'.2.2.1) (l' p'.2.2.1) p'.2.1) :=
  (abs_integral_mul_mul_sin_le (continuous_gramAngularTerm k l i p)
    (continuous_gramAngularTerm k' l' i p')).trans
    (mul_le_mul (Real.sqrt_le_sqrt (integral_gramAngularTerm_sq_le k l i p))
      (Real.sqrt_le_sqrt (integral_gramAngularTerm_sq_le k' l' i p')) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))

/-- `‖S_l‖² = ∫₀^π S_l² sin θ = 2 / (2l + 1)`. -/
theorem integral_zonalHarmonic_sq_mul_sin (l : ℕ) :
    ∫ θ in (0 : ℝ)..π, zonalHarmonic l θ ^ 2 * sin θ = 2 / (2 * l + 1) := by
  have h := integral_legendre_mul_legendre_polarAngleMeasure l l
  simp only [integral_polarAngleMeasure_eq, ↓reduceIte] at h
  simpa only [zonalHarmonic, sq] using h

/-- `‖S_l'‖² = ∫₀^π (S_l')² sin θ = 2 l (l + 1) / (2l + 1)`. -/
theorem integral_zonalHarmonicDeriv_sq_mul_sin (l : ℕ) :
    ∫ θ in (0 : ℝ)..π, zonalHarmonicDeriv l θ ^ 2 * sin θ = 2 * l * (l + 1) / (2 * l + 1) := by
  have h := integral_sin_mul_derivative_legendre_polarAngleMeasure l l
  simp only [integral_polarAngleMeasure_eq, ↓reduceIte] at h
  simpa only [zonalHarmonicDeriv, sq, neg_mul_neg] using h

/-- For the parameters of a basis function every angular factor has squared norm at most
`l + 1`. -/
theorem angularNormSq_le {k : ModeKind} {l : ℕ} {α : ℝ} (h : BasisParameters k l α)
    (j : Fin 3) : angularNormSq k l j ≤ l + 1 := by
  have hd : 2 * (l : ℝ) * (l + 1) / (2 * l + 1) ≤ l + 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have h0 : (0 : ℝ) ≤ l + 1 := by positivity
  cases k with
  | meridional =>
    have hl : (1 : ℝ) ≤ l := by exact_mod_cast h.1
    fin_cases j <;> simp only [angularNormSq, basisFrameAngular, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    · rw [integral_zonalHarmonic_sq_mul_sin, div_le_iff₀ (by positivity)]
      nlinarith
    · rw [integral_zonalHarmonicDeriv_sq_mul_sin]
      exact hd
    · simpa using h0
  | azimuthal =>
    fin_cases j <;> simp only [angularNormSq, basisFrameAngular, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    · simpa using h0
    · simpa using h0
    · rw [integral_zonalHarmonicDeriv_sq_mul_sin]
      exact hd

/-! ### Amplitudes -/

/-- The amplitude `∑ⱼ aⱼ ‖Sⱼ‖` of a basis function: the amplitudes `aⱼ` of the derivative bounds
of its radial factors weighted by the norms of its angular factors. -/
def gramModeAmplitude (k : ModeKind) (l : ℕ) (α : ℝ) : ℝ :=
  ∑ j, basisRadialAmplitude k l α j * √(angularNormSq k l j)

/-- The amplitude `∑ₐ |wₐ| ∑ⱼ aₐⱼ ‖Sₐⱼ‖` of a combination of basis functions. -/
def gramAmplitude (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) : ℝ :=
  ∑ a, |w a| * gramModeAmplitude (k a) (l a) (α a)

/-- The amplitudes of the basis functions are nonnegative. -/
theorem gramModeAmplitude_nonneg (k : ModeKind) (l : ℕ) (α : ℝ) :
    0 ≤ gramModeAmplitude k l α :=
  Finset.sum_nonneg fun j _ ↦
    mul_nonneg (basisRadialAmplitude_nonneg k l α j) (Real.sqrt_nonneg _)

/-- The amplitudes of the combinations are nonnegative. -/
theorem gramAmplitude_nonneg (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) :
    0 ≤ gramAmplitude k l α w :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (gramModeAmplitude_nonneg _ _ _)

/-- The amplitude of a basis function is at most `√(l + 1)` times the sum of the amplitudes of
its radial factors. -/
theorem gramModeAmplitude_le {k : ModeKind} {l : ℕ} {α : ℝ} (h : BasisParameters k l α) :
    gramModeAmplitude k l α ≤ (∑ j, basisRadialAmplitude k l α j) * √(l + 1) := by
  rw [gramModeAmplitude, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (angularNormSq_le h j)) (basisRadialAmplitude_nonneg k l α j)

/-- The amplitude of a combination is at most `∑ₐ |wₐ| (∑ⱼ aₐⱼ) √(lₐ + 1)`. -/
theorem gramAmplitude_le {k : ι → ModeKind} {l : ι → ℕ} {α : ι → ℝ}
    (hP : ∀ a, BasisParameters (k a) (l a) (α a)) (w : ι → ℝ) :
    gramAmplitude k l α w ≤
      ∑ a, |w a| * ((∑ j, basisRadialAmplitude (k a) (l a) (α a) j) * √(l a + 1)) :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (gramModeAmplitude_le (hP a))
    (abs_nonneg _)

end NavierStokes.Nonuniqueness.Ball
