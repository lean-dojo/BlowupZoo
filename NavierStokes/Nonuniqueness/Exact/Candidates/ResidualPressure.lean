/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.FiniteRankBounds
public import NavierStokes.Nonuniqueness.Exact.Odd.ColumnSplit
public import Upstream.PDEAtlas.Fluid.Incompressible.GradientOrthogonality

/-!
# The residuals of the inverse fields with their stored pressures

## Motivation

The bounds (4.77) and (4.78) of arXiv:2509.25116v3 (p. 43) pair the residuals of the solves
(4.13) with divergence-free fields. The fields `residualEven j = 𝓛^U φ_j^U - Q ψ̄_j` of the
statement have no pressure, and they are not small in `L²`. The authors' computation bounds the
residual with the stored pressure. Is the pairing the same for the two fields?

## The idea

Yes, because the stored pressure is in `H¹(ℝ³)`. It is `cos β` times a sum of
`cos((2m+1)β) cos(2lθ)` at the radius `ρ = 22 tan β`. Both factors vanish at `β = π/2`, so the
pressure decays like `ρ⁻²` and is square integrable. Level 8 proves that its classical partial
derivatives are square integrable and are its weak derivatives on all of `ℝ³`. The pressure
need not be continuous at the origin, and this does no harm. The gradient of a function of
`H¹(ℝ³)` pairs to zero with every square integrable field that is divergence free in the sense
of distributions. So for such a field `f`,

`⟨residualEven j, f⟩ = ⟨residualEven j + ∇p_j, f⟩`.

The field on the right is minus the residual column of the authors,
`E_j = Q ψ_j - (D Φ_j + Δ Φ_j + ∇p_j - (Ū·∇)Φ_j - (Φ_j·∇)Ū)` with `D = ½ (1 + ξ·∇)`, for the
stored field `Φ_j = -φ_j^U` and the stored pressure `p_j` with its stored sign.

For the odd fields three terms pair to zero with a divergence-free `f` orthogonal to `v̄`:
the gradient of the stored pressure, the stored multiple of `v̄`, and the gradient of the
pressure `q̄` of the eigenfunction.

## Main results

* `SpectralProfile.CandidateCoefficients.integral_inner_gradient_cartesianPressure_eq_zero`,
  `FiniteRank.DecayingCoefficients.integral_inner_gradient_cartesianPressure_eq_zero`,
  `FiniteRank.OddCoefficients.integral_inner_gradient_cartesianPressure_eq_zero` (scope: all
  coefficient arrays of positive scale in the three layouts of level 8, all divergence-free
  `f ∈ L²`): `∫ ⟨∇p, f⟩ = 0` for the stored pressure `p`.

The others are about one example, the November data.

* `November.integral_inner_gradient_pressureEven_eq_zero`: `∫ ⟨∇p_j, f⟩ = 0` for the 18 even
  inverse fields.
* `November.residualEvenP`, `memLp_two_residualEvenP`: the residual with its stored pressure,
  `𝓛^U φ_j^U + ∇p_j - Q ψ̄_j`, in `L²(ℝ³)`.
* `November.residualEvenP_eq_neg`: it is minus the authors' column, written with `Φ_j`.
* `November.integral_inner_residualEven_eq`: the pairing identity, the hypothesis `hpair` of
  `even_residual_le_of_trace`.
* `November.even_residual_le_of_residualEvenP` (conditional): `EvenResidualLe` from the trace of the
  product of the Gram matrices of the `q_j^U` and of the fields `residualEvenP j`. No other
  hypothesis.
* `November.pressureOdd`, `integral_inner_gradient_pressureOdd_eq_zero`,
  `integral_inner_gradient_qbar_eq_zero`: the stored pressures of the 25 odd inverse fields
  and the pressure `q̄`.
* `November.residualOddP`, `memLp_two_residualOddP`, `integral_inner_residualOdd_eq`: the field
  `residualOdd j + ∇p_j + μ_j v̄ + ⟨Φ_j, v̄⟩ ∇q̄` and the pairing identity for the divergence-free
  `f ∈ L²` orthogonal to `v̄`.

## Relations

The general statement is `IncompressibleFlow.integral_inner_gradient_eq_zero_of_memLp`, staged
in `Upstream/PDEAtlas/Fluid/Incompressible/GradientOrthogonality.lean`. Level 8 gives the three
facts it needs: `memLp_two_cartesianPressure`, `memLp_two_partialDeriv_cartesianPressure` and
`hasWeakDerivativeOn_cartesianPressure`, for each layout. The reduction of (4.77) is
`November.even_residual_le_of_trace` (`Candidates/FiniteRankBounds.lean`). The pressure of a stored
odd field is the pressure of its first column (`Exact/Odd/ColumnSplit.lean`), as in
`Eigenpair.CandidateCoefficients.rawResidual`. Against smooth compactly supported
divergence-free fields the same pairings vanish by PDEAtlas's
`Nonuniqueness.integral_inner_gradient_eq_zero`, which `Candidates/ProfilePerturbation.lean` and
`Candidates/WeakIdentities.lean` use.

## What stays open

The hypothesis of `even_residual_le_of_residualEvenP` is the certificate of the two Gram matrices.
For the odd fields nothing is proved about the size of `residualOddP j`. Away from the origin it is
`-E_j + ⟨Φ_j, v̄⟩ E^v`, with the authors' column
`E_j = Q ψ_j - (D Φ_j + Δ Φ_j + ∇p_j - (Ū·∇)Φ_j - (Φ_j·∇)Ū) - λ̄ Φ_j - μ_j v̄` and the residual
`E^v` of the eigenpair. This identity needs the additivity of the linearized operator at the
points where both fields are twice differentiable, and it is not proved here. No reduction of
(4.78) to Gram matrices is stated.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): (4.13), p. 31; Lemma 3, p. 33;
  (4.77), (4.78), p. 43; Section 6.4, p. 64.
* The authors' notes at commit `1e20aa4` of
  <https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness>: `docs/paper_code_map.md`
  ("Raw inverse fields and residuals"), `docs/technical_notes/ns_terms.md` (Sections 2 and 9),
  and the boundary sets of `src/My_Vector.jl`.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal RealInnerProductSpace

/-! ### The stored pressures of level 8's layouts -/

namespace NavierStokes.SpectralProfile

/-- **The gradient of the stored pressure of a profile pairs to zero with every divergence-free
field of `L²`**, for every coefficient array of positive scale: the pressure is in `L²(ℝ³)` and
its classical partial derivatives are its weak derivatives, in `L²`. -/
theorem CandidateCoefficients.integral_inner_gradient_cartesianPressure_eq_zero {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) {f : ℝ^3 → ℝ^3}
    (hf : MemLp f 2 volume) (hdiv : IncompressibleFlow.DistributionallyDivergenceFree f) :
    ∫ x, ⟪gradient B.cartesianPressure x, f x⟫ = 0 :=
  IncompressibleFlow.integral_inner_gradient_eq_zero_of_memLp
    (B.memLp_two_cartesianPressure hscale) (B.memLp_two_partialDeriv_cartesianPressure hscale)
    (B.hasWeakDerivativeOn_cartesianPressure hscale) hf hdiv

end NavierStokes.SpectralProfile

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- **The gradient of the stored pressure of a decaying field pairs to zero with every
divergence-free field of `L²`**, for every coefficient array of positive scale. The pressure of
this layout is the pressure of the profile layout with the same array. -/
theorem DecayingCoefficients.integral_inner_gradient_cartesianPressure_eq_zero {M L : ℕ}
    (B : DecayingCoefficients M L) (hscale : 0 < B.scale) {f : ℝ^3 → ℝ^3}
    (hf : MemLp f 2 volume) (hdiv : IncompressibleFlow.DistributionallyDivergenceFree f) :
    ∫ x, ⟪gradient B.cartesianPressure x, f x⟫ = 0 :=
  B.pressureCoefficients.integral_inner_gradient_cartesianPressure_eq_zero hscale hf hdiv

/-- **The gradient of the stored pressure of an odd field pairs to zero with every
divergence-free field of `L²`**, for every coefficient array of positive scale. -/
theorem OddCoefficients.integral_inner_gradient_cartesianPressure_eq_zero {M L : ℕ}
    (B : OddCoefficients M L) (hscale : 0 < B.scale) {f : ℝ^3 → ℝ^3}
    (hf : MemLp f 2 volume) (hdiv : IncompressibleFlow.DistributionallyDivergenceFree f) :
    ∫ x, ⟪gradient B.cartesianPressure x, f x⟫ = 0 :=
  IncompressibleFlow.integral_inner_gradient_eq_zero_of_memLp
    (B.memLp_two_cartesianPressure hscale) (B.memLp_two_partialDeriv_cartesianPressure hscale)
    (B.hasWeakDerivativeOn_cartesianPressure hscale) hf hdiv

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open CAS.Numerics (binary64DyadicValue)

/-! ### The even fields: the residual with its stored pressure -/

/-- The gradient of the stored pressure of an even inverse field is in `L²(ℝ³)`. -/
theorem memLp_two_gradient_pressureEven (j : Fin 18) :
    MemLp (gradient (pressureEven j)) 2 volume := by
  have h := (rawInverseEven j).memLp_two_gradient_cartesianPressure (rawInverseEven_scale_pos j)
  simp only [domainMeasure, Measure.restrict_univ] at h
  exact h

/-- **The gradient of the stored pressure of an even inverse field pairs to zero with every
divergence-free field of `L²`**: `∫ ⟨∇p_j, f⟩ = 0` for every square integrable `f` that is
divergence free in the sense of distributions. No symmetry of `f` is used. -/
theorem integral_inner_gradient_pressureEven_eq_zero (j : Fin 18) {f : ℝ^3 → ℝ^3}
    (hf : MemLp f 2 volume) (hdiv : IncompressibleFlow.DistributionallyDivergenceFree f) :
    ∫ x, ⟪gradient (pressureEven j) x, f x⟫ = 0 :=
  (rawInverseEven j).integral_inner_gradient_cartesianPressure_eq_zero
    (rawInverseEven_scale_pos j) hf hdiv

/-- **The residual of the solve (4.13) with its stored pressure**, for the even field `j`:
`𝓛^U φ_j^U + ∇p_j - Q ψ̄_j 1_Ω`, with `p_j` the pressure of `phi_even/UP_phi_j.mat` with its
stored sign. It is `-E_j` for the residual column `E_j` of the authors' computation
(`residualEvenP_eq_neg`), the field whose Gram matrix their bound of `Θ_r^U` uses. -/
def residualEvenP (j : Fin 18) (x : ℝ^3) : ℝ^3 :=
  residualEven j x + gradient (pressureEven j) x

/-- The residual with its stored pressure is in `L²(ℝ³)`. -/
theorem memLp_two_residualEvenP (j : Fin 18) : MemLp (residualEvenP j) 2 volume :=
  (memLp_two_residualEven j).add (memLp_two_gradient_pressureEven j)

/-- **The residual with its pressure is minus the authors' column.** With the stored field
`Φ_j = -φ_j^U`, at every point,

`residualEvenP j = -(Q ψ̄_j - (∇p_j - 𝓛^U Φ_j))`.

The authors' column is `E_j = Q ψ_j - 𝒜(Φ_j, p_j)` with
`𝒜(Φ, p) = D Φ + Δ Φ + ∇p - (Ū·∇)Φ - (Φ·∇)Ū`, `D = ½ (1 + ξ·∇)`, and the operator
`stationaryVelocityLinearization Ū` is `Φ ↦ -(D Φ + Δ Φ - (Ū·∇)Φ - (Φ·∇)Ū)`. So
`𝒜(Φ_j, p_j) = ∇p_j - 𝓛^U Φ_j`, and the right side is `-E_j`. -/
theorem residualEvenP_eq_neg (j : Fin 18) (x : ℝ^3) :
    residualEvenP j x = -(Q x (psiEven j x) - (gradient (pressureEven j) x -
      stationaryVelocityLinearization Ubar (rawInverseEven j).cartesianVelocity x)) := by
  have e : phiEven j = (-1 : ℝ) • (rawInverseEven j).cartesianVelocity :=
    funext fun y ↦ by rw [phiEven, Pi.smul_apply, neg_one_smul]
  rw [residualEvenP, residualEven, e, stationaryVelocityLinearization_const_smul, neg_one_smul]
  abel

/-- **The pairing with the residual does not see the pressure**: for every square integrable
`f` that is divergence free in the sense of distributions,

`∫ ⟨residualEven j, f⟩ = ∫ ⟨residualEvenP j, f⟩`.

This is the hypothesis `hpair` of `even_residual_le_of_trace` for the fields `residualEvenP j`. The
symmetry class of `f` is not used. -/
theorem integral_inner_residualEven_eq (j : Fin 18) (f : ℝ^3 → ℝ^3) (hf : MemLp f 2 volume)
    (hdiv : IncompressibleFlow.DistributionallyDivergenceFree f) :
    ∫ x, ⟪residualEven j x, f x⟫ = ∫ x, ⟪residualEvenP j x, f x⟫ := by
  have h1 := integrable_inner_of_memLp_two (memLp_two_residualEven j) hf
  have h2 := integrable_inner_of_memLp_two (memLp_two_gradient_pressureEven j) hf
  simp only [residualEvenP, inner_add_left]
  rw [integral_add h1 h2, integral_inner_gradient_pressureEven_eq_zero j hf hdiv, add_zero]

/-- **(4.77) from the trace, for the residual with its stored pressure** (Remark 8, as the
authors' code bounds it): if `∑ᵢⱼ ⟨qᵢ, qⱼ⟩ ⟨Eᵢ, Eⱼ⟩ ≤ (4.54·10⁻⁴)²` for the fields
`Eⱼ = residualEvenP j`, then `Θ_r^U ≤ 4.54·10⁻⁴`. The sum is the trace of the product of the two
Gram matrices. It is the only hypothesis. -/
theorem even_residual_le_of_residualEvenP
    (h : ∑ i, ∑ j, (∫ y, ⟪qEven i y, qEven j y⟫) * ∫ y, ⟪residualEvenP i y, residualEvenP j y⟫ ≤
      (454 / 10 ^ 6) ^ 2) : EvenResidualLe :=
  even_residual_le_of_trace residualEvenP memLp_two_residualEvenP
    (fun j f hf hdiv _ ↦ integral_inner_residualEven_eq j f hf hdiv) h

/-! ### The odd fields -/

/-- The scale of an odd inverse trial field is positive. -/
theorem rawInverseOdd_scale_pos (j : Fin 25) : 0 < (rawInverseOdd j).scale := by
  rw [rawInverseOdd_scale]
  norm_num

/-- The pressure of the odd inverse field `j`, with its stored sign: the pressure array of
`phi_odd/up_phi_j.mat` in the basis of boundary set 1, `cos β ∑ p_{m,l} sin((2m+2)β)
cos((2l+1)θ)` at the radius `22 tan β`. -/
def pressureOdd (j : Fin 25) : ℝ^3 → ℝ :=
  (rawInverseOdd j).firstColumn.cartesianPressure

/-- The gradient of the stored pressure of an odd inverse field is in `L²(ℝ³)`. -/
theorem memLp_two_gradient_pressureOdd (j : Fin 25) :
    MemLp (gradient (pressureOdd j)) 2 volume := by
  have h := (rawInverseOdd j).firstColumn.memLp_two_gradient_cartesianPressure
    (rawInverseOdd_scale_pos j)
  simp only [domainMeasure, Measure.restrict_univ] at h
  exact h

/-- **The gradient of the stored pressure of an odd inverse field pairs to zero with every
divergence-free field of `L²`.** -/
theorem integral_inner_gradient_pressureOdd_eq_zero (j : Fin 25) {f : ℝ^3 → ℝ^3}
    (hf : MemLp f 2 volume) (hdiv : IncompressibleFlow.DistributionallyDivergenceFree f) :
    ∫ x, ⟪gradient (pressureOdd j) x, f x⟫ = 0 :=
  (rawInverseOdd j).firstColumn.integral_inner_gradient_cartesianPressure_eq_zero
    (rawInverseOdd_scale_pos j) hf hdiv

/-- **The gradient of the pressure `q̄` of Assumption 1 pairs to zero with every divergence-free
field of `L²`**: `q̄` is a constant times the stored pressure of `up_eig.mat`. -/
theorem integral_inner_gradient_qbar_eq_zero {f : ℝ^3 → ℝ^3} (hf : MemLp f 2 volume)
    (hdiv : IncompressibleFlow.DistributionallyDivergenceFree f) :
    ∫ x, ⟪gradient qbar x, f x⟫ = 0 := by
  obtain ⟨P, hP, hPq⟩ : ∃ P : FiniteRank.OddCoefficients 300 150, 0 < P.scale ∧
      Data.Eigenpair.field.oddPressure = P.cartesianPressure :=
    ⟨⟨(binary64DyadicValue Data.Eigenpair.field.scale : ℚ), fun _ _ ↦ 0, fun _ _ ↦ 0,
      fun m l ↦ (Data.value Data.Eigenpair.field.p m l : ℚ)⟩, rawEigenfunction_scale_pos, rfl⟩
  have hq : qbar = (-rawNorm⁻¹) • P.cartesianPressure := by
    rw [← hPq]
    exact funext fun y ↦ by rw [qbar, Pi.smul_apply, smul_eq_mul, neg_mul]
  have e : (fun x ↦ ⟪gradient qbar x, f x⟫) =
      fun x ↦ -rawNorm⁻¹ * ⟪gradient P.cartesianPressure x, f x⟫ := by
    funext x
    rw [hq, NavierStokes.gradient_const_smul_field, Pi.smul_apply, real_inner_smul_left]
  rw [e, integral_const_mul, P.integral_inner_gradient_cartesianPressure_eq_zero hP hf hdiv,
    mul_zero]

/-- **The residual of the solve for the odd field `j` with the terms that pair to zero**:

`residualOdd j + ∇p_j + μ_j v̄ + ⟨Φ_j, v̄⟩ ∇q̄`,

with the stored pressure `p_j` and the stored multiplier `μ_j` of `phi_odd/up_phi_j.mat`, the
stored field `Φ_j` and the pressure `q̄` of the eigenfunction. Away from the origin this is
`-E_j + ⟨Φ_j, v̄⟩ E^v` for the authors' residual column `E_j` and the residual `E^v` of the
eigenpair; that identity is not proved here. -/
def residualOddP (j : Fin 25) (x : ℝ^3) : ℝ^3 :=
  residualOdd j x + gradient (pressureOdd j) x + multiplier j • vbar x +
    (∫ y, ⟪(rawInverseOdd j).cartesianVelocity y, vbar y⟫) • gradient qbar x

/-- The field `residualOddP j` is in `L²(ℝ³)`. -/
theorem memLp_two_residualOddP (j : Fin 25) : MemLp (residualOddP j) 2 volume :=
  (((memLp_two_residualOdd j).add (memLp_two_gradient_pressureOdd j)).add
    (memLp_vbar.const_smul (multiplier j))).add
      (memLp_gradient_qbar.const_smul (∫ y, ⟪(rawInverseOdd j).cartesianVelocity y, vbar y⟫))

/-- **The pairing with the odd residual does not see the three added terms**: for every square
integrable `f` that is divergence free in the sense of distributions and orthogonal to `v̄`,

`∫ ⟨residualOdd j, f⟩ = ∫ ⟨residualOddP j, f⟩`.

The two pressure gradients pair to zero with `f` because `f` is divergence free, and the
multiple of `v̄` because `f` is orthogonal to `v̄`. The symmetry class of `f` is not used. -/
theorem integral_inner_residualOdd_eq (j : Fin 25) (f : ℝ^3 → ℝ^3) (hf : MemLp f 2 volume)
    (hdiv : IncompressibleFlow.DistributionallyDivergenceFree f)
    (horth : ∫ x, ⟪f x, vbar x⟫ = 0) :
    ∫ x, ⟪residualOdd j x, f x⟫ = ∫ x, ⟪residualOddP j x, f x⟫ := by
  have h1 := integrable_inner_of_memLp_two (memLp_two_residualOdd j) hf
  have h2 := integrable_inner_of_memLp_two (memLp_two_gradient_pressureOdd j) hf
  have h3 := integrable_inner_of_memLp_two memLp_vbar hf
  have h4 := integrable_inner_of_memLp_two memLp_gradient_qbar hf
  have h12 : Integrable (fun x ↦ ⟪residualOdd j x, f x⟫ + ⟪gradient (pressureOdd j) x, f x⟫)
      volume := h1.add h2
  have h123 : Integrable (fun x ↦ ⟪residualOdd j x, f x⟫ + ⟪gradient (pressureOdd j) x, f x⟫ +
      multiplier j * ⟪vbar x, f x⟫) volume := h12.add (h3.const_mul _)
  have hv : ∫ x, ⟪vbar x, f x⟫ = 0 := by
    have e : ∫ x, ⟪vbar x, f x⟫ = ∫ x, ⟪f x, vbar x⟫ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
    rw [e, horth]
  simp only [residualOddP, inner_add_left, real_inner_smul_left]
  rw [integral_add h123 (h4.const_mul _), integral_add h12 (h3.const_mul _), integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_inner_gradient_pressureOdd_eq_zero j hf hdiv,
    hv, integral_inner_gradient_qbar_eq_zero hf hdiv, mul_zero, mul_zero, add_zero, add_zero,
    add_zero]

end NavierStokes.Nonuniqueness.Exact.November
