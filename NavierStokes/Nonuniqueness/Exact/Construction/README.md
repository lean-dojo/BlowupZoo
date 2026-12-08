# Section 5 and Appendices C and D of Hou, Wang and Yang: the numerical construction

This folder states the mathematical items of Section 5 of [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3)
(pp. 48-58) and of Appendices C and D (pp. 73-74) as the paper prints them. Section 5 describes how the authors
found the candidate. Most of it is a procedure and makes no claim that a proof uses: those steps are listed below as
provenance. What it does claim (the gradient of the eigenvalue, the parities, the equations in spherical
components and their weak forms, the vector harmonics and the divergence-free reconstruction) is proved here for
all fields with the stated hypotheses. Nothing in this folder is about the November data. The general mathematics
is in `Upstream/PDEAtlas`. Of this folder, the proof of Theorems 1 and 2 uses two theorems only,
`eigenScalarAngularBasis_eq_zonalHarmonic` and `eigenPolarAngularBasis_eq_neg_zonalHarmonicDeriv` (`Harmonics.lean`,
lines 591 and 613: the angular tables of the stored eigenfunction are `S_{2l+1}` and `-S_{2l+1}'`).

**Status.** Theorems 1 and 2 hold for the November data with no hypothesis:
`Exact.November.exists_lerayHopfFamily_bogovskii` and `Exact.November.exists_profileEigenpair`
(`Exact/Candidates/Nonuniqueness.lean`, lines 141 and 119). There Theorem 1 has the real exponents `q ≥ 2` and `s ≥ 1`.
With every printed exponent it is `Exact.November.exists_lerayHopfFamily_bogovskii_of_pos`
(`Exact/Candidates/AllExponents.lean`, line 126): the datum is in `L^q` for every `q < 3`, and the mixed norms are
finite for every real `q ≥ 2` and `s > 0` with `3/q + 2/s > 1`. The end points `q = ∞` and `s = ∞` are in
`Exact.November.nonuniqueness` (line 166 of the first file), for the solutions that level 8's theorem for every
unstable profile builds from the same profile and eigenpair. In this file the words open, not formalized, not stated
and hypothesis mark one of four things: a hypothesis of a theorem for all data that is a theorem for the November data
(named), a printed step proved by another argument (named), a statement of the paper that the proof does not use, or
the scope of one module. None of them marks a step of the proof of Theorems 1 and 2 that is not proved.

## Statement map

Namespace `NavierStokes.Nonuniqueness.Exact.Construction` unless a library is named.

| Item of v3 | Page | Lean | Scope |
|---|---|---|---|
| Section 5.1, the right and the left eigenvector of `-L(Ũ)` | 48 | `IsRightEigenvector`, `IsLeftEigenvector`, `IsRightEigenvector.weakEigenEquation` | all coefficients in `L∞`; definitions, with the link to the weak eigenvalue equation of level 8 |
| (5.1), the gradient of the eigenvalue | 48 | `eigenvalue_gradient`, `eigenvalue_gradient_solenoidal` | all branches with the stated regularity, divergence-free `v^r` |
| "the non-self-adjoint Hellmann-Feynman formula" | 48 | `eigenvalue_derivative`, `hasDerivAt_eigenvalue`; in general `PDE.Analysis.hasDerivAt_eigenvalue_of_affine`, `hasDerivAt_eigenvalue_inner` | all families of operators with a left eigenvector |
| `∂L(δU) = -Π((δU)·∇(·) + (·)·∇(δU))` | 48, 74 | `variationPairing`, `hasDerivAt_pairing_linearization` | all directions in `L∞` |
| the tangent space `T_Ū = {g : div g = 0, L(Ū) g = 0}` | 49 | `tangentSpace`, `mem_tangentSpace_iff`, `weakEigenEquation_zero_of_mem_tangentSpace` | definition, inside the energy space |
| Appendix C, first to fourth display | 73-74 | `differentiated_eigen_equation`, `differentiated_eigen_equation_paired`, `adjoint_cancellation`, `eigenvalue_derivative` | all branches differentiable in `H¹` |
| Appendix C, last display | 74 | `eigenvalue_derivative_transport`, `transport_pairing_eq_by_parts`, `eigenvalue_derivative_by_parts` | the same; the second and third forms for divergence-free `v^r` |
| Section 5.2, "even in `z`" and "odd in `z`", in Cartesian and in spherical components | 49-50 | `IsEvenInZ`, `IsOddInZ`, `isEvenInZ_iff`, `isOddInZ_iff`, `isEvenInZ_iff_spherical`, `isOddInZ_iff_spherical` | all fields |
| "if `λ̃` is a simple eigenvalue, since `Ũ` is even in `z`, `ṽ` must be either even or odd" | 50 | `isEvenInZ_or_isOddInZ_of_simple`, `IsClassicalEigenfunction`, `IsClassicalEigenfunction.reflect`; in general `PDE.Analysis.forall_apply_eq_or_forall_apply_eq_neg` | all `C²` profiles that are even in `z`, classical eigenfunctions; in general all linear maps with an involution on a line of eigenvectors |
| the boundary conditions at `θ = 0` | 50 | `boundary_axis`, `boundary_axis_pressure` | all axisymmetric fields and scalars |
| the boundary conditions at `θ = π/2` | 50 | `boundary_equator_even`, `boundary_equator_even_pressure`, `boundary_equator_odd`, `boundary_equator_odd_pressure` | all even, respectively odd, fields and scalars |
| the boundary conditions at `r = 0` and (5.4) | 50 | `boundary_origin_even`, `boundary_origin_pressure`, `boundary_origin_eigenpressure`, `boundary_origin`, `exists_boundary_origin`, `tendsto_sphericalComponents_origin` | all axisymmetric fields of the stated parity |
| (5.5) | 50 | `farField_divergenceFree_iff`, `divergenceSph_homogeneousProfile` | all data with `C¹` components on `(0, π)` |
| the initial datum `A0` of Algorithm 1 | 57 | `A0`, `A0_consistency`, `farFieldA0`, `isEvenInZ_farFieldA0`, `divergence_farFieldA0` | one example |
| (5.6), the equation in spherical components | 50 | `momentumSph`, `frameCoords_eq_momentumSph`, `divergence_eq_divergenceSph` | all `C²` components, all points off the axis |
| the weak form of (5.6) | 51 | `weakForm_p51`, `integral_inner_eq_sphIntegral` | all `C¹` profiles with integrable integrand, even under `θ ↦ π - θ` |
| (5.7) | 51 | `setIntegral_ball_weakDensity_eq_sph` | the same, every scale `κ > 0`, every radius `R` |
| the eigenvalue problem in spherical components | 52 | `eigenMomentumSph`, `eigenvalue_problem`, `eigenvalue_problem_sub` | all `C²` components, all points off the axis |
| (5.8) | 52 | `setIntegral_ball_eigenWeakDensity_eq_sph` | as (5.7) |
| the transformed system of Section 5.5 | 52 | `hatMomentum`, `transformed_system`, `transformed_system_tan` | all `C²` components, every scale; the printed case `κ = 1` |
| (5.9) | 52-53 | `integral_weakDensity_eq_sphcv` | all `C¹` profiles with integrable integrand, even under `θ ↦ π - θ`, every scale |
| the integrands of the weak forms for fields of one parity sector | 49-53 | `SectorProfile`, `SectorScalar`, `weakIntegrand_pi_sub`, `eigenWeakIntegrand_pi_sub`, `IsEvenInZ.sectorProfile`, `IsOddInZ.sectorProfile` | all profiles of one sector; all fields that are even or odd in `z` |
| the stored candidates of level 8 are even, respectively odd, in `z` | 49-50 | `isEvenInZ_cartesianVelocity`, `isOddInZ_cartesianVelocity` | every stored array of level 8 |
| Appendix D, the five operators in `(r, θ)` | 74 | `laplacian_eq_laplacianSph`, `fderiv_eq_gradientSph`, `advectiveDerivative_eq_vecMul_gradientSph`, `laplacian_eq_vectorLaplacianSph`, `gradient_eq_pressureGradientSph`, `divergence_eq_divergenceSph` | all `C¹` or `C²` components, all points off the axis |
| Appendix D, the five operators in `(β, θ)` | 74 | `deriv_unhatScalar`, `fderiv_unhat_eq_hatGradient`, `laplacian_unhatScalar_eq_hatLaplacianScalar`, `laplacian_unhat_eq_hatLaplacian`, `gradient_unhatScalar_eq_hatPressureGradient`, `divergence_unhat_eq_hatDivergence`; as printed (`κ = 1`) the same names with `_tan` | the same, every scale `κ > 0` |
| (5.10), the harmonics `Y_l`, `X_l`, `Z_l` | 53 | `harmonicY`, `harmonicX`, `harmonicZ`, `harmonic_eq_smul_frame` | all `l` |
| the orthogonality and the norms of the harmonics | 54 | `integral_harmonicY`, `integral_harmonicX`, `integral_harmonicZ`, `integral_harmonic_of_ne` | all degrees |
| (5.11), (5.12), (5.13), (5.14) | 54 | `gradient_zonalSum_id`, `laplacian_zonalSum_id`, `divergence_harmonicProfile_id`, `laplacian_harmonicProfile_id` | all finite expansions, all points off the axis |
| (5.15) and the selection of the degrees | 54 | `axisymmetricField_evenProfile`, `axisymmetricField_oddProfile`, `harmonic_parity`, `coeff_eq_zero_of_even`, `coeff_eq_zero_of_odd` | all finite expansions; all profiles in `L²` |
| "divergence free mode by mode" and (5.16) | 54-55 | `divergence_evenProfile`, `divergenceFree_iff`, `physicalRadial_divergence_eq`, `physicalRadial_divergence_iff`, `physicalRadial_divergence_iff_at_tan` | all finite expansions with distinct degrees; all differentiable `Û^Y`, every scale |
| (5.17) and the two bases of the eigenfunction | 55 | `radialSeries_oddSine`, `radialSeries_oddCosine`, `radialSeries_evenSine`, `abs_sin_odd_sub_neg_one_pow_le`, `abs_oddSineEvaluation_sub_le` | all coefficient sequences; all `m`, `β` |
| (5.18), (5.19) | 55 | `radialSeries_oddFamily_iff` ((5.18) at the phase `0`, the first line of (5.19) at the phase `π/2`), `radialSeries_evenFamily_iff`, `radialDivergence_radialSeries`, `radialSeries_divergenceFree_iff`, `radialSeries_polarRelation_iff` | every admissible family, every interval: (5.16) holds if and only if the polar coefficients are the printed ones |
| "a linear reconstruction map ... its image is precisely the truncated exactly divergence-free subspace" | 56 | `columnReconstruction`, `arrayReconstruction`, `arrayReconstruction_injective`, `mem_range_arrayReconstruction_iff`, `arrayReconstructionEquiv`, `truncatedField_divergenceFree_iff`, `profile_divergenceFree_iff`, `eigenfunction_divergenceFree_iff` | all truncations, all finite sets of modes with distinct degrees, every `C¹` swirl |
| the stored candidate is in the range of the reconstruction map | 56 | `candidate_mem_range_columnReconstruction`, `polarCoefficients_eq_neg_polarColumn`, `eigenPolarCoefficients_eq_neg_polarColumn` | every stored array of level 8 |
| (5.21) | 56 | `residual_add`, `frameCoords_residual_add` | all fields `C²` at the point; the exact identity, with the dropped term `δU·∇δU` |
| "the residue is orthogonal to `v̄` and `λ̄` is uniquely determined given `v̄`" | 57 | `eigenvalue_eq_quotient_iff`, `eigenvalue_update`, `integral_residual_inner_eq_zero_iff` | all real inner product spaces; all integrable pairings |

## General theorems behind them

| Module | What it proves | Scope |
|---|---|---|
| `Upstream/PDEAtlas/Analysis/Operator/EigenvalueDerivative.lean` | `(λ(s) - λ(0)) ⟨w, v(s)⟩ = ⟨w, (A(s) - A(0)) v(s)⟩` and the derivative of an eigenvalue from it; the affine case; the normed case; operators into an inner product space | all families with a left eigenvector; the operator may be unbounded |
| `Upstream/PDEAtlas/Fluid/NavierStokes/Selfsimilar/GraphLinearizationCoefficient.lean` | `L_{b + sγ} = L_b + s C_γ` on the graph domain; the convection form of a divergence-free field as `∫ γ · (w·∇ᵀv - (v·∇)w)` | all coefficients in `L∞`, all dimensions |
| `Upstream/PDEAtlas/Analysis/LinearAlgebra/InvolutionEigenvector.lean` | an involution acts by `+1` or by `-1` on a line of eigenvectors | all fields, all vector spaces |
| `Upstream/PDEAtlas/Analysis/Calculus/ReflectionDeriv.lean` | the derivative of a function with a reflection law `h (a - t) = c • h t`; the value at the centre of an odd reflection | all functions with values in a normed space, no differentiability assumed |
| `Upstream/PDEAtlas/CoordinateSystems/Spherical/MeridianParity.lean` | the continuation of a meridian across the axis and the origin; the component laws of an equivariant field at `θ = 0`, at `θ = π/2` and at `r = 0`; the reflection law of a field is the component law under `θ ↦ π - θ` | all fields and scalars with the symmetry, no continuity assumed |
| `Upstream/PDEAtlas/CoordinateSystems/Spherical/HomogeneousDivergence.lean` | `div (A(x/|x|)/|x|) = (a_r + (sin θ)⁻¹ ∂_θ(a_θ sin θ))/r²` off the axis | all `C¹` angular data |
| `Upstream/PDEAtlas/CoordinateSystems/Spherical/FrameComponents.lean` | sections of functions of `(r, θ)`; linearity of frame components; Parseval in frame components; the components of `L v` | all vectors, all points off the axis |
| `Upstream/PDEAtlas/CoordinateSystems/Spherical/ProfileIntegration.lean` | `∫ f = 4π ∫∫ D r² sin θ` for a function with a profile `D` off the axis, on the space, on a ball, rescaled, and compactified | all integrable functions with a profile even in `θ`; no continuity of the profile |
| `Upstream/PDEAtlas/Analysis/SpecialFunctions/Legendre/ZonalCalculus.lean` | the Legendre equation in `θ` for `S_l` and `S_l'`; independence of the zonal harmonics; orthogonality of the vector harmonics at a point | all degrees |
| `Upstream/PDEAtlas/Analysis/SpecialFunctions/Legendre/CosineNormalization.lean` | the cosine coefficients of `P_n(cos θ)` add up to `1`, so `S_n` is its cosine series | every degree (level 8 checks `N < 50` in the kernel) |
| `Upstream/PDEAtlas/CoordinateSystems/Spherical/HarmonicExpansion.lean` | gradient, divergence and Laplacian of finite expansions in `S_l`, `Y_l`, `X_l`, `Z_l`; divergence free if and only if every radial factor of the divergence vanishes | all finite expansions, `C¹` or `C²` radial factors |
| `Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/ModeIndependence.lean` | sines of distinct positive frequencies are independent on every open interval | all strictly increasing frequencies, every phase |

## Readings of this folder

These readings are kept in this file. The ledger of `../README.md` points to them from its reading on Sections 5
and 7 and Appendices C and D, and does not number them.

* **p. 48 and Appendix C, "a formal derivation".** The paper assumes that `λ(Ũ)` is real, simple and isolated and
  differentiates the eigenvalue equation. Lean proves the four displays for a branch `v^r(s)` that is
  differentiable in `H¹` with derivative in the graph domain, and proves the resulting formula again under less:
  a branch that is continuous in `H¹` at `s = 0` already has a differentiable eigenvalue (`hasDerivAt_eigenvalue`).
  That a branch exists is not proved, and the paper does not prove it.
* **p. 48, the operator.** `L(Ũ)` is read in weak form on the divergence-free test fields, where the Leray
  projection is not seen. PDEAtlas takes the linearization with the sign opposite to (1.9), so
  `T.linearization b` is the paper's `-L(Ũ)`.
* **p. 49, the tangent space.** It is defined inside the energy space. An increment that changes the far-field
  datum decays like `1/|x|`, is not in `L²(ℝ³)`, and is a direction `γ ∈ L∞` of the theorems, not an element of
  `tangentSpace`.
* **p. 50, "a simple eigenvalue".** Read as: the eigenfunctions for `λ̃` are the multiples of one (the classical
  eigenfunctions, among all `C²` solutions with no condition of decay, as in the fourth item of the last section). The paper's
  "algebraically simple" (p. 48) is stronger and is not needed for the remark.
* **p. 50, the boundary conditions.** The conditions at `θ = 0`, at `θ = π/2` and at `r = 0` are consequences
  of the symmetry and are proved for every field with it. The Neumann conditions are statements about Mathlib's
  total derivative, so they need no smoothness. The fourth bullet (the far field) is a requirement on the
  solution, not a consequence, and is not a theorem here. The remark after (5.4) on the modes `m ≥ 2` is not
  formalized.
* **p. 51-53, the constants of the weak forms.** The Cartesian weak form is `4π` times the printed form of p. 51,
  `4π κ³` times (5.7) and (5.8) on `B(0, κR)` for the rescaled profiles, and `4π κ³` times (5.9). The factor `2` of
  the equator needs the integrand to be even under `θ ↦ π - θ`, which holds when the fields and the test fields
  are in one parity sector (`weakIntegrand_pi_sub`, `eigenWeakIntegrand_pi_sub`).
* **p. 51-53, the double integrals** are read as iterated integrals, the radius outside. The spaces `H¹_{0,sph}`
  and `L²_sph` of the test functions are not defined; the test fields are axisymmetric with `C¹` components off
  the axis.
* **p. 52 and p. 74, the scale.** The paper prints the transformed system and the second half of Appendix D for
  `r = tan β`. The data have `r = κ tan β` with `κ = 22` (p. 65). Lean proves every formula for every `κ > 0`, with
  the factors `κ⁻¹` and `κ⁻²`, and the printed case as `_tan`.
* **p. 53-54, the sign of `X_l`.** The paper prints `X_l = S_l' e_θ`. The stored fields use `-S_l'`, the sign of
  the authors' code. The statements use the printed sign; the bridge lemmas
  (`polarAngularBasis_eq_neg_zonalHarmonicDeriv` and its companions) say that the polar coefficient of the
  stored tables is minus the `X` coefficient of the paper.
* **p. 54, the series.** (5.11) to (5.15) are printed for infinite series. They are proved for finite expansions,
  which is what the truncated construction uses ("we truncate the series in (5.15) up to `L` terms", p. 55). For
  infinite series the formulas need the convergence of the differentiated series, which the paper does not
  discuss.
* **p. 50-52 and p. 74, the notation of the operators.** The rows of `∇_sph Ũ` are directions of
  differentiation, and `Ũ·∇_sph Ũ` contracts the row index (PDEAtlas has the transpose). The `Δ` inside
  `Δ_sph Ũ` is the scalar `Δ_sph`. The tilded operators of p. 52 are the hatted ones of p. 74.
* **p. 51-52, (5.7) and (5.8).** `⟨·,·⟩_sph` is over `r ≤ R`. In (5.7) all four fields are rescaled by
  `x ↦ κx`, not only the velocity. (5.8) is stated with the right side moved to the left and the test velocity
  named `w`. The paper's `λ̃` is `-μ` of `WeakEigenEquation` of level 8.
* **p. 55, (5.18) and (5.19)** are proved in both directions: the printed coefficients satisfy (5.16), and (5.16)
  on any interval forces them, because trigonometric modes of distinct frequencies are independent.
* **p. 55, the ranges in (5.16), (5.18), (5.19).** (5.18) says "for all `m ≥ 1`"; it is proved for
  `1 ≤ m ≤ M + 1`, the range that uses exactly the three printed boundary values (`m = M + 2` would need an unset
  `B_{M+3}`). The first line of (5.19) prints `μ_{2l-1}` with a free `l` in a line for `l = 1`; its second line
  says "for all `l ∈ ℤ₊`" and applies for `l ≥ 2`. (5.16) is stated for `l ≥ 0`; for `l = 0` it does not contain
  `Û^X`, since `μ₀ = 0`. The statements take `μ ≠ 0` as a hypothesis.
* **p. 56, (5.21)** drops the quadratic term `δU·∇δU`. `residual_add` is the exact identity with that term.
* **p. 57, `λ̄`.** The paper does not print the quotient. It says that the residue is orthogonal to `v̄`; the
  quotient `⟪w, v⟫/⟪v, v⟫` is the consequence that is proved.
* **Appendix D.** The printed formulas were compared with the authors' note `docs/technical_notes/ns_terms.md`
  (commit `1e20aa4`). No misprint was found.

## Provenance: steps of Section 5 without a mathematical claim

These have no Lean counterpart. They say how the candidate was found, and the proof does not use them.

* Section 5.1 (pp. 48-49): the constraints (5.2) and (5.3) on the datum, the convex problem for the increment,
  the Barzilai-Borwein step size, the projection onto the solution set by Newton steps, the stopping rule
  `λ < -0.1`.
* Sections 5.3 and 5.4 (pp. 50-52): the truncation radius `R = 20`, the mesh `128 × 64`, the `P2` and `P1`
  elements, the assembly, the eigenvalue solve, the choices of `κ`, Remarks 9 and 10.
* Sections 5.7 and 5.8 (pp. 56-58): the grid and the discrete Fourier transforms of the interpolation, the
  ansatz (5.20) for the correction, the least squares problem (5.22) and the conjugate gradient method, the four
  stages of the candidate, the choice `γ_λ = 0.1`, Algorithm 1 and Figures 1 to 4.

## What stays open in this folder

The proof of Theorems 1 and 2 needs none of these items. Each says why.

* That (5.6) holds if and only if its weak form holds for all test fields (an integration by parts on the half
  plane), and the strong form of the rescaled equation behind (5.7). Not needed: the proof never passes between
  (5.6) and a weak form in spherical components. Its equations are the Cartesian ones, and the residuals of the
  stored fields are those of the Cartesian equations, read in frame components (for instance
  `inner_frame_rawResidual`, `Exact/Odd/ResidualTable.lean`).
* The limit `Û(β, θ) → A(θ)/κ` as `β → π/2` for a field with `r Ũ(r, θ) → A(θ)`. Not needed: the far field of the
  November candidate is the angular datum of its tables (`Exact/Statement/CandidateProfile.lean`), and the far field
  (1.13) of the exact profile is part of `Exact.November.exists_profileEigenpair`.
* The existence and the continuity of the eigenvalue branch of Section 5.1, and the existence of the left
  eigenvector. Not needed: Section 5.1 is how the candidate was found, and the paper calls the derivation formal
  (p. 48). The proof starts from the stored candidate.
* The remark of p. 50 that a simple eigenvalue at an even profile has an even or an odd eigenfunction.
  `isEvenInZ_or_isOddInZ_of_simple` (`Symmetry.lean`, line 580) proves it for classical eigenfunctions (`C²` velocity,
  differentiable pressure) under the hypothesis that the classical eigenfunctions for `λ`, among all `C²` solutions and
  with no condition of decay, are the multiples of one. That hypothesis is strong: at `U = 0` every constant field is
  an eigenfunction for every `λ`, with a linear pressure, so it fails there. The form for weak eigenfunctions in `H¹`
  needs that the reflection maps weak eigenfunctions to weak eigenfunctions, which PDEAtlas has for test fields but not
  for a general weak solution. Not needed: Section 4 restricts every space to the even or the odd axisymmetric class
  (p. 28), so the parity of the eigenfunction is part of the setting and is not derived from simplicity.
* The fourth boundary bullet of p. 50 (the far field) and the remark after (5.4) on the modes `m ≥ 2`. Not needed:
  the far field of the profile is (1.13), as in the second item, and the eigenfunction of Theorem 2 is an element of
  `H¹(ℝ³)³` in `exists_profileEigenpair`. The remark explains why the construction imposes (5.4), so that `ṽ ∈ H²`. The
  proof checks the regularity clauses of Assumption 1 for the stored fields themselves
  (`Exact/Candidates/ApproximateSolution.lean`).
* (5.11) to (5.15) for infinite series, and the remark that (5.17) "lacks smoothness at the origin" (p. 55). Not
  needed: the stored fields are finite expansions. Assumption 1 asks of `Ū` smoothness away from the origin and
  `H¹_loc` (p. 10), which `ApproximateSolution.Profile.of_candidate` (`Exact/Statement/CandidateProfile.lean`) proves
  for every array of the layout, and the smoothness of the exact profile is proved in `Exact/Regularity/`.

## Checking

```sh
lake build Upstream NavierStokesNonuniquenessExact
```

`scripts/PrintAxiomsExactNumerics.lean` prints the axioms of 148 theorems of this folder, of `../Numerics/` and of the
general modules behind them: `propext`, `Classical.choice` and `Quot.sound` only. It also walks the 1,674 theorems of
these modules and finds none that depends on another axiom (the run is listed in [`../README.md`](../README.md)). The
script is not in the public repository: it is in `verification/scripts/` of the Zenodo archive of the paper
([10.5281/zenodo.24760820](https://doi.org/10.5281/zenodo.24760820)).
[`VERIFICATION.md`](../../VERIFICATION.md) (Section 8) has a self-contained file that prints the axioms of the main theorems.
