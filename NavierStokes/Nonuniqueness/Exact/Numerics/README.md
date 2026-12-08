# Section 7 of Hou, Wang and Yang: the numerical methods

This folder states the items of Section 7 of [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3) (pp. 65-70) as the
paper prints them, together with the K₆ test of p. 33 and Remark 8. The general mathematics behind them is in
`Upstream/SymLean` and `Upstream/PDEAtlas`, written for those libraries. Nothing here is about the November data,
except the two nodes of `Nodes.lean` and `ChainRule.lean`: every other theorem holds for all functions or matrices with
the stated hypotheses. Of this folder, the proof of Theorems 1 and 2 uses declarations of `Matrix.lean`, `Measure.lean`
and `TrigRepresentation.lean` only. The certificates of Section 4.5 use these and the general modules below with the
data. The paragraph after the statement map says how the proof uses the method of each row.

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

| Item of v3 | Page | Lean (namespace `NavierStokes.Nonuniqueness.Exact.Numerics` unless a library is named) | Scope |
|---|---|---|---|
| Section 7, opening: `ρ = κ tan β`, `w = sin β / cos² β`, the inner product `4πκ³ ∫∫ (wF)·(wH) sin θ` | 65 | `weight`, `physical_inner_product`, `physical_inner_product_data` (`κ = 22`) | all pairs of fields of one parity sector with integrable pairing |
| the inner product on the ball `4πR₀³ ∫∫ F·H s² sin θ` | 65 | `ball_inner_product`, `ball_inner_product_data` (`R₀ = 32`) | the same |
| Section 7.1: the four-family expansion | 65 | `eval_eq_fourFamilies` | all `TrigPoly2` tables |
| `sin(nβ)/sin β = U_{n-1}(cos β)` and its two cosine series | 65-66 | `sin_div_sin_eq_chebyshevU`, `oddCosineSeries_mul_sin`, `evenCosineSeries_mul_sin`, `sin_odd_div_sin`, `sin_even_div_sin` | all `n`, `m` |
| `cos((2m+1)β)/cos β = (-1)^m (1 + 2 Σ (-1)^k cos 2kβ)` | 66 | `alternatingCosineSeries_mul_cos`, `cos_odd_div_cos` | all `m` |
| "we never have `cos(2mβ)/cos β`" | 65 | `not_exists_mul_cos_eq_cos_even`, `tendsto_abs_cos_even_div_cos` | all `m` |
| "max frequency smaller than `2M + 10`" | 66 | `weighted_residual_frequency`, `frequency_ceilings`, `frequency_ceilings_november`; for the linearized equation `weighted_linearized_residual_frequency`, `frequency_ceilings_linearized`, `frequency_ceilings_linearized_november`; with the eigenvalue term `weighted_field_frame`, `weighted_eigen_residual_frequency`, `weighted_eigen_residual_frequency_of_coeff`, and the link with level 8 `weighted_field_frame_decaying` | all tables in the layout of the profile; for the eigenvalue term all fields whose tables have only even sines in `β`; every decaying field of level 8; one example |
| "in principle, inner products for `‖E^U‖`, `‖E^v‖` could be evaluated analytically" | 66 | `PDE.Analysis.TrigPoly2.integral_integral_sum_sq_mul_sin_eq_rule` (PDEAtlas: a parity in `β` at `0` and `π/2`), `PDE.Analysis.TrigPoly2.integral_integral_sum_mul_mul_sin_eq_periodRule` (no parity in `β`) | all tables with a parity in `θ` |
| Section 7.2, the seven-point rule with remainder `-(9/1400) h⁹ f⁽⁸⁾(ξ)`, `ξ ∈ (a,b)` | 66 | `newtonCotesSeven` | all `f` of class `C⁸` |
| the error of `Quad` on the square, `3π²/11200` | 66 | `quad`, `quad_error` | all `f` |
| the inner product with `sin θ` | 66 | `quad_error_inner` | all `f`, `g` |
| Leibniz's bound `F_t` | 66 | `leibniz_bound`, `leibniz_bound_of_le` | all finite products, all orders |
| "quadrature is performed separately on its support" | 66 | `integral_eq_integral_support` | all integrands |
| (7.1) | 67 | `abs_le_max_corner_add` | all cells |
| Bernstein's inequality `‖f''‖∞ ≤ M² ‖f‖∞` | 67 | `bernstein_second` | all trigonometric sums |
| (7.2) | 67 | `abs_le_of_grid`, `abs_le_of_grid_quarter` | all grids on a rectangle that carries every absolute value; the quarter period |
| the mean value display for `f_θ`, `|ξ_{i,j+1} - ξ_{i,j}| < 2h_θ` | 67 | `exists_fθ_eq_difference_quotient`, `abs_sub_lt_two_mul_of_mem_consecutive`, `abs_fθ_le_of_first_differences` | all cells |
| the condition `((M_β h_β)² + (M_θ h_θ)²)/8 < 1` | 67 | `GridCondition`, `gridCondition_of_abs_le`, `div_one_sub_le_of_abs_le`, `gridCondition_profile` | all grids; one example |
| Section 7.4, `sup λmax(Q) ≤ max λmax(Q_ij) + (h_s² D_ss + h_θ² D_θθ)/8` and the lower form | 67-68 | `eigenvalues_le_of_cellBound`, `le_eigenvalues_of_cellBound`, `sum_sq_symmetricMatrixFromSix_le` (the factor `√2`) | all symmetric matrix functions with bounded second derivatives |
| "we assume an upper bound `D_ββ`" (the code's chain rule through `tan β`) | 68 | `abs_iteratedDeriv_comp_radius_le`, `abs_iteratedDeriv_weight_le`, `abs_iteratedDeriv_two_comp_radius_le`, `abs_iteratedDeriv_two_comp_compensationArgument_le` | all `F`, all orders, `|β| ≤ 1.01 · arctan(32/22)` |
| the K₆ test: "a numerical LDLᵀ decomposition, the residue is small and diagonal entries are away from 0" | 33 | `k6_test_of_center`, `k6_test_of_ldltRowCheck`, `k6_bound_of_center` | all trial families, all centres |
| Remark 8 | 33 | `norm_finiteRank_sq_le_trace`, `trace_gram_mul_gram_nonneg`, `norm_finiteRank_le_sqrt_trace`, `norm_finiteRank_sq_le_of_upper`, `abs_inner_finiteRank_le_of_upper`; the two equalities as identities of best constants: `form_finiteRank_le_iff`, `abs_form_finiteRank_le_iff` | all finite families |
| Section 7.5, the display of `ψ^Y`, `ψ^Z`, `U^Y`, `U^X`, `U^Z`, `A_{ml}`, `B_{ml}` | 68 | `coeffA_eq_besselJ`, `psiYRadial_eq_besselJ`, `psiYPolar_eq_besselJ`, `psiZProfile_eq_besselJ` (the frame components are `isWeakEigen_meridional`, `isWeakEigen_azimuthal` of `Exact/Ball/BesselEigenpairs.lean`) | all `l ≥ 1`, all `α > 0`, `r > 0` |
| the plane-wave expansion `e^{izt} = ∑ₙ (2n+1) iⁿ j_n(z) P_n(t)` | 68 | `PDE.Analysis.SpecialFunctions.hasSum_exp_legendre`, `hasSum_cos_add_legendre` | all real `z`, all `t ∈ [-1, 1]` |
| `∫_{-1}^{1} e^{izt} P_l(t) dt = 2 iˡ j_l(z)` | 69 | `PDE.Analysis.SpecialFunctions.integral_exp_mul_legendre`, `integral_cos_mul_legendre` | all `l`, all real `z` |
| (7.3) | 69 | `PDE.Analysis.SpecialFunctions.besselJ_add_half_div_sqrt_eq_integral` | all `l`, all `r > 0` |
| the bound after (7.3), `√2/√(π(2k+1)(2l+1))` | 69 | `PDE.Analysis.SpecialFunctions.abs_iteratedDeriv_besselJ_add_half_div_sqrt_le`, `abs_iteratedDeriv_sphericalBesselJ_le_one_div_sqrt` | all `l`, `k`, all `r > 0` |
| the bound of `dᵏU^Z/drᵏ` | 69 | `abs_iteratedDeriv_psiZProfile_le` | all `l`, `k`, all `α > 0`, `r > 0` |
| the recursion `(2l+1) J_{l+1/2}(r)/r^{3/2} = J_{l-1/2}(r)/r^{1/2} + J_{l+3/2}(r)/r^{1/2}` | 69 | `two_mul_add_one_mul_besselJ_div_rpow` | all `l`, all `r > 0` |
| `U^Y`, `U^X` after the recursion | 69 | `psiYRadial_eq_recurrence`, `psiYPolar_eq_recurrence`; in spherical Bessel functions `psiYRadial_eq_regular`, `psiYPolar_eq_regular`, `psiZProfile_eq_regular` | all `l ≥ 1`, all `α > 0`, `r > 0` |
| the bounds of `∂_r^k U^Y`, `∂_r^k U^X` | 69 | `abs_iteratedDeriv_psiYRadial_le`, `abs_iteratedDeriv_psiYPolar_le` (the sharp form with `2l+1`); `abs_iteratedDeriv_psiYRadial_le_printed`, `abs_iteratedDeriv_psiYPolar_le_printed` (as printed, with `√(2l+1)`) | all `l ≥ 1`, `k`, all `α > 0`, `0 < r ≤ ρ` |
| `‖dᵏS_l/dθᵏ‖∞ ≤ lᵏ` | 69 | `PDE.Analysis.SpecialFunctions.abs_iteratedDeriv_zonalHarmonic_le`, and `abs_iteratedDeriv_zonalHarmonicDeriv_le` for `S_l'` | all `l`, `k` |
| `‖∂_r^j ∂_θ^k ψ^Y‖ ≤ lᵏ M^Y + l^{k+1} M^X`, `‖∂_r^j ∂_θ^k ψ^Z‖ ≤ l^{k+1} M^Z` | 69 | `psiY_mixed_bound`, `psiZ_mixed_bound` | all orders, all points |
| the bound of `∂_r^j ∂_θ^k ψ^{Q,i}` | 70 | `psiQ_mixed_bound` | all finite families of modes, all `r > 0` |
| the enclosure of `J_{l+1/2}([a, b])` by the chord and `(b-a)²/8 · sup|J''|` | 70 | `PDE.Analysis.SpecialFunctions.abs_besselJ_add_half_sub_linearInterpolant_le`, `besselJ_add_half_mem_Icc_of_endpoints` (the hull of the endpoint values), with the explicit bound of `J''` of the next row in place of the supremum. The form with the supremum is the case of `PDE.Analysis.Approximation.abs_sub_linearInterpolant_le_uniform` (every `f` whose second derivative is bounded by `M` on the interval) where `M` is the supremum of `J''`, and is not stated for `J_{l+1/2}`. The proof of Theorems 1 and 2 does not use this row: no module of the library imports `Bessel.lean`, the only importer of `ChordEnclosure.lean` | all `l`, all `0 < a < b` |
| the bound of `J''_{l+1/2}(z)` | 70 | `PDE.Analysis.SpecialFunctions.abs_iteratedDeriv_two_besselJ_add_half_le` | all `l`, all `z > 0` |
| the support boundary `ρ = 32` as a node | 65 | `supportAngle`, `tan_supportAngle`, `supportAngle_trig`, `supportAngle_rotation` | one example, 80 bits |
| the grid of `12000` steps on `[0, arctan(32/22)]` of the code | 65 | `supportStep`, `supportAngle_fraction_rotation` | one example, 120 bits |
| an angle given as a fixed-point number (the route for the arguments of the compensation matrix at such nodes) | 65 | `halfAngleStep`, `halfAngle_taylor_rotation` | one example, the angle `1/2`, 80 bits; not a node of the paper |
| the argument `(π/2)(22/32) tan β` of the compensation matrix at the middle node `β = arctan(32/22)/2` of that grid, and the basis at its multiples | 65 | `compensationArgumentMid`, `abs_compensationArgumentMid_sub_le`, `compensationArgumentMid_rotation` | one example, 120 bits |

The proof of Theorems 1 and 2 meets the rows of this map in three ways.

* The method is used through a general form. The inner products of p. 65, through `QuadrantIntegration.lean`.
  The tables of Section 7.1, through `PDE.Analysis.TrigPoly2` of PDEAtlas, and the quotients of pp. 65-66, through its
  `TrigPoly2Quotient.lean` (`divSinβ`, `divCosβ` and their values). The frequency ceilings, through
  `TrigRepresentation.lean` (`weighted_eigen_residual_frequency_of_coeff`, applied in `Exact/Odd/ResidualTable.lean`).
  The exact rules, through the two theorems of PDEAtlas in their row.
  (7.1), through `PDE.Analysis.Approximation.abs_le_of_abs_corner_le`. Bernstein's inequality, (7.2) and its grid
  condition, through `Bernstein.lean`, `TrigPoly2Bernstein.lean` and `FrequencyClosure.lean`. Section 7.4, through
  `MatrixInterpolation.lean`. The K₆ test, through `k6_test_of_center` (used in `Exact/FiniteRank/MatrixTests.lean`) and
  `CenterLDL.lean`. The upper bounds of Remark 8, through `FiniteRankNorms.lean`.
* The method is replaced. Section 7.2: no certificate uses the seven-point rule. The certificates use the exact rules,
  and on the ball a rational Hermite rule. The mean value display of p. 67: the certificates use the sharper lemma of
  `FiniteDifference.lean` (see the readings). Section 7.5: the certificate of (6.6) encloses the radial factors at the
  nodes of that Hermite rule (see the last section of this file). The chain rule of `ChainRule.lean`: the certificate
  of (4.71) carries the cell bound of `Q` along `r = 22 tan β` one cell at a time
  (`Exact.Expansion.matrixCellBound_comp_tan`, `Exact/Compensation/RadialBounds.lean`).
* The rest is not needed: the remark on `cos(2mβ)/cos β`, the two equalities of Remark 8, and the four rows of nodes at
  the end, whose examples no certificate uses.

## General theorems behind them

| Module | What it proves | Scope |
|---|---|---|
| `Upstream/SymLean/Continuum/Quadrature/PeanoRemainder.lean` | `n` integrations by parts against a kernel chain; Taylor's formula with the integral remainder within a set; the Peano kernel of a rule, its integral, the error bound for a one-signed kernel, the remainder in mean value form with the point in the open interval; `PanelRule.ofPeanoKernel` | every normalized rule exact to degree `m ≥ 1` |
| `.../Quadrature/GlobalBound.lean` | the composite error from one bound of the derivative | every `PanelRule` |
| `.../Quadrature/NewtonCotesSeven.lean` | the seven-point rule: exact to degree 7, kernel negative on `(0,1)`, remainder, `PanelRule 8` with denominator `1567641600`, composite bound `(3/2800)(b-a)h⁸` | one rule |
| `.../Quadrature/TensorComposite.lean` | the error of a product of composite rules on a rectangle | every pair of rules, the second with nonnegative weights |
| `Upstream/SymLean/Numerics/ArctanRotation.lean` | cosines and sines of `k arctan(a/b)` in integers from one integer square root, error `4k` units | every fraction, every precision |
| `Upstream/SymLean/Numerics/FractionRotation.lean` | cosines and sines of `k A/N` for an angle `A ∈ [0, 3]` from a base that is certified by where its `N`-th rounded rotation power lands, error `13k + (9/4) δ k/N` units; the kernel form for `A = arctan(a/c)` | every base with the stated checks, every `N`, every precision |
| `Upstream/SymLean/Numerics/TaylorRotation.lean` | cosines and sines of the multiples of an angle `x ∈ [0, 3]` known within a tolerance: a base within `δ₀` of `2^p (cos x, sin x)` gives the powers within `13k + (9/4)(δ₀ + 5)k` (`rotationIterate_base_approx`); the base of the fixed-point Taylor sums at an enclosure of `x` (`abs_trigTaylor_sub_le`, `rotationIterate_taylor_approx`); the enclosure of `x = (π/2)(a/q) tan β` from fixed-point values of `cos β`, `sin β` and `piFixed` (`abs_halfPi_mul_tan_sub_le`) | all bases with modulus within `2^p` of `4^p`, all `k` with `20k ≤ 2^p`; all fractions `a/q` |
| `Upstream/SymLean/Numerics/MatrixPerturbation.lean`, `MatrixEigenvalues.lean`, `CenterLDL.lean` | Schur weights and upper matrices; a centre with a residue bound; Weyl's inequality in form and eigenvalue versions; the centre form of the dense and of the packed LDLᵀ check; Sylvester's test at a vertex | all real matrices of every size; `3 × 3` for Sylvester |
| `Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/Bernstein.lean` | `trigSums σ E`; the interpolation formula of Riesz and Boas; Bernstein's inequality with the sharp constant, every order | every finite trigonometric sum with real frequencies, values in a normed space |
| `.../Trigonometric/TrigPoly2Bernstein.lean`, `Reflection.lean` | sections of a table are trigonometric sums; (7.2) for a table on the quarter period; a function with reflection parities takes every absolute value on the quarter or half period | all tables; all functions with the parities |
| `.../Trigonometric/PeriodRule.lean` | discrete orthogonality at the `2N` points `j π/N`; the weights that reproduce a functional with given moments; `∫₀^{π/2} f` from the samples of `f` on the full period; the exact rule for `∫∫ (∑ p_c q_c) sin θ` over the quarter domain with no parity in `β`; the weights from a table of approximate cosines and sines; the quarter-period moments are rational | all trigonometric polynomials of degree below `N`; all tables with a parity in `θ` |
| `Upstream/PDEAtlas/Analysis/Approximation/FiniteDifference.lean` | the code's lemma: `|D_h^m f - f⁽ᵐ⁾| ≤ (m h²/24) ‖f⁽ᵐ⁺²⁾‖`, `‖f⁽ᵐ⁾‖ ≤ max|D_h^m f| + ((m+3)/24) h² ‖f⁽ᵐ⁺²⁾‖`, two variables | all orders, all derivative chains |
| `.../Approximation/FiniteDifferenceMeanValue.lean` | the printed mean value argument at every order, `((m+1)h)²/8`, and `(m+3)/24 ≤ (m+1)²/8` | all orders |
| `.../Approximation/FrequencyClosure.lean` | the closure `S/(1-a)`; (7.2) from cells and on a finite grid; its order-`m` extension with finite differences; the code's special mode, with an explicit bound in `β` and Bernstein's inequality in `θ` alone (`abs_le_of_centralDiff_of_transverse_mem_trigSums`) | all functions with trigonometric sections |
| `.../Approximation/DerivativePadding.lean` | the padding count `P(k) = q(q+1)/2` (10 and 15 layers) and the downward recursion | all chains |
| `.../Approximation/MatrixInterpolation.lean` | the interpolation error of a quadratic form with matrix entries, upper and lower bounds from the four vertices, eigenvalue forms | all matrix functions with entrywise second-derivative bounds |
| `Upstream/PDEAtlas/Analysis/Matrix/DeflatedCertificate.lean`, `GramMismatch.lean` | the deflated matrix `τB - A + (AV)Λ⁻¹(AV)ᵀ` and its certificate; ε₃ and ε₄ by Frobenius sums | all matrices |
| `Upstream/PDEAtlas/Analysis/Operator/FiniteRankPairings.lean` | a quadratic expression in finitely many pairings is bounded by `t M(f, f)` for all `f` if and only if `(W y)ᵀ K (W y) ≤ t yᵀ W y` for all `y`, with the Gram matrix `W`; the two-sided form; the norm of `f ↦ ∑ M(aⱼ, f) bⱼ` | all symmetric positive semidefinite forms, all finite families, dependent or not |
| `Upstream/PDEAtlas/Analysis/InnerProductSpace/FiniteRankNorms.lean` | `‖T f‖² ≤ tr(C D) ‖f‖²` for `T f = Σ ⟪f, a_j⟫ b_j`, the trace is nonnegative, bounds from upper matrices | all finite families |
| `Upstream/PDEAtlas/Analysis/Calculus/BellCompositionBounds.lean`, `.../Trigonometric/TanDerivBounds.lean` | derivative bounds of a composition by the Bell recurrence; `tan⁽ᵏ⁾ = P_k(tan)` and the bounds of `tan` and `tan/cos` | all orders |
| `Upstream/PDEAtlas/Analysis/SpecialFunctions/SphericalBessel/IntegralRepresentation.lean` | the Cauchy-Schwarz inequality with a weight on an interval; derivatives of `∫ cos (z t + ψ) w(t) dt`; `∫ cos (z t + ψ) P_l = 2 cos (ψ + lπ/2) j_l(z)`; every derivative of `j_l` as an integral; `|j_l⁽ᵏ⁾| ≤ 1/√((2k+1)(2l+1))`; (7.3) with Mathlib's `besselJ` | all degrees, all orders, all real arguments |
| `Upstream/PDEAtlas/Analysis/SpecialFunctions/Bessel/ChordEnclosure.lean` | two derivatives of `√r g(r)`; `J''_{l+1/2} = -g/(4 r√r) + g'/√r + √r g''` with `g = √(2/π) j_l`; the bound of `J''` and the chord enclosure with the remainder `√(2/((2l+1)π)) (1/(4a√a) + 1/(√3√a) + √b/√5)(b-a)²/8` | all degrees, all `0 < a < b` |
| `Upstream/PDEAtlas/Analysis/Calculus/Taylor/GlobalRemainder.lean`, `.../SphericalBessel/DerivativeBounds.lean` | Taylor's theorem with a bound of the next derivative on the line, on both sides of the centre, with `(m+1)!`; derivative bounds of `j_l(α r)` and of combinations with a power; the Taylor cell bound `|j_l(x) - T_d(x)| ≤ |x-a|^(d+1)/((d+1)! √((2d+3)(2l+1)))`; `j_l⁽ᵏ⁾(x)` as a rational combination of `j_{l-k}(x), …, j_{l+k}(x)` (`iteratedDeriv_sphericalBesselJ_eq_ladder`); values on a cell from approximate centre values (`abs_sum_iterate_sphericalBesselLadder_sub_le`) | all functions of class `C^(m+1)`; all degrees, orders and centres |
| `.../SphericalBessel/CellEvaluation.lean`, `Upstream/SymLean/Numerics/NatHorner.lean` | programs for `j_l` at the nodes of a cell from one centre: the table of the ladder applied to the centre values (`sphericalBesselLadderTable`), whose entries are within `ε` of `j_l⁽ᵏ⁾(a)` (`abs_getD_sphericalBesselLadderTable_sub_iteratedDeriv_le`); the rational Taylor sum within `3ε + |h|^(d+1)/(d+1)!` (`abs_sphericalBesselCellSum_sub_le`, kernel form `abs_sphericalBesselJ_sub_le_of_cellCheck`, and `_of_near` for arguments known to a tolerance); the fixed-point values at the nodes `a ± i/m` by Horner's rule on integers and on natural numbers, within `(d+1) mᵈ/2^s + 3ε + |i/m|^(d+1)/(d+1)!` after one Boolean check of the centre (`abs_sphericalBesselCellInt_sub_le`, `abs_sphericalBesselCellNat_sub_le`, and `abs_sphericalBesselCellNat_sub_le_of_near` for arguments `α r` with `α` known to a tolerance); Horner's rule on natural numbers (`CAS.Numerics.natHornerDown_eq_sum`) | all centres, degrees, orders, scales, all `|h| ≤ 1`; two examples in `Bessel.lean` (`sphericalBesselJ_two_cell_value`, `sphericalBesselJ_two_cell_fixed`) |
| `.../SphericalBessel/PlaneWave.lean` | `(2n+1)|j_n(z)| ≤ |z|ⁿ/n!`; the plane-wave expansion at every point of `[-1, 1]`, real and complex form | all real `z` |
| `Upstream/PDEAtlas/Analysis/SpecialFunctions/Legendre/ZonalBernstein.lean` | `|S_l| ≤ 1`, `S_l ∈ trigSums l ℝ`, `|S_l⁽ᵏ⁾| ≤ lᵏ` | every degree |
| `Upstream/PDEAtlas/CoordinateSystems/Spherical/QuadrantIntegration.lean` | the integral of an axisymmetric, reflection even function over `ℝ³` and over a ball as an integral over the quarter domain | all integrable such functions |

## Readings of this folder

These readings are kept in this file. The ledger of `../README.md` points to them from its reading on Sections 5
and 7 and Appendices C and D, and does not number them.

* **p. 65, the inner products.** `F`, `H` are the fields at radius `κ tan β` and polar angle `θ`. The formula needs
  `F · H` integrable, and the factor 2 of the equator needs `F · H` even under `θ ↦ π - θ`. "In the same prescribed
  parity sector" is read as: both fields have the same reflection sign. For fields of opposite sectors the printed
  formula is false in general. "Equivalently, on the ball" is read as the integral over `B(0, R₀)`.
* **p. 65-66, the quotients.** `sin(nβ)/sin β = U_{n-1}(cos β)` needs `sin β ≠ 0`, which the printed line does not
  say. The multiplied forms hold everywhere and are the theorems; the quotients are corollaries.
* **p. 66, "smaller than `2M + 10`".** `M` is a frequency. The proved ceiling of the weighted residual of tables of
  degree `(M_β, M_θ)` is `(2M_β + 9, 2M_θ + 9)`.
* **p. 66, "could be evaluated analytically".** The exact rules are this evaluation. No certificate uses the
  seven-point rule. The certificates use the exact rules, also where the seven-point rule would have no room at the
  code's derivative bounds ((4.65), (4.66), (4.77), (4.85): the budget is 1.003 to 1.03 times the remainder). The components of the odd sector mix parities at `β = 0` (the
  authors' note `symmetry_and_domains.md`, lines 189-221), so their rule samples the full period in `β`
  (`integral_integral_sum_mul_mul_sin_eq_periodRule`, with `Mβ + Nβ < N` and `2N` nodes).
* **p. 66, the remainder has `ξ` in the open interval.** The proof needs the Peano kernel to be negative inside the
  panel, not only nonpositive; `newtonCotesSevenRule.peanoKernel_neg` proves it.
* **p. 66, the functions are smooth on the line.** `newtonCotesSeven`, `quad_error` and `leibniz_bound` are stated
  for `ContDiff` functions with `iteratedDeriv`. The versions for functions that are smooth on the interval only are
  in `Upstream/SymLean`. `Quad` is the iterated rule and the double integral is the iterated one.
* **p. 67, (7.2) needs two things that are not printed.** `f` has to be bounded on the plane, and the sampled
  rectangle has to carry the supremum over the plane ("a full period or a symmetry-reduced domain with the same
  absolute supremum"). Both are hypotheses of `abs_le_of_grid`, so a wrong domain cannot pass. `abs_le_of_grid_quarter` discharges
  the second for functions with reflection parities.
* **p. 67, the printed frequencies are below the wavenumbers of the arrays** (`M_β = 1400`, `M_θ = 700`; `600`,
  `300`). The code never uses them. Its ceilings are `(2810, 1410)`, `(610, 310)`, `(2010, 1010)`, `(1210, 610)`, and
  in Step 7 also `(2020, 1020)` and `(2040, 1040)`; for `Q` in the variable `s` the real frequencies `(300π, 300)`.
  The theorems take the frequency as a real parameter.
* **p. 67, the refinement.** The paper prints a mean value argument (`FiniteDifferenceMeanValue`). The code uses a
  sharper lemma (`FiniteDifference`): the allowance is `(m+3)h²/24` instead of `((m+1)h)²/8`, a factor `243/11` at
  order 8. The certified numbers need the sharper one. The printed argument also loses the two end cells of the grid:
  the mean value points bracket only `[θ₁, θ_N]`.
* **p. 68, `D_ββ`.** The paper assumes the bound. The code gets it by the chain rule through `s = (κ/R₀) tan β` on
  `|β| ≤ 1.01 · arctan(32/22)`, followed by the refinement. `ChainRule.lean` has the chain rule; it asks for bounds of
  the outer function on the image of that interval, which reaches `s ≈ 1.021`, beyond the support of `Q`.
* **p. 68-69, the order of the argument.** The paper takes the plane-wave expansion as known and reads the
  integral of `e^{izt} P_l(t)` off it by orthogonality. Lean proves the integral first, through the spherical
  Bessel equation and the uniqueness of its regular solution, and then the expansion from the integral and the
  completeness of the Legendre functions. Both displays and (7.3) are theorems; no misprint was found in them.
* **p. 69, the bounds of `U^Y` and `U^X` print `√(2l+1)` where the derivation gives `2l+1`.** The recursion
  divides by `2l+1`, so the Bessel part of the bound has `√(π(2k+1)) (2l+1)` in the denominator. The printed
  bounds are true and larger by the factor `√(2l+1)`. Both forms are theorems; the certificates need the sharp
  one, which is what the code uses (`src/My_Bessel.jl`, lines 592-614).
* **p. 69, "all following norms taken on `[0, 1]`".** The statements hold at every `r > 0`, with the power
  `r^(l-1)` bounded on `0 < r ≤ ρ` for a radius `ρ` of one's choice (`1` in the paper, `1.1` in the code). At
  `r = 0` the printed formulas are `0/0`; the regular forms extend the factors to the line.
* **p. 33, the K₆ test.** The paper prints a centre with an LDLᵀ decomposition and a small residue; the code runs an
  interval LDLᵀ. Lean follows the paper (`k6_test_of_ldltRowCheck`).
* **Remark 8.** The two equalities are stated as identities of best constants, without square roots: a number
  `t ≥ 0` bounds the left side for all `f` if and only if `(W y)ᵀ K (W y) ≤ t yᵀ W y` for all `y`
  (`form_finiteRank_le_iff`, `abs_form_finiteRank_le_iff`). PDEAtlas proves the two equalities with
  Mathlib's square root of a positive semidefinite matrix (`PDE.Analysis.Operator.norm_finiteRank_sq`,
  `norm_symmetricPart_finiteRank`, `PDE/Analysis/Operator/FiniteRankNormIdentities.lean`, lines 274 and 303). No
  certificate needs the equalities. The certificates use the upper bounds
  (`norm_finiteRank_sq_le_of_upper`, `abs_inner_finiteRank_le_of_upper`), which is what the code tests.
* **(4.16).** The paper prints `‖1 - G^{1/2} Λ⁻¹ G^{1/2}‖`; the code bounds the Frobenius norm of
  `1 - Λ^{-1/2} G Λ^{-1/2}`. `PDE.Analysis.abs_sub_sum_sq_div_le_of_relative` is the link.

## What stays open in this folder

* Section 7.5: the endpoint values of the enclosure of p. 70 are computed by the authors with a ball arithmetic
  library. PDEAtlas has kernel programs for one value (`sphericalBesselInterval`, `sphericalBesselNatGridBounds`).
  For the nodes of a cell there are now programs with their proofs (`SphericalBessel/CellEvaluation.lean`): one
  table of the ladder for each centre, and at each node a rational Taylor sum or Horner's rule in fixed point.
  Measured in the kernel at the centre `50` with 121 degrees and the order 24: 13 s for the enclosures at the
  centre; at each node and degree 28 ms for the rational sum, about 4 ms for the integer form and about 1.8 ms
  for the form on natural numbers, also with the denominators of 95 bits that arguments `α r` need. Open: the
  tables of the radial factors of the ball modes at the nodes of the seven-point rule (a certificate family, with its
  own pilot and with enclosures of the roots and of the constants `A`, `B`), and a version that evaluates all
  nodes of a cell at once on packed rows. This is the paper's own route of Section 7.5. No certificate needs it, and
  Theorems 1 and 2 do not need it: the certificate of (6.6) uses the rational Hermite rule on 768 nodes (24 panels of 32), with kernel-checked
  enclosures of both components of the radial factors of the 1257 even and the 1260 odd modes at every node
  (`Ball.abs_evenRadialNodeValue_sub_le`, `Ball.abs_oddRadialNodeValue_sub_le`, level 8's
  `Ball/RadialNodeValues.lean`, lines 196 and 222) and derivative bounds from `|j_l⁽ᵏ⁾| ≤ 1`
  (`Ball.iteratedDerivBoundOn_basisFrameRadial`, `Ball/RadialBounds.lean`, line 112).
* The frequency statement for the eigenvalue residual and the trial fields is proved for the operator side
  (`weighted_linearized_residual_frequency`, degrees `Kβ + Mβ + 3`, `Mβ + 4`, `Kθ + Mθ + 1`, below the code's
  ceilings `(2010, 1010)`, `(1210, 610)`, `(610, 310)`), and with the eigenvalue term for every field whose
  tables have only even sines in `β` (`weighted_eigen_residual_frequency_of_coeff`: the tables are then `cos β`
  times tables and the term does not raise the degree; without that the weighted term is `tan β` times a table,
  `weighted_field_frame`). Level 8 proves the coefficient property for its stored odd and decaying fields
  (`velocityTrig_coeff_of_even`). The instance for the odd sector is proved for every stored odd field, so nothing
  of this item is open: `Eigenpair.CandidateCoefficients.laterVelocityTrig_coeff_of_even`
  (`Exact/Odd/SineTables.lean`, line 333) is the coefficient property, `inner_frame_laterResidual` applies
  `weighted_eigen_residual_frequency_of_coeff` with it (`Exact/Odd/ResidualTable.lean`, line 182), and
  `inner_frame_rawResidual` (line 206) gives the table of the whole residual. The certificate of (4.66) integrates
  that table (`eval_rawResidualTrig_node`, `ExactCert/EigenResidual/Chain.lean`, line 593, and
  `Exact.EigenResidual.eigenpair_residual_le`, `ExactCert/EigenResidual/Bound.lean`, line 83).

## Planning the grids (floating point, not a proof)

For twelve numbers of Section 4.5.1 the saved output of the authors' notebooks holds the threshold that was tested,
or one end of an enclosure, and not the value. A certificate cannot size its grid against a room it does not know.
`NavierStokes/Nonuniqueness/Computation/Exact/plan-grids.py` recomputes these numbers in floating point from the
tables of `Exact/Data` (Gauss-Legendre rules, numpy and scipy; (4.74) and (4.75) by `check-q-matrix.py`). These two
programs, `nc7_kernel.py` and the script `scripts/PrintAxiomsExactNumerics.lean` below are not in the public
repository. They are in the Zenodo archive of the paper ([10.5281/zenodo.24760820](https://doi.org/10.5281/zenodo.24760820)):
the programs in its folder `generation/NavierStokes/Nonuniqueness/Computation/Exact/`, the script in
`verification/scripts/`. Nothing is
proved from them and no Lean file reads them: they size grids, and each certificate confirms its size with its own
pilot. Values of 2026-11-26. From (4.77) on, two grids agree to ten digits or more; (4.71) is sampled on 9600 by
4800 cell midpoints and on the edge of the ball (resolution `3e-5` in the ball), and (4.74), (4.75) are computed
on 1600 by 260 nodes:

| Number | Printed bound | Float value | Room |
|---|---|---|---|
| (4.71), smallest eigenvalue of `sym ∇Ū + Q` in the ball; outside | `-0.1909` | `-0.189959`; `-0.172436` | `9.4e-4`; `1.85e-2` |
| (4.74) `K₆^U`; (4.75) `K₆^v` | `0.449`; `0.445` | `0.4488094`; `0.4440638` | `1.9e-4`; `9.4e-4` |
| (4.77) `Θ_r^U` | `4.54e-4` | `2.5523e-4` | `1.99e-4` |
| (4.78) `Θ_r^v` | `0.027` | `0.0235876` | `3.4e-3` |
| (4.79) `Θ_φ^U`; (4.80) `Θ_∇φ^U` | `4.29`; `4.8` | `4.250424`; `4.742674` | `0.040`; `0.057` |
| (4.81) `Θ_φ^v`; (4.82) `Θ_∇φ^v` | `52.1`; `45.6` | `51.90489`; `45.41699` | `0.195`; `0.183` |
| (4.84) `Θ_Q^U` | `5.25` | `5.246287` | `3.7e-3` |
| (4.87) `M₅^v` at `η_v = 0.232`, without the term of the coefficient radii | `15` | `14.93862` | `0.061` |
| `Θ_s^v` (p. 46) | `33.6` | `33.51574` | `0.084` |

The script also computes four numbers that the notebooks do save, and agrees with them: (4.66) `4.549313e-6`
(saved `4.549314e-6`), (4.83) `0.0637164` (saved `[0.0637154, 0.0637174]`), (4.85) `0.6592128` (saved `0.6592127`),
and for (4.87) it stays below the authors' certified `14.94861`.

Four things it found that a certificate has to know:

* (4.77): the value is 56 percent of the bound, so the seven-point rule of Section 7.2 has room when the eighth
  derivative of the integrand is bounded near its size. Sampled in floating point, 1,090 to 3,220 intervals in `β`
  on the support of `Q` are enough for the Gram matrices with `Q` of (4.77), (4.78) and (4.87), fewer for the
  others, where the authors use 12,000.
* The weighted residual of an inverse field does not vanish at `β = 0`: `w ∇p` keeps the angular derivative of the
  stored pressure there, and `w Δφ` the `β`-derivative of the numerator of `1/r²`. A rule with a node at the origin
  has to take these limits. For the odd fields the integrand of the residual Gram matrix is largest there.
* (4.71): the smallest eigenvalue of `sym ∇Ū + Q` is flat across the ball (`-0.18996` to `-0.18977` in 16 radial
  bands), so the room `9.4e-4` is needed everywhere. With second derivative bounds near the sampled ones a cover by
  the estimate of Section 7.4 has about `8e5` cells in 16 bands, against `1.15e9` vertices in the authors' run.
* (4.68), (4.69), (4.86): the notebooks bound each component by its own supremum. The supremum of the pointwise
  norm, which is what the paper prints, is smaller: `0.02846` against `0.0319`, `0.03832` against `0.0432`,
  `0.2831` against `0.37` (sampled). It leaves 11 to 23 percent of room, where the componentwise form leaves
  about 1 percent.

## Checking

```sh
lake build Upstream NavierStokesNonuniquenessExact
```

`scripts/PrintAxiomsExactNumerics.lean` prints the axioms of 148 theorems of this folder, of `../Construction/` and of
the general modules behind them: `propext`, `Classical.choice` and `Quot.sound` only. It also walks the 1,674 theorems of
these modules and finds none that depends on another axiom (the run is listed in [`../README.md`](../README.md)).
[`VERIFICATION.md`](../../VERIFICATION.md) (Section 8) has a self-contained file that prints the axioms of the main theorems.

The Bernstein table of the Peano kernel (54 natural numbers over `2370274099200`) is computed in exact rational
arithmetic by `NavierStokes/Nonuniqueness/Computation/Exact/nc7_kernel.py`; the kernel checks it by `ring` in
`newtonCotesSevenRule.peanoKernel_cell`.
