/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.NovemberSetting
public import NavierStokes.Nonuniqueness.Exact.Candidates.Inverse
public import NavierStokes.Nonuniqueness.Exact.Candidates.Normalization
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.LinearizedResidual
public import PDE.Analysis.MeasureTheory.Integral.CollarEstimate
public import PDE.Fluid.NavierStokes.Stationary.Representative

/-!
# The finite-rank maps of the November data, and the statements (4.77) to (4.84) and (4.87)

## Motivation

Section 4.5.1 of arXiv:2509.25116v3 (p. 43) lists nine bounds on the finite-rank corrections:
`Θ_r^U`, `Θ_r^v` (4.77), (4.78); `Θ_φ^U`, `Θ_∇φ^U`, `Θ_φ^v`, `Θ_∇φ^v` (4.79) to (4.82); `Θ_F^U`
(4.83); `Θ_Q^U` (4.84); `M₅^v` (4.87). Step 3 of Section 4.5.3 (p. 46) adds `Θ_s^v ≤ 33.6`.
Each constant is a supremum over fields `f`. What do the ten bounds say about the authors' data
of November 2026?

## The idea

The maps are built from two families of fields on `ℝ³`. The first is
`q_j = λ̄_j⁻¹ Q ψ̄_j 1_Ω`: the retained eigenfunction `ψ̄_j` of `eig.mat` on `Ω = B(0, 32)`, times
the matrix `Q`, divided by the eigenvalue. `Q` vanishes outside `Ω`, so no cut-off is needed.
The second is the inverse fields `φ_j` of Section 6.4. With `c_j(f) = ⟨f, q_j⟩` the finite-rank
map is `G f = ∑_j c_j(f) φ_j`, (4.26) and (4.46). So every constant is a bound, for all `f`, of
an expression in the numbers `c_j(f)`:

* `Θ_φ = ‖G‖` and `Θ_∇φ = ‖∇G‖` (4.21): the `L²` norms of `G f` and of `∇(G f)`;
* `Θ_Q` (4.32): the sum `∑_j c_j(f)²`;
* `Θ_F` (4.57): the `L²` norm of `∑_j c_j(f) F_j` with `F_j = (φ_j·∇)v̄ + (v̄·∇)φ_j`;
* `Θ_s = 1 + ‖(G^v + (G^v)*)/2‖` (p. 40): one plus the norm of the symmetric part of `G^v`,
  whose quadratic form is `⟨G^v f, f⟩`;
* `Θ_r` (Lemma 3): the quadratic form `∑_j c_j(f) ⟨r_j, f⟩` on the fields of the symmetry
  class with `P f = f`, where `r_j` is the residual of the solve (4.13).

The residual of (4.13) is `r_j = L φ_j - P Q ψ̄_j`, and it is only paired with fields `f = P f`.
For `U` the projection is the Leray projection, so `⟨r_j, f⟩ = ⟨𝓛^U φ_j - Q ψ̄_j, f⟩` for a
divergence-free `f`, with `𝓛^U` the operator (4.1) without its projection. For `v` the
projection is `P_v̄ Π` and the operator is `L₀ = P_v̄ Π (L^U - λ̄)` (p. 38), so
`⟨r_j, f⟩ = ⟨𝓛^U φ_j - λ̄ φ_j - Q ψ̄_j, f⟩` for a divergence-free `f` orthogonal to `v̄`. The
two fields in these pairings are `residualEven j` and `residualOdd j`. A pressure gradient or a
multiple of `v̄` added to them does not change the pairings; the authors' computation adds the
stored pressure and the stored multiplier to make the `L²` norms small.

`M₅^v` bounds the functional `f ↦ ⟨g₀, f⟩` of (4.49) in the dual of the weighted energy norm,
(4.51), where `g₀ = h₀ + ∑_j ⟨h₀, φ_j^v⟩ q_j` and
`h₀ = ½ x·∇v̄ - Δv̄ - (Ū·∇)v̄ + (∇Ū)ᵀ v̄`.

## Main results

All for one example, the November data. `EvenResidualLe` to `EigenvalueFunctionalLe` and
`ThetaSBound` are propositions, and none of them is proved here. The other results are theorems.

* `psiEven`, `psiOdd`, `qEven`, `qOdd`, `coordEven`, `coordOdd`: the retained eigenfunctions as
  functions, the fields `q_j`, and the numbers `c_j(f)`.
* `GEven`, `GOdd`: the finite-rank maps (4.26) and (4.46) on functions.
* `residualEven`, `residualOdd`, `forcingEven`, `h0`, `g0`: the fields in the pairings.
* `EvenResidualLe`, `OddResidualLe`: `Θ_r^U ≤ 4.54·10⁻⁴`, `Θ_r^v ≤ 0.027`, on the even and on the
  odd class.
* `EvenAmplificationLe` to `OddGradAmplificationLe`: `Θ_φ^U ≤ 4.29`, `Θ_∇φ^U ≤ 4.8`, `Θ_φ^v ≤ 52.1`,
  `Θ_∇φ^v ≤ 45.6`.
* `EvenForcingLe`, `EvenCoefficientsLe`: `Θ_F^U ≤ 0.0638`, `Θ_Q^U ≤ 5.25`.
* `EigenvalueFunctionalLe`: `M₅^v ≤ 15` at the mass weight `0.23187`, on the odd class.
* `ThetaSBound`: `Θ_s^v ≤ 33.6`, that is `‖(G^v + (G^v)*)/2‖ ≤ 32.6`.
* `ThetaSBound.abs_integral_inner_add_le`: the form in which p. 40 uses it,
  `|⟨f + G^v f, f⟩| ≤ 33.6 ‖f‖²`.
* `memLp_two_qEven`, `memLp_two_qOdd`, `memLp_two_phiOdd`, `memLp_two_GEven`, `memLp_two_GOdd`,
  `memLp_two_Q_psiEven`, `memLp_two_Q_psiOdd`, `memLp_two_residualEven`,
  `memLp_two_residualOdd`, `memLp_two_fderiv_GEven`,
  `memLp_two_fderiv_GOdd`, `memLp_two_forcingEven`, `memLp_two_h0`, `memLp_two_g0`: the fields
  `q_j`, `φ_j^v`, the images of the two maps and their derivatives, the residual fields, `F_j^U`,
  `h₀` and `g₀` are in `L²(ℝ³)`, so the numbers `c_j(f)` and the pairings and left sides of
  (4.77) to (4.83), (4.87) and of the bound of `Θ_s` are the integrals they look like.
* `decayingFieldBounds_phiEven`, `decayingFieldBounds_phiOdd`, `decayingFieldBounds_GEven`,
  `decayingFieldBounds_GOdd`: the fields `φ_j^U`, `φ_j^v` and the images `G^U f`, `G^v f` are
  decaying fields in the sense of level 8: continuous, in `L²`, with a derivative bounded by
  `C (1 + |x|)⁻³` and second derivatives in `L²`.

## Readings

* Section 4.1 (p. 28) restricts all spaces to a symmetry class: even axisymmetric for `U`, odd
  for `v`. The suprema of `Θ_r` (4.77), (4.78) and of `M₅^v` (4.87) are over the class, as
  printed: the `f ∈ L²` of the class with `P f = f` (divergence free in the sense of
  distributions for `U`, and also orthogonal to `v̄` for `v`), and the divergence-free
  `f ∈ H¹` of the odd class orthogonal to `v̄`. The suprema of `Θ_φ`, `Θ_∇φ`, `Θ_Q`, `Θ_F` and
  `Θ_s` are over all `f ∈ L²(ℝ³)`: the class is not imposed there, because the theorems of
  Sections 4.3 and 4.4 are stated with these bounds on all of `L²`. So each of these seven
  statements implies the printed one. The bounds of Remark 8 do not use the class.
* The norm of the matrix `∇(G f)` is the Frobenius norm (Section 1.7): the squares of the three
  columns are added.
* (4.87) is read as the paper describes it under the display: "a dual weighted-energy bound on
  the eigenvalue functional", at the mass weight `0.23187` of the certificate. It says
  `|⟨g₀, f⟩| ≤ 15 ‖f‖_{H¹,0.23187}` for every divergence-free `f ∈ H¹` orthogonal to `v̄`. The
  number `(‖∇w̄‖² + ‖E‖²/η)^{1/2}` of (4.51) for the stored trial `w̄` is one way to get such a
  bound; the authors' computation uses the projected trial and an allowance for the source.

## Relations

`psiEven j` is the function of `Ball.EigenTable.mode` for `November.evenEigenTable`, through
`PDE.Fluid.Stokes.Ball.sectorValue`; `Q` is `November.Q` (`Compensation/November.lean`); the
inverse fields are `November.phiEven` and `November.phiOdd`
(`Candidates/InverseEven.lean`, `Candidates/Inverse.lean`). The operator `𝓛^U` is
`stationaryVelocityLinearization` of PDEAtlas at `November.Ubar`, and
`SpectralProfile.linearizedVelocityResidual` subtracts `λ̄ φ`. The numbers on the right sides
are the bounds of `ProfileInputs.Certified` and `EigenpairInputs.Certified`
(`Constants/Inputs.lean`). Lemma 3 (`FiniteRank.Setting.abs_capture_sub_residual_le`) takes the
bound of `Θ_r` in the form of `EvenResidualLe`, with `ρ_j = ⟨r_j, f⟩`.
The integrability of the fields rests on level 8's
`DecayingFieldBounds` and `memLp_two_linearizedVelocityResidual`, and on the closure of the
decaying fields under finite combinations, `DecayingFieldBounds.const_smul`, `add` and `sum`
(`Candidates/EigenpairRegularity.lean`).

## What stays open

None of the ten statements is proved in this module. All ten are theorems of the certificate
families of `ExactCert/`, and `November.numericalBounds` (`Candidates/Nonuniqueness.lean`) has
them as fields of the record `Printed`. The link from these statements to the hypotheses of
Propositions 1 and 2 on the truncated balls is not made here.

The integrals in the statements are Bochner integrals, which are zero for a function that is
not integrable. Every field of the statements is proved to be in `L²(ℝ³)`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory SpectralProfile PDE.Fluid.Stokes.Ball NavierStokes.Nonuniqueness.Ball
open CAS.Numerics (binary64DyadicValue)
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

/-- The operator norm on `ℝ^3 →L[ℝ] ℝ^3`, named so that instance search finds it at once. -/
local instance finiteRankOpNormedAddCommGroup : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) :=
  inferInstance
/-- The real scalar action on `ℝ^3 →L[ℝ] ℝ^3`, for the operator norm. -/
local instance finiteRankOpNormedSpace : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance

/-! ### The fields `q_j` and the finite-rank maps -/

/-- The retained even eigenfunction `ψ̄_j^U` of `eig.mat`, `j < 18`, as a function. It is a
representative of an `L²` class on `Ω = B(0, 32)`; only its values on `Ω` matter. -/
def psiEven (j : Fin 18) : ℝ^3 → ℝ^3 := sectorValue 32 false (evenEigenTable.mode j)

/-- The retained odd eigenfunction `ψ̄_j^v` of `eig.mat`, `j < 25`, as a function. -/
def psiOdd (j : Fin 25) : ℝ^3 → ℝ^3 := sectorValue 32 true (oddEigenTable.mode j)

/-- The field `q_j^U = (λ̄_j^U)⁻¹ Q ψ̄_j^U 1_Ω` of (4.22) and (4.26). `Q` vanishes outside
`Ω`, so the product is already the extension by zero. -/
def qEven (j : Fin 18) (x : ℝ^3) : ℝ^3 := (evenEigenTable.eigenvalue j)⁻¹ • Q x (psiEven j x)

/-- The field `q_j^v = (λ̄_j^v)⁻¹ Q ψ̄_j^v 1_Ω` of (4.45) and (4.46). -/
def qOdd (j : Fin 25) (x : ℝ^3) : ℝ^3 := (oddEigenTable.eigenvalue j)⁻¹ • Q x (psiOdd j x)

/-- The number `c_j(f) = (λ̄_j^U)⁻¹ ⟨f, Q ψ̄_j^U⟩_Ω`, the coefficient of `φ_j^U` in `G^U f`. -/
def coordEven (f : ℝ^3 → ℝ^3) (j : Fin 18) : ℝ := ∫ x, ⟪f x, qEven j x⟫

/-- The number `c_j(f) = (λ̄_j^v)⁻¹ ⟨f, Q ψ̄_j^v⟩_Ω`, the coefficient of `φ_j^v` in `G^v f`. -/
def coordOdd (f : ℝ^3 → ℝ^3) (j : Fin 25) : ℝ := ∫ x, ⟪f x, qOdd j x⟫

/-- **The finite-rank map `G^U`**, (4.26), p. 34: `G^U f = ∑_j (λ̄_j^U)⁻¹ ⟨f, Q ψ̄_j^U⟩_Ω φ_j^U`,
as a function on `ℝ³`. -/
def GEven (f : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ^3 := ∑ j, coordEven f j • phiEven j x

/-- **The finite-rank map `G^v`**, (4.46), p. 38: `G^v f = ∑_j (λ̄_j^v)⁻¹ ⟨f, Q ψ̄_j^v⟩_Ω φ_j^v`,
as a function on `ℝ³`. -/
def GOdd (f : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ^3 := ∑ j, coordOdd f j • phiOdd j x

/-! ### Square integrability -/

/-- The field `c Q ψ` of a field `ψ` of the sector space on `Ω = B(0, 32)` is in `L²(ℝ³)`, for
every constant `c`: `Q` is bounded and vanishes outside `Ω`, and `ψ` is in `L²(Ω)`. -/
theorem memLp_two_smul_Q_sectorValue {odd : Bool} (u : sectorSubmodule 32 odd) (c : ℝ) :
    MemLp (fun x ↦ c • Q x ((sectorValue 32 odd u : ℝ^3 → ℝ^3) x)) 2 volume := by
  have hψ : MemLp (sectorValue 32 odd u : ℝ^3 → ℝ^3) 2
      (volume.restrict (Metric.ball (0 : ℝ^3) 32)) := Lp.memLp _
  have hmeas : AEStronglyMeasurable (fun x ↦ Q x ((sectorValue 32 odd u : ℝ^3 → ℝ^3) x))
      (volume.restrict (Metric.ball (0 : ℝ^3) 32)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ^3) (F := ℝ^3)).continuous
      |>.comp_aestronglyMeasurable
        (measurable_Q.aestronglyMeasurable.prodMk hψ.aestronglyMeasurable)
  have hball := (hψ.of_le_mul (c := compensation.operatorBudget) hmeas
    (ae_of_all _ fun x ↦ ((Q x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_Q_le x) (norm_nonneg _)))).const_smul c
  have hind : (Metric.ball (0 : ℝ^3) 32).indicator
      (fun x ↦ c • Q x ((sectorValue 32 odd u : ℝ^3 → ℝ^3) x)) =
        fun x ↦ c • Q x ((sectorValue 32 odd u : ℝ^3 → ℝ^3) x) := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : ℝ^3) 32
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx,
        Q_eq_zero_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hx)]
      simp
  rw [← hind, memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet]
  exact hball

/-- The field `q_j^U` is in `L²(ℝ³)`. -/
theorem memLp_two_qEven (j : Fin 18) : MemLp (qEven j) 2 volume := by
  unfold qEven psiEven
  generalize evenEigenTable.mode j = u
  generalize (evenEigenTable.eigenvalue j)⁻¹ = c
  exact memLp_two_smul_Q_sectorValue u c

/-- The field `q_j^v` is in `L²(ℝ³)`. -/
theorem memLp_two_qOdd (j : Fin 25) : MemLp (qOdd j) 2 volume := by
  unfold qOdd psiOdd
  generalize oddEigenTable.mode j = u
  generalize (oddEigenTable.eigenvalue j)⁻¹ = c
  exact memLp_two_smul_Q_sectorValue u c

/-- The odd inverse field `φ_j^v = -(Φ_j - ⟨Φ_j, v̄⟩ v̄)` is a decaying field in the sense of
level 8: it is a combination of the raw field `Φ_j` and of `v̄`, and both are. -/
theorem decayingFieldBounds_phiOdd (j : Fin 25) : DecayingFieldBounds (phiOdd j) := by
  have hΦ := (rawInverseOdd j).decayingFieldBounds (by rw [rawInverseOdd_scale]; norm_num)
  unfold phiOdd
  generalize (rawInverseOdd j).cartesianVelocity = Φ at hΦ ⊢
  generalize ∫ y, ⟪Φ y, vbar y⟫ = c
  have e : (fun x ↦ -(Φ x - c • vbar x)) = fun x ↦ (-1 : ℝ) • Φ x + c • vbar x :=
    funext fun x ↦ by rw [neg_one_smul, neg_sub, sub_eq_neg_add]
  rw [e]
  exact (hΦ.const_smul (-1)).add (decayingFieldBounds_vbar.const_smul c)

/-- The odd inverse field `φ_j^v` is in `L²(ℝ³)`. -/
theorem memLp_two_phiOdd (j : Fin 25) : MemLp (phiOdd j) 2 volume :=
  (decayingFieldBounds_phiOdd j).memLp_two

/-- The even inverse field `φ_j^U` is a decaying field in the sense of level 8: continuous,
square integrable, with a derivative bounded by `C (1 + |x|)⁻³` and square integrable second
derivatives. -/
theorem decayingFieldBounds_phiEven (j : Fin 18) : DecayingFieldBounds (phiEven j) := by
  have e : phiEven j = fun x ↦ (-1 : ℝ) • (rawInverseEven j).cartesianVelocity x :=
    funext fun x ↦ by rw [phiEven, neg_one_smul]
  rw [e]
  exact ((rawInverseEven j).decayingFieldBounds (rawInverseEven_scale_pos j)).const_smul (-1)

/-- `G^U f` is in `L²(ℝ³)`, for every `f`. -/
theorem memLp_two_GEven (f : ℝ^3 → ℝ^3) : MemLp (GEven f) 2 volume :=
  memLp_finsetSum Finset.univ fun j _ ↦ (memLp_two_phiEven j).const_smul (coordEven f j)

/-- `G^v f` is in `L²(ℝ³)`, for every `f`. -/
theorem memLp_two_GOdd (f : ℝ^3 → ℝ^3) : MemLp (GOdd f) 2 volume :=
  memLp_finsetSum Finset.univ fun j _ ↦ (memLp_two_phiOdd j).const_smul (coordOdd f j)

/-- `G^U f` is a decaying field in the sense of level 8, for every `f`: it is a combination of
the fields `φ_j^U`. So it is continuous, with a derivative and a second derivative in `L²`. -/
theorem decayingFieldBounds_GEven (f : ℝ^3 → ℝ^3) : DecayingFieldBounds (GEven f) := by
  have hφ := fun j ↦ decayingFieldBounds_phiEven j
  unfold GEven
  generalize coordEven f = c
  generalize phiEven = φ at hφ ⊢
  exact DecayingFieldBounds.sum Finset.univ fun j _ ↦ (hφ j).const_smul (c j)

/-- `G^v f` is a decaying field in the sense of level 8, for every `f`: it is a combination of
the fields `φ_j^v`. -/
theorem decayingFieldBounds_GOdd (f : ℝ^3 → ℝ^3) : DecayingFieldBounds (GOdd f) := by
  have hφ := fun j ↦ decayingFieldBounds_phiOdd j
  unfold GOdd
  generalize coordOdd f = c
  generalize phiOdd = φ at hφ ⊢
  exact DecayingFieldBounds.sum Finset.univ fun j _ ↦ (hφ j).const_smul (c j)

/-! ### The residuals of the solves (4.13) -/

/-- The field `𝓛^U φ_j^U - Q ψ̄_j^U 1_Ω`, with `𝓛^U` the operator (4.1) without the Leray
projection. Its Leray projection is the residual `r_j^U` of (4.13), so for a divergence-free
`f ∈ L²` the pairing `⟨r_j^U, f⟩` is the pairing with this field. -/
def residualEven (j : Fin 18) (x : ℝ^3) : ℝ^3 :=
  stationaryVelocityLinearization Ubar (phiEven j) x - Q x (psiEven j x)

/-- The field `𝓛^U φ_j^v - λ̄ φ_j^v - Q ψ̄_j^v 1_Ω`. Its image under `P_v̄ Π` is the residual
`r_j^v` of the solve with the background operator `L₀ = P_v̄ Π (L^U - λ̄)` (p. 38), so for a
divergence-free `f ∈ L²` orthogonal to `v̄` the pairing `⟨r_j^v, f⟩` is the pairing with this
field. -/
def residualOdd (j : Fin 25) (x : ℝ^3) : ℝ^3 :=
  linearizedVelocityResidual Ubar (phiOdd j) lambdaBar x - Q x (psiOdd j x)

/-- The field `Q ψ̄_j^U 1_Ω` is in `L²(ℝ³)`. -/
theorem memLp_two_Q_psiEven (j : Fin 18) : MemLp (fun x ↦ Q x (psiEven j x)) 2 volume := by
  have h2 := memLp_two_smul_Q_sectorValue (odd := false) (evenEigenTable.mode j) 1
  unfold psiEven
  generalize evenEigenTable.mode j = u at h2 ⊢
  simp only [one_smul] at h2
  exact h2

/-- The field `Q ψ̄_j^v 1_Ω` is in `L²(ℝ³)`. -/
theorem memLp_two_Q_psiOdd (j : Fin 25) : MemLp (fun x ↦ Q x (psiOdd j x)) 2 volume := by
  have h2 := memLp_two_smul_Q_sectorValue (odd := true) (oddEigenTable.mode j) 1
  unfold psiOdd
  generalize oddEigenTable.mode j = u at h2 ⊢
  simp only [one_smul] at h2
  exact h2

/-- The field `𝓛^U φ_j^U - Q ψ̄_j^U 1_Ω` is in `L²(ℝ³)`: the inverse field decays with two
derivatives, the profile is bounded with its derivative, and `Q ψ̄_j^U` is in `L²`. -/
theorem memLp_two_residualEven (j : Fin 18) : MemLp (residualEven j) 2 volume := by
  have h1 := (decayingFieldBounds_phiEven j).memLp_two_stationaryVelocityLinearization
    (profile.baseFieldBounds profile_scale_pos)
  unfold residualEven
  exact h1.sub (memLp_two_Q_psiEven j)

/-- The field `𝓛^U φ_j^v - λ̄ φ_j^v - Q ψ̄_j^v 1_Ω` is in `L²(ℝ³)`, for the same reasons: the
field `φ_j^v` is a decaying field. -/
theorem memLp_two_residualOdd (j : Fin 25) : MemLp (residualOdd j) 2 volume := by
  have h1 := memLp_two_linearizedVelocityResidual (profile.baseFieldBounds profile_scale_pos)
    (decayingFieldBounds_phiOdd j) lambdaBar
  unfold residualOdd
  exact h1.sub (memLp_two_Q_psiOdd j)

/-- **The statement (4.77)**, p. 43: `Θ_r^U ≤ 4.54·10⁻⁴`, with `Θ_r` of Lemma 3 (p. 33):
`|∑_j (λ̄_j^U)⁻¹ ⟨f, Q ψ̄_j^U⟩_Ω ⟨r_j^U, f⟩| ≤ 4.54·10⁻⁴ ‖f‖²_{L²}` for every divergence-free
`f ∈ L²(ℝ³)` in the even axisymmetric class, the class of Section 4.1 (p. 28) for `U`. -/
def EvenResidualLe : Prop :=
  ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume → IncompressibleFlow.DistributionallyDivergenceFree f →
    IsEvenAxisymmetric f →
      |∑ j, coordEven f j * ∫ x, ⟪residualEven j x, f x⟫| ≤ 454 / 10 ^ 6 * ∫ x, ‖f x‖ ^ 2

/-- **The statement (4.78)**, p. 43: `Θ_r^v ≤ 0.027`:
`|∑_j (λ̄_j^v)⁻¹ ⟨f, Q ψ̄_j^v⟩_Ω ⟨r_j^v, f⟩| ≤ 0.027 ‖f‖²_{L²}` for every divergence-free
`f ∈ L²(ℝ³)` in the odd axisymmetric class, the class of Section 4.1 (p. 28) for `v`, that is
orthogonal to `v̄`. -/
def OddResidualLe : Prop :=
  ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume → IncompressibleFlow.DistributionallyDivergenceFree f →
    IsOddAxisymmetric f → ∫ x, ⟪f x, vbar x⟫ = 0 →
      |∑ j, coordOdd f j * ∫ x, ⟪residualOdd j x, f x⟫| ≤ 27 / 1000 * ∫ x, ‖f x‖ ^ 2

/-! ### The norms of the finite-rank maps -/

/-- The derivative of `G^U f` is in `L²(ℝ³)`, for every `f`. -/
theorem memLp_two_fderiv_GEven (f : ℝ^3 → ℝ^3) : MemLp (fderiv ℝ (GEven f)) 2 volume :=
  (decayingFieldBounds_GEven f).memLp_two_fderiv

/-- The derivative of `G^v f` is in `L²(ℝ³)`, for every `f`. -/
theorem memLp_two_fderiv_GOdd (f : ℝ^3 → ℝ^3) : MemLp (fderiv ℝ (GOdd f)) 2 volume :=
  (decayingFieldBounds_GOdd f).memLp_two_fderiv

/-- **The statement (4.79)**, p. 43: `Θ_φ^U = ‖G^U‖ ≤ 4.29`, (4.21):
`‖G^U f‖_{L²} ≤ 4.29 ‖f‖_{L²}` for every `f ∈ L²(ℝ³)`. -/
def EvenAmplificationLe : Prop :=
  ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
    ∫ x, ‖GEven f x‖ ^ 2 ≤ (429 / 100) ^ 2 * ∫ x, ‖f x‖ ^ 2

/-- **The statement (4.80)**, p. 43: `Θ_∇φ^U = ‖∇G^U‖ ≤ 4.8`, (4.21):
`‖∇(G^U f)‖_{L²} ≤ 4.8 ‖f‖_{L²}` for every `f ∈ L²(ℝ³)`, with the Frobenius norm of the
matrix. -/
def EvenGradAmplificationLe : Prop :=
  ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
    ∫ x, ∑ i : Fin 3, ‖fderiv ℝ (GEven f) x (EuclideanSpace.single i 1)‖ ^ 2 ≤
      (48 / 10) ^ 2 * ∫ x, ‖f x‖ ^ 2

/-- **The statement (4.81)**, p. 43: `Θ_φ^v = ‖G^v‖ ≤ 52.1`:
`‖G^v f‖_{L²} ≤ 52.1 ‖f‖_{L²}` for every `f ∈ L²(ℝ³)`. -/
def OddAmplificationLe : Prop :=
  ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
    ∫ x, ‖GOdd f x‖ ^ 2 ≤ (521 / 10) ^ 2 * ∫ x, ‖f x‖ ^ 2

/-- **The statement (4.82)**, p. 43: `Θ_∇φ^v = ‖∇G^v‖ ≤ 45.6`:
`‖∇(G^v f)‖_{L²} ≤ 45.6 ‖f‖_{L²}` for every `f ∈ L²(ℝ³)`, with the Frobenius norm of the
matrix. -/
def OddGradAmplificationLe : Prop :=
  ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
    ∫ x, ∑ i : Fin 3, ‖fderiv ℝ (GOdd f) x (EuclideanSpace.single i 1)‖ ^ 2 ≤
      (456 / 10) ^ 2 * ∫ x, ‖f x‖ ^ 2

/-- The field `F_j^U = (φ_j^U · ∇) v̄ + (v̄ · ∇) φ_j^U` of (4.57), p. 40. -/
def forcingEven (j : Fin 18) (x : ℝ^3) : ℝ^3 :=
  fderiv ℝ vbar x (phiEven j x) + fderiv ℝ (phiEven j) x (vbar x)

/-- The field `F_j^U` is in `L²(ℝ³)`: each term is a bounded factor times a square integrable
one. -/
theorem memLp_two_forcingEven (j : Fin 18) : MemLp (forcingEven j) 2 volume :=
  (memLp_two_advectiveDerivative_of_fderiv_bound (decayingFieldBounds_phiEven j).continuous
    (decayingFieldBounds_phiEven j).memLp_two exists_bound_fderiv_vbar).add
    (memLp_two_advectiveDerivative_of_bound decayingFieldBounds_vbar.continuous
      exists_bound_vbar (decayingFieldBounds_phiEven j).memLp_two_fderiv)

/-- **The statement (4.83)**, p. 43: `Θ_F^U ≤ 0.0638`, with `Θ_F` of (4.57):
`‖∑_j (λ̄_j^U)⁻¹ ⟨f, Q ψ̄_j^U⟩_Ω F_j^U‖_{L²} ≤ 0.0638 ‖f‖_{L²}` for every `f ∈ L²(ℝ³)`. -/
def EvenForcingLe : Prop :=
  ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
    ∫ x, ‖∑ j, coordEven f j • forcingEven j x‖ ^ 2 ≤ (638 / 10 ^ 4) ^ 2 * ∫ x, ‖f x‖ ^ 2

/-- **The statement (4.84)**, p. 43: `Θ_Q^U ≤ 5.25`, with `Θ_Q` of (4.32):
`∑_j ((λ̄_j^U)⁻¹ ⟨f, Q ψ̄_j^U⟩_Ω)² ≤ 5.25 ‖f‖²_{L²}` for every `f ∈ L²(ℝ³)`. -/
def EvenCoefficientsLe : Prop :=
  ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
    ∑ j, coordEven f j ^ 2 ≤ 525 / 100 * ∫ x, ‖f x‖ ^ 2

/-- **`Θ_s^v ≤ 33.6`**, p. 46, with `Θ_s^v := 1 + ‖(G^v + (G^v)*)/2‖` of p. 40. The norm of the
symmetric operator `(G^v + (G^v)*)/2` is the supremum of its quadratic form, and that form is
`⟨G^v f, f⟩`. So the bound says `|⟨G^v f, f⟩| ≤ 32.6 ‖f‖²_{L²}` for every `f ∈ L²(ℝ³)`. -/
def ThetaSBound : Prop :=
  ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
    |∫ x, ⟪GOdd f x, f x⟫| ≤ 326 / 10 * ∫ x, ‖f x‖ ^ 2

/-- **The use of `Θ_s^v`**, p. 40: `|⟨v₁ + G^v v₁, v₁⟩| ≤ Θ_s^v ‖v₁‖²_{L²}` with `Θ_s^v = 33.6`,
for every `v₁ ∈ L²(ℝ³)`, from the bound `32.6` of the symmetric part. -/
theorem ThetaSBound.abs_integral_inner_add_le (h : ThetaSBound) {f : ℝ^3 → ℝ^3}
    (hf : MemLp f 2 volume) :
    |∫ x, ⟪f x + GOdd f x, f x⟫| ≤ 336 / 10 * ∫ x, ‖f x‖ ^ 2 := by
  have hff := integrable_inner_of_memLp_two hf hf
  have hGf := integrable_inner_of_memLp_two (memLp_two_GOdd f) hf
  have hsplit : ∫ x, ⟪f x + GOdd f x, f x⟫ =
      (∫ x, ‖f x‖ ^ 2) + ∫ x, ⟪GOdd f x, f x⟫ := by
    simp only [inner_add_left]
    rw [integral_add hff hGf]
    simp only [real_inner_self_eq_norm_sq]
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
  have hG := h f hf
  rw [hsplit]
  calc |(∫ x, ‖f x‖ ^ 2) + ∫ x, ⟪GOdd f x, f x⟫|
      ≤ |∫ x, ‖f x‖ ^ 2| + |∫ x, ⟪GOdd f x, f x⟫| := abs_add_le _ _
    _ ≤ 336 / 10 * ∫ x, ‖f x‖ ^ 2 := by
        rw [abs_of_nonneg h0]
        linarith

/-! ### The eigenvalue functional -/

/-- The field `h₀ = ½ x·∇v̄ - Δv̄ - (Ū·∇)v̄ + (∇Ū)ᵀ v̄` of (4.49), p. 39. -/
def h0 (x : ℝ^3) : ℝ^3 :=
  (1 / 2 : ℝ) • fderiv ℝ vbar x x - PDE.laplacian vbar x - fderiv ℝ vbar x (Ubar x) +
    (fderiv ℝ Ubar x).adjoint (vbar x)

/-- The field `g₀ = (I + (G^v)ᵀ) h₀ = h₀ + ∑_j (λ̄_j^v)⁻¹ ⟨h₀, φ_j^v⟩ Q ψ̄_j^v 1_Ω` of (4.49),
p. 39. -/
def g0 (x : ℝ^3) : ℝ^3 := h0 x + ∑ j, (∫ y, ⟪h0 y, phiOdd j y⟫) • qOdd j x

/-- The field `h₀` is in `L²(ℝ³)`: `ξ·∇v̄` and `Δv̄` are square integrable, `Ū` and `∇Ū` are
bounded, and `v̄`, `∇v̄` are square integrable. -/
theorem memLp_two_h0 : MemLp h0 2 volume := by
  have hv := decayingFieldBounds_vbar
  have hA := profile.baseFieldBounds profile_scale_pos
  have h1 : MemLp (fun x ↦ fderiv ℝ vbar x x) 2 volume :=
    memLp_fderiv_apply_self hv.fderiv_bound (p := 2) (by norm_num)
  have h3 : MemLp (fun x ↦ fderiv ℝ vbar x (Ubar x)) 2 volume :=
    hv.memLp_two_advectiveDerivative_base hA
  have h4 : MemLp (fun x ↦ (fderiv ℝ Ubar x).adjoint (vbar x)) 2 volume := by
    obtain ⟨C, hC⟩ := hA.fderiv_bound
    have hmeas : Measurable fun x ↦ (fderiv ℝ Ubar x).adjoint (vbar x) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ^3) (F := ℝ^3)).continuous.measurable.comp
        (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := ℝ^3)
          (F := ℝ^3)).continuous.measurable.comp (measurable_fderiv ℝ Ubar)).prodMk
            hv.continuous.measurable)
    refine hv.memLp_two.of_le_mul (c := C) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    calc ‖(fderiv ℝ Ubar x).adjoint (vbar x)‖
        ≤ ‖(fderiv ℝ Ubar x).adjoint‖ * ‖vbar x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ Ubar x‖ * ‖vbar x‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ C * ‖vbar x‖ := mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  exact (((h1.const_smul (1 / 2 : ℝ)).sub hv.memLp_two_laplacian).sub h3).add h4

/-- The field `g₀` is in `L²(ℝ³)`. -/
theorem memLp_two_g0 : MemLp g0 2 volume :=
  memLp_two_h0.add (memLp_finsetSum Finset.univ fun j _ ↦
    (memLp_two_qOdd j).const_smul (∫ y, ⟪h0 y, phiOdd j y⟫))

/-- **The statement (4.87)**, p. 43: `M₅^v ≤ 15`, "a dual weighted-energy bound on the
eigenvalue functional" at the mass weight `0.23187`, (4.51):
`|⟨g₀, f⟩| ≤ 15 (0.23187 ‖f‖²_{L²} + ‖∇f‖²_{L²})^{1/2}` for every divergence-free `f ∈ H¹(ℝ³)³`
in the odd axisymmetric class that is orthogonal to `v̄`. -/
def EigenvalueFunctionalLe : Prop :=
  ∀ w : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)), w ∈ oddSectorH1 → Stationary.divergenceCLM w = 0 →
    ∫ x, ⟪Stationary.representative w x, vbar x⟫ = 0 →
      |∫ x, ⟪g0 x, Stationary.representative w x⟫| ≤
        15 * √(23187 / 100000 * ‖Stationary.massCLM w‖ ^ 2 + ‖Stationary.gradientCLM w‖ ^ 2)

end NavierStokes.Nonuniqueness.Exact.November
