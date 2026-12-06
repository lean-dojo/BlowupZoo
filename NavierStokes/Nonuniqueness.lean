/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Certificates
public import NavierStokes.Nonuniqueness.Eigenvalue.FrozenCertificates
public import NavierStokes.Nonuniqueness.ProfilePerturbation
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FrozenOddFields
public import NavierStokes.Nonuniqueness.Statement.OfUnstableProfile
public import NavierStokes.Nonuniqueness.UnstableCorrection
public import PDE.Fluid.NavierStokes.Nonuniqueness.SuitableFamily
import NavierStokes.Nonuniqueness.Eigenvalue.UnstableEigenvalue
import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMapNorms
import NavierStokes.Nonuniqueness.Profile.SobolevRegularity
import NavierStokes.Nonuniqueness.Profile.WeakDivergence

/-!
# The nonuniqueness theorem of Hou, Wang and Yang from its certificates

`NonuniquenessCertificates F` collects the certificates of Hou, Wang and Yang's construction
(arXiv:2509.25116v2) for a family `F` of nineteen even finite-rank fields of positive scale:
the profile certificates `ProfileCertificates F` (residual energy, fluid compensation, even
capture, and the operator, interaction and residual Gram bounds of the fields), the three map
norms `G^U`, `G^U_∞`, `G^U_∇` of the finite-rank reconstruction `g ↦ ∑ⱼ ⟪qⱼ, g⟫ φⱼ`, and the
unstable eigenvalue of the exact profile. Together they give a split of the exact correction
(`NonuniquenessCertificates.exists_isExactCorrectionSplit`).

From the certificates:
- `hasUnstableCorrection_of_certificates`: the existence part of Theorem 2 (determinant
  construction) with the bounds of Proposition 1, the radii `r₀`, `r₁` for the part `U₁` and the
  map-norm bounds `G^U r₀`, `G^U_∞ r₀`, `G^U_∇ r₀` for the finite-rank part `U₂`;
- `unstableProfileOfCertificates`: the smooth exact profile, its Riesz pressure and the angular
  datum of the frozen candidate form an `UnstableProfile`;
- `nonuniqueness_of_certificates`: Theorem 1, `NavierStokes.Nonuniqueness.Statement`.

The eigenvalue passes from the exact profile to its smooth member by almost everywhere equality.

For the frozen fields every certificate is proved, the eigenvalue certificates of the frozen odd
fields being the instance `Eigenvalue.frozenEigenvalueCertificates`, so `unstableProfile`,
`hasUnstableCorrection` and `nonuniqueness` hold without hypotheses.

## The argument

Hou, Wang and Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced incompressible 3D
Navier–Stokes Equation*, start from a numerically computed self-similar profile. A compensated
energy estimate and a finite-rank correction turn it into an exact stationary solution of the
self-similar equation (Theorem 2 and Proposition 1); its linearization has an unstable
eigenvalue; ancient solutions along the unstable direction give distinct evolutions in
self-similar variables; and a localization of the datum turns them into suitable Leray–Hopf
solutions with one compactly supported datum. The last two steps hold for every unstable profile
and are LeanPDE's `NavierStokes.Nonuniqueness.of_unstableProfile`. This library supplies the
profile and proves `Statement` from it (`Statement.of_unstableProfile`).

The eigenvalue comes from the determinant criterion on 25 odd finite-rank fields; the
approximate eigenpair `up_eig.mat` is kept as data in `Profile/Data/Eigenpair` and loaded by no
module. `Eigenvalue.exists_unstable_eigen_mem_Ioo` also locates an unstable eigenvalue:
`λ̃ = -μ ∈ (-0.12, -0.105)`.

## Layout

* `Statement`, `Statement/`, `TerminalRegularity`, `EndpointIntegrability`: Theorem 1 in the terms
  of Mathlib and its proof from an unstable profile.
* `Profile/`: everything that depends on the published arrays. The candidate of `UP.mat` and the
  refined candidate that every certificate is stated for (`FrozenCandidate`), with their
  regularity, decay, pressure, residual and far field; the compensation matrix of `approx_Q.mat`
  and its finite certificates (`Profile/Certificates/`); the even and odd finite-rank fields
  (`Profile/FiniteRank/`); the rational targets that one certificate proves and another consumes
  (`FrozenParameters`).
* `Ball/`: the divergence-free spectral basis on `B(0, 32)`, its root tables, the
  eigenpairs of the capture problem, the certified ball quadrature and the capture certificates.
* `Correction/`, `EvenResidual/`, `ExactProfile`, `SmoothExactProfile`, `ProfilePerturbation`,
  `HasUnstableCorrection`: the corrections on the balls `B(0, ρ)`, `ρ ≥ 32`, the whole-space exact
  profile of Proposition 1 and its smooth member.
* `Determinant/`, `Eigenvalue/`: the determinant route to the unstable eigenvalue and its
  location (`Eigenvalue/EigenvalueEnclosure`).

## Data and programs

The numerical data are the binary64 words of the files of the authors' repository
[HouGroup2026/3d-navier-stokes-nonuniqueness](https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness/tree/615ee6f3eca3abad7b5814fe9334bcd80bea0328)
at commit `615ee6f3eca3abad7b5814fe9334bcd80bea0328`. That repository has no license file, and
its data are embedded with recorded provenance: each folder of extracted words (`Profile/Data/`,
`Ball/Data/` and the `Data/` folders of `Computation/`) has a `provenance.json` with the digests
of its files. Lean decodes each word as an exact dyadic rational and never reads the MAT files.

`Computation/` holds data only, `.hex` and `.json` files that Python programs wrote: the refined
candidate (`RefinedProfile/`), the finite-rank fields (`FiniteRank/`, `Shifted/`) and the inputs
and certificates of the determinant route (`Determinant/`). They are untrusted input: every
table, row and bound they propose is checked by Lean, the `cega [fast]` checks in the kernel in
the default build. The programs are in the folder `NavierStokes/Nonuniqueness/Computation/` of
the Zenodo archive of the paper (https://doi.org/10.5281/zenodo.24760820): the extraction of the
words and its checks against the source (`Compensation/extract-word-inputs.py --check`, and
`Closure/freeze-parameters.py`, which compares the words of the candidate with `UP.mat` bit for
bit and freezes the certificate parameters), the floating-point computation of the refined
candidate, the ball eigenpairs and the fields, and the generators of the certificate modules.
The records of the 48 source files (`Spectral/source-data.json`) and of the input mapping of
`UP.mat` (`profile-source.json`) are there too.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness

open MeasureTheory Set Filter NavierStokes.Nonuniqueness SpectralProfile FiniteRank
open scoped RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Topology

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ SobolevSpace.GraphSpace.DerivLp 3 2 univ)

/-- The certificates from which Theorem 1 of Hou, Wang and Yang follows, for nineteen even
finite-rank fields `F`: the fields have positive scale, they satisfy the profile certificates,
the finite-rank reconstruction `g ↦ ∑ⱼ ⟪qⱼ, g⟫ φⱼ` has the map norms `G^U` in `L²`, `G^U_∞`
pointwise and `G^U_∇` for the pointwise gradient, and, given a split of the exact correction,
the linearization at the exact profile has a weak eigenvalue `μ > 0` with a nonzero
divergence-free odd axisymmetric eigenfunction. -/
structure NonuniquenessCertificates {N K : ℕ} (F : Fin 19 → DecayingCoefficients N K) :
    Prop where
  /-- The finite-rank fields have positive compactification scale. -/
  scale_pos : ∀ j, 0 < (F j).scale
  /-- The profile certificates of the fields. -/
  profile : ProfileCertificates F
  /-- The `L²` map norm `G^U` of the finite-rank reconstruction. -/
  norm_massCLM_le : ∀ g : M, ‖Stationary.massCLM (∑ j, ⟪evenCaptureCoordinates j, g⟫ •
    (F j).velocityH1 (scale_pos j))‖ ≤ (Frozen.mapNorm : ℝ) * ‖g‖
  /-- The pointwise map norm `G^U_∞` of the finite-rank reconstruction. -/
  norm_representative_le : ∀ g : M, ∀ᵐ x ∂volume, ‖Stationary.representative (∑ j,
    ⟪evenCaptureCoordinates j, g⟫ • (F j).velocityH1 (scale_pos j)) x‖ ≤
      (Frozen.pointwiseMapNorm : ℝ) * ‖g‖
  /-- The pointwise gradient map norm `G^U_∇` of the finite-rank reconstruction. -/
  gradientNorm_le : ∀ g : M, ∀ᵐ x ∂volume, gradientNorm (∑ j,
    ⟪evenCaptureCoordinates j, g⟫ • (F j).velocityH1 (scale_pos j)) x ≤
      (Frozen.gradientMapNorm : ℝ) * ‖g‖
  /-- Given a split of the exact correction, the exact profile has an unstable eigenvalue with
  an odd axisymmetric eigenfunction. -/
  exists_unstable_eigen : (∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂) →
    ∃ μ : ℝ, 0 < μ ∧ ∃ v : H, v ≠ 0 ∧ Stationary.divergenceCLM v = 0 ∧
      IsOddAxisymmetric (Stationary.representative v) ∧ WeakEigenEquation exactProfile μ v

variable {N K : ℕ} {F : Fin 19 → DecayingCoefficients N K}

/-- The certificates give a split of the exact correction. -/
theorem NonuniquenessCertificates.exists_isExactCorrectionSplit
    (h : NonuniquenessCertificates F) : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂ :=
  exists_isExactCorrectionSplit_of_certificates F h.scale_pos h.profile h.norm_massCLM_le
    h.norm_representative_le h.gradientNorm_le

/-- **The existence part of Theorem 2 of Hou, Wang and Yang from the certificates**
(determinant construction). The exact profile is `Ū + U₁ + U₂` with `‖U₁‖_{L²} ≤ r₀`,
`‖∇U₁‖_{L²} ≤ r₁` and the finite-rank part bounded by
`‖U₂‖_{L²} ≤ G^U r₀`, `|U₂| ≤ G^U_∞ r₀`, `|∇U₂| ≤ G^U_∇ r₀`; it is an even axisymmetric weak
profile, and its linearization has an unstable eigenvalue with an odd axisymmetric
eigenfunction. -/
theorem hasUnstableCorrection_of_certificates (h : NonuniquenessCertificates F) :
    HasUnstableCorrection frozenCandidate.cartesianVelocity Frozen.r0 Frozen.r1
      ((Frozen.mapNorm : ℝ) * Frozen.r0) ((Frozen.pointwiseMapNorm : ℝ) * Frozen.r0)
      ((Frozen.gradientMapNorm : ℝ) * Frozen.r0) := by
  have hsplit := h.exists_isExactCorrectionSplit
  have hs := isExactCorrectionSplit_of_exists hsplit
  exact HasUnstableCorrection.of_correction
    frozenCandidate.distributionallyDivergenceFree_cartesianVelocity
    (frozenCandidate.isLocallyWkpOn_cartesianVelocity_component 2) _ _ hs.divergence_fst
    hs.divergence_snd hs.norm_massCLM_fst_le hs.norm_gradientCLM_fst_le hs.norm_massCLM_snd_le
    hs.norm_representative_snd_le hs.gradientNorm_snd_le
    (exactProfile_spec_of_exists hsplit).2.2.2.2 hs.weakProfileEquation
    (h.exists_unstable_eigen hsplit)

/-- **The unstable profile of Hou, Wang and Yang from the certificates.** The smooth exact
profile, its Riesz pressure and the angular datum of the frozen candidate. -/
def unstableProfileOfCertificates (h : NonuniquenessCertificates F) : UnstableProfile where
  U := smoothExactProfile
  P := rieszPressure smoothExactProfile
  contDiff_U := (smoothExactProfile_spec_of_exists h.exists_isExactCorrectionSplit).1
  contDiff_P := (smoothExactProfile_spec_of_exists h.exists_isExactCorrectionSplit).2.2.1
  divergence_eq_zero := divergence_smoothExactProfile_of_exists h.exists_isExactCorrectionSplit
  profile_eq := (smoothExactProfile_spec_of_exists h.exists_isExactCorrectionSplit).2.2.2
  bounded_derivatives :=
    exists_bound_iteratedFDeriv_smoothExactProfile_of_exists h.exists_isExactCorrectionSplit
  derivatives_tendsto_zero :=
    tendsto_iteratedFDeriv_smoothExactProfile_of_exists h.exists_isExactCorrectionSplit
  derivatives_memLp_four :=
    memLp_four_iteratedFDeriv_smoothExactProfile_of_exists h.exists_isExactCorrectionSplit
  derivatives_memLp_two _ hk :=
    memLp_iteratedFDeriv_smoothExactProfile_of_exists h.exists_isExactCorrectionSplit hk
  pressure_memLp_two := memLp_two_rieszPressure smoothExactProfile
  pressure_gradient_memLp_two :=
    memLp_fderiv_rieszPressure_smoothExactProfile_of_exists h.exists_isExactCorrectionSplit
  A := angularDatum
  A_homogeneous := angularDatum_homogeneous
  A_contDiffAt := angularDatum_contDiffAt
  A_axisymmetric := angularDatum_axisymmetric
  datum_divergenceFree := datum_divergenceFree
  nearField_memLp := smoothExactProfile_nearField_memLp
  unstable := by
    obtain ⟨μ, hμ, v, hv, hdiv, -, heig⟩ := h.exists_unstable_eigen h.exists_isExactCorrectionSplit
    exact ⟨μ, hμ, v, hv, hdiv, heig.congr_ae smoothExactProfile_ae_eq.symm⟩

/-- **Theorem 1 of Hou, Wang and Yang from the certificates** (`Statement`): there is a compactly
supported divergence-free datum with infinitely many distinct suitable Leray–Hopf solutions of the
unforced Navier–Stokes equations. -/
theorem nonuniqueness_of_certificates (h : NonuniquenessCertificates F) : Statement :=
  Statement.of_unstableProfile (unstableProfileOfCertificates h)

/-! ### Theorems 1 and 2 for the frozen fields

Every certificate of the frozen fields is proved: the profile certificates and the map norms of
the frozen even fields, and the eigenvalue certificates of the frozen odd fields (the instance
`Eigenvalue.frozenEigenvalueCertificates`, from the split of the exact correction
`exists_isExactCorrectionSplit`, the ball enclosures of the residual of the odd fields and the
determinant check), give `nonuniquenessCertificates`. -/

section FrozenFields

/-- The certificates of the frozen even fields, with the unstable eigenvalue from the
eigenvalue certificates of the frozen odd fields. -/
theorem nonuniquenessCertificates : NonuniquenessCertificates frozenEvenFields where
  scale_pos := frozenEvenFields_scale_pos
  profile := profileCertificates
  norm_massCLM_le := EvenMass.frozenEvenFields_norm_massCLM_le
  norm_representative_le := EvenSup.frozenEvenFields_norm_representative_le
  gradientNorm_le := EvenGrad.frozenEvenFields_gradientNorm_le
  exists_unstable_eigen _ :=
    exists_unstable_eigen_of_certificates frozenOddFields Eigenvalue.oddDualWeight

/-- **The unstable profile of Hou, Wang and Yang**: the smooth exact profile, its Riesz pressure
and the angular datum of the frozen candidate. -/
def unstableProfile : UnstableProfile :=
  unstableProfileOfCertificates nonuniquenessCertificates

/-- **The existence part of Theorem 2 of Hou, Wang and Yang** (determinant construction), with
the bounds of Proposition 1: the radii `r₀`, `r₁` for the part `U₁` of the correction and
`G^U r₀`, `G^U_∞ r₀`, `G^U_∇ r₀` for its finite-rank part `U₂`. The far field (1.13) of
Theorem 2 is not part of it; `Exact.November.exists_profileEigenpair` proves Theorem 2 with
(1.13) for the November profile. -/
theorem hasUnstableCorrection :
    HasUnstableCorrection frozenCandidate.cartesianVelocity Frozen.r0 Frozen.r1
      ((Frozen.mapNorm : ℝ) * Frozen.r0) ((Frozen.pointwiseMapNorm : ℝ) * Frozen.r0)
      ((Frozen.gradientMapNorm : ℝ) * Frozen.r0) :=
  hasUnstableCorrection_of_certificates nonuniquenessCertificates

/-- **Theorem 1 of Hou, Wang and Yang** (`Statement`). There is a compactly supported
divergence-free datum, smooth away from the origin and in every `Lᵠ` with `q < 3`, with
infinitely many distinct suitable Leray–Hopf solutions of the unforced Navier–Stokes equations on
`ℝ³ × [0, 1]`, each smooth on `(0, 1] × ℝ³` and in `Lˢ(0, 1; Lᵠ)` whenever `q ≥ 2`, `s ≥ 1`
and `3/q + 2/s > 1`, infinite exponents included. -/
theorem _root_.NavierStokes.nonuniqueness : Statement :=
  Statement.of_unstableProfile unstableProfile

end FrozenFields

end NavierStokes.Nonuniqueness
