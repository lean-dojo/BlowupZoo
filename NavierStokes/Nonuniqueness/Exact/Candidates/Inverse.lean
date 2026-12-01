/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.Normalization
public import NavierStokes.Nonuniqueness.Exact.Candidates.InverseEven
public import NavierStokes.Nonuniqueness.Exact.Data.InverseOdd
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.SobolevRegularity
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.DecayingTrig
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.HessianSobolev
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Symmetry
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Pressure
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.UnitProjection
import CAS.Numerics.Tactic

/-!
# The inverse fields of Section 6.4 for the November data: regularity, and the odd fields

## Motivation

The finite-rank map `G` of Hou, Wang and Yang is built from fields `φ_j` that solve
`L φ_j = P Q ψ̄_j + r_j` approximately ((4.13); arXiv:2509.25116v3, Section 6.4, p. 64). The
authors' data has 18 such fields for `U` and 25 for `v`. Are the 18 even fields divergence free
with gradient and Hessian in `L²`, as Section 4.2 uses, and which fields on `ℝ³` are the 25 odd
ones?

## The idea

The even fields are `November.phiEven j = -Φ_j`, where `Φ_j = November.rawInverseEven j` is the
file `phi_even/UP_phi_j.mat` read in the basis of Remark 12 as level 8's `DecayingCoefficients`.
That structure is generic in the number of modes, so every general theorem of level 8 about it
applies to the November fields: divergence free, in `L²` with gradient and Hessian in `L²`, even
and axisymmetric. The pressure keeps its stored sign.

The files `phi_odd/up_phi_j.mat` are read in the basis of the fields odd in `z`, as the
eigenfunction is. The paper's field is `φ_j^v = -P_v̄ Φ_j` with `P_v̄ f = f - ⟨f, v̄⟩ v̄`, so it is
orthogonal to `v̄` as soon as `v̄` has norm one.

## Main results

All of them are about one example, the November data, except the reading of a file, which
applies to every field file.

* `FiniteRank.DecayingCoefficients.components_pi_div_two` (scope: every field of boundary set
  3): Remark 12, the three components vanish at `β = π/2`.
* `November.pressureEven`: the pressures of the 18 even fields.
* `November.divergence_phiEven`, `memLp_two_phiEven`, `memLp_two_fderiv_rawInverseEven`,
  `memLp_two_hessian_rawInverseEven`, `isEvenAxisymmetric_rawInverseEven`: the even fields are
  divergence free away from the origin and in `L²`; the gradient and the Hessian of the raw
  field `Φ_j` are in `L²`, and `Φ_j` is in the sector of `U`.
* `Data.Field.oddCandidateOf`: a file read in boundary set 1 with a given shape.
* `November.rawInverseOdd`, `multiplier`, `phiOdd`: the 25 raw odd fields, the constraint
  multipliers and the paper's `φ_j^v`.
* `November.rawInverseOdd_scale`, `memLp_two_rawInverseOdd`: the odd fields have the radius
  `22 tan β` and are in `L²`.
* `November.integral_inner_phiOdd`: `⟨φ_j^v, v̄⟩ = 0`.

## Relations

The even fields and the statements (4.85), (4.86) about them are in
`Candidates/InverseEven.lean`; this module adds what level 8 proves for every
`NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients`: `divergence_cartesianVelocity`,
`memLp_two_cartesianVelocity`, `memLp_two_hessian_cartesianVelocity` and
`isEvenAxisymmetric_cartesianVelocity`. The odd fields use
`SpectralProfile.Eigenpair.CandidateCoefficients`, as `November.rawEigenfunction` does, and
`Data.Field.oddCandidateOf_shape` links the reading with a given shape to
`Data.Field.oddCandidate`. The projection is `PDE.Analysis.integral_inner_sub_integral_smul`
(staged in `Upstream/`), with `memLp_vbar` and `eLpNorm_vbar` of
`Candidates/Normalization.lean` and the regularity of the odd layout of
`Candidates/EigenpairRegularity.lean`. Level 8's own even fields
(`FiniteRank.frozenEvenFields`) are 19 fields of the March data; these are the 18 of November.

## What stays open

* The residuals `r_j` of (4.13) and the bounds (4.77) to (4.84), (4.86), (4.87) on the fields
  are stated in `Candidates/FiniteRank.lean` and `Candidates/InverseEven.lean`. They are not
  proved here. `Candidates/CertifiedBounds.lean` records which of them have a certificate.
* For the odd fields the divergence, the gradient and the Hessian are not restated here; they
  follow from `Candidates/EigenpairRegularity.lean` for the raw fields.
* The finite element solve, the interpolation and the iterative correction of Section 6.4 are
  how the authors found the fields; they are not formalized.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): (4.13), p. 31; "by construction,
  `φ_j ∈ H²`", p. 33; Section 6.4 and Remark 12, p. 64.
* The authors' data and notes at commit `1e20aa4` of
  <https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness>: `data/external/phi_even/`,
  `data/external/phi_odd/`, `docs/paper_code_map.md` ("Raw inverse fields and residuals").
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact

open MeasureTheory SpectralProfile CAS.Numerics
open PDE (divergence)
open scoped ENNReal RealInnerProductSpace

/-- A velocity file read in the basis of boundary set 1 with a given shape `M` by `L`, so that
a file chosen by an index has a fixed type. For the shape of the file it is
`Data.Field.oddCandidate`. -/
def Data.Field.oddCandidateOf (F : Data.Field) (M L : ℕ) :
    Eigenpair.CandidateCoefficients M L where
  scale := (binary64DyadicValue F.scale : ℚ)
  radial m l := (Data.value F.u1 m l : ℚ)
  storedPolar m l := (Data.value F.u2 m l : ℚ)
  swirl m l := (Data.value F.u3 m l : ℚ)
  pressure m l := (Data.value F.p m l : ℚ)

/-- At the shape of the file, `oddCandidateOf` is `oddCandidate`. -/
theorem Data.Field.oddCandidateOf_shape (F : Data.Field) :
    F.oddCandidateOf F.radial F.angular = F.oddCandidate :=
  rfl

/-- **Remark 12** (v3, p. 64): "the boundary condition at `β = π/2` becomes
`φ_n^U(π/2, θ) = 0`", for the basis in which "the basis functions `sin((2m-1)β)` must be
replaced by `sin(2mβ)`". For every field of boundary set 3 the three compactified components
vanish at `β = π/2`, for every `θ`: each is a sum of `sin((2m+2)β)`, `m ≥ 0`, which is odd about
`π/2`. -/
theorem _root_.NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients.components_pi_div_two
    {M L : ℕ} (B : FiniteRank.DecayingCoefficients M L) (θ : ℝ) :
    B.radialComponent (Real.pi / 2) θ = 0 ∧ B.polarComponent (Real.pi / 2) θ = 0 ∧
      B.swirlComponent (Real.pi / 2) θ = 0 := by
  have e : 2 * (Real.pi / 2) - Real.pi / 2 = Real.pi / 2 := by ring
  have h1 := B.radialTrig_isOddAtβ_pi_div_two θ (Real.pi / 2)
  have h2 := B.polarTrig_isOddAtβ_pi_div_two θ (Real.pi / 2)
  have h3 := B.swirlTrig_isOddAtβ_pi_div_two θ (Real.pi / 2)
  rw [e] at h1 h2 h3
  simp only [B.eval_radialTrig] at h1
  simp only [B.eval_polarTrig] at h2
  simp only [B.eval_swirlTrig] at h3
  exact ⟨by linarith, by linarith, by linarith⟩

namespace November

/-! ### The even inverse fields -/

/-- The scale of an even inverse trial field is positive. -/
theorem rawInverseEven_scale_pos (j : Fin 18) : 0 < (rawInverseEven j).scale := by
  rw [rawInverseEven_scale]
  norm_num

/-- The pressure of the even inverse field `j`, with its stored sign ("their pressures and
constraint multipliers retain their stored signs", p. 64). -/
def pressureEven (j : Fin 18) : ℝ^3 → ℝ :=
  (rawInverseEven j).cartesianPressure

/-- **"We obtain exactly divergence-free functions `φ_n^U`"** (p. 64): the even inverse fields
are divergence free away from the origin. -/
theorem divergence_phiEven (j : Fin 18) {x : ℝ^3} (hx : x ≠ 0) :
    divergence (phiEven j) x = 0 := by
  have h := (rawInverseEven j).divergence_cartesianVelocity hx
  have hneg : phiEven j = fun y ↦ (-1 : ℝ) • (rawInverseEven j).cartesianVelocity y := by
    funext y
    rw [phiEven, neg_one_smul]
  rw [hneg, PDE.divergence_const_smul, h, mul_zero]

/-- **`φ_n^U` belongs to `L²`** (Remark 12, p. 64). -/
theorem memLp_two_phiEven (j : Fin 18) : MemLp (phiEven j) 2 volume :=
  ((rawInverseEven j).memLp_two_cartesianVelocity (rawInverseEven_scale_pos j)).neg

/-- The gradient of an even inverse field is in `L²`: with `memLp_two_phiEven`,
`φ_j^U ∈ H¹`. -/
theorem memLp_two_fderiv_rawInverseEven (j : Fin 18) :
    MemLp (fderiv ℝ (rawInverseEven j).cartesianVelocity) 2 volume :=
  (rawInverseEven j).memLp_two_fderiv_cartesianVelocity (rawInverseEven_scale_pos j)

/-- **"By construction, `φ_j ∈ H²`"** (p. 33): the Hessian of an even inverse field is in
`L²`. -/
theorem memLp_two_hessian_rawInverseEven (j : Fin 18) :
    MemLp (fderiv ℝ (fderiv ℝ (rawInverseEven j).cartesianVelocity)) 2 volume :=
  (rawInverseEven j).memLp_two_hessian_cartesianVelocity (rawInverseEven_scale_pos j)

/-- The even inverse trial fields are in the symmetry class of `U`: axisymmetric and even under
the equatorial reflection. -/
theorem isEvenAxisymmetric_rawInverseEven (j : Fin 18) :
    Nonuniqueness.IsEvenAxisymmetric (rawInverseEven j).cartesianVelocity :=
  (rawInverseEven j).isEvenAxisymmetric_cartesianVelocity

/-! ### The odd inverse fields -/

/-- The raw odd inverse trial field `Φ_j^v`, `j < 25`: the file `phi_odd/up_phi_j.mat` as the
authors' loader reads it, in the basis of the fields odd in `z`. -/
def rawInverseOdd (j : Fin 25) : Eigenpair.CandidateCoefficients 300 150 :=
  (Data.InverseOdd.field j).oddCandidateOf 300 150

/-- The constraint multiplier `μ_j` of the bordered solve of Section 6.4 for the odd inverse
field `j`, with its stored sign. -/
def multiplier (j : Fin 25) : ℝ :=
  (binary64DyadicValue (Data.InverseOdd.multiplier j) : ℚ)

/-- **The odd inverse field `φ_j^v = -P_v̄ Φ_j^v`** of Section 6.4 (v3, p. 64), with
`P_v̄ f = f - ⟨f, v̄⟩ v̄` the projection off `v̄`: "we have to modify `φ_n^v` by a projection to
ensure orthogonality to `v̄`". -/
def phiOdd (j : Fin 25) (x : ℝ^3) : ℝ^3 :=
  -((rawInverseOdd j).cartesianVelocity x -
    (∫ y, ⟪(rawInverseOdd j).cartesianVelocity y, vbar y⟫) • vbar x)

/-- The radius of every odd inverse field is `22 tan β`. -/
theorem rawInverseOdd_scale (j : Fin 25) : (rawInverseOdd j).scale = 22 := by
  have h : binary64DyadicValue 0x4036000000000000 = 22 := by cega
  simp [rawInverseOdd, Data.Field.oddCandidateOf, (Data.InverseOdd.field_shape j).2.2, h]

/-- The raw odd inverse fields are in `L²(ℝ³)`. -/
theorem memLp_two_rawInverseOdd (j : Fin 25) :
    MemLp (rawInverseOdd j).cartesianVelocity 2 volume :=
  (rawInverseOdd j).memLp_two_cartesianVelocity (by rw [rawInverseOdd_scale]; norm_num)

/-- **`⟨φ_n^v, v̄⟩ = 0`** (p. 64): the projection removes the component along `v̄`, which has
norm one. -/
theorem integral_inner_phiOdd (j : Fin 25) : ∫ x, ⟪phiOdd j x, vbar x⟫ = 0 := by
  have h := PDE.Analysis.integral_inner_sub_integral_smul (memLp_two_rawInverseOdd j) memLp_vbar
    eLpNorm_vbar
  simp only [phiOdd, inner_neg_left, integral_neg, h, neg_zero]

end November

end NavierStokes.Nonuniqueness.Exact
