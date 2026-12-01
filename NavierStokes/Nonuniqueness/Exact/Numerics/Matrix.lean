/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Operator.FiniteRankCapture
public import NavierStokes.Nonuniqueness.Profile.Compensation
public import Upstream.SymLean.Numerics.CenterLDL
public import Upstream.PDEAtlas.Analysis.Matrix.DeflatedCertificate
public import Upstream.PDEAtlas.Analysis.InnerProductSpace.FiniteRankNorms
public import Upstream.PDEAtlas.Analysis.Approximation.MatrixInterpolation
public import PDE.Analysis.Operator.FiniteRankNorms
public import Upstream.PDEAtlas.Analysis.Operator.FiniteRankPairings

/-!
# The matrix certificates of Hou, Wang and Yang: the test of `K₆`, Remark 8 and Section 7.4

## Motivation

Three places of arXiv:2509.25116v3 turn a statement about operators or about a matrix function
into a finite matrix computation: the test of the constant `K₆` (p. 33), the norm estimates of
finite-rank maps (Remark 8, p. 33) and the eigenvalue bounds of the compensation matrix on a
grid (Section 7.4, pp. 67-68). What exactly does each computation have to check, and what does
it prove?

## The idea

The test of `K₆` asks that the matrix `S = K₆ B - A + (A V) Λ⁻¹ (A V)ᵀ` of the trial space has
a nonnegative form, where `A` and `B` are the matrices of the forms of `Q` and of the energy.
The paper verifies it by a numerical `LDLᵀ` decomposition with a small residue and diagonal
entries away from zero. We read this as follows: a centre `S₀` has the form bound
`margin |x|² ≤ xᵀ S₀ x`, which an exact factor of the shifted centre certifies, and the form of
`S - S₀` is at most `residue |x|²` with `residue ≤ margin`.

Remark 8 concerns `T f = ∑ⱼ ⟪f, aⱼ⟫ bⱼ` with the Gram matrices `C` of `a` and `D` of `b`. Its
trace bound is `‖T f‖² ≤ tr(C D) ‖f‖²`. Its two spectral statements are bounds of quadratic
forms at the vector of the pairings of `f`, and the certificates are matrix inequalities for
upper matrices of the Gram matrices.

Section 7.4 bounds the eigenvalues of a symmetric matrix function on a cell by their bounds at
the four vertices plus `(hs² Dss + hθ² Dθθ) / 8`, with the Frobenius norms of the second
derivatives. For a symmetric `3 × 3` matrix stored by its six entries, the Frobenius norm is at
most `√2` times the Euclidean norm of the six entries.

## Main results

* `k6_test_of_center`, `k6_test_of_ldltRowCheck` (all trial families, all centres): the
  displayed inequality of p. 33 for every `u` of the trial space.
* `k6_bound_of_center` (all trial families): the bound (4.19) on the `Q`-orthogonal complement
  of the modes.
* `norm_finiteRank_sq_le_trace`, `trace_gram_mul_gram_nonneg`, `norm_finiteRank_le_sqrt_trace` (all
  finite families): the trace bound of Remark 8.
* `norm_finiteRank_sq_le_of_upper` (all finite families): the spectral bound of `‖T‖²`.
* `abs_inner_finiteRank_le_of_upper` (all finite families in one space): the bound of
  `sup |⟪f, T f⟫|`, with `W` and `K` of the remark.
* `form_finiteRank_le_iff`, `abs_form_finiteRank_le_iff` (all finite families, all symmetric
  positive semidefinite forms in place of the inner product): the two equalities of the
  remark, as identities of best constants.
* `eigenvalues_le_of_cellBound`, `le_eigenvalues_of_cellBound` (all symmetric matrix functions with
  bounded second derivatives): the displayed estimate of Section 7.4 and its lower form.
* `sum_sq_symmetricMatrixFromSix_le` (all six-vectors): the factor `√2`.

## Relations

The statements are corollaries of the general lemmas of `Upstream/`:
`PDE.Analysis.Matrix.deflatedMatrix_dotProduct_eq`,
`CAS.Numerics.dotProduct_mulVec_ge_of_center`, `PDE.Analysis.norm_sum_inner_smul_sq_le`,
`PDE.Analysis.dotProduct_mulVec_inner_le_of_upper` and
`PDE.Analysis.Approximation.MatrixCellBound.eigenvalues_le`. The forms and the captured modes
are those of `PDE.Analysis.Operator.FiniteRankCapture`, and `k6_bound_of_center` gives the
hypothesis `hK₆` of `PDE.Analysis.Operator.finiteRank_capture_le`. The packing of six entries
is `NavierStokes.SpectralProfile.symmetricMatrixFromSix` of level 8. The vertex bounds of
Section 7.4 come from `CAS.Numerics.dotProduct_mulVec_le_of_sylvester3_center`. The matrix
`K = ½ [[0, 1], [1, 0]]` of Remark 8 is the staged `PDE.Analysis.Operator.swapHalf`, which
`PDE.Analysis.Operator.abs_inner_finiteRank_le_of_gram` uses for the same remark.

## What stays open

Remark 8 states equalities, `sup |⟪f, T f⟫| = ρ(W^{1/2} K W^{1/2})` and
`‖T‖² = λmax(C^{1/2} D C^{1/2})`. They are stated here without square roots: a number `t ≥ 0`
bounds the left side if and only if `(W y)ᵀ K (W y) ≤ t yᵀ W y` for all `y`, which is
`λmax(W^{1/2} K W^{1/2}) ≤ t`. The link of this matrix inequality with Mathlib's square root
of a positive semidefinite matrix is not stated here; the staged
`PDE.Analysis.Operator.l2_opNorm_sqrt_mul_mul_sqrt_le` and the equalities
`norm_symmetricPart_finiteRank`, `norm_finiteRank_sq` (`FiniteRankNormIdentities.lean`) have
it. The numbers `4.47` and `-0.1909` of
Section 7.4 belong to the certificates of the constants and are not proved here.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
  incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3: the display before Lemma 3 and
  Remark 8 on p. 33, Section 7.4 on pp. 67-68. <https://arxiv.org/abs/2509.25116v3>
-/

@[expose] public section

open Finset Matrix
open scoped RealInnerProductSpace
open PDE.Analysis.Operator (formMatrix capturedMode form_sum_smul_sum_smul
  form_sum_smul_capturedMode swapHalf dotProduct_swapHalf_mulVec)
open PDE.Analysis.Matrix (deflatedMatrix deflatedMatrix_dotProduct_eq)
open PDE.Analysis.Approximation (MatrixCellBound)
open CAS.Numerics (PackedLDLParams ldltRowCheck signedSlot slotBias schurWeight)
open NavierStokes.SpectralProfile (symmetricMatrixFromSix sum_sq_symmetricMatrixFromSix)

namespace NavierStokes.Nonuniqueness.Exact.Numerics

/-! ### The test of `K₆` (p. 33) -/

section K6

variable {H : Type*} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H] {N m : ℕ}

/-- **The test of `K₆`** (Hou, Wang and Yang, p. 33, the display before Lemma 3). For every `u`
of the trial space `V_N`,
`K₆ ‖u‖²_{H¹(Ω),η₂} + ∑ⱼ λⱼ⁻¹ ⟨u, Q ψⱼ⟩² - ⟨u, Q u⟩ ≥ 0`.

Here `E` is the energy form, `Q` the form of the compensation matrix, `ψ` the trial family and
`capturedMode ψ C j` the mode `ψⱼ` with coefficient columns `C`. In the matrix representation
the left side is the form of `S = K₆ B - A + (A C) Λ⁻¹ (A C)ᵀ` at the coefficients of `u`. The
paper verifies it "via a numerical `LDLᵀ` decomposition and by showing the residue is small and
diagonal entries are away from 0". The hypotheses say this: a centre `S₀` has the lower bound
`margin`, the form of `S - S₀` is at most `residue |x|²`, and `residue ≤ margin`. -/
theorem k6_test_of_center (Eform Qform : H →L[ℝ] H →L[ℝ] ℝ) (ψ : Fin N → H)
    (C : Fin N → Fin m → ℝ) (μ : Fin m → ℝ) {K₆ : ℝ} {S₀ : Matrix (Fin N) (Fin N) ℝ}
    {margin residue : ℝ}
    (hcenter : ∀ x : Fin N → ℝ, margin * (x ⬝ᵥ x) ≤ x ⬝ᵥ S₀ *ᵥ x)
    (hresidue : ∀ x : Fin N → ℝ,
      |x ⬝ᵥ deflatedMatrix (formMatrix Qform ψ ψ) (formMatrix Eform ψ ψ) (Matrix.of C) μ K₆ *ᵥ x -
        x ⬝ᵥ S₀ *ᵥ x| ≤ residue * (x ⬝ᵥ x))
    (hsmall : residue ≤ margin) :
    ∀ u ∈ Submodule.span ℝ (Set.range ψ),
      0 ≤ K₆ * Eform u u + ∑ j, Qform u (capturedMode ψ C j) ^ 2 / μ j - Qform u u := by
  intro u hu
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  have h := CAS.Numerics.dotProduct_mulVec_ge_of_center hcenter hresidue c
  rw [deflatedMatrix_dotProduct_eq] at h
  have hc0 : 0 ≤ c ⬝ᵥ c := by
    rw [← CAS.Analysis.Matrix.sum_sq_eq_dotProduct]
    exact sum_nonneg fun i _ ↦ sq_nonneg _
  have hm : 0 ≤ (margin - residue) * (c ⬝ᵥ c) := mul_nonneg (sub_nonneg.mpr hsmall) hc0
  simp only [form_sum_smul_capturedMode, form_sum_smul_sum_smul]
  linarith

/-- **The bound `K₆` from its test** (Hou, Wang and Yang, (4.19)). Under the hypotheses of
`k6_test_of_center`, `⟨u, Q u⟩ ≤ K₆ ‖u‖²_{H¹(Ω),η₂}` for every `u` of the trial space that is
`Q`-orthogonal to the modes: there the sum of the test vanishes. -/
theorem k6_bound_of_center (Eform Qform : H →L[ℝ] H →L[ℝ] ℝ) (ψ : Fin N → H)
    (C : Fin N → Fin m → ℝ) (μ : Fin m → ℝ) {K₆ : ℝ} {S₀ : Matrix (Fin N) (Fin N) ℝ}
    {margin residue : ℝ}
    (hcenter : ∀ x : Fin N → ℝ, margin * (x ⬝ᵥ x) ≤ x ⬝ᵥ S₀ *ᵥ x)
    (hresidue : ∀ x : Fin N → ℝ,
      |x ⬝ᵥ deflatedMatrix (formMatrix Qform ψ ψ) (formMatrix Eform ψ ψ) (Matrix.of C) μ K₆ *ᵥ x -
        x ⬝ᵥ S₀ *ᵥ x| ≤ residue * (x ⬝ᵥ x))
    (hsmall : residue ≤ margin) :
    ∀ u ∈ Submodule.span ℝ (Set.range ψ), (∀ j, Qform u (capturedMode ψ C j) = 0) →
      Qform u u ≤ K₆ * Eform u u := by
  intro u hu horth
  have h := k6_test_of_center Eform Qform ψ C μ hcenter hresidue hsmall u hu
  have hz : ∑ j, Qform u (capturedMode ψ C j) ^ 2 / μ j = 0 :=
    sum_eq_zero fun j _ ↦ by rw [horth j]; simp
  rw [hz] at h
  linarith

/-- **The test of `K₆` by packed `LDLᵀ` rows** (Hou, Wang and Yang, p. 33). The centre of the
deflated matrix `S` is the packed integer matrix `M / q`, the packed row checks certify the
shift `τ` of its factor, every entry of `S` is within `E i j` of the centre, and the Schur
weights of `E` are at most `r ≤ τ`. Then the displayed inequality of p. 33 holds for every `u`
of the trial space. -/
theorem k6_test_of_ldltRowCheck (p : PackedLDLParams) (Mrow Urow d : ℕ → ℕ)
    (hp : p.valid = true) (hrows : ∀ i < p.size, ldltRowCheck p Mrow Urow d i = true)
    {q τ : ℝ} (hscale : 0 < p.scale) (hq : 0 < q)
    (hτ : p.scale * q * τ + p.size * slotBias p.residualBits ≤ p.shift)
    (Eform Qform : H →L[ℝ] H →L[ℝ] ℝ) (ψ : Fin p.size → H) (C : Fin p.size → Fin m → ℝ)
    (μ : Fin m → ℝ) {K₆ : ℝ} {E : Matrix (Fin p.size) (Fin p.size) ℝ}
    (hE : ∀ i j,
      |deflatedMatrix (formMatrix Qform ψ ψ) (formMatrix Eform ψ ψ) (Matrix.of C) μ K₆ i j -
        (signedSlot p.width j.val (Mrow i.val) : ℝ) / q| ≤ E i j)
    {w : Fin p.size → ℝ} (hw : ∀ i, 0 < w i) {r : ℝ} (hr : ∀ i, schurWeight E w i ≤ r)
    (hrτ : r ≤ τ) :
    ∀ u ∈ Submodule.span ℝ (Set.range ψ),
      0 ≤ K₆ * Eform u u + ∑ j, Qform u (capturedMode ψ C j) ^ 2 / μ j - Qform u u :=
  k6_test_of_center Eform Qform ψ C μ
    (S₀ := Matrix.of fun i j ↦ (signedSlot p.width j.val (Mrow i.val) : ℝ) / q)
    (fun x ↦ by
      rw [← CAS.Analysis.Matrix.sum_sq_eq_dotProduct x,
        ← CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec]
      exact CAS.Numerics.quadForm_ge_of_ldltRowCheck_div p Mrow Urow d hp hrows hscale hq hτ x)
    (CAS.Numerics.abs_dotProduct_mulVec_sub_le_of_abs_le hE hw hr) hrτ

end K6

/-! ### Remark 8 (p. 33) -/

section Remark8

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {ι : Type*} [Fintype ι]

/-- The map `T f = ∑ⱼ ⟪f, aⱼ⟫ bⱼ` of Remark 8, written with the pairings in the order
`⟪aⱼ, f⟫` of the general lemmas. -/
theorem sum_inner_smul_comm (a : ι → E) (b : ι → F) (f : E) :
    ∑ j, ⟪f, a j⟫ • b j = ∑ j, ⟪a j, f⟫ • b j :=
  sum_congr rfl fun j _ ↦ by rw [real_inner_comm (a j) f]

/-- **Remark 8, the trace bound** (Hou, Wang and Yang, p. 33): for `T f = ∑ⱼ ⟪f, aⱼ⟫ bⱼ` with the
Gram matrices `C = (⟪aᵢ, aⱼ⟫)` and `D = (⟪bᵢ, bⱼ⟫)`, `‖T f‖² ≤ tr(C D) ‖f‖²`. It is the
Hilbert-Schmidt bound `PDE.Analysis.norm_sum_inner_smul_sq_le`. -/
theorem norm_finiteRank_sq_le_trace (a : ι → E) (b : ι → F) (f : E) :
    ‖∑ j, ⟪f, a j⟫ • b j‖ ^ 2 ≤ (Matrix.gram ℝ a * Matrix.gram ℝ b).trace * ‖f‖ ^ 2 := by
  rw [sum_inner_smul_comm, PDE.Analysis.trace_gram_mul_gram]
  exact PDE.Analysis.norm_sum_inner_smul_sq_le a b f

/-- **Remark 8, the sign of the trace** (Hou, Wang and Yang, p. 33): `tr(C D) ≥ 0` for the Gram
matrices of two finite families. The authors' code takes the square root of an enclosure of
this trace. -/
theorem trace_gram_mul_gram_nonneg (a : ι → E) (b : ι → F) :
    0 ≤ (Matrix.gram ℝ a * Matrix.gram ℝ b).trace := by
  rw [PDE.Analysis.trace_gram_mul_gram]
  exact PDE.Analysis.sum_sum_inner_mul_inner_nonneg a b

/-- **Remark 8, the trace bound for the norm** (Hou, Wang and Yang, p. 33):
`‖T f‖ ≤ √(tr(C D)) ‖f‖`, so `‖T‖ ≤ √(tr(C D))`. -/
theorem norm_finiteRank_le_sqrt_trace (a : ι → E) (b : ι → F) (f : E) :
    ‖∑ j, ⟪f, a j⟫ • b j‖ ≤ √((Matrix.gram ℝ a * Matrix.gram ℝ b).trace) * ‖f‖ :=
  PDE.Analysis.norm_le_sqrt_mul_norm_of_sq_le (trace_gram_mul_gram_nonneg a b)
    (norm_finiteRank_sq_le_trace a b f)

/-- **Remark 8, the spectral bound of the norm** (Hou, Wang and Yang, p. 33):
`‖T‖² = λmax(C^{1/2} D C^{1/2})`, here as the upper bound `‖T f‖² ≤ t ‖f‖²` from a certificate
without square roots. `U` and `V` are matrices above the Gram matrices `C` and `D`, `U` is
positive definite and `t U - Uᵀ V U` has a nonnegative form. This is what the authors'
`verify_gram_spectrum` tests. -/
theorem norm_finiteRank_sq_le_of_upper (a : ι → E) (b : ι → F)
    {U V : Matrix ι ι ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hU : ∀ x : ι → ℝ, x ⬝ᵥ Matrix.gram ℝ a *ᵥ x ≤ x ⬝ᵥ U *ᵥ x)
    (hV : ∀ x : ι → ℝ, x ⬝ᵥ Matrix.gram ℝ b *ᵥ x ≤ x ⬝ᵥ V *ᵥ x) (hUpd : U.PosDef)
    (hcert : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (t • U - Uᵀ * V * U) *ᵥ x) (f : E) :
    ‖∑ j, ⟪f, a j⟫ • b j‖ ^ 2 ≤ t * ‖f‖ ^ 2 := by
  classical
  rw [sum_inner_smul_comm]
  refine PDE.Analysis.norm_sum_inner_smul_sq_le_of_upper a b ht
    (fun x ↦ (PDE.Analysis.dotProduct_gram_mulVec a x).symm.trans_le (hU x))
    (fun x ↦ (PDE.Analysis.dotProduct_gram_mulVec b x).symm.trans_le (hV x))
    (fun x ↦ ?_) (Matrix.mulVec_surjective_iff_isUnit.mpr hUpd.isUnit) f
  have h := hcert x
  rw [CAS.Numerics.dotProduct_smul_sub_transpose_mul_mul_mulVec] at h
  linarith

omit [Fintype ι] in
/-- The matrix `W = [[C, X], [Xᵀ, D]]` of Remark 8, with `X = (⟪aᵢ, bⱼ⟫)`, is the Gram matrix
of the family `a` followed by `b`. -/
theorem fromBlocks_eq_gram_sumElim (a b : ι → E) :
    Matrix.fromBlocks (Matrix.gram ℝ a) (Matrix.of fun i j ↦ ⟪a i, b j⟫)
      (Matrix.of fun i j ↦ ⟪a i, b j⟫)ᵀ (Matrix.gram ℝ b) = Matrix.gram ℝ (Sum.elim a b) := by
  ext (i | i) (j | j)
  · rfl
  · rfl
  · change ⟪a j, b i⟫ = ⟪b i, a j⟫
    exact real_inner_comm _ _
  · rfl

/-- **Remark 8, the quadratic form** (Hou, Wang and Yang, p. 33):
`sup |⟪f, T f⟫| = ρ(W^{1/2} K W^{1/2})` for `T f = ∑ⱼ ⟪f, aⱼ⟫ bⱼ` on one space, with
`W = [[C, X], [Xᵀ, D]]` and `K = ½ [[0, 1], [1, 0]]`, here as the upper bound
`|⟪f, T f⟫| ≤ t ‖f‖²` from a certificate without square roots. `U` is a positive definite
matrix above `W`, `V` and `V'` are matrices above `K` and `-K`, and `t U - Uᵀ V U` and
`t U - Uᵀ V' U` have nonnegative forms. This is what the authors' `verify_gram_spectrum` tests,
once for each sign. -/
theorem abs_inner_finiteRank_le_of_upper [DecidableEq ι] (a b : ι → E)
    {U V V' : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hU : ∀ x : ι ⊕ ι → ℝ, x ⬝ᵥ Matrix.gram ℝ (Sum.elim a b) *ᵥ x ≤ x ⬝ᵥ U *ᵥ x)
    (hV : ∀ c : ι ⊕ ι → ℝ, c ⬝ᵥ swapHalf ι *ᵥ c ≤ c ⬝ᵥ V *ᵥ c)
    (hV' : ∀ c : ι ⊕ ι → ℝ, -(c ⬝ᵥ swapHalf ι *ᵥ c) ≤ c ⬝ᵥ V' *ᵥ c) (hUpd : U.PosDef)
    (hcert : ∀ x : ι ⊕ ι → ℝ, 0 ≤ x ⬝ᵥ (t • U - Uᵀ * V * U) *ᵥ x)
    (hcert' : ∀ x : ι ⊕ ι → ℝ, 0 ≤ x ⬝ᵥ (t • U - Uᵀ * V' * U) *ᵥ x) (f : E) :
    |⟪f, ∑ j, ⟪f, a j⟫ • b j⟫| ≤ t * ‖f‖ ^ 2 := by
  rw [sum_inner_smul_comm, real_inner_comm (∑ j, ⟪a j, f⟫ • b j) f]
  refine PDE.Analysis.abs_inner_sum_inner_smul_le_of_upper (V' := V') a b ht
    (fun x ↦ (PDE.Analysis.dotProduct_gram_mulVec (Sum.elim a b) x).symm.trans_le (hU x))
    (fun c ↦ (dotProduct_swapHalf_mulVec c).symm.trans_le (hV c))
    (fun c ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
    (Matrix.mulVec_surjective_iff_isUnit.mpr hUpd.isUnit) f
  · rw [← dotProduct_swapHalf_mulVec c]
    exact hV' c
  · have h := hcert x
    rw [CAS.Numerics.dotProduct_smul_sub_transpose_mul_mul_mulVec] at h
    linarith
  · have h := hcert' x
    rw [CAS.Numerics.dotProduct_smul_sub_transpose_mul_mul_mulVec] at h
    linarith

end Remark8

/-! ### Remark 8 as identities of best constants -/

section Remark8Identity

variable {H : Type*} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H] {ι : Type*} [Fintype ι]

/-- **Remark 8, the norm as an identity** (Hou, Wang and Yang, p. 33):
`‖T‖² = λmax(C^{1/2} D C^{1/2})` for `T f = ∑ⱼ ⟨f, aⱼ⟩ bⱼ`, with the Gram matrices `C` of `a`
and `D` of `b`. Here the inner product of the first space is a symmetric positive semidefinite
form `M` and that of the second space a form `N`. The identity is stated for the best constant
and without square roots: for `t ≥ 0`, `‖T f‖² ≤ t ‖f‖²` for all `f` if and only if
`(C y)ᵀ D (C y) ≤ t yᵀ C y` for all `y`. It is
`PDE.Analysis.Operator.form_sum_form_smul_le_iff`. -/
theorem form_finiteRank_le_iff {H' : Type*} [AddCommGroup H'] [Module ℝ H']
    [TopologicalSpace H'] (M : H →L[ℝ] H →L[ℝ] ℝ) (hsymm : ∀ f g, M f g = M g f)
    (hnonneg : ∀ f, 0 ≤ M f f) (N : H' →L[ℝ] H' →L[ℝ] ℝ) (a : ι → H) (b : ι → H') {t : ℝ}
    (ht : 0 ≤ t) :
    (∀ f : H, N (∑ j, M f (a j) • b j) (∑ j, M f (a j) • b j) ≤ t * M f f) ↔
      ∀ y : ι → ℝ, (formMatrix M a a *ᵥ y) ⬝ᵥ formMatrix N b b *ᵥ (formMatrix M a a *ᵥ y) ≤
        t * (y ⬝ᵥ formMatrix M a a *ᵥ y) := by
  refine Iff.trans (forall_congr' fun f ↦ ?_)
    (PDE.Analysis.Operator.form_sum_form_smul_le_iff M hsymm hnonneg N a b ht)
  have hT : ∑ j, M f (a j) • b j = ∑ j, M (a j) f • b j :=
    sum_congr rfl fun j _ ↦ by rw [hsymm f (a j)]
  rw [hT]

/-- **Remark 8, the quadratic form as an identity** (Hou, Wang and Yang, p. 33):
`sup |⟨f, T f⟩| = ρ(W^{1/2} K W^{1/2})` for `T f = ∑ⱼ ⟨f, aⱼ⟩ bⱼ` on one space, with
`W = [[C, X], [Xᵀ, D]]` the Gram matrix of the family `a` followed by `b` and
`K = ½ [[0, 1], [1, 0]]`. Here the inner product is a symmetric positive semidefinite form `M`.
The identity is stated for the best constant and without square roots: for `t ≥ 0`,
`|⟨f, T f⟩| ≤ t ‖f‖²` for all `f` if and only if `|(W y)ᵀ K (W y)| ≤ t yᵀ W y` for all `y`.
It is `PDE.Analysis.Operator.abs_form_pairings_le_iff` for the family `a` followed by `b`. -/
theorem abs_form_finiteRank_le_iff [DecidableEq ι] (M : H →L[ℝ] H →L[ℝ] ℝ)
    (hsymm : ∀ f g, M f g = M g f) (hnonneg : ∀ f, 0 ≤ M f f) (a b : ι → H) {t : ℝ}
    (ht : 0 ≤ t) :
    (∀ f : H, |M f (∑ j, M f (a j) • b j)| ≤ t * M f f) ↔
      ∀ y : ι ⊕ ι → ℝ,
        |(formMatrix M (Sum.elim a b) (Sum.elim a b) *ᵥ y) ⬝ᵥ swapHalf ι *ᵥ
            (formMatrix M (Sum.elim a b) (Sum.elim a b) *ᵥ y)| ≤
          t * (y ⬝ᵥ formMatrix M (Sum.elim a b) (Sum.elim a b) *ᵥ y) := by
  refine Iff.trans (forall_congr' fun f ↦ ?_)
    (PDE.Analysis.Operator.abs_form_pairings_le_iff M hsymm hnonneg (Sum.elim a b)
      (swapHalf ι) ht)
  -- the pairing `⟨f, T f⟩` is `∑ⱼ ⟨aⱼ, f⟩ ⟨bⱼ, f⟩`
  have hT : M f (∑ j, M f (a j) • b j) =
      ∑ j, M (Sum.elim a b (Sum.inl j)) f * M (Sum.elim a b (Sum.inr j)) f := by
    rw [PDE.Analysis.Operator.form_sum_smul_right M f b fun j ↦ M f (a j)]
    exact sum_congr rfl fun j _ ↦ by
      rw [Sum.elim_inl, Sum.elim_inr, hsymm (a j) f, hsymm (b j) f]
  rw [dotProduct_swapHalf_mulVec, hT]

end Remark8Identity

/-! ### Section 7.4 (pp. 67-68) -/

section Section74

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q Qs Qss Qθ Qθθ : ℝ → ℝ → Matrix ι ι ℝ}
  {a b c d Dss Dθθ : ℝ}

/-- **Section 7.4, the largest eigenvalue** (Hou, Wang and Yang, p. 67):
`λmax(Q) ≤ max λmax(Q_{i,j}) + (hs² Dss + hθ² Dθθ) / 8`, on one cell `[a, b] × [c, d]` of the
grid, with `hs = b - a`, `hθ = d - c` and `Dss`, `Dθθ` bounds of the Frobenius norms of the
second derivatives of `Q` on the cell. `M` stands for the maximum over the four vertices. The
bound on `[0, 1] × [0, π / 2]` follows cell by cell. It is
`PDE.Analysis.Approximation.MatrixCellBound.eigenvalues_le`. -/
theorem eigenvalues_le_of_cellBound (hQ : MatrixCellBound Q Qs Qss Qθ Qθθ a b c d Dss Dθθ)
    (hab : a < b) (hcd : c < d) (hsymm : ∀ u v, (Q u v).IsHermitian) {M : ℝ}
    (hac : ∀ k, (hsymm a c).eigenvalues k ≤ M) (had : ∀ k, (hsymm a d).eigenvalues k ≤ M)
    (hbc : ∀ k, (hsymm b c).eigenvalues k ≤ M) (hbd : ∀ k, (hsymm b d).eigenvalues k ≤ M)
    {s θ : ℝ} (hs : s ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc c d) (k : ι) :
    (hsymm s θ).eigenvalues k ≤ M + 1 / 8 * ((b - a) ^ 2 * Dss + (d - c) ^ 2 * Dθθ) := by
  have h := hQ.eigenvalues_le hab hcd hsymm hac had hbc hbd hs hθ k
  linarith

/-- **Section 7.4, the smallest eigenvalue** (Hou, Wang and Yang, p. 68): "we apply the same
additive matrix interpolation estimate" to bound the smallest eigenvalue from below, as for
`Qs + Q`: on a cell, `λmin(Q) ≥ min λmin(Q_{i,j}) - (hs² Dss + hθ² Dθθ) / 8`. `m` stands for the
minimum over the four vertices. -/
theorem le_eigenvalues_of_cellBound (hQ : MatrixCellBound Q Qs Qss Qθ Qθθ a b c d Dss Dθθ)
    (hab : a < b) (hcd : c < d) (hsymm : ∀ u v, (Q u v).IsHermitian) {m : ℝ}
    (hac : ∀ k, m ≤ (hsymm a c).eigenvalues k) (had : ∀ k, m ≤ (hsymm a d).eigenvalues k)
    (hbc : ∀ k, m ≤ (hsymm b c).eigenvalues k) (hbd : ∀ k, m ≤ (hsymm b d).eigenvalues k)
    {s θ : ℝ} (hs : s ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc c d) (k : ι) :
    m - 1 / 8 * ((b - a) ^ 2 * Dss + (d - c) ^ 2 * Dθθ) ≤ (hsymm s θ).eigenvalues k := by
  have h := hQ.le_eigenvalues hab hcd hsymm hac had hbc hbd hs hθ k
  linarith

end Section74

/-- **The factor `√2` for six stored entries** (Hou, Wang and Yang, Section 7.4, as the authors'
code applies it). A symmetric `3 × 3` matrix stored by its entries
`(a₁₁, a₁₂, a₁₃, a₂₂, a₂₃, a₃₃)` has Frobenius norm at most `√2` times the Euclidean norm of
the six entries: the off-diagonal entries count twice. So a bound `D` of the six second
derivatives as a vector gives the bound `√2 D` in `MatrixCellBound`. -/
theorem sum_sq_symmetricMatrixFromSix_le (e : Fin 6 → ℝ) {D : ℝ} (h : ∑ s, e s ^ 2 ≤ D ^ 2) :
    ∑ i, ∑ j, symmetricMatrixFromSix e i j ^ 2 ≤ (√2 * D) ^ 2 := by
  have h6 : ∑ s, e s ^ 2 = e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 + e 3 ^ 2 + e 4 ^ 2 + e 5 ^ 2 :=
    Fin.sum_univ_six _
  rw [sum_sq_symmetricMatrixFromSix, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [sq_nonneg (e 0), sq_nonneg (e 3), sq_nonneg (e 5)]

end NavierStokes.Nonuniqueness.Exact.Numerics
