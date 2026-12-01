/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.SobolevFields
public import Upstream.PDEAtlas.Fluid.NavierStokes.Selfsimilar.MassFieldFiniteRank
public import Upstream.PDEAtlas.Fluid.NavierStokes.Selfsimilar.MassFieldQuadForm
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.InnerCombination

/-!
# The bounds (4.81), (4.82) and `Θ_s^v ≤ 33.6` from the raw Gram matrices of the odd fields

## Motivation

Three numbers of arXiv:2509.25116v3 bound the finite-rank map `G^v` of the November data:
`Θ_φ^v ≤ 52.1` (4.81), `Θ_∇φ^v ≤ 45.6` (4.82), both p. 43, and `Θ_s^v ≤ 33.6` (pp. 40, 46). Each
is a supremum over all square integrable fields. The authors' computation integrates the raw
inverse fields `Φⱼ`, and the fields of the map are `φⱼ = -(Φⱼ - ⟨Φⱼ, v̄⟩ v̄)`. To which finite
statements about the raw integrals do the three bounds reduce?

## The idea

The map is `G^v f = ∑ⱼ ⟨f, qⱼ⟩ φⱼ`. Remark 8 of the paper (p. 33) bounds `‖G^v f‖`, `‖∇(G^v f)‖`
and `⟨G^v f, f⟩` by the Gram matrices of the fields `qⱼ`, `φⱼ`, `∇φⱼ` and the cross matrix of
`qⱼ` and `φⱼ`. The projection off `v̄` is linear and `‖v̄‖ = 1`, so these matrices are
polynomials in the raw integrals: with `H = (⟨Φᵢ, Φⱼ⟩)`, `D = (⟨∇Φᵢ, ∇Φⱼ⟩)`, `X = (⟨qᵢ, Φⱼ⟩)`,
`b = (⟨Φᵢ, v̄⟩)`, `d = (⟨∇Φᵢ, ∇v̄⟩)`, `d₀ = ‖∇v̄‖²` and `t = (⟨qᵢ, v̄⟩)`,
`⟨φᵢ, φⱼ⟩ = Hᵢⱼ - bᵢ bⱼ`, `⟨∇φᵢ, ∇φⱼ⟩ = Dᵢⱼ - bᵢ dⱼ - dᵢ bⱼ + d₀ bᵢ bⱼ` and
`⟨qᵢ, φⱼ⟩ = -(Xᵢⱼ - tᵢ bⱼ)`. This is the late projection of the authors' Step 6. The theorems
here take the tests of that step as hypotheses, written with the raw integrals only.

## Main results

All for one example, the November data, except the first.

* `SpectralProfile.DecayingFieldBounds.memLp_two_fderiv_apply` (all decaying fields): every
  column of the gradient is square integrable.
* `gramQOdd`, `gramPhiRawOdd`, `gramGradRawOdd`, `crossQPhiRawOdd`, `massPhiVbar`,
  `gradPhiVbar`, `gradVbarSq`, `massQVbar`: the raw integrals `GQ`, `H`, `D_φ`, `X`, `b`, `d`,
  `d₀`, `t` of the authors' code.
* `gramPhiOdd`, `gramGradOdd`, `crossQPhiOdd`, `gramQPhiOdd`: the matrices `H⊥`, `D⊥`, `-X⊥`
  and `W_φ = [[GQ, -X⊥], [-X⊥ᵀ, H⊥]]`, as expressions in the raw integrals.
* `integral_inner_phiOdd_phiOdd`, `integral_sum_inner_fderiv_phiOdd`,
  `integral_inner_qOdd_phiOdd`, `gramQPhiOdd_apply`: the late projection. The four matrices
  are the Gram matrices of the fields `φⱼ`, of their gradients, the cross matrix of `qⱼ` and
  `φⱼ`, and the Gram matrix of the two families side by side.
* `odd_amplification_le_of_gram`, `odd_amplification_le_of_upper`: `OddAmplificationLe` from
  `GQ H⊥ GQ ⪯ 52.1² GQ`, or from upper matrices `U` of `GQ` and `V` of `H⊥` with `U V U ⪯ 52.1² U`.
* `odd_grad_amplification_le_of_upper`: `OddGradAmplificationLe`, the same with `D⊥` and `45.6²`.
* `thetaSBound_of_gram`, `thetaSBound_of_upper`: `ThetaSBound` from
  `|(W_φ α)ᵀ K (W_φ α)| ≤ 32.6 αᵀ W_φ α` with `K = swapHalf`, or from an upper matrix of `W_φ`
  and upper matrices of `K` and `-K`.

## Relations

The statements are those of `Candidates/FiniteRank.lean`, and the module is the twin of
`Candidates/FiniteRankBounds.lean` for the even fields. The general theorems are
`Selfsimilar.integral_norm_sq_sum_coord_smul_le_of_upper`,
`Selfsimilar.integral_sum_norm_sq_sum_coord_smul_le_of_upper`
(`MassFieldFiniteRank.lean`) and `Selfsimilar.integral_norm_sq_sum_coord_smul_le_of_gram`,
`Selfsimilar.abs_integral_inner_sum_coord_smul_le_of_gram`,
`Selfsimilar.abs_integral_inner_sum_coord_smul_le_of_upper` (`MassFieldQuadForm.lean`). The
projection uses `PDE.Analysis.integral_inner_sub_smul_sub_smul`,
`integral_sum_inner_sub_smul_sub_smul` and `integral_inner_sub_smul_right`, and the forms of
the matrices are `PDE.Analysis.integral_norm_sq_sum_smul` and `integral_sum_norm_sq_sum_smul`
(`Upstream/PDEAtlas/Analysis/MeasureTheory/Lp/InnerCombination.lean`). The derivative of
`G^v f` is `November.fderiv_GOdd`. `ExactCert/OddMatrix/Bounds.lean` and `BlockBounds.lean` use
`odd_amplification_le_of_upper`, `odd_grad_amplification_le_of_upper` and `thetaSBound_of_gram` with
tests checked in the kernel, and so do `MassTest.lean` (`odd_amplification_le_of_upper`) and
`GradientTest.lean` (`odd_grad_amplification_le_of_upper`) of `ExactCert/OddMatrix/`;
`odd_amplification_le_of_gram` and `thetaSBound_of_upper` have no user in this library.
`Candidates/OddGramRule.lean` writes `H` and `b` as exact node sums, and
`Candidates/OddGradientRule.lean` the numbers `D_φ`, `d` and `d₀`.
`Candidates/OddGramSplit.lean` writes `H` and `b` on the nodes of `[0, π/2]`, by columns.

## What stays open

The hypotheses are not proved here: they are the certificates of the raw integrals. Of these
integrals `GQ` is enclosed (`November.gramQOdd_enclosure`, `ExactCert/OddQGram/Bound.lean`), the
form of `H` is bounded from above, which gives (4.81) with no hypothesis
(`ExactCert/OddMatrix/MassTest.lean`), and the form of `D_φ` is bounded from above, which gives
(4.82) with no hypothesis as well, with kernel bounds of `b` and `d₀`
(`ExactCert/OddMatrix/GradientTest.lean`). The entries of `H` are enclosed too
(`OddMatrix.gramPhiRawOdd_enclosure`, `ExactCert/OddMatrix/MassEnclosure.lean`), and
`|b_j| ≤ 1.9·10⁻⁵` (`OddFields.abs_massPhiVbar_le`, `ExactCert/OddFields/CrossFinal.lean`).
The entries of the cross matrix `X` are enclosed by the node family of the cross pairs
(`November.crossQPhi_enclosure`, `ExactCert/OddCross/Bound.lean`), so `Θ_s^v ≤ 33.6` is a
theorem with no hypothesis (`OddMatrix.thetaSBound`, `ExactCert/OddMatrix/Enclosures.lean`). The
authors test `52.01²`, `45.51²` and `32.52`, which are below the printed numbers; a
certificate at these values gives the hypotheses here because the forms of `U` are
nonnegative. (4.82) has no form `eq_4_82_of_gram` with the matrices `GQ` and `D⊥` themselves:
the general theorem for fields with several columns asks for an upper matrix that is onto.
The matrix `D_φ` and the numbers `d`, `d₀` are integrals of gradients here. The authors compute
`-⟨Φ_i, ΔΦ_j⟩`, `-⟨v̄, ΔΦ_j⟩` and `-⟨v̄, Δv̄⟩`; the Green identity for these pairs is not proved,
so an enclosure of their numbers is not yet an enclosure of the integrals of this module. A
certificate can do without the identity: the integrals of gradients are exact node sums of
weighted derivative tables (`Candidates/OddGradientRule.lean`).
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open PDE.Analysis.Operator (swapHalf)
open scoped ENNReal RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Exact.November

/-- The operator norm on `ℝ^3 →L[ℝ] ℝ^3`, named so that instance search finds it at once. -/
local instance oddGramOpNormedAddCommGroup : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) :=
  inferInstance
/-- The real scalar action on `ℝ^3 →L[ℝ] ℝ^3`, for the operator norm. -/
local instance oddGramOpNormedSpace : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance

/-! ### The raw integrals -/

/-- The Gram matrix `GQ` of the fields `q_j^v`: `GQ i j = ∫ ⟨q_i, q_j⟩` (`GQ` of the authors'
Step 6, with both eigenvalue denominators). -/
def gramQOdd : Matrix (Fin 25) (Fin 25) ℝ := Matrix.of fun i j ↦ ∫ x, ⟪qOdd i x, qOdd j x⟫

/-- The Gram matrix `H` of the raw odd inverse fields: `H i j = ∫ ⟨Φ_i, Φ_j⟩` (`H = Φ*Φ` of the
authors' code). -/
def gramPhiRawOdd : Matrix (Fin 25) (Fin 25) ℝ := Matrix.of fun i j ↦
  ∫ x, ⟪(rawInverseOdd i).cartesianVelocity x, (rawInverseOdd j).cartesianVelocity x⟫

/-- The Gram matrix `D_φ` of the gradients of the raw odd inverse fields:
`D i j = ∫ ∑_k ⟨∂_k Φ_i, ∂_k Φ_j⟩`, the Frobenius inner product of the gradients. -/
def gramGradRawOdd : Matrix (Fin 25) (Fin 25) ℝ := Matrix.of fun i j ↦
  ∫ x, ∑ k : Fin 3,
    ⟪fderiv ℝ (rawInverseOdd i).cartesianVelocity x (EuclideanSpace.single k 1),
      fderiv ℝ (rawInverseOdd j).cartesianVelocity x (EuclideanSpace.single k 1)⟫

/-- The cross matrix `X` of the fields `q_i^v` and the raw fields: `X i j = ∫ ⟨q_i, Φ_j⟩`
(`X = B*Φ` of the authors' code). -/
def crossQPhiRawOdd : Matrix (Fin 25) (Fin 25) ℝ := Matrix.of fun i j ↦
  ∫ x, ⟪qOdd i x, (rawInverseOdd j).cartesianVelocity x⟫

/-- The vector `b` of the masses of the raw fields along `v̄`: `b i = ∫ ⟨Φ_i, v̄⟩` (`b = Φ*v` of
the authors' code). -/
def massPhiVbar (i : Fin 25) : ℝ := ∫ x, ⟪(rawInverseOdd i).cartesianVelocity x, vbar x⟫

/-- The vector `d` of the gradient pairings with `v̄`: `d i = ∫ ∑_k ⟨∂_k Φ_i, ∂_k v̄⟩`
(`d_i = ⟨∇v, ∇Φ_i⟩` of the authors' code). -/
def gradPhiVbar (i : Fin 25) : ℝ := ∫ x, ∑ k : Fin 3,
  ⟪fderiv ℝ (rawInverseOdd i).cartesianVelocity x (EuclideanSpace.single k 1),
    fderiv ℝ vbar x (EuclideanSpace.single k 1)⟫

/-- The number `d₀ = ∫ ∑_k |∂_k v̄|²`, the squared `L²` norm of `∇v̄` (`d_0` of the authors'
code). -/
def gradVbarSq : ℝ := ∫ x, ∑ k : Fin 3, ‖fderiv ℝ vbar x (EuclideanSpace.single k 1)‖ ^ 2

/-- The vector `t` of the pairings of the fields `q_i^v` with `v̄`: `t i = ∫ ⟨q_i, v̄⟩`
(`t = B*v` of the authors' code). -/
def massQVbar (i : Fin 25) : ℝ := ∫ x, ⟪qOdd i x, vbar x⟫

/-! ### The projected matrices -/

/-- The matrix `H⊥ = H - b bᵀ` of the late projection, from the raw integrals. It is the Gram
matrix of the fields `φ_j^v` (`integral_inner_phiOdd_phiOdd`). -/
def gramPhiOdd : Matrix (Fin 25) (Fin 25) ℝ := Matrix.of fun i j ↦
  gramPhiRawOdd i j - massPhiVbar i * massPhiVbar j

/-- The matrix `D⊥ = D_φ - b dᵀ - d bᵀ + d₀ b bᵀ` of the late projection, from the raw
integrals. It is the Gram matrix of the gradients of the fields `φ_j^v`
(`integral_sum_inner_fderiv_phiOdd`). -/
def gramGradOdd : Matrix (Fin 25) (Fin 25) ℝ := Matrix.of fun i j ↦
  gramGradRawOdd i j - massPhiVbar i * gradPhiVbar j - gradPhiVbar i * massPhiVbar j +
    gradVbarSq * massPhiVbar i * massPhiVbar j

/-- The matrix `-X⊥ = -(X - t bᵀ)` of the late projection, from the raw integrals. It is the
cross matrix of the fields `q_i^v` and `φ_j^v` (`integral_inner_qOdd_phiOdd`); the sign is that
of `φ = -P_v̄ Φ`. -/
def crossQPhiOdd : Matrix (Fin 25) (Fin 25) ℝ := Matrix.of fun i j ↦
  -(crossQPhiRawOdd i j - massQVbar i * massPhiVbar j)

/-- The matrix `W_φ = [[GQ, -X⊥], [-X⊥ᵀ, H⊥]]` of the authors' Step 6 with the sign of `φ`, from
the raw integrals. It is the Gram matrix of the fields `q_j^v` followed by the fields `φ_j^v`
(`gramQPhiOdd_apply`). -/
def gramQPhiOdd : Matrix (Fin 25 ⊕ Fin 25) (Fin 25 ⊕ Fin 25) ℝ :=
  Matrix.fromBlocks gramQOdd crossQPhiOdd crossQPhiOddᵀ gramPhiOdd

/-! ### The late projection -/

/-- The field `φ_j^v` with the number `b j` named: `φ_j = -(Φ_j - b_j v̄)`. -/
theorem phiOdd_apply (j : Fin 25) (x : ℝ^3) :
    phiOdd j x = -((rawInverseOdd j).cartesianVelocity x - massPhiVbar j • vbar x) :=
  rfl

/-- `∫ ⟨v̄, v̄⟩ = 1`: the eigenfunction has norm one. -/
theorem integral_inner_vbar_vbar : ∫ x, ⟪vbar x, vbar x⟫ = 1 := by
  simp only [real_inner_self_eq_norm_sq]
  rw [PDE.Analysis.integral_norm_sq_eq_eLpNorm_toReal_sq memLp_vbar, eLpNorm_vbar,
    ENNReal.toReal_one, one_pow]

/-- **The late projection of the mass Gram matrix**: `∫ ⟨φ_i, φ_j⟩ = H i j - b i b j`, because
`φ_j = -(Φ_j - b_j v̄)` and `‖v̄‖ = 1`. -/
theorem integral_inner_phiOdd_phiOdd (i j : Fin 25) :
    ∫ x, ⟪phiOdd i x, phiOdd j x⟫ = gramPhiRawOdd i j - massPhiVbar i * massPhiVbar j := by
  have h := PDE.Analysis.integral_inner_sub_smul_sub_smul (memLp_two_rawInverseOdd i)
    (memLp_two_rawInverseOdd j) memLp_vbar memLp_vbar (massPhiVbar i) (massPhiVbar j)
  have hpt : ∫ x, ⟪phiOdd i x, phiOdd j x⟫ =
      ∫ x, ⟪(rawInverseOdd i).cartesianVelocity x - massPhiVbar i • vbar x,
        (rawInverseOdd j).cartesianVelocity x - massPhiVbar j • vbar x⟫ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [phiOdd_apply, inner_neg_neg])
  refine hpt.trans (h.trans ?_)
  rw [integral_inner_vbar_vbar]
  simp only [gramPhiRawOdd, massPhiVbar, Matrix.of_apply]
  ring

/-- **The late projection of the cross matrix**: `∫ ⟨q_i, φ_j⟩ = -(X i j - t i b j)`. -/
theorem integral_inner_qOdd_phiOdd (i j : Fin 25) :
    ∫ x, ⟪qOdd i x, phiOdd j x⟫ = -(crossQPhiRawOdd i j - massQVbar i * massPhiVbar j) := by
  have h := PDE.Analysis.integral_inner_sub_smul_right (memLp_two_qOdd i)
    (memLp_two_rawInverseOdd j) memLp_vbar (massPhiVbar j)
  simp only [phiOdd_apply, inner_neg_right, integral_neg]
  rw [h]
  simp only [crossQPhiRawOdd, massQVbar, Matrix.of_apply]
  ring

/-- Every column of the gradient of a decaying field of level 8 is square integrable. -/
theorem _root_.NavierStokes.SpectralProfile.DecayingFieldBounds.memLp_two_fderiv_apply
    {u : ℝ^3 → ℝ^3} (hu : SpectralProfile.DecayingFieldBounds u) (v : ℝ^3) :
    MemLp (fun x ↦ fderiv ℝ u x v) 2 volume :=
  PDE.Analysis.memLp_clm_apply hu.memLp_two_fderiv v

/-- Every column of the gradient of an odd inverse field is square integrable. -/
theorem memLp_two_fderiv_apply_phiOdd (j : Fin 25) (v : ℝ^3) :
    MemLp (fun x ↦ fderiv ℝ (phiOdd j) x v) 2 volume :=
  (decayingFieldBounds_phiOdd j).memLp_two_fderiv_apply v

/-- The raw odd inverse fields are decaying fields in the sense of level 8. -/
theorem decayingFieldBounds_rawInverseOdd (j : Fin 25) :
    SpectralProfile.DecayingFieldBounds (rawInverseOdd j).cartesianVelocity :=
  (rawInverseOdd j).decayingFieldBounds (by rw [rawInverseOdd_scale]; norm_num)

/-- Away from the origin the derivative of `φ_j^v` is that of the combination:
`∇φ_j e = -(∇Φ_j e - b_j ∇v̄ e)` for every vector `e`. -/
theorem fderiv_phiOdd_apply (j : Fin 25) {x : ℝ^3} (hx : x ≠ 0) (e : ℝ^3) :
    fderiv ℝ (phiOdd j) x e =
      -(fderiv ℝ (rawInverseOdd j).cartesianVelocity x e - massPhiVbar j • fderiv ℝ vbar x e) := by
  have hΦ := ((decayingFieldBounds_rawInverseOdd j).contDiffAt hx).differentiableAt
    (by norm_num)
  have hv := (decayingFieldBounds_vbar.contDiffAt hx).differentiableAt (by norm_num)
  have h : HasFDerivAt (phiOdd j)
      (-(fderiv ℝ (rawInverseOdd j).cartesianVelocity x - massPhiVbar j • fderiv ℝ vbar x)) x :=
    (hΦ.hasFDerivAt.sub (hv.hasFDerivAt.const_smul (massPhiVbar j))).neg
  exact congrArg (fun A : ℝ^3 →L[ℝ] ℝ^3 ↦ A e) h.fderiv

/-- **The late projection of the gradient Gram matrix**:
`∫ ∑_k ⟨∂_k φ_i, ∂_k φ_j⟩ = D i j - b i d j - d i b j + d₀ b i b j`. The derivative of
`φ_j = -(Φ_j - b_j v̄)` is the combination of the derivatives away from the origin, which is
almost everywhere. -/
theorem integral_sum_inner_fderiv_phiOdd (i j : Fin 25) :
    ∫ x, ∑ k : Fin 3, ⟪fderiv ℝ (phiOdd i) x (EuclideanSpace.single k 1),
      fderiv ℝ (phiOdd j) x (EuclideanSpace.single k 1)⟫ =
      gramGradRawOdd i j - massPhiVbar i * gradPhiVbar j - gradPhiVbar i * massPhiVbar j +
        gradVbarSq * massPhiVbar i * massPhiVbar j := by
  have hΦ (l : Fin 25) (k : Fin 3) :=
    (decayingFieldBounds_rawInverseOdd l).memLp_two_fderiv_apply (EuclideanSpace.single k (1 : ℝ))
  have hv (k : Fin 3) :=
    decayingFieldBounds_vbar.memLp_two_fderiv_apply (EuclideanSpace.single k (1 : ℝ))
  have h := PDE.Analysis.integral_sum_inner_sub_smul_sub_smul (hΦ i) (hΦ j) hv hv
    (massPhiVbar i) (massPhiVbar j)
  have hae : ∫ x, ∑ k : Fin 3, ⟪fderiv ℝ (phiOdd i) x (EuclideanSpace.single k 1),
      fderiv ℝ (phiOdd j) x (EuclideanSpace.single k 1)⟫ =
      ∫ x, ∑ k : Fin 3,
        ⟪fderiv ℝ (rawInverseOdd i).cartesianVelocity x (EuclideanSpace.single k 1) -
            massPhiVbar i • fderiv ℝ vbar x (EuclideanSpace.single k 1),
          fderiv ℝ (rawInverseOdd j).cartesianVelocity x (EuclideanSpace.single k 1) -
            massPhiVbar j • fderiv ℝ vbar x (EuclideanSpace.single k 1)⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_phiOdd_apply i hx, fderiv_phiOdd_apply j hx, inner_neg_neg]
  refine hae.trans (h.trans ?_)
  simp only [gramGradRawOdd, gradPhiVbar, gradVbarSq, Matrix.of_apply,
    real_inner_self_eq_norm_sq]
  ring

/-- **The matrix `W_φ` is the Gram matrix of the two families side by side**: entry `(k, l)` of
`gramQPhiOdd` is `∫ ⟨w_k, w_l⟩` for the family `w` of the fields `q_j^v` followed by the fields
`φ_j^v`. -/
theorem gramQPhiOdd_apply (k l : Fin 25 ⊕ Fin 25) :
    gramQPhiOdd k l = ∫ x, ⟪Sum.elim qOdd phiOdd k x, Sum.elim qOdd phiOdd l x⟫ := by
  rcases k with i | i <;> rcases l with j | j
  · rfl
  · exact (integral_inner_qOdd_phiOdd i j).symm
  · exact (integral_inner_qOdd_phiOdd j i).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _))
  · exact (integral_inner_phiOdd_phiOdd i j).symm

/-! ### The forms of the matrices -/

/-- The form of `GQ` is the squared norm of the combination: `∫ |∑ⱼ cⱼ qⱼ|² = cᵀ GQ c`. -/
theorem integral_norm_sq_sum_smul_qOdd (c : Fin 25 → ℝ) :
    ∫ y, ‖∑ k, c k • qOdd k y‖ ^ 2 = c ⬝ᵥ gramQOdd *ᵥ c :=
  PDE.Analysis.integral_norm_sq_sum_smul memLp_two_qOdd (D := gramQOdd) (fun _ _ ↦ rfl) c

/-- The form of `H⊥` is the squared norm of the combination: `∫ |∑ⱼ cⱼ φⱼ|² = cᵀ H⊥ c`. -/
theorem integral_norm_sq_sum_smul_phiOdd (c : Fin 25 → ℝ) :
    ∫ y, ‖∑ k, c k • phiOdd k y‖ ^ 2 = c ⬝ᵥ gramPhiOdd *ᵥ c :=
  PDE.Analysis.integral_norm_sq_sum_smul memLp_two_phiOdd (D := gramPhiOdd)
    (fun i j ↦ (integral_inner_phiOdd_phiOdd i j).symm) c

/-- A combination of one column of the gradients `∇φⱼ` has an integrable square. -/
theorem integrable_norm_sq_sum_smul_fderiv_phiOdd (c : Fin 25 → ℝ) (i : Fin 3) :
    Integrable fun x ↦
      ‖∑ j, c j • fderiv ℝ (phiOdd j) x (EuclideanSpace.single i 1)‖ ^ 2 :=
  (memLp_finsetSum Finset.univ fun j _ ↦
    (memLp_two_fderiv_apply_phiOdd j (EuclideanSpace.single i 1)).const_smul
      (c j)).norm.integrable_sq

/-- The form of `D⊥` is the squared norm of the combination of the gradients, with the three
columns added: `∑ᵢ ∫ |∑ⱼ cⱼ ∂ᵢφⱼ|² = cᵀ D⊥ c`. -/
theorem sum_integral_norm_sq_sum_smul_fderiv_phiOdd (c : Fin 25 → ℝ) :
    ∑ i : Fin 3, ∫ y, ‖∑ k, c k • fderiv ℝ (phiOdd k) y (EuclideanSpace.single i 1)‖ ^ 2 =
      c ⬝ᵥ gramGradOdd *ᵥ c :=
  (integral_finsetSum Finset.univ fun i _ ↦
    integrable_norm_sq_sum_smul_fderiv_phiOdd c i).symm.trans
      (PDE.Analysis.integral_sum_norm_sq_sum_smul
        (ψ := fun j i x ↦ fderiv ℝ (phiOdd j) x (EuclideanSpace.single i 1))
        (fun j _ ↦ memLp_two_fderiv_apply_phiOdd j _) (D := gramGradOdd)
        (fun i j ↦ (integral_sum_inner_fderiv_phiOdd i j).symm) c)

/-! ### The three bounds -/

/-- **(4.81) from a matrix inequality of the raw integrals** (Remark 8): if
`(GQ α)ᵀ H⊥ (GQ α) ≤ 52.1² αᵀ GQ α` for every `α`, with `H⊥ = H - b bᵀ`, then `Θ_φ^v ≤ 52.1`. -/
theorem odd_amplification_le_of_gram
    (h : ∀ α : Fin 25 → ℝ, (gramQOdd *ᵥ α) ⬝ᵥ gramPhiOdd *ᵥ (gramQOdd *ᵥ α) ≤
      (521 / 10) ^ 2 * (α ⬝ᵥ gramQOdd *ᵥ α)) : OddAmplificationLe :=
  fun _ hf ↦ Selfsimilar.integral_norm_sq_sum_coord_smul_le_of_gram qOdd phiOdd
    memLp_two_qOdd memLp_two_phiOdd (C := gramQOdd) (fun _ _ ↦ rfl) (D := gramPhiOdd)
    (fun i j ↦ (integral_inner_phiOdd_phiOdd i j).symm) (by positivity) h hf

/-- **(4.81) from upper matrices of the raw integrals** (Remark 8, as the authors' code tests
it): let `U` be above `GQ` and `V` above `H⊥ = H - b bᵀ`, in the order of quadratic forms, with
`(U x)ᵀ V (U x) ≤ 52.1² xᵀ U x` for all `x` and `U` onto. Then `Θ_φ^v ≤ 52.1`. -/
theorem odd_amplification_le_of_upper {U V : Matrix (Fin 25) (Fin 25) ℝ}
    (hU : ∀ x : Fin 25 → ℝ, x ⬝ᵥ gramQOdd *ᵥ x ≤ x ⬝ᵥ U *ᵥ x)
    (hV : ∀ c : Fin 25 → ℝ, c ⬝ᵥ gramPhiOdd *ᵥ c ≤ c ⬝ᵥ V *ᵥ c)
    (hcert : ∀ x : Fin 25 → ℝ, (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) ≤ (521 / 10) ^ 2 * (x ⬝ᵥ U *ᵥ x))
    (hsurj : Function.Surjective U.mulVec) : OddAmplificationLe :=
  fun _ hf ↦ Selfsimilar.integral_norm_sq_sum_coord_smul_le_of_upper qOdd phiOdd
    memLp_two_qOdd memLp_two_phiOdd (by positivity)
    (fun x ↦ (integral_norm_sq_sum_smul_qOdd x).trans_le (hU x))
    (fun c ↦ (integral_norm_sq_sum_smul_phiOdd c).trans_le (hV c)) hcert hsurj hf

/-- **(4.82) from upper matrices of the raw integrals** (Remark 8): let `U` be above `GQ` and
`V` above `D⊥ = D_φ - b dᵀ - d bᵀ + d₀ b bᵀ`, with `(U x)ᵀ V (U x) ≤ 45.6² xᵀ U x` for all `x`
and `U` onto. Then `Θ_∇φ^v ≤ 45.6`. -/
theorem odd_grad_amplification_le_of_upper {U V : Matrix (Fin 25) (Fin 25) ℝ}
    (hU : ∀ x : Fin 25 → ℝ, x ⬝ᵥ gramQOdd *ᵥ x ≤ x ⬝ᵥ U *ᵥ x)
    (hV : ∀ c : Fin 25 → ℝ, c ⬝ᵥ gramGradOdd *ᵥ c ≤ c ⬝ᵥ V *ᵥ c)
    (hcert : ∀ x : Fin 25 → ℝ, (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) ≤ (456 / 10) ^ 2 * (x ⬝ᵥ U *ᵥ x))
    (hsurj : Function.Surjective U.mulVec) : OddGradAmplificationLe := by
  intro f hf
  have key := Selfsimilar.integral_sum_norm_sq_sum_coord_smul_le_of_upper qOdd
    (fun j i x ↦ fderiv ℝ (phiOdd j) x (EuclideanSpace.single i 1)) memLp_two_qOdd
    (fun j i ↦ memLp_two_fderiv_apply_phiOdd j _) (by positivity)
    (fun x ↦ (integral_norm_sq_sum_smul_qOdd x).trans_le (hU x))
    (fun c ↦ (sum_integral_norm_sq_sum_smul_fderiv_phiOdd c).trans_le (hV c)) hcert hsurj hf
  calc ∫ x, ∑ i : Fin 3, ‖fderiv ℝ (GOdd f) x (EuclideanSpace.single i 1)‖ ^ 2
      = ∫ x, ∑ i : Fin 3,
          ‖∑ j, coordOdd f j • fderiv ℝ (phiOdd j) x (EuclideanSpace.single i 1)‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [fderiv_GOdd f hx, sum_apply]
        rfl
    _ = ∑ i : Fin 3, ∫ x,
          ‖∑ j, coordOdd f j • fderiv ℝ (phiOdd j) x (EuclideanSpace.single i 1)‖ ^ 2 :=
        integral_finsetSum _ fun i _ ↦
          integrable_norm_sq_sum_smul_fderiv_phiOdd (coordOdd f) i
    _ ≤ (456 / 10) ^ 2 * ∫ x, ‖f x‖ ^ 2 := key

/-- **`Θ_s^v ≤ 33.6` from a matrix inequality of the raw integrals** (Remark 8): if
`|(W_φ α)ᵀ K (W_φ α)| ≤ 32.6 αᵀ W_φ α` for every `α`, with `W_φ = [[GQ, -X⊥], [-X⊥ᵀ, H⊥]]` and
`K = ½ [[0, 1], [1, 0]]`, then `‖(G^v + (G^v)*)/2‖ ≤ 32.6`. -/
theorem thetaSBound_of_gram
    (h : ∀ α : Fin 25 ⊕ Fin 25 → ℝ,
      |(gramQPhiOdd *ᵥ α) ⬝ᵥ swapHalf (Fin 25) *ᵥ (gramQPhiOdd *ᵥ α)| ≤
        326 / 10 * (α ⬝ᵥ gramQPhiOdd *ᵥ α)) : ThetaSBound := by
  intro f hf
  have key := Selfsimilar.abs_integral_inner_sum_coord_smul_le_of_gram qOdd phiOdd
    memLp_two_qOdd memLp_two_phiOdd (W := gramQPhiOdd) gramQPhiOdd_apply
    (θ := 326 / 10) (by norm_num) h hf
  simpa only [GOdd, coordOdd] using key

/-- **`Θ_s^v ≤ 33.6` from upper matrices of the raw integrals** (Remark 8, as the authors'
code tests both signs of `K_quad`): let `U` be above `W_φ` and onto, `V` and `V'` above `K` and
`-K` for `K = ½ [[0, 1], [1, 0]]`, with `(U x)ᵀ V (U x) ≤ 32.6 xᵀ U x` and the same for `V'`.
Then `‖(G^v + (G^v)*)/2‖ ≤ 32.6`. -/
theorem thetaSBound_of_upper {U V V' : Matrix (Fin 25 ⊕ Fin 25) (Fin 25 ⊕ Fin 25) ℝ}
    (hU : ∀ x : Fin 25 ⊕ Fin 25 → ℝ, x ⬝ᵥ gramQPhiOdd *ᵥ x ≤ x ⬝ᵥ U *ᵥ x)
    (hV : ∀ c : Fin 25 ⊕ Fin 25 → ℝ, ∑ j, c (Sum.inl j) * c (Sum.inr j) ≤ c ⬝ᵥ V *ᵥ c)
    (hV' : ∀ c : Fin 25 ⊕ Fin 25 → ℝ, -∑ j, c (Sum.inl j) * c (Sum.inr j) ≤ c ⬝ᵥ V' *ᵥ c)
    (hcert : ∀ x : Fin 25 ⊕ Fin 25 → ℝ,
      (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) ≤ 326 / 10 * (x ⬝ᵥ U *ᵥ x))
    (hcert' : ∀ x : Fin 25 ⊕ Fin 25 → ℝ,
      (U *ᵥ x) ⬝ᵥ V' *ᵥ (U *ᵥ x) ≤ 326 / 10 * (x ⬝ᵥ U *ᵥ x))
    (hsurj : Function.Surjective U.mulVec) : ThetaSBound := by
  intro f hf
  have hU' : ∀ x : Fin 25 ⊕ Fin 25 → ℝ,
      ∫ y, ‖∑ k, x k • Sum.elim qOdd phiOdd k y‖ ^ 2 ≤ x ⬝ᵥ U *ᵥ x := fun x ↦
    (Selfsimilar.integral_norm_sq_sum_smul_sumElim qOdd phiOdd memLp_two_qOdd memLp_two_phiOdd
      (W := gramQPhiOdd) gramQPhiOdd_apply x).trans_le (hU x)
  have key := Selfsimilar.abs_integral_inner_sum_coord_smul_le_of_upper qOdd phiOdd
    memLp_two_qOdd memLp_two_phiOdd (t := 326 / 10) (by norm_num) hU' hV hV' hcert hcert' hsurj hf
  simpa only [GOdd, coordOdd] using key

end NavierStokes.Nonuniqueness.Exact.November
