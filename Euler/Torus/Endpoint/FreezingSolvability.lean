/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/FreezingSolvability.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.CoefficientCompatibility
public import Euler.Torus.Endpoint.FreezingContinuation
public import Euler.Torus.Endpoint.FreezingLocalization

/-!
# Lemma A.2 on a projected Hölder space, given the frozen multipliers

The freezing argument is assembled for an idempotent operator `P` on Hölder fields on the torus,
symmetric in `L²` against the fields it fixes, and a Lipschitz, coercive coefficient `B`. By
`TorusEuler.exists_freezingCompressionEquiv`, if multipliers satisfy the frozen identity and the
estimate away from the support, then `v ↦ P (B v)` is invertible on the fields `P` fixes. Its
inverse is bounded by `4 (C + K (4 K)³ / min(1, μ))`, with `C` bounding the multipliers, `μ` the
coercivity constant and `K` from `TorusEuler.freezingLowerOrder`.
`Euler.Torus.Endpoint.FreezingConcreteSolvability` supplies them.

## Motivation

Lemma A.2 of the paper (Appendix A) states that `v ↦ R (B v)` is an isomorphism of the projected
space `R C^{0,1/2}(𝕋³; H)`, with the bound (A.5). Its proof has four parts: the `L²` estimate
from coercivity, the frozen multipliers with (A.6) and (A.7), the localization with the
interpolation, and the continuation along `B_s = (1 - s) I + s B`. What must a projection and a
family of frozen multipliers satisfy for the conclusion to hold? This module assembles the four
parts for an abstract idempotent operator `P` on half-Hölder fields and a coefficient `B`: it is
the compressed half-Hölder solve of the lemma from frozen multiplier bounds. Lemma A.2 gives
Theorem A.1 and through it Theorem 4.2.

## The idea

The projected space is the space of fields fixed by `P`, and the operator of the lemma is the
compression `v ↦ P (B v)` on it. Let `f = P (B_s v)` for a fixed field `v`. Testing against `v`
in `L²`, and using that `P` is symmetric for the pairing with fixed fields, gives
`min(1, μ) ‖v‖²_{L²} ≤ ⟨f, v⟩`, hence `‖v‖_{L²} ≤ ‖f‖ / min(1, μ)`. Coercivity is needed only on
the values of fixed fields. The localization gives `‖v‖ ≤ 2 (C ‖f‖ + K sup ‖v‖)`, and the
interpolation on the torus removes the supremum:
`‖v‖ ≤ 4 (C + K (4 K)³ / min(1, μ)) ‖f‖`. The constant is the same for every `s` in `[0, 1]`,
because `B_s` has the Lipschitz constant of `B`, supremum at most `1 + sup ‖B‖` and coercivity
constant `min(1, μ)`. The continuation from `s = 0`, where the compression is the identity,
shows that the compression at `s = 1` is invertible with the same bound.

## Main results

* **definition** `TorusEuler.freezingFixedSpace` and `TorusEuler.freezingCompression`: for a
  bounded operator `P` on a normed space, the closed subspace of the vectors fixed by `P`, and
  for an idempotent `P` and an operator `A` the map `v ↦ P (A v)` on that subspace.
* **definition** `TorusEuler.freezingHaarEmbedding`: the embedding of half-Hölder fields on the
  torus with values in a Hilbert space into `L²` for the Haar measure.
* **definition** `TorusEuler.freezingCoefficientLine`: the coefficient `B_s = (1 - s) + s B`.
* **lemma** `TorusEuler.freezingHaarEmbedding_compressed_line_bound`: if `P` is idempotent and
  symmetric for the `L²` pairing with fixed fields, `v` is fixed by `P`, `s` lies in `[0, 1]` and
  `μ ‖v(a)‖² ≤ ⟨B(a) v(a), v(a)⟩` at every label with `μ > 0`, then
  `‖v‖_{L²} ≤ ‖P (B_s v)‖ / min(1, μ)`.
* **lemma** `TorusEuler.exists_freezingCompressionEquiv`: let `P` be as above, let `B` be
  Lipschitz with constant `L` and coercive with constant `μ > 0` on the values of fixed fields,
  and let `F s a`, `G s a` be operators of norm at most `C` that satisfy, for `s` in `[0, 1]` and
  every label `a`, the frozen identity for `B_s` and the estimate with constant `D` away from
  the support of the source, where `0 < r ≤ 1` and `8 C L √r ≤ 1/2`. Then the compression
  `v ↦ P (B v)` is a continuous linear equivalence of the fields fixed by `P`, and its inverse
  has norm at most `4 (C + K (4 K)³ / min(1, μ))` with
  `K = freezingLowerOrder r (2 D (1 + sup ‖B‖))`.

## Relations

The module uses the product `TorusEuler.HalfHolder.coefficientMul`
(`Euler.Torus.Endpoint.CoefficientCompatibility`), the estimates
`TorusEuler.halfHolder_norm_le_of_frozen_operator` and
`TorusEuler.freezing_torus_absorb_supremum` (`Euler.Torus.Endpoint.FreezingLocalization`) and
the continuation `TorusEuler.exists_freezingContinuationEquiv`
(`Euler.Torus.Endpoint.FreezingContinuation`). `Euler.Torus.Endpoint.FreezingConcreteSolvability`
supplies the Fourier multipliers and turns the bound into a power of the size of the
coefficient. The fixed space and the compression are the form in which all later inverses are
stated: `Euler.Torus.Endpoint.ConcreteInverses`, `Euler.Torus.Endpoint.InstantaneousInverse`,
`Euler.Torus.Endpoint.ConcreteSpatialBootstrap` and the statements of Lemma A.2 in the folder
`Paper/`. `Euler.Torus.Endpoint.ConcreteProjection` and `Euler.Torus.Endpoint.SpatialRegularity`
use the embedding into `L²`.

## What stays open

The frozen multipliers `F s a`, `G s a`, their bound `C`, the frozen identity, the estimate away
from the support, the pairing identity for `P` and the condition on the radius are hypotheses.
They are discharged in `Euler.Torus.Endpoint.FreezingConcreteSolvability` and, for the Leray
projections, in `Euler.Torus.Endpoint.ConcreteProjection`. The bound is not yet a power of the
size of the coefficient. The statement is for the space `C^{0,1/2}` only.
-/

@[expose] public section

open BoundedContinuousFunction ContinuousLinearMap MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TorusEuler

section Compression

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fixed space of a bounded operator is closed in the ambient space: the subspace of the
vectors `v` with `P v = v`, the kernel of `P - 1`. For an idempotent `P` it is the range of `P`.
With `P` the Leray projection `R` on Hölder fields it is the projected space `R C^{0,1/2}` on
which Lemma A.2 inverts `v ↦ R (B v)`; the inverses of this folder are stated on it. -/
def freezingFixedSpace (P : E →L[ℝ] E) : Submodule ℝ E := (P - 1).ker

/-- A vector lies in the fixed space of `P` exactly when `P` fixes it. -/
@[simp] theorem mem_freezingFixedSpace (P : E →L[ℝ] E) (v : E) :
    v ∈ freezingFixedSpace P ↔ P v = v := by
  change (P - 1) v = 0 ↔ _
  simp only [_root_.sub_apply, one_apply_eq_self, sub_eq_zero]

/-- The fixed space of a bounded operator is a closed subset. -/
theorem isClosed_freezingFixedSpace (P : E →L[ℝ] E) :
    IsClosed (freezingFixedSpace P : Set E) := (P - 1).isClosed_ker

/-- The fixed space of a bounded operator on a Banach space is a Banach space. -/
instance [CompleteSpace E] (P : E →L[ℝ] E) : CompleteSpace (freezingFixedSpace P) :=
  (isClosed_freezingFixedSpace P).isComplete.completeSpace_coe

/-- Apply the coefficient and project back to the fixed space: for an idempotent operator `P`
and a bounded operator `A`, the bounded operator `v ↦ P (A v)` on the space of the vectors fixed
by `P`. With `A` the multiplication by a coefficient `B` it is the operator `v ↦ R (B v)` of
Lemma A.2 on the projected space, and every inverse of this folder is an inverse of such a
compression. -/
def freezingCompression (P A : E →L[ℝ] E) (hP : ∀ v, P (P v) = P v) :
    freezingFixedSpace P →L[ℝ] freezingFixedSpace P :=
  (P.comp A).restrict (fun v _ => (mem_freezingFixedSpace P _).mpr (hP (A v)))

/-- As a vector of the ambient space, the compression applied to `v` is `P (A v)`. -/
@[simp] theorem freezingCompression_val (P A : E →L[ℝ] E) (hP : ∀ v, P (P v) = P v)
    (v : freezingFixedSpace P) : (freezingCompression P A hP v).val = P (A v.val) := rfl

/-- On the fixed space, the line from the identity to the compression of `A` is the compression
of the line from the identity to `A`: its value at `v` is `P` applied to `((1 - s) + s A) v`. -/
theorem freezingCompressionLine_val (P A : E →L[ℝ] E) (hP : ∀ v, P (P v) = P v)
    (s : ℝ) (v : freezingFixedSpace P) :
    (freezingContinuationLine (freezingCompression P A hP) s v).val =
      P (freezingContinuationLine A s v.val) := by
  rw [freezingContinuationLine_project P A s ((mem_freezingFixedSpace P _).mp v.property)]
  rfl

end Compression

section Haar

local notation "Labels" => UnitAddTorus (Fin 3)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "W" => HalfHolder Labels H
local notation "W₂" => Lp H 2 unitTorusMeasure
local notation "M" => HalfHolder Labels (H →L[ℝ] H)

/-- The spatial Haar embedding for either of the Hilbert coefficient spaces of Lemma A.2: the
bounded linear map that sends a half-Hölder field on the torus with values in a real inner
product space `H` to its class in `L²` of the torus, for the Haar measure, with values in `H`.
The `L²` estimate of the proof of Lemma A.2 and the pairing identity asked of the projection are
stated with it, for `H = ℝ³` and for `H` the paths in time. -/
noncomputable def freezingHaarEmbedding : W →L[ℝ] W₂ :=
  (BoundedContinuousFunction.toLp 2 unitTorusMeasure ℝ).comp <|
    (ContinuousLinearMap.fst ℝ (Labels →ᵇ H) (DistinctPairs Labels →ᵇ H)).comp
      (halfHolderSubspace Labels H).toSubmodule.subtypeL

/-- The class in `L²` of a half-Hölder field agrees with the field almost everywhere. -/
theorem freezingHaarEmbedding_apply_ae (v : W) :
    (freezingHaarEmbedding v : Labels → H) =ᵐ[unitTorusMeasure] fun a => HalfHolder.eval a v :=
  BoundedContinuousFunction.coeFn_toLp 2 unitTorusMeasure ℝ v.val.1

/-- The embedding of half-Hölder fields into `L²` is injective: a continuous field that vanishes
almost everywhere for the Haar measure vanishes. -/
theorem freezingHaarEmbedding_injective :
    Function.Injective (freezingHaarEmbedding (H := H)) := by
  intro v w h
  change (BoundedContinuousFunction.toLp 2 unitTorusMeasure ℝ) v.val.1 =
    (BoundedContinuousFunction.toLp 2 unitTorusMeasure ℝ) w.val.1 at h
  have h' : v.val.1 = w.val.1 := BoundedContinuousFunction.toLp_injective unitTorusMeasure h
  exact HalfHolder.ext fun a => congrArg (fun f : Labels →ᵇ H => f a) h'

/-- The `L²` norm of a half-Hölder field on the torus is at most its half-Hölder norm, since the
Haar measure has total mass one. -/
theorem norm_freezingHaarEmbedding_apply_le (v : W) :
    ‖freezingHaarEmbedding v‖ ≤ ‖v‖ := by
  let L : (Labels →ᵇ H) →L[ℝ] W₂ := BoundedContinuousFunction.toLp 2 unitTorusMeasure ℝ
  have hL : ‖L‖ ≤ 1 := by
    have h := BoundedContinuousFunction.toLp_norm_le (p := 2) (𝕜 := ℝ) (E := H) unitTorusMeasure
    rw [measureUnivNNReal, measure_univ, ENNReal.toNNReal_one, NNReal.coe_one, Real.one_rpow] at h
    exact h
  change ‖L v.val.1‖ ≤ ‖v‖
  calc
    _ ≤ 1 * ‖v.val.1‖ := L.le_of_opNorm_le hL _
    _ ≤ _ := by
      change 1 * ‖v.val.1‖ ≤ ‖v.val‖
      simpa only [one_mul] using norm_fst_le v.val

/-- The `L²` inner product of two half-Hölder fields is the integral over the torus of the inner
products of their values. -/
theorem freezingHaarEmbedding_inner (v w : W) :
    ⟪freezingHaarEmbedding v, freezingHaarEmbedding w⟫_ℝ =
      ∫ a, ⟪HalfHolder.eval a v, HalfHolder.eval a w⟫_ℝ ∂unitTorusMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [freezingHaarEmbedding_apply_ae v, freezingHaarEmbedding_apply_ae w] with a hv hw
  rw [hv, hw]

/-- The `L²` norm of a half-Hölder field is the square root of the integral over the torus of
the squared norms of its values. -/
theorem norm_freezingHaarEmbedding_eq (v : W) :
    ‖freezingHaarEmbedding v‖ = Real.sqrt (∫ a, ‖HalfHolder.eval a v‖ ^ 2 ∂unitTorusMeasure) := by
  rw [← Real.sqrt_sq (norm_nonneg (freezingHaarEmbedding v)),
    ← real_inner_self_eq_norm_sq, freezingHaarEmbedding_inner]
  simp only [real_inner_self_eq_norm_sq]

/-- The identity coefficient for the affine deformation in Lemma A.2. -/
noncomputable def freezingIdentityCoefficient : M :=
  HalfHolder.ofBound (ContinuousMap.const Labels (1 : H →L[ℝ] H))
    (fun _ => (norm_id_le (𝕜 := ℝ) (E := H)))
    (fun _ _ => by
      change ‖(1 : H →L[ℝ] H) - 1‖ ≤ 1 * Real.sqrt _
      simpa only [sub_self, norm_zero, one_mul] using Real.sqrt_nonneg _)

/-- The identity coefficient is the identity operator at every label. -/
@[simp] theorem freezingIdentityCoefficient_eval (a : Labels) :
    HalfHolder.eval a (freezingIdentityCoefficient (H := H)) = 1 := rfl

/-- The deformed coefficient `B_s = (1 - s) I + s B` of the proof of Lemma A.2, as a half-Hölder
field of operators: the identity at `s = 0` and `B` at `s = 1`. The a priori estimate is proved
for every `B_s`, `0 ≤ s ≤ 1`, with one constant, and the continuation then inverts the operator
at `s = 1`. -/
noncomputable def freezingCoefficientLine (B : M) (s : ℝ) : M :=
  (1 - s) • freezingIdentityCoefficient + s • B

/-- At each label the deformed coefficient is `(1 - s)` times the identity plus `s` times the
value of `B`. -/
@[simp] theorem freezingCoefficientLine_eval (B : M) (s : ℝ) (a : Labels) :
    HalfHolder.eval a (freezingCoefficientLine B s) =
      (1 - s) • (1 : H →L[ℝ] H) + s • HalfHolder.eval a B := by
  simp only [freezingCoefficientLine, map_add, map_smul,
    freezingIdentityCoefficient_eval]

/-- Multiplication by the deformed coefficient is the line from the identity to the
multiplication by `B`. -/
theorem freezingCoefficientLine_mul (B : M) (s : ℝ) (v : W) :
    (freezingCoefficientLine B s).coefficientMul v =
      freezingContinuationLine B.coefficientMul s v := by
  apply HalfHolder.ext
  intro a
  simp only [HalfHolder.eval_coefficientMul, freezingCoefficientLine_eval, _root_.add_apply,
    _root_.smul_apply, one_apply_eq_self, freezingContinuationLine, map_add, map_smul]

/-- For `s` in `[0, 1]` the deformed coefficient has the Lipschitz constant of `B`. -/
theorem freezingCoefficientLine_lipschitz (B : M) {L s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hB : ∀ a b, ‖HalfHolder.eval a B - HalfHolder.eval b B‖ ≤ L * dist a b) (a b : Labels) :
    ‖HalfHolder.eval a (freezingCoefficientLine B s) -
      HalfHolder.eval b (freezingCoefficientLine B s)‖ ≤ L * dist a b := by
  simp only [freezingCoefficientLine_eval]
  rw [show ∀ x y : H →L[ℝ] H,
      (1 - s) • (1 : H →L[ℝ] H) + s • x - ((1 - s) • (1 : H →L[ℝ] H) + s • y) =
        s • (x - y) by intros; rw [smul_sub]; abel]
  rw [norm_smul, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hB a b)

/-- For `s` in `[0, 1]` the supremum of the deformed coefficient is at most one plus the supremum
of `B`. -/
theorem freezingCoefficientLine_sup_le (B : M) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖(freezingCoefficientLine B s).val.1‖ ≤ 1 + ‖B.val.1‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro a
  change ‖HalfHolder.eval a (freezingCoefficientLine B s)‖ ≤ _
  simp only [freezingCoefficientLine_eval]
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  calc
    _ ≤ ‖(1 - s) • (1 : H →L[ℝ] H)‖ + ‖s • HalfHolder.eval a B‖ := norm_add_le _ _
    _ ≤ (1 - s) * 1 + s * ‖B.val.1‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h1s, Real.norm_of_nonneg hs.1]
      exact add_le_add (mul_le_mul_of_nonneg_left (norm_id_le (𝕜 := ℝ) (E := H)) h1s)
        (mul_le_mul_of_nonneg_left (B.val.1.norm_coe_le_norm a) hs.1)
    _ ≤ 1 + ‖B.val.1‖ := by nlinarith only [hs.1, mul_le_of_le_one_left (norm_nonneg B.val.1) hs.2]

/-- Pointwise coercivity on the projected unknown supplies the same $L^2$
coefficient for every member of the affine deformation. -/
theorem freezingHaarEmbedding_line_coercive (B : M) (v : W) {μ s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hB : ∀ a, μ * ‖HalfHolder.eval a v‖ ^ 2 ≤
      ⟪HalfHolder.eval a B (HalfHolder.eval a v), HalfHolder.eval a v⟫_ℝ) :
    (min 1 μ) * ‖freezingHaarEmbedding v‖ ^ 2 ≤
      ⟪freezingHaarEmbedding ((freezingCoefficientLine B s).coefficientMul v),
        freezingHaarEmbedding v⟫_ℝ := by
  let w := (freezingCoefficientLine B s).coefficientMul v
  have hleft : Integrable (fun a : Labels => (min 1 μ) * ‖HalfHolder.eval a v‖ ^ 2)
      unitTorusMeasure := by
    rw [← integrableOn_univ]
    exact ((v.val.1.continuous.norm.pow 2).const_mul _).continuousOn.integrableOn_compact isCompact_univ
  have hright : Integrable (fun a : Labels => ⟪HalfHolder.eval a w, HalfHolder.eval a v⟫_ℝ)
      unitTorusMeasure := by
    rw [← integrableOn_univ]
    exact (w.val.1.continuous.inner v.val.1.continuous).continuousOn.integrableOn_compact isCompact_univ
  change _ ≤ ⟪freezingHaarEmbedding w, freezingHaarEmbedding v⟫_ℝ
  rw [← real_inner_self_eq_norm_sq, freezingHaarEmbedding_inner, freezingHaarEmbedding_inner]
  simp only [real_inner_self_eq_norm_sq]
  rw [← integral_const_mul]
  apply integral_mono hleft hright
  intro a
  let u := HalfHolder.eval a v
  change min 1 μ * ‖u‖ ^ 2 ≤ ⟪HalfHolder.eval a w, u⟫_ℝ
  calc
    _ = (1 - s) * (min 1 μ * ‖u‖ ^ 2) + s * (min 1 μ * ‖u‖ ^ 2) := by ring
    _ ≤ (1 - s) * ‖u‖ ^ 2 + s * ⟪HalfHolder.eval a B u, u⟫_ℝ :=
      add_le_add (mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 μ) (sq_nonneg ‖u‖))
        (sub_nonneg.mpr hs.2))
      (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (min_le_right 1 μ) (sq_nonneg ‖u‖)).trans (hB a)) hs.1)
    _ = _ := by
      simp only [w, u, HalfHolder.eval_coefficientMul, freezingCoefficientLine_eval,
        _root_.add_apply, _root_.smul_apply, one_apply_eq_self, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- Testing the compressed affine operator against its unknown gives the
uniform spatial $L^2$ bound needed in the localization estimate. Precisely: let `P` be an
idempotent bounded operator on the half-Hölder fields on the torus with values in a real inner
product space, symmetric for the `L²` pairing with the fields it fixes. Let `v` be fixed by `P`,
let `s` lie in `[0, 1]`, and let `μ ‖v(a)‖² ≤ ⟪B(a) v(a), v(a)⟫` at every label `a`, with
`μ > 0`. Then the `L²` norm of `v` is at most `1 / min(1, μ)` times the half-Hölder norm of
`f = P (B_s v)`, where `B_s = (1 - s) + s B`. This is the first step of the proof of Lemma A.2,
`μ ‖v‖² ≤ ⟨B v, v⟩ = ⟨f, v⟩` in `L²`, uniformly along the deformation;
`exists_freezingCompressionEquiv` uses it for the interpolation. The proof replaces `⟨f, v⟩` by
`⟨B_s v, v⟩` with the pairing identity, applies `freezingHaarEmbedding_line_coercive`, and bounds
the `L²` norm of `f` by its half-Hölder norm. -/
theorem freezingHaarEmbedding_compressed_line_bound
    (P : W →L[ℝ] W) (hP : ∀ v, P (P v) = P v) (B : M)
    (hpair : ∀ w (v : freezingFixedSpace P),
      ⟪freezingHaarEmbedding (P w), freezingHaarEmbedding v.val⟫_ℝ =
        ⟪freezingHaarEmbedding w, freezingHaarEmbedding v.val⟫_ℝ)
    (v : freezingFixedSpace P) {μ s : ℝ} (hμ : 0 < μ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hB : ∀ a, μ * ‖HalfHolder.eval a v.val‖ ^ 2 ≤
      ⟪HalfHolder.eval a B (HalfHolder.eval a v.val), HalfHolder.eval a v.val⟫_ℝ) :
    let f := (freezingContinuationLine (freezingCompression P B.coefficientMul hP) s v).val
    ‖freezingHaarEmbedding v.val‖ ≤ (min 1 μ)⁻¹ * ‖f‖ := by
  let f := (freezingContinuationLine (freezingCompression P B.coefficientMul hP) s v).val
  let U := freezingHaarEmbedding v.val
  have hν : 0 < min 1 μ := lt_min zero_lt_one hμ
  have hF : f = P ((freezingCoefficientLine B s).coefficientMul v.val) := by
    rw [freezingCoefficientLine_mul]
    exact freezingCompressionLine_val P B.coefficientMul hP s v
  have htest : min 1 μ * ‖U‖ ^ 2 ≤ ⟪freezingHaarEmbedding f, U⟫_ℝ := by
    rw [hF, hpair]
    exact freezingHaarEmbedding_line_coercive B v.val hs hB
  change ‖U‖ ≤ (min 1 μ)⁻¹ * ‖f‖
  by_cases hzero : ‖U‖ = 0
  · rw [hzero]
    exact mul_nonneg (inv_nonneg.mpr hν.le) (norm_nonneg _)
  have hpos : 0 < ‖U‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  have h := htest.trans ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_freezingHaarEmbedding_apply_le f) (norm_nonneg U)))
  rw [pow_two, ← mul_assoc] at h
  have hh := le_of_mul_le_mul_right h hpos
  rw [mul_comm (min 1 μ) ‖U‖] at hh
  simpa only [div_eq_mul_inv, mul_comm] using (le_div_iff₀ hν).mpr hh

variable [CompleteSpace H]

/-- Lemma A.2 on the projected half-Hölder space, given the frozen multiplier
bounds and identities uniformly along the affine deformation. Coercivity is
required only on values of projected fields, so the same result applies
when the projection includes a zero-time-mean constraint. Precisely: let `H` be a real Hilbert
space, `P` an idempotent bounded operator on the half-Hölder fields on the torus with values in
`H` that is symmetric for the `L²` pairing with the fields it fixes, and `B` a half-Hölder field
of operators on `H` with `‖B(a) - B(b)‖ ≤ L dist(a, b)` and
`μ ‖v(a)‖² ≤ ⟪B(a) v(a), v(a)⟫` for every field `v` fixed by `P`, where `μ > 0`. Let
`0 < r ≤ 1`, `C, D ≥ 0` with `8 C L √r ≤ 1/2`, and for `s` in `[0, 1]` and labels `a` let
`F s a`, `G s a` be operators on half-Hölder fields of norm at most `C` such that: every fixed
`v` equals `F s a (P (B_s v)) + G s a w`, where `w` is the source `x ↦ (B_s(a) - B_s(x)) v(x)`
and `B_s = (1 - s) + s B`; and for every `w` that vanishes within distance `r` of `a` the
increments of `G s a w` from `a` to points within `r/4` are at most `D sup ‖w‖` times the
distance. Then there is a continuous linear equivalence of the fields fixed by `P` that equals
the compression `v ↦ P (B v)`, and its inverse has norm at most
`4 (C + K (4 K)³ / min(1, μ))`, where `K = freezingLowerOrder r (2 D (1 + sup ‖B‖))`.
`Euler.Torus.Endpoint.FreezingConcreteSolvability` supplies `F` and `G` as Fourier multipliers.
The proof establishes the bound `‖v‖ ≤ 4 (C + K (4 K)³ / min(1, μ)) ‖P (B_s v)‖` for every `s`,
by localization, the `L²` bound and interpolation, and concludes with
`exists_freezingContinuationEquiv`. -/
theorem exists_freezingCompressionEquiv
    (P : W →L[ℝ] W) (hP : ∀ v, P (P v) = P v) (B : M)
    (F G : ℝ → Labels → W →L[ℝ] W) {r C D L μ : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 0 ≤ L) (hμ : 0 < μ)
    (hBlip : ∀ a b, ‖HalfHolder.eval a B - HalfHolder.eval b B‖ ≤ L * dist a b)
    (hsmall : 8 * C * L * Real.sqrt r ≤ 1 / 2)
    (hpair : ∀ w (v : freezingFixedSpace P),
      ⟪freezingHaarEmbedding (P w), freezingHaarEmbedding v.val⟫_ℝ =
        ⟪freezingHaarEmbedding w, freezingHaarEmbedding v.val⟫_ℝ)
    (hcoercive : ∀ (v : freezingFixedSpace P) a, μ * ‖HalfHolder.eval a v.val‖ ^ 2 ≤
      ⟪HalfHolder.eval a B (HalfHolder.eval a v.val), HalfHolder.eval a v.val⟫_ℝ)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a, ‖F s a‖ ≤ C)
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a, ‖G s a‖ ≤ C)
    (hfreeze : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (v : freezingFixedSpace P) a w,
      (∀ x, HalfHolder.eval x w =
        (HalfHolder.eval a (freezingCoefficientLine B s) -
          HalfHolder.eval x (freezingCoefficientLine B s)) (HalfHolder.eval x v.val)) →
      v.val = F s a (P ((freezingCoefficientLine B s).coefficientMul v.val)) + G s a w)
    (hoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a w,
      (∀ x, dist x a ≤ r → HalfHolder.eval x w = 0) →
      ∀ b, dist a b ≤ r / 4 →
        ‖HalfHolder.eval a (G s a w) - HalfHolder.eval b (G s a w)‖ ≤
          D * ‖w.val.1‖ * dist a b) :
    let K := freezingLowerOrder r (2 * D * (1 + ‖B.val.1‖))
    ∃ e : freezingFixedSpace P ≃L[ℝ] freezingFixedSpace P,
      (e : freezingFixedSpace P →L[ℝ] freezingFixedSpace P) = freezingCompression P B.coefficientMul hP ∧
      ‖(e.symm : freezingFixedSpace P →L[ℝ] freezingFixedSpace P)‖ ≤
        4 * (C + K * (4 * K) ^ 3 * (min 1 μ)⁻¹) := by
  let K := freezingLowerOrder r (2 * D * (1 + ‖B.val.1‖))
  have hK : 1 ≤ K := one_le_freezingLowerOrder _ _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hν : 0 < min 1 μ := lt_min zero_lt_one hμ
  -- by continuation it suffices to prove the a priori estimate for every `s` in `[0, 1]`
  refine exists_freezingContinuationEquiv (freezingCompression P B.coefficientMul hP) ?_ ?_
  · positivity
  · intro s hs v
    let Bₛ := freezingCoefficientLine B s
    let f := (freezingContinuationLine (freezingCompression P B.coefficientMul hP) s v).val
    change ‖v.val‖ ≤ 4 * (C + K * (4 * K) ^ 3 * (min 1 μ)⁻¹) * ‖f‖
    have hf : f = P (Bₛ.coefficientMul v.val) := by
      dsimp only [Bₛ]
      rw [freezingCoefficientLine_mul]
      exact freezingCompressionLine_val P B.coefficientMul hP s v
    -- localization: `‖v‖ ≤ 2 (C ‖f‖ + K sup ‖v‖)` for the deformed coefficient
    have hloc := halfHolder_norm_le_of_frozen_operator Bₛ f v.val (F s) (G s)
      hr hr₁ hC hD hL (freezingCoefficientLine_lipschitz B hs hBlip)
      (hF s hs) (hG s hs) hsmall (fun a w hw => by rw [hf]; exact hfreeze s hs v a w hw)
      (hoff s hs)
    have hKₛ : freezingLowerOrder r (2 * D * ‖Bₛ.val.1‖) ≤ K := by
      unfold freezingLowerOrder K
      exact max_le_max le_rfl (max_le_max
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (freezingCoefficientLine_sup_le B hs) (by positivity))
          (Real.sqrt_nonneg _)) le_rfl)
    have hprior : ‖v.val‖ ≤ 2 * (C * ‖f‖ + K * ‖v.val.val.1‖) :=
      hloc.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hKₛ (norm_nonneg _))) (by norm_num))
    -- the `L²` bound from coercivity, then interpolation removes the supremum
    have hco := freezingHaarEmbedding_compressed_line_bound P hP B hpair v hμ hs (hcoercive v)
    rw [norm_freezingHaarEmbedding_eq] at hco
    exact freezing_torus_absorb_supremum f v.val hK hprior hco

end Haar

end TorusEuler
