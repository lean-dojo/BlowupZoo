/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointInstantaneousInverse.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.ConcreteInverses
public import Euler.Torus.Endpoint.TimeRegularity

/-!
# The inverse of `v ↦ P (K(t) v)` at each time, and its smoothness in time

If a curve `t ↦ K(t)` of Hölder matrix fields on the torus is `Cⁿ` in time, with common Lipschitz,
coercivity and supremum bounds `L`, `μ > 0` and `M`, then the inverses of `v ↦ P (K(t) v)` on
divergence-free Hölder fields are `Cⁿ` in time. This is
`TorusEuler.exists_endpointInstantaneousInverseFamily`, with the bound `C (4 + μ⁻¹ + M + L)^145` for
each inverse. `Euler.Torus.Endpoint.MixedTimeRecovery` and
`Euler.Torus.Endpoint.JointHaarRegularity` use the family.

## Motivation

The proof of Theorem A.1 of the paper (Appendix A, the subsection on recovering the velocity at
each time) solves the projected equation first in `L²` of time. To obtain a velocity that is
continuous in time it then inverts, at every time `t`, the operator `S(t) u = P (K(t) u)` on the
divergence-free fields of `C^{0,1/2}`: the paper bounds `S(t)⁻¹` uniformly by Lemma A.2 with
`H = ℝ³`, notes that it is continuous in `t`, and for smooth `K` smooth in `t`. The same inverse
is the last assertion of Theorem 4.2. Does a coefficient that depends on time in a `Cⁿ` way give
an inverse that depends on time in a `Cⁿ` way, with a bound that is uniform in time? This module
answers: it gives the instantaneous real Leray inverse as a smooth operator on a time slab.

## The idea

At a fixed time this is the first case of Lemma A.2, stated on the space of weakly
divergence-free half-Hölder fields: the fields fixed by the Leray projection are exactly these
fields, so the inverse on the fixed space is an inverse on this space, with the same norm. For
a curve `t ↦ K(t)` of coefficients the forward operators `S(t)` depend on `t` as regularly as
`K` does in the Hölder norm, because multiplication by a coefficient is linear and bounded in
the coefficient. Inversion of operators is smooth on the set of invertible operators, so
`t ↦ S(t)⁻¹` has the regularity of `K`. The bound at each time uses a common Lipschitz constant,
a common coercivity constant and a common bound for the supremum of `K(t)`.

## Main results

* **lemma** `TorusEuler.exists_endpointSpatialSolenoidalInverse`: there is an absolute `C ≥ 0`
  such that for every half-Hölder field `K` of matrices on the torus that is Lipschitz with
  constant `L ≥ 0` and satisfies `μ ‖v‖² ≤ ⟨K(a) v, v⟩`, `μ > 0`, the map `v ↦ P (K v)` is a
  continuous linear equivalence of the weakly divergence-free half-Hölder fields, and its
  inverse has norm at most `C (4 + μ⁻¹ + sup ‖K‖ + L)^145`.
* **lemma** `TorusEuler.exists_endpointInstantaneousInverseFamily`: let `t ↦ K(t)` be of class
  `Cⁿ` on a set `I` of times as a curve of half-Hölder fields of matrices, with a common
  Lipschitz constant `L`, coercivity constant `μ > 0` and bound `M` for the suprema on `I`. Then
  there are equivalences `e(t)` of the divergence-free half-Hölder fields with
  `e(t) v = P (K(t) v)` for `t` in `I`, with `‖e(t)⁻¹‖ ≤ C (4 + μ⁻¹ + M + L)^145` on `I`, and
  such that `t ↦ e(t)⁻¹` is of class `Cⁿ` on `I` in the operator norm.

## Relations

The first statement is `TorusEuler.exists_endpointSpatialLerayInverse`
(`Euler.Torus.Endpoint.ConcreteInverses`) carried from the space of the fields fixed by
`TorusEuler.endpointStrongSpatialLeray` to `TorusEuler.endpointHalfHolderSolenoidal`, by
`TorusEuler.endpointStrongSpatialLeray_fixedSpace`. The second applies the first at each time
and uses `TorusEuler.contDiffOn_endpointFixedInverse` and
`TorusEuler.HalfHolder.contDiffOn_coefficientMul` (`Euler.Torus.Endpoint.TimeRegularity`) for
the regularity in time. `Euler.Torus.Endpoint.MixedTimeRecovery` and
`Euler.Torus.Endpoint.JointHaarRegularity` use the family of inverses to recover the velocity
at each time and its derivatives. `Euler.Torus.Endpoint.PhysicalInverseCaps`,
`Euler.Torus.Paper.MeanStatements` and `Euler.Torus.Terminal.MeanParentInverseCaps` use the
inverse at a fixed time.

## What stays open

The coefficient is any curve of half-Hölder fields of matrices; that the kinetic coefficient
`K = (D_a X)ᵀ D_a X` of a flow is such a curve, with these bounds, is proved where the family is
used. The constant of the second statement is the absolute constant of the first, although the
statement lets it depend on the data. The set `I` of times is arbitrary; for `I = [0, T]` the
derivatives are one-sided at the ends.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "S" => endpointHalfHolderSolenoidal
local notation "Fixed" => freezingFixedSpace endpointStrongSpatialLeray

/-- The norm of the space of weakly divergence-free half-Hölder fields, recorded as an instance
for this module. -/
local instance instantaneousSolenoidalNormedGroup : NormedAddCommGroup S := inferInstance
/-- The real normed space structure of the weakly divergence-free half-Hölder fields, recorded
as an instance for this module. -/
local instance instantaneousSolenoidalNormedSpace : NormedSpace ℝ S := inferInstance

private def endpointSpatialFixedIso : Fixed ≃ₗᵢ[ℝ] S where
  toLinearEquiv := LinearEquiv.ofEq _ _ endpointStrongSpatialLeray_fixedSpace
  norm_map' := fun _ => rfl

private theorem endpointSpatialFixedIso_apply (u : Fixed) :
    (endpointSpatialFixedIso u).val = u.val :=
  LinearEquiv.coe_ofEq_apply endpointStrongSpatialLeray_fixedSpace u

private theorem endpointSpatialFixedIso_symm_apply (u : S) :
    (endpointSpatialFixedIso.symm u).val = u.val := by
  simpa only [endpointSpatialFixedIso_apply] using
    congrArg (fun q : S => q.val) (endpointSpatialFixedIso.apply_symm_apply u)

/-- The inverse on the fixed space is the inverse on the canonical spatial
solenoidal subspace used by the endpoint recovery theorem. Precisely: there is an absolute
constant `C ≥ 0` such that, for every half-Hölder field `K` of matrices on the torus with
`‖K(a) - K(b)‖ ≤ L dist(a, b)`, `L ≥ 0`, and `μ ‖v‖² ≤ ⟪K(a) v, v⟫`, `μ > 0`, there is a
continuous linear equivalence `e` of the space `endpointHalfHolderSolenoidal` of weakly
divergence-free half-Hölder fields with `e v = P (K v)`, `P` the Leray projection onto that
space, and `‖e⁻¹‖ ≤ C (4 + μ⁻¹ + sup ‖K‖ + L) ^ 145`. This is the inverse `(P K(t))⁻¹` of the
last assertion of Theorem 4.2 at one time; `Euler.Torus.Endpoint.PhysicalInverseCaps` and
`Euler.Torus.Paper.MeanStatements` use it. The proof carries
`exists_endpointSpatialLerayInverse` along the identification of the fields fixed by the Leray
projection with the divergence-free fields, which preserves norms. -/
theorem exists_endpointSpatialSolenoidalInverse :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (K : HalfHolder A (Vec3 →L[ℝ] Vec3)) {μ L : ℝ}, 0 < μ → 0 ≤ L →
      (∀ a b, ‖HalfHolder.eval a K - HalfHolder.eval b K‖ ≤ L * dist a b) →
      (∀ a v, μ * ‖v‖ ^ 2 ≤ ⟪HalfHolder.eval a K v, v⟫_ℝ) →
      ∃ e : S ≃L[ℝ] S,
        (∀ v : S, e v = endpointStrongSpatialProjection (K.coefficientMul v.val)) ∧
        ‖(e.symm : S →L[ℝ] S)‖ ≤ C * (4 + μ⁻¹ + ‖K.val.1‖ + L) ^ 145 := by
  obtain ⟨C, hC, hS⟩ := exists_endpointSpatialLerayInverse
  refine ⟨C, hC, ?_⟩
  intro K μ L hμ hL hK hpos
  obtain ⟨e, he, hBound⟩ := hS K hμ hL hK hpos
  let iso := endpointSpatialFixedIso.toContinuousLinearEquiv
  let g := iso.symm.trans (e.trans iso)
  refine ⟨g, ?_, ?_⟩
  · intro v
    apply Subtype.ext
    change (endpointSpatialFixedIso (e (endpointSpatialFixedIso.symm v))).val =
      endpointStrongSpatialLeray (K.coefficientMul v.val)
    rw [endpointSpatialFixedIso_apply, show (e (endpointSpatialFixedIso.symm v)).val =
      endpointStrongSpatialLeray (K.coefficientMul (endpointSpatialFixedIso.symm v).val) from
        congrArg (fun q : Fixed => q.val)
          (DFunLike.congr_fun he (endpointSpatialFixedIso.symm v)),
      endpointSpatialFixedIso_symm_apply]
  · have hBudget : 0 ≤ C * (4 + μ⁻¹ + ‖K.val.1‖ + L) ^ 145 :=
      (norm_nonneg (e.symm : Fixed →L[ℝ] Fixed)).trans hBound
    apply opNorm_le_bound _ hBudget
    intro v
    change ‖endpointSpatialFixedIso (e.symm (endpointSpatialFixedIso.symm v))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact ((e.symm : Fixed →L[ℝ] Fixed).le_of_opNorm_le hBound
      (endpointSpatialFixedIso.symm v)).trans_eq
        (by rw [LinearIsometryEquiv.norm_map])

/-- The instantaneous inverse exists on the common solenoidal space and has all
time derivatives carried by the coefficient curve. Precisely: let `I` be a set of times and let
`t ↦ K t` be of class `Cⁿ` on `I` as a curve in the half-Hölder fields of matrices on the torus.
Suppose that for `t` in `I` the field `K t` is Lipschitz with constant `L ≥ 0`, satisfies
`μ ‖v‖² ≤ ⟪K t (a) v, v⟫` with `μ > 0`, and has supremum at most `M`. Then there are a constant
`C ≥ 0` and continuous linear equivalences `e t` of the weakly divergence-free half-Hölder
fields such that, for `t` in `I`, `e t v = P (K t v)` and
`‖(e t)⁻¹‖ ≤ C (4 + μ⁻¹ + M + L) ^ 145`, and such that `t ↦ (e t)⁻¹` is of class `Cⁿ` on `I` in
the operator norm. This is the family `S(t)⁻¹` of the proof of Theorem A.1, with its uniform
bound and its regularity in time; `Euler.Torus.Endpoint.MixedTimeRecovery` uses it to obtain
the representative of the velocity that is continuous in time. The proof applies
`exists_endpointSpatialSolenoidalInverse` at each time; the forward operators are `Cⁿ` in `t`
because multiplication is bounded and linear in the coefficient, and inversion of operators
preserves this regularity. -/
theorem exists_endpointInstantaneousInverseFamily {I : Set ℝ} {n : ℕ∞ω}
    {K : ℝ → HalfHolder A (Vec3 →L[ℝ] Vec3)} {μ L M : ℝ}
    (hμ : 0 < μ) (hL : 0 ≤ L) (hc : ContDiffOn ℝ n K I)
    (hLip : ∀ t ∈ I, ∀ a b, ‖HalfHolder.eval a (K t) - HalfHolder.eval b (K t)‖ ≤ L * dist a b)
    (hPos : ∀ t ∈ I, ∀ a v, μ * ‖v‖ ^ 2 ≤ ⟪HalfHolder.eval a (K t) v, v⟫_ℝ)
    (hM : ∀ t ∈ I, ‖(K t).val.1‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℝ → S ≃L[ℝ] S,
      (∀ t ∈ I, ∀ v : S, e t v = endpointStrongSpatialProjection ((K t).coefficientMul v.val)) ∧
      (∀ t ∈ I, ‖((e t).symm : S →L[ℝ] S)‖ ≤ C * (4 + μ⁻¹ + M + L) ^ 145) ∧
      ContDiffOn ℝ n (fun t => ((e t).symm : S →L[ℝ] S)) I := by
  classical
  obtain ⟨C, hC, hInv⟩ := exists_endpointSpatialSolenoidalInverse
  have hAt (t : ℝ) (ht : t ∈ I) := hInv (K t) hμ hL (hLip t ht) (hPos t ht)
  choose e he hb using hAt
  let g (t : ℝ) : S ≃L[ℝ] S := if ht : t ∈ I then e t ht else ContinuousLinearEquiv.refl ℝ S
  have hForward (t : ℝ) (ht : t ∈ I) (v : S) :
      g t v = endpointStrongSpatialProjection ((K t).coefficientMul v.val) := by
    simpa only [g, dite_eq_left ht] using he t ht v
  refine ⟨C, hC, g, hForward, ?_, ?_⟩
  · intro t ht
    have ht₀ := hb t ht
    rw [show g t = e t ht by simp only [g, dite_eq_left ht]]
    apply ht₀.trans
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [hM t ht]) 145) hC
  · let : CompleteSpace S := isClosed_endpointHalfHolderSolenoidal.completeSpace_coe
    apply contDiffOn_endpointFixedInverse
    have hm := HalfHolder.contDiffOn_coefficientMul hc
    have hsm : ContDiffOn ℝ n (fun t => endpointStrongSpatialProjection.comp
        ((K t).coefficientMul.comp endpointHalfHolderSolenoidal.subtypeL)) I :=
      contDiffOn_const.clm_comp (hm.clm_comp contDiffOn_const)
    exact hsm.congr (fun t ht => ContinuousLinearMap.ext (hForward t ht))

end

end TorusEuler
