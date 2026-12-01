/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointPhysicalInverseCaps.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.MixedProjectionUniform
public import Euler.Torus.Endpoint.PhysicalJetEstimates

/-!
# A bound for the constant of the endpoint inverse by a power of the parent bound

However short the time step `T ≤ 1`, the two operators of the endpoint problem are inverted at the
cost of a power of a scale `D ≥ 1`. By `TorusEuler.exists_endpointPhysicalInverseCaps`, if
`4 + μ⁻¹ + μmix⁻¹ + CK + CΩ + LK + LΩ ≤ C₀ * D ^ a` for the coercivity, Hölder and Lipschitz
constants, then both are invertible with `TorusEuler.endpointPhysicalInverseBudget` at most
`C * D ^ (291 * a)`. Here `C` depends only on `a` and `C₀`.
`Euler.Torus.Endpoint.PhysicalMeanEstimate` and `Euler.Torus.Terminal.MeanParentInverseCaps` apply
it with `a = 9`.

## Motivation

Theorem 4.2 of the paper bounds the label velocity by `A` times the source, with
`A = C (D₋ + ‖M‖∞ + ‖K‖ + ‖Ω‖)^p` for an absolute constant `C` and an absolute exponent `p`, the
norms of `K` and `Ω` being taken in `C_t C^{1,1/2}`. The proof of Proposition 5.2 uses that `A`
is at most a fixed power of the parent bound `𝖣`, whatever the duration `T ≤ 1` of the step.
How large are the inverses of the two operators of the endpoint problem, in terms of the
sizes of the coefficients, and does the bound depend on `T`? This module gives one polynomial
bound with a constant chosen before `T` and the parent. The exponents of the hierarchy of
Section 5 are fixed against it.

## The idea

The fixed-time operator `u ↦ ℙ(K(t) u)` and the projected mixed operator `ℛ(K − JΩ)` are
inverted by the freezing argument of Lemma A.2, with inverses bounded by a constant times the
power `145` of `4 + μ⁻¹ + sup + Lip`, where `μ` is the coercivity constant and `sup`, `Lip` are
the supremum and the Lipschitz constant in the label of the coefficient. For the mixed
operator the constant does not depend on `T`. If all these quantities for `K` and `Ω` are at
most `Q = C₀ Dᵃ`, both inverses are at most a constant times `Q^145`. The constant of order zero
is a product of the two inverse bounds, the norms of the two projections and the sizes of `K`
and `T Ω`, which is at most a constant times `Q^145 · Q · Q^145 = Q^291`. The norm of the mixed
projection is bounded independently of `T` as well. For a parent, `μ = D⁻²`,
`μmix = 1 / (2 D² (1 + ‖M‖)²)`, and the sizes of `K`, `Ω` and of their first derivatives are at
most multiples of `D⁹`, so `a = 9`.

## Main results

* **lemma** `TorusEuler.exists_endpointPhysicalInverseCaps`: for every `a` and `C₀ ≥ 1` there is
  a constant `C ≥ 0` such that, for all `0 < T ≤ 1`, `D ≥ 1`, and all continuous curves `K`, `Ω` of
  Hölder matrix fields on `[0, T]` with mixed realizations, with Hölder bounds `CK`, `CΩ`,
  Lipschitz constants `LK`, `LΩ` in the label, coercivity `μ` of `K(t)` and coercivity `μmix` of
  `K − JΩ` on paths of mean zero, and with
  `4 + μ⁻¹ + μmix⁻¹ + CK + CΩ + LK + LΩ ≤ C₀ Dᵃ`: the fixed-time operators and the projected mixed
  operator are invertible, with inverse bounds `As`, `Am` such that
  `TorusEuler.endpointPhysicalInverseBudget` is at most `C D^(291 a)`.
* **lemma** `TorusEuler.endpointInverseCommonScale_le_power_nine`: for `D ≥ 1` and `0 ≤ M ≤ D`,
  the sum of `4`, the two inverse coercivity constants of a parent and coefficient bounds of
  the form `CK D² + 2 LK D⁷` and `CΩ D³ + 2 LΩ D⁹` with their Lipschitz parts is at most
  `(13 + CK + CΩ + 4 LK + 4 LΩ) D⁹`.
* **lemma** `TorusEuler.exists_endpointPower_absorb_prefactor`: for every `C` and `a` there is
  `b` with `C Dᵃ ≤ Dᵇ` for all `D ≥ 2`.
* **lemma** `TorusEuler.endpointHalfHolderCaps_of_lift_gradient`: a curve of Hölder fields that
  lifts to differentiable functions bounded by `C` with gradients bounded by `L` has Hölder
  norm at most `C + 2L` and Lipschitz constant at most `2L` on the torus.

## Relations

The two inverses are `TorusEuler.exists_endpointSpatialSolenoidalInverse` and
`TorusEuler.exists_endpointMixedLerayInverse_uniform`, and the bound for the mixed projection
is `TorusEuler.exists_norm_endpointStrongMixedLeray_le`. The bounds for the path coefficient
are `TorusEuler.norm_endpointMixedPathCoefficient_sub_le` and
`TorusEuler.norm_endpointMixedPathCoefficient_sup_le`. The arithmetic is
`TorusEuler.endpointRecoveryBudget_scalar_le_power`, with
`TorusEuler.endpointPhysicalInverseBudget_le_of_timeSlices`. The main theorem is used by
`Euler.Torus.Endpoint.PhysicalMeanEstimate`, with `a = 9`, to obtain the power `p` of the
bound of Proposition 5.2, by `Euler.Torus.Paper.MeanStatements` for the constant of
Theorem 4.2, and by `Euler.Torus.Terminal.MeanParentInverseCaps`.

## What stays open

The coercivity of the two operators and the bounds for the coefficients are hypotheses; for
a parent they come from `TorusEuler.kineticForm_elliptic`,
`TorusEuler.endpointMixedPathCoefficient_coercive` and
`TorusEuler.exists_parentMeanCoefficientJetBounds`. The coefficients are measured by their
supremum and their Lipschitz constant in the label, not by the norm of `C^{1,1/2}` as in the
paper. The exponent `291 a` is explicit and is not optimized; the constant `C` is not computed.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "K½" => HalfHolder A (Vec3 →L[ℝ] Vec3)
local notation "S" => endpointHalfHolderSolenoidal
local notation "μt" T => volume.restrict (Ioc (0 : ℝ) T)
local notation "Paths(" T ")" => Lp Vec3 2 (μt T)
local notation "MixedCoefficient(" T ")" => HalfHolder A (Paths(T) →L[ℝ] Paths(T))
local notation "P[" T "]" => endpointStrongMixedLeray T
local notation "W[" T "]" => freezingFixedSpace (endpointStrongMixedLeray T)

/-- The norm of the divergence-free Hölder fields `S`, as a subspace of the Hölder fields. It is
named here so that instance search finds it at once in this module. -/
local instance physicalInverseCapSolenoidalNormedGroup : NormedAddCommGroup S := inferInstance
/-- The real normed space structure of the divergence-free Hölder fields `S`, named for the
same reason as `physicalInverseCapSolenoidalNormedGroup`. -/
local instance physicalInverseCapSolenoidalNormedSpace : NormedSpace ℝ S := inferInstance

private theorem dist_inverseCapTorus_le_one (a b : A) : dist a b ≤ 1 := by
  apply (dist_pi_le_iff zero_le_one).mpr
  intro i
  rw [dist_eq_norm]
  exact (AddCircle.norm_le_half_period (1 : ℝ) (x := a i - b i) (by norm_num : (1 : ℝ) ≠ 0)).trans
    (by norm_num)

/-- Pointwise zeroth- and first-order bounds on the lift control the actual
coefficient's torus half-Hölder norm and Lipschitz constant.

Let `K t` be Hölder fields on the torus, for `t` in `[0, T]`, that lift to functions `k t` on
`ℝ³`, each differentiable, with `‖k t x‖ ≤ C` and `‖∇(k t)(x)‖ ≤ L` at every point. Then
`‖K t‖ ≤ C + 2 * L` in the Hölder norm, and `K t` is Lipschitz on the torus with the constant
`2 * L`, for every `t` of `[0, T]`. This turns the pointwise bounds for `K`, `Ω` and their first
label derivatives into the two sizes that the inverses of this module ask for;
`Euler.Torus.Endpoint.PhysicalMeanEstimate` uses it. The proof joins two points of the torus by
lifts at a distance at most twice their distance and applies the mean value inequality. -/
theorem endpointHalfHolderCaps_of_lift_gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (K : ℝ → HalfHolder A E) (k : ℝ → Vec3 → E)
    (hEval : ∀ t ∈ Icc 0 T, ∀ x, HalfHolder.eval (toUnitTorus x) (K t) = k t x)
    (hDifferentiable : ∀ t ∈ Icc 0 T, Differentiable ℝ (k t))
    (hValue : ∀ t ∈ Icc 0 T, ∀ x, ‖k t x‖ ≤ C)
    (hGradient : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (k t) x‖ ≤ L) :
    (∀ t ∈ Icc 0 T, ‖K t‖ ≤ C + 2 * L) ∧
      ∀ t ∈ Icc 0 T, ∀ a b : A, ‖HalfHolder.eval a (K t) - HalfHolder.eval b (K t)‖ ≤ 2 * L * dist a b := by
  have hL₀ := mul_nonneg zero_le_two hL
  have hLip (t : ℝ) (ht : t ∈ Icc 0 T) (a b : A) :
      ‖HalfHolder.eval a (K t) - HalfHolder.eval b (K t)‖ ≤ 2 * L * dist a b := by
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_close_lifts a b
    have hx' : HalfHolder.eval a (K t) = k t x := hx ▸ hEval t ht x
    have hy' : HalfHolder.eval b (K t) = k t y := hy ▸ hEval t ht y
    rw [hx', hy']
    calc
      _ ≤ L * ‖x - y‖ := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hDifferentiable t ht z) (fun z _ => hGradient t ht z)
        (convex_univ : Convex ℝ (univ : Set Vec3)) (mem_univ y) (mem_univ x)
      _ ≤ L * (2 * dist a b) := mul_le_mul_of_nonneg_left hxy hL
      _ = _ := by ring
  refine ⟨fun t ht => (HalfHolder.norm_le_iff (add_nonneg hC hL₀)).2 ⟨?_, ?_⟩, hLip⟩
  · intro a
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective a
    change ‖HalfHolder.eval (toUnitTorus x) (K t)‖ ≤ _
    rw [hEval t ht x]
    exact (hValue t ht x).trans (le_add_of_nonneg_right hL₀)
  · intro a b
    change ‖HalfHolder.eval a (K t) - HalfHolder.eval b (K t)‖ ≤ _
    have hd : dist a b ≤ Real.sqrt (dist a b) := by
      apply Real.le_sqrt_of_sq_le
      rw [pow_two]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (dist_inverseCapTorus_le_one a b) dist_nonneg
    exact (hLip t ht a b).trans (mul_le_mul (le_add_of_nonneg_left hC) hd dist_nonneg (add_nonneg hC hL₀))

/-- Label Lipschitz control of the strong coefficient transfers to the actual
mixed time-path operator through its almost-everywhere action. -/
theorem norm_endpointMixedCoefficient_sub_le_of_timeSlices {T L : ℝ} (hL : 0 ≤ L)
    (Kmix : MixedCoefficient(T)) (K : ℝ → K½)
    (hLip : ∀ t ∈ Icc 0 T, ∀ a b : A,
      ‖HalfHolder.eval a (K t) - HalfHolder.eval b (K t)‖ ≤ L * dist a b)
    (hMix : ∀ (a : A) (v : Paths(T)), (fun t => HalfHolder.eval a Kmix v t) =ᵐ[μt T]
      fun t => HalfHolder.eval a (K t) (v t)) (a b : A) :
    ‖HalfHolder.eval a Kmix - HalfHolder.eval b Kmix‖ ≤ L * dist a b := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL dist_nonneg)
  intro v
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hMix a v, hMix b v, ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T)),
    Lp.coeFn_sub (HalfHolder.eval a Kmix v) (HalfHolder.eval b Kmix v)] with t ha hb ht hsub
  change HalfHolder.eval a Kmix v t = _ at ha
  change HalfHolder.eval b Kmix v t = _ at hb
  rw [_root_.sub_apply, hsub, Pi.sub_apply, ha, hb, ← _root_.sub_apply]
  exact (HalfHolder.eval a (K t) - HalfHolder.eval b (K t)).le_of_opNorm_le
    (hLip t (Ioc_subset_Icc_self ht) a b) (v t)

set_option maxHeartbeats 5000000 in
/-- Uniform inverse caps for the actual physical time-slice and mixed
compressions. The constants are independent of the slab duration.

For every natural number `a` and every `C₀ ≥ 1` there is a constant `C ≥ 0` with the following
property. Let `0 < T ≤ 1` and `D ≥ 1`. Let `K`, `Ω` be curves of Hölder matrix fields on the torus,
continuous on `[0, T]`, and `Kmix`, `Ωmix` mixed coefficients that act on paths as multiplication
by `K`, `Ω` at every label. On `[0, T]` let `‖K t‖ ≤ CK`, `‖Ω t‖ ≤ CΩ`, let `K t`, `Ω t` be
Lipschitz in the label with constants `LK`, `LΩ`, and let `K t` be coercive with a constant
`μ > 0`. Let
`Kmix − J Ωmix` be coercive with a constant `μmix > 0` on the paths of mean zero, at every label.
Assume `4 + μ⁻¹ + μmix⁻¹ + CK + CΩ + LK + LΩ ≤ C₀ * D ^ a`.

Then there are: for each time, an invertible operator `eS t` on the divergence-free Hölder
fields with `eS t v = ℙ (K t v)` for `t` in `[0, T]`; an invertible operator `eM` on the range of
the mixed projection that is the compression of `Kmix − J Ωmix`; and bounds `As`, `Am` for their
inverses, such that `endpointPhysicalInverseBudget hT.le Kmix Ωmix As Am ≤ C * D ^ (291 * a)`.

This is the statement that the constant `A` of Theorem 4.2 of the paper is at most a fixed
power of the parent bound, with a constant that depends neither on the parent nor on `T`;
`Euler.Torus.Endpoint.PhysicalMeanEstimate` applies it with `a = 9`. The proof takes the two
inverses from `exists_endpointSpatialSolenoidalInverse` and
`exists_endpointMixedLerayInverse_uniform`, each bounded by a constant times the power `145` of
`C₀ * D ^ a`, and multiplies the bounds with `endpointRecoveryBudget_scalar_le_power`. -/
theorem exists_endpointPhysicalInverseCaps (a : ℕ) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {T D μ μmix CK CΩ LK LΩ : ℝ} (hT : 0 < T), T ≤ 1 → 1 ≤ D →
      ∀ (Kmix Ωmix : MixedCoefficient(T)) (K Ω : ℝ → K½),
      ContinuousOn K (Icc 0 T) → ContinuousOn Ω (Icc 0 T) →
      (∀ (b : A) (v : Paths(T)), (fun t => HalfHolder.eval b Kmix v t) =ᵐ[μt T]
        fun t => HalfHolder.eval b (K t) (v t)) →
      (∀ (b : A) (v : Paths(T)), (fun t => HalfHolder.eval b Ωmix v t) =ᵐ[μt T]
        fun t => HalfHolder.eval b (Ω t) (v t)) →
      0 ≤ CK → 0 ≤ CΩ → 0 ≤ LK → 0 ≤ LΩ →
      (∀ t ∈ Icc 0 T, ‖K t‖ ≤ CK) → (∀ t ∈ Icc 0 T, ‖Ω t‖ ≤ CΩ) →
      (∀ t ∈ Icc 0 T, ∀ b c : A,
        ‖HalfHolder.eval b (K t) - HalfHolder.eval c (K t)‖ ≤ LK * dist b c) →
      (∀ t ∈ Icc 0 T, ∀ b c : A,
        ‖HalfHolder.eval b (Ω t) - HalfHolder.eval c (Ω t)‖ ≤ LΩ * dist b c) →
      0 < μ → 0 < μmix →
      (∀ t ∈ Icc 0 T, ∀ b v, μ * ‖v‖ ^ 2 ≤ ⟪HalfHolder.eval b (K t) v, v⟫_ℝ) →
      (∀ b (v : Paths(T)), endpointIntegral T v = 0 → μmix * ‖v‖ ^ 2 ≤
        ⟪HalfHolder.eval b (endpointMixedPathCoefficient hT.le Kmix Ωmix) v, v⟫_ℝ) →
      4 + μ⁻¹ + μmix⁻¹ + CK + CΩ + LK + LΩ ≤ C₀ * D ^ a →
      ∃ (eS : ℝ → S ≃L[ℝ] S) (eM : W[T] ≃L[ℝ] W[T]) (As Am : ℝ),
        (∀ t ∈ Icc 0 T, ∀ v : S,
          eS t v = endpointStrongSpatialProjection ((K t).coefficientMul v.val)) ∧
        (∀ t ∈ Icc 0 T, ‖((eS t).symm : S →L[ℝ] S)‖ ≤ As) ∧
        (eM : W[T] →L[ℝ] W[T]) = freezingCompression P[T]
          (endpointMixedPathCoefficient hT.le Kmix Ωmix).coefficientMul
          (endpointStrongMixedLeray_idempotent hT) ∧
        ‖(eM.symm : W[T] →L[ℝ] W[T])‖ ≤ Am ∧
        endpointPhysicalInverseBudget hT.le Kmix Ωmix As Am ≤ C * D ^ (291 * a) := by
  classical
  -- the constants of the two inverses and of the mixed projection; none depends on `T`
  obtain ⟨Cs, hCs, hSpatial⟩ := exists_endpointSpatialSolenoidalInverse
  obtain ⟨Cm, hCm, hMixed⟩ := exists_endpointMixedLerayInverse_uniform
  obtain ⟨Pm, hPm, hpMixed⟩ := exists_norm_endpointStrongMixedLeray_le
  let Ps := ‖endpointStrongSpatialProjection‖
  have hPs : 0 ≤ Ps := endpointStrongSpatialProjection.opNorm_nonneg
  let C := (Cs * Ps * (2 + 6 * Cm * Pm)) * C₀ ^ 291
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (mul_nonneg hCs hPs) (add_nonneg zero_le_two
      (mul_nonneg (mul_nonneg (by norm_num) hCm) hPm))) (pow_nonneg (zero_le_one.trans hC₀) _)
  refine ⟨C, hC, ?_⟩
  intro T D μ μmix CK CΩ LK LΩ hT hT₁ hD Kmix Ωmix K Ω hK hΩ hKa hΩa hCK hCΩ hLK hLΩ
    hKBound hΩBound hKLip hΩLip hμ hμmix hKPos hBPos hInput
  let Q := C₀ * D ^ a
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hD)
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hμ₀ : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
  have hμmix₀ : 0 ≤ μmix⁻¹ := inv_nonneg.mpr hμmix.le
  have hKsup (t : ℝ) (ht : t ∈ Icc 0 T) : ‖(K t).val.1‖ ≤ CK := by
    apply (BoundedContinuousFunction.norm_le hCK).mpr
    exact ((HalfHolder.norm_le_iff hCK).mp (hKBound t ht)).1
  let As := Cs * Q ^ 145
  let Am := Cm * Q ^ 145
  have hAs₀ : 0 ≤ As := mul_nonneg hCs (pow_nonneg hQ₀ _)
  have hAm₀ : 0 ≤ Am := mul_nonneg hCm (pow_nonneg hQ₀ _)
  -- the fixed-time inverse at each time of `[0, T]`, bounded by `As`
  have hSpatialData (t : Icc (0 : ℝ) T) : ∃ e : S ≃L[ℝ] S,
      (∀ v : S, e v = endpointStrongSpatialProjection ((K t).coefficientMul v.val)) ∧
      ‖(e.symm : S →L[ℝ] S)‖ ≤ As := by
    obtain ⟨e, he, hBound⟩ := hSpatial (K t) hμ hLK (hKLip t t.property) (hKPos t t.property)
    refine ⟨e, he, hBound.trans ?_⟩
    have hScale : 4 + μ⁻¹ + ‖(K t).val.1‖ + LK ≤ Q := by
      change 4 + μ⁻¹ + ‖(K t).val.1‖ + LK ≤ C₀ * D ^ a
      linarith only [hKsup t t.property, hInput, hμmix₀, hCΩ, hLΩ]
    have hScale₀ : 0 ≤ 4 + μ⁻¹ + ‖(K t).val.1‖ + LK :=
      add_nonneg (add_nonneg (add_nonneg (by norm_num) hμ₀) (norm_nonneg _)) hLK
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hScale₀ hScale 145) hCs
  choose e hForward hSpatialCap using hSpatialData
  let eS (t : ℝ) := if ht : t ∈ Icc 0 T then e ⟨t, ht⟩ else ContinuousLinearEquiv.refl ℝ S
  have heS (t : ℝ) (ht : t ∈ Icc 0 T) (v : S) :
      eS t v = endpointStrongSpatialProjection ((K t).coefficientMul v.val) := by
    simpa only [eS, dite_eq_left ht] using hForward ⟨t, ht⟩ v
  have hAs (t : ℝ) (ht : t ∈ Icc 0 T) : ‖((eS t).symm : S →L[ℝ] S)‖ ≤ As := by
    simpa only [eS, dite_eq_left ht] using hSpatialCap ⟨t, ht⟩
  -- the path coefficient `K − JΩ`: its Lipschitz constant, its supremum, and its inverse,
  -- bounded by `Am`
  let B := endpointMixedPathCoefficient hT.le Kmix Ωmix
  let Lmix := LK + T * LΩ
  have hLmix : 0 ≤ Lmix := add_nonneg hLK (mul_nonneg hT.le hLΩ)
  have hBLip (b c : A) : ‖HalfHolder.eval b B - HalfHolder.eval c B‖ ≤ Lmix * dist b c :=
    norm_endpointMixedPathCoefficient_sub_le hT.le Kmix Ωmix
      (norm_endpointMixedCoefficient_sub_le_of_timeSlices hLK Kmix K hKLip hKa)
      (norm_endpointMixedCoefficient_sub_le_of_timeSlices hLΩ Ωmix Ω hΩLip hΩa) b c
  have hKmix := norm_endpointMixedCoefficient_le_of_timeSlices hCK Kmix K hK hKBound
    (Eventually.of_forall hKa)
  have hΩmix := norm_endpointMixedCoefficient_le_of_timeSlices hCΩ Ωmix Ω hΩ hΩBound
    (Eventually.of_forall hΩa)
  have hBsup : ‖B.val.1‖ ≤ CK + T * CΩ := norm_endpointMixedPathCoefficient_sup_le hT.le
    Kmix Ωmix hCK hCΩ ((HalfHolder.norm_le_iff hCK).mp hKmix).1 ((HalfHolder.norm_le_iff hCΩ).mp hΩmix).1
  obtain ⟨eM, heM, hInverse⟩ := hMixed hT B hμmix hLmix hBLip hBPos
  have hMixedScale : 4 + μmix⁻¹ + ‖B.val.1‖ + Lmix ≤ Q := by
    have hΩT := mul_le_of_le_one_left hCΩ hT₁
    have hLΩT := mul_le_of_le_one_left hLΩ hT₁
    dsimp only [Lmix, Q]
    linarith only [hBsup, hΩT, hLΩT, hμ₀, hInput]
  have hMixedScale₀ : 0 ≤ 4 + μmix⁻¹ + ‖B.val.1‖ + Lmix :=
    add_nonneg (add_nonneg (add_nonneg (by norm_num) hμmix₀) (norm_nonneg _)) hLmix
  have hAm : ‖(eM.symm : W[T] →L[ℝ] W[T])‖ ≤ Am :=
    hInverse.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hMixedScale₀ hMixedScale 145) hCm)
  refine ⟨eS, eM, As, Am, heS, hAs, heM, hAm, ?_⟩
  -- the constant of order zero: the cost of the coefficients is at most `6 Q`, and the
  -- product of the bounds is at most a constant times `Q ^ 291`
  have hKn := endpointClosedTimeNorm_le hT.le hKBound
  have hΩn := endpointClosedTimeNorm_le hT.le hΩBound
  have hKQ : endpointClosedTimeNorm T K ≤ Q := by
    change endpointClosedTimeNorm T K ≤ C₀ * D ^ a
    linarith only [hKn, hInput, hμ₀, hμmix₀, hCΩ, hLK, hLΩ]
  have hΩQ : endpointClosedTimeNorm T Ω ≤ Q := by
    change endpointClosedTimeNorm T Ω ≤ C₀ * D ^ a
    linarith only [hΩn, hInput, hμ₀, hμmix₀, hCK, hLK, hLΩ]
  let cost := 2 * endpointClosedTimeNorm T K + 4 * T * endpointClosedTimeNorm T Ω
  have hCost₀ : 0 ≤ cost := add_nonneg
    (mul_nonneg zero_le_two (endpointClosedTimeNorm_nonneg hT.le K))
    (mul_nonneg (mul_nonneg (by norm_num) hT.le) (endpointClosedTimeNorm_nonneg hT.le Ω))
  have hCost : cost ≤ 6 * Q := by
    have h := mul_le_of_le_one_left (endpointClosedTimeNorm_nonneg hT.le Ω) hT₁
    dsimp only [cost]
    linarith only [hKQ, hΩQ, h]
  have hCap := endpointPhysicalInverseBudget_le_of_timeSlices hT.le hAs₀ hAm₀ Kmix Ωmix K Ω hK hΩ
    (Eventually.of_forall hKa) (Eventually.of_forall hΩa)
  refine hCap.trans ((endpointRecoveryBudget_scalar_le_power hQ hCs hCm hPs hAm₀ hPs
    (P[T]).opNorm_nonneg hCost₀ (le_refl As) (le_refl Am) (le_refl Ps) (hpMixed T hT) hCost).trans_eq ?_)
  dsimp only [Q, C]
  rw [mul_pow, ← pow_mul, Nat.mul_comm a 291]
  simp only [mul_assoc]

/-- A fixed nonnegative prefactor can be absorbed into a fixed power at a
base parameter at least two: for every real `C` and every natural number `a` there is a natural
number `b` such that `C * D ^ a ≤ D ^ b` for all `D ≥ 2`. The statement holds for every real `C`.
`Euler.Torus.Endpoint.PhysicalMeanEstimate` uses it to write the bound of the inverse as a pure
power `D ^ p` of the parent bound, for `D ≥ 2`. The proof chooses `n` with
`max 1 C ≤ 2 ^ (n + 1)` and takes `b = n + 1 + a`. -/
theorem exists_endpointPower_absorb_prefactor (C : ℝ) (a : ℕ) :
    ∃ b : ℕ, ∀ D : ℝ, 2 ≤ D → C * D ^ a ≤ D ^ b := by
  obtain ⟨n, _, hn⟩ := exists_nat_pow_near (x := max 1 C) (y := (2 : ℝ))
    (le_max_left _ _) (by norm_num)
  refine ⟨n + 1 + a, fun D hD => ?_⟩
  have h₀ : 0 ≤ D := (by norm_num : (0 : ℝ) ≤ 2).trans hD
  have hC : C ≤ D ^ (n + 1) :=
    ((le_max_right 1 C).trans hn.le).trans (pow_le_pow_left₀ (by norm_num) hD _)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right hC (pow_nonneg h₀ _)

/-- The physical parent powers at orders zero and one fit a common ninth
power, including both coercivity costs: for `D ≥ 1`, `0 ≤ M ≤ D` and nonnegative `CK`, `CΩ`, `LK`,
`LΩ`, the sum of `4`, of `D²` (the inverse of the coercivity constant `D⁻²` of `K`), of
`2 D² (1 + M)²` (the inverse of the coercivity constant of `K − JΩ`), of the Hölder bounds
`CK D² + 2 LK D⁷` and `CΩ D³ + 2 LΩ D⁹` and of the Lipschitz bounds `2 LK D⁷` and `2 LΩ D⁹` is at
most `(13 + CK + CΩ + 4 LK + 4 LΩ) D⁹`. These are the quantities of a parent that enter
`exists_endpointPhysicalInverseCaps`, so that theorem applies to parents with `a = 9`;
`Euler.Torus.Endpoint.PhysicalMeanEstimate` uses the lemma in this way. The proof bounds each
term by a multiple of `D⁹`. -/
theorem endpointInverseCommonScale_le_power_nine {D M CK CΩ LK LΩ : ℝ}
    (hD : 1 ≤ D) (hM : 0 ≤ M) (hMD : M ≤ D)
    (hCK : 0 ≤ CK) (hCΩ : 0 ≤ CΩ) (hLK : 0 ≤ LK) (_hLΩ : 0 ≤ LΩ) :
    4 + ((D ^ 2)⁻¹)⁻¹ + (1 / (2 * D ^ 2 * (1 + M) ^ 2))⁻¹ +
        (CK * D ^ 2 + 2 * LK * D ^ 7) + (CΩ * D ^ 3 + 2 * LΩ * D ^ 9) +
        2 * LK * D ^ 7 + 2 * LΩ * D ^ 9 ≤
      (13 + CK + CΩ + 4 * LK + 4 * LΩ) * D ^ 9 := by
  have hSum : 1 + M ≤ 2 * D := by linarith only [hD, hMD]
  have hMix : 2 * D ^ 2 * (1 + M) ^ 2 ≤ 8 * D ^ 9 := by
    calc
      _ ≤ 2 * D ^ 2 * (2 * D) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith only [hM]) hSum 2) (mul_nonneg zero_le_two (sq_nonneg D))
      _ = 8 * D ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by decide)) (by norm_num)
  have hPow₂ : D ^ 2 ≤ D ^ 9 := pow_le_pow_right₀ hD (by decide)
  have hPow₃ : D ^ 3 ≤ D ^ 9 := pow_le_pow_right₀ hD (by decide)
  have hPow₇ : D ^ 7 ≤ D ^ 9 := pow_le_pow_right₀ hD (by decide)
  have h4 : (4 : ℝ) ≤ 4 * D ^ 9 := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hD)
  have hK := mul_le_mul_of_nonneg_left hPow₂ hCK
  have hΩ := mul_le_mul_of_nonneg_left hPow₃ hCΩ
  have hL := mul_le_mul_of_nonneg_left hPow₇ hLK
  simp only [one_div, inv_inv]
  nlinarith only [hMix, hPow₂, h4, hK, hΩ, hL]

end

end TorusEuler
