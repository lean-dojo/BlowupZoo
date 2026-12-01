/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/FreezingConcreteSolvability.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.FreezingConcreteMultipliers
public import Euler.Torus.Endpoint.FreezingSolvability

/-!
# Lemma A.2 for a projection given by a symbol: the inverse with the power 145

The map `v ↦ R (B v)` is invertible on the Hölder fields on the torus fixed by `R`, when `R` is a
projection, symmetric in `L²`, with a symbol of orthogonal projections, homogeneous of degree zero,
and `B` a Lipschitz, coercive field of operators with constants `L`, `μ`. By
`TorusEuler.exists_uniform_concrete_freezingCompressionEquiv` the inverse has norm at most
`C (4 + μ⁻¹ + sup ‖B‖ + L)^145`. `C` depends only on a bound for five derivatives of the symbol, and
`Euler.Torus.Endpoint.ConcreteInverses` applies this to the two Leray projections.

## Motivation

Lemma A.2 of the paper (Appendix A) asserts the bound (A.5),
`‖v‖ ≤ C (2 + μ⁻¹ + ‖B‖_{C¹})^p ‖R (B v)‖`, for fields `v = R v` in `C^{0,1/2}`, and that
`v ↦ R (B v)` is an isomorphism of the projected space. Which power `p` does the proof give? And
is the constant the same for the two value spaces `ℝ³` and `L²(I; ℝ³)`, and for every length of
the time interval? This module joins the concrete frozen Fourier multipliers to the freezing
argument: they supply the uniform estimates for the projected half-Hölder inverse. The answer
is `p = 145`, with one constant for all Hilbert spaces, once five derivatives of the symbol of
the projection are bounded on an annulus. Lemma A.2 gives Theorem A.1 and through it Theorem 4.2.

## The idea

Let `Q = 4 + μ⁻¹ + sup ‖B‖ + L`, where `L` is a Lipschitz constant of the coefficient `B` in the
label. The coefficient is deformed to the identity, `B_s = (1 - s) + s B`, which keeps the
coercivity constant `min(1, μ)`. For each `s` and each label `a` the operator `B_s(a)` is frozen,
and the frozen multipliers `A₀(D)⁻¹` and `A₀(D)⁻¹ R` have norm at most `C₀ Q¹¹`. Near `a` the
difference `B_s(a) - B_s` is small in the Hölder norm on a ball of radius `ρ`; the choice
`ρ = (1 + 16 C₀ Q¹¹ L)⁻²` makes this term at most half of `‖v‖`, so it is absorbed. Away from `a`
the kernel is smooth, which costs a factor of size `Q¹¹ / ρ`. The freezing argument then gives
`‖v‖ ≤ 4 (C₀ Q¹¹ + K (4 K)³ / min(1, μ)) ‖R (B_s v)‖`, where `K` collects the lower-order terms
and is at most a constant times `Q³⁶`. Since `36 + 3 · 36 + 1 = 145`, the bound is a constant
times `Q¹⁴⁵`. It is uniform in `s`, and the continuation from `s = 0`, where the operator is the
identity, to `s = 1` gives the inverse.

## Main results

* **lemma** `TorusEuler.exists_uniform_concrete_freezingCompressionEquiv`: for every `J ≥ 1`
  there is `C ≥ 0` with the following property. Let `H` be a real Hilbert space with a
  complexification; let `P` be a symbol of orthogonal projections of `H` that is smooth away
  from zero and homogeneous of degree zero, with `‖P 0‖ ≤ 1` and derivatives of order `i ≤ 5`
  bounded by `Jⁱ` on `1/2 ≤ ‖ξ‖ ≤ 2`; and let `R` be an idempotent bounded operator on the
  half-Hölder fields on the torus with values in `H` that acts on Fourier coefficients by `P`
  and is symmetric for the `L²` pairing with the fields it fixes. Then for every half-Hölder
  field `B` of operators on `H` that is Lipschitz with constant `L ≥ 0` and coercive with
  constant `μ > 0`, on the range of every `P ξ` and on the values of the fields fixed by `R`,
  the map `v ↦ R (B v)` is a continuous linear equivalence of the fields fixed by `R`, and its
  inverse has norm at most `C (4 + μ⁻¹ + sup ‖B‖ + L)^145`.
* **lemma** `TorusEuler.exists_concrete_freezingCompressionEquiv`: the same statement for one
  Hilbert space and one projection, with a constant that may depend on them.

## Relations

The bounds and the identity for the frozen multipliers are
`TorusEuler.exists_uniform_freezingHalfHolderMultipliers_bounds` and
`TorusEuler.freezingHalfHolderMultipliers_identity`
(`Euler.Torus.Endpoint.FreezingConcreteMultipliers`). The freezing argument is
`TorusEuler.exists_freezingCompressionEquiv` (`Euler.Torus.Endpoint.FreezingSolvability`), and
the lower-order constant is `TorusEuler.freezingLowerOrder`
(`Euler.Torus.Endpoint.FreezingLocalization`). `exists_concrete_freezingCompressionEquiv` is a
corollary of the uniform statement. `Euler.Torus.Endpoint.ConcreteInverses` applies the first to
the path-valued Leray projection, uniformly in the length of the time interval, and the second
to the Leray projection of fields with values in `ℝ³`.

## What stays open

The hypotheses on the projection are discharged for the two Leray projections in
`Euler.Torus.Endpoint.AngularLeraySymbol`, `Euler.Torus.Endpoint.FreezingConcreteMultipliers`
and `Euler.Torus.Endpoint.ConcreteProjection`. The Lipschitz bound and the coercivity of the
coefficient are hypotheses. The constant `C` is not computed. The power `145` is the one this
argument produces; no attempt is made to lower it. The coefficient is measured by its supremum
and a Lipschitz constant, where the paper uses the `C¹` norm.
-/

@[expose] public section

open ContinuousLinearMap Set UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace TorusEuler

universe u v

private theorem freezingRadius_bounds {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) :
    let R := 1 + 16 * C * L
    let r := (R⁻¹) ^ 2
    1 ≤ R ∧ 0 < r ∧ r ≤ 1 ∧ 8 * C * L * Real.sqrt r ≤ 1 / 2 := by
  intro R r
  have hR : 1 ≤ R := by
    dsimp [R]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hC) hL]
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hRinv : 0 < R⁻¹ := inv_pos.mpr hRpos
  have hr : r ≤ 1 := by
    dsimp [r]
    simpa only [one_pow] using pow_le_pow_left₀ hRinv.le ((inv_le_one₀ hRpos).mpr hR) 2
  refine ⟨hR, pow_pos hRinv _, hr, ?_⟩
  rw [show Real.sqrt r = R⁻¹ from Real.sqrt_sq hRinv.le, ← div_eq_mul_inv]
  apply (div_le_iff₀ hRpos).mpr
  dsimp [R]
  linarith

private theorem freezingLowerOrder_polynomial {C K L M Q : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hQ : 1 ≤ Q) (hLQ : L ≤ Q) (hMQ : 1 + M ≤ Q) :
    let R := 1 + 16 * (C * Q ^ 11) * L
    let r := (R⁻¹) ^ 2
    let D := K * Q ^ 11 / r
    let J := 1 + 2 * K * (1 + 16 * C) ^ 2 + 4 * (1 + 16 * C)
    freezingLowerOrder r (2 * D * (1 + M)) ≤ J * Q ^ 36 := by
  intro R r D J
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hR : 1 ≤ R := (freezingRadius_bounds (mul_nonneg hC (pow_nonneg hQ₀ _)) hL).1
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hr : r ≤ 1 := (freezingRadius_bounds (mul_nonneg hC (pow_nonneg hQ₀ _)) hL).2.2.1
  have hRinv : 0 < R⁻¹ := inv_pos.mpr hRpos
  have hsqrt : Real.sqrt (r / 4) = R⁻¹ / 2 := by
    rw [show r / 4 = (R⁻¹ / 2) ^ 2 by dsimp [r]; ring]
    exact Real.sqrt_sq (by positivity)
  have hsqrt₁ : Real.sqrt (r / 4) ≤ 1 := by
    rw [hsqrt]
    linarith [(inv_le_one₀ hRpos).mpr hR]
  have hRbd : R ≤ (1 + 16 * C) * Q ^ 12 := calc
    R ≤ Q ^ 12 + 16 * (C * Q ^ 11) * Q := by
      dsimp [R]
      gcongr
      exact one_le_pow₀ hQ
    _ = _ := by ring
  have hDbd : D ≤ K * (1 + 16 * C) ^ 2 * Q ^ 35 := calc
    D = K * Q ^ 11 * R ^ 2 := by
      dsimp [D, r]
      rw [div_eq_mul_inv, ← inv_pow, inv_inv]
    _ ≤ K * Q ^ 11 * ((1 + 16 * C) * Q ^ 12) ^ 2 := by gcongr
    _ = _ := by ring
  have hfar : 2 * D * (1 + M) * Real.sqrt (r / 4) ≤
      (2 * K * (1 + 16 * C) ^ 2) * Q ^ 36 := calc
    _ ≤ 2 * (K * (1 + 16 * C) ^ 2 * Q ^ 35) * Q * 1 := by
      have hD₀ : 0 ≤ D := by dsimp [D, r]; positivity
      gcongr
    _ = _ := by ring
  have hdistant : 2 / Real.sqrt (r / 4) ≤ (4 * (1 + 16 * C)) * Q ^ 36 := calc
    _ = 4 * R := by
      rw [hsqrt]
      field_simp
      ring
    _ ≤ 4 * ((1 + 16 * C) * Q ^ 12) := mul_le_mul_of_nonneg_left hRbd (by norm_num)
    _ = (4 * (1 + 16 * C)) * Q ^ 12 := by ring
    _ ≤ _ := by
      gcongr
      norm_num
  have hJ₁ : 1 ≤ J := by
    dsimp [J]
    have hA : 0 ≤ 2 * K * (1 + 16 * C) ^ 2 := by positivity
    have hB : 0 ≤ 4 * (1 + 16 * C) := by positivity
    linarith
  have hJA : 2 * K * (1 + 16 * C) ^ 2 ≤ J := by
    dsimp [J]
    have hB : 0 ≤ 4 * (1 + 16 * C) := by positivity
    linarith
  have hJB : 4 * (1 + 16 * C) ≤ J := by
    dsimp [J]
    have hA : 0 ≤ 2 * K * (1 + 16 * C) ^ 2 := by positivity
    linarith
  unfold freezingLowerOrder
  apply max_le
  · calc
      1 ≤ 1 * Q ^ 36 := by simpa only [one_mul] using one_le_pow₀ hQ
      _ ≤ _ := mul_le_mul_of_nonneg_right hJ₁ (pow_nonneg hQ₀ _)
  · exact max_le
      (hfar.trans (mul_le_mul_of_nonneg_right hJA (pow_nonneg hQ₀ _)))
      (hdistant.trans (mul_le_mul_of_nonneg_right hJB (pow_nonneg hQ₀ _)))

private theorem freezingInverse_polynomial {C J J₀ νinv Q : ℝ}
    (hC : 0 ≤ C) (hJ : 0 ≤ J) (hJ₀ : 0 ≤ J₀) (hνinv : 0 ≤ νinv)
    (hQ : 1 ≤ Q) (hJQ : J ≤ J₀ * Q ^ 36) (hνQ : νinv ≤ Q) :
    4 * (C * Q ^ 11 + J * (4 * J) ^ 3 * νinv) ≤
      4 * (C + 64 * J₀ ^ 4) * Q ^ 145 := by
  calc
    _ ≤ 4 * (C * Q ^ 145 + (J₀ * Q ^ 36) * (4 * (J₀ * Q ^ 36)) ^ 3 * Q) := by
      gcongr
      norm_num
    _ = _ := by ring

section Torus

variable {H Hc : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Hc] [NormedSpace ℂ Hc] [CompleteSpace Hc]

local notation "Labels" => UnitAddTorus (Fin 3)
local notation "W" => HalfHolder Labels H
local notation "M" => HalfHolder Labels (H →L[ℝ] H)
local notation "Punctured" => ({0}ᶜ : Set Vec3)

omit [CompleteSpace H] in
private theorem freezingCoefficientLine_range_coercive (B : M) {s μ : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (a : Labels) (v : H)
    (hB : μ * ‖v‖ ^ 2 ≤ ⟪HalfHolder.eval a B v, v⟫_ℝ) :
    min 1 μ * ‖v‖ ^ 2 ≤ ⟪HalfHolder.eval a (freezingCoefficientLine B s) v, v⟫_ℝ := by
  calc
    _ = (1 - s) * (min 1 μ * ‖v‖ ^ 2) + s * (min 1 μ * ‖v‖ ^ 2) := by ring
    _ ≤ (1 - s) * ‖v‖ ^ 2 + s * ⟪HalfHolder.eval a B v, v⟫_ℝ :=
      add_le_add (mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 μ) (sq_nonneg ‖v‖))
        (sub_nonneg.mpr hs.2))
        (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (min_le_right 1 μ) (sq_nonneg ‖v‖)).trans hB) hs.1)
    _ = _ := by
      simp only [freezingCoefficientLine_eval, _root_.add_apply, _root_.smul_apply,
        one_apply_eq_self, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

set_option maxHeartbeats 1000000 in
/-- A single polynomial inverse prefactor works for every Hilbert target with
the same annular projection jet bound. For every `J ≥ 1` there is a constant `C ≥ 0` such that
the following holds for every real Hilbert space `H` with a complexification. Let `P` be a
symbol of orthogonal projections of `H`, smooth away from zero, homogeneous of degree zero, with
`‖P 0‖ ≤ 1` and derivatives of order `i ≤ 5` bounded by `J ^ i` on the annulus `1/2 ≤ ‖ξ‖ ≤ 2`.
Let `Pstrong` be an idempotent bounded operator on the half-Hölder fields on the torus with
values in `H` whose action on complexified Fourier coefficients is `P` at the frequency, and
which is symmetric for the `L²` pairing with the fields it fixes. Let `B` be a half-Hölder field
of operators on `H` with `‖B(a) - B(b)‖ ≤ L dist(a, b)`, `L ≥ 0`, and with
`μ ‖v‖² ≤ ⟪B(a) v, v⟫`, `μ > 0`, for `v` in the range of any `P ξ` and for the values `v` of any
field fixed by `Pstrong`. Then the compression `v ↦ Pstrong (B v)` is a continuous linear
equivalence of the fields fixed by `Pstrong`, and its inverse has norm at most
`C (4 + μ⁻¹ + sup ‖B‖ + L) ^ 145`. This is Lemma A.2 with the bound (A.5) for a general
projection; `Euler.Torus.Endpoint.ConcreteInverses` applies it to the path-valued Leray
projection for all lengths of the time interval at once. The proof builds the frozen multipliers
of `Euler.Torus.Endpoint.FreezingConcreteMultipliers` for the deformed coefficient
`(1 - s) + s B` frozen at each label, chooses the radius of localization, and applies
`exists_freezingCompressionEquiv`; the three steps contribute the powers `11`, `36` and the
fourth power of the lower-order constant. -/
theorem exists_uniform_concrete_freezingCompressionEquiv {J : ℝ} (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {H : Type u} {Hc : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [NormedAddCommGroup Hc] [NormedSpace ℂ Hc] [CompleteSpace Hc]
        (X : EndpointComplexification H Hc)
        (P : Vec3 → H →L[ℝ] H) (_hP : ContDiffOn ℝ ∞ P Punctured)
        (_hhom : ∀ c : ℝ, 0 < c → ∀ ξ : Vec3, ξ ≠ 0 → P (c • ξ) = P ξ)
        (_hProj : ∀ ξ, (P ξ : H →ₗ[ℝ] H).IsSymmetricProjection) (_hP₀ : ‖P 0‖ ≤ 1)
        (_hjets : ∀ i : ℕ, i ≤ 5 → ∀ ξ : Vec3, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 →
          ‖iteratedFDeriv ℝ i P ξ‖ ≤ J ^ i)
        (Pstrong : HalfHolder Labels H →L[ℝ] HalfHolder Labels H) (hPstrong : ∀ v, Pstrong (Pstrong v) = Pstrong v)
        (_hFourier : ∀ (w : HalfHolder Labels H) k, complexifiedHalfHolderFourierCoeff X (Pstrong w) k =
          X.extendOperator (P (latticeVector k)) (complexifiedHalfHolderFourierCoeff X w k))
        (_hpair : ∀ w (v : freezingFixedSpace Pstrong),
          ⟪freezingHaarEmbedding (Pstrong w), freezingHaarEmbedding v.val⟫_ℝ =
            ⟪freezingHaarEmbedding w, freezingHaarEmbedding v.val⟫_ℝ)
        (B : HalfHolder Labels (H →L[ℝ] H)) {μ L : ℝ}, 0 < μ → 0 ≤ L →
      (∀ a b, ‖HalfHolder.eval a B - HalfHolder.eval b B‖ ≤ L * dist a b) →
      (∀ a ξ v, P ξ v = v → μ * ‖v‖ ^ 2 ≤ ⟪HalfHolder.eval a B v, v⟫_ℝ) →
      (∀ (v : freezingFixedSpace Pstrong) a, μ * ‖HalfHolder.eval a v.val‖ ^ 2 ≤
        ⟪HalfHolder.eval a B (HalfHolder.eval a v.val), HalfHolder.eval a v.val⟫_ℝ) →
      ∃ e : freezingFixedSpace Pstrong ≃L[ℝ] freezingFixedSpace Pstrong,
        (e : freezingFixedSpace Pstrong →L[ℝ] freezingFixedSpace Pstrong) =
          freezingCompression Pstrong B.coefficientMul hPstrong ∧
        ‖(e.symm : freezingFixedSpace Pstrong →L[ℝ] freezingFixedSpace Pstrong)‖ ≤
          C * (4 + μ⁻¹ + ‖B.val.1‖ + L) ^ 145 := by
  -- the constants of the frozen multipliers for the jet bound `J`, before any Hilbert space
  obtain ⟨C₀, K₀, hC₀, hK₀, hEstimateAll⟩ :=
    exists_uniform_freezingHalfHolderMultipliers_bounds.{u, v} hJ
  let J₀ := 1 + 2 * K₀ * (1 + 16 * C₀) ^ 2 + 4 * (1 + 16 * C₀)
  have hJ₀ : 0 ≤ J₀ := by dsimp [J₀]; positivity
  refine ⟨4 * (C₀ + 64 * J₀ ^ 4), by positivity, ?_⟩
  intro H Hc _ _ _ _ _ _ X P hP hhom hProj hP₀ hjets Pstrong hPstrong hFourier hpair
    B μ L hμ hL hBlip hB hcoercive
  have hEstimate := hEstimateAll X P hP hProj hP₀ hjets
  -- the coercivity constant `ν` along the deformation and the size `Q` of the coefficient
  let ν := min 1 μ
  have hν : 0 < ν := lt_min zero_lt_one hμ
  have hνinv : ν⁻¹ ≤ 1 + μ⁻¹ := by
    rcases le_total μ 1 with h | h
    · rw [show ν = μ from min_eq_right h]
      linarith
    · rw [show ν = 1 from min_eq_left h, inv_one]
      linarith [inv_nonneg.mpr hμ.le]
  let Q := 4 + μ⁻¹ + ‖B.val.1‖ + L
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith [inv_nonneg.mpr hμ.le, norm_nonneg B.val.1]
  have hLQ : L ≤ Q := by dsimp [Q]; linarith [inv_nonneg.mpr hμ.le, norm_nonneg B.val.1]
  have hBQ : 1 + ‖B.val.1‖ ≤ Q := by dsimp [Q]; linarith [inv_nonneg.mpr hμ.le]
  have hνQ : ν⁻¹ ≤ Q := by dsimp [Q]; linarith [norm_nonneg B.val.1]
  -- the bound `C` of the frozen multipliers, the radius `r` of localization that makes the near
  -- term at most one half, and the constant `D` of the far term
  let C := C₀ * Q ^ 11
  have hC : 0 ≤ C := mul_nonneg hC₀ (pow_nonneg (zero_le_one.trans hQ) _)
  let R := 1 + 16 * C * L
  let r := (R⁻¹) ^ 2
  let D := K₀ * Q ^ 11 / r
  obtain ⟨-, hr, hr₁, hsmall⟩ := freezingRadius_bounds hC hL
  have hD : 0 ≤ D := div_nonneg (mul_nonneg hK₀ (pow_nonneg (zero_le_one.trans hQ) _)) hr.le
  -- the deformed coefficient frozen at a label: coercive on the ranges of the symbol, of size
  -- at most `Q`, so that every frozen symbol is invertible
  let Bf (s : ℝ) (a : Labels) := HalfHolder.eval a (freezingCoefficientLine B s)
  have hLine (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (a : Labels) (ξ : Vec3) (v : H)
      (hv : P ξ v = v) : ν * ‖v‖ ^ 2 ≤ ⟪Bf s a v, v⟫_ℝ :=
    freezingCoefficientLine_range_coercive B hs a v (hB a ξ v hv)
  have hMQ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (a : Labels) :
      2 + ν⁻¹ + ‖Bf s a‖ ≤ Q := by
    have hb := ((freezingCoefficientLine B s).val.1.norm_coe_le_norm a).trans
      (freezingCoefficientLine_sup_le B hs)
    change ‖Bf s a‖ ≤ 1 + ‖B.val.1‖ at hb
    dsimp [Q]
    linarith
  have hUnit (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (a : Labels) :
      ∀ ξ ∈ Punctured, IsUnit (frozenSymbol (P ξ) (Bf s a)) :=
    fun ξ _ => frozenSymbol_isUnit (hProj ξ) hν (hLine s hs a ξ)
  -- the two frozen multipliers at the parameter `s` and the label `a`, with norm at most `C`
  let F (s : ℝ) (a : Labels) : HalfHolder Labels H →L[ℝ] HalfHolder Labels H :=
    if hs : s ∈ Icc (0 : ℝ) 1 then freezingInverseHalfHolderMultiplier X hP (hUnit s hs a) else 0
  let G (s : ℝ) (a : Labels) : HalfHolder Labels H →L[ℝ] HalfHolder Labels H :=
    if hs : s ∈ Icc (0 : ℝ) 1 then freezingProjectedInverseHalfHolderMultiplier X hP (hUnit s hs a)
      else 0
  have hQpow (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (a : Labels) :
      (2 + ν⁻¹ + ‖Bf s a‖) ^ 11 ≤ Q ^ 11 :=
    pow_le_pow_left₀ (by positivity) (hMQ s hs a) _
  have hF (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (a : Labels) : ‖F s a‖ ≤ C := by
    dsimp only [F]
    rw [dite_eq_left hs]
    exact (hEstimate (Bf s a) hν (hLine s hs a)).1.trans
      (mul_le_mul_of_nonneg_left (hQpow s hs a) hC₀)
  have hG (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (a : Labels) : ‖G s a‖ ≤ C := by
    dsimp only [G]
    rw [dite_eq_left hs]
    exact (hEstimate (Bf s a) hν (hLine s hs a)).2.1.trans
      (mul_le_mul_of_nonneg_left (hQpow s hs a) hC₀)
  -- the frozen identity (A.7) for the deformed coefficient, from the Fourier law of `Pstrong`
  have hfreeze (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (v : freezingFixedSpace Pstrong) (a : Labels)
      (w : HalfHolder Labels H) (hw : ∀ x, HalfHolder.eval x w =
        (HalfHolder.eval a (freezingCoefficientLine B s) - HalfHolder.eval x
          (freezingCoefficientLine B s)) (HalfHolder.eval x v.val)) :
      v.val = F s a (Pstrong ((freezingCoefficientLine B s).coefficientMul v.val)) + G s a w := by
    let u := (freezingCoefficientLine B s).coefficientMul v.val
    have hwEq : w = HalfHolder.map (Bf s a) v.val - u := by
      apply HalfHolder.ext
      intro x
      rw [hw x, map_sub, HalfHolder.eval_coefficientMul]
      simp only [_root_.sub_apply]
      rfl
    have hvFix := (mem_freezingFixedSpace Pstrong _).mp v.property
    dsimp only [F, G]
    rw [dite_eq_left hs, dite_eq_left hs]
    refine freezingHalfHolderMultipliers_identity X hP (hUnit s hs a) hhom hProj hν
      (hLine s hs a) v.val (Pstrong u) w u ?_ (hFourier u) ?_
    · intro k
      rw [← hFourier, hvFix]
    · intro k
      rw [hwEq, complexifiedHalfHolderFourierCoeff_sub, complexifiedHalfHolderFourierCoeff_map]
  -- the estimate for a source that vanishes near the frozen label
  have hoff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (a : Labels) (w : HalfHolder Labels H)
      (hw : ∀ x, dist x a ≤ r → HalfHolder.eval x w = 0)
      (b : Labels) (hb : dist a b ≤ r / 4) :
      ‖HalfHolder.eval a (G s a w) - HalfHolder.eval b (G s a w)‖ ≤
        D * ‖w.val.1‖ * dist a b := by
    dsimp only [G]
    rw [dite_eq_left hs]
    obtain h := (hEstimate (Bf s a) hν (hLine s hs a)).2.2 w hr hw
      (by simpa only [dist_comm] using hb : dist b a ≤ r / 4)
    refine h.trans ?_
    rw [dist_comm b a]
    dsimp only [D]
    gcongr
    exact hMQ s hs a
  -- the freezing argument gives the inverse; its bound is then written as a power of `Q`
  obtain ⟨e, he, hbound⟩ :=
    exists_freezingCompressionEquiv Pstrong hPstrong B F G hr hr₁ hC hD hL hμ
      hBlip hsmall hpair hcoercive hF hG hfreeze hoff
  let K := freezingLowerOrder r (2 * D * (1 + ‖B.val.1‖))
  have hK : 0 ≤ K := zero_le_one.trans (one_le_freezingLowerOrder _ _)
  have hKbd : K ≤ J₀ * Q ^ 36 :=
    freezingLowerOrder_polynomial hC₀ hK₀ hL (norm_nonneg B.val.1) hQ hLQ hBQ
  exact ⟨e, he, hbound.trans (freezingInverse_polynomial hC₀ hK hJ₀ (inv_nonneg.mpr hν.le) hQ hKbd hνQ)⟩

/-- The polynomial inverse bound for a fixed Hilbert target and projection. Under the hypotheses
of `exists_uniform_concrete_freezingCompressionEquiv` on the symbol `P` and on the operator
`Pstrong`, for one real Hilbert space with a complexification, there is a constant `C ≥ 0` such
that for every half-Hölder field `B` of operators that is Lipschitz with constant `L ≥ 0` and
coercive with constant `μ > 0`, on the ranges of the `P ξ` and on the values of the fields fixed
by `Pstrong`, the compression `v ↦ Pstrong (B v)` is a continuous linear equivalence of the
fields fixed by `Pstrong` whose inverse has norm at most `C (4 + μ⁻¹ + sup ‖B‖ + L) ^ 145`.
`Euler.Torus.Endpoint.ConcreteInverses` applies it to the Leray projection of fields with values
in `ℝ³`. It is the uniform statement for one space. -/
theorem exists_concrete_freezingCompressionEquiv (X : EndpointComplexification H Hc)
    (P : Vec3 → H →L[ℝ] H) (hP : ContDiffOn ℝ ∞ P Punctured)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : Vec3, ξ ≠ 0 → P (c • ξ) = P ξ)
    (hProj : ∀ ξ, (P ξ : H →ₗ[ℝ] H).IsSymmetricProjection) (hP₀ : ‖P 0‖ ≤ 1)
    {J : ℝ} (hJ : 1 ≤ J)
    (hjets : ∀ i : ℕ, i ≤ 5 → ∀ ξ : Vec3, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 →
      ‖iteratedFDeriv ℝ i P ξ‖ ≤ J ^ i)
    (Pstrong : W →L[ℝ] W) (hPstrong : ∀ v, Pstrong (Pstrong v) = Pstrong v)
    (hFourier : ∀ (w : W) k, complexifiedHalfHolderFourierCoeff X (Pstrong w) k =
      X.extendOperator (P (latticeVector k)) (complexifiedHalfHolderFourierCoeff X w k))
    (hpair : ∀ w (v : freezingFixedSpace Pstrong),
      ⟪freezingHaarEmbedding (Pstrong w), freezingHaarEmbedding v.val⟫_ℝ =
        ⟪freezingHaarEmbedding w, freezingHaarEmbedding v.val⟫_ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : M) {μ L : ℝ}, 0 < μ → 0 ≤ L →
      (∀ a b, ‖HalfHolder.eval a B - HalfHolder.eval b B‖ ≤ L * dist a b) →
      (∀ a ξ v, P ξ v = v → μ * ‖v‖ ^ 2 ≤ ⟪HalfHolder.eval a B v, v⟫_ℝ) →
      (∀ (v : freezingFixedSpace Pstrong) a, μ * ‖HalfHolder.eval a v.val‖ ^ 2 ≤
        ⟪HalfHolder.eval a B (HalfHolder.eval a v.val), HalfHolder.eval a v.val⟫_ℝ) →
      ∃ e : freezingFixedSpace Pstrong ≃L[ℝ] freezingFixedSpace Pstrong,
        (e : freezingFixedSpace Pstrong →L[ℝ] freezingFixedSpace Pstrong) =
          freezingCompression Pstrong B.coefficientMul hPstrong ∧
        ‖(e.symm : freezingFixedSpace Pstrong →L[ℝ] freezingFixedSpace Pstrong)‖ ≤
          C * (4 + μ⁻¹ + ‖B.val.1‖ + L) ^ 145 := by
  obtain ⟨C, hC, hSolve⟩ := exists_uniform_concrete_freezingCompressionEquiv hJ
  exact ⟨C, hC, hSolve X P hP hhom hProj hP₀ hjets Pstrong hPstrong hFourier hpair⟩

end Torus

end TorusEuler
