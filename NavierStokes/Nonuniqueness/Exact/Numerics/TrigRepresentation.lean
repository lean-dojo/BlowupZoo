/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Numerics.Measure
public import NavierStokes.Nonuniqueness.Profile.CompactifiedTrigFrame
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassRule
public import PDE.Fluid.NavierStokes.Stationary.Linearization
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import PDE.Analysis.SpecialFunctions.Trigonometric.QuotientWeightParity

/-!
# Section 7.1: the trigonometric representation of the residuals

## Motivation

Section 7.1 of arXiv:2509.25116v3 (pp. 65-66) says that every term of the residuals is a finite
trigonometric sum in `(β, θ)`, that the divisions by `sin β` and `cos β` of the change of
variables `r = tan β` leave no division, and that the largest frequency of the residual stays
below `2M + 10`. What are these statements exactly, and where are they proved?

## The idea

A finite sum of the four families `sin (pβ) sin (qθ)`, `sin (pβ) cos (qθ)`, `cos (pβ) sin (qθ)`,
`cos (pβ) cos (qθ)` is a `PDE.Analysis.TrigPoly2` table, and tables are closed under sums,
products and derivatives. The quotient `sin (nβ) / sin β` is the Chebyshev polynomial
`U_{n-1} (cos β)`, a cosine sum with the weights `1, 2, 2, …` on every second frequency, and
`cos ((2m+1) β) / cos β` is the same sum with alternating signs. Each identity is proved in the
form `quotient · divisor = numerator`, which holds at every angle; the printed quotient follows
where the divisor is not zero. The quotient `cos (2mβ) / cos β` has no such form, because its
numerator is `(-1)^m` at `β = π/2`. A product of two tables adds the frequencies, and the
operators of the residual add at most four, so the weighted residual of a field with largest
frequency `M` has frequencies at most `2M + 4`.

## Main results

* `eval_eq_fourFamilies` (all tables): the value of a `TrigPoly2` table is the four-family sum
  printed on p. 65.
* `sin_div_sin_eq_chebyshevU` (all `n`, all `β` with `sin β ≠ 0`):
  `sin ((n+1) β) / sin β = U_n (cos β)`.
* `oddCosineSeries_mul_sin`, `evenCosineSeries_mul_sin` (all `m`, all `β`): the two cases of the
  cosine series of p. 66 in multiplied form; `sin_odd_div_sin`, `sin_even_div_sin` are the printed
  quotients.
* `alternatingCosineSeries_mul_cos` (all `m`, all `β`) and `cos_odd_div_cos`: the quotient
  `cos ((2m+1) β) / cos β` of p. 66.
* `not_exists_mul_cos_eq_cos_even` (all `m`) and `tendsto_abs_cos_even_div_cos`: there is no
  quotient of `cos (2mβ)` by `cos β`, and the ratio is unbounded near `π/2`.
* `weighted_residual_frequency` (all supported velocity tables and all pressure tables):
  the weighted residual of tables of degree `(Mβ, Mθ)` is a table of degree
  `(2Mβ + 9, 2Mθ + 9)`, which is "smaller than `2M + 10`" in each variable.
* `frequency_ceilings` (all `M`, `L`) and `frequency_ceilings_november` (one example): how the
  ceilings `4M + 10` and `4L + 10` of the code sit between the proved ceiling and the printed one.
* `linearizedResidualTable`, `weighted_linearized_residual_frequency` (all supported tables of a
  base field and of a second field, all pressure tables): the weighted operator side of the
  linearized equation is a table of degree `(Kβ + Mβ + 3, Kθ + Mθ + 1)`, and `Mβ + 4` in `β` if
  that is larger. `frequency_ceilings_linearized` (all mode counts) and
  `frequency_ceilings_linearized_november` (one example): the code's ceilings `(2010, 1010)`,
  `(1210, 610)` and `(610, 310)` are at least these degrees.
* `weighted_field_frame` (all tables): `w` times a frame component of the field is `tan β`
  times its table. `weighted_field_frame_of_cos_mul`, `eigenResidualTable`,
  `weighted_eigen_residual_frequency` (all supported tables whose second field is `cos β` times
  tables `W`, all real `c`): the weighted residual of the eigenvalue equation, with the term
  `c v`, is a table; the term adds the degree of `W` plus one in `β`.
  `weighted_eigen_residual_frequency_of_coeff` (all supported tables of even sines in `β`): the
  quotient by `cos β` exists and the degrees are those of the operator side.
  `weighted_field_frame_decaying` (every decaying finite-rank field of level 8): the link of
  `weighted_field_frame_of_cos_mul` with the table `weightedVelocityTrig` of level 8.

## Relations

Uses `PDE.Analysis.TrigPoly2.eval`, `PDE.Analysis.trigQuotientWeight` and
`PDE.Analysis.sin_mul_sum_trigQuotientWeight` (`TrigPoly2Quotient`),
`CAS.Analysis.sineQuotient_mul_sin`, `CAS.Analysis.oddCosineQuotient` and
`CAS.Analysis.cos_mul_oddCosineQuotient` (`MultipleAngle`), Mathlib's
`Polynomial.Chebyshev.U_real_cos`, and `CompactifiedTrig.inner_frame_residual` of level 8.
The closure of the class under sums, products and derivatives is `TrigPoly2.eval_add`,
`TrigPoly2.eval_mul`, `TrigPoly2.hasDerivAt_eval_β` and `TrigPoly2.hasDerivAt_eval_θ`. The
quotient tables that the operators use are `TrigPoly2.divSinβ`, `TrigPoly2.divSinθ`,
`TrigPoly2.divCosβ` and `TrigPoly2.divCosθ`; the cosine series here are their one-variable
identities written out as printed. For a candidate of level 8 the residual tables are
`CandidateCoefficients.residualTrig`, of degree `(4M + 10, 4L + 10)`, and
`CandidateCoefficients.inner_frame_compactifiedStationaryResidual` says that they are the
weighted residual.

The weights of the two parities are `PDE.Analysis.sum_range_trigQuotientWeight_odd` and
`PDE.Analysis.sum_range_trigQuotientWeight_even` (`QuotientWeightParity`).
`neg_one_pow_mul_oddCosineQuotient` is general; it is here because the cosine series is needed
only in the printed form.

## What stays open

The sentence "we choose to use numerical integration for the sake of simplicity" (p. 66) is a
choice of method, not a claim. The exact rule that the analytic evaluation gives is
`CandidateCoefficients.compactifiedResidualEnergy_eq_residualNodeSum` of level 8. The frequency
statements are proved for the layout of `CompactifiedTrig`, which is the layout of the profile.
That the tables of the eigenpair and of the trial fields of the odd sector are in this layout,
with the degrees `(2M + 1, 2L)`, is not proved here. The eigenvalue term `λ v` of the residual
`E^v`, weighted by `w`, is `tan β` times a table. It is a table when the tables of `v` are
`cos β` times tables (`weighted_eigen_residual_frequency`), which holds for all tables of even
sines in `β` (`weighted_eigen_residual_frequency_of_coeff`). The instance for the November
eigenfunction is not stated here; level 8 proves the coefficient property for its stored odd
fields.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.Numerics

open Finset Real Filter PDE.Analysis CAS.Analysis
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.SpectralProfile
open scoped RealInnerProductSpace Topology

/-! ### The four families (p. 65) -/

/-- **Section 7.1, p. 65: the finite trigonometric sums.** "We expand the approximate
self-similar profile `U` and the eigenfunction `v` as finite trigonometric sums
`∑_p ∑_q (A^ss sin (pβ) sin (qθ) + A^sc sin (pβ) cos (qθ) + A^cs cos (pβ) sin (qθ) +
A^cc cos (pβ) cos (qθ))`."

The value of a table `p : TrigPoly2 Mβ Mθ ℝ` is this sum over the frequencies `k ≤ Mβ` and
`l ≤ Mθ`, with `A^ss = p.coeff 1 1`, `A^sc = p.coeff 1 0`, `A^cs = p.coeff 0 1` and
`A^cc = p.coeff 0 0`. So the class of the paper is the class of `TrigPoly2` tables, one table for
each component. The proof unfolds `TrigPoly2.eval`. -/
theorem eval_eq_fourFamilies {Mβ Mθ : ℕ} (p : TrigPoly2 Mβ Mθ ℝ) (β θ : ℝ) :
    p.eval β θ = ∑ k : Fin (Mβ + 1), ∑ l : Fin (Mθ + 1),
      (p.coeff 1 1 k l * sin ((k : ℕ) * β) * sin ((l : ℕ) * θ) +
        p.coeff 1 0 k l * sin ((k : ℕ) * β) * cos ((l : ℕ) * θ) +
        p.coeff 0 1 k l * cos ((k : ℕ) * β) * sin ((l : ℕ) * θ) +
        p.coeff 0 0 k l * cos ((k : ℕ) * β) * cos ((l : ℕ) * θ)) := by
  simp only [TrigPoly2.eval, Fin.sum_univ_two, trigMode_zero, trigMode_one,
    Algebra.algebraMap_self, RingHom.id_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-! ### The quotient by `sin β` (pp. 65-66) -/

/-- **Section 7.1, p. 65: `sin (nβ) / sin β = U_{n-1} (cos β)`.** For every `n` and every `β`
with `sin β ≠ 0`, `sin ((n+1) β) / sin β` is the value at `cos β` of the Chebyshev polynomial
`U_n` of the second kind. The form without division,
`U_n (cos β) · sin β = sin ((n+1) β)` at every `β`, is `Polynomial.Chebyshev.U_real_cos` of
Mathlib and `CAS.Analysis.sineQuotient_mul_sin`. -/
theorem sin_div_sin_eq_chebyshevU (n : ℕ) {β : ℝ} (hβ : sin β ≠ 0) :
    sin (((n : ℝ) + 1) * β) / sin β = (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (cos β) :=
  (div_eq_iff hβ).mpr (sineQuotient_mul_sin n β).symm

/-- **Section 7.1, p. 66, the case `n = 2m + 1`, without division.** For every `m` and every `β`,
`(1 + 2 ∑_{k=1}^m cos (2kβ)) · sin β = sin ((2m+1) β)`. The sum over `k ∈ range m` has the term
`cos (2 (k+1) β)`. This is `sin_mul_sum_trigQuotientWeight` with the weights of `2m + 1` written
out. -/
theorem oddCosineSeries_mul_sin (m : ℕ) (β : ℝ) :
    (1 + 2 * ∑ k ∈ range m, cos (2 * ((k : ℝ) + 1) * β)) * sin β =
      sin ((2 * (m : ℝ) + 1) * β) := by
  have h := sin_mul_sum_trigQuotientWeight (2 * m + 1) β
  rw [sum_range_trigQuotientWeight_odd m (fun n ↦ cos (n * β)), ← Finset.mul_sum, mul_comm] at h
  simpa [mul_add] using h

/-- **Section 7.1, p. 66, the case `n = 2m`, without division.** For every `m` and every `β`,
`(2 ∑_{k=1}^m cos ((2k-1) β)) · sin β = sin (2mβ)`. The sum over `k ∈ range m` has the term
`cos ((2k+1) β)`. This is `sin_mul_sum_trigQuotientWeight` with the weights of `2m` written
out. -/
theorem evenCosineSeries_mul_sin (m : ℕ) (β : ℝ) :
    (2 * ∑ k ∈ range m, cos ((2 * (k : ℝ) + 1) * β)) * sin β = sin (2 * (m : ℝ) * β) := by
  have h := sin_mul_sum_trigQuotientWeight (2 * m) β
  rw [sum_range_trigQuotientWeight_even m (fun n ↦ cos (n * β)), ← Finset.mul_sum, mul_comm] at h
  simpa using h

/-- **Section 7.1, p. 66: the cosine series of `sin (nβ) / sin β` for `n = 2m + 1`.** Where
`sin β ≠ 0`, `sin ((2m+1) β) / sin β = 1 + 2 ∑_{k=1}^m cos (2kβ)`. -/
theorem sin_odd_div_sin (m : ℕ) {β : ℝ} (hβ : sin β ≠ 0) :
    sin ((2 * (m : ℝ) + 1) * β) / sin β = 1 + 2 * ∑ k ∈ range m, cos (2 * ((k : ℝ) + 1) * β) :=
  (div_eq_iff hβ).mpr (oddCosineSeries_mul_sin m β).symm

/-- **Section 7.1, p. 66: the cosine series of `sin (nβ) / sin β` for `n = 2m`.** Where
`sin β ≠ 0`, `sin (2mβ) / sin β = 2 ∑_{k=1}^m cos ((2k-1) β)`. -/
theorem sin_even_div_sin (m : ℕ) {β : ℝ} (hβ : sin β ≠ 0) :
    sin (2 * (m : ℝ) * β) / sin β = 2 * ∑ k ∈ range m, cos ((2 * (k : ℝ) + 1) * β) :=
  (div_eq_iff hβ).mpr (evenCosineSeries_mul_sin m β).symm

/-! ### The quotient by `cos β` (p. 66) -/

/-- The closed form of the recurrence `CAS.Analysis.oddCosineQuotient`:
`(-1)^m Q_m (β) = 1 + 2 ∑_{k=1}^m (-1)^k cos (2kβ)`. The proof is an induction on `m` along the
recurrence `Q_{m+1} = 2 cos (2 (m+1) β) - Q_m`. -/
theorem neg_one_pow_mul_oddCosineQuotient (m : ℕ) (β : ℝ) :
    (-1) ^ m * oddCosineQuotient m β =
      1 + 2 * ∑ k ∈ range m, (-1) ^ (k + 1) * cos (2 * ((k : ℝ) + 1) * β) := by
  induction m with
  | zero => simp [oddCosineQuotient]
  | succ m ih =>
    rw [show oddCosineQuotient (m + 1) β =
        2 * cos (2 * ((m + 1 : ℕ) : ℝ) * β) - oddCosineQuotient m β from rfl,
      sum_range_succ, pow_succ]
    push_cast
    linear_combination ih

/-- **Section 7.1, p. 66, the quotient by `cos β`, without division.** For every `m` and every
`β`, `(-1)^m (1 + 2 ∑_{k=1}^m (-1)^k cos (2kβ)) · cos β = cos ((2m+1) β)`. The sum over
`k ∈ range m` has the term `(-1)^(k+1) cos (2 (k+1) β)`. The proof combines
`cos_mul_oddCosineQuotient` with the closed form `neg_one_pow_mul_oddCosineQuotient`. -/
theorem alternatingCosineSeries_mul_cos (m : ℕ) (β : ℝ) :
    (-1) ^ m * (1 + 2 * ∑ k ∈ range m, (-1) ^ (k + 1) * cos (2 * ((k : ℝ) + 1) * β)) * cos β =
      cos ((2 * (m : ℝ) + 1) * β) := by
  have hp : (-1 : ℝ) ^ m * ((-1) ^ m * oddCosineQuotient m β) = oddCosineQuotient m β := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  rw [← neg_one_pow_mul_oddCosineQuotient, hp, mul_comm, cos_mul_oddCosineQuotient]

/-- **Section 7.1, p. 66: the quotient `cos ((2m+1) β) / cos β`.** "For any integer `m ≥ 0` and
`β ≢ π/2 (mod π)`, `cos ((2m+1) β) / cos β = (-1)^m (1 + 2 ∑_{k=1}^m (-1)^k cos (2kβ))`." The
hypothesis `β ≢ π/2 (mod π)` is `cos β ≠ 0`. -/
theorem cos_odd_div_cos (m : ℕ) {β : ℝ} (hβ : cos β ≠ 0) :
    cos ((2 * (m : ℝ) + 1) * β) / cos β =
      (-1) ^ m * (1 + 2 * ∑ k ∈ range m, (-1) ^ (k + 1) * cos (2 * ((k : ℝ) + 1) * β)) :=
  (div_eq_iff hβ).mpr (alternatingCosineSeries_mul_cos m β).symm

/-! ### The quotient that does not occur (p. 65) -/

/-- At `β = π/2` an even multiple has the cosine `(-1)^m`: `cos (2m · π/2) = (-1)^m`. -/
theorem cos_two_mul_nat_mul_pi_div_two (m : ℕ) : cos (2 * (m : ℝ) * (π / 2)) = (-1) ^ m := by
  rw [show 2 * (m : ℝ) * (π / 2) = m * π by ring, cos_nat_mul_pi]

/-- **Section 7.1, p. 65: "we never have `cos (2mβ) / cos β` in our equations".** There is no
function `q` with `q β · cos β = cos (2mβ)` for every `β`: at `β = π/2` the left side is `0` and
the right side is `(-1)^m`. So `cos (2mβ)` has no quotient by `cos β` in the sense in which
`sin (nβ)` has one by `sin β` and `cos ((2m+1) β)` has one by `cos β`. -/
theorem not_exists_mul_cos_eq_cos_even (m : ℕ) :
    ¬ ∃ q : ℝ → ℝ, ∀ β, q β * cos β = cos (2 * (m : ℝ) * β) := by
  rintro ⟨q, hq⟩
  have h := hq (π / 2)
  rw [cos_pi_div_two, mul_zero, cos_two_mul_nat_mul_pi_div_two] at h
  exact pow_ne_zero m (by norm_num) h.symm

/-- **Section 7.1, p. 65: "such terms will be unbounded for `β ≈ π/2`".** For every `m`,
`|cos (2mβ) / cos β|` tends to infinity as `β` tends to `π/2`, `β ≠ π/2`: the numerator tends to
`(-1)^m` and the denominator to `0`. -/
theorem tendsto_abs_cos_even_div_cos (m : ℕ) :
    Tendsto (fun β : ℝ ↦ |cos (2 * (m : ℝ) * β) / cos β|) (𝓝[≠] (π / 2)) atTop := by
  -- the numerator tends to `1` in absolute value
  have hnum : Tendsto (fun β : ℝ ↦ |cos (2 * (m : ℝ) * β)|) (𝓝[≠] (π / 2)) (𝓝 1) := by
    have hc : Continuous fun β : ℝ ↦ |cos (2 * (m : ℝ) * β)| := by fun_prop
    have h : Tendsto (fun β : ℝ ↦ |cos (2 * (m : ℝ) * β)|) (𝓝 (π / 2))
        (𝓝 |cos (2 * (m : ℝ) * (π / 2))|) := hc.continuousAt.tendsto
    rw [cos_two_mul_nat_mul_pi_div_two, abs_pow, abs_neg, abs_one, one_pow] at h
    exact h.mono_left nhdsWithin_le_nhds
  -- the denominator tends to `0` through positive values
  have hden : Tendsto (fun β : ℝ ↦ |cos β|) (𝓝[≠] (π / 2)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun β : ℝ ↦ |cos β| := by fun_prop
      have h : Tendsto (fun β : ℝ ↦ |cos β|) (𝓝 (π / 2)) (𝓝 |cos (π / 2)|) :=
        hc.continuousAt.tendsto
      rw [cos_pi_div_two, abs_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · -- near `π/2` the cosine vanishes only at `π/2`: it is injective on `[0, π]`
      have hI : Set.Ioo (0 : ℝ) π ∈ 𝓝 (π / 2) :=
        Ioo_mem_nhds (by positivity) (by linarith [pi_pos])
      filter_upwards [nhdsWithin_le_nhds hI, self_mem_nhdsWithin] with β hβ hne
      refine abs_pos.mpr fun h0 ↦ hne ?_
      exact injOn_cos ⟨hβ.1.le, hβ.2.le⟩ ⟨by positivity, by linarith [pi_pos]⟩
        (by rw [h0, cos_pi_div_two])
  -- a positive limit times a factor that tends to infinity
  have h := hnum.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp hden)
  refine h.congr fun β ↦ ?_
  rw [Function.comp_apply, abs_div, div_eq_mul_inv]

/-! ### The largest frequency (p. 66) -/

/-- **Section 7.1, p. 66: "max frequency smaller than `2M + 10`".** "Only products of two
trigonometric polynomials increase the max frequency. Therefore, the term with the largest
frequency is the transport term `U · ∇U` with max frequency smaller than `2M + 10`, where we
include a constant wavenumber to account for Jacobians. Here, `M` stands for the largest
frequency of `U`."

Let the velocity tables `U` and the pressure table `P` have the degree `(Mβ, Mθ)`, so that `Mβ`
and `Mθ` are the largest frequencies of the stored field in `β` and in `θ`, and let `U` avoid
the modes that the operators divide by (`CompactifiedTrig.Supported`). At every point off the
axis, of radius `s tan β` with `β ∈ (0, π/2)` and polar angle `θ ∈ (0, π)`, the frame component
`k` of the stationary residual `-(u + x·∇u)/2 + (u·∇)u - Δu - ∇p`, multiplied by
`w(β) = sin β / cos² β`, is the value of the table `CompactifiedTrig.residual s U P k` of degree
`(2Mβ + 9, 2Mθ + 9)`. So every frequency of the weighted residual is smaller than `2M + 10` in
each variable. This is `CompactifiedTrig.inner_frame_residual` of level 8, which needs only the
degree `(2Mβ + 4, 2Mθ + 1)`: the transport term needs `2Mβ + 3` and the Laplacian `Mβ + 4`. -/
theorem weighted_residual_frequency {Mβ Mθ : ℕ} {s β θ : ℝ} (hs : 0 < s)
    (hβ : β ∈ Set.Ioo 0 (π / 2)) (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ)
    {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ} (hU : CompactifiedTrig.Supported U)
    (P : TrigPoly2 Mβ Mθ ℝ) (k : Fin 3) :
    weight β * ⟪frame θ φ k, (-(1 / 2) : ℝ) •
      (CompactifiedTrig.field s U (point (s * tan β) θ φ) +
        fderiv ℝ (CompactifiedTrig.field s U) (point (s * tan β) θ φ)
          (point (s * tan β) θ φ)) +
      PDE.advectiveDerivative (CompactifiedTrig.field s U) (CompactifiedTrig.field s U)
        (point (s * tan β) θ φ) -
      PDE.laplacian (CompactifiedTrig.field s U) (point (s * tan β) θ φ) -
      _root_.gradient (CompactifiedTrig.pressureField s P) (point (s * tan β) θ φ)⟫ =
      (CompactifiedTrig.residual s U P k : TrigPoly2 (2 * Mβ + 9) (2 * Mθ + 9) ℝ).eval β θ :=
  CompactifiedTrig.inner_frame_residual hs hβ hθ φ hU P (by omega) (by omega) k

/-- The table of the weighted operator side of the linearized equation,
`-(v + x·∇v)/2 + (a·∇)v + (v·∇)a - Δv - ∇q`, in frame components: the sum of the tables of
level 8 for the drift, the two convection terms, the Laplacian and the pressure gradient. Here
`A` are the tables of the base field `a`, `V` those of `v` and `Q` the table of `q`. -/
def linearizedResidualTable {Kβ Kθ Mβ Mθ Nβ Nθ : ℕ} (s : ℝ) (A : Fin 3 → TrigPoly2 Kβ Kθ ℝ)
    (V : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (Q : TrigPoly2 Mβ Mθ ℝ) (k : Fin 3) : TrigPoly2 Nβ Nθ ℝ :=
  CompactifiedTrig.drift V k + CompactifiedTrig.convection s A V k +
    CompactifiedTrig.convection s V A k - CompactifiedTrig.radialLaplacian s V k -
    CompactifiedTrig.angularLaplacian s V k - CompactifiedTrig.pressureGradient s Q k

/-- **The frequency of the weighted linearized residual** (Section 7.1, p. 66, for the
eigenvalue problem and the trial fields). Let the base field have tables `A` of degree
`(Kβ, Kθ)` and the field `v` tables `V` of degree `(Mβ, Mθ)`, both without the modes that the
operators divide by, and let `q` have a table `Q` of degree `(Mβ, Mθ)`. At every point off the
axis, the frame component `k` of `-(v + x·∇v)/2 + (a·∇)v + (v·∇)a - Δv - ∇q`, multiplied by
`w(β) = sin β / cos² β`, is the value of the table `linearizedResidualTable s A V Q k`, of
degree `(Nβ, Nθ)` for every `Nβ ≥ Kβ + Mβ + 3`, `Nβ ≥ Mβ + 4` and `Nθ ≥ Kθ + Mθ + 1`.

This is the operator side of the residual `E^v`. The eigenvalue term `λ v` is not part of it:
weighted by `w` it is `tan β` times a table (`weighted_field_frame`), which is a trigonometric
polynomial when the tables of `v` are divisible by `cos β`
(`weighted_eigen_residual_frequency`). The proof adds the five term lemmas of
level 8 (`inner_frame_drift`, `inner_frame_convection` twice, `inner_frame_laplacian`,
`inner_frame_pressureGradient`). -/
theorem weighted_linearized_residual_frequency {Kβ Kθ Mβ Mθ Nβ Nθ : ℕ} {s β θ : ℝ} (hs : 0 < s)
    (hβ : β ∈ Set.Ioo 0 (π / 2)) (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ)
    {A : Fin 3 → TrigPoly2 Kβ Kθ ℝ} (hA : CompactifiedTrig.Supported A)
    {V : Fin 3 → TrigPoly2 Mβ Mθ ℝ} (hV : CompactifiedTrig.Supported V)
    (Q : TrigPoly2 Mβ Mθ ℝ) (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₁' : Mβ + 4 ≤ Nβ)
    (h₂ : Kθ + Mθ + 1 ≤ Nθ) (k : Fin 3) :
    weight β * ⟪frame θ φ k,
      NavierStokes.stationaryVelocityLinearization (CompactifiedTrig.field s A)
          (CompactifiedTrig.field s V) (point (s * tan β) θ φ) -
        _root_.gradient (CompactifiedTrig.pressureField s Q) (point (s * tan β) θ φ)⟫ =
      (linearizedResidualTable s A V Q k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  rw [weight, NavierStokes.stationaryVelocityLinearization, inner_sub_right, inner_sub_right,
    inner_add_right, inner_add_right, mul_sub, mul_sub, mul_add, mul_add,
    CompactifiedTrig.inner_frame_drift (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ V (by omega) (by omega),
    CompactifiedTrig.inner_frame_convection (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ
      hA.swirl_coeff_cos_θ hV.swirl_coeff_cos_θ (by omega) (by omega),
    CompactifiedTrig.inner_frame_convection (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ
      hV.swirl_coeff_cos_θ hA.swirl_coeff_cos_θ (by omega) (by omega),
    CompactifiedTrig.inner_frame_laplacian (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ hV (by omega)
      (by omega),
    CompactifiedTrig.inner_frame_pressureGradient (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ Q (by omega)
      (by omega)]
  simp only [linearizedResidualTable, TrigPoly2.eval_add, TrigPoly2.eval_sub]
  ring

/-- **The ceilings of the linearized residuals.** For a base field with `M₁` radial and `L₁`
angular modes and a field with `M₂` radial and `L₂` angular modes, stored as tables of the
degrees `(2M₁ + 1, 2L₁)` and `(2M₂ + 1, 2L₂)`, the degrees of
`weighted_linearized_residual_frequency` are at most the code's ceilings
`(2 (M₁ + M₂) + 10, 2 (L₁ + L₂) + 10)` (`freq_lst` in Step 2, cell 5, and Step 5, cell 3). -/
theorem frequency_ceilings_linearized (M₁ M₂ L₁ L₂ : ℕ) :
    (2 * M₁ + 1) + (2 * M₂ + 1) + 3 ≤ 2 * (M₁ + M₂) + 10 ∧
      (2 * M₂ + 1) + 4 ≤ 2 * (M₁ + M₂) + 10 ∧ 2 * L₁ + 2 * L₂ + 1 ≤ 2 * (L₁ + L₂) + 10 := by
  omega

/-- **The ceilings of the November eigenvalue residual and trial fields.** With the profile
`700 × 350` and a field `300 × 150` the code's ceilings are `(2010, 1010)`; for two fields
`300 × 150` they are `(1210, 610)`; a single field `300 × 150` has the ceiling `(610, 310)`. -/
theorem frequency_ceilings_linearized_november :
    2 * (700 + 300) + 10 = 2010 ∧ 2 * (350 + 150) + 10 = 1010 ∧
      2 * (300 + 300) + 10 = 1210 ∧ 2 * (150 + 150) + 10 = 610 ∧
      2 * 300 + 10 = 610 ∧ 2 * 150 + 10 = 310 := by
  norm_num

/-! ### The eigenvalue term -/

/-- **A field in frame components, with the weight.** For all velocity tables `V`, at every
point off the axis, the frame component `k` of the field of `V`, multiplied by
`w(β) = sin β / cos² β`, is `tan β` times the value of the table `V k`. The physical component
is `cos β` times the table, so one factor `cos β` of the weight is left over. -/
theorem weighted_field_frame {Mβ Mθ : ℕ} {s β θ : ℝ} (hs : 0 < s)
    (hβ : β ∈ Set.Ioo 0 (π / 2)) (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ)
    (V : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (k : Fin 3) :
    weight β * ⟪frame θ φ k, CompactifiedTrig.field s V (point (s * tan β) θ φ)⟫ =
      tan β * (V k).eval β θ := by
  have hc : cos β ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩).ne'
  rw [weight, CompactifiedTrig.field, axisymmetricField_compactifiedProfile_point hs hβ hθ,
    inner_frame_frameVector, CompactifiedTrig.profile, tan_eq_sin_div_cos]
  field

/-- **The eigenvalue term of a field that decays one order faster.** Let the table `V k` be
`cos β` times a table `W k`. Then the frame component `k` of the field of `V`, multiplied by
`w(β)`, is the value of the table `sin β · W k`, whose degree in `β` is one more than that of
`W k`. Without the factor `cos β` the weighted component is `tan β` times a table
(`weighted_field_frame`) and is not a trigonometric polynomial in general. Every table of the
form `TrigPoly2.cosβ.mul (W k)` satisfies the hypothesis, by `TrigPoly2.eval_mul`. -/
theorem weighted_field_frame_of_cos_mul {Mβ Mθ Wβ Wθ : ℕ} {s β θ : ℝ} (hs : 0 < s)
    (hβ : β ∈ Set.Ioo 0 (π / 2)) (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ)
    {V : Fin 3 → TrigPoly2 Mβ Mθ ℝ} {W : Fin 3 → TrigPoly2 Wβ Wθ ℝ} (k : Fin 3)
    (hW : (V k).eval β θ = cos β * (W k).eval β θ) :
    weight β * ⟪frame θ φ k, CompactifiedTrig.field s V (point (s * tan β) θ φ)⟫ =
      (TrigPoly2.sinβ.mul (W k)).eval β θ := by
  have hc : cos β ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩).ne'
  rw [weighted_field_frame hs hβ hθ φ V k, hW, TrigPoly2.eval_mul, TrigPoly2.eval_sinβ,
    tan_eq_sin_div_cos]
  field

/-- **The link with level 8.** For every decaying finite-rank field `B` of level 8 and every
point off the axis, the frame component `k` of its Cartesian velocity, multiplied by `w(β)`, is
the value of the table `B.weightedVelocityTrig k` of level 8. This is
`weighted_field_frame_of_cos_mul` for `V = B.velocityTrig` and `W k = divCosβ (V k)`. Level 8
proves the same identity for its fields odd in `z`
(`FiniteRank.OddCoefficients.inner_frame_cartesianVelocity_weighted`). -/
theorem weighted_field_frame_decaying {M L : ℕ}
    (B : NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients M L) {β θ : ℝ}
    (hs : 0 < B.scale) (hβ : β ∈ Set.Ioo 0 (π / 2)) (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) (k : Fin 3) :
    weight β * ⟪frame θ φ k, B.cartesianVelocity (point (B.scale * tan β) θ φ)⟫ =
      (B.weightedVelocityTrig k).eval β θ := by
  have hr : 0 < B.scale * tan β := mul_pos hs (tan_pos_of_pos_of_lt_pi_div_two hβ.1 hβ.2)
  have hx := point_notMem_symmetryAxis hr hθ φ
  rw [(B.cartesianVelocity_eventuallyEq hx).eq_of_nhds,
    weighted_field_frame_of_cos_mul hs hβ hθ φ k
      (W := fun k ↦ TrigPoly2.divCosβ (B.velocityTrig k))
      ((TrigPoly2.eval_divCosβ_mul_cos _ (B.velocityTrig_coeff_of_even k) β θ).symm.trans
        (mul_comm _ _)),
    NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients.weightedVelocityTrig,
    TrigPoly2.eval_resize (Mβ := 1 + (2 * M + 2 - 1)) (Mθ := 0 + 2 * L) (by omega) (by omega)]

/-- The table of the weighted residual of an eigenvalue equation: the table of the operator
side plus `c` times the table `sin β · W k` of the field, where `V k = cos β · W k`. -/
def eigenResidualTable {Kβ Kθ Mβ Mθ Wβ Wθ Nβ Nθ : ℕ} (s : ℝ) (A : Fin 3 → TrigPoly2 Kβ Kθ ℝ)
    (V : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (Q : TrigPoly2 Mβ Mθ ℝ) (c : ℝ)
    (W : Fin 3 → TrigPoly2 Wβ Wθ ℝ) (k : Fin 3) : TrigPoly2 Nβ Nθ ℝ :=
  linearizedResidualTable s A V Q k + c • (TrigPoly2.sinβ.mul (W k)).resize

/-- **The frequency of the weighted residual of an eigenvalue equation** (Section 7.1, p. 66,
for `E^v`). Under the hypotheses of `weighted_linearized_residual_frequency`, let the tables of
`v` be `V k = cos β · W k` with tables `W k` of degree `(Wβ, Wθ)`. Then for every real `c` the
frame component `k` of `-(v + x·∇v)/2 + (a·∇)v + (v·∇)a - Δv - ∇q + c v`, multiplied by `w(β)`,
is the value of the table `eigenResidualTable s A V Q c W k`, of degree `(Nβ, Nθ)` for every
`Nβ ≥ Kβ + Mβ + 3`, `Nβ ≥ Mβ + 4`, `Nβ ≥ Wβ + 1` and `Nθ ≥ Kθ + Mθ + 1`, `Nθ ≥ Wθ`. With
`Wβ = Mβ - 1` the eigenvalue term does not raise the ceilings of
`frequency_ceilings_linearized`. The number `c` is the eigenvalue with the sign of one's
convention for the linearized operator. -/
theorem weighted_eigen_residual_frequency {Kβ Kθ Mβ Mθ Wβ Wθ Nβ Nθ : ℕ} {s β θ : ℝ}
    (hs : 0 < s) (hβ : β ∈ Set.Ioo 0 (π / 2)) (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ)
    {A : Fin 3 → TrigPoly2 Kβ Kθ ℝ} (hA : CompactifiedTrig.Supported A)
    {V : Fin 3 → TrigPoly2 Mβ Mθ ℝ} (hV : CompactifiedTrig.Supported V)
    (Q : TrigPoly2 Mβ Mθ ℝ) {W : Fin 3 → TrigPoly2 Wβ Wθ ℝ}
    (hW : ∀ k β θ, (V k).eval β θ = cos β * (W k).eval β θ) (c : ℝ)
    (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₁' : Mβ + 4 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (h₃ : Wβ + 1 ≤ Nβ) (h₄ : Wθ ≤ Nθ) (k : Fin 3) :
    weight β * ⟪frame θ φ k,
      NavierStokes.stationaryVelocityLinearization (CompactifiedTrig.field s A)
          (CompactifiedTrig.field s V) (point (s * tan β) θ φ) -
        _root_.gradient (CompactifiedTrig.pressureField s Q) (point (s * tan β) θ φ) +
        c • CompactifiedTrig.field s V (point (s * tan β) θ φ)⟫ =
      (eigenResidualTable s A V Q c W k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hmap : algebraMap ℝ ℝ c = c := rfl
  have h1 := weighted_linearized_residual_frequency (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ hA hV Q
    h₁ h₁' h₂ k
  have h2 := weighted_field_frame_of_cos_mul hs hβ hθ φ k (hW k β θ)
  rw [inner_add_right, mul_add, h1, inner_smul_right, mul_left_comm, h2, eigenResidualTable,
    TrigPoly2.eval_add, TrigPoly2.eval_smul, hmap,
    TrigPoly2.eval_resize (Mβ := 1 + Wβ) (Mθ := 0 + Wθ) (by omega) (by omega)]

/-- **The weighted residual of an eigenvalue equation for tables of even sines in `β`.** Let
the tables `V` of `v` have no coefficient at a mode `(i, k)` in `β` with `i + k` even, that is,
no `cos (kβ)` with `k` even and no `sin (kβ)` with `k` odd. For supported tables this leaves
the modes `sin (2mβ)`, the radial family of the fields that decay like `|x|⁻²`. Then `V k` is
`cos β` times the table `TrigPoly2.divCosβ (V k)`, and the weighted residual with the term
`c v` is a table of every degree `(Nβ, Nθ)` allowed by
`weighted_linearized_residual_frequency`: the eigenvalue term does not raise the degree.

The stored fields of level 8 that are odd in `z` and the decaying trial fields have this
property (`FiniteRank.OddCoefficients.velocityTrig_coeff_of_even`,
`FiniteRank.DecayingCoefficients.velocityTrig_coeff_of_even`), and for them the table of the
eigenvalue term is `c` times `weightedVelocityTrig` of level 8. -/
theorem weighted_eigen_residual_frequency_of_coeff {Kβ Kθ Mβ Mθ Nβ Nθ : ℕ} {s β θ : ℝ}
    (hs : 0 < s) (hβ : β ∈ Set.Ioo 0 (π / 2)) (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ)
    {A : Fin 3 → TrigPoly2 Kβ Kθ ℝ} (hA : CompactifiedTrig.Supported A)
    {V : Fin 3 → TrigPoly2 Mβ Mθ ℝ} (hV : CompactifiedTrig.Supported V)
    (Q : TrigPoly2 Mβ Mθ ℝ)
    (hodd : ∀ c i j k l, Even (i.val + k.val) → (V c).coeff i j k l = 0) (c : ℝ)
    (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₁' : Mβ + 4 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ) (k : Fin 3) :
    weight β * ⟪frame θ φ k,
      NavierStokes.stationaryVelocityLinearization (CompactifiedTrig.field s A)
          (CompactifiedTrig.field s V) (point (s * tan β) θ φ) -
        _root_.gradient (CompactifiedTrig.pressureField s Q) (point (s * tan β) θ φ) +
        c • CompactifiedTrig.field s V (point (s * tan β) θ φ)⟫ =
      (eigenResidualTable s A V Q c (fun k ↦ TrigPoly2.divCosβ (V k)) k :
        TrigPoly2 Nβ Nθ ℝ).eval β θ :=
  weighted_eigen_residual_frequency hs hβ hθ φ hA hV Q
    (W := fun k ↦ TrigPoly2.divCosβ (V k))
    (fun k β θ ↦ by
      rw [mul_comm]
      exact (TrigPoly2.eval_divCosβ_mul_cos (V k) (hodd k) β θ).symm)
    c h₁ h₁' h₂ (by omega) (by omega) k

/-- **The three ceilings.** For a candidate with `M` radial and `L` angular modes the stored
velocity tables have the degree `(2M + 1, 2L)` (`CandidateCoefficients.velocityTrig`). The
weighted residual then has the proved ceiling `(2 (2M + 1) + 4, 2 (2L) + 1)` of
`CompactifiedTrig.inner_frame_residual`. The code uses `(4M + 10, 4L + 10)`
(`freq_lst` in Step 1, cell 5), which is the degree of `CandidateCoefficients.residualTrig`. The
bound of p. 66, `2M' + 10` with `M'` the largest frequency of `U`, is `(2 (2M + 1) + 10,
2 (2L) + 10)`. The proved ceiling is at most the code's, and the code's is at most the printed
bound. -/
theorem frequency_ceilings (M L : ℕ) :
    (2 * (2 * M + 1) + 4 ≤ 4 * M + 10 ∧ 4 * M + 10 < 2 * (2 * M + 1) + 10) ∧
      (2 * (2 * L) + 1 ≤ 4 * L + 10 ∧ 4 * L + 10 ≤ 2 * (2 * L) + 10) := by
  omega

/-- **The ceilings of the November profile.** The profile has `M = 700` radial and `L = 350`
angular modes, so the code's ceilings `4M + 10` and `4L + 10` are `2810` and `1410`
(`freq_lst = [4 * M0_UP + 10, 4 * M1_UP + 10]` in Step 1, cell 5, with `M0_UP, M1_UP` the shape
`700 × 350` of `u3`). With the values `Mβ = 1400`, `Mθ = 700` of p. 67 the printed bound
`2M + 10` is the same pair. -/
theorem frequency_ceilings_november :
    4 * 700 + 10 = 2810 ∧ 4 * 350 + 10 = 1410 ∧ 2 * 1400 + 10 = 2810 ∧ 2 * 700 + 10 = 1410 := by
  norm_num

end NavierStokes.Nonuniqueness.Exact.Numerics
