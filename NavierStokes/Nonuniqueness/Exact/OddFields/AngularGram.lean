/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.StageValues
public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGramSplit
public import NavierStokes.Nonuniqueness.Exact.Construction.Harmonics
public import PDE.Analysis.SpecialFunctions.Trigonometric.QuarterSinModes
public import CAS.Analysis.SpecialFunctions.Trigonometric.EvenCosineSeries
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Legendre.ZonalQuadrant
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.ModeProducts

/-!
# The sine rule on two angular parts of a stored odd field

## Motivation

The mass rows of a stored odd field pair two rounded first-stage rows with an integer matrix of
the angular parts (`Exact/OddFields/StagePrograms.lean`), for the Gram matrix behind (4.81) of
Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 43-44). Which numbers does the sine
rule on the nodes `b π/(2P)` of `[0, π/2]` give on a product of two angular parts of one
component?

## The idea

The angular parts of the radial and of the polar component are sums of `cos((2j+1)θ)` and of
`sin((2j+1)θ)` with `j < L`. A product of two cosines, or of two sines, of frequencies of one
parity is half a sum or a difference of two cosines of even frequencies. So the product of two
angular parts is a cosine series in the frequencies `2k` with `k ≤ 2L`, and the sine rule with
`P ≥ 2L` integrates it against `sin θ` over `[0, π/2]` without error. The integral is known:
the two families are the zonal harmonics of the odd degrees `2l+1` and minus their derivatives.
Zonal harmonics of two degrees of one parity are orthogonal for the weight `sin θ` on
`[0, π/2]`, and so are their derivatives, with half the norms of `[0, π]`: `1/(4l+3)` and
`(2l+1)(2l+2)/(4l+3)` on the diagonal, zero elsewhere. The swirl has the angular parts
`sin((2l+2)θ)`, which are not orthogonal: the rule gives the moments
`(μ_|l-l'| - μ_(l+l'+2))/2` with `μ_k = 1/(1-4k²)`. These are the numbers `angularGram`. The
product of two swirl sines is an even cosine series too, so the moments are the integrals of
the products against `sin θ` over `[0, π/2]`.

Each column of a component belongs to exactly one of its two parts, and the Gram numbers of
the radial and the polar component vanish off the diagonal. So the masks of the two parts
do not change the Gram numbers.

## Main results

* `Eigenpair.isEvenCosineSeries_scalar_mul_scalar`, `isEvenCosineSeries_polar_mul_polar`
  (scope: all `L`, all pairs of columns): the products are even cosine series of degree `2L`.
* `Eigenpair.sum_quarterSinWeight_mul_columnAngular_mul` (all `L`, all `P > 0` with `2L ≤ P`,
  all three components, all pairs of columns): the sine rule on two angular parts of one
  component gives `angularGram`.
* `Eigenpair.sum_partMask_mul_partMask` (all components and columns with `c = 2` or `l = l'`),
  `angularGram_of_ne` (the radial and the polar component, `c ≠ 2`, and two columns `l ≠ l'`),
  `sum_partMask_mul_partMask_mul_angularGram` (all components, all columns): the masks of the
  two parts do not change the Gram numbers.
* `Eigenpair.integral_evenSineMode_mul_evenSineMode_mul_sin` (all pairs of columns): the Gram
  numbers of the swirl are the integrals of the products of two sines against `sin θ` over
  `[0, π/2]`.

## Relations

Uses the Gram numbers of the two angular bases on `[0, π/2]`,
`integral_scalar_mul_scalar_mul_sin` and `integral_polar_mul_polar_mul_sin`
(`Exact/Candidates/OddGramSplit.lean`, which has them with their cases `l ≠ k`; they are
`PDE.Analysis.SpecialFunctions.integral_zonalHarmonic_mul_zonalHarmonic_pi_div_two` and
`integral_zonalHarmonicDeriv_mul_zonalHarmonicDeriv_pi_div_two` of
`Upstream/PDEAtlas/Analysis/SpecialFunctions/Legendre/ZonalQuadrant.lean` for the degrees
`2l + 1`);
`PDE.Analysis.isEvenCosineSeries_sum_trigMode_mul_sum_trigMode` and
`isEvenCosineSeries_trigMode_mul_trigMode`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/ModeProducts.lean`);
`CAS.Analysis.IsEvenCosineSeries.integral_mul_sin_eq_rule`
(`CAS/Analysis/SpecialFunctions/Trigonometric/EvenCosineSeries.lean`); and
`PDE.Analysis.sum_quarterSinWeight_mul_trigMode_mul_trigMode`
(`PDE/Analysis/SpecialFunctions/Trigonometric/QuarterSinModes.lean`) for the swirl. The
definitions `columnAngular`, `partMask`, `angularGram` are in
`Exact/OddFields/StageValues.lean`. The even twin is level 8's
`FiniteRank.sum_quarterSinWeight_mul_massTheta` (`Profile/FiniteRank/MassMoments.lean`).
`Exact/OddFields/MassRows.lean` uses `sum_quarterSinWeight_mul_columnAngular_mul` and
`sum_partMask_mul_partMask_mul_angularGram` (in `sum_quarterSinWeight_mul_partPhi_mul`), and
`AngularMatrix.lean` uses `angularGram_of_ne`.

## What stays open

The integers `angularDiag`, `swirlEntry` of `StagePrograms.lean` are compared with
`angularGram` in `AngularMatrix.lean`, not here. The swirl sines are not orthogonal for the
weight `sin θ`, so their Gram matrix is not diagonal.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open CAS.Analysis PDE.Analysis PDE.Analysis.SpecialFunctions Finset

/-! ### The products of two angular parts are even cosine series -/

/-- A product of two columns of the scalar angular basis is a combination of `cos(2kθ)` with
`k ≤ 2L`: the columns are combinations of `cos((2j+1)θ)` with `j < L`. -/
theorem isEvenCosineSeries_scalar_mul_scalar (L : ℕ) (l k : Fin L) :
    IsEvenCosineSeries (2 * L)
      (fun θ ↦ scalarAngularBasis L l θ * scalarAngularBasis L k θ) :=
  (isEvenCosineSeries_sum_trigMode_mul_sum_trigMode 0 (univ : Finset (Fin L))
    (univ : Finset (Fin L)) (D := 2 * L) (fun j ↦ 2 * j.val + 1) (fun j ↦ 2 * j.val + 1)
    (fun j _ j' _ ↦ by omega) (fun j _ ↦ by have hj := j.isLt; omega)
    (fun j _ ↦ by have hj := j.isLt; omega)
    (fun j ↦ (angularConversion L l j : ℝ)) (fun j ↦ (angularConversion L k j : ℝ))).congr
    fun θ ↦ by
      simp only [scalarAngularBasis, trigMode_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]

/-- A product of two columns of the polar angular basis is a combination of `cos(2kθ)` with
`k ≤ 2L`: the columns are combinations of `sin((2j+1)θ)` with `j < L`. -/
theorem isEvenCosineSeries_polar_mul_polar (L : ℕ) (l k : Fin L) :
    IsEvenCosineSeries (2 * L)
      (fun θ ↦ polarAngularBasis L l θ * polarAngularBasis L k θ) :=
  (isEvenCosineSeries_sum_trigMode_mul_sum_trigMode 1 (univ : Finset (Fin L))
    (univ : Finset (Fin L)) (D := 2 * L) (fun j ↦ 2 * j.val + 1) (fun j ↦ 2 * j.val + 1)
    (fun j _ j' _ ↦ by omega) (fun j _ ↦ by have hj := j.isLt; omega)
    (fun j _ ↦ by have hj := j.isLt; omega)
    (fun j ↦ (2 * (j : ℝ) + 1) * (angularConversion L l j : ℝ))
    (fun j ↦ (2 * (j : ℝ) + 1) * (angularConversion L k j : ℝ))).congr
    fun θ ↦ by
      simp only [polarAngularBasis, trigMode_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]

/-! ### The sine rule -/

/-- **The sine rule on two angular parts of one component.** For every `L`, every `P > 0` with
`2L ≤ P`, each of the three components and all columns `l`, `l'`, the sum over the nodes
`b π/(2P)` of `[0, π/2]` of the sine weight times the two angular parts is `angularGram c l l'`:
`1/(4l+3)` and `(2l+1)(2l+2)/(4l+3)` on the diagonal of the radial and of the polar component,
zero off it, and `(μ_|l-l'| - μ_(l+l'+2))/2` for the swirl. For the radial and the polar
component the product is an even cosine series of degree `2L`, so the rule gives its integral
against `sin θ`, which is the Gram number of the zonal harmonics or of their derivatives. For
the swirl the rule on a product of two sines is
`PDE.Analysis.sum_quarterSinWeight_mul_trigMode_mul_trigMode`. -/
theorem sum_quarterSinWeight_mul_columnAngular_mul {L P : ℕ} (hP : 0 < P) (hLP : 2 * L ≤ P)
    (c : Fin 3) (l l' : Fin L) :
    ∑ b : Fin (P + 1), CAS.Analysis.quarterSinWeight P b *
      (columnAngular L c l (b * Real.pi / (2 * P)) * columnAngular L c l' (b * Real.pi / (2 * P))) =
      angularGram c l l' := by
  fin_cases c
  · exact ((isEvenCosineSeries_scalar_mul_scalar L l l').integral_mul_sin_eq_rule hP hLP).symm.trans
      (integral_scalar_mul_scalar_mul_sin l l')
  · exact ((isEvenCosineSeries_polar_mul_polar L l l').integral_mul_sin_eq_rule hP hLP).symm.trans
      (integral_polar_mul_polar_mul_sin l l')
  · have e1 : (max (2 * l.val + 2) (2 * l'.val + 2) - min (2 * l.val + 2) (2 * l'.val + 2)) / 2 =
        max l.val l'.val - min l.val l'.val := by omega
    have e2 : (2 * l.val + 2 + (2 * l'.val + 2)) / 2 = l.val + l'.val + 2 := by omega
    have hs : PDE.Analysis.trigModeSign 1 = -1 := by
      simp only [PDE.Analysis.trigModeSign, one_ne_zero, ↓reduceIte]
    have hrule := sum_quarterSinWeight_mul_trigMode_mul_trigMode hP 1 (f := 2 * l.val + 2)
      (f' := 2 * l'.val + 2) (by omega) (by have h1 := l.isLt; have h2 := l'.isLt; omega)
    rw [e1, e2, hs] at hrule
    simp only [trigMode_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hrule
    have key : ∑ b : Fin (P + 1), quarterSinWeight P b *
        (evenSineMode l (b * Real.pi / (2 * P)) * evenSineMode l' (b * Real.pi / (2 * P))) =
        (quarterSinMoment (max l.val l'.val - min l.val l'.val) -
          quarterSinMoment (l.val + l'.val + 2)) / 2 := hrule.trans (by ring)
    exact key

/-! ### The masks of the two parts -/

/-- Each column of a component belongs to exactly one of its two parts: for the swirl, or for
two equal columns, the products of the masks of the two parts add up to `1`. -/
theorem sum_partMask_mul_partMask (c : Fin 3) {l l' : ℕ} (h : c = 2 ∨ l = l') :
    ∑ i : Fin 2, partMask i c l * partMask i c l' = 1 := by
  rw [Fin.sum_univ_two]
  by_cases hc : c = 2
  · simp [partMask, hc]
  · have hll : l = l' := h.resolve_left hc
    rw [← hll]
    by_cases hl : l = 0 <;> simp [partMask, hc, hl]

/-- The Gram numbers of the radial and of the polar component vanish off the diagonal. -/
theorem angularGram_of_ne {c : Fin 3} (hc : c ≠ 2) {l l' : ℕ} (h : l ≠ l') :
    angularGram c l l' = 0 := by
  fin_cases c
  · simp [angularGram, h]
  · simp [angularGram, h]
  · exact (hc rfl).elim

/-- **The masks of the two parts do not change the Gram numbers**: for every component and all
columns `l`, `l'`, `∑ᵢ mask_i(l) mask_i(l') G(l, l') = G(l, l')`. Each column belongs to exactly
one part, and for two different columns of the radial or the polar component the Gram number
is zero. -/
theorem sum_partMask_mul_partMask_mul_angularGram (c : Fin 3) (l l' : ℕ) :
    ∑ i : Fin 2, partMask i c l * partMask i c l' * angularGram c l l' = angularGram c l l' := by
  rw [← sum_mul]
  by_cases h : c = 2 ∨ l = l'
  · rw [sum_partMask_mul_partMask c h, one_mul]
  · rw [angularGram_of_ne (fun hc ↦ h (Or.inl hc)) (fun hl ↦ h (Or.inr hl)), mul_zero]

/-! ### The Gram numbers of the swirl as integrals -/

/-- **The Gram numbers of the swirl sines are integrals over `[0, π/2]`.** For all columns `l`,
`l'`, `∫₀^{π/2} sin((2l+2)θ) sin((2l'+2)θ) sin θ dθ = angularGram 2 l l'`, the moment
`(μ_|l-l'| - μ_(l+l'+2))/2`. The product of the two sines is an even cosine series of degree
`l + l' + 2` (`isEvenCosineSeries_trigMode_mul_trigMode`), so the sine rule with
`2 (l + l' + 1)` intervals gives its integral, and the rule on the product is the swirl case of
`sum_quarterSinWeight_mul_columnAngular_mul`. -/
theorem integral_evenSineMode_mul_evenSineMode_mul_sin (l l' : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), evenSineMode l θ * evenSineMode l' θ * Real.sin θ =
      angularGram 2 l l' := by
  have hser : IsEvenCosineSeries (l + l' + 2)
      (fun θ ↦ evenSineMode l θ * evenSineMode l' θ) :=
    ((isEvenCosineSeries_trigMode_mul_trigMode 1 (f := 2 * l + 2) (f' := 2 * l' + 2)
      (by omega)).mono (E := l + l' + 2) (by omega)).congr fun θ ↦ by
        simp only [evenSineMode, trigMode_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  exact (hser.integral_mul_sin_eq_rule (N := 2 * (l + l' + 1)) (by omega) (by omega)).trans
    (sum_quarterSinWeight_mul_columnAngular_mul (L := l + l' + 1) (P := 2 * (l + l' + 1))
      (by omega) le_rfl 2 ⟨l, by omega⟩ ⟨l', by omega⟩)

end NavierStokes.SpectralProfile.Eigenpair
