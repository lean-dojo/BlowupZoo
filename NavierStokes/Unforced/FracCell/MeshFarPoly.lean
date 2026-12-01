/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.MeshFarSt
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis

/-!
# Coefficients of polynomials in the cell basis vanish above their degree

## Motivation

The far part of the cell form involves only coefficients of degree above a threshold. Parts of
the coupling fields are polynomials of lower degree, and they should not contribute. This
module proves that. It serves the analogue with fractional dissipation (question `unforced`),
and the cell layer of the unforced chain reaches it too.

## The idea

The radial polynomial of degree `j` of `CellBases` is orthogonal, for the weight `lineWeight`,
to the radial polynomials of lower degree, and it has a nonzero leading coefficient. By
induction it is orthogonal to the monomials `rⁱ` with `i < j`. The same holds in `z`. A function
of `polyFn D D` is a sum of products `rⁱ zᵐ` with `i, m ≤ D`, and the coefficient `(j, l)` is a
product of a radial and a height integral. If `D < max j l`, one of the two factors is zero.

## Main results

* **general lemma** `Breakdown.CellCert.CellAnalysis.MeshFarPolyInternal.radial_orth`,
  `Breakdown.CellCert.CellAnalysis.MeshFarPolyInternal.height_orth`: for cell bases and `i < j`,
  the integral of `lineWeight(r) radialPoly j r rⁱ` over `[r₁, r₂]` is zero, and so is the
  integral of `heightPoly j z zⁱ` over `[z₁, z₂]`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.MeshFarPolyInternal.coef_poly_far`: for `P` in
  `polyFn D D` and `D < max j l`, `B.coef K P j l = 0`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.MeshFarPolyInternal.coef_add_poly`: under the
  same hypotheses, `B.coef K (G + P) j l = B.coef K G j l` for every `G`.

There are 4 further lemmas: the continuity of `lineWeight`, of the basis polynomials and of
the functions of `polyFn D D`.

## Relations

The lemmas use the orthonormality clauses of `Breakdown.CellCert.CellAnalysis.IsCellBases`.
They are used by
`NavierStokes.Unforced.FracCell.MeshFarCoef`, `NavierStokes.Unforced.FracCell.MeshFarCoefEnergy`,
`NavierStokes.Unforced.FracCell.MeshFarRegular`,
`NavierStokes.Unforced.FracCell.SharpEnergyStrainIdentity` and
`NavierStokes.Unforced.FracCell.SharpEnergyVorticityIdentity`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

namespace MeshFarPolyInternal

theorem radial_orth (K : CellBox) (B : CellBases) (hB : IsCellBases K B) :
    ∀ i j : ℕ, i < j → ∫ r in Set.Icc K.r₁ K.r₂, K.lineWeight r * B.radialPoly j r * r ^ i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro j hij
    have hC := hB.radial_leading i
    have hw := lineWeight_cont K
    have hpj := radialPoly_continuous B j
    have hpt : ∀ r, r ^ i = (1 / B.radialCoef i i) * B.radialPoly i r
        - ∑ t ∈ Finset.range i, (B.radialCoef i t / B.radialCoef i i) * r ^ t := by
      intro r
      have hC0 : B.radialCoef i i ≠ 0 := hC.ne'
      unfold CellBases.radialPoly
      rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
      have e : ∑ t ∈ Finset.range i, 1 / B.radialCoef i i * (B.radialCoef i t * r ^ t)
          = ∑ t ∈ Finset.range i, B.radialCoef i t / B.radialCoef i i * r ^ t :=
        Finset.sum_congr rfl (fun t _ => by ring)
      rw [e, add_sub_cancel_left]
      field_simp
    have hint : ∀ r, K.lineWeight r * B.radialPoly j r * r ^ i =
        (1 / B.radialCoef i i) * (K.lineWeight r * B.radialPoly j r * B.radialPoly i r)
          - ∑ t ∈ Finset.range i, (B.radialCoef i t / B.radialCoef i i) * (K.lineWeight r * B.radialPoly j r * r ^ t) := by
      intro r
      rw [hpt r, mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl (fun t _ => by ring)
    simp_rw [hint]
    rw [integral_sub, integral_finsetSum, integral_const_mul]
    · rw [hB.radial_orthonormal j i, ite_eq_right (by omega), mul_zero, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero (fun t ht => ?_)
      rw [integral_const_mul, ih t (by simp at ht; omega) j (by simp at ht; omega), mul_zero]
    · intro t _
      exact ((continuous_const.mul ((hw.mul hpj).mul (continuous_pow t)))).integrableOn_Icc
    · exact (continuous_const.mul ((hw.mul hpj).mul (radialPoly_continuous B i))).integrableOn_Icc
    · exact (continuous_finsetSum _ (fun t _ => continuous_const.mul ((hw.mul hpj).mul (continuous_pow t)))).integrableOn_Icc

theorem height_orth (K : CellBox) (B : CellBases) (hB : IsCellBases K B) :
    ∀ i j : ℕ, i < j → ∫ z in Set.Icc K.z₁ K.z₂, B.heightPoly j z * z ^ i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro j hij
    have hC := hB.height_leading i
    have hpj := heightPoly_continuous B j
    have hpt : ∀ r, r ^ i = (1 / B.heightCoef i i) * B.heightPoly i r
        - ∑ t ∈ Finset.range i, (B.heightCoef i t / B.heightCoef i i) * r ^ t := by
      intro r
      have hC0 : B.heightCoef i i ≠ 0 := hC.ne'
      unfold CellBases.heightPoly
      rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
      have e : ∑ t ∈ Finset.range i, 1 / B.heightCoef i i * (B.heightCoef i t * r ^ t)
          = ∑ t ∈ Finset.range i, B.heightCoef i t / B.heightCoef i i * r ^ t :=
        Finset.sum_congr rfl (fun t _ => by ring)
      rw [e, add_sub_cancel_left]
      field_simp
    have hint : ∀ r, B.heightPoly j r * r ^ i =
        (1 / B.heightCoef i i) * (B.heightPoly j r * B.heightPoly i r)
          - ∑ t ∈ Finset.range i, (B.heightCoef i t / B.heightCoef i i) * (B.heightPoly j r * r ^ t) := by
      intro r
      rw [hpt r, mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl (fun t _ => by ring)
    simp_rw [hint]
    rw [integral_sub, integral_finsetSum, integral_const_mul]
    · rw [hB.height_orthonormal j i, ite_eq_right (by omega), mul_zero, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero (fun t ht => ?_)
      rw [integral_const_mul, ih t (by simp at ht; omega) j (by simp at ht; omega), mul_zero]
    · intro t _
      exact ((continuous_const.mul (hpj.mul (continuous_pow t)))).integrableOn_Icc
    · exact (continuous_const.mul (hpj.mul (heightPoly_continuous B i))).integrableOn_Icc
    · exact (continuous_finsetSum _ (fun t _ => continuous_const.mul (hpj.mul (continuous_pow t)))).integrableOn_Icc

theorem poly_continuous (D : ℕ) (P : ℝ × ℝ → ℂ) (hP : P ∈ polyFn D D) : Continuous P := by
  obtain ⟨cf, hcf⟩ := hP
  rw [show P = fun p => ∑ a, ∑ b, cf a b * ((p.1 : ℂ) ^ (a : ℕ)) * ((p.2 : ℂ) ^ (b : ℕ)) from funext hcf]
  fun_prop

/-- For cell bases `B` of `K`, a polynomial `P` in `polyFn D D` has no basis coefficients beyond the
degree `D`: `B.coef K P j l = 0` when `D < max j l`. -/
theorem coef_poly_far (K : CellBox) (B : CellBases) (hB : IsCellBases K B) (D : ℕ) (P : ℝ × ℝ → ℂ)
    (hP : P ∈ polyFn D D) (j l : ℕ) (hjl : D < max j l) : B.coef K P j l = 0 := by
  obtain ⟨cf, hcf⟩ := hP
  have hw := lineWeight_cont K
  have hpj := radialPoly_continuous B j
  have hql := heightPoly_continuous B l
  have hcomp : IsCompact K.rect := isCompact_Icc.prod isCompact_Icc
  unfold CellBases.coef
  have hfun : ∀ p : ℝ × ℝ, (K.lineWeight p.1 : ℂ) * P p * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)
      = ∑ a : Fin (D + 1), ∑ b : Fin (D + 1), cf a b *
        (((K.lineWeight p.1 * B.radialPoly j p.1 * p.1 ^ (a : ℕ) : ℝ) : ℂ)
          * ((B.heightPoly l p.2 * p.2 ^ (b : ℕ) : ℝ) : ℂ)) := by
    intro p
    rw [hcf p, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    push_cast
    ring
  simp_rw [hfun]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero (fun b _ => ?_)
      rw [integral_const_mul]
      have hprod : ∫ p in K.rect, (((K.lineWeight p.1 * B.radialPoly j p.1 * p.1 ^ (a : ℕ) : ℝ) : ℂ)
          * ((B.heightPoly l p.2 * p.2 ^ (b : ℕ) : ℝ) : ℂ))
          = (∫ r in Set.Icc K.r₁ K.r₂, ((K.lineWeight r * B.radialPoly j r * r ^ (a : ℕ) : ℝ) : ℂ))
            * ∫ z in Set.Icc K.z₁ K.z₂, ((B.heightPoly l z * z ^ (b : ℕ) : ℝ) : ℂ) := by
        unfold CellBox.rect
        rw [Measure.volume_eq_prod]
        exact setIntegral_prod_mul (fun r => ((K.lineWeight r * B.radialPoly j r * r ^ (a : ℕ) : ℝ) : ℂ))
          (fun z => ((B.heightPoly l z * z ^ (b : ℕ) : ℝ) : ℂ)) _ _
      rw [hprod, integral_complex_ofReal, integral_complex_ofReal]
      rcases lt_max_iff.mp hjl with h | h
      · rw [radial_orth K B hB a j (by omega)]
        simp
      · rw [height_orth K B hB b l (by omega)]
        simp
    · intro b _
      exact (ContinuousOn.integrableOn_compact hcomp (Continuous.continuousOn (by fun_prop)))
  · intro a _
    exact (ContinuousOn.integrableOn_compact hcomp (Continuous.continuousOn (by fun_prop)))

/-- For cell bases `B` of `K`, adding a polynomial `P` in `polyFn D D` does not change the basis
coefficients beyond the degree `D`. That is, `B.coef K (fun p => G p + P p) j l = B.coef K G j l`
for every `G`, when `D < max j l`. -/
theorem coef_add_poly (K : CellBox) (B : CellBases) (hB : IsCellBases K B) (D : ℕ) (G P : ℝ × ℝ → ℂ)
    (hP : P ∈ polyFn D D) (j l : ℕ) (hjl : D < max j l) :
    B.coef K (fun p => G p + P p) j l = B.coef K G j l := by
  have h0 := coef_poly_far K B hB D P hP j l hjl
  have hw := lineWeight_cont K
  have hpj := radialPoly_continuous B j
  have hql := heightPoly_continuous B l
  have hPc := poly_continuous D P hP
  have hcomp : IsCompact K.rect := isCompact_Icc.prod isCompact_Icc
  unfold CellBases.coef at h0 ⊢
  have hIP : IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * P p * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ))
      K.rect := ContinuousOn.integrableOn_compact hcomp (Continuous.continuousOn (by fun_prop))
  have hsplit : ∀ p : ℝ × ℝ, (K.lineWeight p.1 : ℂ) * (G p + P p) * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)
      = (K.lineWeight p.1 : ℂ) * G p * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)
        + (K.lineWeight p.1 : ℂ) * P p * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ) := fun p => by ring
  simp_rw [hsplit]
  by_cases hG : IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * G p * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ))
      K.rect
  · rw [integral_add hG hIP, h0, add_zero]
  · have hS : ¬ IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * G p * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)
        + (K.lineWeight p.1 : ℂ) * P p * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)) K.rect := by
      intro h'
      apply hG
      convert h'.sub hIP using 1
      funext p
      simp
    rw [integral_undef hS, integral_undef hG]

end MeshFarPolyInternal

end CellAnalysis

end CellCert

end Breakdown
