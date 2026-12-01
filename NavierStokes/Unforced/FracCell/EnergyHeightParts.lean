/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.EnergyHeightProj
public import NavierStokes.Unforced.FracCell.EnergyRadialPairing
public import PDE.Analysis.LinearAlgebra.Matrix

/-!
# Weak pairs in the height, and a test supremum as a quadratic form

The supremum over test polynomials `P` of `|∫ m g conj P|² / ∫ m |P|²` is `b* Γ⁻¹ b`, with `b` the
pairings of `g` with the monomials and `Γ` their Gram matrix for the weight `m`.
`Breakdown.CellCert.CellEnergy.HeightParts.testSup_polyFn` proves this for continuous `m`,
nonnegative on the rectangle of a cell and positive inside, with `b` given by rows applied to a
vector `u`. The file also defines `Breakdown.CellCert.CellEnergy.HeightWeakPair`: a pair `(F, dF)`
that can be integrated by parts in `z` on the rectangle.
`NavierStokes.Unforced.FracCell.EnergyHeight` uses both.

## Motivation

The height part of the energy of a cell uses two facts. A gradient mode and its height
derivative mode can be integrated by parts in `z` on the rectangle. And a supremum over test
polynomials is a quadratic form in the pairings with the monomials. This module states the
first as a definition and proves the second. It serves the analogue with fractional
dissipation, in the bound of one cell; the cell layer of the unforced equations also reaches
it (question `unforced`).

## The idea

A pair `(F, dF)` of functions on the half plane is a weak pair in the height on a cell if
`F` and `dF` are integrable against products `t(r) s(z)` of continuous functions, and
`∫ t s dF = -∫ t s' F` when `s` is continuously differentiable and vanishes at `z₁` and
`z₂`. On a cell that touches the axis the function `t` must be `r` times a continuous
function. The test supremum of `g` over a set `V` of test functions with weight `m` is
`sup_{P ∈ V} |∫ m g conj P|² / ∫ m |P|²`. For `V` the polynomials of degree at most `d` in `r`
and `d'` in `z`, write `P = ∑ cᵢ · monomialᵢ`. The supremum of `|c* b|² / (c* Γ c)` over `c`
is `b* Γ⁻¹ b`, where `Γ` is the Gram matrix of the monomials for the weight `m` and `b` the
vector of the pairings of `g` with the monomials. The Gram matrix is positive definite when
`m` is continuous, nonnegative on the rectangle and positive in its interior.

## Main results

* **definition** `Breakdown.CellCert.CellEnergy.HeightWeakPair`: the weak pair in the height
  described above.
* **definition** `Breakdown.CellCert.CellEnergy.HeightModeWeakStatement`: for a field of
  second order, every cell box, every mode and all components, the gradient mode and its
  height derivative mode form a weak pair in the height.
* **general lemma** `Breakdown.CellCert.CellEnergy.HeightParts.testSup_polyFn`: if the rows applied
  to `u` give the pairings `∫ m g · monomial`, then the test supremum of `g` over the polynomials of
  degree at most `(d, d')` equals the value at `u` of the matrix built from the rows and the inverse
  Gram matrix.

## Relations

The proof uses `PDE.Analysis.sSup_norm_sq_dotProduct_div_eq_inv`,
`Breakdown.CellCert.CellEnergy.RadialForm.pairing_pos` and
`Breakdown.CellCert.CellEnergy.RadialForm.monomial_indep`. The test supremum
`Breakdown.CellCert.CellAnalysis.CellBox.testSupremum` is defined in
`NavierStokes.Unforced.FracCell.CellDataDefs`. The lemma is used by
`NavierStokes.Unforced.FracCell.EnergyHeight`, `NavierStokes.Unforced.FracCell.EnergyRadialParts`,
`NavierStokes.Unforced.CertCell.LocalComponentHeight` and
`NavierStokes.Unforced.CertCell.LocalRadialPieces`. The statement on the modes is proved in
`NavierStokes.Unforced.FracCell.HeightModeWeak`.

## What stays open

Nothing for the lemma: it is proved as stated. The statement on the modes is only defined
here.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown.CellCert.CellEnergy

open CellAnalysis CellFormula SteadyCert Assembly

/-- A pair `(F, dF)` of functions on the half plane that can be integrated by parts in `z` on the
rectangle of the cell box `K`. `F` and `dF` are integrable against products `t(r) s(z)` of
continuous functions, and `∫ t s dF = -∫ t s' F` when `s` is `C¹` and vanishes at the two heights of
the box. On a box that touches the axis, `t` must be `r` times a continuous function. -/
def HeightWeakPair (K : CellBox) (F dF : ℝ × ℝ → ℂ) : Prop :=
  ∀ (t s : ℝ → ℝ), Continuous t → Continuous s →
    (0 < K.r₁ ∨ ∃ t₀ : ℝ → ℝ, Continuous t₀ ∧ ∀ r, t r = r * t₀ r) →
    IntegrableOn (fun p : ℝ × ℝ => ((t p.1 * s p.2 : ℝ) : ℂ) * F p) K.rect ∧
    IntegrableOn (fun p : ℝ × ℝ => ((t p.1 * s p.2 : ℝ) : ℂ) * dF p) K.rect ∧
    (ContDiff ℝ 1 s → s K.z₁ = 0 → s K.z₂ = 0 →
      ∫ p in K.rect, ((t p.1 * s p.2 : ℝ) : ℂ) * dF p =
        -∫ p in K.rect, ((t p.1 * deriv s p.2 : ℝ) : ℂ) * F p)

def HeightModeWeakStatement : Prop :=
  ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
    ∀ K : CellBox, IsCellBox K → ∀ (n : ℤ) (a b : Fin 3),
      HeightWeakPair K (gradMode m n G a b) (heightGradMode m n H a b)

namespace HeightParts

variable {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}

/-- The test supremum of `g` over the polynomials of degree at most `(d, d')` is a quadratic form in
the pairings of `g` with the monomials. If the rows applied to `u` give the pairings
`∫ m g · monomial` over the rectangle of a valid cell box `K`, then
`K.testSupremum m (polyFn d d') g` equals the value at `u` of the matrix `testSupForm` built from
the rows and the inverse Gram matrix of the monomials for the weight `m`. It assumes `m` continuous,
nonnegative on the rectangle and positive in its interior, and integrable pairings. -/
theorem testSup_polyFn (K : CellBox) (hK : IsCellBox K) (m : ℝ × ℝ → ℝ) (hmc : Continuous m)
    (hm0 : ∀ p ∈ K.rect, 0 ≤ m p) (hmpos : ∀ p ∈ Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂, 0 < m p)
    (d d' : ℕ) (g : ℝ × ℝ → ℂ) (rows : Fin (d + 1) × Fin (d' + 1) → D → ℂ) (u : D → ℂ)
    (hg : ∀ i : Fin (d + 1) × Fin (d' + 1),
      IntegrableOn (fun p => (m p : ℂ) * g p * ((monomial i.1 i.2 p : ℝ) : ℂ)) K.rect)
    (hrow : ∀ i : Fin (d + 1) × Fin (d' + 1),
      CellFormula.linForm (rows i) u = ∫ p in K.rect, (m p : ℂ) * g p * ((monomial i.1 i.2 p : ℝ) : ℂ)) :
    K.testSupremum m (polyFn d d') g =
      quadFormValue (testSupForm rows
        (testInnerMatrix K m (fun i : Fin (d + 1) × Fin (d' + 1) => monomial i.1 i.2))) u := by
  classical
  set Pm : Fin (d + 1) × Fin (d' + 1) → ℝ × ℝ → ℝ := fun i => monomial i.1 i.2 with hPm
  set Gm := testInnerMatrix K m Pm with hGm
  set b : Fin (d + 1) × Fin (d' + 1) → ℂ := fun i => CellFormula.linForm (rows i) u with hb
  have hcomp : IsCompact K.rect := isCompact_Icc.prod isCompact_Icc
  have hPc : ∀ i, Continuous (Pm i) := fun i => by
    show Continuous (fun p : ℝ × ℝ => p.1 ^ (i.1 : ℕ) * p.2 ^ (i.2 : ℕ)); fun_prop
  have hint : ∀ i i', IntegrableOn (fun p => m p * Pm i p * Pm i' p) K.rect := fun i i' =>
    ((hmc.mul (hPc i)).mul (hPc i')).continuousOn.integrableOn_compact hcomp
  have hind : ∀ c : Fin (d + 1) × Fin (d' + 1) → ℂ,
      (∀ p ∈ Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂, ∑ i, c i * (Pm i p : ℂ) = 0) → c = 0 := by
    intro c hc
    have h0 := RadialForm.monomial_indep hK.r_order.2 hK.z_order.2 (fun j l => c (j, l)) (fun r hr z hz => by
      have := hc (r, z) ⟨hr, hz⟩
      rw [Fintype.sum_prod_type] at this
      simpa [hPm, monomial, mul_assoc] using this)
    funext i
    exact congrFun (congrFun h0 i.1) i.2
  have hpos := fun c hc => RadialForm.pairing_pos K m Pm hmc hPc hm0 hmpos hind c hc
  have hH := RadialForm.pairing_selfAdj K m Pm
  have hU := isUnit_det_of_star_dotProduct_mulVec_pos Gm hpos
  have key : ∀ c : Fin (d + 1) × Fin (d' + 1) → ℂ,
      K.normSqOn m (fun p => ∑ i, c i * (Pm i p : ℂ)) = (star c ⬝ᵥ (Gm *ᵥ c)).re ∧
      K.pairOn m g (fun p => ∑ i, c i * (Pm i p : ℂ)) = star c ⬝ᵥ b := by
    intro c
    refine ⟨(RadialForm.pairing_value K m Pm hint c).symm, ?_⟩
    unfold CellBox.pairOn
    have h1 : ∀ p, (m p : ℂ) * g p * (starRingEnd ℂ) (∑ i, c i * (Pm i p : ℂ))
        = ∑ i, star (c i) * ((m p : ℂ) * g p * ((Pm i p : ℝ) : ℂ)) := by
      intro p
      simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, RCLike.star_def]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    simp_rw [h1]
    rw [integral_finsetSum _ (fun i _ => (hg i).const_mul _)]
    simp only [dotProduct, hb, hrow, integral_const_mul, Pi.star_apply]
  have hconv : ∀ P ∈ polyFn d d', ∃ c : Fin (d + 1) × Fin (d' + 1) → ℂ, P = fun p => ∑ i, c i * (Pm i p : ℂ) := by
    rintro P ⟨c', hc'⟩
    refine ⟨fun i => c' i.1 i.2, funext fun p => ?_⟩
    rw [hc' p, Fintype.sum_prod_type]
    simp only [hPm, monomial]; push_cast; simp only [mul_assoc]
  have hset : {t | ∃ P ∈ polyFn d d', 0 < K.normSqOn m P ∧ t = ‖K.pairOn m g P‖ ^ 2 / K.normSqOn m P}
      = {t : ℝ | ∃ c : Fin (d + 1) × Fin (d' + 1) → ℂ, 0 < (star c ⬝ᵥ (Gm *ᵥ c)).re ∧
          t = ‖star c ⬝ᵥ b‖ ^ 2 / (star c ⬝ᵥ (Gm *ᵥ c)).re} := by
    ext t; constructor
    · rintro ⟨P, hP, hpos', rfl⟩
      obtain ⟨c, rfl⟩ := hconv P hP
      refine ⟨c, by rw [← (key c).1]; exact hpos', by rw [(key c).1, (key c).2]⟩
    · rintro ⟨c, hpos', rfl⟩
      refine ⟨fun p => ∑ i, c i * (Pm i p : ℂ), ⟨fun j l => c (j, l), fun p => ?_⟩, ?_, ?_⟩
      · show ∑ i, c i * ((Pm i p : ℝ) : ℂ) = _
        rw [Fintype.sum_prod_type]; simp only [hPm, monomial]; push_cast; simp only [mul_assoc]
      · rw [(key c).1]; exact hpos'
      · rw [(key c).1, (key c).2]
  unfold CellBox.testSupremum
  rw [hset, sSup_norm_sq_dotProduct_div_eq_inv Gm hH hpos hU b]
  unfold testSupForm
  rw [RadialForm.value_formOfRows]

end HeightParts

end Breakdown.CellCert.CellEnergy
