/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SpectralBlocksFamily

/-!
# The approximation statement for one block field, and combinations of block fields

## Motivation

The spectral bound of a block of rows is reduced to a statement about one field of the block:
it has an approximant with a weak gradient whose error is at most a spectral number times the
squared norm of the field. This module states it and proves the facts that let it be applied
to a combination of rows: such a combination is again a block field, and block fields are
measurable. It serves the analogue with fractional dissipation, in the spectral clauses of the
cell certificate (question `unforced`).

## The idea

A block field of a block `g` is, almost everywhere, a sum over the two solids of the block of
`∑_c (∑_t trigMode t (m θ) · A(r, z)) · frameVector c`, where the profiles `A` are polynomials
in `r` and `z` of degree at most the degree of the block (and the radial and angular profiles
are divisible by `r` for a block on the axis). A real combination of block fields of the same
block is a block field: the profiles are combined with the same coefficients. The radial
coordinate is continuous, the angle and the frame vectors are measurable and the solids are
measurable sets, so a block field is almost everywhere strongly measurable; if its `L²` norm
is one, it is in `L²`.

## Main results

* **definition** `Breakdown.CellCert.Spectral.FieldWitnessStatement`: for spectral data,
  `λ > 0`, a row `a` and a block field `φ` in `L²` of the block of `a`, there are `ψ` in `L²`
  and its weak gradient `Dψ`, with `|Dψ|²` integrable, `ModeGradient` for `Dψ` and `ModeField`
  for `φ - ψ`, such that `∫ |φ - ψ|² + λ⁻¹ ∫ |Dψ|² ≤ blockInner · ∫ |φ|²`.
* **definition** `Breakdown.CellCert.Spectral.blockInner`: the spectral number of a block at
  `λ`. On the axis it is `axisUpper(q, λ (R - R₀)²) + intervalUpper(q, λ h²/4)`. Off the axis it
  is `(R/R₀) (intervalUpper(q, λ (R - R₀)²/4) + intervalUpper(q, λ h²/4) + ratioFn λ μ)` with
  `μ = (m + 1)²/R₀²`. Here `R₀ < R` are the radii, `h` the height, `q` the degree and `m` the
  mode of the block.
* **general lemma** `Breakdown.CellCert.Spectral.Internal.SpectralBlocksField.comb_blockField`: a
  finite real combination of fields that are block fields of `g` whenever their coefficient is
  not zero is a block field of `g`.
* **general lemma** `Breakdown.CellCert.Spectral.Internal.SpectralBlocksField.twoVar_comb`,
  `Breakdown.CellCert.Spectral.Internal.SpectralBlocksField.twoVar_continuous`: the value of a
  combination of polynomials in two variables, and the continuity of the value in `(r, z)`.
* **general lemma** `Breakdown.CellCert.Spectral.blockField_meas` (in
  `NavierStokes.Unforced.FracCell.SpectralDefs`),
  `Breakdown.CellCert.Spectral.Internal.SpectralBlocksField.row_memLp`: a block field is almost
  everywhere strongly measurable; a block field with `∫ |φ|² = 1` is in `L²`.

The module has 6 further lemmas on the continuity and measurability of the coordinates, of the
frame and of the solids. One further lemma is not listed.

## Relations

`Breakdown.CellCert.Spectral.IsBlockField` is defined in
`NavierStokes.Unforced.FracCell.SpectralDefs`, the two classes in
`NavierStokes.Unforced.FracCell.SpectralBlocksFamily`.
`NavierStokes.Unforced.FracCell.FieldWitness` proves `FieldWitnessStatement` from core
statements; `NavierStokes.Unforced.FracCell.BlockLocal` applies it to the block parts of a
combination of rows.

## What stays open

`FieldWitnessStatement` is stated here and not proved here.
-/

@[expose] public section

open MeasureTheory Polynomial

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

open SteadyCert

def blockInner (sd : SpectralData) (β : ℕ) (lam : ℝ) : ℝ :=
  if (sd.block β).onAxis then
    sd.axisUpper (sd.block β).degree (lam * ((sd.block β).outerRadius - (sd.block β).innerRadius) ^ 2)
      + sd.intervalUpper (sd.block β).degree
          (lam * ((sd.block β).upperHeight - (sd.block β).lowerHeight) ^ 2 / 4)
  else
    (sd.block β).outerRadius / (sd.block β).innerRadius
      * (sd.intervalUpper (sd.block β).degree
            (lam * ((sd.block β).outerRadius - (sd.block β).innerRadius) ^ 2 / 4)
        + sd.intervalUpper (sd.block β).degree
            (lam * ((sd.block β).upperHeight - (sd.block β).lowerHeight) ^ 2 / 4)
        + ratioFn lam (((sd.block β).mode + 1 : ℝ) ^ 2 / (sd.block β).innerRadius ^ 2))

def FieldWitnessStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (sd : SpectralData), IsSpectralData c sd →
    ∀ lam : ℝ, 0 < lam → ∀ a : Fin N, ∀ φ : Space → Space, IsBlockField (sd.block (c.blockIndex a)) φ →
      MemLp φ 2 volume →
      ∃ (ψ : Space → Space) (Dψ : Space → (Space →L[ℝ] Space)),
        MemLp ψ 2 volume ∧ AEStronglyMeasurable Dψ volume ∧ Integrable (fun y => entrySq (Dψ y)) ∧
        IsWeakGradientOf ψ Dψ ∧ ModeGradient (sd.block (c.blockIndex a)) Dψ ∧
        ModeField (sd.block (c.blockIndex a)) (fun y => φ y - ψ y) ∧
        (∫ y, ‖φ y - ψ y‖ ^ 2) + (1 / lam) * ∫ y, entrySq (Dψ y)
          ≤ blockInner sd (c.blockIndex a) lam * ∫ y, ‖φ y‖ ^ 2

namespace Internal.SpectralBlocksField

theorem twoVar_comb {ι : Type*} (s : Finset ι) (w : ι → ℝ) (A : ι → ℝ[X][X]) (r z : ℝ) :
    twoVarEval (∑ b ∈ s, C (C (w b)) * A b) r z = ∑ b ∈ s, w b * twoVarEval (A b) r z := by
  simp [twoVarEval, Polynomial.map_sum, Polynomial.eval_finsetSum]

theorem twoVar_continuous (P : ℝ[X][X]) : Continuous (Function.uncurry (twoVarEval P)) := by
  have h : Function.uncurry (twoVarEval P) = fun q : ℝ × ℝ =>
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).eval q.2 * q.1 ^ i := by
    funext q
    simp only [Function.uncurry, twoVarEval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    rfl
  rw [h]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((P.coeff i).continuous.comp continuous_snd).mul (continuous_fst.pow i)


theorem comb_blockField {N : ℕ} (g : CellBlock) (w : Fin N → ℝ) (F : Fin N → Space → Space)
    (hF : ∀ b, w b ≠ 0 → IsBlockField g (F b)) : IsBlockField g (fun y => ∑ b, w b • F b y) := by
  classical
  have hex : ∀ b, ∃ A : Fin 2 → Fin 3 → Fin 2 → ℝ[X][X],
      (∀ s c t, (A s c t).natDegree ≤ g.degree ∧ ∀ j, ((A s c t).coeff j).natDegree ≤ g.degree) ∧
      (g.onAxis = true → ∀ s t, X ∣ A s 0 t ∧ X ∣ A s 1 t) ∧
      (∀ᵐ y ∂volume, w b ≠ 0 → F b y = ∑ s : Fin 2, Set.indicator (cellSolid g s)
        (fun v => ∑ c : Fin 3, (∑ t : Fin 2, trigMode t (g.mode * angleCoord v)
          * twoVarEval (A s c t) (radialCoord v) (v 2)) • frameVector c v) y) := by
    intro b
    by_cases hb : w b = 0
    · exact ⟨fun _ _ _ => 0, fun _ _ _ => by simp, fun _ _ _ => by simp,
        Filter.Eventually.of_forall fun _ h => absurd hb h⟩
    · obtain ⟨A, h1, h2, h3⟩ := hF b hb
      exact ⟨A, h1, h2, h3.mono fun _ hy _ => hy⟩
  choose A hA1 hA2 hA3 using hex
  refine ⟨fun s c t => ∑ b, C (C (w b)) * A b s c t, fun s c t => ⟨?_, fun j => ?_⟩, ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun b _ => (natDegree_C_mul_le _ _).trans (hA1 b s c t).1
  · rw [finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    rw [coeff_C_mul]
    exact (natDegree_C_mul_le _ _).trans ((hA1 b s c t).2 j)
  · intro hax s t
    exact ⟨Finset.dvd_sum fun b _ => dvd_mul_of_dvd_right (hA2 b hax s t).1 _,
      Finset.dvd_sum fun b _ => dvd_mul_of_dvd_right (hA2 b hax s t).2 _⟩
  · filter_upwards [ae_all_iff.2 hA3] with y hy
    have e1 : ∑ b, w b • F b y = ∑ b, w b • ∑ s : Fin 2, Set.indicator (cellSolid g s)
        (fun v => ∑ c : Fin 3, (∑ t : Fin 2, trigMode t (g.mode * angleCoord v)
          * twoVarEval (A b s c t) (radialCoord v) (v 2)) • frameVector c v) y := by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : w b = 0
      · simp [hb]
      · rw [hy b hb]
    simp only [] at e1 ⊢
    rw [e1]
    simp only [twoVar_comb, Set.indicator_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by ring
    · simp

theorem row_memLp {g : CellBlock} {φ : Space → Space} (h : IsBlockField g φ) (hn : l2Pair φ φ = 1) :
    MemLp φ 2 volume := by
  have hm : AEStronglyMeasurable φ volume := blockField_meas h
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have e : l2Pair φ φ = ∫ y, ‖φ y‖ ^ 2 := by
    unfold l2Pair
    simp_rw [real_inner_self_eq_norm_sq]
  refine Integrable.of_integral_ne_zero ?_
  rw [← e, hn]
  norm_num

end Internal.SpectralBlocksField

end Spectral

end CellCert

end Breakdown
