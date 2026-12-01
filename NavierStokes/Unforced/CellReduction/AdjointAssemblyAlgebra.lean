/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.AdjointAssemblyBasics
public import NavierStokes.Unforced.CellReduction.AdjointStatements
public import NavierStokes.Unforced.Cert.StatementLemmas

/-!
# Algebra for the adjoint defect: the split of the adjoint transport and of matrix pairings

If the profile splits as `W = c + Σ_{i ∈ E} qᵢ bᵢ + e` with differentiable pieces and the inverse
period as `1/P = 1/P₀ + Σᵢ qᵢ rateᵢ`, the adjoint transport of `ζ` splits too.
`Breakdown.AdjointDefect.Internal.transport_split` states it: the transport at `(P, W)` is the
transport at `(P₀, c)` plus the shifts of `ζ` by `qᵢ bᵢ` and by `e`, minus multiples of `∂σζ`.
`Breakdown.AdjointDefect.Internal.matrixPairing_pin_split` writes `⟨G, ∇ζ⟩` for the field of an
entry through its pin flux and its pin generators.
`Breakdown.AdjointDefect.adjointDefectBridge_of_parts` uses both.

## Motivation

Which pointwise identities does the assembly of the clause `adjoint_defect` need? This module
proves them: the split of the adjoint transport along a split of the profile and of the inverse
period, and the split of the gradient of an adjoint field into pin flux and pin generators. It
serves the cell chain, in the step from a cell system to an extended certificate
(question `unforced`).

## The idea

The map `(K, z) ↦ Kᵀz` (`transposeApply`) and the matrix pairing `⟨G, K⟩ = Σᵢ ⟨G eᵢ, K eᵢ⟩`
(`matInner`) are linear in `K`. Let `W = c + Σ_{i ∈ E} qᵢ bᵢ + e` and
`1/P = 1/P₀ + Σᵢ qᵢ rateᵢ`. Then the adjoint transport of `ζ` at `(P, W)` is the adjoint
transport at `(P₀, c)`, plus `Σ_{i ∈ E} qᵢ (shift of ζ by bᵢ - rateᵢ ∂σζ)`, plus the shift of
`ζ` by `e`, minus `(Σ_{i ∉ E} qᵢ rateᵢ) ∂σζ`. Here the shift of `ζ` by `δ` is
`(∇δ)ᵀζ - (δ·∇)ζ`. The gradient of the field of an entry is its pin flux plus
`Σ c_l (∇g_l - (∇g_l)ᵀ)` for the generators `g_l` of the pin data; this is the definition of
the pin flux, paired with a matrix. The gradients of the generators take the place of the
pins, the matrix fields of the certificate.

## Main results

* **general lemma** `Breakdown.AdjointDefect.Internal.transport_split`: the split of the adjoint
  transport stated above, for differentiable `c`, `bᵢ` and `e`.
* **general lemma** `Breakdown.AdjointDefect.Internal.matrixPairing_pin_split`: for every entry `r`,
  `⟨G, ∇(r.field)⟩ = ⟨G, r.pinFlux⟩ + Σ_l r.pinCoef l ⟨G, ∇g_l - (∇g_l)ᵀ⟩`.
* **all** `Breakdown.AdjointDefect.Internal.coord_le_bound`: if the entry `r` satisfies
  `AdjointDefectBounded d j r` and `q ∈ d.params`, then `|q i| ≤ r.coordBound i` for every `i`.
* **general lemma** `Breakdown.AdjointDefect.Internal.transposeApply_sum`,
  `Breakdown.AdjointDefect.norm_transposeApply_le` (in
  `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`): `Kᵀz` is linear in `K`, and `‖Kᵀz‖ ≤ 3
  ‖K‖ ‖z‖`.
* **general lemma** `Breakdown.AdjointDefect.Internal.matrixPairing_zero`,
  `Breakdown.norm_unitVector` (in `NavierStokes.Unforced.Space.Coord`): `⟨G, 0⟩ = 0` and `‖eᵢ‖ = 1`.

and 6 further lemmas on the linearity of the two maps.

## Relations

The module uses `NavierStokes.Unforced.CellReduction.AdjointAssemblyBasics` and the definitions
`Breakdown.AdjointDefect.adjointTransport`, `Breakdown.AdjointDefect.advectionShift` and
`Breakdown.AdjointDefect.AdjointDefectEntry` of `NavierStokes.Unforced.CertCell.StatementDefs`.
`Breakdown.AdjointDefect.adjointDefectBridge_of_parts` uses the three first results, and
`NavierStokes.Unforced.CellReduction.AdjointFreeShift` uses the linearity of `Kᵀz`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace AdjointDefect

namespace Internal

theorem transposeApply_add (K₁ K₂ : Space →L[ℝ] Space) (z : Space) :
    transposeApply (K₁ + K₂) z = transposeApply K₁ z + transposeApply K₂ z := by
  simp only [transposeApply, add_apply, inner_add_left, add_smul, Finset.sum_add_distrib]

theorem transposeApply_smul (c : ℝ) (K : Space →L[ℝ] Space) (z : Space) :
    transposeApply (c • K) z = c • transposeApply K z := by
  simp only [transposeApply, smul_apply, real_inner_smul_left, Finset.smul_sum, smul_smul]

theorem transposeApply_zero (z : Space) : transposeApply 0 z = 0 := by
  simp [transposeApply]

theorem transposeApply_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (K : ι → Space →L[ℝ] Space) (z : Space) :
    transposeApply (∑ i ∈ s, c i • K i) z = ∑ i ∈ s, c i • transposeApply (K i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [transposeApply_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, transposeApply_add, transposeApply_smul, ih]

/-- If `W = c + Σ_{i ∈ E} qᵢ bᵢ + e` with `c`, `bᵢ` and `e` differentiable in `y`, and
`1/P = 1/Pc + Σᵢ qᵢ rateᵢ`, the adjoint transport of `ζ` splits. At every `(σ, y)`,
`adjointTransport P W ζ` equals `adjointTransport Pc c ζ + Σ_{i ∈ E} qᵢ (advectionShift bᵢ ζ - rateᵢ
∂σζ) + advectionShift e ζ - (Σ_{i ∉ E} qᵢ rateᵢ) ∂σζ`. -/
theorem transport_split {k : ℕ} (P Pc : ℝ) (rate q : Fin k → ℝ) (E : Finset (Fin k))
    (W c e ζ : ℝ → Space → Space) (b : Fin k → ℝ → Space → Space)
    (hP : 1 / P = 1 / Pc + ∑ i, q i * rate i)
    (hW : ∀ σ y, W σ y = c σ y + (∑ i ∈ E, q i • b i σ y) + e σ y)
    (hc : ∀ σ y, DifferentiableAt ℝ (c σ) y) (hb : ∀ i ∈ E, ∀ σ y, DifferentiableAt ℝ (b i σ) y)
    (he : ∀ σ y, DifferentiableAt ℝ (e σ) y) (σ : ℝ) (y : Space) :
    adjointTransport P W ζ σ y = adjointTransport Pc c ζ σ y
      + (∑ i ∈ E, q i • (advectionShift (b i) ζ σ y - rate i • timeDerivative ζ σ y))
      + advectionShift e ζ σ y - (∑ i ∈ Eᶜ, q i * rate i) • timeDerivative ζ σ y := by
  have hWf : W σ = fun y => c σ y + (∑ i ∈ E, q i • b i σ y) + e σ y := funext (hW σ)
  have hd : fderiv ℝ (W σ) y = fderiv ℝ (c σ) y + (∑ i ∈ E, q i • fderiv ℝ (b i σ) y) + fderiv ℝ (e σ) y := by
    rw [hWf]
    have H := (((hc σ y).hasFDerivAt.add (HasFDerivAt.sum (u := E) fun i hi =>
      ((hb i hi σ y).hasFDerivAt.const_smul (q i)))).add (he σ y).hasFDerivAt)
    have hfun : (c σ + (∑ i ∈ E, q i • b i σ) + e σ) = fun y => c σ y + (∑ i ∈ E, q i • b i σ y) + e σ y := by
      funext x
      simp [Finset.sum_apply]
    rw [hfun] at H
    exact H.fderiv
  have hsplit : (∑ i, q i * rate i) = (∑ i ∈ E, q i * rate i) + ∑ i ∈ Eᶜ, q i * rate i :=
    (Finset.sum_add_sum_compl E _).symm
  have hfit : (∑ i ∈ E, q i • (advectionShift (b i) ζ σ y - rate i • timeDerivative ζ σ y)) =
      (∑ i ∈ E, q i • transposeApply (fderiv ℝ (b i σ) y) (ζ σ y))
        - (∑ i ∈ E, q i • fderiv ℝ (ζ σ) y (b i σ y)) - (∑ i ∈ E, q i * rate i) • timeDerivative ζ σ y := by
    simp only [advectionShift, smul_sub, Finset.sum_sub_distrib, smul_smul, Finset.sum_smul]
  rw [hfit]
  simp only [adjointTransport, advectionShift, hd, hP, hsplit, transposeApply_add, transposeApply_sum,
    hW σ y, map_add, map_sum, map_smul]
  module

/-- If the entry `r` satisfies `AdjointDefectBounded d j r` and `q ∈ d.params`, then
`|q i| ≤ r.coordBound i` for every `i`. -/
theorem coord_le_bound {k : ℕ} (d : ExtendedCertificateData k) (j : Fin k) (r : AdjointDefectEntry k)
    (hcert : AdjointDefectBounded d j r) {q : Fin k → ℝ} (hq : q ∈ d.params) (i : Fin k) :
    |q i| ≤ r.coordBound i := by
  classical
  by_cases hi : i ∈ d.adjointSet
  · exact (hq.1 i hi).trans (hcert.coordBound_adjoint i hi)
  · have hic : i ∈ d.adjointSetᶜ := Finset.mem_compl.2 hi
    obtain ⟨hs, hR⟩ := hcert.coordBound_stiff i hic
    have h1 : (d.scale i * q i) ^ 2 ≤ d.stiffRadius ^ 2 :=
      (Finset.single_le_sum (f := fun j => (d.scale j * q j) ^ 2) (fun j _ => sq_nonneg _) hic).trans hq.2
    have h2 : |d.scale i * q i| ≤ |d.stiffRadius| := sq_le_sq.1 h1
    rw [abs_mul] at h2
    have hpos : 0 < |d.scale i| := abs_pos.2 hs
    exact le_of_mul_le_mul_left (h2.trans hR) hpos

theorem matrixPairing_add (G K M : Space →L[ℝ] Space) : matInner G (K + M) = matInner G K + matInner G M := by
  simp only [matInner, add_apply, inner_add_right, Finset.sum_add_distrib]

theorem matrixPairing_zero (G : Space →L[ℝ] Space) : matInner G 0 = 0 := by
  simp [matInner]

theorem matrixPairing_sum {ι : Type*} (s : Finset ι) (G : Space →L[ℝ] Space) (c : ι → ℝ) (K : ι → Space →L[ℝ] Space) :
    matInner G (∑ i ∈ s, c i • K i) = ∑ i ∈ s, c i * matInner G (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrixPairing_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, matrixPairing_add, matrixPairing_smul, ih]

/-- For every entry `r` and every matrix `G`, `⟨G, ∇(r.field)⟩ = ⟨G, r.pinFlux⟩ + Σ_l r.pinCoef l
⟨G, ∇g_l - (∇g_l)ᵀ⟩` at every `(σ, y)`. Here `g_l = r.pins.generator l` and `⟨·, ·⟩` is the matrix
pairing `matInner`. -/
theorem matrixPairing_pin_split {k : ℕ} (r : AdjointDefectEntry k) (G : Space →L[ℝ] Space) (σ : ℝ) (y : Space) :
    matInner G (fderiv ℝ (r.field σ) y) = matInner G (r.pinFlux σ y)
      + ∑ l, r.pinCoef l * matInner G (fderiv ℝ (r.pins.generator l σ) y
        - ContinuousLinearMap.adjoint (fderiv ℝ (r.pins.generator l σ) y)) := by
  rw [← matrixPairing_sum, ← matrixPairing_add]
  congr 1
  simp [AdjointDefectEntry.pinFlux]

end Internal

end AdjointDefect

end Breakdown
