/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowProfileDefs
public import NavierStokes.Unforced.CertCell.LocalModeIntegrable
public import NavierStokes.Unforced.FracCell.LowVelocityExpansion
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core

/-!
# The pairing of the low part of the coupling term with a test field, in coefficients

On a cell, the low part of the convection by the profile is `curl (P s) × Wα + Ωα × (P' u)`, with
`P`, `P'` the projections on polynomials of degree `Q` and `Q - 1`.
`Breakdown.CertCell.CellCalculus.Internal.RowCouplingLow.pairing_expand` expands its pairing with a
polynomial test field in the coefficients of `s` and `u`, with the weights `couplingStrainRow` and
`couplingVelocityRow`. It needs `r Wα` to agree off the axis with a continuous function, and `Ωα`
bounded and measurable on the rectangle.
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowResolved` applies it.

## Motivation

The linearized equation contains the convection by the given profile: a term of the form
`(curl v) × W + Ω × v`, with `W` the velocity and `Ω` the vorticity of the profile. In a cell
the low part of this term uses the polynomial projections of the modes of the gradient and
of the velocity. To put the pairing of this term with a polynomial test field into the
finite problem, it must be a linear combination of the coefficients of the modes. This
module proves the expansion. It serves the row expansion of the cell layer: the pairing of
the linearized equation with a test field on one cell (question `unforced`).

## The idea

`lowCoupling K Q Wα Ωα s u` is the vector `curl (P s) × Wα + Ωα × (P' u)`, where `P` and `P'`
are the projections on polynomials of degree `Q` and `Q - 1` in the weighted `L²` space of
the cell. A projection is the sum of the coefficients times the basis
polynomials. Insert this into the pairing `∫ r (...) · conj φ` and exchange sum and
integral: the pairing is the sum over the entries and the basis indices of a coefficient of
`s` times `couplingStrainRow`, plus a coefficient of `u` times `couplingVelocityRow`. The two
rows are integrals of a basis polynomial against the triple products with `Wα`, `Ωα` and
`φ`. The exchange needs integrability: `r Wα` is assumed to agree with a continuous function
away from the axis, and `Ωα` is bounded and measurable on the rectangle.

## Main results

* **all** `Breakdown.CertCell.CellCalculus.Internal.RowCouplingLow.pairing_expand`: for a cell
  box with valid bases, `Q ≥ 1`, functions `s a b` and `u a` that are integrable with the line
  weight, `Wα` with `r Wα` continuous off the axis, `Ωα` bounded and measurable, and every
  polynomial test field `φ`: `rowPairing K (lowCoupling K Q Wα Ωα s u) φ` is the sum of
  `B.coef K (s a b) j l · couplingStrainRow K B Wα φ a b j l` over `j, l ≤ Q` and of
  `B.coef K (u a) j l · couplingVelocityRow K B Ωα φ a j l` over `j, l < Q`.
* **general lemma** `Breakdown.CertCell.CellCalculus.Internal.RowCouplingLow.low_expand`: the
  algebraic identity that rewrites `r ∑ i, (curl P × W + Ω × U)_i φ_i` as a sum over the entries of
  `P` and of `U`, each times a triple product of `W`, `Ω` and `φ`.
* **all** `Breakdown.CertCell.CellCalculus.Internal.RowCouplingLow.coef_lift`: if
  `F = Fc + i Fs` almost everywhere on the rectangle and `Fc`, `Fs` are integrable with the
  line weight, then the coefficients of `F` are those of `Fc` plus `i` times those of `Fs`,
  and `F` is integrable with the line weight.
* **all** `Breakdown.CertCell.CellCalculus.Internal.RowCouplingLow.strain_term_int` and
  `Breakdown.CertCell.CellCalculus.Internal.RowCouplingLow.velocity_term_int`: the integrands
  of the two rows are integrable on the rectangle.

There are 6 further lemmas on compactness, measurability and continuity.

## Relations

The coupling term, the two rows and `rowPairing` are defined in
`NavierStokes.Unforced.CertCell.CellCalculusStatements` and
`NavierStokes.Unforced.CertCell.StatementDefs`. The module imports
`NavierStokes.Unforced.CertCell.RowProfileDefs`,
`NavierStokes.Unforced.CertCell.LocalModeIntegrable` and
`NavierStokes.Unforced.FracCell.LowVelocityExpansion`. The lemmas are used in
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowResolved`,
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowAlgebra` and
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow`.

The module uses the shared lemma `Breakdown.CellCert.CellAnalysis.ae_rect_pos` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

The module uses the shared lemmas `PDE.Analysis.sum_subtype_eq_of_eq_singleton` of
`PDE.Analysis.Scalar.Sums`.

## What stays open

The expansion is for given functions `Wα`, `Ωα` with the stated regularity. That the modes of
the profile have this regularity on a cell is supplied where the lemma is applied.
-/

@[expose] public section

open MeasureTheory Matrix Finset

noncomputable section

namespace Breakdown

namespace CertCell

namespace CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField

namespace Internal.RowCouplingLow

/-- An algebraic identity: `r ∑ i, (curl P × W + Ω × U)_i φc_i` is a sum over the entries of `P` and
of `U`, each times a triple product. The entry `P a b` is multiplied by `r ∑ i, ε_{iba} (W × φc)_i`
and `U a` by `r (φc × Ω)_a`, with `ε` the alternating symbol and `curl P` the vector `curlComp P`.
-/
theorem low_expand (r : ℂ) (P : Fin 3 → Fin 3 → ℂ) (U W Ω φc : Fin 3 → ℂ) :
    r * ∑ i : Fin 3, (∑ j : Fin 3, ∑ l : Fin 3, (alternatingSymbol i j l : ℂ) *
        (curlComp P j * W l + Ω j * U l)) * φc i
      = ∑ a : Fin 3, ∑ b : Fin 3, P a b * (r * ∑ i : Fin 3, (alternatingSymbol i b a : ℂ) *
          ∑ j' : Fin 3, ∑ l' : Fin 3, (alternatingSymbol i j' l' : ℂ) * W j' * φc l')
        + ∑ a : Fin 3, U a * (r * ∑ j' : Fin 3, ∑ l' : Fin 3, (alternatingSymbol a j' l' : ℂ) * φc j' * Ω l') := by
  simp only [Fin.sum_univ_three, curlComp, alternatingSymbol, permSign]
  norm_num
  ring

theorem strain_term_int (K : CellBox) (hK : IsCellBox K) (B : CellBases) (Wα : ℝ × ℝ → Fin 3 → ℂ)
    (g : Fin 3 → ℝ × ℝ → ℂ) (hg : ∀ a, Continuous (g a)) (hgW : ∀ a p, p.1 ≠ 0 → (p.1 : ℂ) * Wα p a = g a p)
    (φ : Fin 3 → CellPoly) (a b : Fin 3) (j l : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * basisValue B j l p *
      ∑ i : Fin 3, (alternatingSymbol i b a : ℂ) *
        ∑ j' : Fin 3, ∑ l' : Fin 3, (alternatingSymbol i j' l' : ℂ) * Wα p j' * (starRingEnd ℂ) ((φ l').eval K p))
      K.rect := by
  have hc : Continuous (fun p : ℝ × ℝ => basisValue B j l p * ∑ i : Fin 3, (alternatingSymbol i b a : ℂ) *
      ∑ j' : Fin 3, ∑ l' : Fin 3, (alternatingSymbol i j' l' : ℂ) * g j' p * (starRingEnd ℂ) ((φ l').eval K p)) := by
    have := basis_cont B j l
    have := fun l' => cellPoly_eval_continuous K (φ l')
    fun_prop
  refine (hc.continuousOn.integrableOn_compact (CellCert.CellAnalysis.rect_compact K)).congr_fun_ae ?_
  filter_upwards [CellCert.CellAnalysis.ae_rect_pos K hK] with p hp
  have e := fun a => hgW a p hp.ne'
  simp only [Fin.sum_univ_three, ← e]
  ring

theorem bounded_int (K : CellBox) (f : ℝ × ℝ → ℂ) (hf : AEStronglyMeasurable f (volume.restrict K.rect))
    (hb : ∃ C : ℝ, ∀ p ∈ K.rect, ‖f p‖ ≤ C) : IntegrableOn f K.rect := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨hf, .restrict_of_bounded (C := C) (CellCert.CellAnalysis.rect_compact K).measure_lt_top
    ((ae_restrict_iff' (CellCert.CellAnalysis.rect_meas K)).2 (ae_of_all _ hC))⟩

theorem velocity_term_int (K : CellBox) (B : CellBases) (Ωα : ℝ × ℝ → Fin 3 → ℂ)
    (hΩm : ∀ a, AEStronglyMeasurable (fun p => Ωα p a) (volume.restrict K.rect))
    (hΩb : ∃ C : ℝ, ∀ p ∈ K.rect, ∀ a, ‖Ωα p a‖ ≤ C) (φ : Fin 3 → CellPoly) (a : Fin 3) (j l : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * basisValue B j l p *
      ∑ j' : Fin 3, ∑ l' : Fin 3, (alternatingSymbol a j' l' : ℂ) * (starRingEnd ℂ) ((φ j').eval K p) * Ωα p l')
      K.rect := by
  obtain ⟨C, hC⟩ := hΩb
  have hi : ∀ l', IntegrableOn (fun p => Ωα p l') K.rect := fun l' =>
    bounded_int K _ (hΩm l') ⟨C, fun p hp => hC p hp l'⟩
  have e : (fun p : ℝ × ℝ => (p.1 : ℂ) * basisValue B j l p *
      ∑ j' : Fin 3, ∑ l' : Fin 3, (alternatingSymbol a j' l' : ℂ) * (starRingEnd ℂ) ((φ j').eval K p) * Ωα p l')
      = fun p => ∑ j' : Fin 3, ∑ l' : Fin 3, Ωα p l' *
          ((p.1 : ℂ) * basisValue B j l p * (alternatingSymbol a j' l' : ℂ) * (starRingEnd ℂ) ((φ j').eval K p)) := by
    funext p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    ring
  rw [e]
  refine integrable_finsetSum _ fun j' _ => integrable_finsetSum _ fun l' _ => ?_
  have := basis_cont B j l
  have := cellPoly_eval_continuous K (φ j')
  exact (hi l').mul_continuousOn (by fun_prop : Continuous _).continuousOn (CellCert.CellAnalysis.rect_compact K)

/-- If `F = Fc + i Fs` almost everywhere on the rectangle of `K`, then
`B.coef K Fc j l + i * B.coef K Fs j l = B.coef K F j l` for all `j`, `l`. The hypothesis is that
`Fc` and `Fs` are integrable on the rectangle with the line weight of `K`, and then `F` is too. -/
theorem coef_lift (K : CellBox) (B : CellBases) {F Fc Fs : ℝ × ℝ → ℂ}
    (hc : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * Fc p) K.rect)
    (hs : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * Fs p) K.rect)
    (hae : ∀ᵐ p ∂(volume.restrict K.rect), F p = Fc p + Complex.I * Fs p) :
    (∀ j l : ℕ, B.coef K Fc j l + Complex.I * B.coef K Fs j l = B.coef K F j l) ∧
      IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * F p) K.rect := by
  refine ⟨fun j l => ?_, ?_⟩
  · have bc : Continuous (fun p : ℝ × ℝ => ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)) := by
      unfold CellBases.radialPoly CellBases.heightPoly
      fun_prop
    have i1 := hc.mul_continuousOn bc.continuousOn (CellCert.CellAnalysis.rect_compact K)
    have i2 := hs.mul_continuousOn bc.continuousOn (CellCert.CellAnalysis.rect_compact K)
    unfold CellBases.coef
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul Complex.I)]
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    rw [hp]
    ring
  · refine (hc.add (hs.const_mul Complex.I)).congr_fun_ae ?_
    filter_upwards [hae] with p hp
    simp only [Pi.add_apply]
    rw [hp]
    ring

theorem int_fsum {ι : Type*} [Fintype ι] (S : Set (ℝ × ℝ)) (f : ι → ℝ × ℝ → ℂ)
    (hf : ∀ i, IntegrableOn (f i) S) : ∫ p in S, ∑ i, f i p = ∑ i, ∫ p in S, f i p :=
  integral_finsetSum _ fun i _ => hf i

/-- `rowPairing K (lowCoupling K Q Wα Ωα s u) φ` is a combination of coefficients of `s` and `u`. It
is the sum of `B.coef K (s a b) j l * couplingStrainRow K B Wα φ a b j l` over `j, l ≤ Q` and of
`B.coef K (u a) j l * couplingVelocityRow K B Ωα φ a j l` over `j, l < Q`. Here the cell box and
bases are valid, `Q ≥ 1`, `φ` is polynomial, `s a b` and `u a` are integrable with the line weight,
`r Wα` agrees off the axis with a continuous function, and `Ωα` is bounded and measurable. -/
theorem pairing_expand (K : CellBox) (hK : IsCellBox K) (B : CellBases) (hB : IsCellBases K B) (Q : ℕ)
    (hQ : 1 ≤ Q) (s : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (u : Fin 3 → ℝ × ℝ → ℂ)
    (hsi : ∀ a b, IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * s a b p) K.rect)
    (hui : ∀ a, IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * u a p) K.rect)
    (Wα Ωα : ℝ × ℝ → Fin 3 → ℂ) (g : Fin 3 → ℝ × ℝ → ℂ) (hg : ∀ a, Continuous (g a))
    (hgW : ∀ a p, p.1 ≠ 0 → (p.1 : ℂ) * Wα p a = g a p)
    (hΩm : ∀ a, AEStronglyMeasurable (fun p => Ωα p a) (volume.restrict K.rect))
    (hΩb : ∃ C : ℝ, ∀ p ∈ K.rect, ∀ a, ‖Ωα p a‖ ≤ C) (φ : Fin 3 → CellPoly) :
    rowPairing K (lowCoupling K Q Wα Ωα s u) φ
      = (∑ a : Fin 3, ∑ b : Fin 3, ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1),
          B.coef K (s a b) j l * couplingStrainRow K B Wα φ a b j l)
        + ∑ a : Fin 3, ∑ j : Fin Q, ∑ l : Fin Q, B.coef K (u a) j l * couplingVelocityRow K B Ωα φ a j l := by
  set TS : Fin 3 → Fin 3 → ℕ → ℕ → ℝ × ℝ → ℂ := fun a b j l p => (p.1 : ℂ) * basisValue B j l p *
      ∑ i : Fin 3, (alternatingSymbol i b a : ℂ) *
        ∑ j' : Fin 3, ∑ l' : Fin 3, (alternatingSymbol i j' l' : ℂ) * Wα p j' * (starRingEnd ℂ) ((φ l').eval K p)
    with hTSdef
  set TV : Fin 3 → ℕ → ℕ → ℝ × ℝ → ℂ := fun a j l p => (p.1 : ℂ) * basisValue B j l p *
      ∑ j' : Fin 3, ∑ l' : Fin 3, (alternatingSymbol a j' l' : ℂ) * (starRingEnd ℂ) ((φ j').eval K p) * Ωα p l'
    with hTVdef
  have hTS : ∀ a b j l, IntegrableOn (TS a b j l) K.rect := fun a b j l =>
    strain_term_int K hK B Wα g hg hgW φ a b j l
  have hTV : ∀ a j l, IntegrableOn (TV a j l) K.rect := fun a j l =>
    velocity_term_int K B Ωα hΩm hΩb φ a j l
  have hP : ∀ a b p, K.proj Q Q (s a b) p
      = ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), B.coef K (s a b) j l * basisValue B j l p := by
    intro a b p
    rw [LowVelocityExpansion.Internal.proj_expand K hB (hsi a b) Q Q p, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range]
    rfl
  have hU : ∀ a p, K.proj (Q - 1) (Q - 1) (u a) p
      = ∑ j : Fin Q, ∑ l : Fin Q, B.coef K (u a) j l * basisValue B j l p := by
    intro a p
    rw [LowVelocityExpansion.Internal.proj_expand K hB (hui a) (Q - 1) (Q - 1) p]
    have e : Q - 1 + 1 = Q := by omega
    rw [e, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range]
    rfl
  have hpt : ∀ p : ℝ × ℝ, (p.1 : ℂ) * cdot (lowCoupling K Q Wα Ωα s u p) (testValue K φ p)
      = (∑ a : Fin 3, ∑ b : Fin 3, ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), B.coef K (s a b) j l * TS a b j l p)
        + ∑ a : Fin 3, ∑ j : Fin Q, ∑ l : Fin Q, B.coef K (u a) j l * TV a j l p := by
    intro p
    refine (low_expand (p.1 : ℂ) (fun a b => K.proj Q Q (s a b) p) (fun l => K.proj (Q - 1) (Q - 1) (u l) p)
      (Wα p) (Ωα p) (fun i => (starRingEnd ℂ) ((φ i).eval K p))).trans ?_
    congr 1
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hP a b p, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hTSdef]
      ring
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [hU a p, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hTVdef]
      ring
  have iS : ∀ a, IntegrableOn (fun p => ∑ b : Fin 3, ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1),
      B.coef K (s a b) j l * TS a b j l p) K.rect := fun a =>
    integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
      (hTS a b j l).const_mul _
  have iV : ∀ a, IntegrableOn (fun p => ∑ j : Fin Q, ∑ l : Fin Q, B.coef K (u a) j l * TV a j l p) K.rect :=
    fun a => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hTV a j l).const_mul _
  unfold rowPairing
  rw [show (fun p : ℝ × ℝ => (p.1 : ℂ) * cdot (lowCoupling K Q Wα Ωα s u p) (testValue K φ p)) = _ from funext hpt]
  rw [integral_add (integrable_finsetSum _ fun a _ => iS a) (integrable_finsetSum _ fun a _ => iV a),
    integral_finsetSum _ fun a _ => iS a, integral_finsetSum _ fun a _ => iV a]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    refine (int_fsum K.rect _ fun b => ?_).trans (Finset.sum_congr rfl fun b _ => ?_)
    · exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hTS a b j l).const_mul _
    refine (int_fsum K.rect _ fun j => ?_).trans (Finset.sum_congr rfl fun j _ => ?_)
    · exact integrable_finsetSum _ fun l _ => (hTS a b j l).const_mul _
    refine (int_fsum K.rect _ fun l => ?_).trans (Finset.sum_congr rfl fun l _ => ?_)
    · exact (hTS a b j l).const_mul _
    rw [integral_const_mul]
    rfl
  · refine Finset.sum_congr rfl fun a _ => ?_
    refine (int_fsum K.rect _ fun j => ?_).trans (Finset.sum_congr rfl fun j _ => ?_)
    · exact integrable_finsetSum _ fun l _ => (hTV a j l).const_mul _
    refine (int_fsum K.rect _ fun l => ?_).trans (Finset.sum_congr rfl fun l _ => ?_)
    · exact (hTV a j l).const_mul _
    rw [integral_const_mul]
    rfl

end Internal.RowCouplingLow

open Internal.RowCouplingLow

end CellCalculus

end CertCell

end Breakdown
