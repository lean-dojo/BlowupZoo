/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StEnergyProof
public import NavierStokes.Unforced.FracCell.StAngularMode
public import NavierStokes.Unforced.FracCell.CellDataDefsLemmas
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula
import PDE.Analysis.Complex.Numbers
import PDE.Analysis.Scalar.Sums

/-!
# The angular part of the energy of a cell as a quadratic form in the coefficients

## Motivation

The bound of one cell keeps, for each resolved mode, a lower bound of the energy of the second
derivatives on the cell. One part comes from the derivative in the angle. Can this part be
written as an explicit quadratic form in the finitely many coefficients of the field? This
module proves the identity. It serves the analogue with fractional dissipation, in the bound
of one cell (question `unforced`).

## The idea

In the moving frame the angular derivative of a gradient mode, times `r`, is an algebraic
combination of the gradient modes: the factor `i k` with `k = nm`, and terms from the turning
of the frame. So the angular field of a constant combination `C` is a combination `g` of
gradient modes, whose coefficients in the orthonormal polynomial basis of the cell are entries
of the data vector `u`. The angular energy is defined by test suprema
`sup_P |⟨g, P⟩|² / ‖P‖²` over finite dimensional spaces of polynomials, and off the axis also
by the norm of the projection of `g`. For a positive definite Gram matrix `Γ` of a basis, the
supremum is `b* Γ⁻¹ b`, where `b` is the vector of the pairings of `g` with the basis. Each
pairing is linear in the coefficients, because every monomial is a combination of basis
functions. On the axis the weight is `r` and the test functions are `r` times polynomials; off
the axis the weight is `(r₂ - r)/(r r₂)`.

## Main results

* **all** `Breakdown.CellCert.CellEnergy.componentAngular_of`: the propositions
  `AngularFrameStatement` and `ModeIntegrableStatement` imply `ComponentAngularStatement`. In
  an energy setting (cell box, bases, scalars, a field of second order and a vector `u` that
  represents it), for every resolved mode `n` and every array `C`, the value at `u` of the
  angular matrix of the cell (the matrix for a cell on the axis, or the one for a cell off the
  axis) equals the angular energy of the angular field of `C`.

The module has 32 private lemmas, on the value of a form given by rows, on the supremum
identity and on the span of the basis.

## Relations

The propositions and the energy setting are defined in
`NavierStokes.Unforced.FracCell.StEnergyProof` and
`NavierStokes.Unforced.FracCell.StAngularMode`; the matrices are defined in
`NavierStokes.Unforced.FracCell.StatementDefs`. `NavierStokes.Unforced.FracCell.AngularFrame`
derives the hypothesis on the frame from a weak identity on circles. The result is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`, which feeds it into
`Breakdown.CellCert.CellEnergy.energyForm_of`.

## What stays open

The theorem has two propositions as hypotheses, proved elsewhere in the folder. That the
vector `u` represents the field is part of the energy setting.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix
open scoped ComplexOrder

noncomputable section

namespace Breakdown.CellCert.CellEnergy

open CellAnalysis CellFormula SteadyCert Assembly



private lemma coef_strain (K : CellBox) (B : CellBases) (m : ℕ) (n : ℤ) (G : Space → (Space →L[ℝ] Space))
    (C' : Fin 3 → Fin 3 → ℂ)
    (hint : ∀ a b, IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * gradMode m n G a b p) K.rect) (j l : ℕ) :
    B.coef K (strainField m n G C') j l = ∑ a, ∑ b, C' a b * B.coef K (gradMode m n G a b) j l := by
  have hI : ∀ a b, IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * gradMode m n G a b p *
      ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)) K.rect := fun a b =>
    (hint a b).mul_continuousOn (Complex.continuous_ofReal.comp (basis_continuous B j l)).continuousOn (CellAnalysis.rect_compact K)
  unfold CellBases.coef strainField
  have hpt : ∀ p : ℝ × ℝ, (K.lineWeight p.1 : ℂ) * (∑ a, ∑ b, C' a b * gradMode m n G a b p) *
      ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ) = ∑ a, ∑ b, C' a b * ((K.lineWeight p.1 : ℂ) *
        gradMode m n G a b p * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)) := by
    intro p
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => (hI a b).const_mul _))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [integral_finsetSum _ (fun b _ => (hI a b).const_mul _)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [integral_const_mul]



theorem componentAngular_of (hF : AngularFrameStatement) (hM : ModeIntegrableStatement) :
    ComponentAngularStatement := by
  intro α D _ _ k N c K B S modes Q q I v G H u hset n C
  have hK := hset.box
  have hB := hset.bases
  have hR := hset.represents
  set A := angularArray (azimuth c.order n) C with hA
  set g := strainField c.order (n : ℤ) G A with hg
  set F := angularField c.order (n : ℤ) H C with hFdef
  have hint : ∀ a b, IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * gradMode c.order (n : ℤ) G a b p) K.rect :=
    fun a b => (hM c.order v G H hset.field K hK (n : ℤ) a).2 b
  have hgint : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * g p) K.rect := by
    have : (fun p => (K.lineWeight p.1 : ℂ) * g p) =
        fun p => ∑ a, ∑ b, A a b * ((K.lineWeight p.1 : ℂ) * gradMode c.order n G a b p) := by
      funext p
      simp only [hg, strainField, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [this]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hint a b).const_mul _
  have hae : ∀ᵐ p ∂(volume.restrict K.rect), F p = g p := by
    have h9 : ∀ᵐ p ∂(volume.restrict K.rect), ∀ a b, angularGradMode c.order n H a b p =
        ∑ a', ∑ b', angularComb (azimuth c.order n) a b a' b' * gradMode c.order n G a' b' p := by
      rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro b
      exact hF α c K B S I v G H u hset n a b
    filter_upwards [h9] with p hp
    simp only [hFdef, hg, angularField, strainField, hp, hA, angularArray, Finset.mul_sum, Finset.sum_mul]
    rw [sum_sum_comm_sum_sum_fin_three (fun a b a' b' => C a b * (angularComb (azimuth c.order n) a b a' b' * gradMode c.order n G a' b' p))]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hrow : ∀ j l : Fin (Q + 1), CellFormula.linForm (lowRow I n A j l) u = B.coef K g j l := by
    intro j l
    rw [lowRow_apply, hg, coef_strain K B c.order n G A hint]
    simp only [hR.strain]
  have hpair : ∀ φ : ℝ × ℝ → ℝ, CellFormula.linForm (lowPairRow K B I n A φ) u = ∑ jl : Fin (Q + 1) × Fin (Q + 1),
      ((rectIntegral K (fun p => basisFn B jl.1 jl.2 p * φ p) : ℝ) : ℂ) * B.coef K g jl.1 jl.2 := by
    intro φ
    rw [lowPair_apply]
    simp only [hrow]
  have hcont : ∀ (f : ℝ × ℝ → ℝ), Continuous f → IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * g p * (f p : ℂ)) K.rect :=
    fun f hf => hgint.mul_continuousOn (Complex.continuous_ofReal.comp hf).continuousOn (CellAnalysis.rect_compact K)
  by_cases h0 : K.r₁ = 0
  · have hw : ∀ r, K.lineWeight r = r := fun r => by simp [CellBox.lineWeight, h0]
    rw [ite_eq_left h0]
    unfold CellBox.angularEnergy
    rw [ite_eq_left h0]
    unfold angularAxisForm testSupForm
    rw [quad_formOfRows]
    symm
    refine CellAnalysis.supremum_case K (fun p => p.1) _ _ (fun jl : Fin (Q + 1) × Fin (Q + 1) => angularTest jl.1 jl.2)
      (fun P => CellAnalysis.scaled_mem (Equiv.refl _) P) (pairing_axis_pd K hK h0 Q) ?_ ?_ _ ?_
    · intro i
      refine (hcont _ (by unfold monomial; fun_prop : Continuous (monomial i.1 i.2))).congr ?_
      refine (ae_restrict_iff' (CellAnalysis.rect_meas K)).2 ?_
      filter_upwards [(ae_restrict_iff' (CellAnalysis.rect_meas K)).1 hae] with p hp hpr
      rw [hp hpr, hw]
      exact ofReal_mul_mul_eq_mul_div_mul _ _ _
    · intro i i'
      exact (by unfold angularTest monomial; fun_prop : Continuous fun p : ℝ × ℝ =>
        p.1 * angularTest i.1 i.2 p * angularTest i'.1 i'.2 p).continuousOn.integrableOn_compact (CellAnalysis.rect_compact K)
    · intro i
      rw [hpair]
      have h1 : ∫ p in K.rect, ((p.1 : ℝ) : ℂ) * (F p / (p.1 : ℂ)) * ((angularTest i.1 i.2 p : ℝ) : ℂ) =
          ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * g p * ((monomial i.1 i.2 p : ℝ) : ℂ) := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with p hp
        rw [hp, hw]
        exact (ofReal_mul_mul_eq_mul_div_mul _ _ _).symm
      rw [h1, expand K B hK hB Q g hgint _ (mono_span K B hB Q i.1 i.2 (Nat.lt_succ_iff.mp i.1.2)
        (Nat.lt_succ_iff.mp i.2.2))]
      refine Finset.sum_congr rfl fun jl _ => ?_
      congr 2
      unfold rectIntegral
      congr 1
      funext p
      rw [hw]
      unfold angularTest
      ring
  · have hw : ∀ r, K.lineWeight r = 1 := fun r => by simp [CellBox.lineWeight, h0]
    rw [ite_eq_right h0]
    unfold CellBox.angularEnergy
    rw [ite_eq_right h0]
    unfold angularOffForm
    rw [CellFormula.qfv_add]
    have hr1 : 0 < K.r₁ := lt_of_le_of_ne hK.r_order.1 (Ne.symm h0)
    have hr2 : 0 < K.r₂ := hr1.trans hK.r_order.2
    have hpos : ∀ p ∈ K.rect, 0 < p.1 := fun p hp => hr1.trans_le hp.1.1
    have hFint : IntegrableOn F K.rect := by
      have : IntegrableOn g K.rect := by simpa [hw] using hgint
      exact this.congr (by filter_upwards [hae] with p hp; exact hp.symm)
    have hcoef : ∀ j l, B.coef K F j l = B.coef K g j l := by
      intro j l
      unfold CellBases.coef
      exact integral_congr_ae (by filter_upwards [hae] with p hp; rw [hp])
    congr 1
    · erw [quad_formOfRows]
      rw [CellAnalysis.proj_norm K B hK hB h0 Q F hFint]
      simp only [hrow, hcoef]
      simp only [mulVec, dotProduct, Pi.star_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, RCLike.star_def]
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun jl _ => ?_
      rw [show (starRingEnd ℂ) (B.coef K g jl.1 jl.2) * (((K.r₂⁻¹ : ℝ) : ℂ) * B.coef K g jl.1 jl.2) =
          ((K.r₂⁻¹ * ‖B.coef K g jl.1 jl.2‖ ^ 2 : ℝ) : ℂ) by
        rw [mul_left_comm, Complex.conj_mul']; push_cast; ring, Complex.ofReal_re]
    · have hQ : 1 ≤ Q := by
        have h1 := hset.scalars.degrees
        have h2 := hset.degHigh_eq
        omega
      obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      unfold testSupForm
      rw [quad_formOfRows]
      symm
      have hco : ∀ i : Fin (Q' + 1) × Fin (Q' + 1 + 1),
          ContinuousOn (fun p : ℝ × ℝ => angularOffWeight K p * angularTest i.1 i.2 p) K.rect := by
        intro i
        unfold angularOffWeight angularTest monomial
        refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) (by fun_prop)
        intro p hp
        exact mul_ne_zero (hpos p hp).ne' hr2.ne'
      have hψ : ∀ i : Fin (Q' + 1) × Fin (Q' + 1 + 1), ∀ p ∈ K.rect, angularOffWeight K p * angularTest i.1 i.2 p =
          (monomial i.1 i.2 - K.r₂⁻¹ • monomial (i.1 + 1) i.2) p := by
        intro i p hp
        have := (hpos p hp).ne'
        simp only [angularOffWeight, angularTest, monomial, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
      refine CellAnalysis.supremum_case K (angularOffWeight K) _ F (fun jl : Fin (Q' + 1) × Fin (Q' + 1 + 1) => angularTest jl.1 jl.2)
        (fun P => CellAnalysis.scaled_mem (Equiv.refl _) P) (pairing_off_pd K hK h0 (Q' + 1)) ?_ ?_ _ ?_
      · intro i
        have := hFint.mul_continuousOn (Complex.continuous_ofReal.comp_continuousOn (hco i)) (CellAnalysis.rect_compact K)
        refine this.congr (Filter.Eventually.of_forall fun p => ?_)
        simp only [Function.comp_apply]
        push_cast; ring
      · intro i i'
        have hcw : ContinuousOn (angularOffWeight K) K.rect := by
          unfold angularOffWeight
          refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
          intro p hp
          exact mul_ne_zero (hpos p hp).ne' hr2.ne'
        refine ContinuousOn.integrableOn_compact (CellAnalysis.rect_compact K) ?_
        refine (hcw.mul ?_).mul ?_
        · exact (by unfold angularTest monomial; fun_prop : Continuous (angularTest i.1 i.2)).continuousOn
        · exact (by unfold angularTest monomial; fun_prop : Continuous (angularTest i'.1 i'.2)).continuousOn
      · intro i
        rw [hpair]
        have hmem : (monomial i.1 i.2 - K.r₂⁻¹ • monomial (i.1 + 1) i.2) ∈ Submodule.span ℝ
            (Set.range (fun jl : Fin (Q' + 1 + 1) × Fin (Q' + 1 + 1) => basisFn B jl.1 jl.2)) :=
          Submodule.sub_mem _ (mono_span K B hB _ _ _ (by omega) (by omega))
            (Submodule.smul_mem _ _ (mono_span K B hB _ _ _ (by omega) (by omega)))
        have h1 : ∫ p in K.rect, ((angularOffWeight K p : ℝ) : ℂ) * F p * ((angularTest i.1 i.2 p : ℝ) : ℂ) =
            ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * g p *
              (((monomial i.1 i.2 - K.r₂⁻¹ • monomial (i.1 + 1) i.2) p : ℝ) : ℂ) := by
          refine integral_congr_ae ?_
          filter_upwards [hae, ae_restrict_mem (CellAnalysis.rect_meas K)] with p hp hpr
          rw [hp, hw, ← hψ i p hpr]
          push_cast; ring
        rw [h1, expand K B hK hB (Q' + 1) g hgint _ hmem]
        refine Finset.sum_congr rfl fun jl _ => ?_
        congr 2
        unfold rectIntegral
        refine setIntegral_congr_fun (CellAnalysis.rect_meas K) fun p hp => ?_
        rw [hw, ← hψ i p hp]
        ring

end Breakdown.CellCert.CellEnergy
