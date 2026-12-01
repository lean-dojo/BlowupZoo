/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LocalComponentAngularBasis
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula
import PDE.Analysis.Complex.Numbers
import PDE.Analysis.Scalar.Sums

/-!
# The angular energy of a mode on a cell is a quadratic form in the cell data

The angular energy of a function on a cell is defined with a supremum over polynomial test
functions, and the cell form needs it as a matrix applied to the vector of cell data. The main
result is `Breakdown.CertCell.LocalField.localComponentAngular`: for mode data
`IsModeData m K B I F T u`, the form `angularAxisForm` or `angularOffForm` at `u` equals
`K.angularEnergy Q` of `∑ C_{ab} r T_{ab1}`.
`NavierStokes.Unforced.CertCell.HarmonicEnergyValueClosed` uses it.

## Motivation

The angular energy of a function on a cell is defined analytically: on a cell that touches
the axis as a supremum over polynomial test functions, elsewhere as the squared norm of a
projection plus such a supremum. The cell form needs it as an explicit matrix applied to
the finite vector of cell data. The module proves that the matrix of the library gives the energy,
the proposition `LocalComponentAngularStatement`. It serves the energy value of a cell in
the cell calculus of the cell layer (question `unforced`).

## The idea

For mode data `(F, T, u)` and coefficients `C`, the function `∑ C_{ab} r T_{ab1}` equals,
almost everywhere, the combination `g` of the entries of `F` with the array
`angularArray k C`: this is the angular frame relation. The data vector `u` contains the
coefficients of the entries of `F` in the orthonormal basis of the cell, so the
coefficients of `g` are linear in `u`. On the axis the energy is a supremum of
`|⟨g, P⟩|²/‖P‖²` over a finite dimensional space of test functions; with a basis of that
space and its positive definite Gram matrix `G`, the supremum is `Re ⟨x, G⁻¹ x⟩`, where `x`
is the vector of pairings of `g` with the basis. The pairings are expanded in the
coefficients of `g`. Off the axis the energy has two parts: `1/r₂` times the squared norm of
the projection of `g`, which is the sum of the squares of its coefficients, and a supremum
of the same kind with the weight `angularOffWeight`.

## Main results

* **all** `Breakdown.CertCell.LocalField.localComponentAngular`: the proposition
  `LocalComponentAngularStatement`. For a valid cell box `K` with valid bases `B`, degrees
  with `1 ≤ q` and `q + 1 ≤ Q`, mode data `IsModeData m K B I F T u`, a mode `n` and
  coefficients `C`: the value at `u` of the form `angularAxisForm` (if `r₁ = 0`) or
  `angularOffForm` (otherwise), taken for the array `angularArray (azimuth m n) C`, equals
  `K.angularEnergy Q (∑ C_{ab} r T_{ab1})`.

## Relations

The module uses `supremum_case` of `NavierStokes.Unforced.FracCell.CellDataDefsLemmas`,
`quad_formOfRows` of `NavierStokes.Unforced.FracCell.EnergyDefs` and the basis lemmas of
`NavierStokes.Unforced.CertCell.LocalComponentAngularBasis` (`expand`, `mono_span`,
`proj_norm`). The statement and `Breakdown.CertCell.LocalField.IsModeData` are defined in
`NavierStokes.Unforced.CertCell.LocalFieldDefs2`. The theorem is used in
`NavierStokes.Unforced.CertCell.HarmonicEnergyValueClosed`.

## What stays open

Nothing: the proposition is proved for all mode data. That the data of a field are mode
data is shown elsewhere.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown.CertCell.LocalField

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula CellCert.CellEnergy
open Internal.AngularValue

/-- For mode data, the angular form of a cell at `u` equals the angular energy of
`∑ C_{ab} r T_{ab1}`. The form is `angularAxisForm` if `r₁ = 0` and `angularOffForm` otherwise,
taken for `angularArray (azimuth m n) C`, and the hypotheses are a valid cell box with valid bases,
`1 ≤ q`, `q + 1 ≤ Q` and `IsModeData m K B I F T u`. The proof replaces the combination almost
everywhere by `g = modeSum A (F n)` (clause `angular_frame`), gets the coefficients of `g` from `u`
by `coef_modeSum`, and evaluates the supremum by `supremum_case`, with `proj_norm` for the
projection part off the axis. -/
theorem localComponentAngular : LocalComponentAngularStatement := by
  intro D _ _ modes Q q m K B I F T u hK hB hq hqQ hmd n C
  -- Notation: `g` combines the entries of `F n` with the angular array `A`, `Fa` is the function of
  -- the statement. Almost everywhere `Fa p = g p` (`hae`).
  set A := angularArray (azimuth m n) C with hA
  set g := modeSum A (F n) with hg
  set Fa := modeSum C (fun a b p => (p.1 : ℂ) * T n a b 1 p) with hFdef
  have hint : ∀ a b, IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * F n a b p) K.rect :=
    fun a b => hmd.line_integrable n a b
  have hgint : IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * g p) K.rect := by
    have : (fun p => (K.lineWeight p.1 : ℂ) * g p) =
        fun p => ∑ a, ∑ b, A a b * ((K.lineWeight p.1 : ℂ) * F n a b p) := by
      funext p
      simp only [hg, modeSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [this]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hint a b).const_mul _
  have hae : ∀ᵐ p ∂(volume.restrict K.rect), Fa p = g p := by
    have h9 : ∀ᵐ p ∂(volume.restrict K.rect), ∀ a b, (p.1 : ℂ) * T n a b 1 p =
        ∑ a', ∑ b', angularComb (azimuth m n) a b a' b' * F n a' b' p := by
      rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro b
      exact hmd.angular_frame n a b
    filter_upwards [h9] with p hp
    simp only [hFdef, hg, modeSum, hp, hA, angularArray, Finset.mul_sum, Finset.sum_mul]
    rw [sum_sum_comm_sum_sum_fin_three (fun a b a' b' => C a b * (angularComb (azimuth m n) a b a' b' * F n a' b' p))]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  -- The low rows at `u` are the coefficients of `g` in the basis (`hrow`), so the pair rows at `u`
  -- are sums over these coefficients (`hpair`).
  have hrow : ∀ j l : Fin (Q + 1), CellCert.CellFormula.linForm (lowRow I n A j l) u = B.coef K g j l := by
    intro j l
    rw [CellCert.CellEnergy.lowRow_apply, hg, coef_modeSum K B A (F n) hint]
    simp only [hmd.strain]
  have hpair : ∀ φ : ℝ × ℝ → ℝ, CellCert.CellFormula.linForm (lowPairRow K B I n A φ) u = ∑ jl : Fin (Q + 1) × Fin (Q + 1),
      ((rectIntegral K (fun p => basisFn B jl.1 jl.2 p * φ p) : ℝ) : ℂ) * B.coef K g jl.1 jl.2 := by
    intro φ
    rw [CellCert.CellEnergy.lowPair_apply]
    simp only [hrow]
  have hcont : ∀ (f : ℝ × ℝ → ℝ), Continuous f →
      IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * g p * (f p : ℂ)) K.rect :=
    fun f hf => hgint.mul_continuousOn (Complex.continuous_ofReal.comp hf).continuousOn (CellCert.CellAnalysis.rect_compact K)
  by_cases h0 : K.r₁ = 0
  -- Case `K.r₁ = 0`, a cell on the axis: the form is a `testSupForm`, and `supremum_case` equates
  -- its value at `u` with the supremum in the energy.
  · have hw : ∀ r, K.lineWeight r = r := fun r => by simp [CellBox.lineWeight, h0]
    rw [ite_eq_left h0]
    unfold CellBox.angularEnergy
    rw [ite_eq_left h0]
    unfold angularAxisForm testSupForm
    rw [CellCert.CellEnergy.quad_formOfRows]
    symm
    refine CellCert.CellAnalysis.supremum_case K (fun p => p.1) _ _ (fun jl : Fin (Q + 1) × Fin (Q + 1) => angularTest jl.1 jl.2)
      (fun P => CellCert.CellAnalysis.scaled_mem (Equiv.refl _) P) (CellCert.CellEnergy.pairing_axis_pd K hK h0 Q) ?_ ?_ _ ?_
    · intro i
      refine (hcont _ (by unfold monomial; fun_prop : Continuous (monomial i.1 i.2))).congr ?_
      refine (ae_restrict_iff' (CellCert.CellAnalysis.rect_meas K)).2 ?_
      filter_upwards [(ae_restrict_iff' (CellCert.CellAnalysis.rect_meas K)).1 hae] with p hp hpr
      rw [hp hpr, hw]
      exact ofReal_mul_mul_eq_mul_div_mul _ _ _
    · intro i i'
      exact (by unfold angularTest monomial; fun_prop : Continuous fun p : ℝ × ℝ =>
        p.1 * angularTest i.1 i.2 p * angularTest i'.1 i'.2 p).continuousOn.integrableOn_compact (CellCert.CellAnalysis.rect_compact K)
    -- The pairing of `Fa p / (p.1 : ℂ)` with a test is the pair row at `u`: replace `Fa` by `g` and
    -- expand the monomial in the basis (`mono_span`).
    · intro i
      rw [hpair]
      have h1 : ∫ p in K.rect, ((p.1 : ℝ) : ℂ) * (Fa p / (p.1 : ℂ)) * ((angularTest i.1 i.2 p : ℝ) : ℂ) =
          ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * g p * ((monomial i.1 i.2 p : ℝ) : ℂ) := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with p hp
        rw [hp, hw]
        exact (ofReal_mul_mul_eq_mul_div_mul _ _ _).symm
      rw [h1, CellCert.CellEnergy.expand K B hK hB Q g hgint _ (CellCert.CellEnergy.mono_span K B hB Q i.1 i.2 (Nat.lt_succ_iff.mp i.1.2)
        (Nat.lt_succ_iff.mp i.2.2))]
      refine Finset.sum_congr rfl fun jl _ => ?_
      congr 2
      unfold rectIntegral
      congr 1
      funext p
      rw [hw]
      unfold angularTest
      ring
  -- Otherwise, off the axis: `K.lineWeight r = 1`, and the form and the energy both split into a
  -- projection part and a supremum part.
  · have hw : ∀ r, K.lineWeight r = 1 := fun r => by simp [CellBox.lineWeight, h0]
    rw [ite_eq_right h0]
    unfold CellBox.angularEnergy
    rw [ite_eq_right h0]
    unfold angularOffForm
    rw [CellCert.CellFormula.qfv_add]
    have hr1 : 0 < K.r₁ := lt_of_le_of_ne hK.r_order.1 (Ne.symm h0)
    have hr2 : 0 < K.r₂ := hr1.trans hK.r_order.2
    have hpos : ∀ p ∈ K.rect, 0 < p.1 := fun p hp => hr1.trans_le hp.1.1
    have hFint : IntegrableOn Fa K.rect := by
      have : IntegrableOn g K.rect := by simpa [hw] using hgint
      exact this.congr (by filter_upwards [hae] with p hp; exact hp.symm)
    have hcoef : ∀ j l, B.coef K Fa j l = B.coef K g j l := by
      intro j l
      unfold CellBases.coef
      exact integral_congr_ae (by filter_upwards [hae] with p hp; rw [hp])
    congr 1
    -- Projection part: by `proj_norm` the squared norm of the projection of `Fa` is the sum of its
    -- squared coefficients, which are those of `g` (`hcoef`).
    · erw [CellCert.CellEnergy.quad_formOfRows]
      rw [CellCert.CellAnalysis.proj_norm K B hK hB h0 Q Fa hFint]
      simp only [hrow, hcoef]
      simp only [mulVec, dotProduct, Pi.star_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, RCLike.star_def]
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun jl _ => ?_
      rw [show (starRingEnd ℂ) (B.coef K g jl.1 jl.2) * (((K.r₂⁻¹ : ℝ) : ℂ) * B.coef K g jl.1 jl.2) =
          ((K.r₂⁻¹ * ‖B.coef K g jl.1 jl.2‖ ^ 2 : ℝ) : ℂ) by
        rw [mul_left_comm, Complex.conj_mul']; push_cast; ring, Complex.ofReal_re]
    -- Supremum part, with the weight `angularOffWeight K`: `supremum_case` again, after `hψ` writes
    -- weight times test as a difference of two monomials.
    · have hQ : 1 ≤ Q := by omega
      obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      unfold testSupForm
      rw [CellCert.CellEnergy.quad_formOfRows]
      symm
      have hco : ∀ i : Fin (Q' + 1) × Fin (Q' + 1 + 1),
          ContinuousOn (fun p : ℝ × ℝ => angularOffWeight K p * angularTest i.1 i.2 p) K.rect := by
        intro i
        unfold angularOffWeight angularTest monomial
        refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) (by fun_prop)
        intro p hp
        exact mul_ne_zero (hpos p hp).ne' hr2.ne'
      have hψ : ∀ i : Fin (Q' + 1) × Fin (Q' + 1 + 1), ∀ p ∈ K.rect,
          angularOffWeight K p * angularTest i.1 i.2 p = (monomial i.1 i.2 - K.r₂⁻¹ • monomial (i.1 + 1) i.2) p := by
        intro i p hp
        have := (hpos p hp).ne'
        simp only [angularOffWeight, angularTest, monomial, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
      refine CellCert.CellAnalysis.supremum_case K (angularOffWeight K) _ Fa
        (fun jl : Fin (Q' + 1) × Fin (Q' + 1 + 1) => angularTest jl.1 jl.2)
        (fun P => CellCert.CellAnalysis.scaled_mem (Equiv.refl _) P) (CellCert.CellEnergy.pairing_off_pd K hK h0 (Q' + 1)) ?_ ?_ _ ?_
      · intro i
        have := hFint.mul_continuousOn (Complex.continuous_ofReal.comp_continuousOn (hco i)) (CellCert.CellAnalysis.rect_compact K)
        refine this.congr (Filter.Eventually.of_forall fun p => ?_)
        simp only [Function.comp_apply]
        push_cast; ring
      · intro i i'
        have hcw : ContinuousOn (angularOffWeight K) K.rect := by
          unfold angularOffWeight
          refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
          intro p hp
          exact mul_ne_zero (hpos p hp).ne' hr2.ne'
        refine ContinuousOn.integrableOn_compact (CellCert.CellAnalysis.rect_compact K) ?_
        refine (hcw.mul ?_).mul ?_
        · exact (by unfold angularTest monomial; fun_prop : Continuous (angularTest i.1 i.2)).continuousOn
        · exact (by unfold angularTest monomial; fun_prop : Continuous (angularTest i'.1 i'.2)).continuousOn
      -- The pairings again: `Fa` is replaced by `g`, and the difference of monomials lies in the
      -- span of the basis (`hmem`), so `expand` applies.
      · intro i
        rw [hpair]
        have hmem : (monomial i.1 i.2 - K.r₂⁻¹ • monomial (i.1 + 1) i.2) ∈ Submodule.span ℝ
            (Set.range (fun jl : Fin (Q' + 1 + 1) × Fin (Q' + 1 + 1) => basisFn B jl.1 jl.2)) :=
          Submodule.sub_mem _ (CellCert.CellEnergy.mono_span K B hB _ _ _ (by omega) (by omega))
            (Submodule.smul_mem _ _ (CellCert.CellEnergy.mono_span K B hB _ _ _ (by omega) (by omega)))
        have h1 : ∫ p in K.rect, ((angularOffWeight K p : ℝ) : ℂ) * Fa p * ((angularTest i.1 i.2 p : ℝ) : ℂ) =
            ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * g p *
              (((monomial i.1 i.2 - K.r₂⁻¹ • monomial (i.1 + 1) i.2) p : ℝ) : ℂ) := by
          refine integral_congr_ae ?_
          filter_upwards [hae, ae_restrict_mem (CellCert.CellAnalysis.rect_meas K)] with p hp hpr
          rw [hp, hw, ← hψ i p hpr]
          push_cast; ring
        rw [h1, CellCert.CellEnergy.expand K B hK hB (Q' + 1) g hgint _ hmem]
        refine Finset.sum_congr rfl fun jl _ => ?_
        congr 2
        unfold rectIntegral
        refine setIntegral_congr_fun (CellCert.CellAnalysis.rect_meas K) fun p hp => ?_
        rw [hw, ← hψ i p hp]
        ring

end Breakdown.CertCell.LocalField
