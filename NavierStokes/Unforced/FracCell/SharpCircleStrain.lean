/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CircleProduct
public import NavierStokes.Unforced.FracCell.SliceMeasurable
public import NavierStokes.Unforced.FracCell.MeshFarRegular
import PDE.Analysis.Scalar.Inequalities

/-!
# The strain part of the wave sum on a circle

## Motivation

The strain part of the wave sum of a cell pairs the curls of the unresolved modes through the
modes of the strain of the model. This module bounds it from below, on almost every circle,
by the sup bound of the strain times the sum of the squares of the curls. It serves the
analogue with fractional dissipation (the bound for one cell of the fractional cell system),
and the cell layer of the unforced chain uses its lemmas too (question `unforced`).

## The idea

Let `ω_n` be the curl of the unresolved gradient mode `n` at a point `(r, z)` and `S(θ)` the
strain of the model on the circle, in the frame. The strain part is
`-∑_{n, n'} conj(ω_n) · S_{n - n'} ω_{n'}`, with `S_k` the mode `k` of `S`. By the theorem of
Parseval this is minus the mean over the circle of `conj(ω(θ)) · S(θ) ω(θ)`, for the function
`ω(θ)` with the coefficients `ω_n`. The
cell data give `u · S(θ) u ≤ strainBound · |u|²` at every point of the circle, so the mean is
at most `strainBound ∑_n |ω_n|²`. The model is bounded and measurable, so the strain is a
bounded measurable function on almost every circle.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.sharpCircleStrain_holds`: `SharpCircleStrainStatement`
  holds. For form data, cell data with an axisymmetric weight and an admissible tuple, at
  almost every point of the rectangle where the squares of the unresolved modes are summable:
  the sums of `strainWave n n'` over `n'` and then over `n` converge, and the real part of the
  double sum is at least `-∑_n strainBound · curlSq (sharpGrad n)`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.SharpCircleStrainParts.curl_sq_le`:
  `‖curlComp s i‖² ≤ 9 sumSq s`.

## Relations

The statement `Breakdown.CellCert.CellAnalysis.SharpCircleStrainStatement` is defined in
`NavierStokes.Unforced.FracCell.SharpCircleBound`. The proof uses the bound for band pairings
of `NavierStokes.Unforced.FracCell.CircleProduct`, the measurable slices of
`NavierStokes.Unforced.FracCell.SliceMeasurable` and
`NavierStokes.Unforced.FracCell.MeshFarRegular`. The theorem is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`; the two lemmas on almost every point
are used by `NavierStokes.Unforced.FracCell.SharpCircleWave` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialSharp`.

The module uses the shared lemmas `Breakdown.CellCert.CellAnalysis.open_ae` and
`Breakdown.CellCert.CellAnalysis.fst_ne_ae` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

## What stays open

Nothing inside the module. That `strainBound` bounds the strain of the model on each circle is
part of the cell data, which a fractional cell system supplies.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory ComplexConjugate Real

noncomputable section

namespace Breakdown.CellCert.CellAnalysis.SharpCircleStrainParts

open SteadyCert Assembly SharpParts SharpSupremumParts SharpCircleBoundParts CircleProduct

attribute [local instance] fact_zero_lt_pi_sub_neg_pi

theorem curl_sq_le (s : Fin 3 → Fin 3 → ℂ) (i : Fin 3) : ‖curlComp s i‖ ^ 2 ≤ 9 * sumSq s := by
  have h0 : ‖curlComp s i‖ ≤ ∑ j : Fin 3, ∑ l : Fin 3, ‖s l j‖ := by
    unfold curlComp
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans ?_)
    refine Finset.sum_le_sum fun l _ => ?_
    rw [norm_mul]
    have hs : ‖(CellCert.permSign i j l : ℂ)‖ ≤ 1 := by
      unfold CellCert.permSign
      split_ifs <;> simp
    calc ‖(CellCert.permSign i j l : ℂ)‖ * ‖s l j‖ ≤ 1 * ‖s l j‖ :=
          mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ = ‖s l j‖ := one_mul _
  have h1 : ‖curlComp s i‖ ^ 2 ≤ (∑ j : Fin 3, ∑ l : Fin 3, ‖s l j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h0 2
  have h2 : (∑ j : Fin 3, ∑ l : Fin 3, ‖s l j‖) ^ 2 ≤ 3 * ∑ j : Fin 3, (∑ l : Fin 3, ‖s l j‖) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3))) (f := fun j => ∑ l : Fin 3, ‖s l j‖)
    simpa using this
  have h3 : ∀ j : Fin 3, (∑ l : Fin 3, ‖s l j‖) ^ 2 ≤ 3 * ∑ l : Fin 3, ‖s l j‖ ^ 2 := by
    intro j
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3))) (f := fun l => ‖s l j‖)
    simpa using this
  have h4 : ∑ j : Fin 3, (∑ l : Fin 3, ‖s l j‖) ^ 2 ≤ ∑ j : Fin 3, 3 * ∑ l : Fin 3, ‖s l j‖ ^ 2 :=
    Finset.sum_le_sum fun j _ => h3 j
  have h5 : ∑ j : Fin 3, 3 * ∑ l : Fin 3, ‖s l j‖ ^ 2 = 3 * sumSq s := by
    rw [← Finset.mul_sum]
    unfold sumSq
    rw [Finset.sum_comm]
  nlinarith

end Breakdown.CellCert.CellAnalysis.SharpCircleStrainParts

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly SharpParts SharpSupremumParts SharpCircleBoundParts CircleProduct SharpCircleStrainParts

attribute [local instance] fact_zero_lt_pi_sub_neg_pi

theorem sharpCircleStrain_holds : SharpCircleStrainStatement := by
  intro α h1 h2 k N c hc K S B Cl slots R hd hw x hx
  have hK := hd.box
  have hm : 1 ≤ c.order := le_trans (by norm_num) hc.base.order_ge
  obtain ⟨C0, hC0⟩ := hc.model_bounded
  filter_upwards [SliceMeasurable.slice_aesm K hK hc.model_measurable.2.2.1, open_ae K, fst_ne_ae K,
    ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hsl hpI hp0 hpR hq hv
  have hpR' : p ∈ K.rect := hpR
  set f : Fin 3 → Fin 3 → ℝ → ℂ := fun a b θ => (frameMat θ (c.modelStrain (cylPoint p.1 θ p.2)) a b : ℂ)
    with hf
  set F : Fin 3 → Fin 3 → AddCircle (π - -π) → ℂ := fun a b => AddCircle.liftIoc (π - -π) (-π) (f a b)
    with hF
  have hfb : ∀ a b θ, ‖f a b θ‖ ≤ C0 := by
    intro a b θ
    simp only [hf, Complex.norm_real, Real.norm_eq_abs]
    exact (frameMat_abs_le θ _ a b).trans
      (hC0 _ (hd.solid_in_region (cyl_solid hK hpR' θ))).2.2.1
  have hFval : ∀ a b t, ∃ θ : ℝ, F a b t = f a b θ ∧
      ∀ a' b', F a' b' t = f a' b' θ := fun a b t =>
    ⟨((AddCircle.equivIoc (π - -π) (-π) t : Set.Ioc (-π) (-π + (π - -π))) : ℝ), rfl, fun _ _ => rfl⟩
  have hFm : ∀ a b, AEStronglyMeasurable (F a b) AddCircle.haarAddCircle := by
    intro a b
    have hset : Set.Ioc (-π) (-π + (π - -π)) = Set.Ioc (-π) π := by ring_nf
    have hL : MemLp (f a b) 2 (volume.restrict (Set.Ioc (-π) (-π + (π - -π)))) := by
      rw [hset]
      exact MemLp.of_bound (hsl a b) C0 (ae_of_all _ fun θ => hfb a b θ)
    exact hL.memLp_liftIoc.haarAddCircle.aestronglyMeasurable
  have hFb : ∀ a b t, ‖F a b t‖ ≤ C0 := by
    intro a b t
    obtain ⟨θ, h, _⟩ := hFval a b t
    rw [h]; exact hfb a b θ
  have hreal : ∀ a b t, (F a b t).im = 0 := by
    intro a b t
    obtain ⟨θ, h, _⟩ := hFval a b t
    rw [h]; simp only [hf, Complex.ofReal_im]
  have hle : ∀ t (u : Fin 3 → ℝ), ∑ a, ∑ b, u a * (F a b t).re * u b ≤ S.strainBound p * ∑ a, u a ^ 2 := by
    intro t u
    obtain ⟨θ, _, h⟩ := hFval 0 0 t
    simp only [h, hf, Complex.ofReal_re]
    rw [frame_quad, ← frame_sq θ u]
    exact hd.scalars.strain_le p hpI hp0 θ _
  set ω : ℤ → Fin 3 → ℂ := fun n => curlComp (sharpGrad c K S x n p) with hω
  have hωs : ∀ a, Summable (fun n => ‖ω n a‖ ^ 2) := fun a =>
    Summable.of_nonneg_of_le (fun n => by positivity) (fun n => curl_sq_le _ a) (hq.mul_left 9)
  obtain ⟨A1, A2, A3⟩ := bandPairing_bound (T := π - -π) hm F hFm C0 hFb hreal (S.strainBound p) hle ω hωs
  have hW : ∀ n n', strainWave c K S x n n' p = -bandPairing (m := c.order) F ω n n' := by
    intro n n'
    unfold strainWave bandPairing CellScalars.strainMode
    simp only [mode_coeff]
    rfl
  simp_rw [hW, tsum_neg]
  refine ⟨fun n => (A1 n).neg, A2.neg, ?_⟩
  rw [Complex.neg_re]
  have e : ∑' n : ℤ, S.strainBound p * curlSq (sharpGrad c K S x n p) = S.strainBound p * ∑' n, ∑ a, ‖ω n a‖ ^ 2 := by
    rw [tsum_mul_left]
    rfl
  rw [e]
  linarith

end Breakdown.CellCert.CellAnalysis
