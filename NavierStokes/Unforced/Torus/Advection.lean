/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsCoeff
public import NavierStokes.Unforced.Space.Calculus
public import PDE.Analysis.Complex.Definitions

/-!
# The Fourier coefficients of the advection term of a periodic field

For a smooth, periodic and divergence-free field `f`, the Fourier coefficients of the advection term
`(f·∇)f` are the convolution sum of the coefficients of `f`. The main result is
`Breakdown.Periodic.coefAdvection`: if `CoefDeriv` and `FreqTrSeriesSpec` hold, then
`freqTrCoef (advectionAt f) k = advCoef (toV f) (toV f) k` for every lattice point `k`.
`Breakdown.Periodic.smoothPeriodicIsMild_holds` in `NavierStokes.Unforced.Torus.Reduction` uses it
to show that a smooth periodic solution is a mild solution, and `NavierStokes.Unforced.Torus.Forced`
uses it for the forced equation.

## Motivation

On the torus the mild formulation lives in a space `V` of sequences of Fourier coefficients,
and its bilinear term is built from a convolution sum of coefficients (`advCoef`). To show
that a smooth solution with periodic velocity is a mild solution in `V`, the Fourier
coefficients of the advection term `(f·∇)f` must equal this convolution sum. The module
proves it. It serves the statement on the torus (step 3 of the chain, no global smooth
solution; question `unforced`). The chains torus, cell and fractional reach the module.

## The idea

Let `f` be smooth, periodic with period one in each coordinate, and divergence free, with
coefficients `c(k) = ∫ e^{-2πi k·x} f(x) dx` over the unit cell. Its Fourier series converges
absolutely and represents `f` at every point, and the coefficients of `∂ᵢf` are
`2πi kᵢ c(k)`. Insert the series of the component `fᵢ` into
`∫ fᵢ(x) e^{-2πi k·x} ∂ᵢf(x) dx`. Sum and integral can be exchanged by dominated convergence,
since `∑ |c(l)|` is finite and `∂ᵢf` is bounded on the cell. The term of index `l` is `c(l)ᵢ`
times the coefficient of `∂ᵢf` at `k - l`. A shift of the index and the sum over `i` give
`∑ⱼ 2πi (j · c(k - j)) c(j)`, which is the convolution sum.

## Main results

* **all** `Breakdown.Periodic.coefAdvection`: if `CoefDeriv` and `FreqTrSeriesSpec` hold, then
  for every smooth periodic divergence-free field `f` and every lattice point `k`,
  `freqTrCoef (advectionAt f) k = advCoef (toV f) (toV f) k` (`CoefAdvection`).
* **all** `Breakdown.Periodic.Advection.Internal.hasSum_component`: for each `i`, the series
  `∑ⱼ c(k - j)ᵢ (2πi jᵢ) c(j)` converges to `∫ fᵢ(x) e^{-2πi k·x} ∂ᵢf(x) dx` over the cell.
* **general lemma** `Breakdown.Periodic.Advection.Internal.character_mul`,
  `Breakdown.Periodic.norm_character` (in `NavierStokes.Unforced.Torus.StatementsSmooth`): the
  characters satisfy `e_a e_b = e_{a+b}` and have modulus one.
* **general lemma** `Breakdown.Periodic.Advection.Internal.advectionAt_eq`:
  `(f·∇)f (x) = ∑ᵢ fᵢ(x) ∂ᵢf(x)`.
* **general lemma** `Breakdown.Periodic.Advection.Internal.continuous_partial`: for a smooth field
  the complexified partial derivatives are continuous.

There are 6 further lemmas.

## Relations

The statements are defined in `NavierStokes.Unforced.Torus.StatementsCoeff`; the hypotheses are
proved in `NavierStokes.Unforced.Torus.CoefCalculus` and
`NavierStokes.Unforced.Torus.FreqTrSeries`. `NavierStokes.Unforced.Torus.Reduction` passes the
theorem to `Breakdown.Periodic.smoothPeriodicIsMild_holds`, and
`NavierStokes.Unforced.Torus.Forced` uses it as well. `NavierStokes.Unforced.Frac.TorusMildForm`
and `NavierStokes.Unforced.Frac.TorusForcedModes` use it for the fractional analogue.

The module uses the shared lemma `Breakdown.Periodic.isCompact_cell` of
`NavierStokes.Unforced.Torus.StatementsSmooth`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.Torus.Reduction` supplies the two
hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace Advection.Internal

theorem complexify_apply (x : Space) (i : Fin 3) : complexify x i = ((x i : ℝ) : ℂ) := rfl

theorem character_mul (a b : Lattice) (x : Space) :
    character a x * character b x = character (a + b) x := by
  simp only [character, ← Complex.exp_add, freq_add, inner_add_left]
  congr 1
  push_cast
  ring

theorem complexify_sum_smul (a : Fin 3 → ℝ) (v : Fin 3 → Space) :
    complexify (∑ i, a i • v i) = ∑ i, ((a i : ℝ) : ℂ) • complexify (v i) := by
  ext j
  rw [complexify_apply]
  have h1 : (∑ i, a i • v i) j = ∑ i, a i * v i j := by
    change (EuclideanSpace.proj j : Space →L[ℝ] ℝ) (∑ i, a i • v i) = _
    simp [map_sum]
  have h2 : (∑ i, ((a i : ℝ) : ℂ) • complexify (v i)) j =
      ∑ i, ((a i : ℝ) : ℂ) * complexify (v i) j := by
    change (EuclideanSpace.proj j : Coef →L[ℂ] ℂ) (∑ i, ((a i : ℝ) : ℂ) • complexify (v i)) = _
    simp [map_sum]
  rw [h1, h2]
  push_cast
  simp [complexify_apply]

/-- The advection term `advectionAt f x`, that is `(f·∇)f (x)`, equals `∑ᵢ fᵢ(x) ∂ᵢf(x)`. -/
theorem advectionAt_eq (f : Space → Space) (x : Space) :
    advectionAt f x = ∑ i, (f x i) • fderiv ℝ f x (unitVector i) := by
  unfold advectionAt
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (f x)]
  simp [map_sum, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, unitVector]

/-- For a smooth field the complexified partial derivatives are continuous. -/
theorem continuous_partial {f : Space → Space} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    Continuous (fun x => complexify (fderiv ℝ f x (unitVector i))) :=
  continuous_complexify.comp ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- If `CoefDeriv` and `FreqTrSeriesSpec` hold, the series `∑ⱼ c(k - j)ᵢ (2πi jᵢ) c(j)` sums to
`∫ fᵢ(x) e^{-2πi k·x} ∂ᵢf(x) dx` over the cell, for each `i`. Here `f` is smooth, periodic and
divergence free, and `c = freqTrCoef f` are its Fourier coefficients. -/
theorem hasSum_component (hD : CoefDeriv) (hF : FreqTrSeriesSpec) (f : Space → Space)
    (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f) (hdiv : ∀ x, divergenceAt f x = 0)
    (k : Lattice) (i : Fin 3) :
    HasSum (fun j => freqTrCoef f (k - j) i •
        ((2 * π * Complex.I * ((j i : ℤ) : ℂ)) • freqTrCoef f j))
      (∫ x in cell, ((f x i : ℝ) : ℂ) •
        (character k x • complexify (fderiv ℝ f x (unitVector i)))) := by
  obtain ⟨-, hsum, hser⟩ := hF f hf hp hdiv
  set c := freqTrCoef f with hcdef
  set H := fun x => complexify (fderiv ℝ f x (unitVector i)) with hH
  have hHc : Continuous H := continuous_partial hf i
  have hci : Summable (fun l => ‖c l i‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => PiLp.norm_apply_le (c l) i)
  have key : HasSum (fun l => ∫ x in cell, c l i • (character (k - l) x • H x))
      (∫ x in cell, ((f x i : ℝ) : ℂ) • (character k x • H x)) := by
    refine hasSum_integral_of_dominated_convergence (fun l x => ‖c l i‖ * ‖H x‖) ?_ ?_ ?_ ?_ ?_
    · intro l
      exact ((continuous_const : Continuous fun _ : Space => c l i).smul
        ((continuous_character (k - l)).smul hHc)).aestronglyMeasurable
    · intro l
      refine Filter.Eventually.of_forall (fun x => ?_)
      rw [norm_smul, norm_smul, norm_character, one_mul]
    · exact Filter.Eventually.of_forall (fun x => hci.mul_right _)
    · simp_rw [tsum_mul_right]
      exact (continuous_const.mul hHc.norm).continuousOn.integrableOn_compact isCompact_cell
    · refine Filter.Eventually.of_forall (fun x => ?_)
      have h1 := (hser x).mapL (EuclideanSpace.proj i : Coef →L[ℂ] ℂ)
      have h2 : HasSum (fun l => character (-l) x * c l i) ((f x i : ℝ) : ℂ) := by
        simpa [complexify_apply] using h1
      have h3 := h2.smul_const (character k x • H x)
      have e : (fun l => c l i • (character (k - l) x • H x)) =
          fun l => (character (-l) x * c l i) • (character k x • H x) := by
        funext l
        rw [smul_smul, smul_smul, sub_eq_neg_add, ← character_mul]
        ring_nf
      rw [e]
      exact h3
  have hint : ∀ l, ∫ x in cell, c l i • (character (k - l) x • H x) =
      c l i • ((2 * π * Complex.I * (((k - l) i : ℤ) : ℂ)) • c (k - l)) := by
    intro l
    rw [integral_smul]
    congr 1
    exact hD f (contDiff_one hf) hp i (k - l)
  rw [funext hint] at key
  have key2 := (Equiv.subLeft k).hasSum_iff.mpr key
  convert key2 using 1
  funext j
  simp [Equiv.subLeft_apply, sub_sub_cancel]

end Advection.Internal

/-- If `CoefDeriv` and `FreqTrSeriesSpec` hold, then `CoefAdvection` holds. That is, for every
smooth periodic divergence-free field `f` and every lattice point `k`,
`freqTrCoef (advectionAt f) k = advCoef (toV f) (toV f) k`. -/
theorem coefAdvection (hD : CoefDeriv) (hF : FreqTrSeriesSpec) : CoefAdvection := by
  intro f hf hp hdiv k
  have hc := (hF f hf hp hdiv).1
  have hall := hasSum_sum (s := Finset.univ)
    (fun i _ => Advection.Internal.hasSum_component hD hF f hf hp hdiv k i)
  have hadv : advCoef (toV f) (toV f) k = ∑' j, ∑ i : Fin 3, freqTrCoef f (k - j) i •
      ((2 * π * Complex.I * ((j i : ℤ) : ℂ)) • freqTrCoef f j) := by
    unfold advCoef
    congr 1
    funext j
    rw [hc, hc, divPairing, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_smul]
    congr 1
    push_cast
    ring
  rw [hadv, hall.tsum_eq, ← integral_finsetSum]
  · unfold freqTrCoef
    congr 1
    funext x
    rw [Advection.Internal.advectionAt_eq, Advection.Internal.complexify_sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_comm]
  · intro i _
    exact ((Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp
      hf.continuous)).smul ((continuous_character k).smul
      (Advection.Internal.continuous_partial hf i))).continuousOn.integrableOn_compact isCompact_cell

end Breakdown.Periodic
