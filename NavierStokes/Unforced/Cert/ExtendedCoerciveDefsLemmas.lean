/-
Authors: Levent Alpöge, Tristan Buckmaster

The lemmas of this file come from modules of the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419), where each was proved in
several modules. They are included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedCoerciveDefs
public import NavierStokes.Unforced.Space.Calculus
public import NavierStokes.Unforced.Space.Coord

/-!
# Basic lemmas on the definitions of `Cert/ExtendedCoerciveDefs.lean`

These are the basic facts about the definitions of `NavierStokes.Unforced.Cert.ExtendedCoerciveDefs`
that the proofs use again and again, each proved once. For example,
`Breakdown.Coercive.secondDerivSq_le` gives `secondDerivSq H ≤ 9 * ‖H‖ ^ 2` for every bilinear map
`H`, and `Breakdown.CoerciveWeak.decay_nonneg` gives `0 ≤ B` from `IsWeakSecondDerivState W HW B`.
More than thirty modules use them, among them `NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps`
and `NavierStokes.Unforced.Cert.ExtendedCoercivePairingSplit`.

## Motivation

Which basic facts about the definitions of `NavierStokes.Unforced.Cert.ExtendedCoerciveDefs`
(Definitions for the coercive theorem with weights given by pieces and a weak second derivative) do
the proofs of the library use again and again? This module proves each of them once. The statement
module holds its definitions in the order of the statement file and has no lemma of this kind, so
they are collected here (question `unforced`).

## The idea

Each lemma is a short consequence of a definition: it unfolds the definition and closes the goal by
`simp`, `positivity`, `fun_prop` or a measurability argument, or by a computation of a few lines.
The definitions that occur most often in the statements are `Breakdown.Coercive.secondDerivSq`,
`Breakdown.Coercive.transportPart`, `Breakdown.CoerciveWeak.IsWeakSecondDerivState`,
`Breakdown.HarmonicBounds`, `Breakdown.Coercive.edgeSum` and
`Breakdown.CoerciveWeak.vortGradSupWith`.

## Main results

* **general lemma** `Breakdown.CoerciveWeak.decay_nonneg`: if `IsWeakSecondDerivState W HW B` holds,
  then `0 ≤ B` (used in 9 modules).
* **general lemma** `Breakdown.Coercive.edgeSum_nonneg`: if `X β ≥ 0` for every `β` and `g κ ≥ 0`
  for every `κ`, then `edgeSum h T X g ι ≥ 0` for every label `ι` (used in 8 modules).
* **general lemma** `Breakdown.Coercive.secondTrace_sq_le`: for every bilinear map
  `X : Space →L[ℝ] Space →L[ℝ] Space`, `‖secondDerivTrace X‖ ^ 2 ≤ 3 * secondDerivSq X` (used in 6
  modules).
* **general lemma** `Breakdown.Coercive.secondDerivSq_le`: for every bilinear map
  `H : Space →L[ℝ] Space →L[ℝ] Space`, `secondDerivSq H ≤ 9 * ‖H‖ ^ 2`, where
  `secondDerivSq H = ∑ j, ∑ l, ‖H (unitVector j) (unitVector l)‖ ^ 2` (used in 5 modules).
* **general lemma** `Breakdown.CoerciveWeak.vortGradSupWith_nonneg`: for every field `HW` and every
  point `y` of `ℝ³`, `vortGradSupWith HW y ≥ 0`: it is the supremum over `(τ, φ)` of the norms
  `‖vortGradMap (HW τ (axialRot φ y))‖` (used in 5 modules).
* **general lemma** `Breakdown.Coercive.splitLowerBound_of_nonpos`: let `Rest ≤ 0` and `Blk ≤ 0`
  everywhere, let `A` be the integral `∫⁻ σ in [0, 1], ∫⁻ y` of `∑' ι, ENNReal.ofReal (Pos σ y ι)`,
  and `N` that of `∑' ι, ENNReal.ofReal (-Rest σ y ι)` plus `ENNReal.ofReal (-Blk σ y)`. If `A < ⊤`,
  `N < ⊤` and `A.toReal ≤ X + N.toReal`, then `IsSplitLowerBound X Pos Rest Blk (fun _ _ => 0)`
  holds (used in 4 modules).
* **general lemma** `Breakdown.Coercive.joint_transport`: if `(σ, y) ↦ v σ y` is smooth on `ℝ × ℝ³`,
  then so is `(σ, y) ↦ transportPart P v σ y`, the field
  `(1 / P) • ∂_σ v + (1 / 2) • v + (1 / 2) • (y·∇) v` (used in 2 modules).
* **general lemma** `Breakdown.Coercive.smooth_two`: a smooth perturbation `v`
  (`IsSmoothPerturbation P v`) is twice continuously differentiable as a function of `(σ, y)` on
  `ℝ × ℝ³` (used in 2 modules).

## Relations

The module imports `NavierStokes.Unforced.Cert.ExtendedCoerciveDefs`,
`NavierStokes.Unforced.Space.Calculus` and `NavierStokes.Unforced.Space.Coord`. 34 modules of the
library use at least one of its lemmas; those that use the most are
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps`,
`NavierStokes.Unforced.Cert.ExtendedCoercivePairingSplit` and
`NavierStokes.Unforced.Cert.CoerciveSmoothDensityBase`.

## What stays open

Nothing is left unproved. The lemmas are specific to the definitions of the statement module and
have no use outside this library.
-/

@[expose] public section

noncomputable section

namespace Breakdown.Coercive

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- For every bilinear map `H : Space →L[ℝ] Space →L[ℝ] Space`, `secondDerivSq H ≤ 9 * ‖H‖ ^ 2`,
where `secondDerivSq H = ∑ j, ∑ l, ‖H (unitVector j) (unitVector l)‖ ^ 2`. Each of the nine
terms is at most `‖H‖ ^ 2`. -/
theorem secondDerivSq_le (H : Space →L[ℝ] Space →L[ℝ] Space) : secondDerivSq H ≤ 9 * ‖H‖ ^ 2 := by
  unfold secondDerivSq
  calc ∑ j : Fin 3, ∑ l : Fin 3, ‖H (unitVector j) (unitVector l)‖ ^ 2
      ≤ ∑ _j : Fin 3, ∑ _l : Fin 3, ‖H‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
          pow_le_pow_left₀ (norm_nonneg _) (apply_unit₂_le H j l) 2
    _ = 9 * ‖H‖ ^ 2 := by simp; ring

/-- Let `Rest ≤ 0` and `Blk ≤ 0` everywhere, let `A` be the integral `∫⁻ σ in [0, 1], ∫⁻ y` of
`∑' ι, ENNReal.ofReal (Pos σ y ι)`, and `N` that of `∑' ι, ENNReal.ofReal (-Rest σ y ι)` plus
`ENNReal.ofReal (-Blk σ y)`. If `A < ⊤`, `N < ⊤` and `A.toReal ≤ X + N.toReal`, then
`IsSplitLowerBound X Pos Rest Blk (fun _ _ => 0)` holds. By cases on the sign of `X`. -/
theorem splitLowerBound_of_nonpos (X : ℝ) (Pos Rest : ℝ → Space → ℤ × ℤ → ℝ)
    (Blk : ℝ → Space → ℝ) (hR : ∀ σ y ι, Rest σ y ι ≤ 0) (hB : ∀ σ y, Blk σ y ≤ 0)
    (hA : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (Pos σ y ι)) < ⊤)
    (hN : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
      ((∑' ι : ℤ × ℤ, ENNReal.ofReal (-Rest σ y ι)) + ENNReal.ofReal (-Blk σ y))) < ⊤)
    (hX : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (Pos σ y ι)).toReal
      ≤ X + (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
        ((∑' ι : ℤ × ℤ, ENNReal.ofReal (-Rest σ y ι)) + ENNReal.ofReal (-Blk σ y))).toReal) :
    IsSplitLowerBound X Pos Rest Blk (fun _ _ => 0) := by
  have hR' : ∀ σ y ι, ENNReal.ofReal (Rest σ y ι) = 0 := fun σ y ι => ENNReal.ofReal_of_nonpos (hR σ y ι)
  have hB' : ∀ σ y, ENNReal.ofReal (Blk σ y) = 0 := fun σ y => ENNReal.ofReal_of_nonpos (hB σ y)
  refine ⟨by simpa using hN, ?_⟩
  simp only [hR', hB', tsum_zero, add_zero, neg_zero, ENNReal.ofReal_zero]
  rw [← ENNReal.ofReal_toReal hA.ne, ← ENNReal.ofReal_toReal hN.ne]
  rcases le_total 0 X with hX0 | hX0
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -X ≤ 0), add_zero,
      ← ENNReal.ofReal_add hX0 ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hX
  · rw [ENNReal.ofReal_of_nonpos hX0, zero_add,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith : 0 ≤ -X)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- A smooth perturbation `v` (`IsSmoothPerturbation P v`) is twice continuously differentiable as a
function of `(σ, y)` on `ℝ × ℝ³`. -/
theorem smooth_two {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) : ContDiff ℝ 2 (fun z : ℝ × Space => v z.1 z.2) :=
  hv.smooth.of_le (by norm_cast)

end

open MeasureTheory Classical in
open scoped ContDiff ENNReal in
/-- If `X β ≥ 0` for every `β` and `g κ ≥ 0` for every `κ`, then `edgeSum h T X g ι ≥ 0` for every
label `ι`. In each case of the definition the value is zero or a finite sum whose terms are zero
or products `X β * g _` of nonnegative numbers. -/
theorem edgeSum_nonneg (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (X g : ℤ × ℤ → ℝ)
    (hX : ∀ β, 0 ≤ X β) (hg : ∀ κ, 0 ≤ g κ) (ι : ℤ × ℤ) : 0 ≤ edgeSum h T X g ι := by
  unfold edgeSum
  split_ifs
  · exact Finset.sum_nonneg fun β _ => by split_ifs <;> [exact le_rfl; exact mul_nonneg (hX β) (hg _)]
  · exact Finset.sum_nonneg fun β _ => by split_ifs <;> [exact le_rfl; exact mul_nonneg (hX β) (hg _)]
  · exact le_rfl

open MeasureTheory Filter in
open scoped ContDiff ENNReal in
/-- If `(σ, y) ↦ v σ y` is smooth on `ℝ × ℝ³`, then so is `(σ, y) ↦ transportPart P v σ y`, the
field `(1 / P) • ∂_σ v + (1 / 2) • v + (1 / 2) • (y·∇) v`. The derivatives of `v` in the time
and in `y` are smooth in `(σ, y)`. -/
theorem joint_transport (P : ℝ) {v : ℝ → Space → Space}
    (hV : ContDiff ℝ ∞ (fun z : ℝ × Space => v z.1 z.2)) :
    ContDiff ℝ ∞ (fun z : ℝ × Space => transportPart P v z.1 z.2) := by
  unfold transportPart
  exact (((joint_time hV).const_smul (1 / P)).add (hV.const_smul (1 / 2 : ℝ))).add
    (((joint_fderiv hV).clm_apply contDiff_snd).const_smul (1 / 2 : ℝ))

open MeasureTheory Filter in
open scoped ENNReal Topology in
/-- For every bilinear map `X : Space →L[ℝ] Space →L[ℝ] Space`,
`‖secondDerivTrace X‖ ^ 2 ≤ 3 * secondDerivSq X`. The square of a sum of three norms is at most
three times the sum of their squares, and these three squares are among the nine terms of
`secondDerivSq X`. -/
theorem secondTrace_sq_le (X : Space →L[ℝ] Space →L[ℝ] Space) : ‖secondDerivTrace X‖ ^ 2 ≤ 3 * secondDerivSq X := by
  unfold secondDerivTrace secondDerivSq
  have h1 : ‖∑ j : Fin 3, X (Breakdown.unitVector j) (Breakdown.unitVector j)‖
      ≤ ∑ j : Fin 3, ‖X (Breakdown.unitVector j) (Breakdown.unitVector j)‖ := norm_sum_le _ _
  have h0 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2 : (∑ j : Fin 3, ‖X (Breakdown.unitVector j) (Breakdown.unitVector j)‖) ^ 2
      ≤ 3 * ∑ j : Fin 3, ‖X (Breakdown.unitVector j) (Breakdown.unitVector j)‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j : Fin 3 => ‖X (Breakdown.unitVector j) (Breakdown.unitVector j)‖)
    simpa using this
  have h3 : ∑ j : Fin 3, ‖X (Breakdown.unitVector j) (Breakdown.unitVector j)‖ ^ 2
      ≤ ∑ j : Fin 3, ∑ l : Fin 3, ‖X (Breakdown.unitVector j) (Breakdown.unitVector l)‖ ^ 2 :=
    Finset.sum_le_sum fun j _ => Finset.single_le_sum
      (f := fun l => ‖X (Breakdown.unitVector j) (Breakdown.unitVector l)‖ ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ j)
  linarith

end Breakdown.Coercive

namespace Breakdown.CoerciveWeak

open MeasureTheory in
open scoped ENNReal in
/-- For every field `HW` and every point `y` of `ℝ³`, `vortGradSupWith HW y ≥ 0`: it is the
supremum over `(τ, φ)` of the norms `‖vortGradMap (HW τ (axialRot φ y))‖`. -/
theorem vortGradSupWith_nonneg (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (y : Space) : 0 ≤ vortGradSupWith HW y :=
  Real.iSup_nonneg fun _ => norm_nonneg _

open MeasureTheory Matrix in
open scoped ENNReal ComplexOrder in
/-- If `IsWeakSecondDerivState W HW B` holds, then `0 ≤ B`. The decay clause at `σ = 0`, `y = 0`
gives `‖W 0 0‖ ≤ B`. -/
theorem decay_nonneg {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {B : ℝ}
    (hW : IsWeakSecondDerivState W HW B) : 0 ≤ B :=
  (norm_nonneg _).trans ((hW.decay 0 0).1.trans (by rw [norm_zero, add_zero, div_one]))

end Breakdown.CoerciveWeak
