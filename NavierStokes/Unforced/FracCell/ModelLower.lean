/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StClauses

/-!
# The model form of a cell certificate is coercive

## Motivation

The steady certificate asks for a lower bound of the model form: the coercivity constant
times the squared size of the perturbation is at most the model form plus the squared row
norm of the model field plus the weighted squared pins (clause `model_lower`). In a cell
certificate this is the clause `form_nonneg`, stated for gradient fields with the symmetry of
the class. This module derives the clause of the steady certificate. It serves the analogue
with fractional dissipation (question `unforced`), in the passage from a cell certificate to
a steady certificate.

## The idea

The certificate data `c.toCertData α` define the model form, field and pins with the chosen
gradient and second derivative of `v`, which agree almost everywhere with any `G`, `H` that
make `v` a field of second order. `form_nonneg` says `0 ≤ quadForm α v G H κ Q` for class
gradient fields `Q`; unfolding `quadForm`, this is the wanted inequality, because
`size² = weightedEnergy + multiplierScale² Σ κ²`. For a general gradient field `Q`,
`ClassAverageRowsStatement` gives a class gradient field `Q'` with the same row norm of
`modelField + Q'`, since the model field is measurable and locally square integrable.

## Main results

* **all** `Breakdown.CellCert.modelLower_of`: `ChosenAgreeStatement`, `ClassAverageRowsStatement`
  and `ModelRegularStatement` give `ModelLowerStatement`: for `1 < α < 5/4`, `IsFracCell α c`,
  `p` in the box, a field of second order, every `κ` and every gradient field `Q`,
  `coercivity (size G H κ)² ≤ modelForm p v κ + (rows (modelField p v κ + Q))²
  + pinWeight Σ (modelPin p v i)²` for the certificate data `c.toCertData α`.
* **all** `Breakdown.CellCert.ModelLowerInternal.chosen_spec`: if `v` is a field of second order
  with some `G`, `H`, it is one with `chosenGrad m v` and `chosenSecond m v`.
* **general lemma** `Breakdown.CellCert.ModelLowerInternal.weightedEnergy_congr`,
  `Breakdown.CellCert.ModelLowerInternal.weightedEnergy_nonneg`: the weighted energy does not
  change on null sets, and it is nonnegative for a nonnegative weight.

## Relations

The statements are defined in `NavierStokes.Unforced.FracCell.StClauses`, and
`Breakdown.CellCert.FracCellData.quadForm` in `NavierStokes.Unforced.FracCell.Defs`.
`NavierStokes.Unforced.FracCell.CertificateOfCell` applies the theorem to
`Breakdown.CellCert.chosenAgree`, `Breakdown.CellCert.classAverageRows` and the result of
`NavierStokes.Unforced.FracCell.ModelRegular`, and feeds it into
`Breakdown.CellCert.isFracCert_of_clauses`.

## What stays open

The three statements are hypotheses of this module; other modules prove them. The inequality
itself is the clause `form_nonneg` of `IsFracCell`: it is assumed here. The cell calculus
derives it from a cell system, for `α = 501/500` only.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

open SteadyCert

namespace ModelLowerInternal

theorem chosen_spec {m : ℕ} {v : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hv : IsSecondOrderField m v G H) :
    IsSecondOrderField m v (FracCellData.chosenGrad m v) (FracCellData.chosenSecond m v) := by
  have h : ∃ G H, IsSecondOrderField m v G H := ⟨G, H, hv⟩
  unfold FracCellData.chosenGrad FracCellData.chosenSecond
  rw [dite_eq_left h, dite_eq_left h]
  exact h.choose_spec.choose_spec

theorem weightedEnergy_congr {wt : Space → ℝ} {G G' : Space → (Space →L[ℝ] Space)}
    {H H' : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hG : G =ᵐ[volume] G') (hH : H =ᵐ[volume] H') :
    weightedEnergy wt G H = weightedEnergy wt G' H' := by
  unfold weightedEnergy
  congr 1
  · exact integral_congr_ae (hH.mono fun y hy => by simp only [hy])
  · exact integral_congr_ae (hG.mono fun y hy => by simp only [hy])

theorem weightedEnergy_nonneg {wt : Space → ℝ} (hw : ∀ y, 0 ≤ wt y) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : 0 ≤ weightedEnergy wt G H := by
  unfold weightedEnergy
  have h1 : 0 ≤ ∫ y, ‖secondTrace (H y)‖ ^ 2 := integral_nonneg fun y => by positivity
  have h2 : 0 ≤ ∫ y, wt y * entrySq (G y) :=
    integral_nonneg fun y => mul_nonneg (hw y) (by unfold entrySq; positivity)
  linarith

end ModelLowerInternal

open ModelLowerInternal in
theorem modelLower_of (h1 : ChosenAgreeStatement) (h2 : ClassAverageRowsStatement) (h3 : ModelRegularStatement) :
    ModelLowerStatement := by
  intro α hα1 hα2 k N c hc p hp v G H hv κ Q hQ
  have hv' : IsSecondOrderField c.order v G H := hv
  have hch := chosen_spec hv'
  obtain ⟨hGa, hHa⟩ := h1 c.order v G H hv'
  obtain ⟨hmeas, hloc⟩ := h3 α hα1 hα2 c hc p hp v G H hv κ
  obtain ⟨Q', hQ'g, hQ'c, hrows⟩ := h2 α c hc
    (c.modelFieldOf α v (FracCellData.chosenGrad c.order v) (FracCellData.chosenSecond c.order v) κ)
    hmeas hloc Q hQ
  have hq := hc.form_nonneg v _ _ hch κ Q' hQ'g hQ'c
  have hE : weightedEnergy c.weight G H = weightedEnergy c.weight (FracCellData.chosenGrad c.order v)
      (FracCellData.chosenSecond c.order v) := weightedEnergy_congr hGa.symm hHa.symm
  have hEnn : 0 ≤ weightedEnergy c.weight G H :=
    weightedEnergy_nonneg (fun y => hc.base.weightMin_pos.le.trans (hc.base.weight_lower y)) G H
  have hS : (c.toCertData α).size G H κ ^ 2 =
      weightedEnergy c.weight G H + c.multiplierScale ^ 2 * ∑ i, κ i ^ 2 := by
    show Real.sqrt (weightedEnergy c.weight G H + c.multiplierScale ^ 2 * ∑ i, κ i ^ 2) ^ 2 = _
    exact Real.sq_sqrt (add_nonneg hEnn (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)))
  show c.coercivity * (c.toCertData α).size G H κ ^ 2 ≤
    c.formOf α v (FracCellData.chosenGrad c.order v) (FracCellData.chosenSecond c.order v) κ
      + c.toFracCertData.rows (fun y => c.modelFieldOf α v (FracCellData.chosenGrad c.order v)
          (FracCellData.chosenSecond c.order v) κ y + Q y) ^ 2
      + c.pinWeight * ∑ i, c.pinOf (FracCellData.chosenGrad c.order v) i ^ 2
  rw [hS, hE]
  unfold FracCellData.quadForm at hq
  rw [hrows] at hq
  nlinarith [hq]

end CellCert

end Breakdown
