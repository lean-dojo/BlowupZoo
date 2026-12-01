/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StClauses
public import NavierStokes.Unforced.FracCert.DefsLemmas

/-!
# The chosen weak derivatives of a field agree with any other weak derivatives

## Motivation

The certificate data of a cell certificate must be functions of the perturbation `v` alone,
while the forms of the cell certificate take `v` with a gradient `G` and a second derivative
`H`. The data are therefore defined with derivatives chosen by the axiom of choice
(`chosenGrad`, `chosenSecond`). This module shows that the choice does not matter: the chosen
derivatives agree almost everywhere with any `G` and `H` that make `v` a field of second
order. It serves the analogue with fractional dissipation (question `unforced`).

## The idea

If `(v, G, H)` is a field of second order, then some pair of weak derivatives exists, and the
chosen pair `(G', H')` also makes `v` a field of second order. For each direction `e_j`, the
columns `G' e_j` and `G e_j` are locally integrable and have the same integrals against the
derivatives of all test functions, by the definition of the weak gradient. Two locally
integrable functions with the same integrals against all smooth functions with compact
support agree almost everywhere. So `G' = G` almost everywhere. The same argument for the
entries of the second derivative, with `G'` replaced by `G` under the integral, gives `H' = H`
almost everywhere.

## Main results

* **all** `Breakdown.CellCert.chosenAgree`: `ChosenAgreeStatement` holds: for every field of
  second order `(v, G, H)` of class `m`, `chosenGrad m v = G` and `chosenSecond m v = H` almost
  everywhere.
* **general lemma** `Breakdown.SteadyCert.li_col` (in `NavierStokes.Unforced.FracCert.DefsLemmas`),
  `Breakdown.CellCert.ChosenAgreeInternal.entry_local`: the columns `G e_j` and the entries `H e_i
  e_j` of measurable fields with integrable squares are locally integrable.

## Relations

The statement `Breakdown.CellCert.ChosenAgreeStatement` is in
`NavierStokes.Unforced.FracCell.StClauses`; the chosen derivatives
`Breakdown.CellCert.FracCellData.chosenGrad` and `Breakdown.CellCert.FracCellData.chosenSecond`
are in `NavierStokes.Unforced.FracCell.Defs`. The theorem is used by
`NavierStokes.Unforced.FracCell.CertificateOfCell` in the clauses on the model.

The module uses the shared lemma `Breakdown.clm_ext` of `NavierStokes.Unforced.Space.Coord`.

## What stays open

Nothing: the statement is proved for every field of second order.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

open SteadyCert

namespace ChosenAgreeInternal

theorem entry_local (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (hm : AEStronglyMeasurable H volume)
    (h2 : Integrable (fun y => ∑ i : Fin 3, ∑ j : Fin 3, ‖H y (unitVector i) (unitVector j)‖ ^ 2))
    (i j : Fin 3) : LocallyIntegrable (fun y => H y (unitVector i) (unitVector j)) volume := by
  have hmj := (hm.apply_continuousLinearMap (unitVector i)).apply_continuousLinearMap (unitVector j)
  have hL : MemLp (fun y => H y (unitVector i) (unitVector j)) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hmj).2 (h2.mono' (hmj.norm.pow 2) (ae_of_all _ fun y => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc ‖H y (unitVector i) (unitVector j)‖ ^ 2
        ≤ ∑ b : Fin 3, ‖H y (unitVector i) (unitVector b)‖ ^ 2 :=
          Finset.single_le_sum (f := fun b => ‖H y (unitVector i) (unitVector b)‖ ^ 2)
            (fun b _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, ‖H y (unitVector a) (unitVector b)‖ ^ 2 :=
          Finset.single_le_sum (f := fun a => ∑ b : Fin 3, ‖H y (unitVector a) (unitVector b)‖ ^ 2)
            (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ i)
  exact hL.locallyIntegrable (by norm_num)

end ChosenAgreeInternal

open ChosenAgreeInternal in
theorem chosenAgree : ChosenAgreeStatement := by
  intro m v G H hS
  have hex : ∃ G H, IsSecondOrderField m v G H := ⟨G, H, hS⟩
  have hS' : IsSecondOrderField m v (FracCellData.chosenGrad m v) (FracCellData.chosenSecond m v) := by
    rw [FracCellData.chosenGrad, FracCellData.chosenSecond, dite_eq_left hex, dite_eq_left hex]
    exact hex.choose_spec.choose_spec
  have hcol : ∀ j : Fin 3, (fun y => FracCellData.chosenGrad m v y (unitVector j)) =ᵐ[volume]
      fun y => G y (unitVector j) := fun j =>
    ae_eq_of_integral_contDiff_smul_eq (SteadyCert.li_col _ hS'.measurable_gradient hS'.gradient_two j)
      (SteadyCert.li_col _ hS.measurable_gradient hS.gradient_two j) fun g hg hgc => by
        have h1 := hS'.weak_gradient g ⟨hg, hgc⟩ j
        have h2 := hS.weak_gradient g ⟨hg, hgc⟩ j
        rw [h1] at h2
        exact neg_injective h2
  have hGe : FracCellData.chosenGrad m v =ᵐ[volume] G := by
    filter_upwards [ae_all_iff.2 hcol] with y hy
    exact clm_ext fun j => hy j
  refine ⟨hGe, ?_⟩
  have hent : ∀ j i : Fin 3, (fun y => FracCellData.chosenSecond m v y (unitVector j) (unitVector i)) =ᵐ[volume]
      fun y => H y (unitVector j) (unitVector i) := fun j i =>
    ae_eq_of_integral_contDiff_smul_eq (entry_local _ hS'.measurable_second hS'.second_two j i)
      (entry_local _ hS.measurable_second hS.second_two j i) fun g hg hgc => by
        have h1 := hS'.weak_second g ⟨hg, hgc⟩ i j
        have h2 := hS.weak_second g ⟨hg, hgc⟩ i j
        have h3 : (∫ y, fderiv ℝ g y (unitVector j) • FracCellData.chosenGrad m v y (unitVector i)) =
            ∫ y, fderiv ℝ g y (unitVector j) • G y (unitVector i) := by
          refine integral_congr_ae ?_
          filter_upwards [hGe] with y hy
          rw [hy]
        rw [h1, h2] at h3
        exact neg_injective h3
  have hall : ∀ᵐ y ∂volume, ∀ j i : Fin 3,
      FracCellData.chosenSecond m v y (unitVector j) (unitVector i) = H y (unitVector j) (unitVector i) := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    exact fun i => hent j i
  filter_upwards [hall] with y hy
  exact clm_ext fun j => clm_ext fun i => hy j i

end CellCert

end Breakdown
