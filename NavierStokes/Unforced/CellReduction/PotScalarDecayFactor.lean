/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.PotScalarDecayCells
import PDE.Analysis.Scalar.Discrete

/-!
# On the last cell a spline is `(t - 1)^z` times a sum of functions of `t` and of `x`

A spline that vanishes to order `z` at `t = 1` factors on its last cell in `t` as `(t - 1)^z` times
a polynomial in `t`. `Breakdown.PotentialShape.Internal.ScalarDecay.lastCell_factor` proves this for
a jet spline `H` with `EndVanishOrder H z`: there are `tb < 1` and `D` such that for every `x` some
polynomial `r` of degree at most `D` gives `H(t, x) = (t - 1)^z r(t)` for `t ≥ tb`. Three lemmas on
the class `SlopeRegular` follow. `Breakdown.PotentialShape.Internal.ScalarDecay.far_decay` in
`NavierStokes.Unforced.CellReduction.PotScalarDecay` uses all four.

## Motivation

Far from the origin the chart coordinate is in the last cell of the spline of a potential
scalar. To use the calculus of far decay the spline must be written there as the vanishing
factor `(t - 1)^z` times a function with one continuous derivative and a locally Lipschitz
derivative in `(t, x)`. This module does it. It serves the potentials of the adjoint defect
in the cell layer, for the clause `adjoint_defect` of the extended
certificate (question `unforced`).

## The idea

On the last cell in `t`, a spline that vanishes to order `z` at `t = 1` is `(t - 1)^z` times
a polynomial `r` in `t` whose degree is at most a fixed `D`; the coefficients of `r` depend
on `x`. Choose `D + 1` distinct nodes `v_k` in the last cell, below `1`. Lagrange
interpolation recovers `r` from its values at the nodes, and these values are
`A(v_k, x)/(v_k - 1)^z`. So `A(t, x) = (t - 1)^z ∑ ℓ_k(t) A(v_k, x)/(v_k - 1)^z` on the last
cell. Each term is a polynomial in `t` times a slice of the spline, and such products are
regular in the sense `SlopeRegular`.

## Main results

* **all** `Breakdown.PotentialShape.Internal.ScalarDecay.lastCell_factor`: for a jet spline
  `H` with a valid axis in `t` from `0` to `1` and `EndVanishOrder H z`, there are `tb < 1`
  and `D` such that for every `x` there is a polynomial `r` of degree at most `D` with
  `H(t, x) = (t - 1)^z r(t)` for `t ≥ tb`.
* **general lemma** `Breakdown.PotentialShape.Internal.ScalarDecay.slopeRegular_sum`,
  `Breakdown.PotentialShape.Internal.ScalarDecay.slopeRegular_slice`,
  `Breakdown.PotentialShape.Internal.ScalarDecay.slopeRegular_poly`: the class `SlopeRegular`
  (`C¹` with locally Lipschitz derivative, on `ℝ²`) contains finite sums of its members, the
  function `(t, x) ↦ G(c, x)` for a member `G`, and polynomials in `t`.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.PotScalarDecayCells`; the class
`SlopeRegular` is defined in `NavierStokes.Unforced.CertCell.ShapeTypeOneDecay`.
`Breakdown.PotentialShape.Internal.ScalarDecay.far_decay` of
`NavierStokes.Unforced.CellReduction.PotScalarDecay` uses all six results.

The module uses the shared lemmas `PDE.Analysis.eq_pow_mul_sum_lagrange_basis_eval` of
`PDE.Analysis.Scalar.Sums`, and `PDE.Analysis.exists_injective_fin_le_lt_one` of
`PDE.Analysis.Order.MinMax`.

## What stays open

Nothing: the lemmas are proved as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff Topology
open MeasureTheory Polynomial

noncomputable section

namespace Breakdown

namespace PotentialShape

open CertCell CertCell.GivenShape AdjointDefect
open CellCert.GivenFields (heightRatio cellCount cellIndex weightPoly Spline)
open CertCell.GivenShape.Internal.KeyDecay

namespace Internal.ScalarDecay

/-- A jet spline `H` with `EndVanishOrder H z` has the factor `(t - 1)^z` near `t = 1`. Precisely,
if `H.tAxis` is a valid axis from `0` to `1` and `z ≤ H.tAxis.depth`, there are `tb < 1` and `D`
such that for every `x` there is a polynomial `r` of degree at most `D` with
`H.toSpline.evalHalf t x = (t - 1)^z r(t)` for `t ≥ tb`. -/
theorem lastCell_factor (H : JetSpline) (ht : IsJetAxis H.tAxis 0 1) {z : ℕ} (hz : z ≤ H.tAxis.depth)
    (hv : EndVanishOrder H z) :
    ∃ tb < 1, ∃ D : ℕ, ∀ x : ℝ, ∃ r : ℂ[X], r.natDegree ≤ D ∧
      ∀ t : ℝ, tb ≤ t → H.toSpline.evalHalf t x = ((t : ℂ) - 1) ^ z * r.eval (t : ℂ) := by
  set N := cellCount H.tAxis.breaks with hN
  have hN1 : 1 ≤ N := length_two_le one_pos ht.first ht.last
  have hbd := lt_and_lt_of_mem_dropLast_drop ht.sorted ht.first ht.last
  obtain ⟨m, hm1, hmI⟩ := exists_lt_forall_mem_list_le (lo := 0) (hi := 1) one_pos
    (I := (H.tAxis.breaks.drop 1).dropLast) fun b hb => (hbd b hb).2
  set i := N - 1 with hi
  set bb : ℝ := H.tAxis.breaks.getD (i + 1) 0 with hbb
  have hbb1 : bb = 1 := by
    rw [hbb, show i + 1 = N by omega]
    exact getD_last ht.last
  have hlen : N < H.tAxis.breaks.length := by
    have : N = H.tAxis.breaks.length - 1 := rfl
    omega
  have hab : H.tAxis.breaks.getD i 0 ≠ bb :=
    (getD_lt_getD_of_pairwise_lt ht.sorted (Nat.lt_succ_self i) (by omega)).ne
  have hdiv : ∀ d, (∀ e, H.coef d e = 0) ∨ (X - C (bb : ℂ)) ^ z ∣ H.tAxis.dofPoly i d := by
    intro d
    cases d with
    | node k p =>
      by_cases hp : p < H.tAxis.depth
      · by_cases hk : k = i
        · right
          refine dvd_of_iterate_derivative fun o ho => ?_
          rw [JetAxis.dofPoly, ite_eq_left hp, ite_eq_left hk]
          exact iterate_derivative_nodalLeft_eval_right _ p o hab (lt_of_lt_of_le ho hz)
        · by_cases hk1 : k = i + 1
          · by_cases hpz : p < z
            · left
              intro e
              rw [hk1, show i + 1 = N by omega]
              exact hv p hpz e
            · right
              refine dvd_of_iterate_derivative fun o ho => ?_
              rw [JetAxis.dofPoly, ite_eq_left hp, ite_eq_right hk, ite_eq_left hk1]
              rw [iterate_derivative_nodalRight_eval_right _ p o hab (lt_of_lt_of_le ho hz), ite_eq_right (by omega)]
          · right
            rw [JetAxis.dofPoly, ite_eq_left hp, ite_eq_right hk, ite_eq_right hk1]
            exact dvd_zero _
      · right
        rw [JetAxis.dofPoly, ite_eq_right hp]
        exact dvd_zero _
    | bubble i' s =>
      right
      rw [JetAxis.dofPoly]
      split_ifs
      · exact dvd_of_iterate_derivative fun o ho =>
          iterate_derivative_bubblePoly_eval_right _ s o _ _ (lt_of_lt_of_le ho hz)
      · exact dvd_zero _
  have hmon : ((X - C (bb : ℂ)) ^ z).Monic := (monic_X_sub_C _).pow z
  set Q : JetDof → ℂ[X] := fun d => H.tAxis.dofPoly i d /ₘ (X - C (bb : ℂ)) ^ z with hQdef
  have hQ : ∀ d e (u : ℂ), H.coef d e * (H.tAxis.dofPoly i d).eval u =
      H.coef d e * ((u - bb) ^ z * (Q d).eval u) := by
    intro d e u
    rcases hdiv d with h | h
    · rw [h e, zero_mul, zero_mul]
    · have e1 := modByMonic_add_div (H.tAxis.dofPoly i d) ((X - C (bb : ℂ)) ^ z)
      rw [(modByMonic_eq_zero_iff_dvd hmon).2 h, zero_add] at e1
      conv_lhs => rw [← e1]
      simp [hQdef]
  have hci : ∀ t : ℝ, m ≤ t → cellIndex H.tAxis.breaks t = i := fun t ht' =>
    CellCert.GivenFields.cellIndex_top _ _ fun b hb => (hmI b hb).trans ht'
  refine ⟨m, hm1, ∑ d ∈ H.tAxis.dofs, (Q d).natDegree, fun x => ?_⟩
  set j := cellIndex H.xAxis.breaks x
  refine ⟨∑ d ∈ H.tAxis.dofs, ∑ e ∈ H.xAxis.dofs, C (H.coef d e * (H.xAxis.dofPoly j e).eval (x : ℂ)) * Q d,
    ?_, fun t ht' => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun d hd => natDegree_sum_le_of_forall_le _ _ fun e _ => ?_
    exact natDegree_C_mul_le _ _ |>.trans (Finset.single_le_sum (f := fun d => (Q d).natDegree)
      (fun _ _ => Nat.zero_le _) hd)
  · rw [evalHalf_eq, hci t ht', eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [eval_mul, eval_C]
    have h1 := hQ d e (t : ℂ)
    rw [hbb1] at h1
    push_cast at h1
    linear_combination (H.xAxis.dofPoly j e).eval (x : ℂ) * h1

theorem slopeRegular_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ → ℂ) (h : ∀ k ∈ s, SlopeRegular (f k)) :
    SlopeRegular (fun p => ∑ k ∈ s, f k p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_reg 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem slopeRegular_slice {G : ℝ × ℝ → ℂ} (hG : SlopeRegular G) (c : ℝ) :
    SlopeRegular (fun p : ℝ × ℝ => G (c, p.2)) := by
  have hφ : ContDiff ℝ 1 (fun p : ℝ × ℝ => (c, p.2)) := contDiff_const.prodMk contDiff_snd
  set L0 : ℝ × ℝ →L[ℝ] ℝ × ℝ := (0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hd : ∀ p : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => (c, p.2)) L0 p := fun p =>
    (hasFDerivAt_const c p).prodMk (hasFDerivAt_snd)
  have he : fderiv ℝ (fun p : ℝ × ℝ => G (c, p.2)) =
      fun p => (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℂ).flip L0 (fderiv ℝ G (c, p.2)) := by
    funext p
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => G (c, p.2)) ((fderiv ℝ G (c, p.2)).comp L0) p :=
      ((hG.1.differentiable one_ne_zero) (c, p.2)).hasFDerivAt.comp p (hd p)
    rw [h2.fderiv]
    rfl
  refine ⟨hG.1.comp hφ, ?_⟩
  rw [he]
  exact ((ContinuousLinearMap.lipschitzWith _).locallyLipschitz.comp (hG.2.comp hφ.locallyLipschitz))

theorem slopeRegular_poly (q : ℂ[X]) : SlopeRegular (fun p : ℝ × ℝ => q.eval (p.1 : ℂ)) := by
  have h := Polynomial.contDiff_aeval (𝕜 := ℂ) q 2
  simp only [Polynomial.coe_aeval_eq_eval] at h
  refine SlopeRegular.of_contDiff ?_
  exact (h.restrict_scalars ℝ).comp (Complex.ofRealCLM.contDiff.comp contDiff_fst)

end Internal.ScalarDecay

end PotentialShape

end Breakdown
