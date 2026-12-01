/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyRowParts
import PDE.Analysis.MeasureTheory.Integrability
import PDE.Analysis.Scalar.Inequalities
import PDE.Analysis.Scalar.Sums

/-!
# The moment inequality for the tests of a cell, and regularity of the mode profiles

A vector of moments of a function against finitely many tests is controlled by the norm of the
function, through the inverse Gram matrix of the tests.
`Breakdown.CertCell.Assembly.Internal.quadForm_inv_le_of_tests` proves this in a weight `w ≥ 0`:
`quadForm G⁻¹ t ≤ ∑_ℓ ∫ w ∑_c |f_ℓ, c|²` for the moments `t` and a positive definite Gram matrix
`G`. `Breakdown.CertCell.Assembly.Internal.inverseWeightedSq_rows_le` and
`Breakdown.CertCell.Assembly.scaled_rows_le` are its forms for the rows of a cell under
`RowConditions`. The bounds of the pieces of the row expansion rest on them, for example
`Breakdown.CertCell.Assembly.freqPieceBound_holds`.

## Motivation

A vector of moments of a function against finitely many test functions is controlled by the
norm of the function: this is the inequality of Bessel for a system that is not orthonormal,
with the inverse Gram matrix. The bounds of the pieces of the row expansion all rest on it.
This module proves the inequality, in general and for the rows of a cell, and collects the
integrability facts on the mode profiles. It serves the cell calculus of the chain from a cell
system (question `unforced`): the row moment expansion.

## The idea

Let `φ_i` be test functions with labels `L i`, and `G` their Gram matrix in a weight `w ≥ 0`,
with entries only between tests of the same label. Let `t_i = ∫ w ⟨f_{L i}, φ_i⟩`. For any
coefficients `u` put `ψ_ℓ = ∑_{L i = ℓ} u_i φ_i`. Pointwise
`2 Re(f conj(ψ)) - |ψ|² ≤ |f|²`. Integrating and summing over the labels gives
`2 Re⟨u, t⟩ - ⟨u, G u⟩ ≤ ∑_ℓ ∫ w |f_ℓ|²`, and the choice `u = G⁻¹ t` gives
`⟨t, G⁻¹ t⟩ ≤ ∑_ℓ ∫ w |f_ℓ|²`. For a cell the weight is `r`, the tests are the row tests and
the labels are the tested labels.

## Main results

* **general lemma** `Breakdown.CertCell.Assembly.Internal.quadForm_inv_le_of_tests`: on a measure
  space with a weight `w ≥ 0`, for tests `φ_i` and functions `f_ℓ` that are measurable with
  `w |·|²` integrable, a positive definite matrix `G` that is the Gram matrix of the tests
  within each label and zero between labels, and `t_i = ∫ w ∑_c f_{L i, c} conj(φ_i, c)`:
  `quadForm G⁻¹ t ≤ ∑_ℓ ∫ w ∑_c |f_ℓ, c|²`.
* **all** `Breakdown.CertCell.Assembly.Internal.inverseWeightedSq_rows_le`: the same for the
  rows of a cell under `RowConditions`: the inverse weighted square of the vector of moments
  for `rowGram` is at most `∑_ℓ ∫ r ∑_a |f_ℓ, a|²` over the tested labels.
* **all** `Breakdown.CertCell.Assembly.Internal.profile_integrable`: under `TrueFieldRegular`,
  for a cell tuple on a valid cell and every label `ι`, the functions `r modeVelSq ι`,
  `r modeCurlSq ι` and `r |velAt ι a|²` are integrable on the cell.
* **all** `Breakdown.CertCell.Assembly.Internal.profile_facts`,
  `Breakdown.CertCell.Assembly.Internal.sumSq_integrable`: the velocity and gradient
  amplitudes of a mode are measurable on the cell, and `r` times their squared norm is
  integrable.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.weighted_two_eq`,
  `Breakdown.CertCell.Assembly.Internal.weighted_two_le`,
  `Breakdown.CellCert.CellAnalysis.rect_nonneg_integral` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`): linearity, monotonicity in the
  coefficients and positivity of integrals `∫ r X` over a cell box.
* **all** `Breakdown.CertCell.Assembly.Internal.rowTestValue_continuous`: the values of a row
  test are continuous on the half plane.
* **general lemma** `Breakdown.CellCert.CellAnalysis.fst_nonneg` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`),
  `Breakdown.CellCert.CellAnalysis.rect_meas` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`),
  `Breakdown.CellCert.CellAnalysis.rect_compact` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`): on the rectangle of a valid
  cell box `r ≥ 0`, and the rectangle is measurable and compact.

And 13 further lemmas: pointwise inequalities for complex numbers, a sum over the rows of a
label, continuity and integrability on a rectangle, the curl of an array, and the amplitudes
of a mode as entries of `bandProfile`.

* **general lemma** `Breakdown.CertCell.Assembly.scaled_rows_le`, in the last section of the file:
  basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.CertCell.AssemblyRowParts`, which defines the row
tests and the pieces. `NavierStokes.Unforced.CertCell.AssemblyRowExpansionRest`,
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestError`,
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLongPiece`,
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionActuator` and
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionAllowance` use the inequality and the
integrability lemmas.

The module uses the shared lemmas `PDE.Analysis.integrable_weight_mul_conj` of
`PDE.Analysis.MeasureTheory.Integrability`.

## What stays open

Nothing inside the module. `TrueFieldRegular` and the positive definite Gram matrix of
`RowConditions` are hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix
open scoped ComplexOrder

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

open Coupling CellCert.CellAnalysis CellCert.CellFormula CellCalculus


/-- The moment inequality with the inverse Gram matrix, in a weight `w ≥ 0`:
`quadForm G⁻¹ t ≤ ∑ ℓ ∈ T, ∫ w ∑ c, ‖f ℓ x c‖²`. Here `t i = ∫ w ∑ c, f (L i) x c * conj (φ i x c)`
are the moments of the functions `f ℓ` against the tests `φ i`, and `G` is positive definite with
`G i i' = ∫ w ∑ c, φ i' x c * conj (φ i x c)` if `L i = L i'` and `0` otherwise. The components of
the `φ i` and of the `f ℓ`, `ℓ ∈ T`, are measurable with `w ‖·‖²` integrable, `w` is measurable and
`L i ∈ T` for all `i`. -/
theorem quadForm_inv_le_of_tests {X : Type*} [MeasurableSpace X] {μ : Measure X} {n κ : Type*} [Fintype n]
    [DecidableEq n] [DecidableEq κ] {m : ℕ} (L : n → κ) (T : Finset κ) (hL : ∀ i, L i ∈ T)
    (w : X → ℝ) (hw : ∀ᵐ x ∂μ, 0 ≤ w x) (hwm : AEStronglyMeasurable w μ)
    (φ : n → X → Fin m → ℂ) (f : κ → X → Fin m → ℂ)
    (hφ : ∀ i c, AEStronglyMeasurable (fun x => φ i x c) μ) (hf : ∀ ℓ ∈ T, ∀ c, AEStronglyMeasurable (fun x => f ℓ x c) μ)
    (hφi : ∀ i c, Integrable (fun x => w x * ‖φ i x c‖ ^ 2) μ)
    (hfi : ∀ ℓ ∈ T, ∀ c, Integrable (fun x => w x * ‖f ℓ x c‖ ^ 2) μ)
    (G : Matrix n n ℂ)
    (hG : ∀ i i', G i i' = if L i = L i' then
      ∫ x, (w x : ℂ) * ∑ c, φ i' x c * (starRingEnd ℂ) (φ i x c) ∂μ else 0)
    (hpos : G.PosDef) (t : n → ℂ)
    (ht : ∀ i, t i = ∫ x, (w x : ℂ) * ∑ c, f (L i) x c * (starRingEnd ℂ) (φ i x c) ∂μ) :
    quadForm G⁻¹ t ≤ ∑ ℓ ∈ T, ∫ x, w x * ∑ c, ‖f ℓ x c‖ ^ 2 ∂μ := by
  classical
  set c : n → ℂ := G⁻¹ *ᵥ t with hc
  have hunit : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hpos.isUnit
  have hGc : G *ᵥ c = t := by
    rw [hc, mulVec_mulVec, mul_nonsing_inv G hunit, one_mulVec]
  have hherm : Gᴴ = G := hpos.isHermitian
  have hq1 : quadForm G⁻¹ t = (star c ⬝ᵥ (G *ᵥ c)).re := by
    unfold quadForm
    rw [← hc]
    congr 1
    conv_lhs => rw [← hGc]
    rw [star_mulVec, hherm, ← dotProduct_mulVec]
  have hq2 : quadForm G⁻¹ t = 2 * (star c ⬝ᵥ t).re - (star c ⬝ᵥ (G *ᵥ c)).re := by
    rw [hq1, hGc]; ring
  set u : κ → X → Fin m → ℂ := fun ℓ x a => ∑ i, if L i = ℓ then c i * φ i x a else 0 with hu
  have hintA : ∀ i a, Integrable (fun x => (w x : ℂ) * (f (L i) x a * (starRingEnd ℂ) (φ i x a))) μ :=
    fun i a => integrable_weight_mul_conj hw hwm (hf _ (hL i) a) (hφ i a) (hfi _ (hL i) a) (hφi i a)
  have hintB : ∀ i i' a, Integrable (fun x => (w x : ℂ) * (φ i' x a * (starRingEnd ℂ) (φ i x a))) μ :=
    fun i i' a => integrable_weight_mul_conj hw hwm (hφ i' a) (hφ i a) (hφi i' a) (hφi i a)
  have I1 : star c ⬝ᵥ t = ∫ x, ∑ i, ∑ a, (starRingEnd ℂ) (c i) *
      ((w x : ℂ) * (f (L i) x a * (starRingEnd ℂ) (φ i x a))) ∂μ := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun a _ => (hintA i a).const_mul _))]
    unfold dotProduct
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum _ (fun a _ => (hintA i a).const_mul _), ht i, Pi.star_apply, RCLike.star_def,
      ← integral_const_mul]
    rw [← integral_finsetSum _ (fun a _ => (hintA i a).const_mul _)]
    congr 1
    funext x
    rw [Finset.mul_sum, Finset.mul_sum]
  have I2 : star c ⬝ᵥ (G *ᵥ c) = ∫ x, ∑ i, ∑ i', ∑ a, (if L i = L i' then (starRingEnd ℂ) (c i) * c i' else 0) *
      ((w x : ℂ) * (φ i' x a * (starRingEnd ℂ) (φ i x a))) ∂μ := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun i' _ =>
      integrable_finsetSum _ (fun a _ => (hintB i i' a).const_mul _)))]
    unfold dotProduct mulVec dotProduct
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum _ (fun i' _ => integrable_finsetSum _ (fun a _ => (hintB i i' a).const_mul _)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    show (star c) i * (G i i' * c i') = _
    rw [integral_finsetSum _ (fun a _ => (hintB i i' a).const_mul _), hG i i']
    by_cases h : L i = L i'
    · simp only [h, ite_true, Pi.star_apply, RCLike.star_def]
      rw [show ∀ A : ℂ, (starRingEnd ℂ) (c i) * (A * c i') = ((starRingEnd ℂ) (c i) * c i') * A from
        fun A => by ring]
      rw [← integral_const_mul, ← integral_finsetSum _ (fun a _ => (hintB i i' a).const_mul _)]
      congr 1
      funext x
      rw [Finset.mul_sum, Finset.mul_sum]
    · simp [h]
  have P1 : ∀ x, (∑ i, ∑ a, (starRingEnd ℂ) (c i) * ((w x : ℂ) * (f (L i) x a * (starRingEnd ℂ) (φ i x a))))
      = ∑ ℓ ∈ T, (w x : ℂ) * ∑ a, f ℓ x a * (starRingEnd ℂ) (u ℓ x a) := by
    intro x
    rw [← sum_sum_ite_eq_sum_of_mem L T hL (fun ℓ i => ∑ a, (starRingEnd ℂ) (c i) * ((w x : ℂ) * (f ℓ x a * (starRingEnd ℂ) (φ i x a))))]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    simp only [hu, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : L i = ℓ
    · simp only [h, ite_true, map_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      ring
    · simp [h]
  have P2 : ∀ x, (∑ i, ∑ i', ∑ a, (if L i = L i' then (starRingEnd ℂ) (c i) * c i' else 0) *
      ((w x : ℂ) * (φ i' x a * (starRingEnd ℂ) (φ i x a))))
      = ∑ ℓ ∈ T, (w x : ℂ) * ∑ a, u ℓ x a * (starRingEnd ℂ) (u ℓ x a) := by
    intro x
    rw [← sum_sum_ite_eq_sum_of_mem L T hL (fun ℓ i => ∑ i', ∑ a, (if ℓ = L i' then (starRingEnd ℂ) (c i) * c i' else 0) *
      ((w x : ℂ) * (φ i' x a * (starRingEnd ℂ) (φ i x a))))]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    let F : n → n → Fin m → ℂ := fun i i' a => if L i = ℓ ∧ L i' = ℓ then
      (w x : ℂ) * (c i' * φ i' x a * ((starRingEnd ℂ) (c i) * (starRingEnd ℂ) (φ i x a))) else 0
    calc _ = ∑ i, ∑ i', ∑ a, F i i' a := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases h : L i = ℓ
          · rw [ite_eq_left h]
            refine Finset.sum_congr rfl (fun i' _ => Finset.sum_congr rfl (fun a _ => ?_))
            by_cases h' : L i' = ℓ
            · have h'' : ℓ = L i' := h'.symm
              simp only [F]
              rw [ite_eq_left (show L i = ℓ ∧ L i' = ℓ from ⟨h, h'⟩)]
              rw [ite_eq_left h'']
              ring
            · have h'' : ¬ ℓ = L i' := fun e => h' e.symm
              simp only [F, h', and_false, ite_false, h'', zero_mul]
          · simp only [F, h, false_and, ite_false, Finset.sum_const_zero]
      _ = ∑ a, ∑ i', ∑ i, F i i' a := by
          rw [Finset.sum_comm]
          conv_lhs => enter [2, i']; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          simp only [hu, map_sum]
          rw [Finset.sum_mul_sum]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i' _ => Finset.sum_congr rfl (fun i _ => ?_))
          by_cases h : L i = ℓ <;> by_cases h' : L i' = ℓ <;> simp [F, h, h']
  have hg1 : Integrable (fun x => ∑ ℓ ∈ T, (w x : ℂ) * ∑ a, f ℓ x a * (starRingEnd ℂ) (u ℓ x a)) μ := by
    refine (integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ
      (fun a _ => (hintA i a).const_mul ((starRingEnd ℂ) (c i))))).congr ?_
    exact Filter.Eventually.of_forall P1
  have hg2 : Integrable (fun x => ∑ ℓ ∈ T, (w x : ℂ) * ∑ a, u ℓ x a * (starRingEnd ℂ) (u ℓ x a)) μ := by
    refine (integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun i' _ =>
      integrable_finsetSum Finset.univ (fun a _ => (hintB i i' a).const_mul
        (if L i = L i' then (starRingEnd ℂ) (c i) * c i' else 0))))).congr ?_
    exact Filter.Eventually.of_forall P2
  have hR : ∀ ℓ ∈ T, Integrable (fun x => w x * ∑ a, ‖f ℓ x a‖ ^ 2) μ := by
    intro ℓ hℓ
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ (fun a _ => hfi ℓ hℓ a)
  have E1 : (star c ⬝ᵥ t).re = ∫ x, (∑ ℓ ∈ T, (w x : ℂ) * ∑ a, f ℓ x a * (starRingEnd ℂ) (u ℓ x a)).re ∂μ := by
    rw [I1, integral_congr_ae (Filter.Eventually.of_forall P1)]
    exact (integral_re hg1).symm
  have E2 : (star c ⬝ᵥ (G *ᵥ c)).re = ∫ x, (∑ ℓ ∈ T, (w x : ℂ) * ∑ a, u ℓ x a * (starRingEnd ℂ) (u ℓ x a)).re ∂μ := by
    rw [I2, integral_congr_ae (Filter.Eventually.of_forall P2)]
    exact (integral_re hg2).symm
  have h1r : Integrable (fun x => 2 * (∑ ℓ ∈ T, (w x : ℂ) * ∑ a, f ℓ x a * (starRingEnd ℂ) (u ℓ x a)).re) μ :=
    hg1.re.const_mul 2
  have h2r : Integrable (fun x => (∑ ℓ ∈ T, (w x : ℂ) * ∑ a, u ℓ x a * (starRingEnd ℂ) (u ℓ x a)).re) μ := hg2.re
  rw [hq2, E1, E2, ← integral_const_mul, ← integral_sub h1r h2r, ← integral_finsetSum _ hR]
  refine integral_mono_ae (h1r.sub h2r) (integrable_finsetSum _ hR) ?_
  filter_upwards [hw] with x hx
  simp only [Complex.re_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun ℓ _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]
  have h := mul_le_mul_of_nonneg_left (two_re_mul_conj_sub_le (f ℓ x a) (u ℓ x a)) hx
  linarith


theorem integrableOn_rect_of_continuous {K : CellBox} {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn g K.rect :=
  hg.continuousOn.integrableOn_compact (CellCert.CellAnalysis.rect_compact K)

theorem ae_rect_first_nonneg {K : CellBox} (hK : IsCellBox K) : ∀ᵐ p ∂(volume.restrict K.rect), 0 ≤ p.1 :=
  ae_restrict_of_forall_mem (CellCert.CellAnalysis.rect_meas K) (fun _ hp => CellCert.CellAnalysis.fst_nonneg _ hK hp)

section Rows

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

/-- The values `rowTestValue D K B i p a` of a row test are continuous in the point `p` of the
plane. -/
theorem rowTestValue_continuous {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (i : Fin B.rowCount) (a : Fin 3) :
    Continuous (fun p => rowTestValue D K B i p a) :=
  cellPoly_eval_continuous _ _

/-- Under `RowConditions`, the moments `t` of functions `f ℓ` against the row tests of a cell `K`
are bounded through the inverse of `rowGram`. Precisely, `inverseWeightedSq (rowGram D K (A.blocks
K)) t ≤ ∑ ℓ ∈ D.mesh.tested K, ∫ r ∑ a, ‖f ℓ p a‖²`, where `t i = ∫ r ∑ a, f ((A.blocks K).rowLabel
i) p a * conj (rowTestValue D K (A.blocks K) i p a)` and the integrals are over the rectangle of the
cell, `p = (r, z)`. For each tested label `ℓ` and each `a`, `f ℓ p a` is measurable in `p` on the
rectangle and `r ‖f ℓ p a‖²` is integrable there. -/
theorem inverseWeightedSq_rows_le (A : AssemblyEntry D R) (hC : RowConditions D R A) (K : Fin D.mesh.count)
    (f : ℤ × ℤ → ℝ × ℝ → Fin 3 → ℂ)
    (hfm : ∀ ℓ ∈ D.mesh.tested K, ∀ a, AEStronglyMeasurable (fun p => f ℓ p a) (volume.restrict (D.mesh.box K).rect))
    (hfi : ∀ ℓ ∈ D.mesh.tested K, ∀ a, IntegrableOn (fun p => p.1 * ‖f ℓ p a‖ ^ 2) (D.mesh.box K).rect)
    (t : Fin (A.blocks K).rowCount → ℂ)
    (ht : ∀ i, t i = ∫ p in (D.mesh.box K).rect, (p.1 : ℂ) *
      ∑ a, f ((A.blocks K).rowLabel i) p a * (starRingEnd ℂ) (rowTestValue D K (A.blocks K) i p a)) :
    inverseWeightedSq (rowGram D K (A.blocks K)) t
      ≤ ∑ ℓ ∈ D.mesh.tested K, ∫ p in (D.mesh.box K).rect, p.1 * ∑ a, ‖f ℓ p a‖ ^ 2 := by
  classical
  have hK : IsCellBox (D.mesh.box K) := hC.mesh_valid.box_valid K
  unfold inverseWeightedSq
  refine quadForm_inv_le_of_tests (A.blocks K).rowLabel (D.mesh.tested K) (hC.label_tested K) (fun p : ℝ × ℝ => p.1)
    (ae_rect_first_nonneg hK) continuous_fst.aestronglyMeasurable
    (fun i p a => rowTestValue D K (A.blocks K) i p a) f
    (fun i a => (rowTestValue_continuous D K (A.blocks K) i a).aestronglyMeasurable) hfm
    (fun i a => integrableOn_rect_of_continuous
      (continuous_fst.mul ((rowTestValue_continuous D K (A.blocks K) i a).norm.pow 2)))
    hfi _ ?_ (hC.gram_pos K) t ht
  intro i i'
  unfold rowGram
  split_ifs with h
  · refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
    simp only [rowTestValue, rowTestPoly, testAt, h]
  · rfl

theorem velAt_eq_bandProfile (ι : ℤ × ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (a : Fin 3) (p : ℝ × ℝ) : velAt D.azimuthOrder ι v a p = bandProfile D ι v G p ⟨9 + a.val, by omega⟩ := by
  unfold bandProfile pairVec
  rw [dite_eq_right (by show ¬ (9 + a.val < 9); omega)]
  unfold velArray
  congr 1
  ext
  simp only
  omega

theorem gradAt_eq_bandProfile (ι : ℤ × ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (a b : Fin 3) (p : ℝ × ℝ) :
    gradAt D.azimuthOrder ι G a b p = bandProfile D ι v G p ⟨3 * a.val + b.val, by omega⟩ := by
  unfold bandProfile pairVec
  rw [dite_eq_left (by show 3 * a.val + b.val < 9; omega)]
  unfold gradArray
  congr 1
  · ext; simp only; omega
  · ext; simp only; omega

theorem profile_facts (hTF : TrueFieldRegular D) {K : Fin D.mesh.count} {q : Fin k → ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} {κ : Fin k → ℝ} {F Pg : ℝ → Space → Space}
    (ht : IsCellTuple D K q v G H g κ F Pg) (ι : ℤ × ℤ) :
    (∀ a, AEStronglyMeasurable (fun p => velAt D.azimuthOrder ι v a p) (volume.restrict (D.mesh.box K).rect)) ∧
    (∀ a b, AEStronglyMeasurable (fun p => gradAt D.azimuthOrder ι G a b p) (volume.restrict (D.mesh.box K).rect)) ∧
    IntegrableOn (fun p => p.1 * (sumSq (gradArray D.azimuthOrder ι G p) + vecSq (velArray D.azimuthOrder ι v p)))
      (D.mesh.box K).rect := by
  obtain ⟨hm, hi⟩ := (hTF.1 K q v G H g κ F Pg ht).1 ι
  refine ⟨fun a => ?_, fun a b => ?_, ?_⟩
  · simp only [velAt_eq_bandProfile D ι v G]
    exact hm _
  · simp only [gradAt_eq_bandProfile D ι v G]
    exact hm _
  · refine hi.congr (Filter.Eventually.of_forall (fun p => ?_))
    simp only [bandProfile, CellCert.CellAnalysis.norms_pairVec]

theorem integrableOn_of_le_weighted {K : CellBox} (hK : IsCellBox K) {X Y : ℝ × ℝ → ℝ} {c : ℝ}
    (hY : IntegrableOn (fun p => p.1 * Y p) K.rect) (hX : AEStronglyMeasurable X (volume.restrict K.rect))
    (hle : ∀ p, 0 ≤ X p ∧ X p ≤ c * Y p) : IntegrableOn (fun p => p.1 * X p) K.rect := by
  refine Integrable.mono' (hY.const_mul c) (continuous_fst.aestronglyMeasurable.mul hX) ?_
  filter_upwards [ae_rect_first_nonneg hK] with p hp
  rw [Real.norm_of_nonneg (mul_nonneg hp (hle p).1)]
  have := mul_le_mul_of_nonneg_left (hle p).2 hp
  linarith

/-- Under `TrueFieldRegular`, for a cell tuple on a valid cell, `r` times the squared velocity and
curl of each mode `ι` are integrable on the cell. Precisely, `r modeVelSq D ι v`,
`r modeCurlSq D ι G` and `r ‖velAt D.azimuthOrder ι v a‖²` for each `a` are integrable on the
rectangle `(D.mesh.box K).rect`, with `p = (r, z)`. -/
theorem profile_integrable (hTF : TrueFieldRegular D) {K : Fin D.mesh.count} (hK : IsCellBox (D.mesh.box K))
    {q : Fin k → ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} {κ : Fin k → ℝ} {F Pg : ℝ → Space → Space}
    (ht : IsCellTuple D K q v G H g κ F Pg) (ι : ℤ × ℤ) :
    IntegrableOn (fun p => p.1 * modeVelSq D ι v p) (D.mesh.box K).rect ∧
    IntegrableOn (fun p => p.1 * modeCurlSq D ι G p) (D.mesh.box K).rect ∧
    ∀ a, IntegrableOn (fun p => p.1 * ‖velAt D.azimuthOrder ι v a p‖ ^ 2) (D.mesh.box K).rect := by
  obtain ⟨hv, hg, hi⟩ := profile_facts D hTF ht ι
  have hvs : ∀ p, 0 ≤ vecSq (velArray D.azimuthOrder ι v p) := fun p => by unfold vecSq; positivity
  have hss : ∀ p, 0 ≤ sumSq (gradArray D.azimuthOrder ι G p) := fun p => by unfold sumSq; positivity
  refine ⟨?_, ?_, fun a => ?_⟩
  · refine integrableOn_of_le_weighted (c := 1) hK hi (by unfold modeVelSq; fun_prop) (fun p => ⟨?_, ?_⟩)
    · unfold modeVelSq; positivity
    · have : modeVelSq D ι v p = vecSq (velArray D.azimuthOrder ι v p) := rfl
      rw [this]; linarith [hss p]
  · have hc : ∀ i, AEStronglyMeasurable (fun p => curlComp (gradArray D.azimuthOrder ι G p) i)
        (volume.restrict (D.mesh.box K).rect) := by
      intro i
      unfold curlComp gradArray
      fun_prop
    refine integrableOn_of_le_weighted (c := 2) hK hi (by unfold modeCurlSq; fun_prop) (fun p => ⟨?_, ?_⟩)
    · unfold modeCurlSq; positivity
    · have h1 : modeCurlSq D ι G p = curlSq (gradArray D.azimuthOrder ι G p) := rfl
      rw [h1]; linarith [CellCert.CellAnalysis.curlSq_le_two (gradArray D.azimuthOrder ι G p), hvs p]
  · refine integrableOn_of_le_weighted (c := 1) hK hi ((hv a).norm.pow 2) (fun p => ⟨by positivity, ?_⟩)
    have : ‖velAt D.azimuthOrder ι v a p‖ ^ 2 ≤ vecSq (velArray D.azimuthOrder ι v p) := by
      unfold vecSq
      exact Finset.single_le_sum (f := fun b => ‖velArray D.azimuthOrder ι v p b‖ ^ 2)
        (fun b _ => by positivity) (Finset.mem_univ a)
    linarith [hss p]

theorem sumSq_integrable (hTF : TrueFieldRegular D) {K : Fin D.mesh.count} (hK : IsCellBox (D.mesh.box K))
    {q : Fin k → ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} {κ : Fin k → ℝ} {F Pg : ℝ → Space → Space}
    (ht : IsCellTuple D K q v G H g κ F Pg) (ι : ℤ × ℤ) :
    IntegrableOn (fun p => p.1 * sumSq (gradArray D.azimuthOrder ι G p)) (D.mesh.box K).rect := by
  obtain ⟨_, hg, hi⟩ := profile_facts D hTF ht ι
  refine integrableOn_of_le_weighted (c := 1) hK hi (by unfold sumSq gradArray; fun_prop)
    (fun p => ⟨by unfold sumSq; positivity, ?_⟩)
  have : 0 ≤ vecSq (velArray D.azimuthOrder ι v p) := by unfold vecSq; positivity
  linarith

theorem weighted_two_eq {K : CellBox} {X Z : ℝ × ℝ → ℝ}
    (hXi : IntegrableOn (fun p => p.1 * X p) K.rect) (hZi : IntegrableOn (fun p => p.1 * Z p) K.rect) (c e1 e2 : ℝ) :
    c * ∫ p in K.rect, p.1 * (e1 * X p + e2 * Z p)
      = (c * e1) * (∫ p in K.rect, p.1 * X p) + (c * e2) * (∫ p in K.rect, p.1 * Z p) := by
  have e : (fun p : ℝ × ℝ => p.1 * (e1 * X p + e2 * Z p)) = fun p => e1 * (p.1 * X p) + e2 * (p.1 * Z p) := by
    funext p; ring
  rw [e, integral_add (f := fun p : ℝ × ℝ => e1 * (p.1 * X p)) (g := fun p : ℝ × ℝ => e2 * (p.1 * Z p))
    (hXi.const_mul e1) (hZi.const_mul e2), integral_const_mul, integral_const_mul]
  ring

theorem weighted_two_le {K : CellBox} (hK : IsCellBox K) {X Z : ℝ × ℝ → ℝ}
    (hXi : IntegrableOn (fun p => p.1 * X p) K.rect) (hZi : IntegrableOn (fun p => p.1 * Z p) K.rect)
    (hX : ∀ p, 0 ≤ X p) (hZ : ∀ p, 0 ≤ Z p) {a c a' c' : ℝ} (ha : a ≤ a') (hc : c ≤ c') :
    a * (∫ p in K.rect, p.1 * X p) + c * (∫ p in K.rect, p.1 * Z p)
      ≤ ∫ p in K.rect, p.1 * (a' * X p + c' * Z p) := by
  have h := weighted_two_eq hXi hZi 1 a' c'
  rw [one_mul, one_mul, one_mul] at h
  rw [h]
  have h1 := CellCert.CellAnalysis.rect_nonneg_integral hK hX
  have h3 := CellCert.CellAnalysis.rect_nonneg_integral hK hZ
  nlinarith [mul_le_mul_of_nonneg_right ha h1, mul_le_mul_of_nonneg_right hc h3]

end Rows

end Internal

end Assembly

end CertCell

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.Assembly

open MeasureTheory Matrix in
open scoped ComplexOrder in
/-- Assume `RowConditions D R A`. For the tested labels `ℓ` of a cell `K`, let `c ℓ > 0`, let each
`p ↦ f ℓ p a` be a.e. strongly measurable and `p.1 * ‖f ℓ p a‖²` integrable on its rectangle,
and let `t i = ∫ p.1 * ∑ a, f (rowLabel i) p a * conj (rowTestValue i p a)` over it. Then
`inverseWeightedSq (scaledRowGram D K (A.blocks K) c) t ≤ ∑ ℓ, c ℓ * ∫ p.1 * ∑ a, ‖f ℓ p a‖²`. -/
theorem scaled_rows_le {k : ℕ} {C : Type} {nE : ℕ} {nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (A : AssemblyEntry D R) (hC : RowConditions D R A) (K : Fin D.mesh.count)
    (c : ℤ × ℤ → ℝ) (hc : ∀ ℓ ∈ D.mesh.tested K, 0 < c ℓ)
    (f : ℤ × ℤ → ℝ × ℝ → Fin 3 → ℂ)
    (hfm : ∀ ℓ ∈ D.mesh.tested K, ∀ a, AEStronglyMeasurable (fun p => f ℓ p a) (volume.restrict (D.mesh.box K).rect))
    (hfi : ∀ ℓ ∈ D.mesh.tested K, ∀ a, IntegrableOn (fun p => p.1 * ‖f ℓ p a‖ ^ 2) (D.mesh.box K).rect)
    (t : Fin (A.blocks K).rowCount → ℂ)
    (ht : ∀ i, t i = ∫ p in (D.mesh.box K).rect, (p.1 : ℂ) *
      ∑ a, f ((A.blocks K).rowLabel i) p a * (starRingEnd ℂ) (rowTestValue D K (A.blocks K) i p a)) :
    Coupling.inverseWeightedSq (Assembly.scaledRowGram D K (A.blocks K) c) t
      ≤ ∑ ℓ ∈ D.mesh.tested K, c ℓ * ∫ p in (D.mesh.box K).rect, p.1 * ∑ a, ‖f ℓ p a‖ ^ 2 := by
  classical
  have hsc : Assembly.scaledRowGram D K (A.blocks K) c = Matrix.of fun i i' => Assembly.rowGram D K (A.blocks K) i i' / ((c ((A.blocks K).rowLabel i) : ℝ) : ℂ) := rfl
  have hblock : ∀ i i', c ((A.blocks K).rowLabel i) ≠ c ((A.blocks K).rowLabel i') → Assembly.rowGram D K (A.blocks K) i i' = 0 := by
    intro i i' h
    unfold Assembly.rowGram
    rw [ite_eq_right]
    intro hl
    exact h (by rw [hl])
  unfold Coupling.inverseWeightedSq
  rw [hsc, Coupling.quadForm_inv_diagonal_scaled (Assembly.rowGram D K (A.blocks K)) (fun i => c ((A.blocks K).rowLabel i))
    (fun i => hc _ (hC.label_tested K i)) hblock t]
  let f' : ℤ × ℤ → ℝ × ℝ → Fin 3 → ℂ := fun ℓ p a => ((Real.sqrt (c ℓ) : ℝ) : ℂ) * f ℓ p a
  have hn : ∀ ℓ ∈ D.mesh.tested K, ∀ p a, ‖f' ℓ p a‖ ^ 2 = c ℓ * ‖f ℓ p a‖ ^ 2 := by
    intro ℓ hℓ p a
    simp only [f', norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hc ℓ hℓ).le]
  have hb := Internal.inverseWeightedSq_rows_le D R A hC K f'
    (fun ℓ hℓ a => aestronglyMeasurable_const.mul (hfm ℓ hℓ a))
    (fun ℓ hℓ a => by
      refine ((hfi ℓ hℓ a).const_mul (c ℓ)).congr (Filter.Eventually.of_forall (fun p => ?_))
      simp only [hn ℓ hℓ]
      ring)
    (fun i => ((Real.sqrt (c ((A.blocks K).rowLabel i)) : ℝ) : ℂ) * t i) (by
      intro i
      rw [ht i, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
      simp only [f', Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      ring)
  unfold Coupling.inverseWeightedSq at hb
  refine hb.trans (le_of_eq (Finset.sum_congr rfl (fun ℓ hℓ => ?_)))
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
  simp only [hn ℓ hℓ, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  ring

end Breakdown.CertCell.Assembly
