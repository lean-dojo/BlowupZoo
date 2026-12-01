/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.PotThetaScalar
public import Mathlib.Analysis.Calculus.Rademacher
public import NavierStokes.Unforced.Cert.StatementLemmas

/-!
# Decay of a vector potential from the decay of its scalar components

A vector potential of a potential series is a finite sum of fixed real linear maps `ℂ → ℝ³` applied
to its scalar components. From `ScalarDecayOrder h` and the two smoothness propositions,
`Breakdown.PotentialShape.potentialDecay_of_scalarParts` gives `|A| ≤ C/(1 + |y|)^h`,
`|∇A| ≤ C/(1 + |y|)^{h+1}` and, almost everywhere, `|ΔA| ≤ C/(1 + |y|)^{h+2}` for the potential `A`
of a pick. `Breakdown.PotentialShape.phiPotentialRegular_of` uses it, and
`Breakdown.PotentialShape.thetaPotentialRegular_of` uses the variant
`Breakdown.PotentialShape.potentialDecay_of_pick`.

## Motivation

A vector potential of a potential series is built from scalar components. If each component
decays at rate `h`, with one more power for each derivative, does the potential decay in the
same way, with its gradient and its Laplacian? This module proves it. It serves the
potentials of the adjoint defect in the cell layer, for the clause `adjoint_defect` of the
extended certificate (question `unforced`).

## The idea

A vector potential is the real part of a sum over the keys of the vectors
`((g₊ + g₋)/2, (g₊ - g₋)/(2i), g₀)` built from three complex components. So it is a finite
sum of fixed real linear maps `ℂ → ℝ³` applied to the components. Value, gradient and second
derivative pass through these maps, with the operator norms as factors. If every component
satisfies `|g| ≤ C/(1 + |y|)^h`, `|∇g| ≤ C/(1 + |y|)^{h+1}` and, almost everywhere,
`|∇²g| ≤ C/(1 + |y|)^{h+2}`, the potential has the same bounds with the sum of the constants,
and its Laplacian is at most three times its second derivative. A function whose gradient is
Lipschitz on balls, or on annuli, has a second derivative almost everywhere.

## Main results

* **all** `Breakdown.PotentialShape.potentialDecay_of_scalarParts`: from
  `ScalarSmoothAwayFromOrigin`, `ScalarSmoothNearOrigin` and `ScalarDecayOrder h`, for valid
  shape parameters and a pick with `IsPotentialPick h F pick`, there is `C` with
  `|A| ≤ C/(1 + |y|)^h`, `|∇A| ≤ C/(1 + |y|)^{h+1}` and, almost everywhere,
  `|ΔA| ≤ C/(1 + |y|)^{h+2}` for the vector potential `A`.
* **all** `Breakdown.PotentialShape.potentialDecay_of_pick`: the same from `ScalarDecayOrder h`
  when the components are differentiable, with gradients differentiable almost everywhere.
* **all** `Breakdown.PotentialShape.vectorPotential_eq_sum`: the vector potential is the sum
  over the keys and the three components of `componentMap` applied to the component.
* **definition** `Breakdown.PotentialShape.componentMap`,
  `Breakdown.PotentialShape.componentCoordMap`: the real linear maps from a component to its
  contribution in `ℝ³` and in `ℂ³`.
* **general lemma** `Breakdown.PotentialShape.Internal.comboDecay`: the decay statement for a finite
  sum of real linear maps applied to scalar functions.
* **general lemma** `Breakdown.ae_differentiableAt_of_slopeOn` (in
  `NavierStokes.Unforced.Space.Coord`),
  `Breakdown.PotentialShape.ae_differentiableAt_of_annulusSlope`: a function with values in a space
  of finite dimension that is Lipschitz on every ball, or on every annulus `r ≤ |y| ≤ R` with `r >
  0`, is differentiable almost everywhere.
* **all** `Breakdown.PotentialShape.componentDifferentiable_of_smooth`,
  `Breakdown.PotentialShape.componentSecond_ae_of_smooth`: the components of a pick are
  differentiable, and their gradients are differentiable almost everywhere.

There are 9 further definitions and lemmas.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.PotThetaScalar`, which states the
three propositions on scalars. `Breakdown.PotentialShape.phiPotentialRegular_of` uses the
first result and `Breakdown.PotentialShape.thetaPotentialRegular_of` the second, with
`Breakdown.ae_differentiableAt_of_slopeOn`.

## What stays open

Nothing: the statements are proved for every pick of a potential series, given the
propositions on scalars as hypotheses.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace PotentialShape

open CertCell CertCell.GivenShape AdjointDefect

def componentCoordMap : PotComponent → (ℂ →L[ℝ] (Fin 3 → ℂ))
  | .plus => ContinuousLinearMap.pi ![ContinuousLinearMap.mul ℝ ℂ (1 / 2),
      ContinuousLinearMap.mul ℝ ℂ (1 / (2 * Complex.I)), 0]
  | .minus => ContinuousLinearMap.pi ![ContinuousLinearMap.mul ℝ ℂ (1 / 2),
      ContinuousLinearMap.mul ℝ ℂ (-(1 / (2 * Complex.I))), 0]
  | .axial => ContinuousLinearMap.pi ![0, 0, ContinuousLinearMap.id ℝ ℂ]

def componentMap (c : PotComponent) : ℂ →L[ℝ] Space := realPartVec.comp (componentCoordMap c)

theorem coordsOfComponents_eq_maps (gp gn gz : ℂ) :
    coordsOfComponents gp gn gz =
      componentCoordMap .plus gp + componentCoordMap .minus gn + componentCoordMap .axial gz := by
  funext a
  fin_cases a <;> simp [coordsOfComponents, componentCoordMap] <;> ring_nf; (simp only [Complex.inv_I]); ring

/-- The vector potential is the sum over the keys and the three components of `componentMap` applied
to the component. -/
theorem vectorPotential_eq_sum (P : ShapeParams) (F : PotentialSeries)
    (pick : PotKeyData → PotComponent → PotScalar) (σ : ℝ) (y : Space) :
    vectorPotential P F pick σ y =
      ∑ p ∈ F.keys ×ˢ allPotComponents, componentMap p.2 (componentValue P p.1 (pick (F.data p.1)) p.2 σ y) := by
  rw [Finset.sum_product]
  unfold vectorPotential
  rw [map_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [coordsOfComponents_eq_maps]
  simp [allPotComponents, componentMap, add_assoc]

namespace Internal

variable {ι : Type*}

theorem norm_combo_le (s : Finset ι) (L : ι → ℂ →L[ℝ] Space) (v : ι → ℂ) (C : ι → ℝ) {d : ℝ}
    (hv : ∀ i ∈ s, ‖v i‖ ≤ C i / d) : ‖∑ i ∈ s, L i (v i)‖ ≤ (∑ i ∈ s, ‖L i‖ * C i) / d := by
  rw [Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [mul_div_assoc]
  exact ((L i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hv i hi) (norm_nonneg _))

theorem norm_comboDeriv_le (s : Finset ι) (L : ι → ℂ →L[ℝ] Space) (A : ι → Space →L[ℝ] ℂ) (C : ι → ℝ)
    {d : ℝ} (hA : ∀ i ∈ s, ‖A i‖ ≤ C i / d) :
    ‖∑ i ∈ s, ContinuousLinearMap.compL ℝ Space ℂ Space (L i) (A i)‖ ≤ (∑ i ∈ s, ‖L i‖ * C i) / d := by
  rw [Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [mul_div_assoc, ContinuousLinearMap.compL_apply]
  exact ((L i).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hA i hi) (norm_nonneg _))

theorem norm_comboSecond_le (s : Finset ι) (L : ι → ℂ →L[ℝ] Space) (B : ι → Space →L[ℝ] Space →L[ℝ] ℂ)
    (C : ι → ℝ) {d : ℝ} (hB : ∀ i ∈ s, ‖B i‖ ≤ C i / d) :
    ‖∑ i ∈ s, (ContinuousLinearMap.compL ℝ Space ℂ Space (L i)).comp (B i)‖ ≤
      (∑ i ∈ s, ‖L i‖ * C i) / d := by
  rw [Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [mul_div_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB i hi) (norm_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  calc ‖((ContinuousLinearMap.compL ℝ Space ℂ Space (L i)).comp (B i)) v‖ = ‖(L i).comp (B i v)‖ := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
    _ ≤ ‖L i‖ * ‖B i v‖ := (L i).opNorm_comp_le _
    _ ≤ ‖L i‖ * (‖B i‖ * ‖v‖) := mul_le_mul_of_nonneg_left ((B i).le_opNorm v) (norm_nonneg _)
    _ = ‖L i‖ * ‖B i‖ * ‖v‖ := by ring

theorem hasFDerivAt_combo (s : Finset ι) (L : ι → ℂ →L[ℝ] Space) {f : ι → Space → ℂ} {y : Space}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) y) :
    HasFDerivAt (fun x => ∑ i ∈ s, L i (f i x))
      (∑ i ∈ s, ContinuousLinearMap.compL ℝ Space ℂ Space (L i) (fderiv ℝ (f i) y)) y := by
  have := HasFDerivAt.sum (u := s) (A := fun i x => L i (f i x)) fun i hi =>
    (L i).hasFDerivAt.comp y (hf i hi).hasFDerivAt
  simpa only [Finset.sum_fn, ContinuousLinearMap.compL_apply] using this

theorem fderiv_combo (s : Finset ι) (L : ι → ℂ →L[ℝ] Space) {f : ι → Space → ℂ}
    (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    fderiv ℝ (fun x => ∑ i ∈ s, L i (f i x)) =
      fun x => ∑ i ∈ s, ContinuousLinearMap.compL ℝ Space ℂ Space (L i) (fderiv ℝ (f i) x) := by
  funext x
  exact (hasFDerivAt_combo s L fun i hi => hf i hi x).fderiv

theorem hasFDerivAt_comboDeriv (s : Finset ι) (L : ι → ℂ →L[ℝ] Space) {f : ι → Space → ℂ} {y : Space}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (fderiv ℝ (f i)) y) :
    HasFDerivAt (fun x => ∑ i ∈ s, ContinuousLinearMap.compL ℝ Space ℂ Space (L i) (fderiv ℝ (f i) x))
      (∑ i ∈ s, (ContinuousLinearMap.compL ℝ Space ℂ Space (L i)).comp (fderiv ℝ (fderiv ℝ (f i)) y)) y := by
  have := HasFDerivAt.sum (u := s)
    (A := fun i x => ContinuousLinearMap.compL ℝ Space ℂ Space (L i) (fderiv ℝ (f i) x)) fun i hi =>
    (ContinuousLinearMap.compL ℝ Space ℂ Space (L i)).hasFDerivAt.comp y (hf i hi).hasFDerivAt
  simpa only [Finset.sum_fn] using this

/-- A finite sum `∑ i ∈ s, L i (f i σ y)` of real linear maps `L i : ℂ → ℝ³` applied to scalar
functions inherits the decay of the `f i`. If each `f i σ` is differentiable with a gradient that is
differentiable almost everywhere, and `|f i| ≤ C/(1 + |y|)^h`, `|∇f i| ≤ C/(1 + |y|)^(h+1)` and,
almost everywhere, `|∇²f i| ≤ C/(1 + |y|)^(h+2)` with a constant for each `i`, then the sum
satisfies the first two bounds with one constant. The trace of its second derivative
(`secondDerivTrace`) is at most `C/(1 + |y|)^(h+2)` almost everywhere. -/
theorem comboDecay (s : Finset ι) (L : ι → ℂ →L[ℝ] Space) (f : ι → ℝ → Space → ℂ) (h : ℕ)
    (hd1 : ∀ i ∈ s, ∀ σ, Differentiable ℝ (f i σ))
    (hd2 : ∀ i ∈ s, ∀ σ, ∀ᵐ y ∂(volume : Measure Space), DifferentiableAt ℝ (fderiv ℝ (f i σ)) y)
    (hb : ∀ i ∈ s, ∃ C : ℝ, (∀ σ y, ‖f i σ y‖ ≤ C / (1 + ‖y‖) ^ h ∧
      ‖fderiv ℝ (f i σ) y‖ ≤ C / (1 + ‖y‖) ^ (h + 1)) ∧
      ∀ σ, ∀ᵐ y ∂(volume : Measure Space),
        ‖fderiv ℝ (fun x => fderiv ℝ (f i σ) x) y‖ ≤ C / (1 + ‖y‖) ^ (h + 2)) :
    ∃ C : ℝ, (∀ σ y, ‖∑ i ∈ s, L i (f i σ y)‖ ≤ C / (1 + ‖y‖) ^ h ∧
      ‖fderiv ℝ (fun x => ∑ i ∈ s, L i (f i σ x)) y‖ ≤ C / (1 + ‖y‖) ^ (h + 1)) ∧
      ∀ σ, ∀ᵐ y ∂(volume : Measure Space),
        ‖secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ (fun x' => ∑ i ∈ s, L i (f i σ x')) x) y)‖ ≤
          C / (1 + ‖y‖) ^ (h + 2) := by
  classical
  choose! C hC using hb
  set S := ∑ i ∈ s, ‖L i‖ * |C i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)
  have habs : ∀ i ∈ s, ∀ {a d : ℝ}, 0 < d → a ≤ C i / d → a ≤ |C i| / d := fun i _ a d hd ha =>
    ha.trans (by gcongr; exact le_abs_self _)
  refine ⟨3 * S, fun σ y => ⟨?_, ?_⟩, fun σ => ?_⟩
  · have hd : (0 : ℝ) < (1 + ‖y‖) ^ h := by positivity
    have := norm_combo_le s L (fun i => f i σ y) (fun i => |C i|) (d := (1 + ‖y‖) ^ h)
      fun i hi => habs i hi hd ((hC i hi).1 σ y).1
    refine this.trans ?_
    gcongr
    linarith
  · have hd : (0 : ℝ) < (1 + ‖y‖) ^ (h + 1) := by positivity
    rw [fderiv_combo s L fun i hi => hd1 i hi σ]
    have := norm_comboDeriv_le s L (fun i => fderiv ℝ (f i σ) y) (fun i => |C i|) (d := (1 + ‖y‖) ^ (h + 1))
      fun i hi => habs i hi hd ((hC i hi).1 σ y).2
    refine this.trans ?_
    gcongr
    linarith
  · filter_upwards [(Filter.eventually_all_finset s).2 fun i hi => hd2 i hi σ,
      (Filter.eventually_all_finset s).2 fun i hi => (hC i hi).2 σ] with y hy hy'
    have hd : (0 : ℝ) < (1 + ‖y‖) ^ (h + 2) := by positivity
    rw [fderiv_combo s L fun i hi => hd1 i hi σ]
    rw [(hasFDerivAt_comboDeriv s L hy).fderiv]
    refine (norm_trace_le _).trans ?_
    have := norm_comboSecond_le s L (fun i => fderiv ℝ (fderiv ℝ (f i σ)) y) (fun i => |C i|)
      (d := (1 + ‖y‖) ^ (h + 2)) fun i hi => habs i hi hd (hy' i hi)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left this (by norm_num)

end Internal

/-- A vector potential decays at rate `h`, with its gradient and its Laplacian, if its scalars do.
That is, `|A| ≤ C/(1 + |y|)^h`, `|∇A| ≤ C/(1 + |y|)^{h+1}` and, almost everywhere,
`|ΔA| ≤ C/(1 + |y|)^{h+2}`, under `ScalarDecayOrder h`, for valid shape parameters, a pick with
`IsPotentialPick h F pick`, and components that are differentiable with gradients differentiable
almost everywhere. The proof writes the potential as a sum of the maps `componentMap` applied to the
components (`vectorPotential_eq_sum`) and applies `comboDecay`. -/
theorem potentialDecay_of_pick {h : ℕ} (hdec : ScalarDecayOrder h) {P : ShapeParams} {F : PotentialSeries}
    {pick : PotKeyData → PotComponent → PotScalar} (hP : IsShapeParams P) (hF : IsPotentialPick h F pick)
    (hd1 : ∀ κ ∈ F.keys, ∀ c σ, Differentiable ℝ (componentValue P κ (pick (F.data κ)) c σ))
    (hd2 : ∀ κ ∈ F.keys, ∀ c σ, ∀ᵐ y ∂(volume : Measure Space),
      DifferentiableAt ℝ (fderiv ℝ (componentValue P κ (pick (F.data κ)) c σ)) y) :
    ∃ C : ℝ, (∀ σ y, ‖vectorPotential P F pick σ y‖ ≤ C / (1 + ‖y‖) ^ h ∧
      ‖fderiv ℝ (vectorPotential P F pick σ) y‖ ≤ C / (1 + ‖y‖) ^ (h + 1)) ∧
      ∀ σ, ∀ᵐ y ∂(volume : Measure Space),
        ‖secondDerivTrace (secondDeriv (vectorPotential P F pick σ) y)‖ ≤ C / (1 + ‖y‖) ^ (h + 2) := by
  have e : ∀ σ, vectorPotential P F pick σ = fun y => ∑ p ∈ F.keys ×ˢ allPotComponents,
      componentMap p.2 (componentValue P p.1 (pick (F.data p.1)) p.2 σ y) :=
    fun σ => funext fun y => vectorPotential_eq_sum P F pick σ y
  obtain ⟨C, h1, h2⟩ := Internal.comboDecay (F.keys ×ˢ allPotComponents) (fun p => componentMap p.2)
    (fun p σ y => componentValue P p.1 (pick (F.data p.1)) p.2 σ y) h
    (fun p hp σ => hd1 p.1 (Finset.mem_product.1 hp).1 p.2 σ)
    (fun p hp σ => hd2 p.1 (Finset.mem_product.1 hp).1 p.2 σ)
    (fun p hp => hdec P p.1 _ _ _ hP (hF.scalar p.1 (Finset.mem_product.1 hp).1 p.2)
      (axisAdmissible_of_pick hF P.azimuthOrder (Finset.mem_product.1 hp).1 p.2))
  refine ⟨C, fun σ y => ?_, fun σ => ?_⟩
  · rw [e σ]
    exact h1 σ y
  · unfold secondDeriv
    rw [e σ]
    exact h2 σ

theorem ae_differentiableAt_of_annulusSlope {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {G : Space → F}
    (hG : ∀ r R : ℝ, 0 < r → ∃ K : NNReal, LipschitzOnWith K G {y : Space | r ≤ ‖y‖ ∧ ‖y‖ ≤ R}) :
    ∀ᵐ y ∂(volume : Measure Space), DifferentiableAt ℝ G y := by
  have h : ∀ n : ℕ, ∀ᵐ y ∂(volume : Measure Space),
      y ∈ {y : Space | 1 / ((n : ℝ) + 1) < ‖y‖ ∧ ‖y‖ < (n : ℝ) + 1} → DifferentiableAt ℝ G y := by
    intro n
    obtain ⟨K, hK⟩ := hG (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (by positivity)
    filter_upwards [hK.ae_differentiableWithinAt_of_mem (μ := volume)] with y hy hyU
    have hU : IsOpen {y : Space | 1 / ((n : ℝ) + 1) < ‖y‖ ∧ ‖y‖ < (n : ℝ) + 1} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hsub : {y : Space | 1 / ((n : ℝ) + 1) < ‖y‖ ∧ ‖y‖ < (n : ℝ) + 1} ⊆
        {y : Space | 1 / ((n : ℝ) + 1) ≤ ‖y‖ ∧ ‖y‖ ≤ (n : ℝ) + 1} := fun z hz => ⟨hz.1.le, hz.2.le⟩
    exact (hy (hsub hyU)).differentiableAt (Filter.mem_of_superset (hU.mem_nhds hyU) hsub)
  rw [← ae_all_iff] at h
  have h0 : ∀ᵐ y ∂(volume : Measure Space), y ∈ ({0} : Set Space)ᶜ :=
    compl_mem_ae_iff.2 (measure_singleton (0 : Space))
  filter_upwards [h, h0] with y hy hy0
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 (by simpa using hy0)
  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖y‖ (1 / ‖y‖))
  have h1 : ‖y‖ < (n : ℝ) + 1 := by linarith [le_max_left ‖y‖ (1 / ‖y‖)]
  have h2 : 1 / ‖y‖ < (n : ℝ) + 1 := by linarith [le_max_right ‖y‖ (1 / ‖y‖)]
  have h3 : 1 / ((n : ℝ) + 1) < ‖y‖ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hpos] at h2
    linarith
  exact hy n ⟨h3, h1⟩

theorem componentDifferentiable_of_smooth {h : ℕ} (hoff : ScalarSmoothAwayFromOrigin)
    (horig : ScalarSmoothNearOrigin) {P : ShapeParams} {F : PotentialSeries}
    {pick : PotKeyData → PotComponent → PotScalar} (hP : IsShapeParams P) (hF : IsPotentialPick h F pick)
    {κ : FieldKey} (hκ : κ ∈ F.keys) (c : PotComponent) (σ : ℝ) :
    Differentiable ℝ (componentValue P κ (pick (F.data κ)) c σ) := by
  intro y
  by_cases hy : y = 0
  · subst hy
    exact (horig P κ _ _ _ σ hP (hF.scalar κ hκ c).smooth_class (axisAdmissible_of_pick hF P.azimuthOrder hκ c)
      (hF.scalar κ hκ c).start_order).1.differentiableAt (by simp)
  · exact ((hoff P κ _ _ _ σ hP (hF.scalar κ hκ c).smooth_class
      (axisAdmissible_of_pick hF P.azimuthOrder hκ c)).1 y hy).differentiableAt (by simp)

theorem componentSecond_ae_of_smooth {h : ℕ} (hoff : ScalarSmoothAwayFromOrigin) {P : ShapeParams}
    {F : PotentialSeries} {pick : PotKeyData → PotComponent → PotScalar} (hP : IsShapeParams P)
    (hF : IsPotentialPick h F pick) {κ : FieldKey} (hκ : κ ∈ F.keys) (c : PotComponent) (σ : ℝ) :
    ∀ᵐ y ∂(volume : Measure Space), DifferentiableAt ℝ (fderiv ℝ (componentValue P κ (pick (F.data κ)) c σ)) y :=
  ae_differentiableAt_of_annulusSlope fun r R hr =>
    (hoff P κ _ _ _ σ hP (hF.scalar κ hκ c).smooth_class (axisAdmissible_of_pick hF P.azimuthOrder hκ c)).2 r R hr

/-- If `ScalarSmoothAwayFromOrigin`, `ScalarSmoothNearOrigin` and `ScalarDecayOrder h` hold, the
vector potential of a pick decays at the rate `h`. For valid shape parameters and a pick with
`IsPotentialPick h F pick`, there is `C` with `|A| ≤ C/(1 + |y|)^h`, `|∇A| ≤ C/(1 + |y|)^{h+1}` and,
almost everywhere, `|ΔA| ≤ C/(1 + |y|)^{h+2}`, where `A = vectorPotential P F pick σ`. The three
hypotheses are the smoothness of the scalar components away from the origin and near it, and their
decay at the rate `h`. -/
theorem potentialDecay_of_scalarParts {h : ℕ} (hoff : ScalarSmoothAwayFromOrigin)
    (horig : ScalarSmoothNearOrigin) (hdec : ScalarDecayOrder h) {P : ShapeParams} {F : PotentialSeries}
    {pick : PotKeyData → PotComponent → PotScalar} (hP : IsShapeParams P) (hF : IsPotentialPick h F pick) :
    ∃ C : ℝ, (∀ σ y, ‖vectorPotential P F pick σ y‖ ≤ C / (1 + ‖y‖) ^ h ∧
      ‖fderiv ℝ (vectorPotential P F pick σ) y‖ ≤ C / (1 + ‖y‖) ^ (h + 1)) ∧
      ∀ σ, ∀ᵐ y ∂(volume : Measure Space),
        ‖secondDerivTrace (secondDeriv (vectorPotential P F pick σ) y)‖ ≤ C / (1 + ‖y‖) ^ (h + 2) :=
  potentialDecay_of_pick hdec hP hF (fun _ hκ c σ => componentDifferentiable_of_smooth hoff horig hP hF hκ c σ)
    (fun _ hκ c σ => componentSecond_ae_of_smooth hoff hP hF hκ c σ)

end PotentialShape

end Breakdown
