/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsInverse
public import NavierStokes.Unforced.Torus.StatementsApproxSteps
public import PDE.Analysis.Complex.Definitions

/-!
# Lifting a finite-dimensional space of test elements to test fields, on `ℝ³` and on the torus

A bounded linear map `J` from a finite-dimensional space `E` into the span of test fields in
`Freq.X` lifts to test fields with support in one ball, and the lift transplants to a bounded linear
map into `V`. `Breakdown.Periodic.testLiftExists` proves the first claim from `Freq.TestSpanSpec`
and `Freq.EmbedLinear`. `Breakdown.Periodic.torusLiftExists` proves the second from `ToVAdd` and
`TransplantSmooth`: for `0 < T ≤ 1` and `√T b ≤ 1/8` there is `Jt : E → V` with
`Jt e = T^(1/4) toV (transplantField T (field e))`. `NavierStokes.Unforced.Torus.Main` passes both
to `Breakdown.Periodic.torusBlowup_of_parts`.

## Motivation

The right inverse of the linearized problem corrects the initial datum by an element of a
finite-dimensional space of test elements of `Freq.X`. On the torus the correction must be a
field. Can the correction be realized by test fields, and transplanted to the torus by a
bounded linear map? (question `unforced`) The module answers this for the chain `torus`.

## The idea

Every element of the span of test fields in `Freq.X` is the embedding of a test field. For a
basis of the finite-dimensional space one test field is chosen for each basis vector, and the
lift is extended linearly; a ball that contains the finitely many supports gives the radius
`b`. The embedding is linear on test fields, so the lift has the right embedding. On the
torus the map `e ↦ T^(1/4) toV (transplantField T (field e))` is linear, because
transplantation is linear and `toV` is additive and homogeneous on smooth periodic
divergence-free fields. A linear map on a finite-dimensional space is bounded.

## Main results

* **construction** `Breakdown.Periodic.testLiftExists`: the proposition `TestLiftExists`: for
  every finite-dimensional `E` and every bounded linear `J : E → Freq.X` with values in the
  span of test fields there are `b > 0` and a lift of `J` to test fields with support in the
  ball of radius `b`. Hypotheses: `Freq.TestSpanSpec` and `Freq.EmbedLinear`.
* **construction** `Breakdown.Periodic.torusLiftExists`: the proposition `TorusLiftExists`: for
  a lift, `0 < T ≤ 1` and `√T b ≤ 1/8`, there is a bounded linear map `Jt : E → V` with
  `Jt e = T^(1/4) toV (transplantField T (field e))`. Hypotheses: `ToVAdd` and
  `TransplantSmooth`.
* **all** `Breakdown.Periodic.Internal.TestLift.toV_smul`: `toV (c • f) = c • toV f` for every
  field `f` and every real `c`.
* **general lemma** `Breakdown.Periodic.Internal.TestLift.isTest_sum_smul`: a finite linear
  combination of test fields is a test field, and the embedding of the combination is the
  combination of the embeddings, if `Freq.EmbedLinear` holds.

And fourteen further lemmas on test fields, supports and coefficients.

## Relations

The propositions and the structure `Breakdown.Periodic.TestLift` are defined in
`NavierStokes.Unforced.Torus.StatementsInverse`; `ToVAdd` is defined in
`NavierStokes.Unforced.Torus.StatementsApproxSteps`. `NavierStokes.Unforced.Torus.Main` passes
both theorems to `Breakdown.Periodic.torusBlowup_of_parts`. The fractional folder reuses them
and `toV_smul`.

## What stays open

The four hypotheses named above are arguments. They are proved in the folder `FreqTr`, in
`NavierStokes.Unforced.Torus.ToVLinear` and in `NavierStokes.Unforced.Torus.Transplant`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace Internal.TestLift

/-- If `Freq.EmbedLinear` holds, a finite linear combination of test fields is a test field whose
embedding is the combination of the embeddings. That is, `Freq.embedX (∑ i ∈ s, c i • φ i) = ∑ i ∈
s, c i • Freq.embedX (φ i)`. -/
theorem isTest_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (φ : ι → Space → Space)
    (hφ : ∀ i, IsTestField (φ i)) (hL : Freq.EmbedLinear) :
    IsTestField (∑ i ∈ s, c i • φ i) ∧
      Freq.embedX (∑ i ∈ s, c i • φ i) = ∑ i ∈ s, c i • Freq.embedX (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using isTest_zero, ?_⟩
    have h := hL.2.2 0 0 (isDecayField_of_isTestField isTest_zero)
    simpa using h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := isTestField_smul (c a) (hφ a)
    refine ⟨isTestField_add h1 ih.1, ?_⟩
    rw [hL.1 _ _ (isDecayField_of_isTestField h1) (isDecayField_of_isTestField ih.1),
      hL.2.2 _ _ (isDecayField_of_isTestField (hφ a)), ih.2]

theorem tsupport_sum_smul_subset {ι : Type*} (s : Finset ι) (c : ι → ℝ) (φ : ι → Space → Space)
    (K : Set Space) (hK : IsClosed K) (hφ : ∀ i, tsupport (φ i) ⊆ K) :
    tsupport (∑ i ∈ s, c i • φ i) ⊆ K := by
  refine closure_minimal (fun x hx => ?_) hK
  by_contra hxK
  apply hx
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Pi.smul_apply, image_eq_zero_of_notMem_tsupport (fun h => hxK (hφ i h)), smul_zero]

theorem transplantField_add (μ : ℝ) (f g : Space → Space) :
    transplantField μ (f + g) = transplantField μ f + transplantField μ g := by
  funext x
  simp only [transplantField, Pi.add_apply, smul_add]

theorem transplantField_smul (μ c : ℝ) (f : Space → Space) :
    transplantField μ (c • f) = c • transplantField μ f := by
  funext x
  simp only [transplantField, Pi.smul_apply]
  exact smul_comm _ _ _

theorem weightedCoef_smul (c : ℝ) (f : Space → Space) :
    weightedCoef (c • f) = c • weightedCoef f := by
  funext k
  simp only [weightedCoef, freqTrCoef_smul, Pi.smul_apply]
  exact smul_comm _ _ _

theorem toV_coe {f : Space → Space}
    (h : ∃ hm : Memℓp (weightedCoef f) 2, (⟨weightedCoef f, hm⟩ : Seq) ∈ fieldSpace) :
    ((toV f : Seq) : Lattice → Coef) = weightedCoef f := by
  unfold toV
  rw [dite_eq_left h]
  rfl

theorem toV_of_not {f : Space → Space}
    (h : ¬ ∃ hm : Memℓp (weightedCoef f) 2, (⟨weightedCoef f, hm⟩ : Seq) ∈ fieldSpace) :
    toV f = 0 := by
  unfold toV
  rw [dite_eq_right h]

theorem toV_smul_of_eq {f g : Space → Space} (a : ℝ) (hw : weightedCoef g = a • weightedCoef f)
    (h : ∃ hm : Memℓp (weightedCoef f) 2, (⟨weightedCoef f, hm⟩ : Seq) ∈ fieldSpace) :
    (∃ hm : Memℓp (weightedCoef g) 2, (⟨weightedCoef g, hm⟩ : Seq) ∈ fieldSpace) ∧
      toV g = a • toV f := by
  obtain ⟨hm, hmem⟩ := h
  have hm' : Memℓp (weightedCoef g) 2 := by
    rw [hw]
    exact hm.const_smul a
  have heq : (⟨weightedCoef g, hm'⟩ : Seq) = a • (⟨weightedCoef f, hm⟩ : Seq) :=
    lp.ext (by rw [lp.coeFn_smul]; exact hw)
  have h' : ∃ hm : Memℓp (weightedCoef g) 2, (⟨weightedCoef g, hm⟩ : Seq) ∈ fieldSpace := by
    refine ⟨hm', ?_⟩
    rw [heq]
    exact fieldSpace.smul_mem a hmem
  refine ⟨h', Subtype.ext (lp.ext ?_)⟩
  rw [toV_coe h', Submodule.coe_smul, lp.coeFn_smul, toV_coe ⟨hm, hmem⟩, hw]

/-- `toV (c • f) = c • toV f` for every field `f` and every real `c`. -/
theorem toV_smul (c : ℝ) (f : Space → Space) : toV (c • f) = c • toV f := by
  have hw : weightedCoef (c • f) = c • weightedCoef f := weightedCoef_smul c f
  by_cases h : ∃ hm : Memℓp (weightedCoef f) 2, (⟨weightedCoef f, hm⟩ : Seq) ∈ fieldSpace
  · exact (toV_smul_of_eq c hw h).2
  · rw [toV_of_not h, smul_zero]
    by_cases hc : c = 0
    · subst hc
      by_cases h0 : ∃ hm : Memℓp (weightedCoef ((0 : ℝ) • f)) 2,
          (⟨weightedCoef ((0 : ℝ) • f), hm⟩ : Seq) ∈ fieldSpace
      · refine Subtype.ext (lp.ext ?_)
        rw [toV_coe h0, hw, zero_smul]
        rfl
      · exact toV_of_not h0
    · refine toV_of_not fun h' => h ?_
      refine (toV_smul_of_eq c⁻¹ ?_ h').1
      rw [hw, inv_smul_smul₀ hc]

end Internal.TestLift

open Internal.TestLift

/-- If `Freq.TestSpanSpec` and `Freq.EmbedLinear` hold, then `TestLiftExists` holds. For every
finite-dimensional `E` and every bounded linear `J : E → Freq.X` with values in the span of test
fields there are `b > 0` and a lift of `J` to test fields with support in the ball of radius `b`. A
lift is a linear map `field` from `E` to test fields with `Freq.embedX (field e) = J e`. -/
theorem testLiftExists (hS : Freq.TestSpanSpec) (hL : Freq.EmbedLinear) : TestLiftExists := by
  intro E _ _ _ J hJ
  classical
  let B := Module.finBasis ℝ E
  choose φ hφ hφJ using fun i => hS (J (B i)) (hJ (B i))
  have hKc : IsCompact (⋃ i, tsupport (φ i)) := isCompact_iUnion fun i => (hφ i).2.1
  obtain ⟨r, hr⟩ := hKc.isBounded.subset_closedBall (0 : Space)
  have hsub : ∀ i, tsupport (φ i) ⊆ Metric.closedBall 0 (max r 1) := fun i =>
    (subset_iUnion (fun i => tsupport (φ i)) i).trans
      (hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  have hval : ∀ e, B.constr ℝ φ e = ∑ i, B.equivFun e i • φ i := fun e =>
    B.constr_apply_fintype ℝ φ e
  refine ⟨max r 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    ⟨{ field := B.constr ℝ φ, isTest := fun e => ?_, support := fun e => ?_, embed := fun e => ?_ }⟩⟩
  · rw [hval]
    exact (isTest_sum_smul Finset.univ _ φ hφ hL).1
  · rw [hval]
    exact tsupport_sum_smul_subset _ _ _ _ Metric.isClosed_closedBall hsub
  · rw [hval, (isTest_sum_smul Finset.univ _ φ hφ hL).2]
    conv_rhs => rw [← B.sum_equivFun e]
    rw [map_sum]
    simp only [map_smul, hφJ]

/-- If `ToVAdd` and `TransplantSmooth` hold, then `TorusLiftExists` holds: a lift to test fields
transplants to a bounded linear map into `V`. For a lift `ψ : TestLift E J b` with `b > 0`,
`0 < T ≤ 1` and `√T b ≤ 1/8`, there is a bounded linear map `Jt : E → V` with
`Jt e = T^(1/4) • toV (transplantField T (ψ.field e))`. -/
theorem torusLiftExists (hA : ToVAdd) (hT : TransplantSmooth) : TorusLiftExists := by
  intro E _ _ _ J b ψ T hb hT0 hT1 hTb
  have hsh : IsShellScale T b := ⟨hT0, hT1, hb, hTb⟩
  have hprop : ∀ e, ContDiff ℝ ∞ (transplantField T (ψ.field e)) ∧
      IsPeriodic (transplantField T (ψ.field e)) ∧
        ∀ x, divergenceAt (transplantField T (ψ.field e)) x = 0 := fun e =>
    have h := hT (ψ.field e) T b (ψ.isTest e).1 (ψ.isTest e).2.2 hsh (ψ.support e)
    ⟨h.1, h.2.1, h.2.2.1⟩
  let L : E →ₗ[ℝ] V :=
    { toFun := fun e => (T ^ (1 / 4 : ℝ)) • toV (transplantField T (ψ.field e))
      map_add' := fun e e' => by
        rw [map_add, transplantField_add, hA _ _ (hprop e).1 (hprop e').1 (hprop e).2.1
          (hprop e').2.1 (hprop e).2.2 (hprop e').2.2, smul_add]
      map_smul' := fun c e => by
        rw [map_smul, transplantField_smul, toV_smul, RingHom.id_apply, smul_comm] }
  exact ⟨LinearMap.toContinuousLinearMap L, fun e => rfl⟩

end Breakdown.Periodic
