/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Axis.Coefficients.WeightEstimates
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A complete coefficient space with compatible derivatives

The space `Bρ` of Section B.2 of the paper is built for a general positive weight. An element is a
bounded continuous array of normalized jets indexed by radial degree, parameter order and parameter.
Closed linear fundamental-theorem-of-calculus identities tie each jet to the next, so a point of the
space determines smooth coefficient functions whose derivatives are the recorded jets. The space is
closed in a Banach space and so is complete. `AxisSpace` specializes the weight to `aαβ` of (B.4).

## Main definitions

* `Window`: a nondegenerate compact parameter interval.
* `Compatible`, `CoefficientSpace`: the compatibility condition and the closed subspace of
  compatible jet arrays.
* `coefficient`: the coefficient function of an element, its zeroth jet.
* `ofJetFamily`: the element defined by a compatible jet family with a weighted bound.
* `AxisSpace`: the space `Bρ` with the weights of (B.4).

## Main results

* `isClosed_compatible`: the compatible arrays form a closed subspace.
* `coefficientSpace_complete`: the coefficient space is complete.
* `iteratedDerivWithin_coefficient`: the stored jets are the derivatives of the coefficients.
* `abs_jet_le`, `norm_le_of_jet_bound`: the norm and the weighted jet bounds control each other.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section B.2: the space `Bρ` with the norm (B.4), and its completeness.
-/

public section

noncomputable section

namespace NavierStokes.AxisCoefficientSpace

open Set MeasureTheory
open scoped Topology BoundedContinuousFunction ContDiff

/-- A fixed nondegenerate compact real parameter interval. -/
structure Window where
  /-- The left endpoint. -/
  left : ℝ
  /-- The right endpoint. -/
  right : ℝ
  /-- The left endpoint lies strictly below the right endpoint. -/
  nondegenerate : left < right

/-- The closed parameter interval of a window. -/
@[expose] def Window.interval (I : Window) : Set ℝ := Icc I.left I.right

/-- The continuous clamping map is only an extension device. Smoothness is
proved on the original closed interval, including its one-sided endpoint jets. -/
def Window.project (I : Window) : ℝ → I.interval :=
  projIcc I.left I.right I.nondegenerate.le

/-- The clamping map is continuous. -/
private theorem Window.continuous_project (I : Window) : Continuous I.project :=
  continuous_projIcc

/-- The clamping map is the identity on the window. -/
private theorem Window.project_of_mem (I : Window) {x : ℝ} (hx : x ∈ I.interval) :
    I.project x = ⟨x, hx⟩ :=
  projIcc_of_mem I.nondegenerate.le hx

/-- Ambient normalized jets with the supremum norm over both indices and
the compact parameter interval. -/
abbrev RawJets (I : Window) := ((ℕ × ℕ) × I.interval) →ᵇ ℝ

/-- Unnormalized, continuously extended `m`-th jet of coefficient `n`. -/
@[expose] def jet (I : Window) (w : ℕ → ℕ → ℝ) (A : RawJets I) (n m : ℕ) (x : ℝ) : ℝ :=
  w n m * A ((n, m), I.project x)

/-- Each extended jet is continuous in the parameter. -/
theorem continuous_jet (I : Window) (w : ℕ → ℕ → ℝ) (A : RawJets I) (n m : ℕ) :
    Continuous (jet I w A n m) := by
  exact continuous_const.mul
    (A.continuous.comp (continuous_const.prodMk I.continuous_project))

/-- The zero array has zero jets. -/
@[simp] private theorem jet_zero (I : Window) (w : ℕ → ℕ → ℝ) (n m : ℕ) (x : ℝ) :
    jet I w 0 n m x = 0 := by simp [jet]

/-- Jets are additive in the array. -/
@[simp] theorem jet_add (I : Window) (w : ℕ → ℕ → ℝ) (A B : RawJets I)
    (n m : ℕ) (x : ℝ) :
    jet I w (A + B) n m x = jet I w A n m x + jet I w B n m x := by
  simp [jet, mul_add]

/-- Jets commute with subtraction of arrays. -/
@[simp] theorem jet_sub (I : Window) (w : ℕ → ℕ → ℝ) (A B : RawJets I)
    (n m : ℕ) (x : ℝ) :
    jet I w (A - B) n m x = jet I w A n m x - jet I w B n m x := by
  simp [jet, mul_sub]

/-- Jets are homogeneous in the array. -/
@[simp] theorem jet_smul (I : Window) (w : ℕ → ℕ → ℝ) (c : ℝ) (A : RawJets I)
    (n m : ℕ) (x : ℝ) :
    jet I w (c • A) n m x = c * jet I w A n m x := by
  simp [jet]
  ring

/-- Compatibility is a FTC identity for every successive pair of
jets, throughout the full interval. -/
def Compatible (I : Window) (w : ℕ → ℕ → ℝ) (A : RawJets I) : Prop :=
  ∀ n m x, x ∈ I.interval →
    jet I w A n m x = jet I w A n m I.left +
      ∫ t in I.left..x, jet I w A n (m + 1) t

/-- The compatible arrays form a linear subspace of the ambient Banach space. -/
def compatibleSubmodule (I : Window) (w : ℕ → ℕ → ℝ) : Submodule ℝ (RawJets I) where
  carrier := {A | Compatible I w A}
  zero_mem' := by
    intro n m x hx
    simp
  add_mem' := by
    intro A B hA hB n m x hx
    simp only [jet_add]
    rw [intervalIntegral.integral_add
      ((continuous_jet I w A n (m + 1)).intervalIntegrable I.left x)
      ((continuous_jet I w B n (m + 1)).intervalIntegrable I.left x),
      hA n m x hx, hB n m x hx]
    ring
  smul_mem' := by
    intro c A hA n m x hx
    simp only [jet_smul, intervalIntegral.integral_const_mul]
    rw [hA n m x hx]
    ring

/-- Closedness follows from continuous evaluation and continuous interval
integration. This is the completeness-critical compatibility argument. -/
private theorem isClosed_compatible (I : Window) (w : ℕ → ℕ → ℝ) :
    IsClosed {A : RawJets I | Compatible I w A} := by
  simp only [Compatible, ofPred_forall]
  refine isClosed_iInter fun n ↦ isClosed_iInter fun m ↦
    isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ ?_
  have hval : ∀ y, Continuous fun A : RawJets I ↦ jet I w A n m y :=
    fun y ↦ continuous_const.mul (continuous_eval_const _)
  have hjoint : Continuous fun p : RawJets I × ℝ ↦ jet I w p.1 n (m + 1) p.2 :=
    continuous_const.mul (continuous_eval.comp (continuous_fst.prodMk
      (continuous_const.prodMk (I.continuous_project.comp continuous_snd))))
  exact isClosed_eq (hval x) ((hval I.left).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint I.left x))

/-- The coefficient space, retaining the inherited norm and linear structure. -/
abbrev CoefficientSpace (I : Window) (w : ℕ → ℕ → ℝ) := compatibleSubmodule I w

/-- The coefficient space is complete, as a closed subspace of a Banach space. -/
instance coefficientSpace_complete (I : Window) (w : ℕ → ℕ → ℝ) :
    CompleteSpace (CoefficientSpace I w) :=
  (isClosed_compatible I w).completeSpace_coe

/-- A coefficient is the zeroth jet. -/
@[expose] def coefficient (I : Window) (w : ℕ → ℕ → ℝ) (A : CoefficientSpace I w) (n : ℕ) : ℝ → ℝ :=
  jet I w A.val n 0

/-- FTC compatibility identifies the derivative within the closed interval;
this includes the corresponding one-sided endpoint derivatives. -/
theorem hasDerivWithinAt_jet (I : Window) (w : ℕ → ℕ → ℝ)
    (A : CoefficientSpace I w) (n m : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    HasDerivWithinAt (jet I w A.val n m) (jet I w A.val n (m + 1) x) I.interval x := by
  have h := ((continuous_jet I w A.val n
    (m + 1)).integral_hasStrictDerivAt I.left x).hasDerivAt.const_add
    (jet I w A.val n m I.left)
  exact h.hasDerivWithinAt.congr_of_mem (fun y hy ↦ A.property n m y hy) hx

/-- At every interior point these are the ordinary real derivatives. -/
theorem hasDerivAt_jet_interior (I : Window) (w : ℕ → ℕ → ℝ)
    (A : CoefficientSpace I w) (n m : ℕ) {x : ℝ}
    (hx : x ∈ Ioo I.left I.right) :
    HasDerivAt (jet I w A.val n m) (jet I w A.val n (m + 1) x) x :=
  (hasDerivWithinAt_jet I w A n m ⟨hx.1.le, hx.2.le⟩).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- Every stored jet is the corresponding iterated derivative of the function. -/
private theorem iteratedDerivWithin_jet (I : Window) (w : ℕ → ℕ → ℝ)
    (A : CoefficientSpace I w) (n q m : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    iteratedDerivWithin m (jet I w A.val n q) I.interval x = jet I w A.val n (q + m) x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDerivWithin_succ,
      derivWithin_congr (fun y hy ↦ ih hy) (ih hx),
      (hasDerivWithinAt_jet I w A n (q + m) hx).derivWithin (uniqueDiffOn_Icc I.nondegenerate x hx)]
    simp only [Nat.add_assoc]

/-- The `m`-th within-interval derivative of a coefficient is its `m`-th jet. -/
private theorem iteratedDerivWithin_coefficient (I : Window) (w : ℕ → ℕ → ℝ)
    (A : CoefficientSpace I w) (n m : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    iteratedDerivWithin m (coefficient I w A n) I.interval x = jet I w A.val n m x := by
  simpa only [coefficient, Nat.zero_add] using iteratedDerivWithin_jet I w A n 0 m hx

/-- The inherited norm controls every parameter derivative with its weight. -/
theorem abs_jet_le (I : Window) (w : ℕ → ℕ → ℝ) (A : CoefficientSpace I w)
    (n m : ℕ) (x : ℝ) :
    |jet I w A.val n m x| ≤ |w n m| * ‖A‖ := by
  rw [jet, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (A.val.norm_coe_le_norm ((n, m), I.project x)) (abs_nonneg _)

/-- For nonzero weights, the normalized derivative recovers exactly
the stored bounded-continuous coordinate. -/
private theorem normalized_derivative (I : Window) (w : ℕ → ℕ → ℝ)
    (hw : ∀ n m, w n m ≠ 0) (A : CoefficientSpace I w)
    (n m : ℕ) (x : I.interval) :
    iteratedDerivWithin m (coefficient I w A n) I.interval x / w n m =
      A.val ((n, m), x) := by
  rw [iteratedDerivWithin_coefficient I w A n m x.property,
    jet, I.project_of_mem x.property]
  exact mul_div_cancel_left₀ _ (hw n m)

/-- The supremum norm of (B.4) is bounded by `C` once every jet is bounded by `C` times its
weight. -/
theorem norm_le_of_jet_bound (I : Window) (w : ℕ → ℕ → ℝ) (hw : ∀ n m, 0 < w n m)
    (A : CoefficientSpace I w) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (n m : ℕ) (x : I.interval), |jet I w A.val n m x| ≤ C * w n m) : ‖A‖ ≤ C := by
  change ‖A.val‖ ≤ C
  refine (BoundedContinuousFunction.norm_le hC).2 ?_
  rintro ⟨⟨n, m⟩, x⟩
  have hx := h n m x
  rw [jet, I.project_of_mem x.property, abs_mul, abs_of_pos (hw n m), mul_comm C] at hx
  rw [Real.norm_eq_abs]
  exact le_of_mul_le_mul_left hx (hw n m)

/-- Positive weights leave no independent or invisible jet coordinates:
equality of the coefficient functions forces equality in the space. -/
theorem coefficient_ext (I : Window) (w : ℕ → ℕ → ℝ)
    (hw : ∀ n m, w n m ≠ 0) (A B : CoefficientSpace I w)
    (h : ∀ n x, x ∈ I.interval → coefficient I w A n x = coefficient I w B n x) :
    A = B := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  rintro ⟨⟨n, m⟩, x⟩
  rw [← normalized_derivative I w hw A n m x,
    ← normalized_derivative I w hw B n m x]
  congr 1
  exact iteratedDerivWithin_congr (fun y hy ↦ h n y hy) x.property

/-- Normalize a continuous jet family with a uniform weighted bound. -/
@[expose] def rawOfJetFamily (I : Window) (w : ℕ → ℕ → ℝ) (hw : ∀ n m, 0 < w n m)
    (J : ℕ → ℕ → ℝ → ℝ) (hcont : ∀ n m, ContinuousOn (J n m) I.interval)
    (C : ℝ) (hbound : ∀ n m x, x ∈ I.interval → |J n m x| ≤ C * w n m) : RawJets I :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : (ℕ × ℕ) × I.interval ↦ J p.1.1 p.1.2 p.2 / w p.1.1 p.1.2)
    (continuous_prod_of_discrete_left.mpr
      (fun p ↦ (hcont p.1 p.2).domRestrict.div_const (w p.1 p.2))) C
    (by
      rintro ⟨⟨n, m⟩, x⟩
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hw n m)]
      exact (div_le_iff₀ (hw n m)).mpr (hbound n m x x.property))

/-- The jets of the normalized raw array are the prescribed family on the window. -/
private theorem jet_rawOfJetFamily (I : Window) (w : ℕ → ℕ → ℝ) (hw : ∀ n m, 0 < w n m)
    (J : ℕ → ℕ → ℝ → ℝ) (hcont : ∀ n m, ContinuousOn (J n m) I.interval)
    (C : ℝ) (hbound : ∀ n m x, x ∈ I.interval → |J n m x| ≤ C * w n m)
    (n m : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    jet I w (rawOfJetFamily I w hw J hcont C hbound) n m x = J n m x := by
  change w n m * (J n m (I.project x) / w n m) = J n m x
  rw [I.project_of_mem hx]
  exact mul_div_cancel₀ _ (hw n m).ne'

/-- Derivative compatibility implies the closed FTC compatibility
required by the Banach-space representation. -/
theorem compatible_rawOfJetFamily (I : Window) (w : ℕ → ℕ → ℝ) (hw : ∀ n m, 0 < w n m)
    (J : ℕ → ℕ → ℝ → ℝ) (hcont : ∀ n m, ContinuousOn (J n m) I.interval)
    (hderiv : ∀ n m x, x ∈ I.interval →
      HasDerivWithinAt (J n m) (J n (m + 1) x) I.interval x)
    (C : ℝ) (hbound : ∀ n m x, x ∈ I.interval → |J n m x| ≤ C * w n m) :
    Compatible I w (rawOfJetFamily I w hw J hcont C hbound) := by
  intro n m x hx
  have hleft : I.left ∈ I.interval := ⟨le_rfl, I.nondegenerate.le⟩
  have hsub : Icc I.left x ⊆ I.interval := fun y hy ↦ ⟨hy.1, hy.2.trans hx.2⟩
  have hint : IntervalIntegrable (J n (m + 1)) volume I.left x :=
    ContinuousOn.intervalIntegrable_of_Icc hx.1 ((hcont n (m + 1)).mono hsub)
  have hFTC : (∫ t in I.left..x, J n (m + 1) t) = J n m x - J n m I.left := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      ((hcont n m).mono hsub) _ hint
    intro y hy
    exact (hderiv n m y (hsub ⟨hy.1.le, hy.2.le⟩)).hasDerivAt
      (Icc_mem_nhds hy.1 (hy.2.trans_le hx.2))
  have hintEq : (∫ t in I.left..x,
      jet I w (rawOfJetFamily I w hw J hcont C hbound) n (m + 1) t) =
      ∫ t in I.left..x, J n (m + 1) t := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    exact jet_rawOfJetFamily I w hw J hcont C hbound n (m + 1) (hsub hy)
  rw [jet_rawOfJetFamily I w hw J hcont C hbound n m hx,
    jet_rawOfJetFamily I w hw J hcont C hbound n m hleft, hintEq, hFTC]
  ring

/-- Reverse constructor used by products and radial operators:
a continuous family with adjacent derivatives and the weighted bound
becomes an element of the complete coefficient space. -/
@[expose] def ofJetFamily (I : Window) (w : ℕ → ℕ → ℝ) (hw : ∀ n m, 0 < w n m)
    (J : ℕ → ℕ → ℝ → ℝ) (hcont : ∀ n m, ContinuousOn (J n m) I.interval)
    (hderiv : ∀ n m x, x ∈ I.interval →
      HasDerivWithinAt (J n m) (J n (m + 1) x) I.interval x)
    (C : ℝ) (_hC : 0 ≤ C)
    (hbound : ∀ n m x, x ∈ I.interval → |J n m x| ≤ C * w n m) : CoefficientSpace I w :=
  ⟨rawOfJetFamily I w hw J hcont C hbound,
    by exact compatible_rawOfJetFamily I w hw J hcont hderiv C hbound⟩

/-- The jets of the constructed element are the prescribed family on the window. -/
theorem jet_ofJetFamily (I : Window) (w : ℕ → ℕ → ℝ) (hw : ∀ n m, 0 < w n m)
    (J : ℕ → ℕ → ℝ → ℝ) (hcont : ∀ n m, ContinuousOn (J n m) I.interval)
    (hderiv : ∀ n m x, x ∈ I.interval →
      HasDerivWithinAt (J n m) (J n (m + 1) x) I.interval x)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n m x, x ∈ I.interval → |J n m x| ≤ C * w n m)
    (n m : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    jet I w (ofJetFamily I w hw J hcont hderiv C hC hbound).val n m x = J n m x :=
  jet_rawOfJetFamily I w hw J hcont C hbound n m hx

/-- The coefficients of the constructed element are the degree-zero members of the family on the
window. -/
theorem coefficient_ofJetFamily (I : Window) (w : ℕ → ℕ → ℝ) (hw : ∀ n m, 0 < w n m)
    (J : ℕ → ℕ → ℝ → ℝ) (hcont : ∀ n m, ContinuousOn (J n m) I.interval)
    (hderiv : ∀ n m x, x ∈ I.interval →
      HasDerivWithinAt (J n m) (J n (m + 1) x) I.interval x)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n m x, x ∈ I.interval → |J n m x| ≤ C * w n m)
    (n : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    coefficient I w (ofJetFamily I w hw J hcont hderiv C hC hbound) n x = J n 0 x :=
  jet_ofJetFamily I w hw J hcont hderiv C hC hbound n 0 hx

/-- The constructed element has norm at most the prescribed weighted bound. -/
theorem norm_ofJetFamily_le (I : Window) (w : ℕ → ℕ → ℝ) (hw : ∀ n m, 0 < w n m)
    (J : ℕ → ℕ → ℝ → ℝ) (hcont : ∀ n m, ContinuousOn (J n m) I.interval)
    (hderiv : ∀ n m x, x ∈ I.interval →
      HasDerivWithinAt (J n m) (J n (m + 1) x) I.interval x)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n m x, x ∈ I.interval → |J n m x| ≤ C * w n m) :
    ‖ofJetFamily I w hw J hcont hderiv C hC hbound‖ ≤ C := by
  apply norm_le_of_jet_bound I w hw _ hC
  intro n m x
  rw [jet_ofJetFamily I w hw J hcont hderiv C hC hbound n m x.property]
  exact hbound n m x x.property

/-- The space `Bρ` of Section B.2, with the positive weights of (B.4)
when `ε>0`. Completeness and normed vector-space structures are inherited. -/
abbrev AxisSpace (I : Window) (ε : ℝ) :=
  CoefficientSpace I (AxisWeightEstimates.weight ε)

end NavierStokes.AxisCoefficientSpace

end
