/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Blowup.EnergyBound
public import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.RadialCutoffTail
public import PDE.Spaces.Sobolev.Approximation.Mollification.UniformJets
import PDE.Analysis.Calculus.Taylor.Vanishing
import PDE.FDeriv.PartialDeriv.Energy
import PDE.FDeriv.PartialDeriv.Norm
import PDE.FDeriv.PartialDeriv.WordBounds
import PDE.FDeriv.Reflection.Coordinate
import CAS.ExactTactic
import PDE.Symbolic.PDEDerivatives
import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.RadialCutoffBounds
import PDE.Spaces.Sobolev.Approximation.Mollification.Reflection

/-!
# Smooth compactly supported approximation of the profile with small jet errors

## Motivation

The profile is neither smooth nor compactly supported. Are there smooth compactly supported
functions with the same symmetry whose difference from the profile is small in the sense that
the initial energy asks for? (step 6 of the outline, blowup; question `bb-steps`)

## The idea

The data of Part I, Theorems 3 and 4 must be smooth, compactly supported and close to the
profile in the initial energy, whose weights `|x|^{-3}` and `|x|^b` (`b = 1/4` for the
vorticity, `1/2` for the temperature gradient) are singular at the origin and grow at infinity.
By `energy₄_le_of_isSmallState` it suffices to make the errors small jets.

`exists_odd_data` does this for the vorticity: a `C⁴` function `F` odd in `x₁` is truncated at a
large radius `R` with the radial cutoff `χ_R`, mollified, and its two Taylor coefficients `∂ₓ` and
`∂ₓ∂ᵧ` at the origin are restored with the cut-off monomials `x₁` and `x₁ x₂`; every other
coefficient of order at most two vanishes by oddness. The error `ω₀ - F` then vanishes to third
order at the origin with third derivatives bounded by the mollification error, and away from the
origin it is a mollification error plus the far-field tail `(1 - χ_R) F`, of weighted size
`O(R^{1/4 + ᾱ})` with `1/4 + ᾱ < 0` (`exists_norm_iteratedFDeriv_tail_le`).
`isSmallJet_of_jets` turns these bounds into a small jet.

`exists_even_data` treats the temperature one order higher: `F` is even in `x₁` and zero on the
vertical axis; the mollified truncation is corrected on the axis by `a(0, x₂) χ₁(x₁, 0)`, whose
derivatives are controlled by those of the mollification error `a`, and the coefficients `∂ₓ²`
and `∂ₓ∂ᵧ∂ₓ` at the origin are restored with `x₁²/2` and `x₁² x₂/2`. Both components of
`∇(θ₀ - F)` are then small jets.

## Main results

* `isSmallJet_of_jets`: vanishing jets at the origin, bounded third derivatives near it and a
  weighted bound away from it give a small jet (all `C³` functions that vanish on the vertical
  axis).
* `jetWeight_le_of_one_le`, `jetTerm_le_of_support`, `jetTerm_le_of_decay`,
  `jetTerm_le_of_pieces`, `jetTerm_partialDeriv_le_of_decay`: bounds of the jet term
  `(|x|^{-3} + |x|^b)(|f| + |x| ‖Df‖)` outside the unit disc.
* `verticalProj`: the projection `x ↦ (0, x₂)` (definition).
* `exists_odd_data`: a smooth compactly supported `ω₀`, odd in `x₁`, with `∂ₓω₀(0) = ∂ₓF(0)`,
  such that `ω₀ - F` is a small jet (construction, for all `C⁴` odd `F` with the stated decay and
  all `δ > 0`).
* `exists_even_data`: a smooth compactly supported `θ₀`, even in `x₁` and zero on the vertical
  axis, such that both components of `∇(θ₀ - F)` are small jets (construction, for all `C⁴` even
  `F` that vanish on the axis, with the stated decay, and all `δ > 0`).

## Relations

`IsSmallJet` and `jetWeight` are defined in `Blowup/EnergyBound.lean`. The radial cutoff, the
mollification with uniform control of the derivatives and the bound of the far-field tail are
of PDEAtlas (`SobolevSpace.Approximation`).

`Blowup/SmoothData.lean` applies the two constructions to the profile. For 3D Euler,
`EulerBlowup/Boundary/Blowup/InitialData.lean` uses them too.
`Stability/VelocityFunctionals.lean` and `EulerBlowup/Boundary/Stability/FunctionalBounds.lean`
use `isSmallJet_of_jets` and `jetWeight_le_of_one_le`.

## What stays open

Nothing in this module. The decay and the regularity of `F` are hypotheses of the two
constructions; for the profile they are fields of `FrozenProfile.Spec`.
-/

@[expose] public section

noncomputable section

open PDE (contDiff_top_partialDeriv iteratedPartialDeriv iteratedPartialDeriv_sub_of_contDiff
  norm_fderiv_le_sum_norm_partialDeriv norm_iteratedFDeriv_le_of_forall_word
  norm_iteratedPartialDeriv_le_norm_iteratedFDeriv partialDeriv_const)

open PDE (contDiff_partialDeriv_of_succ iteratedPartialDeriv_add_of_contDiff
  iteratedPartialDeriv_append_single iteratedPartialDeriv_zero partialDeriv_add
  partialDeriv_partialDeriv_comm partialDeriv_partialDeriv_comm_of_contDiff)

open PDE (iteratedPartialDeriv_const_smul)

namespace Boussinesq.BoundaryBlowup

open Set Filter
open PDE.Analysis PDE.Common SobolevSpace.Approximation
open scoped ContDiff Topology

set_option linter.missingDocs true

/-! ### Small jets from vanishing jets -/

/-- The cubic value and quadratic derivative Taylor bounds absorb the singular jet weight. -/
theorem jetTerm_le_of_cubic {b K : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K) {x : ℝ^2}
    (hr : 0 < ‖x‖) (hx : ‖x‖ ≤ 1) {v d : ℝ} (hv0 : 0 ≤ v) (hd0 : 0 ≤ d)
    (hv : v ≤ K * ‖x‖ ^ 3) (hd : d ≤ K * ‖x‖ ^ 2) :
    jetWeight b x * (v + ‖x‖ * d) ≤ 4 * K := by
  have hw : jetWeight b x ≤ ‖x‖ ^ (-3 : ℝ) + 1 :=
    add_le_add_right (Real.rpow_le_one (norm_nonneg _) hx hb) _
  have hinv : ‖x‖ ^ (-3 : ℝ) * ‖x‖ ^ 3 = 1 := by
    rw [Real.rpow_neg hr.le, show ‖x‖ ^ (3 : ℝ) = ‖x‖ ^ (3 : ℕ) by norm_cast,
      inv_mul_cancel₀ (by positivity)]
  calc jetWeight b x * (v + ‖x‖ * d) ≤
      (‖x‖ ^ (-3 : ℝ) + 1) * (K * ‖x‖ ^ 3 + ‖x‖ * (K * ‖x‖ ^ 2)) := by gcongr
    _ = 2 * K * (‖x‖ ^ (-3 : ℝ) * ‖x‖ ^ 3) + 2 * K * ‖x‖ ^ 3 := by ring
    _ ≤ 4 * K := by
      rw [hinv]
      nlinarith [show ‖x‖ ^ 3 ≤ 1 from pow_le_one₀ (norm_nonneg x) hx]

/-- **Small jets from vanishing jets.** Let `f` be `C³` on `ℝ²`, vanishing on the vertical axis,
with `f(0) = 0` and vanishing first and second coordinate derivatives at the origin, with all
third coordinate derivatives at most `e` on the closed upper half of the unit disc, and with
`(|x|^{-3} + |x|^b)(|f| + |x| ‖Df‖) ≤ e'` on the upper half-plane outside the unit disc. Then
`f` is a small jet with bound `32 e + e'`. The two constructions of data conclude with it. Proof:
inside the unit disc, Taylor's formula at the origin gives `|f| ≤ C e |x|³` and
`‖Df‖ ≤ C e |x|²`, which the weight `|x|^{-3} + |x|^b ≤ 2 |x|^{-3}` absorbs; outside it the
bound is the hypothesis. -/
theorem isSmallJet_of_jets {b e e' : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) (he' : 0 ≤ e')
    {f : ℝ^2 → ℝ} (hf : ContDiff ℝ 3 f) (haxis : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → f x = 0)
    (h0 : f 0 = 0) (h1 : ∀ i : Fin 2, (∂[i] f) 0 = 0)
    (h2 : ∀ i j : Fin 2, (∂[i] (fun y ↦ (∂[j] f) y)) 0 = 0)
    (h3 : ∀ i j k : Fin 2, ∀ y : ℝ^2, 0 ≤ y 1 → ‖y‖ ≤ 1 →
      |(∂[i] (fun y ↦ (∂[j] (fun z ↦ (∂[k] f) z)) y)) y| ≤ e)
    (hfar : ∀ x ∈ upperHalfPlane, 1 ≤ ‖x‖ →
      jetWeight b x * (|f x| + ‖x‖ * ‖fderiv ℝ f x‖) ≤ e') :
    IsSmallJet b (32 * e + e') f := by
  set S : Set (ℝ^2) := {y | 0 ≤ y 1 ∧ ‖y‖ ≤ 1}
  have hS : StarConvex ℝ 0 S := by
    intro y hy a c _ hc _
    simp only [smul_zero, zero_add]
    refine ⟨?_, ?_⟩
    · simpa using mul_nonneg hc hy.1
    · rw [norm_smul, Real.norm_of_nonneg hc]
      nlinarith [norm_nonneg y, hy.2]
  have hd1 : ∀ g : ℝ^2 → ℝ, ContDiff ℝ 1 g → ∀ x, DifferentiableAt ℝ g x :=
    fun g hg x ↦ (hg.differentiable one_ne_zero) x
  -- the jet of order two vanishes at the origin and the third derivative is at most `8e`
  have hjet : ∀ j < 3, iteratedFDeriv ℝ j f 0 = 0 := by
    intro j hj
    refine norm_le_zero_iff.1 ((norm_iteratedFDeriv_le_of_forall_word j
      ((hf.of_le (by exact_mod_cast hj.le)).contDiffAt) (η := 0) fun w hw ↦ ?_).trans
        (by simp))
    rw [norm_le_zero_iff]
    interval_cases j
    · rw [List.length_eq_zero_iff] at hw
      subst hw
      exact h0
    · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hw
      exact h1 i
    · obtain ⟨i, k, rfl⟩ := List.length_eq_two.1 hw
      exact h2 i k
  have hD3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 f z‖ ≤ 8 * e := by
    intro z hz
    have := norm_iteratedFDeriv_le_of_forall_word 3 hf.contDiffAt (η := e) fun w hw ↦ by
      obtain ⟨i, j, k, rfl⟩ := List.length_eq_three.1 hw
      rw [Real.norm_eq_abs]
      exact h3 i j k z hz.1 hz.2
    norm_num at this
    exact this
  have hzero : ∀ x ∈ S, |f x| ≤ 8 * e * ‖x‖ ^ 3 := fun x hx ↦ by
    simpa [Real.norm_eq_abs] using norm_le_mul_pow_of_vanishing hf hS hjet hD3 hx
  have hfirst : ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ 8 * e * ‖x‖ ^ 2 := fun x hx ↦
    norm_fderiv_le_mul_pow_of_vanishing hf (by norm_num) hS hjet hD3 hx
  refine ⟨fun x _ ↦ (hd1 _ (hf.of_le (by norm_num)) x).differentiableWithinAt, haxis,
    fun x hx ↦ ?_⟩
  have hr := norm_pos_of_mem_upperHalfPlane hx
  rcases le_or_gt ‖x‖ 1 with hx1 | hx1
  · have hxS : x ∈ S := ⟨le_of_lt hx, hx1⟩
    have hv := hzero x hxS
    have hDf := hfirst x hxS
    have hjet := jetTerm_le_of_cubic hb (by positivity : 0 ≤ 8 * e) hr hx1
      (abs_nonneg _) (norm_nonneg _) hv hDf
    linarith
  · linarith [hfar x hx hx1.le]

/-! ### Polynomial corrections -/

private theorem partialDeriv_coord (j i : Fin 2) :
    (fun x : ℝ^2 ↦ (∂[i] (fun z : ℝ^2 ↦ z j)) x) = fun _ ↦ if i = j then 1 else 0 := by
  funext x
  fin_cases j <;> fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceEq, ↓reduceIte]; cas)

private theorem partialDeriv_coord_mul (i : Fin 2) :
    (fun x : ℝ^2 ↦ (∂[i] (fun z : ℝ^2 ↦ z 0 * z 1)) x) = fun x ↦ if i = 0 then x 1 else x 0 := by
  funext x
  fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceEq, ↓reduceIte]; cas)

private theorem partialDeriv_const_fun (c : ℝ) (i : Fin 2) :
    (fun x : ℝ^2 ↦ (∂[i] (fun _ : ℝ^2 ↦ c)) x) = fun _ ↦ 0 := by
  funext x
  exact partialDeriv_const c

private theorem partialDeriv_ite_const (i : Fin 2) (p : Prop) [Decidable p] :
    (fun x : ℝ^2 ↦ (∂[i] (fun _ : ℝ^2 ↦ if p then (1 : ℝ) else 0)) x) = fun _ ↦ 0 :=
  partialDeriv_const_fun _ i

/-- The first and second derivative words of the monomials `x₁` and `x₁ x₂` at the origin, and
the vanishing of their third derivative words. -/
private theorem monomial_jets :
    iteratedPartialDeriv [0] (fun z : ℝ^2 ↦ z 0) 0 = 1 ∧
    iteratedPartialDeriv [0] (fun z : ℝ^2 ↦ z 0 * z 1) 0 = 0 ∧
    iteratedPartialDeriv [0, 1] (fun z : ℝ^2 ↦ z 0) 0 = 0 ∧
    iteratedPartialDeriv [0, 1] (fun z : ℝ^2 ↦ z 0 * z 1) 0 = 1 ∧
    (∀ i j k : Fin 2, ∀ y : ℝ^2, iteratedPartialDeriv [i, j, k] (fun z : ℝ^2 ↦ z 0) y = 0) ∧
    (∀ i j k : Fin 2, ∀ y : ℝ^2,
      iteratedPartialDeriv [i, j, k] (fun z : ℝ^2 ↦ z 0 * z 1) y = 0) := by
  refine ⟨?_, ?_, ?_, ?_, fun i j k y ↦ ?_, fun i j k y ↦ ?_⟩
  · change (∂[(0 : Fin 2)] (fun z : ℝ^2 ↦ z 0)) 0 = 1
    simp
  · change (∂[(0 : Fin 2)] (fun z : ℝ^2 ↦ z 0 * z 1)) 0 = 0
    rw [show (∂[(0 : Fin 2)] (fun z : ℝ^2 ↦ z 0 * z 1)) 0 =
      (fun x : ℝ^2 ↦ (∂[(0 : Fin 2)] (fun z : ℝ^2 ↦ z 0 * z 1)) x) 0 from rfl,
      partialDeriv_coord_mul 0]
    simp
  · change (∂[(0 : Fin 2)] (fun y ↦ (∂[(1 : Fin 2)] (fun z : ℝ^2 ↦ z 0)) y)) 0 = 0
    rw [partialDeriv_coord 0 1]
    exact partialDeriv_const _
  · change (∂[(0 : Fin 2)] (fun y ↦ (∂[(1 : Fin 2)] (fun z : ℝ^2 ↦ z 0 * z 1)) y)) 0 = 1
    rw [partialDeriv_coord_mul 1]
    simp
  · change (∂[i] (fun y ↦ (∂[j] (fun w ↦ (∂[k] (fun z : ℝ^2 ↦ z 0)) w)) y)) y = 0
    rw [partialDeriv_coord 0 k, partialDeriv_ite_const]
    exact partialDeriv_const 0
  · change (∂[i] (fun y ↦ (∂[j] (fun w ↦ (∂[k] (fun z : ℝ^2 ↦ z 0 * z 1)) w)) y)) y = 0
    rw [partialDeriv_coord_mul k]
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      rw [partialDeriv_coord 1 j]
      exact partialDeriv_const _
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [partialDeriv_coord 0 j]
      exact partialDeriv_const _

/-! ### Jet terms -/

/-- The jet weight is at most `2 |x|^b` for `|x| ≥ 1` and `b ≥ 0`. -/
theorem jetWeight_le_of_one_le {b : ℝ} (hb : 0 ≤ b) {x : ℝ^2} (hx : 1 ≤ ‖x‖) :
    jetWeight b x ≤ 2 * ‖x‖ ^ b := by
  have h1 : ‖x‖ ^ (-3 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have h2 : 1 ≤ ‖x‖ ^ b := Real.one_le_rpow hx hb
  unfold jetWeight
  linarith

/-- The jet term `(|x|^{-3} + |x|^b)(|f| + |x| ‖Df‖)` of a combination `a + c₁ p + c₂ q - d` is at
most the same combination of the jet terms of the pieces. -/
theorem jetTerm_combo_le (b : ℝ) {a p q d : ℝ^2 → ℝ} {x : ℝ^2} (ha : DifferentiableAt ℝ a x)
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) (hd : DifferentiableAt ℝ d x)
    (c₁ c₂ : ℝ) :
    jetWeight b x * (|a x + c₁ * p x + c₂ * q x - d x| +
        ‖x‖ * ‖fderiv ℝ (fun y ↦ a y + c₁ * p y + c₂ * q y - d y) x‖) ≤
      jetWeight b x * (|a x| + ‖x‖ * ‖fderiv ℝ a x‖) +
        |c₁| * (jetWeight b x * (|p x| + ‖x‖ * ‖fderiv ℝ p x‖)) +
        |c₂| * (jetWeight b x * (|q x| + ‖x‖ * ‖fderiv ℝ q x‖)) +
        jetWeight b x * (|d x| + ‖x‖ * ‖fderiv ℝ d x‖) := by
  have hw : 0 ≤ jetWeight b x :=
    add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hD : HasFDerivAt (fun y ↦ a y + c₁ * p y + c₂ * q y - d y)
      (fderiv ℝ a x + c₁ • fderiv ℝ p x + c₂ • fderiv ℝ q x - fderiv ℝ d x) x :=
    ((ha.hasFDerivAt.add (hp.hasFDerivAt.const_mul c₁)).add
      (hq.hasFDerivAt.const_mul c₂)).sub hd.hasFDerivAt
  rw [hD.fderiv]
  have h1 : |a x + c₁ * p x + c₂ * q x - d x| ≤
      |a x| + |c₁| * |p x| + |c₂| * |q x| + |d x| := by
    calc |a x + c₁ * p x + c₂ * q x - d x|
        ≤ |a x + c₁ * p x + c₂ * q x| + |d x| := abs_sub _ _
      _ ≤ |a x + c₁ * p x| + |c₂ * q x| + |d x| := by gcongr; exact abs_add_le _ _
      _ ≤ |a x| + |c₁ * p x| + |c₂ * q x| + |d x| := by gcongr; exact abs_add_le _ _
      _ = |a x| + |c₁| * |p x| + |c₂| * |q x| + |d x| := by rw [abs_mul, abs_mul]
  have h2 : ‖fderiv ℝ a x + c₁ • fderiv ℝ p x + c₂ • fderiv ℝ q x - fderiv ℝ d x‖ ≤
      ‖fderiv ℝ a x‖ + |c₁| * ‖fderiv ℝ p x‖ + |c₂| * ‖fderiv ℝ q x‖ + ‖fderiv ℝ d x‖ := by
    calc ‖fderiv ℝ a x + c₁ • fderiv ℝ p x + c₂ • fderiv ℝ q x - fderiv ℝ d x‖
        ≤ ‖fderiv ℝ a x + c₁ • fderiv ℝ p x + c₂ • fderiv ℝ q x‖ + ‖fderiv ℝ d x‖ :=
          norm_sub_le _ _
      _ ≤ ‖fderiv ℝ a x + c₁ • fderiv ℝ p x‖ + ‖c₂ • fderiv ℝ q x‖ + ‖fderiv ℝ d x‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖fderiv ℝ a x‖ + ‖c₁ • fderiv ℝ p x‖ + ‖c₂ • fderiv ℝ q x‖ + ‖fderiv ℝ d x‖ := by
          gcongr; exact norm_add_le _ _
      _ = _ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ jetWeight b x * ((|a x| + |c₁| * |p x| + |c₂| * |q x| + |d x|) +
        ‖x‖ * (‖fderiv ℝ a x‖ + |c₁| * ‖fderiv ℝ p x‖ + |c₂| * ‖fderiv ℝ q x‖ +
          ‖fderiv ℝ d x‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg x)))
          hw
    _ = _ := by ring

/-- A function with value and first derivatives at most `η`, vanishing outside the radius
`L ≥ 1`, has jet term at most `2 L^b (1 + 2L) η` outside the unit disc. -/
theorem jetTerm_le_of_support {b : ℝ} (hb : 0 ≤ b) {a : ℝ^2 → ℝ} {η L : ℝ} (hη : 0 ≤ η)
    (hL : 1 ≤ L) (hval : ∀ x, |a x| ≤ η) (hder : ∀ (i : Fin 2) x, |(∂[i] a) x| ≤ η)
    (hsupp : ∀ x : ℝ^2, L < ‖x‖ → a x = 0) {x : ℝ^2} (hx : 1 ≤ ‖x‖) :
    jetWeight b x * (|a x| + ‖x‖ * ‖fderiv ℝ a x‖) ≤ 2 * L ^ b * (1 + 2 * L) * η := by
  have hL0 : 0 ≤ L := by linarith
  rcases le_or_gt ‖x‖ L with hxL | hxL
  · have hw : jetWeight b x ≤ 2 * L ^ b :=
      (jetWeight_le_of_one_le hb hx).trans (by gcongr)
    have hD : ‖fderiv ℝ a x‖ ≤ 2 * η := by
      have := norm_fderiv_le_sum_norm_partialDeriv a x
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs] at this
      linarith [hder 0 x, hder 1 x]
    have hin : |a x| + ‖x‖ * ‖fderiv ℝ a x‖ ≤ (1 + 2 * L) * η := by
      have := mul_le_mul hxL hD (norm_nonneg _) hL0
      linarith [hval x]
    calc jetWeight b x * (|a x| + ‖x‖ * ‖fderiv ℝ a x‖) ≤ 2 * L ^ b * ((1 + 2 * L) * η) :=
          mul_le_mul hw hin (by positivity) (by positivity)
      _ = 2 * L ^ b * (1 + 2 * L) * η := by ring
  · have hev : a =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hxL)
        fun y hy ↦ hsupp y hy
    rw [hev.fderiv_eq, hsupp x hxL]
    simp only [fderiv_const_apply, norm_zero, mul_zero, abs_zero, add_zero]
    positivity

/-- A function whose value and derivative are at most `K |x|^β` and `K |x|^{β - 1}` has jet term
at most `4 K R^{b + β}` at the points with `|x| ≥ R ≥ 1`, when `b + β ≤ 0`. -/
theorem jetTerm_le_of_decay {b β K R : ℝ} (hb : 0 ≤ b) (hbβ : b + β ≤ 0) (hK : 0 ≤ K)
    (hR : 1 ≤ R) {x : ℝ^2} (hxR : R ≤ ‖x‖) {v d : ℝ} (hv0 : 0 ≤ v) (hd0 : 0 ≤ d)
    (hv : v ≤ K * ‖x‖ ^ β) (hd : d ≤ K * ‖x‖ ^ (β - 1)) :
    jetWeight b x * (v + ‖x‖ * d) ≤ 4 * K * R ^ (b + β) := by
  have hR0 : 0 < R := by linarith
  have hx1 : 1 ≤ ‖x‖ := hR.trans hxR
  have hr : 0 < ‖x‖ := by linarith
  have hxβ : ‖x‖ * ‖x‖ ^ (β - 1) = ‖x‖ ^ β := by
    rw [show ‖x‖ * ‖x‖ ^ (β - 1) = ‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (β - 1) by rw [Real.rpow_one],
      ← Real.rpow_add hr]
    ring_nf
  have hxd : ‖x‖ * d ≤ K * ‖x‖ ^ β :=
    calc ‖x‖ * d ≤ ‖x‖ * (K * ‖x‖ ^ (β - 1)) := mul_le_mul_of_nonneg_left hd hr.le
      _ = K * (‖x‖ * ‖x‖ ^ (β - 1)) := by ring
      _ = K * ‖x‖ ^ β := by rw [hxβ]
  have hw := jetWeight_le_of_one_le hb hx1
  have hw0 : 0 ≤ jetWeight b x := (jetWeight_pos b hr).le
  calc jetWeight b x * (v + ‖x‖ * d) ≤ (2 * ‖x‖ ^ b) * (2 * (K * ‖x‖ ^ β)) :=
        mul_le_mul hw (by linarith) (by positivity) (by positivity)
    _ = 4 * K * ‖x‖ ^ (b + β) := by rw [Real.rpow_add hr]; ring
    _ ≤ 4 * K * R ^ (b + β) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hR0 hxR hbβ) (by positivity)

/-- Local Taylor, annular and homogeneous exterior enclosures give a single finite jet price
without transporting a Hölder bound between different weights. -/
theorem exists_isSmallJet_of_radial_enclosures {b β a R K A T : ℝ}
    (hb : 0 ≤ b) (hβ : b + β ≤ 0) (ha : 0 < a) (ha1 : a ≤ 1) (hR : 1 ≤ R)
    (hK : 0 ≤ K) (hT : 0 ≤ T) {f : ℝ^2 → ℝ}
    (hf : DifferentiableOn ℝ f upperHalfPlane) (haxis : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → f x = 0)
    (hnear : ∀ x ∈ upperHalfPlane, ‖x‖ ≤ a →
      |f x| ≤ K * ‖x‖ ^ 3 ∧ ‖fderiv ℝ f x‖ ≤ K * ‖x‖ ^ 2)
    (hmid : ∀ x ∈ upperHalfPlane, a ≤ ‖x‖ → ‖x‖ ≤ R → |f x| ≤ A ∧ ‖fderiv ℝ f x‖ ≤ A)
    (hfar : ∀ x ∈ upperHalfPlane, R ≤ ‖x‖ →
      |f x| ≤ T * ‖x‖ ^ β ∧ ‖fderiv ℝ f x‖ ≤ T * ‖x‖ ^ (β - 1)) :
    ∃ δ, IsSmallJet b δ f := by
  refine ⟨max (4 * K) (max ((a ^ (-3 : ℝ) + R ^ b) * (A + R * A))
    (4 * T * R ^ (b + β))), hf, haxis, fun x hx ↦ ?_⟩
  rcases le_or_gt ‖x‖ a with hn | hn
  · obtain ⟨hv, hd⟩ := hnear x hx hn
    exact (jetTerm_le_of_cubic hb hK (norm_pos_of_mem_upperHalfPlane hx) (hn.trans ha1)
      (abs_nonneg _) (norm_nonneg _) hv hd).trans (le_max_left _ _)
  rcases le_or_gt ‖x‖ R with hm | he
  · obtain ⟨hv, hd⟩ := hmid x hx hn.le hm
    have hw : jetWeight b x ≤ a ^ (-3 : ℝ) + R ^ b := add_le_add
      (Real.rpow_le_rpow_of_nonpos ha hn.le (by norm_num))
      (Real.rpow_le_rpow (norm_nonneg _) hm hb)
    exact (mul_le_mul hw (add_le_add hv (mul_le_mul hm hd (norm_nonneg _) (by linarith)))
      (by positivity) (by positivity)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨hv, hd⟩ := hfar x hx he.le
    exact (jetTerm_le_of_decay hb hβ hT hR he.le (abs_nonneg _) (norm_nonneg _) hv hd).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- The jet term of a combination of four pieces with coefficients at most `η`. -/
theorem jetTerm_le_of_pieces {b A P Q D η c₁ c₂ : ℝ} {a p q d : ℝ^2 → ℝ} {x : ℝ^2}
    (ha : DifferentiableAt ℝ a x) (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (hd : DifferentiableAt ℝ d x)
    (hA : jetWeight b x * (|a x| + ‖x‖ * ‖fderiv ℝ a x‖) ≤ A)
    (hP : jetWeight b x * (|p x| + ‖x‖ * ‖fderiv ℝ p x‖) ≤ P)
    (hQ : jetWeight b x * (|q x| + ‖x‖ * ‖fderiv ℝ q x‖) ≤ Q)
    (hD : jetWeight b x * (|d x| + ‖x‖ * ‖fderiv ℝ d x‖) ≤ D) (hc₁ : |c₁| ≤ η)
    (hc₂ : |c₂| ≤ η) :
    jetWeight b x * (|a x + c₁ * p x + c₂ * q x - d x| +
        ‖x‖ * ‖fderiv ℝ (fun y ↦ a y + c₁ * p y + c₂ * q y - d y) x‖) ≤
      A + η * P + η * Q + D := by
  have hw : 0 ≤ jetWeight b x :=
    add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hη : 0 ≤ η := (abs_nonneg _).trans hc₁
  have hp0 : 0 ≤ jetWeight b x * (|p x| + ‖x‖ * ‖fderiv ℝ p x‖) := by positivity
  have hq0 : 0 ≤ jetWeight b x * (|q x| + ‖x‖ * ‖fderiv ℝ q x‖) := by positivity
  have h1 := mul_le_mul hc₁ hP hp0 hη
  have h2 := mul_le_mul hc₂ hQ hq0 hη
  have h := jetTerm_combo_le b ha hp hq hd c₁ c₂
  linarith only [h, h1, h2, hA, hD]

/-- The jet term vanishes at a point near which the function vanishes. -/
theorem jetTerm_eq_zero_of_eventuallyEq {b : ℝ} {h : ℝ^2 → ℝ} {x : ℝ^2}
    (hh : h =ᶠ[𝓝 x] fun _ ↦ 0) :
    jetWeight b x * (|h x| + ‖x‖ * ‖fderiv ℝ h x‖) = 0 := by
  rw [hh.fderiv_eq, hh.eq_of_nhds]
  simp

/-- The jet term of a coordinate derivative of a `C²` function whose first and second derivatives
are at most `K |x|^β` and `K |x|^{β - 1}` is at most `8 K R^{b + β}` at the points with
`|x| ≥ R ≥ 1`, when `b + β ≤ 0`. -/
theorem jetTerm_partialDeriv_le_of_decay {b β K R : ℝ} (hb : 0 ≤ b) (hbβ : b + β ≤ 0)
    (hK : 0 ≤ K) (hR : 1 ≤ R) {T : ℝ^2 → ℝ} (hT : ContDiff ℝ 2 T) {x : ℝ^2} (hxR : R ≤ ‖x‖)
    (h1 : ‖iteratedFDeriv ℝ 1 T x‖ ≤ K * ‖x‖ ^ β)
    (h2 : ‖iteratedFDeriv ℝ 2 T x‖ ≤ K * ‖x‖ ^ (β - 1)) (i : Fin 2) :
    jetWeight b x * (|(∂[i] T) x| + ‖x‖ * ‖fderiv ℝ (fun y ↦ (∂[i] T) y) x‖) ≤
      4 * (2 * K) * R ^ (b + β) := by
  have hv : |(∂[i] T) x| ≤ 2 * K * ‖x‖ ^ β := by
    have h : |iteratedPartialDeriv [i] T x| ≤ ‖iteratedFDeriv ℝ 1 T x‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [i] (hT.of_le (by simp)).contDiffAt
    have : 0 ≤ K * ‖x‖ ^ β := mul_nonneg hK (Real.rpow_nonneg (norm_nonneg x) β)
    change |iteratedPartialDeriv [i] T x| ≤ _
    linarith only [h, h1, this]
  have hd : ‖fderiv ℝ (fun y ↦ (∂[i] T) y) x‖ ≤ 2 * K * ‖x‖ ^ (β - 1) := by
    refine (norm_fderiv_le_sum_norm_partialDeriv _ x).trans ?_
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    have h0 : |iteratedPartialDeriv [0, i] T x| ≤ ‖iteratedFDeriv ℝ 2 T x‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [0, i] (hT.of_le (by simp)).contDiffAt
    have h1' : |iteratedPartialDeriv [1, i] T x| ≤ ‖iteratedFDeriv ℝ 2 T x‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [1, i] (hT.of_le (by simp)).contDiffAt
    change |iteratedPartialDeriv [0, i] T x| + |iteratedPartialDeriv [1, i] T x| ≤ _
    linarith only [h0, h1', h2]
  exact jetTerm_le_of_decay hb hbβ (by positivity) hR hxR (abs_nonneg _) (norm_nonneg _) hv hd

/-! ### Cut-off polynomials -/

/-- A smooth function cut off at radius two is smooth, compactly supported, zero outside radius
four, and equal to the function near every point of the open disc of radius two. -/
private theorem cutoff_mul {P : ℝ^2 → ℝ} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (fun z ↦ radialCutoff 2 z * P z) ∧
      HasCompactSupport (fun z ↦ radialCutoff 2 z * P z) ∧
      (∀ x : ℝ^2, 4 < ‖x‖ → radialCutoff 2 x * P x = 0) ∧
      ∀ y : ℝ^2, ‖y‖ < 2 → (fun z ↦ radialCutoff 2 z * P z) =ᶠ[𝓝 y] P := by
  refine ⟨(radialCutoff_contDiff 2).mul hP, (radialCutoff_hasCompactSupport two_pos).mul_right,
    fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [radialCutoff_eq_zero_of_le_norm two_pos (by linarith), zero_mul]
  · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
    rw [radialCutoff_eq_one two_pos hz.le, one_mul]

/-- Finitely many derivative words of a smooth compactly supported function are bounded. -/
private theorem exists_abs_iteratedPartialDeriv_le {φ : ℝ^2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (ws : List (List (Fin 2))) :
    ∃ B, 0 ≤ B ∧ ∀ w ∈ ws, ∀ x, |iteratedPartialDeriv w φ x| ≤ B := by
  induction ws with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons w ws ih =>
    obtain ⟨B, hB0, hB⟩ := ih
    obtain ⟨C, hC0, hC⟩ := exists_abs_le_iteratedPartialDeriv_of_hasCompactSupport hc hφ w
    refine ⟨C + B, by positivity, fun v hv x ↦ ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · linarith [hC x]
    · linarith [hB v hv x]

/-- The jet term of a smooth compactly supported function vanishing outside radius four is
bounded outside the unit disc. -/
private theorem exists_jetTerm_le_of_cutoff {b : ℝ} (hb : 0 ≤ b) {φ : ℝ^2 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hsupp : ∀ x : ℝ^2, 4 < ‖x‖ → φ x = 0) :
    ∃ B, 0 ≤ B ∧ ∀ x : ℝ^2, 1 ≤ ‖x‖ →
      jetWeight b x * (|φ x| + ‖x‖ * ‖fderiv ℝ φ x‖) ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_iteratedPartialDeriv_le hφ hc [[], [0], [1]]
  refine ⟨2 * 4 ^ b * (1 + 2 * 4) * B, by positivity, fun x hx ↦ ?_⟩
  refine jetTerm_le_of_support hb hB0 (by norm_num) (fun y ↦ hB [] (by simp) y)
    (fun i y ↦ ?_) hsupp hx
  fin_cases i
  · exact hB [0] (by simp) y
  · exact hB [1] (by simp) y

/-! ### Words of combinations -/

/-- Words of a combination `a + c₁ b₁ + c₂ b₂ - d` of `C^k` functions. -/
theorem iteratedPartialDeriv_combo {a b₁ b₂ d : ℝ^2 → ℝ} {k : ℕ} (ha : ContDiff ℝ k a)
    (hb₁ : ContDiff ℝ k b₁) (hb₂ : ContDiff ℝ k b₂) (hd : ContDiff ℝ k d) (c₁ c₂ : ℝ)
    (w : List (Fin 2)) (hw : w.length ≤ k) (x : ℝ^2) :
    iteratedPartialDeriv w (fun y ↦ a y + c₁ * b₁ y + c₂ * b₂ y - d y) x =
      iteratedPartialDeriv w a x + c₁ * iteratedPartialDeriv w b₁ x +
        c₂ * iteratedPartialDeriv w b₂ x - iteratedPartialDeriv w d x := by
  have hk : ((w.length : ℕ) : WithTop ℕ∞) ≤ k := by exact_mod_cast hw
  have e : (fun y ↦ a y + c₁ * b₁ y + c₂ * b₂ y - d y) = a + c₁ • b₁ + c₂ • b₂ - d := by
    funext y; simp [smul_eq_mul]
  rw [e]
  have h1 : ContDiff ℝ w.length a := ha.of_le hk
  have h2 : ContDiff ℝ w.length (c₁ • b₁) := (hb₁.of_le hk).const_smul c₁
  have h3 : ContDiff ℝ w.length (c₂ • b₂) := (hb₂.of_le hk).const_smul c₂
  have h4 : ContDiff ℝ w.length d := hd.of_le hk
  have h12 : ContDiff ℝ w.length (a + c₁ • b₁) := h1.add h2
  have h123 : ContDiff ℝ w.length (a + c₁ • b₁ + c₂ • b₂) := h12.add h3
  rw [congrFun (iteratedPartialDeriv_sub_of_contDiff w h123 h4) x]
  rw [congrFun (iteratedPartialDeriv_add_of_contDiff w h12 h3) x]
  rw [congrFun (iteratedPartialDeriv_add_of_contDiff w h1 h2) x]
  rw [congrFun (iteratedPartialDeriv_const_smul c₁ w b₁) x,
    congrFun (iteratedPartialDeriv_const_smul c₂ w b₂) x]
  simp [smul_eq_mul]

/-- Words of the difference of two `C^k` functions. -/
private theorem iteratedPartialDeriv_sub {f g : ℝ^2 → ℝ} {k : ℕ} (hf : ContDiff ℝ k f)
    (hg : ContDiff ℝ k g) (w : List (Fin 2)) (hw : w.length ≤ k) (x : ℝ^2) :
    iteratedPartialDeriv w (fun y ↦ f y - g y) x =
      iteratedPartialDeriv w f x - iteratedPartialDeriv w g x := by
  have hk : ((w.length : ℕ) : WithTop ℕ∞) ≤ k := by exact_mod_cast hw
  exact congrFun (iteratedPartialDeriv_sub_of_contDiff w (hf.of_le hk) (hg.of_le hk)) x

/-- The value at the origin of a function odd in `x₁` vanishes. -/
private theorem odd_apply_zero {f : ℝ^2 → ℝ}
    (hf : IsOddUnderCoordinateReflection 0 f) : f 0 = 0 :=
  hf.vanishesOnCoordinateHyperplane (by simp [coordinateHyperplane])

/-! ### The vorticity data -/

/-- **Smooth odd data with small vorticity jets.** Let `F` be `C⁴` and odd in `x₁`, with
`‖DⁱF‖ ≤ C (1 + |x|)^{α - i}`, `i ≤ 1`, on the upper half-plane and `α + 1/4 < 0`. For every
`δ > 0` there is a smooth compactly supported `ω₀`, odd in `x₁`, with `∂ₓω₀(0) = ∂ₓF(0)`, such
that `ω₀ - F` is a small jet for the exponent `1/4` and the bound `δ`, and
`∂ₓ∂ᵧ(ω₀ - F)(0) = 0`. This gives the vorticity of the blowup data. Proof: truncate `F` at a
large radius, mollify, and restore the coefficients `∂ₓ` and `∂ₓ∂ᵧ` at the origin with cut-off
monomials; the error has vanishing jets of order two at the origin, small third derivatives
near it and a small weighted size away from it, so `isSmallJet_of_jets` applies. -/
theorem exists_odd_data {F : ℝ^2 → ℝ} (hF : ContDiff ℝ 4 F)
    (hodd : IsOddUnderCoordinateReflection 0 F) {C α : ℝ} (hC : 0 ≤ C) (hα : α + 1 / 4 < 0)
    (hdec : ∀ i ≤ 1, ∀ x ∈ upperHalfPlane,
      ‖iteratedFDeriv ℝ i F x‖ ≤ C * (1 + ‖x‖) ^ (α - i))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ω₀ : ℝ^2 → ℝ, ContDiff ℝ ∞ ω₀ ∧ HasCompactSupport ω₀ ∧
      IsOddUnderCoordinateReflection 0 ω₀ ∧ (∂[0] ω₀) 0 = (∂[0] F) 0 ∧
      IsSmallJet (1 / 4) δ (fun x ↦ ω₀ x - F x) ∧
      (∂[0] (fun y ↦ (∂[1] (fun z ↦ ω₀ z - F z)) y)) 0 = 0 := by
  have hF3 : ContDiff ℝ 3 F := hF.of_le (by norm_num)
  have hd1 : ∀ g : ℝ^2 → ℝ, ContDiff ℝ 1 g → ∀ x, DifferentiableAt ℝ g x :=
    fun g hg x ↦ (hg.differentiable (by norm_num)) x
  -- the radius of the truncation
  obtain ⟨K, hK0, hK⟩ := exists_norm_iteratedFDeriv_tail_le (k := 1) (hF.of_le (by norm_num))
    hC (by linarith) hdec
  obtain ⟨R, hR2, hRδ⟩ : ∃ R : ℝ, 2 ≤ R ∧ 4 * K * R ^ (1 / 4 + α) ≤ δ / 2 := by
    have ht : Tendsto (fun R : ℝ ↦ 4 * K * R ^ (1 / 4 + α)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (y := -(1 / 4 + α)) (by linarith)).const_mul (4 * K)
    obtain ⟨R, hR⟩ := ((ht.eventually (eventually_le_nhds (by linarith : (0 : ℝ) < δ / 2))).and
      (eventually_ge_atTop 2)).exists
    exact ⟨R, hR.2, hR.1⟩
  have hR0 : 0 < R := by linarith
  -- the truncated profile
  set G : ℝ^2 → ℝ := fun x ↦ radialCutoff R x * F x with hG_def
  have hG : ContDiff ℝ 3 G := ((radialCutoff_contDiff R).of_le (by simp)).mul hF3
  have hGc : HasCompactSupport G := (radialCutoff_hasCompactSupport hR0).mul_right
  have hGodd : IsOddUnderCoordinateReflection 0 G := fun x ↦ by
    simp only [hG_def, radialCutoff_even R 0 x, hodd x, mul_neg]
  have hGsupp : ∀ x : ℝ^2, 2 * R < ‖x‖ → G x = 0 := fun x hx ↦ by
    simp only [hG_def, radialCutoff_eq_zero_of_le_norm hR0 hx.le, zero_mul]
  -- the corrections
  set P₁ : ℝ^2 → ℝ := fun z ↦ z 0 with hP₁
  set P₂ : ℝ^2 → ℝ := fun z ↦ z 0 * z 1 with hP₂
  have hP₁s : ContDiff ℝ ∞ P₁ := (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have hP₂s : ContDiff ℝ ∞ P₂ :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.mul
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have hP₁odd : IsOddUnderCoordinateReflection 0 P₁ := fun x ↦ by
    simp [hP₁, coordinateReflection_apply_same]
  have hP₂odd : IsOddUnderCoordinateReflection 0 P₂ := fun x ↦ by
    simp [hP₂, coordinateReflection_apply_same]
  obtain ⟨hφ₁, hφ₁c, hφ₁s, hφ₁e⟩ := cutoff_mul hP₁s
  obtain ⟨hφ₂, hφ₂c, hφ₂s, hφ₂e⟩ := cutoff_mul hP₂s
  set φ₁ : ℝ^2 → ℝ := fun z ↦ radialCutoff 2 z * P₁ z with hφ₁_def
  set φ₂ : ℝ^2 → ℝ := fun z ↦ radialCutoff 2 z * P₂ z with hφ₂_def
  have hφ₁odd : IsOddUnderCoordinateReflection 0 φ₁ := fun x ↦ by
    simp only [hφ₁_def, radialCutoff_even 2 0 x, hP₁odd x, mul_neg]
  have hφ₂odd : IsOddUnderCoordinateReflection 0 φ₂ := fun x ↦ by
    simp only [hφ₂_def, radialCutoff_even 2 0 x, hP₂odd x, mul_neg]
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_jetTerm_le_of_cutoff (b := 1 / 4) (by norm_num) hφ₁ hφ₁c hφ₁s
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_jetTerm_le_of_cutoff (b := 1 / 4) (by norm_num) hφ₂ hφ₂c hφ₂s
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆⟩ := monomial_jets
  -- the tolerance of the mollification
  set L : ℝ := 2 * R + 2 with hL
  have hL1 : 1 ≤ L := by linarith
  set K₁ : ℝ := 2 * L ^ (1 / 4 : ℝ) * (1 + 2 * L) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set η : ℝ := δ / (2 * (32 + K₁ + B₁ + B₂)) with hη_def
  have hη : 0 < η := by positivity
  have hηδ : (32 + K₁ + B₁ + B₂) * η = δ / 2 := by
    rw [hη_def]
    field_simp
  obtain ⟨j, hj⟩ := (eventually_abs_iteratedPartialDeriv_mollify_sub_le hG hGc hη).exists
  set ε : ℝ := 1 / ((j : ℝ) + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  set S : ℝ^2 → ℝ := mollify (standardMollifier 2) ε G with hS_def
  have hS : ContDiff ℝ ∞ S := mollify_contDiff_of_pos _ hε0 G hG.continuous.locallyIntegrable
  have hSodd : IsOddUnderCoordinateReflection 0 S :=
    mollify_odd_of_radial _ (fun r ↦ Real.smoothTransition (2 - r) /
      ∫ y : ℝ^2, Real.smoothTransition (2 - ‖y‖)) (fun x ↦ standardMollifier_eq_norm x) hε0 0
      hGodd
  have hSsupp : ∀ x : ℝ^2, L < ‖x‖ → S x = 0 := fun x hx ↦
    mollify_eq_zero_of_lt_norm hGsupp hε0 hε1 hx
  have hSc : HasCompactSupport S :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) L) fun x hx ↦
      hSsupp x (by simpa using hx)
  -- the mollification error
  set a : ℝ^2 → ℝ := fun x ↦ S x - G x with ha_def
  have ha : ContDiff ℝ 3 a := (hS.of_le (by simp)).sub hG
  have hwa : ∀ w : List (Fin 2), w.length ≤ 3 → ∀ x, |iteratedPartialDeriv w a x| ≤ η := by
    intro w hw x
    rw [ha_def, iteratedPartialDeriv_sub (hS.of_le (by simp)) hG w hw x]
    exact hj w hw x
  have hasupp : ∀ x : ℝ^2, L < ‖x‖ → a x = 0 := fun x hx ↦ by
    simp only [ha_def, hSsupp x hx, hGsupp x (by linarith), sub_self]
  set c₁ : ℝ := -iteratedPartialDeriv [0] a 0 with hc₁
  set c₂ : ℝ := -iteratedPartialDeriv [0, 1] a 0 with hc₂
  have hc₁η : |c₁| ≤ η := by rw [hc₁, abs_neg]; exact hwa [0] (by simp) 0
  have hc₂η : |c₂| ≤ η := by rw [hc₂, abs_neg]; exact hwa [0, 1] (by simp) 0
  -- the data and the error
  set ω₀ : ℝ^2 → ℝ := fun x ↦ S x + c₁ * φ₁ x + c₂ * φ₂ x with hω₀_def
  have hω₀ : ContDiff ℝ ∞ ω₀ := (hS.add (contDiff_const.mul hφ₁)).add (contDiff_const.mul hφ₂)
  have hω₀odd : IsOddUnderCoordinateReflection 0 ω₀ := fun x ↦ by
    simp only [hω₀_def, hSodd x, hφ₁odd x, hφ₂odd x]
    ring
  set T : ℝ^2 → ℝ := fun y ↦ (1 - radialCutoff R y) * F y with hT_def
  have hT : ContDiff ℝ 3 T :=
    (contDiff_const.sub ((radialCutoff_contDiff R).of_le (by simp))).mul hF3
  set f : ℝ^2 → ℝ := fun x ↦ ω₀ x - F x with hf_def
  have hfeq : f = fun x ↦ a x + c₁ * φ₁ x + c₂ * φ₂ x - T x := by
    funext x
    simp only [hf_def, hω₀_def, ha_def, hT_def, hG_def]
    ring
  have hf3 : ContDiff ℝ 3 f := (hω₀.of_le (by simp)).sub hF3
  have hf1 : ContDiff ℝ 1 f := hf3.of_le (by norm_num)
  have hfodd : IsOddUnderCoordinateReflection 0 f := fun x ↦ by
    simp only [hf_def, hω₀odd x, hodd x]
    ring
  have hwf : ∀ w : List (Fin 2), w.length ≤ 3 → ∀ x, iteratedPartialDeriv w f x =
      iteratedPartialDeriv w a x + c₁ * iteratedPartialDeriv w φ₁ x +
        c₂ * iteratedPartialDeriv w φ₂ x - iteratedPartialDeriv w T x := by
    intro w hw x
    rw [hfeq]
    exact iteratedPartialDeriv_combo ha (hφ₁.of_le (by simp)) (hφ₂.of_le (by simp)) hT c₁ c₂ w
      hw x
  have hnear : ∀ y : ℝ^2, ‖y‖ < 2 → ∀ w : List (Fin 2), w.length ≤ 3 →
      iteratedPartialDeriv w f y = iteratedPartialDeriv w a y +
        c₁ * iteratedPartialDeriv w P₁ y + c₂ * iteratedPartialDeriv w P₂ y := by
    intro y hy w hw
    have hT0 : T =ᶠ[𝓝 y] (0 : ℝ^2 → ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (hy.trans_le hR2)] with z hz
      simp only [hT_def, Pi.zero_apply, radialCutoff_eq_one hR0 hz.le, sub_self, zero_mul]
    rw [hwf w hw y, ((hφ₁e y hy).iteratedPartialDeriv w).eq_of_nhds,
      ((hφ₂e y hy).iteratedPartialDeriv w).eq_of_nhds, (hT0.iteratedPartialDeriv w).eq_of_nhds,
      iteratedPartialDeriv_zero, sub_zero]
  -- the jets at the origin
  have hC2 (i : Fin 2) : ContDiff ℝ 1 (fun x ↦ (∂[i] f) x) :=
    contDiff_partialDeriv_of_succ (m := 1)
      (by convert hf3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3) using 2; norm_num)
  have hD0 : IsEvenUnderCoordinateReflection 0 (fun x ↦ (∂[0] f) x) :=
    hfodd.partialDeriv_same hf1
  have hD1 : IsOddUnderCoordinateReflection 0 (fun x ↦ (∂[1] f) x) :=
    hfodd.partialDeriv_of_ne (by decide) hf1
  have hD00 := hD0.partialDeriv_same (hC2 0)
  have hD11 := hD1.partialDeriv_of_ne (j := 1) (by decide) (hC2 1)
  have h01 : iteratedPartialDeriv [0, 1] f 0 = 0 := by
    rw [hnear 0 (by simp) [0, 1] (by simp), m₃, m₄, hc₂]
    ring
  have h1 : ∀ i : Fin 2, (∂[i] f) 0 = 0 := by
    intro i
    fin_cases i
    · change iteratedPartialDeriv [0] f 0 = 0
      rw [hnear 0 (by simp) [0] (by simp), m₁, m₂, hc₁]
      ring
    · exact odd_apply_zero hD1
  have h2 : ∀ i j : Fin 2, (∂[i] (fun y ↦ (∂[j] f) y)) 0 = 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact odd_apply_zero hD00
    · exact h01
    · change (∂[(1 : Fin 2)] (fun y ↦ (∂[(0 : Fin 2)] f) y)) 0 = 0
      rw [partialDeriv_partialDeriv_comm 1 0 (hf3.of_le (by norm_num)) 0]
      exact h01
    · exact odd_apply_zero hD11
  have h3 : ∀ i j k : Fin 2, ∀ y : ℝ^2, 0 ≤ y 1 → ‖y‖ ≤ 1 →
      |(∂[i] (fun y ↦ (∂[j] (fun z ↦ (∂[k] f) z)) y)) y| ≤ η := by
    intro i j k y _ hy
    change |iteratedPartialDeriv [i, j, k] f y| ≤ η
    rw [hnear y (by linarith) [i, j, k] (by simp), m₅ i j k y, m₆ i j k y, mul_zero, mul_zero,
      add_zero, add_zero]
    exact hwa [i, j, k] (by simp) y
  have hfar : ∀ x ∈ upperHalfPlane, 1 ≤ ‖x‖ →
      jetWeight (1 / 4) x * (|f x| + ‖x‖ * ‖fderiv ℝ f x‖) ≤
        K₁ * η + η * B₁ + η * B₂ + δ / 2 := by
    intro x hx hx1
    rw [hfeq]
    have ha' : jetWeight (1 / 4) x * (|a x| + ‖x‖ * ‖fderiv ℝ a x‖) ≤ K₁ * η := by
      have := jetTerm_le_of_support (b := 1 / 4) (by norm_num) (a := a) hη.le hL1
        (fun y ↦ hwa [] (by simp) y) (fun i y ↦ hwa [i] (by simp) y) hasupp hx1
      rwa [hK₁]
    have hT' : jetWeight (1 / 4) x * (|T x| + ‖x‖ * ‖fderiv ℝ T x‖) ≤ δ / 2 := by
      rcases le_or_gt R ‖x‖ with hxR | hxR
      · have hv : ‖iteratedFDeriv ℝ 0 T x‖ ≤ K * ‖x‖ ^ (α - ((0 : ℕ) : ℝ)) :=
          hK R (by linarith) 0 (by norm_num) x hx hxR
        have hd : ‖iteratedFDeriv ℝ 1 T x‖ ≤ K * ‖x‖ ^ (α - ((1 : ℕ) : ℝ)) :=
          hK R (by linarith) 1 le_rfl x hx hxR
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at hv
        rw [norm_iteratedFDeriv_one, Nat.cast_one] at hd
        exact (jetTerm_le_of_decay (by norm_num) (by linarith) hK0 (by linarith) hxR
          (abs_nonneg _) (norm_nonneg _) hv hd).trans hRδ
      · have hT0 : T =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hxR] with z hz
          simp only [hT_def, radialCutoff_eq_one hR0 hz.le, sub_self, zero_mul]
        rw [jetTerm_eq_zero_of_eventuallyEq hT0]
        positivity
    exact jetTerm_le_of_pieces (hd1 a (ha.of_le (by norm_num)) x)
      (hd1 φ₁ (hφ₁.of_le (by simp)) x) (hd1 φ₂ (hφ₂.of_le (by simp)) x)
      (hd1 T (hT.of_le (by norm_num)) x) ha' (hB₁ x hx1) (hB₂ x hx1) hT' hc₁η hc₂η
  have hsmall := isSmallJet_of_jets (b := 1 / 4) (e := η)
    (e' := K₁ * η + η * B₁ + η * B₂ + δ / 2) (by norm_num) hη.le (by positivity) hf3
    (fun x hx0 _ ↦ hfodd.vanishesOnCoordinateHyperplane hx0) (odd_apply_zero hfodd) h1 h2 h3 hfar
  have hsum : 32 * η + (K₁ * η + η * B₁ + η * B₂ + δ / 2) = δ := by linarith
  rw [hsum] at hsmall
  have hω₀c : HasCompactSupport ω₀ := (hSc.add hφ₁c.mul_left).add hφ₂c.mul_left
  refine ⟨ω₀, hω₀, hω₀c, hω₀odd, ?_, hsmall, h2 0 1⟩
  have hω₀F : ω₀ = fun x ↦ f x + F x := by
    funext x
    simp only [hf_def]
    ring
  rw [hω₀F, partialDeriv_add (hd1 f hf1 0) (hd1 F (hF.of_le (by norm_num)) 0), h1 0, zero_add]

/-! ### The temperature data -/

private theorem partialDeriv_sq_half (i : Fin 2) :
    (fun x : ℝ^2 ↦ (∂[i] (fun z : ℝ^2 ↦ z 0 ^ 2 / 2)) x) = fun x ↦ if i = 0 then x 0 else 0 := by
  funext x
  fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceEq, ↓reduceIte]; cas)

private theorem partialDeriv_sq_mul_half (i : Fin 2) :
    (fun x : ℝ^2 ↦ (∂[i] (fun z : ℝ^2 ↦ z 0 ^ 2 * z 1 / 2)) x) =
      fun x ↦ if i = 0 then x 0 * x 1 else x 0 ^ 2 / 2 := by
  funext x
  fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceEq, ↓reduceIte]; cas)

/-- The third derivative words of `x₁²/2` vanish. -/
private theorem sq_half_word_three (i k l : Fin 2) (y : ℝ^2) :
    iteratedPartialDeriv [i, k, l] (fun z : ℝ^2 ↦ z 0 ^ 2 / 2) y = 0 := by
  change (∂[i] (fun y ↦ (∂[k] (fun w ↦ (∂[l] (fun z : ℝ^2 ↦ z 0 ^ 2 / 2)) w)) y)) y = 0
  rw [partialDeriv_sq_half l]
  by_cases hl : l = 0
  · simp only [hl, ↓reduceIte]
    rw [partialDeriv_coord 0 k]
    exact partialDeriv_const _
  · simp only [hl, ↓reduceIte]
    rw [partialDeriv_const_fun 0 k]
    exact partialDeriv_const 0

/-- The second and third derivative words of `x₁²/2` and `x₁² x₂/2` at the origin used by the
temperature corrections, and the vanishing of their fourth derivative words. -/
private theorem quadratic_jets :
    iteratedPartialDeriv [0, 0] (fun z : ℝ^2 ↦ z 0 ^ 2 / 2) 0 = 1 ∧
    iteratedPartialDeriv [0, 0] (fun z : ℝ^2 ↦ z 0 ^ 2 * z 1 / 2) 0 = 0 ∧
    iteratedPartialDeriv [0, 1, 0] (fun z : ℝ^2 ↦ z 0 ^ 2 / 2) 0 = 0 ∧
    iteratedPartialDeriv [0, 1, 0] (fun z : ℝ^2 ↦ z 0 ^ 2 * z 1 / 2) 0 = 1 ∧
    (∀ i k l j : Fin 2, ∀ y : ℝ^2,
      iteratedPartialDeriv [i, k, l, j] (fun z : ℝ^2 ↦ z 0 ^ 2 / 2) y = 0) ∧
    (∀ i k l j : Fin 2, ∀ y : ℝ^2,
      iteratedPartialDeriv [i, k, l, j] (fun z : ℝ^2 ↦ z 0 ^ 2 * z 1 / 2) y = 0) := by
  obtain ⟨-, -, -, -, m₅, m₆⟩ := monomial_jets
  refine ⟨?_, ?_, ?_, ?_, fun i k l j y ↦ ?_, fun i k l j y ↦ ?_⟩
  · change (∂[(0 : Fin 2)] (fun y ↦ (∂[(0 : Fin 2)] (fun z : ℝ^2 ↦ z 0 ^ 2 / 2)) y)) 0 = 1
    rw [partialDeriv_sq_half 0]
    simp
  · change (∂[(0 : Fin 2)] (fun y ↦ (∂[(0 : Fin 2)] (fun z : ℝ^2 ↦ z 0 ^ 2 * z 1 / 2)) y)) 0 = 0
    rw [partialDeriv_sq_mul_half 0]
    simp only [↓reduceIte]
    rw [show (∂[(0 : Fin 2)] (fun x : ℝ^2 ↦ x 0 * x 1)) 0 =
      (fun x : ℝ^2 ↦ (∂[(0 : Fin 2)] (fun z : ℝ^2 ↦ z 0 * z 1)) x) 0 from rfl,
      partialDeriv_coord_mul 0]
    simp
  · change (∂[(0 : Fin 2)] (fun y ↦ (∂[(1 : Fin 2)] (fun w ↦
      (∂[(0 : Fin 2)] (fun z : ℝ^2 ↦ z 0 ^ 2 / 2)) w)) y)) 0 = 0
    rw [partialDeriv_sq_half 0]
    simp only [↓reduceIte]
    rw [partialDeriv_coord 0 1]
    exact partialDeriv_const _
  · change (∂[(0 : Fin 2)] (fun y ↦ (∂[(1 : Fin 2)] (fun w ↦
      (∂[(0 : Fin 2)] (fun z : ℝ^2 ↦ z 0 ^ 2 * z 1 / 2)) w)) y)) 0 = 1
    rw [partialDeriv_sq_mul_half 0]
    simp only [↓reduceIte]
    rw [partialDeriv_coord_mul 1]
    simp
  · rw [show [i, k, l, j] = [i, k, l] ++ [j] from rfl, iteratedPartialDeriv_append_single,
      partialDeriv_sq_half j]
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]
      exact m₅ i k l y
    · simp only [hj, ↓reduceIte]
      change (∂[i] (fun y ↦ (∂[k] (fun w ↦ (∂[l] (fun _ : ℝ^2 ↦ (0 : ℝ))) w)) y)) y = 0
      rw [partialDeriv_const_fun 0 l, partialDeriv_const_fun 0 k]
      exact partialDeriv_const 0
  · rw [show [i, k, l, j] = [i, k, l] ++ [j] from rfl, iteratedPartialDeriv_append_single,
      partialDeriv_sq_mul_half j]
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]
      exact m₆ i k l y
    · simp only [hj, ↓reduceIte]
      exact sq_half_word_three i k l y

/-- The projection `x ↦ (0, x₂)` onto the vertical axis. -/
def verticalProj : ℝ^2 →L[ℝ] ℝ^2 :=
  (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 1)

/-- The projection `x ↦ (x₁, 0)` onto the horizontal axis. -/
private def horizontalProj : ℝ^2 →L[ℝ] ℝ^2 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1)

/-- The projection onto the vertical axis keeps the second coordinate. -/
theorem verticalProj_apply (x : ℝ^2) :
    verticalProj x = EuclideanSpace.single 1 (x 1) := by
  ext i
  fin_cases i <;> simp [verticalProj]

/-- The projection onto the vertical axis fixes the points of the axis. -/
theorem verticalProj_of_apply_zero {x : ℝ^2} (hx : x 0 = 0) : verticalProj x = x := by
  rw [verticalProj_apply]
  ext i
  fin_cases i <;> simp [hx]

/-- The projection onto the vertical axis lands on the axis. -/
theorem verticalProj_apply_zero (x : ℝ^2) : verticalProj x 0 = 0 := by
  simp [verticalProj_apply]

/-- The projection onto the vertical axis is invariant under the reflection in `x₁`. -/
theorem verticalProj_coordinateReflection (x : ℝ^2) :
    verticalProj (coordinateReflection 0 x) = verticalProj x := by
  simp [verticalProj_apply]

private theorem horizontalProj_apply (x : ℝ^2) :
    horizontalProj x = EuclideanSpace.single 0 (x 0) := by
  ext i
  fin_cases i <;> simp [horizontalProj]

private theorem norm_verticalProj_le : ‖verticalProj‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [verticalProj_apply, PiLp.norm_single, one_mul]
    exact PiLp.norm_apply_le x 1

private theorem norm_horizontalProj_le : ‖horizontalProj‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [horizontalProj_apply, PiLp.norm_single, one_mul]
    exact PiLp.norm_apply_le x 0

/-- `‖Dⁱ(f ∘ π)(x)‖ ≤ ‖Dⁱf(πx)‖` for a linear map `π` of norm at most one. -/
private theorem norm_iteratedFDeriv_comp_le {f : ℝ^2 → ℝ} {k : ℕ} (hf : ContDiff ℝ k f)
    {π : ℝ^2 →L[ℝ] ℝ^2} (hπ : ‖π‖ ≤ 1) (x : ℝ^2) {i : ℕ} (hi : i ≤ k) :
    ‖iteratedFDeriv ℝ i (fun y ↦ f (π y)) x‖ ≤ ‖iteratedFDeriv ℝ i f (π x)‖ := by
  rw [show (fun y ↦ f (π y)) = f ∘ π from rfl,
    π.iteratedFDeriv_comp_right hf x (by exact_mod_cast hi)]
  calc _ ≤ ‖iteratedFDeriv ℝ i f (π x)‖ * ∏ _ : Fin i, ‖π‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ i f (π x)‖ * 1 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hπ
    _ = _ := mul_one _

/-- **The axis correction is small.** If every derivative word of length at most four of a `C⁴`
function `a` is at most `η`, then so is every such word of `a(0, x₂) χ₁(x₁, 0)`, up to a fixed
factor. -/
private theorem exists_axisCorrection_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {a : ℝ^2 → ℝ}, ContDiff ℝ 4 a → ∀ {η : ℝ}, 0 ≤ η →
      (∀ w : List (Fin 2), w.length ≤ 4 → ∀ x, |iteratedPartialDeriv w a x| ≤ η) →
      ∀ w : List (Fin 2), w.length ≤ 4 → ∀ x,
        |iteratedPartialDeriv w
          (fun y ↦ a (verticalProj y) * radialCutoff 1 (horizontalProj y)) x| ≤ M * η := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_iteratedFDeriv_radialCutoff_le (n := 2) 4
  refine ⟨256 * M, by positivity, fun {a} ha {η} hη hwa w hw x ↦ ?_⟩
  have hχ : ContDiff ℝ 4 (fun y ↦ radialCutoff 1 (horizontalProj y)) :=
    ((radialCutoff_contDiff 1).of_le (by simp)).comp horizontalProj.contDiff
  have haπ : ContDiff ℝ 4 (fun y ↦ a (verticalProj y)) := ha.comp verticalProj.contDiff
  have hA : ContDiff ℝ 4 (fun y ↦ a (verticalProj y) * radialCutoff 1 (horizontalProj y)) :=
    haπ.mul hχ
  have h1 : ∀ i ≤ 4, ‖iteratedFDeriv ℝ i (fun y ↦ a (verticalProj y)) x‖ ≤ 16 * η := by
    intro i hi
    calc ‖iteratedFDeriv ℝ i (fun y ↦ a (verticalProj y)) x‖
        ≤ ‖iteratedFDeriv ℝ i a (verticalProj x)‖ :=
          norm_iteratedFDeriv_comp_le ha norm_verticalProj_le x hi
      _ ≤ ((2 : ℕ) : ℝ) ^ i * η :=
          norm_iteratedFDeriv_le_of_forall_word i (ha.of_le (by exact_mod_cast hi)).contDiffAt
            fun w hw ↦ by
              rw [Real.norm_eq_abs]
              exact hwa w (by omega) _
      _ ≤ 2 ^ 4 * η := by
          push_cast
          gcongr
          exact one_le_two
      _ = 16 * η := by norm_num
  have h2 : ∀ i ≤ 4, ‖iteratedFDeriv ℝ i (fun y ↦ radialCutoff 1 (horizontalProj y)) x‖ ≤ M := by
    intro i hi
    calc ‖iteratedFDeriv ℝ i (fun y ↦ radialCutoff 1 (horizontalProj y)) x‖
        ≤ ‖iteratedFDeriv ℝ i (radialCutoff 1) (horizontalProj x)‖ :=
          norm_iteratedFDeriv_comp_le ((radialCutoff_contDiff 1).of_le (by simp))
            norm_horizontalProj_le x hi
      _ ≤ M * 1⁻¹ ^ i := hM i hi 1 one_pos _
      _ = M := by simp
  refine (show |iteratedPartialDeriv w
      (fun y ↦ a (verticalProj y) * radialCutoff 1 (horizontalProj y)) x| ≤
      ‖iteratedFDeriv ℝ w.length
        (fun y ↦ a (verticalProj y) * radialCutoff 1 (horizontalProj y)) x‖ by
    rw [← Real.norm_eq_abs]
    exact norm_iteratedPartialDeriv_le_norm_iteratedFDeriv w
      (hA.of_le (by exact_mod_cast hw)).contDiffAt).trans ?_
  refine (norm_iteratedFDeriv_mul_le haπ hχ x (by exact_mod_cast hw)).trans ?_
  calc ∑ i ∈ Finset.range (w.length + 1), (w.length.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y ↦ a (verticalProj y)) x‖ *
          ‖iteratedFDeriv ℝ (w.length - i) (fun y ↦ radialCutoff 1 (horizontalProj y)) x‖
      ≤ ∑ i ∈ Finset.range (w.length + 1), (w.length.choose i : ℝ) * (16 * η) * M := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i ≤ w.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        gcongr
        · exact h1 i (hi'.trans hw)
        · exact h2 _ ((Nat.sub_le _ _).trans hw)
    _ = (∑ i ∈ Finset.range (w.length + 1), (w.length.choose i : ℝ)) * (16 * η) * M := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = 2 ^ w.length * (16 * η * M) := by
        rw [show (∑ i ∈ Finset.range (w.length + 1), (w.length.choose i : ℝ)) = 2 ^ w.length by
          exact_mod_cast Nat.sum_range_choose w.length]
        ring
    _ ≤ 2 ^ 4 * (16 * η * M) := by
        gcongr
        exact one_le_two
    _ = 256 * M * η := by ring

/-- The jet terms of the partial derivatives of a smooth compactly supported function that
vanishes beyond radius four, for the corrections of `exists_even_data`. -/
private theorem exists_even_data_cutoff (ψ : ℝ^2 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψs : ∀ x : ℝ^2, 4 < ‖x‖ → ψ x = 0) (j : Fin 2) :
    ∃ B, 0 ≤ B ∧ ∀ x : ℝ^2, 1 ≤ ‖x‖ → jetWeight (1 / 2) x *
      (|(∂[j] ψ) x| + ‖x‖ * ‖fderiv ℝ (fun y ↦ (∂[j] ψ) y) x‖) ≤ B := by
  refine exists_jetTerm_le_of_cutoff (by norm_num) (contDiff_top_partialDeriv hψ)
    (hψc.iteratedPartialDeriv [j]) fun x hx ↦ ?_
  have hev : ψ =ᶠ[𝓝 x] fun _ ↦ 0 :=
    Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
      fun y hy ↦ hψs y hy
  change fderiv ℝ ψ x (EuclideanSpace.single j 1) = 0
  rw [hev.fderiv_eq]
  simp

/-- The jet terms of the far-field tail `(1 - χ_R) F` in `exists_even_data`. -/
private theorem exists_even_data_tail {F : ℝ^2 → ℝ} (hF : ContDiff ℝ 4 F) {α K R δ : ℝ}
    (hα : α < 1 / 2) (hK0 : 0 ≤ K) (hR2 : 2 ≤ R)
    (hK : ∀ R : ℝ, 1 ≤ R → ∀ j ≤ 2, ∀ x ∈ upperHalfPlane, R ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ j (fun y ↦ (1 - radialCutoff R y) * F y) x‖ ≤ K * ‖x‖ ^ (α - j))
    (hRδ : 4 * (2 * K) * R ^ (1 / 2 + (α - 1)) ≤ δ / 2) (hδ : 0 < δ) (i : Fin 2) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) :
    jetWeight (1 / 2) x * (|(∂[i] (fun y ↦ (1 - radialCutoff R y) * F y)) x| +
      ‖x‖ * ‖fderiv ℝ (fun y ↦ (∂[i] (fun y ↦ (1 - radialCutoff R y) * F y)) y) x‖) ≤
        δ / 2 := by
  have hR0 : 0 < R := by linarith
  set T : ℝ^2 → ℝ := fun y ↦ (1 - radialCutoff R y) * F y with hT_def
  have hT : ContDiff ℝ 4 T :=
    (contDiff_const.sub ((radialCutoff_contDiff R).of_le (by simp))).mul hF
  rcases le_or_gt R ‖x‖ with hxR | hxR
  · have hv1 : ‖iteratedFDeriv ℝ 1 T x‖ ≤ K * ‖x‖ ^ (α - 1) := by
      have := hK R (by linarith) 1 (by norm_num) x hx hxR
      rwa [Nat.cast_one] at this
    have hv2 : ‖iteratedFDeriv ℝ 2 T x‖ ≤ K * ‖x‖ ^ (α - 1 - 1) := by
      have := hK R (by linarith) 2 le_rfl x hx hxR
      rwa [show α - ((2 : ℕ) : ℝ) = α - 1 - 1 by push_cast; ring] at this
    exact (jetTerm_partialDeriv_le_of_decay (by norm_num) (by linarith) hK0 (by linarith)
      (hT.of_le (by norm_num)) hxR hv1 hv2 i).trans hRδ
  · have hT0 : T =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hxR] with z hz
      simp only [hT_def, radialCutoff_eq_one hR0 hz.le, sub_self, zero_mul]
    have hDT0 : (fun y ↦ (∂[i] T) y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hT0.eventuallyEq_nhds] with z hz
      change fderiv ℝ T z (EuclideanSpace.single i 1) = 0
      rw [hz.fderiv_eq]
      simp
    rw [jetTerm_eq_zero_of_eventuallyEq hDT0]
    positivity

/-- The jet terms of the components of the gradient of the error of `exists_even_data` beyond the
unit ball, from those of its pieces. -/
private theorem exists_even_data_far {g a' ψ₁ ψ₂ T : ℝ^2 → ℝ} {d₁ d₂ η L B₁ B₂ e : ℝ}
    (ha' : ContDiff ℝ 4 a') (hψ₁ : ContDiff ℝ ∞ ψ₁) (hψ₂ : ContDiff ℝ ∞ ψ₂)
    (hT : ContDiff ℝ 4 T)
    (hwg : ∀ w : List (Fin 2), w.length ≤ 4 → ∀ x, iteratedPartialDeriv w g x =
      iteratedPartialDeriv w a' x + d₁ * iteratedPartialDeriv w ψ₁ x +
        d₂ * iteratedPartialDeriv w ψ₂ x - iteratedPartialDeriv w T x)
    (hη : 0 < η) (hL1 : 1 ≤ L)
    (hwa' : ∀ w : List (Fin 2), w.length ≤ 4 → ∀ x, |iteratedPartialDeriv w a' x| ≤ η)
    (hasupp : ∀ x : ℝ^2, L < ‖x‖ → a' x = 0) (hd₁η : |d₁| ≤ η) (hd₂η : |d₂| ≤ η) (i : Fin 2)
    {x : ℝ^2} (hx1 : 1 ≤ ‖x‖)
    (hP₁ : jetWeight (1 / 2) x * (|(∂[i] ψ₁) x| + ‖x‖ * ‖fderiv ℝ (fun y ↦ (∂[i] ψ₁) y) x‖) ≤ B₁)
    (hP₂ : jetWeight (1 / 2) x * (|(∂[i] ψ₂) x| + ‖x‖ * ‖fderiv ℝ (fun y ↦ (∂[i] ψ₂) y) x‖) ≤ B₂)
    (hT' : jetWeight (1 / 2) x * (|(∂[i] T) x| + ‖x‖ * ‖fderiv ℝ (fun y ↦ (∂[i] T) y) x‖) ≤ e) :
    jetWeight (1 / 2) x * (|(∂[i] g) x| + ‖x‖ * ‖fderiv ℝ (fun y ↦ (∂[i] g) y) x‖) ≤
      2 * L ^ (1 / 2 : ℝ) * (1 + 2 * L) * η + η * B₁ + η * B₂ + e := by
  have hd1 : ∀ g : ℝ^2 → ℝ, ContDiff ℝ 1 g → ∀ x, DifferentiableAt ℝ g x :=
    fun g hg x ↦ (hg.differentiable (by norm_num)) x
  have hgi : (fun y ↦ (∂[i] g) y) = fun y ↦ (∂[i] a') y + d₁ * (∂[i] ψ₁) y +
      d₂ * (∂[i] ψ₂) y - (∂[i] T) y := by
    funext y
    exact hwg [i] (by simp) y
  have hgix : (∂[i] g) x = (∂[i] a') x + d₁ * (∂[i] ψ₁) x + d₂ * (∂[i] ψ₂) x - (∂[i] T) x :=
    congrFun hgi x
  rw [hgix, hgi]
  have hda : ∀ k : Fin 2, ContDiff ℝ 1 (fun y ↦ (∂[k] a') y) := fun k ↦ ha'.partialDeriv k
  have hdT : ∀ k : Fin 2, ContDiff ℝ 1 (fun y ↦ (∂[k] T) y) := fun k ↦ hT.partialDeriv k
  have ha'' : jetWeight (1 / 2) x * (|(∂[i] a') x| + ‖x‖ * ‖fderiv ℝ (fun y ↦ (∂[i] a') y) x‖)
      ≤ 2 * L ^ (1 / 2 : ℝ) * (1 + 2 * L) * η := by
    have hs : ∀ y : ℝ^2, L < ‖y‖ → (∂[i] a') y = 0 := by
      intro y hy
      have hev : a' =ᶠ[𝓝 y] fun _ ↦ 0 :=
        Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hy)
          fun z hz ↦ hasupp z hz
      change fderiv ℝ a' y (EuclideanSpace.single i 1) = 0
      rw [hev.fderiv_eq]
      simp
    exact jetTerm_le_of_support (b := 1 / 2) (by norm_num) (a := fun y ↦ (∂[i] a') y) hη.le
      hL1 (fun y ↦ hwa' [i] (by simp) y) (fun k y ↦ hwa' [k, i] (by simp) y) hs hx1
  exact jetTerm_le_of_pieces (hd1 _ (hda i) x)
    (hd1 _ ((contDiff_top_partialDeriv hψ₁).of_le (by simp)) x)
    (hd1 _ ((contDiff_top_partialDeriv hψ₂).of_le (by simp)) x) (hd1 _ (hdT i) x)
    ha'' hP₁ hP₂ hT' hd₁η hd₂η

/-- The two components of the gradient of the error of `exists_even_data` are small jets, from
the parity of the error, its jets at the origin, its fourth derivatives near the origin and the
jet terms beyond the unit ball. -/
private theorem exists_even_data_jets {g : ℝ^2 → ℝ} (hg : ContDiff ℝ 4 g)
    (hgeven : IsEvenUnderCoordinateReflection 0 g) (hgaxis : VanishesOnCoordinateHyperplane 0 g)
    {η e' : ℝ} (hη : 0 ≤ η) (he' : 0 ≤ e')
    (h00 : iteratedPartialDeriv [0, 0] g 0 = 0) (h010 : iteratedPartialDeriv [0, 1, 0] g 0 = 0)
    (h4 : ∀ (i k l j : Fin 2) (y : ℝ^2), ‖y‖ ≤ 1 → |iteratedPartialDeriv [i, k, l, j] g y| ≤ η)
    (hfar : ∀ i : Fin 2, ∀ x ∈ upperHalfPlane, 1 ≤ ‖x‖ →
      jetWeight (1 / 2) x * (|(∂[i] g) x| + ‖x‖ * ‖fderiv ℝ (fun y ↦ (∂[i] g) y) x‖) ≤ e') :
    IsSmallJet (1 / 2) (32 * η + e') (fun x ↦ (∂[0] g) x) ∧
      IsSmallJet (1 / 2) (32 * η + e') (fun x ↦ (∂[1] g) x) := by
  have hd1 : ∀ g : ℝ^2 → ℝ, ContDiff ℝ 1 g → ∀ x, DifferentiableAt ℝ g x :=
    fun g hg x ↦ (hg.differentiable (by norm_num)) x
  -- parity of the derivatives
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hgD (i : Fin 2) : ContDiff ℝ 3 (fun x ↦ (∂[i] g) x) := hg.partialDeriv i
  have hgDD (i k : Fin 2) : ContDiff ℝ 2 (fun x ↦ (∂[i] (fun y ↦ (∂[k] g) y)) x) :=
    (hgD k).partialDeriv i
  have hgDDD (i k l : Fin 2) :
      ContDiff ℝ 1 (fun x ↦ (∂[i] (fun y ↦ (∂[k] (fun z ↦ (∂[l] g) z)) y)) x) :=
    (hgDD k l).partialDeriv i
  have o0 := hgeven.partialDeriv_same hg1
  have e1 := hgeven.partialDeriv_of_ne (j := 1) (by decide) hg1
  have e00 := o0.partialDeriv_same ((hgD 0).of_le (by norm_num))
  have o000 := e00.partialDeriv_same ((hgDD 0 0).of_le (by norm_num))
  have o10 := o0.partialDeriv_of_ne (j := 1) (by decide) ((hgD 0).of_le (by norm_num))
  have o110 := o10.partialDeriv_of_ne (j := 1) (by decide) ((hgDD 1 0).of_le (by norm_num))
  have o01 := e1.partialDeriv_same ((hgD 1).of_le (by norm_num))
  have e11 := e1.partialDeriv_of_ne (j := 1) (by decide) ((hgD 1).of_le (by norm_num))
  have o011 := e11.partialDeriv_same ((hgDD 1 1).of_le (by norm_num))
  have o101 := o01.partialDeriv_of_ne (j := 1) (by decide) ((hgDD 0 1).of_le (by norm_num))
  have v1 : VanishesOnCoordinateHyperplane 0 (fun x ↦ (∂[1] g) x) := fun x hx ↦
    hgaxis.partialDeriv_eq_zero_of_ne (j := 1) (by decide) hx (hd1 g hg1 x)
  have v11 : VanishesOnCoordinateHyperplane 0 (fun x ↦ (∂[1] (fun y ↦ (∂[1] g) y)) x) :=
    fun x hx ↦ v1.partialDeriv_eq_zero_of_ne (j := 1) (by decide) hx
      (hd1 _ ((hgD 1).of_le (by norm_num)) x)
  have v111 : VanishesOnCoordinateHyperplane 0
      (fun x ↦ (∂[1] (fun y ↦ (∂[1] (fun z ↦ (∂[1] g) z)) y)) x) :=
    fun x hx ↦ v11.partialDeriv_eq_zero_of_ne (j := 1) (by decide) hx
      (hd1 _ ((hgDD 1 1).of_le (by norm_num)) x)
  have hz : (0 : ℝ^2) ∈ coordinateHyperplane 0 := by simp [coordinateHyperplane]
  -- the comparison words
  have hcomm100 : (∂[1] (fun y ↦ (∂[0] (fun z ↦ (∂[0] g) z)) y)) 0 = 0 := by
    rw [partialDeriv_partialDeriv_comm 1 0 ((hgD 0).of_le (by norm_num)) 0]
    exact h010
  have hcomm001 : (∂[0] (fun y ↦ (∂[0] (fun z ↦ (∂[1] g) z)) y)) 0 = 0 := by
    rw [partialDeriv_partialDeriv_comm_of_contDiff 0 1 hg2]
    exact h010
  have hjet0 := isSmallJet_of_jets (b := 1 / 2) (e := η) (e' := e')
    (by norm_num) hη he' (hgD 0)
    (fun x hx0 _ ↦ o0.vanishesOnCoordinateHyperplane hx0) (odd_apply_zero o0)
    (fun i ↦ by
      fin_cases i
      · exact h00
      · exact odd_apply_zero o10)
    (fun i k ↦ by
      fin_cases i <;> fin_cases k
      · exact odd_apply_zero o000
      · exact h010
      · exact hcomm100
      · exact odd_apply_zero o110)
    (fun i k l y _ hy ↦ by
      change |iteratedPartialDeriv [i, k, l, 0] g y| ≤ η
      exact h4 i k l 0 y hy)
    (hfar 0)
  have hjet1 := isSmallJet_of_jets (b := 1 / 2) (e := η) (e' := e')
    (by norm_num) hη he' (hgD 1)
    (fun x hx0 _ ↦ v1 hx0) (v1 hz)
    (fun i ↦ by
      fin_cases i
      · exact odd_apply_zero o01
      · exact v11 hz)
    (fun i k ↦ by
      fin_cases i <;> fin_cases k
      · exact hcomm001
      · exact odd_apply_zero o011
      · exact odd_apply_zero o101
      · exact v111 hz)
    (fun i k l y _ hy ↦ by
      change |iteratedPartialDeriv [i, k, l, 1] g y| ≤ η
      exact h4 i k l 1 y hy)
    (hfar 1)
  exact ⟨hjet0, hjet1⟩

/-- A radius of the truncation in `exists_even_data`. -/
private theorem exists_even_data_radius {K α δ : ℝ} (hα : α < 1 / 2) (hδ : 0 < δ) :
    ∃ R : ℝ, 2 ≤ R ∧ 4 * (2 * K) * R ^ (1 / 2 + (α - 1)) ≤ δ / 2 := by
  have ht : Tendsto (fun R : ℝ ↦ 4 * (2 * K) * R ^ (1 / 2 + (α - 1))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (y := -(1 / 2 + (α - 1))) (by linarith)).const_mul
      (4 * (2 * K))
  obtain ⟨R, hR⟩ := ((ht.eventually (eventually_le_nhds (by linarith : (0 : ℝ) < δ / 2))).and
    (eventually_ge_atTop 2)).exists
  exact ⟨R, hR.2, hR.1⟩

/-- The cutoff in the horizontal coordinate of `exists_even_data` is even. -/
private theorem exists_even_data_cutoff_reflection (x : ℝ^2) :
    radialCutoff 1 (horizontalProj (coordinateReflection 0 x)) =
      radialCutoff 1 (horizontalProj x) := by
  have : horizontalProj (coordinateReflection 0 x) =
      coordinateReflection 0 (horizontalProj x) := by
    ext i
    fin_cases i <;> simp [horizontalProj_apply, coordinateReflection_apply_same]
  simp only [this, radialCutoff_even 1 0 _]

/-- The error of `exists_even_data` after the axis correction vanishes beyond `2R + 4`. -/
private theorem exists_even_data_supp {S G : ℝ^2 → ℝ} {R : ℝ}
    (hSsupp : ∀ x : ℝ^2, 2 * R + 2 < ‖x‖ → S x = 0) (hGsupp : ∀ x : ℝ^2, 2 * R < ‖x‖ → G x = 0)
    {x : ℝ^2} (hx : 2 * R + 2 + 2 < ‖x‖) :
    S x - G x - (S (verticalProj x) - G (verticalProj x)) * radialCutoff 1 (horizontalProj x) =
      0 := by
  have hsplit : ‖x‖ ≤ |x 1| + |x 0| := by
    have hx' : x = verticalProj x + horizontalProj x := by
      ext i
      fin_cases i <;> simp [verticalProj_apply, horizontalProj_apply]
    calc ‖x‖ = ‖verticalProj x + horizontalProj x‖ := by rw [← hx']
      _ ≤ ‖verticalProj x‖ + ‖horizontalProj x‖ := norm_add_le _ _
      _ = |x 1| + |x 0| := by
        rw [verticalProj_apply, horizontalProj_apply, PiLp.norm_single,
          PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs]
  have hax : S x - G x = 0 := by rw [hSsupp x (by linarith), hGsupp x (by linarith), sub_self]
  have hAx : (S (verticalProj x) - G (verticalProj x)) * radialCutoff 1 (horizontalProj x) =
      0 := by
    rcases le_or_gt |x 0| 2 with h0 | h0
    · have h1 : 2 * R + 2 < ‖verticalProj x‖ := by
        rw [verticalProj_apply, PiLp.norm_single, Real.norm_eq_abs]
        linarith
      rw [hSsupp _ h1, hGsupp _ (by linarith), sub_self, zero_mul]
    · have h1 : 2 * 1 < ‖horizontalProj x‖ := by
        rw [horizontalProj_apply, PiLp.norm_single, Real.norm_eq_abs]
        linarith
      rw [radialCutoff_eq_zero_of_le_norm one_pos h1.le, mul_zero]
  rw [hax, hAx, sub_self]

/-- **Smooth even data with small temperature jets.** Let `F` be `C⁴`, even in `x₁` and zero on
the vertical axis, with `‖DⁱF‖ ≤ C (1 + |x|)^{α - i}`, `i ≤ 2`, on the upper half-plane and
`α < 1/2`. For every `δ > 0` there is a smooth compactly supported `θ₀`, even in `x₁` and zero
on the vertical axis, such that both components of `∇(θ₀ - F)` are small jets for the exponent
`1/2` and the bound `δ`, and `∂ₓ∂ᵧ∂ₓ(θ₀ - F)(0) = 0`. This gives the temperature of the blowup
data. Proof: as for the vorticity, one order higher: truncate, mollify, subtract the values on
the axis times a cutoff in `x₁`, and restore the coefficients `∂ₓ²` and `∂ₓ∂ᵧ∂ₓ` at the origin;
then apply `isSmallJet_of_jets` to the two components of the gradient of the error. -/
theorem exists_even_data {F : ℝ^2 → ℝ} (hF : ContDiff ℝ 4 F)
    (heven : IsEvenUnderCoordinateReflection 0 F) (haxis : ∀ x : ℝ^2, x 0 = 0 → F x = 0)
    {C α : ℝ} (hC : 0 ≤ C) (hα : α < 1 / 2)
    (hdec : ∀ i ≤ 2, ∀ x ∈ upperHalfPlane,
      ‖iteratedFDeriv ℝ i F x‖ ≤ C * (1 + ‖x‖) ^ (α - i))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ₀ : ℝ^2 → ℝ, ContDiff ℝ ∞ θ₀ ∧ HasCompactSupport θ₀ ∧
      IsEvenUnderCoordinateReflection 0 θ₀ ∧ (∀ x : ℝ^2, x 0 = 0 → θ₀ x = 0) ∧
      IsSmallJet (1 / 2) δ (fun x ↦ (∂[0] (fun z ↦ θ₀ z - F z)) x) ∧
      IsSmallJet (1 / 2) δ (fun x ↦ (∂[1] (fun z ↦ θ₀ z - F z)) x) ∧
      (∂[0] (fun y ↦ (∂[1] (fun w ↦ (∂[0] (fun z ↦ θ₀ z - F z)) w)) y)) 0 = 0 := by
  -- the radius of the truncation
  obtain ⟨K, hK0, hK⟩ := exists_norm_iteratedFDeriv_tail_le (k := 2) (hF.of_le (by norm_num))
    hC (by linarith) hdec
  obtain ⟨R, hR2, hRδ⟩ := exists_even_data_radius (K := K) hα hδ
  have hR0 : 0 < R := by linarith
  -- the truncated profile
  set G : ℝ^2 → ℝ := fun x ↦ radialCutoff R x * F x with hG_def
  have hG : ContDiff ℝ 4 G := ((radialCutoff_contDiff R).of_le (by simp)).mul hF
  have hGc : HasCompactSupport G := (radialCutoff_hasCompactSupport hR0).mul_right
  have hGeven : IsEvenUnderCoordinateReflection 0 G := fun x ↦ by
    simp only [hG_def, radialCutoff_even R 0 x, heven x]
  have hGsupp : ∀ x : ℝ^2, 2 * R < ‖x‖ → G x = 0 := fun x hx ↦ by
    simp only [hG_def, radialCutoff_eq_zero_of_le_norm hR0 hx.le, zero_mul]
  have hGaxis : ∀ x : ℝ^2, x 0 = 0 → G x = 0 := fun x hx ↦ by
    simp only [hG_def, haxis x hx, mul_zero]
  -- the corrections
  set Q₁ : ℝ^2 → ℝ := fun z ↦ z 0 ^ 2 / 2 with hQ₁
  set Q₂ : ℝ^2 → ℝ := fun z ↦ z 0 ^ 2 * z 1 / 2 with hQ₂
  have hp₀ : ContDiff ℝ ∞ (fun z : ℝ^2 ↦ z 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have hp₁ : ContDiff ℝ ∞ (fun z : ℝ^2 ↦ z 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have hQ₁s : ContDiff ℝ ∞ Q₁ := (hp₀.pow 2).div_const 2
  have hQ₂s : ContDiff ℝ ∞ Q₂ := ((hp₀.pow 2).mul hp₁).div_const 2
  have hQ₁even : IsEvenUnderCoordinateReflection 0 Q₁ := fun x ↦ by
    simp [hQ₁, coordinateReflection_apply_same]
  have hQ₂even : IsEvenUnderCoordinateReflection 0 Q₂ := fun x ↦ by
    simp [hQ₂, coordinateReflection_apply_same]
  obtain ⟨hψ₁, hψ₁c, hψ₁s, hψ₁e⟩ := cutoff_mul hQ₁s
  obtain ⟨hψ₂, hψ₂c, hψ₂s, hψ₂e⟩ := cutoff_mul hQ₂s
  set ψ₁ : ℝ^2 → ℝ := fun z ↦ radialCutoff 2 z * Q₁ z with hψ₁_def
  set ψ₂ : ℝ^2 → ℝ := fun z ↦ radialCutoff 2 z * Q₂ z with hψ₂_def
  have hψ₁even : IsEvenUnderCoordinateReflection 0 ψ₁ := fun x ↦ by
    simp only [hψ₁_def, radialCutoff_even 2 0 x, hQ₁even x]
  have hψ₂even : IsEvenUnderCoordinateReflection 0 ψ₂ := fun x ↦ by
    simp only [hψ₂_def, radialCutoff_even 2 0 x, hQ₂even x]
  have hψ₁axis : ∀ x : ℝ^2, x 0 = 0 → ψ₁ x = 0 := fun x hx ↦ by simp [hψ₁_def, hQ₁, hx]
  have hψ₂axis : ∀ x : ℝ^2, x 0 = 0 → ψ₂ x = 0 := fun x hx ↦ by simp [hψ₂_def, hQ₂, hx]
  choose Bψ₁ hBψ₁0 hBψ₁ using exists_even_data_cutoff ψ₁ hψ₁ hψ₁c hψ₁s
  choose Bψ₂ hBψ₂0 hBψ₂ using exists_even_data_cutoff ψ₂ hψ₂ hψ₂c hψ₂s
  set B : ℝ := ∑ j, Bψ₁ j + ∑ j, Bψ₂ j with hB
  have hB0 : 0 ≤ B :=
    add_nonneg (Finset.sum_nonneg fun j _ ↦ hBψ₁0 j) (Finset.sum_nonneg fun j _ ↦ hBψ₂0 j)
  obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆⟩ := quadratic_jets
  obtain ⟨M, hM0, hMA⟩ := exists_axisCorrection_le
  -- the tolerance of the mollification
  set L : ℝ := 2 * R + 2 + 2 with hL
  have hL1 : 1 ≤ L := by linarith
  set K₁ : ℝ := 2 * L ^ (1 / 2 : ℝ) * (1 + 2 * L) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set η : ℝ := δ / (2 * (32 + K₁ + B)) with hη_def
  have hη : 0 < η := by positivity
  have hηδ : (32 + K₁ + B) * η = δ / 2 := by
    rw [hη_def]
    field_simp
  set η₀ : ℝ := η / (1 + M) with hη₀_def
  have hη₀ : 0 < η₀ := by positivity
  have hη₀η : (1 + M) * η₀ = η := by
    rw [hη₀_def]
    field_simp
  obtain ⟨j, hj⟩ := (eventually_abs_iteratedPartialDeriv_mollify_sub_le hG hGc hη₀).exists
  set ε : ℝ := 1 / ((j : ℝ) + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  set S : ℝ^2 → ℝ := mollify (standardMollifier 2) ε G with hS_def
  have hS : ContDiff ℝ ∞ S := mollify_contDiff_of_pos _ hε0 G hG.continuous.locallyIntegrable
  have hSeven : IsEvenUnderCoordinateReflection 0 S :=
    mollify_even_of_ae _ 0
      (fun y ↦ by simp only [standardMollifier_eq_norm, norm_coordinateReflection]) hε0
      (Eventually.of_forall hGeven)
  have hSsupp : ∀ x : ℝ^2, 2 * R + 2 < ‖x‖ → S x = 0 := fun x hx ↦
    mollify_eq_zero_of_lt_norm hGsupp hε0 hε1 hx
  -- the mollification error and the axis correction
  set a : ℝ^2 → ℝ := fun x ↦ S x - G x with ha_def
  have ha : ContDiff ℝ 4 a := (hS.of_le (by simp)).sub hG
  have hwa : ∀ w : List (Fin 2), w.length ≤ 4 → ∀ x, |iteratedPartialDeriv w a x| ≤ η₀ := by
    intro w hw x
    rw [ha_def, iteratedPartialDeriv_sub (hS.of_le (by simp)) hG w hw x]
    exact hj w hw x
  set β : ℝ^2 → ℝ := fun y ↦ radialCutoff 1 (horizontalProj y) with hβ_def
  have hβ : ContDiff ℝ ∞ β := (radialCutoff_contDiff 1).comp horizontalProj.contDiff
  set A : ℝ^2 → ℝ := fun y ↦ a (verticalProj y) * β y with hA_def
  have hA : ContDiff ℝ 4 A := (ha.comp verticalProj.contDiff).mul (hβ.of_le (by simp))
  have hAS : A = fun y ↦ S (verticalProj y) * β y := by
    funext y
    have : G (verticalProj y) = 0 := hGaxis _ (verticalProj_apply_zero y)
    simp only [hA_def, ha_def, this, sub_zero]
  have hwA := hMA ha hη₀.le hwa
  set a' : ℝ^2 → ℝ := fun x ↦ a x - A x with ha'_def
  have ha' : ContDiff ℝ 4 a' := ha.sub hA
  have hwa' : ∀ w : List (Fin 2), w.length ≤ 4 → ∀ x, |iteratedPartialDeriv w a' x| ≤ η := by
    intro w hw x
    rw [ha'_def, iteratedPartialDeriv_sub ha hA w hw x, ← hη₀η]
    have h1 := hwa w hw x
    have h2 := hwA w hw x
    linarith [abs_sub (iteratedPartialDeriv w a x) (iteratedPartialDeriv w A x)]
  have hasupp : ∀ x : ℝ^2, L < ‖x‖ → a' x = 0 := fun x hx ↦
    exists_even_data_supp hSsupp hGsupp hx
  set d₁ : ℝ := -iteratedPartialDeriv [0, 0] a' 0 with hd₁
  set d₂ : ℝ := -iteratedPartialDeriv [0, 1, 0] a' 0 with hd₂
  have hd₁η : |d₁| ≤ η := by rw [hd₁, abs_neg]; exact hwa' [0, 0] (by simp) 0
  have hd₂η : |d₂| ≤ η := by rw [hd₂, abs_neg]; exact hwa' [0, 1, 0] (by simp) 0
  -- the data
  set θ₀ : ℝ^2 → ℝ := fun x ↦ S x - S (verticalProj x) * β x + d₁ * ψ₁ x + d₂ * ψ₂ x
    with hθ₀_def
  have hθ₀ : ContDiff ℝ ∞ θ₀ :=
    ((hS.sub ((hS.comp verticalProj.contDiff).mul hβ)).add (contDiff_const.mul hψ₁)).add
      (contDiff_const.mul hψ₂)
  have hβeven : ∀ x : ℝ^2, β (coordinateReflection 0 x) = β x :=
    exists_even_data_cutoff_reflection
  have hθ₀even : IsEvenUnderCoordinateReflection 0 θ₀ := fun x ↦ by
    simp only [hθ₀_def, hSeven x, verticalProj_coordinateReflection x, hβeven x, hψ₁even x,
      hψ₂even x]
  have hθ₀axis : ∀ x : ℝ^2, x 0 = 0 → θ₀ x = 0 := by
    intro x hx
    have hv : verticalProj x = x := verticalProj_of_apply_zero hx
    have hb : β x = 1 := by
      simp only [hβ_def]
      exact radialCutoff_eq_one one_pos (by simp [horizontalProj_apply, hx])
    have e : θ₀ x = S x - S (verticalProj x) * β x + d₁ * ψ₁ x + d₂ * ψ₂ x := rfl
    rw [e, hv, hb, hψ₁axis x hx, hψ₂axis x hx]
    ring
  have hθ₀c : HasCompactSupport θ₀ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) L) fun x hx ↦ ?_
    have hxL : L < ‖x‖ := by simpa using hx
    have h1 : S x - S (verticalProj x) * β x = a' x + G x := by
      simp only [ha'_def, ha_def, hAS]
      ring
    have h4 : (4 : ℝ) < ‖x‖ := by linarith
    have e : θ₀ x = S x - S (verticalProj x) * β x + d₁ * ψ₁ x + d₂ * ψ₂ x := rfl
    have e₁ : ψ₁ x = 0 := hψ₁s x h4
    have e₂ : ψ₂ x = 0 := hψ₂s x h4
    rw [e, h1, hasupp x hxL, hGsupp x (by linarith), e₁, e₂]
    ring
  -- the error
  set T : ℝ^2 → ℝ := fun y ↦ (1 - radialCutoff R y) * F y with hT_def
  have hT : ContDiff ℝ 4 T :=
    (contDiff_const.sub ((radialCutoff_contDiff R).of_le (by simp))).mul hF
  set g : ℝ^2 → ℝ := fun x ↦ θ₀ x - F x with hg_def
  have hgeq : g = fun x ↦ a' x + d₁ * ψ₁ x + d₂ * ψ₂ x - T x := by
    funext x
    simp only [hg_def, hθ₀_def, ha'_def, ha_def, hAS, hT_def, hG_def]
    ring
  have hg : ContDiff ℝ 4 g := (hθ₀.of_le (by simp)).sub hF
  have hgeven : IsEvenUnderCoordinateReflection 0 g := fun x ↦ by
    simp only [hg_def, hθ₀even x, heven x]
  have hgaxis : VanishesOnCoordinateHyperplane 0 g := fun x hx ↦ by
    simp only [hg_def, hθ₀axis x hx, haxis x hx, sub_self]
  have hwg : ∀ w : List (Fin 2), w.length ≤ 4 → ∀ x, iteratedPartialDeriv w g x =
      iteratedPartialDeriv w a' x + d₁ * iteratedPartialDeriv w ψ₁ x +
        d₂ * iteratedPartialDeriv w ψ₂ x - iteratedPartialDeriv w T x := by
    intro w hw x
    rw [hgeq]
    exact iteratedPartialDeriv_combo ha' (hψ₁.of_le (by simp)) (hψ₂.of_le (by simp)) hT d₁ d₂
      w hw x
  have hnear : ∀ y : ℝ^2, ‖y‖ < 2 → ∀ w : List (Fin 2), w.length ≤ 4 →
      iteratedPartialDeriv w g y = iteratedPartialDeriv w a' y +
        d₁ * iteratedPartialDeriv w Q₁ y + d₂ * iteratedPartialDeriv w Q₂ y := by
    intro y hy w hw
    have hT0 : T =ᶠ[𝓝 y] (0 : ℝ^2 → ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (hy.trans_le hR2)] with z hz
      simp only [hT_def, Pi.zero_apply, radialCutoff_eq_one hR0 hz.le, sub_self, zero_mul]
    rw [hwg w hw y, ((hψ₁e y hy).iteratedPartialDeriv w).eq_of_nhds,
      ((hψ₂e y hy).iteratedPartialDeriv w).eq_of_nhds, (hT0.iteratedPartialDeriv w).eq_of_nhds,
      iteratedPartialDeriv_zero, sub_zero]
  have h00 : iteratedPartialDeriv [0, 0] g 0 = 0 := by
    rw [hnear 0 (by simp) [0, 0] (by simp), q₁, q₂, hd₁]
    ring
  have h010 : iteratedPartialDeriv [0, 1, 0] g 0 = 0 := by
    rw [hnear 0 (by simp) [0, 1, 0] (by simp), q₃, q₄, hd₂]
    ring
  -- the jet terms of the components
  have hfar (i : Fin 2) : ∀ x ∈ upperHalfPlane, 1 ≤ ‖x‖ →
      jetWeight (1 / 2) x * (|(∂[i] g) x| + ‖x‖ * ‖fderiv ℝ (fun y ↦ (∂[i] g) y) x‖) ≤
        K₁ * η + η * B + δ / 2 := by
    intro x hx hx1
    have hP₁ := (hBψ₁ i x hx1).trans (Finset.single_le_sum (fun j _ ↦ hBψ₁0 j)
      (Finset.mem_univ i))
    have hP₂ := (hBψ₂ i x hx1).trans (Finset.single_le_sum (fun j _ ↦ hBψ₂0 j)
      (Finset.mem_univ i))
    refine (exists_even_data_far ha' hψ₁ hψ₂ hT hwg hη hL1 hwa' hasupp hd₁η hd₂η i hx1 hP₁ hP₂
      (exists_even_data_tail hF hα hK0 hR2 hK hRδ hδ i hx)).trans (le_of_eq ?_)
    rw [hB, hK₁]
    ring
  -- the components are small jets
  have hsum : 32 * η + (K₁ * η + η * B + δ / 2) = δ := by linarith
  obtain ⟨hjet0, hjet1⟩ := exists_even_data_jets hg hgeven hgaxis hη.le (by positivity) h00 h010
    (fun i k l j y hy ↦ by
      rw [hnear y (by linarith) _ (by simp), q₅, q₆, mul_zero, mul_zero, add_zero, add_zero]
      exact hwa' _ (by simp) y)
    hfar
  rw [hsum] at hjet0 hjet1
  exact ⟨θ₀, hθ₀, hθ₀c, hθ₀even, hθ₀axis, hjet0, hjet1, h010⟩

end Boussinesq.BoundaryBlowup
