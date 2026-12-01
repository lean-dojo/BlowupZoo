/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Defs
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers.Basic
public import PDE.Analysis.Topology.Series

/-!
# The function space of the torus: divergence-free fields as sequences of Fourier coefficients

A real divergence-free field of period one is stored as its Fourier coefficients times
`√(1 + 4π²|k|²)`: `V` is the closed real subspace of `ℓ²(ℤ³; ℂ³)` of the sequences `a` with
`a(-k) = conj a(k)` and `k·a(k) = 0`. On `V` we define the heat operator `Breakdown.Periodic.heat`
and the bilinear term `Breakdown.Periodic.kernel` of the mild equation, a bounded bilinear map for
each `τ`. The constant of its bound `Breakdown.Periodic.kernelV_crude` depends on `τ`.
`NavierStokes.Unforced.Torus.Basic` proves the algebraic and continuity properties of the two
operators, and `NavierStokes.Unforced.Torus.Mild` defines mild solutions with them.

## Motivation

On which Banach space is the mild formulation of the Navier–Stokes equations on the torus
posed in the torus chain (question `unforced`)? This module defines the space `V`, the heat
operator and the bilinear term on it. Every module of the folder builds on these definitions.

## The idea

A field of period one on `ℝ³` has the Fourier coefficients `û(k) ∈ ℂ³`, `k ∈ ℤ³`. The space
`V` is the closed real subspace of `ℓ²(ℤ³; ℂ³)` of the sequences `a` with
`a(-k) = conj a(k)`, which says that the field is real, and `k·a(k) = 0`, which says that it
is divergence free. An element stands for the field with the coefficients
`coeff u k = a(k)/√w(k)`, where `w(k) = 1 + 4π²|k|²`, so the norm of `V` is
`(∑ₖ w(k) |û(k)|²)^(1/2)`. The heat operator multiplies `a(k)` by `e^(-4π²|k|²t)`. The
advection term `(u·∇)v` has the coefficients `advCoef u v k = ∑ⱼ 2πi (j·û(k - j)) v̂(j)`, and
`kernel τ u v` has the coefficients `-½ e^(-4π²|k|²τ) Pₖ (advCoef u v k + advCoef v u k)`,
with `Pₖ` the projection orthogonal to `k`. The module proves that this sequence lies in `V`
and that the kernel is a bounded bilinear map for each `τ`, with a constant that depends on
`τ`.

## Main results

* **definition** `Breakdown.Periodic.Lattice`, `PDE.Analysis.Coef` (in
  `PDE.Analysis.Complex.Definitions`), `Breakdown.Periodic.Seq`: the lattice `ℤ³`, the space
  `ℂ³` and the space `ℓ²(ℤ³; ℂ³)`.
* **definition** `Breakdown.Periodic.fieldSpace`, `Breakdown.Periodic.V`: the subspace of the
  sequences with the two conditions, and the space `V`.
  `Breakdown.Periodic.isClosed_fieldSpace` states that it is closed, which makes `V` a
  Banach space.
* **definition** `Breakdown.Periodic.weight`, `Breakdown.Periodic.heatFactor`,
  `Breakdown.Periodic.coeff`: the weight `1 + 4π²|k|²`, the factor
  `e^(-4π²|k|² max(t, 0))`, and the coefficient at `k` of an element of `V`.
* **definition** `Breakdown.Periodic.divPairing`, `Breakdown.Periodic.divFree`: the product
  `k·c`, and the projection `Pₖ` (the identity for `k = 0`).
* **definition** `Breakdown.Periodic.heat`: the heat operator on `V`, a bounded operator.
* **definition** `Breakdown.Periodic.advCoef`, `Breakdown.Periodic.kernelSeq`,
  `Breakdown.Periodic.kernel`: the advection coefficients, the sequence of the kernel (zero
  for `τ ≤ 0`), and the bounded bilinear map `kernel τ` on `V`.
* **all** `Breakdown.Periodic.memℓp_kernelSeq`, `Breakdown.Periodic.kernelSeq_mem`: the
  sequence of the kernel is square summable and satisfies the two conditions.
* **all** `Breakdown.Periodic.kernelV_crude`: for every `τ` there is `C` with
  `‖kernelV τ u v‖ ≤ C ‖u‖ ‖v‖`.
* and 13 further public declarations; 65 lemmas are private.
* **general lemma** `Breakdown.Periodic.freq_coord`, `Breakdown.Periodic.norm_sq_seq`,
  `Breakdown.Periodic.one_le_weight`, `Breakdown.Periodic.inner_freq_unitVector`,
  `Breakdown.Periodic.inner_freq` and 8 more, in the last section of the file: basic facts that
  several modules use. Each has its own docstring.

## Relations

The module imports only `NavierStokes.Unforced.Defs`. `NavierStokes.Unforced.Torus.Basic`
proves the algebraic and continuity properties of `Breakdown.Periodic.heat` and
`Breakdown.Periodic.kernel`, and `NavierStokes.Unforced.Torus.Mild` defines mild solutions.
The bound of the kernel that is uniform in `τ` is `Breakdown.Periodic.kernelSharpBound`. The
fractional analogue (`NavierStokes.Unforced.Frac.TorusHeat`,
`NavierStokes.Unforced.Frac.TorusKernel`) reuses the space and the coefficients.

## What stays open

Nothing: the module defines the space and proves that the operators are well defined. That
`V` contains the smooth periodic divergence-free fields is
`Breakdown.Periodic.freqTrSeriesSpec`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Real

noncomputable section

namespace Breakdown.Periodic

abbrev Lattice := Fin 3 → ℤ

abbrev Seq := lp (fun _ : Lattice => Coef) 2

def freq (k : Lattice) : Space := ∑ i, (k i : ℝ) • unitVector i

def latVec (k : Lattice) : Coef := WithLp.toLp 2 (fun i => ((k i : ℤ) : ℂ))

def weight (k : Lattice) : ℝ := 1 + 4 * π ^ 2 * ‖freq k‖ ^ 2

def heatFactor (t : ℝ) (k : Lattice) : ℝ := Real.exp (-(4 * π ^ 2 * ‖freq k‖ ^ 2 * max t 0))

def divPairing (k : Lattice) (c : Coef) : ℂ := ∑ i, (k i : ℂ) * c i

def divFree (k : Lattice) (c : Coef) : Coef :=
  if k = 0 then c else c - (divPairing k c / ((‖freq k‖ ^ 2 : ℝ) : ℂ)) • latVec k

lemma divPairing_add (k : Lattice) (c d : Coef) :
    divPairing k (c + d) = divPairing k c + divPairing k d := by
  simp [divPairing, mul_add, Finset.sum_add_distrib]

private lemma divPairing_sub (k : Lattice) (c d : Coef) :
    divPairing k (c - d) = divPairing k c - divPairing k d := by
  simp [divPairing, mul_sub, Finset.sum_sub_distrib]

lemma divPairing_csmul (k : Lattice) (z : ℂ) (c : Coef) :
    divPairing k (z • c) = z * divPairing k c := by
  simp only [divPairing, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma divPairing_smul (k : Lattice) (r : ℝ) (c : Coef) :
    divPairing k (r • c) = (r : ℂ) * divPairing k c := by
  rw [← divPairing_csmul, Complex.coe_smul]

private lemma divPairing_zero (k : Lattice) : divPairing k 0 = 0 := by
  simp [divPairing]

private lemma divPairing_neg (k : Lattice) (c : Coef) : divPairing (-k) c = -divPairing k c := by
  simp [divPairing, Finset.sum_neg_distrib]

private lemma divPairing_of_conj {c d : Coef} (h : ∀ i, c i = starRingEnd ℂ (d i)) (k : Lattice) :
    divPairing k c = starRingEnd ℂ (divPairing k d) := by
  simp [divPairing, h, map_sum]

def fieldSpace : Submodule ℝ Seq where
  carrier := {a | (∀ k i, (a (-k)) i = starRingEnd ℂ ((a k) i)) ∧ ∀ k, divPairing k (a k) = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun k i => ?_, fun k => ?_⟩
    · simp [ha k i, hb k i]
    · rw [lp.coeFn_add, Pi.add_apply, divPairing_add, ha' k, hb' k, add_zero]
  zero_mem' := ⟨fun k i => by simp, fun k => by simp [divPairing]⟩
  smul_mem' := by
    rintro r a ⟨ha, ha'⟩
    refine ⟨fun k i => ?_, fun k => ?_⟩
    · simp [ha k i, Complex.real_smul]
    · rw [lp.coeFn_smul, Pi.smul_apply, divPairing_smul, ha' k, mul_zero]

lemma mem_fieldSpace {a : Seq} :
    a ∈ fieldSpace ↔ (∀ k i, (a (-k)) i = starRingEnd ℂ ((a k) i)) ∧ ∀ k, divPairing k (a k) = 0 :=
  Iff.rfl

private lemma continuous_eval (k : Lattice) : Continuous fun a : Seq => a k :=
  (continuous_apply k).comp (lp.uniformContinuous_coe (E := fun _ : Lattice => Coef) (p := 2)).continuous

private lemma continuous_divPairing (k : Lattice) : Continuous (divPairing k) := by
  unfold divPairing
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (PiLp.continuous_apply 2 _ i)

theorem isClosed_fieldSpace : IsClosed (fieldSpace : Set Seq) := by
  have h : (fieldSpace : Set Seq) = (⋂ k, ⋂ i, {a : Seq | (a (-k)) i = starRingEnd ℂ ((a k) i)}) ∩
      ⋂ k, {a : Seq | divPairing k (a k) = 0} := by
    ext a
    simp only [SetLike.mem_coe, mem_fieldSpace, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  refine (isClosed_iInter fun k => isClosed_iInter fun i => isClosed_eq ?_ ?_).inter
    (isClosed_iInter fun k => isClosed_eq ((continuous_divPairing k).comp (continuous_eval k)) continuous_const)
  · exact (PiLp.continuous_apply 2 _ i).comp (continuous_eval (-k))
  · exact Complex.continuous_conj.comp ((PiLp.continuous_apply 2 _ i).comp (continuous_eval k))

/-- The function space of the torus: sequences `a` in `ℓ²(ℤ³; ℂ³)` with `a(-k) = conj a(k)` and
`k·a(k) = 0`. It is the closed subspace `fieldSpace`, and an element stands for the real
divergence-free field of period one with the Fourier coefficients `coeff u k = a(k)/√(weight k)`, so
its norm is `(∑ₖ (1 + 4π²|k|²) |û(k)|²)^(1/2)`. The heat operator `heat` and the bilinear term
`kernel` are bounded maps on `V`. -/
abbrev V := fieldSpace

instance : CompleteSpace V := isClosed_fieldSpace.completeSpace_coe

def coeff (u : V) (k : Lattice) : Coef := (Real.sqrt (weight k))⁻¹ • (u : Seq) k

lemma norm_le_of_pointwise {F : Lattice → Type*} [∀ k, NormedAddCommGroup (F k)]
    {f : Seq} {g : lp F 2} {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, ‖f k‖ ≤ C * ‖g k‖) : ‖f‖ ≤ C * ‖g‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  refine lp.norm_le_of_forall_sum_le hp (mul_nonneg hC (norm_nonneg g)) fun s => ?_
  calc ∑ i ∈ s, ‖f i‖ ^ (2 : ENNReal).toReal ≤ ∑ i ∈ s, (C * ‖g i‖) ^ (2 : ENNReal).toReal :=
        Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (h i) hp.le
    _ = C ^ (2 : ENNReal).toReal * ∑ i ∈ s, ‖g i‖ ^ (2 : ENNReal).toReal := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Real.mul_rpow hC (norm_nonneg _)
    _ ≤ C ^ (2 : ENNReal).toReal * ‖g‖ ^ (2 : ENNReal).toReal :=
        mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow hp g s) (Real.rpow_nonneg hC _)
    _ = (C * ‖g‖) ^ (2 : ENNReal).toReal := (Real.mul_rpow hC (norm_nonneg _)).symm

theorem memℓp_mul (m : Lattice → ℝ) {C : ℝ} (hm : ∀ k, |m k| ≤ C) (a : Seq) :
    Memℓp (fun k => m k • a k) 2 := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hm 0)
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  refine memℓp_gen (Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (((lp.memℓp a).summable hp).mul_left (C ^ (2 : ENNReal).toReal)))
  rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hm k) hp.le) (by positivity)

def mulSeq (m : Lattice → ℝ) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ k, |m k| ≤ C) : Seq →L[ℝ] Seq :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟨fun k => m k • a k, memℓp_mul m hm a⟩
      map_add' := fun a b => lp.ext <| funext fun k => by
        show m k • (a + b) k = m k • a k + m k • b k
        rw [lp.coeFn_add, Pi.add_apply, smul_add]
      map_smul' := fun r a => lp.ext <| funext fun k => by
        show m k • (r • a) k = r • (m k • a k)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_comm] } C
    (fun a => norm_le_of_pointwise hC fun k => by
      show ‖m k • a k‖ ≤ C * ‖a k‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _))

private lemma mulSeq_apply (m : Lattice → ℝ) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ k, |m k| ≤ C) (a : Seq)
    (k : Lattice) : mulSeq m hC hm a k = m k • a k := rfl

theorem abs_heatFactor_le (t : ℝ) (k : Lattice) : |heatFactor t k| ≤ 1 := by
  rw [heatFactor, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  have := le_max_right t 0
  positivity

lemma freq_neg (k : Lattice) : freq (-k) = -freq k := by
  simp [freq, Finset.sum_neg_distrib]

lemma weight_neg (k : Lattice) : weight (-k) = weight k := by
  rw [weight, weight, freq_neg, norm_neg]

/-- The heat factor of a lattice frequency is even: `heatFactor t (-k) = heatFactor t k`, since it depends
on `k` through `weight k` only. -/
theorem heatFactor_neg (t : ℝ) (k : Lattice) : heatFactor t (-k) = heatFactor t k := by
  rw [heatFactor, heatFactor, freq_neg, norm_neg]

theorem heat_mem (t : ℝ) (a : V) :
    mulSeq (heatFactor t) zero_le_one (abs_heatFactor_le t) (a : Seq) ∈ fieldSpace := by
  obtain ⟨ha, ha'⟩ := mem_fieldSpace.mp a.2
  refine mem_fieldSpace.mpr ⟨fun k i => ?_, fun k => ?_⟩
  · rw [mulSeq_apply, mulSeq_apply, heatFactor_neg, PiLp.smul_apply, PiLp.smul_apply, ha k i]
    simp [Complex.real_smul]
  · rw [mulSeq_apply, divPairing_smul, ha' k, mul_zero]

/-- The heat operator on `V`, a bounded operator. -/
def heat (t : ℝ) : V →L[ℝ] V :=
  ((mulSeq (heatFactor t) zero_le_one (abs_heatFactor_le t)).comp fieldSpace.subtypeL).codRestrict
    fieldSpace (heat_mem t)

def advCoef (u v : V) (k : Lattice) : Coef :=
  ∑' j, ((2 * π : ℝ) * Complex.I * divPairing j (coeff u (k - j))) • coeff v j

def kernelSeq (τ : ℝ) (u v : V) (k : Lattice) : Coef :=
  if 0 < τ then
    (-(1 / 2) * Real.sqrt (weight k) * heatFactor τ k) • divFree k (advCoef u v k + advCoef v u k)
  else 0

namespace Internal

lemma freq_apply (k : Lattice) (i : Fin 3) : freq k i = k i := by
  simp [freq, unitVector, Pi.single_apply]

lemma norm_freq_sq (k : Lattice) : ‖freq k‖ ^ 2 = ∑ i, ((k i : ℝ)) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [freq_apply, sq_abs]

private lemma latVec_apply (k : Lattice) (i : Fin 3) : latVec k i = (k i : ℂ) := rfl

lemma norm_latVec (k : Lattice) : ‖latVec k‖ = ‖freq k‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [freq_apply, latVec_apply, Complex.norm_intCast]

lemma divPairing_eq_inner (k : Lattice) (c : Coef) : divPairing k c = inner ℂ (latVec k) c := by
  simp [divPairing, latVec_apply, PiLp.inner_apply, mul_comm]

lemma norm_divPairing_le (k : Lattice) (c : Coef) : ‖divPairing k c‖ ≤ ‖freq k‖ * ‖c‖ := by
  rw [divPairing_eq_inner, ← norm_latVec]
  exact norm_inner_le_norm _ _

lemma weight_pos (k : Lattice) : 0 < weight k := by
  unfold weight
  positivity

private lemma two_pi_le_sqrt (k : Lattice) : 2 * π * ‖freq k‖ ≤ Real.sqrt (weight k) := by
  apply Real.le_sqrt_of_sq_le
  have e : (2 * π * ‖freq k‖) ^ 2 = 4 * π ^ 2 * ‖freq k‖ ^ 2 := by ring
  rw [e, weight]
  linarith

private lemma norm_coeff (u : V) (k : Lattice) :
    ‖coeff u k‖ = (Real.sqrt (weight k))⁻¹ * ‖(u : Seq) k‖ := by
  rw [coeff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

lemma norm_coeff_le (u : V) (k : Lattice) : ‖coeff u k‖ ≤ ‖(u : Seq) k‖ := by
  have h1 : 1 ≤ Real.sqrt (weight k) := by
    apply Real.le_sqrt_of_sq_le
    have : 0 ≤ 4 * π ^ 2 * ‖freq k‖ ^ 2 := by positivity
    rw [weight]
    linarith
  rw [norm_coeff]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)

private def advTerm (u v : V) (k j : Lattice) : Coef :=
  ((2 * π : ℝ) * Complex.I * divPairing j (coeff u (k - j))) • coeff v j

private lemma advCoef_eq (u v : V) (k : Lattice) : advCoef u v k = ∑' j, advTerm u v k j := rfl

private lemma norm_advTerm_le (u v : V) (k j : Lattice) :
    ‖advTerm u v k j‖ ≤ ‖(u : Seq) (k - j)‖ * ‖(v : Seq) j‖ := by
  have hs : 0 < Real.sqrt (weight j) := Real.sqrt_pos.mpr (weight_pos j)
  have key : 2 * π * ‖divPairing j (coeff u (k - j))‖ ≤ Real.sqrt (weight j) * ‖(u : Seq) (k - j)‖ :=
    calc 2 * π * ‖divPairing j (coeff u (k - j))‖ ≤ 2 * π * (‖freq j‖ * ‖coeff u (k - j)‖) :=
          mul_le_mul_of_nonneg_left (norm_divPairing_le _ _) (by positivity)
      _ = (2 * π * ‖freq j‖) * ‖coeff u (k - j)‖ := by ring
      _ ≤ Real.sqrt (weight j) * ‖(u : Seq) (k - j)‖ :=
          mul_le_mul (two_pi_le_sqrt j) (norm_coeff_le u _) (norm_nonneg _) hs.le
  rw [advTerm, norm_smul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), norm_coeff]
  calc 2 * π * ‖divPairing j (coeff u (k - j))‖ * ((Real.sqrt (weight j))⁻¹ * ‖(v : Seq) j‖)
      = (2 * π * ‖divPairing j (coeff u (k - j))‖) * (Real.sqrt (weight j))⁻¹ * ‖(v : Seq) j‖ := by
        ring
    _ ≤ (Real.sqrt (weight j) * ‖(u : Seq) (k - j)‖) * (Real.sqrt (weight j))⁻¹ * ‖(v : Seq) j‖ := by
        gcongr
    _ = ‖(u : Seq) (k - j)‖ * ‖(v : Seq) j‖ := by field_simp

private lemma summable_rpow_two (a : Seq) : Summable fun j => ‖a j‖ ^ (2 : ℝ) := by
  have h := (lp.memℓp a).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  rwa [ENNReal.toReal_ofNat 2] at h

private lemma summable_sq_shift (a : Seq) (k : Lattice) : Summable fun j => ‖a (k - j)‖ ^ (2 : ℝ) :=
  (Equiv.subLeft k).summable_iff.mpr (summable_rpow_two a)

private lemma tsum_sq (a : Seq) : ∑' j, ‖a j‖ ^ (2 : ℝ) = ‖a‖ ^ (2 : ℝ) := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) a
  rw [ENNReal.toReal_ofNat 2] at h
  exact h.symm

private lemma lpProd (a b : Seq) (k : Lattice) :
    Summable (fun j => ‖a (k - j)‖ * ‖b j‖) ∧ ∑' j, ‖a (k - j)‖ * ‖b j‖ ≤ ‖a‖ * ‖b‖ := by
  obtain ⟨h1, h2⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (fun j => norm_nonneg (a (k - j))) (fun j => norm_nonneg (b j)) (summable_sq_shift a k)
    (summable_rpow_two b)
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  have e : ∑' j, ‖a (k - j)‖ ^ (2 : ℝ) = ‖a‖ ^ (2 : ℝ) := by
    rw [← tsum_sq a]
    exact (Equiv.subLeft k).tsum_eq (fun i => ‖a i‖ ^ (2 : ℝ))
  rw [e, tsum_sq, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
  norm_num

private lemma summable_norm_advTerm (u v : V) (k : Lattice) : Summable fun j => ‖advTerm u v k j‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_advTerm_le u v k) (lpProd (u : Seq) (v : Seq) k).1

private lemma summable_advTerm (u v : V) (k : Lattice) : Summable (advTerm u v k) :=
  Summable.of_norm (summable_norm_advTerm u v k)

private lemma norm_advCoef_le_mul (u v : V) (k : Lattice) : ‖advCoef u v k‖ ≤ ‖u‖ * ‖v‖ := by
  have hs := lpProd (u : Seq) (v : Seq) k
  calc ‖advCoef u v k‖ ≤ ∑' j, ‖advTerm u v k j‖ := norm_tsum_le_tsum_norm (summable_norm_advTerm u v k)
    _ ≤ ∑' j, ‖(u : Seq) (k - j)‖ * ‖(v : Seq) j‖ :=
        Summable.tsum_le_tsum (norm_advTerm_le u v k) (summable_norm_advTerm u v k) hs.1
    _ ≤ ‖(u : Seq)‖ * ‖(v : Seq)‖ := hs.2
    _ = ‖u‖ * ‖v‖ := rfl

lemma coeff_add (u u' : V) (k : Lattice) : coeff (u + u') k = coeff u k + coeff u' k := by
  simp [coeff, smul_add]

lemma coeff_smul (r : ℝ) (u : V) (k : Lattice) : coeff (r • u) k = r • coeff u k := by
  rw [coeff, coeff, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_comm]

private lemma advCoef_add_left (u u' v : V) (k : Lattice) :
    advCoef (u + u') v k = advCoef u v k + advCoef u' v k := by
  have e : advTerm (u + u') v k = fun j => advTerm u v k j + advTerm u' v k j := funext fun j => by
    simp only [advTerm, coeff_add, divPairing_add, mul_add, add_smul]
  rw [advCoef_eq, advCoef_eq, advCoef_eq, e]
  exact (summable_advTerm u v k).tsum_add (summable_advTerm u' v k)

private lemma advCoef_add_right (u v v' : V) (k : Lattice) :
    advCoef u (v + v') k = advCoef u v k + advCoef u v' k := by
  have e : advTerm u (v + v') k = fun j => advTerm u v k j + advTerm u v' k j := funext fun j => by
    simp only [advTerm, coeff_add, smul_add]
  rw [advCoef_eq, advCoef_eq, advCoef_eq, e]
  exact (summable_advTerm u v k).tsum_add (summable_advTerm u v' k)

private lemma advCoef_smul_left (r : ℝ) (u v : V) (k : Lattice) :
    advCoef (r • u) v k = r • advCoef u v k := by
  have e : advTerm (r • u) v k = fun j => r • advTerm u v k j := funext fun j => by
    simp only [advTerm, coeff_smul, divPairing_smul]
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    ring
  rw [advCoef_eq, advCoef_eq, e]
  exact (summable_advTerm u v k).tsum_const_smul r

private lemma advCoef_smul_right (r : ℝ) (u v : V) (k : Lattice) :
    advCoef u (r • v) k = r • advCoef u v k := by
  have e : advTerm u (r • v) k = fun j => r • advTerm u v k j := funext fun j => by
    simp only [advTerm, coeff_smul]
    exact smul_comm _ _ _
  rw [advCoef_eq, advCoef_eq, e]
  exact (summable_advTerm u v k).tsum_const_smul r

lemma divFree_add (k : Lattice) (c d : Coef) : divFree k (c + d) = divFree k c + divFree k d := by
  unfold divFree
  split_ifs
  · rfl
  · rw [divPairing_add, add_div, add_smul]
    abel

lemma divFree_smul (k : Lattice) (r : ℝ) (c : Coef) : divFree k (r • c) = r • divFree k c := by
  unfold divFree
  split_ifs
  · rfl
  · rw [divPairing_smul, smul_sub, mul_div_assoc, mul_smul, Complex.coe_smul]

private lemma kernelSeq_add_left (τ : ℝ) (u u' v : V) (k : Lattice) :
    kernelSeq τ (u + u') v k = kernelSeq τ u v k + kernelSeq τ u' v k := by
  unfold kernelSeq
  split_ifs
  · rw [advCoef_add_left, advCoef_add_right, add_add_add_comm, divFree_add, smul_add]
  · simp

private lemma kernelSeq_add_right (τ : ℝ) (u v v' : V) (k : Lattice) :
    kernelSeq τ u (v + v') k = kernelSeq τ u v k + kernelSeq τ u v' k := by
  unfold kernelSeq
  split_ifs
  · rw [advCoef_add_left, advCoef_add_right, add_add_add_comm, divFree_add, smul_add]
  · simp

private lemma kernelSeq_smul_left (τ r : ℝ) (u v : V) (k : Lattice) :
    kernelSeq τ (r • u) v k = r • kernelSeq τ u v k := by
  unfold kernelSeq
  split_ifs
  · rw [advCoef_smul_left, advCoef_smul_right, ← smul_add, divFree_smul]
    exact smul_comm _ _ _
  · simp

private lemma kernelSeq_smul_right (τ r : ℝ) (u v : V) (k : Lattice) :
    kernelSeq τ u (r • v) k = r • kernelSeq τ u v k := by
  unfold kernelSeq
  split_ifs
  · rw [advCoef_smul_left, advCoef_smul_right, ← smul_add, divFree_smul]
    exact smul_comm _ _ _
  · simp

private lemma apply_tsum {f : Lattice → Coef} (hf : Summable f) (i : Fin 3) :
    (∑' j, f j) i = ∑' j, f j i :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => ℂ) i).map_tsum hf

lemma coeff_neg (u : V) (m : Lattice) (i : Fin 3) :
    coeff u (-m) i = starRingEnd ℂ (coeff u m i) := by
  obtain ⟨hu, -⟩ := mem_fieldSpace.mp u.2
  simp only [coeff, PiLp.smul_apply, weight_neg, hu m i]
  simp [Complex.real_smul]

private lemma advCoef_neg (u v : V) (k : Lattice) (i : Fin 3) :
    advCoef u v (-k) i = starRingEnd ℂ (advCoef u v k i) := by
  rw [advCoef_eq, advCoef_eq, apply_tsum (summable_advTerm u v (-k)),
    apply_tsum (summable_advTerm u v k), RCLike.conj_tsum,
    ← (Equiv.neg Lattice).tsum_eq (fun j => advTerm u v (-k) j i)]
  congr 1
  funext j
  simp only [Equiv.neg_apply, advTerm, PiLp.smul_apply, smul_eq_mul]
  rw [show -k - -j = -(k - j) by abel, divPairing_neg, divPairing_of_conj (coeff_neg u (k - j)),
    coeff_neg v j i]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma divFree_neg_conj {c d : Coef} (h : ∀ i, c i = starRingEnd ℂ (d i)) (k : Lattice) (i : Fin 3) :
    divFree (-k) c i = starRingEnd ℂ (divFree k d i) := by
  by_cases hk : k = 0
  · subst hk
    simp [divFree, h]
  · have hk' : -k ≠ 0 := neg_ne_zero.mpr hk
    simp only [divFree, hk, hk', ite_false, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, divPairing_neg,
      divPairing_of_conj h, freq_neg, norm_neg, latVec_apply, h i]
    simp [map_sub, map_mul, map_div₀]
    ring

lemma freq_ne_zero {k : Lattice} (hk : k ≠ 0) : ‖freq k‖ ^ 2 ≠ 0 := by
  rw [norm_freq_sq]
  intro h
  apply hk
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((k i : ℝ)))).mp h i
    (Finset.mem_univ _)
  show k i = 0
  simpa using this

private lemma divPairing_latVec (k : Lattice) : divPairing k (latVec k) = ((‖freq k‖ ^ 2 : ℝ) : ℂ) := by
  rw [norm_freq_sq]
  push_cast
  simp [divPairing, latVec_apply, sq]

lemma divPairing_divFree (k : Lattice) (c : Coef) : divPairing k (divFree k c) = 0 := by
  unfold divFree
  split_ifs with hk
  · subst hk
    simp [divPairing]
  · rw [divPairing_sub, divPairing_csmul, divPairing_latVec, div_mul_cancel₀, sub_self]
    exact Complex.ofReal_ne_zero.mpr (freq_ne_zero hk)

lemma norm_divFree_le (k : Lattice) (c : Coef) : ‖divFree k c‖ ≤ 2 * ‖c‖ := by
  unfold divFree
  split_ifs with hk
  · linarith [norm_nonneg c]
  · have hf : 0 < ‖freq k‖ :=
      (norm_nonneg _).lt_of_ne (fun h => freq_ne_zero hk (by rw [← h]; ring))
    calc ‖c - (divPairing k c / ((‖freq k‖ ^ 2 : ℝ) : ℂ)) • latVec k‖
        ≤ ‖c‖ + ‖divPairing k c / ((‖freq k‖ ^ 2 : ℝ) : ℂ)‖ * ‖latVec k‖ :=
          (norm_sub_le _ _).trans (le_of_eq (by rw [norm_smul]))
      _ = ‖c‖ + ‖divPairing k c‖ / ‖freq k‖ ^ 2 * ‖freq k‖ := by
          rw [norm_div, Complex.norm_real, norm_latVec, Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ ‖c‖ + (‖freq k‖ * ‖c‖) / ‖freq k‖ ^ 2 * ‖freq k‖ := by
          gcongr
          exact norm_divPairing_le k c
      _ = 2 * ‖c‖ := by
          field_simp
          ring

private lemma norm_kernelSeq_sq {τ : ℝ} (hτ : 0 < τ) (u v : V) (k : Lattice) :
    ‖kernelSeq τ u v k‖ ^ 2 ≤ 4 * (‖u‖ * ‖v‖) ^ 2 * (weight k * heatFactor τ k ^ 2) := by
  have hX : ‖advCoef u v k + advCoef v u k‖ ≤ 2 * (‖u‖ * ‖v‖) :=
    (norm_add_le _ _).trans (by linarith [norm_advCoef_le_mul u v k, norm_advCoef_le_mul v u k, mul_comm ‖u‖ ‖v‖])
  have hs0 : 0 ≤ Real.sqrt (weight k) * heatFactor τ k :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hb : ‖kernelSeq τ u v k‖ ≤ Real.sqrt (weight k) * heatFactor τ k * (2 * (‖u‖ * ‖v‖)) := by
    rw [kernelSeq, ite_eq_left hτ, norm_smul, Real.norm_eq_abs]
    have e : |-(1 / 2) * Real.sqrt (weight k) * heatFactor τ k| =
        1 / 2 * (Real.sqrt (weight k) * heatFactor τ k) := by
      rw [show -(1 / 2) * Real.sqrt (weight k) * heatFactor τ k =
        -(1 / 2 * (Real.sqrt (weight k) * heatFactor τ k)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (by norm_num) hs0)]
    rw [e]
    calc 1 / 2 * (Real.sqrt (weight k) * heatFactor τ k) * ‖divFree k (advCoef u v k + advCoef v u k)‖
        ≤ 1 / 2 * (Real.sqrt (weight k) * heatFactor τ k) * (2 * (2 * (‖u‖ * ‖v‖))) :=
          mul_le_mul_of_nonneg_left ((norm_divFree_le _ _).trans (by linarith))
            (mul_nonneg (by norm_num) hs0)
      _ = Real.sqrt (weight k) * heatFactor τ k * (2 * (‖u‖ * ‖v‖)) := by ring
  calc ‖kernelSeq τ u v k‖ ^ 2 ≤ (Real.sqrt (weight k) * heatFactor τ k * (2 * (‖u‖ * ‖v‖))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = 4 * (‖u‖ * ‖v‖) ^ 2 * (weight k * heatFactor τ k ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (weight_pos k).le]
        ring

private lemma weight_heat_le_heatFactor {τ : ℝ} (hτ : 0 < τ) (k : Lattice) :
    weight k * heatFactor τ k ^ 2 ≤ (1 + 1 / τ) * heatFactor τ k := by
  have := one_add_mul_exp_neg_sq_le (x := ‖freq k‖ ^ 2) hτ (sq_nonneg _)
  rw [weight, heatFactor, max_eq_left hτ.le]
  exact this

lemma summable_heat {τ : ℝ} (hτ : 0 < τ) : Summable (heatFactor τ) := by
  have c0 : 0 < 4 * π ^ 2 * τ := by positivity
  refine (summable_pi_fin_prod_of_nonneg _ (fun n => (Real.exp_pos _).le) (summable_int_exp_neg_mul_sq c0) 3).congr
    fun k => ?_
  rw [heatFactor, max_eq_left hτ.le, norm_freq_sq, ← Real.exp_sum, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  congr 1
  ring

lemma summable_weight_heat {τ : ℝ} (hτ : 0 < τ) : Summable fun k => weight k * heatFactor τ k ^ 2 :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_pos k).le (sq_nonneg _)) (weight_heat_le_heatFactor hτ)
    ((summable_heat hτ).mul_left _)

private lemma memℓp_of_sq_bound {c : Lattice → Coef} {M : ℝ} {g : Lattice → ℝ} (hg : Summable g)
    (h : ∀ k, ‖c k‖ ^ 2 ≤ M * g k) : Memℓp c 2 := by
  refine memℓp_gen (Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (norm_nonneg _) _)
    (fun k => ?_) (hg.mul_left M))
  rw [ENNReal.toReal_ofNat 2, Real.rpow_two]
  exact h k

private lemma norm_le_of_sq_bound {c : Seq} {M : ℝ} (hM : 0 ≤ M) {g : Lattice → ℝ} (hg0 : ∀ k, 0 ≤ g k)
    (hg : Summable g) (h : ∀ k, ‖c k‖ ^ 2 ≤ M * g k) : ‖c‖ ≤ Real.sqrt (M * ∑' k, g k) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  refine lp.norm_le_of_tsum_le hp (Real.sqrt_nonneg _) ?_
  rw [ENNReal.toReal_ofNat 2, Real.rpow_two, Real.sq_sqrt (mul_nonneg hM (tsum_nonneg hg0)), ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_rpow_two c) (hg.mul_left M)
  rw [Real.rpow_two]
  exact h k

end Internal

open Internal

theorem memℓp_kernelSeq (τ : ℝ) (u v : V) : Memℓp (kernelSeq τ u v) 2 := by
  by_cases hτ : 0 < τ
  · exact memℓp_of_sq_bound (summable_weight_heat hτ) (norm_kernelSeq_sq hτ u v)
  · have e : kernelSeq τ u v = 0 := funext fun k => by simp [kernelSeq, hτ]
    rw [e]
    exact zero_memℓp

theorem kernelSeq_mem (τ : ℝ) (u v : V) :
    (⟨kernelSeq τ u v, memℓp_kernelSeq τ u v⟩ : Seq) ∈ fieldSpace := by
  refine mem_fieldSpace.mpr ⟨fun k i => ?_, fun k => ?_⟩
  · show kernelSeq τ u v (-k) i = starRingEnd ℂ (kernelSeq τ u v k i)
    unfold kernelSeq
    split_ifs
    · have hX : ∀ i, (advCoef u v (-k) + advCoef v u (-k)) i =
          starRingEnd ℂ ((advCoef u v k + advCoef v u k) i) := fun i => by
        rw [PiLp.add_apply, PiLp.add_apply, advCoef_neg, advCoef_neg, map_add]
      rw [PiLp.smul_apply, PiLp.smul_apply, weight_neg, heatFactor_neg, divFree_neg_conj hX k i,
        Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
    · simp
  · show divPairing k (kernelSeq τ u v k) = 0
    unfold kernelSeq
    split_ifs
    · rw [divPairing_smul, divPairing_divFree, mul_zero]
    · exact divPairing_zero k

def kernelV (τ : ℝ) (u v : V) : V := ⟨⟨kernelSeq τ u v, memℓp_kernelSeq τ u v⟩, kernelSeq_mem τ u v⟩

/-- For every `τ` there is `C` with `‖kernelV τ u v‖ ≤ C ‖u‖ ‖v‖`. -/
theorem kernelV_crude (τ : ℝ) : ∃ C : ℝ, ∀ u v : V, ‖kernelV τ u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  by_cases hτ : 0 < τ
  · refine ⟨2 * Real.sqrt (∑' k, weight k * heatFactor τ k ^ 2), fun u v => ?_⟩
    have hle := norm_le_of_sq_bound (c := (kernelV τ u v : Seq)) (M := 4 * (‖u‖ * ‖v‖) ^ 2)
      (by positivity) (fun k => mul_nonneg (weight_pos k).le (sq_nonneg _)) (summable_weight_heat hτ)
      (fun k => norm_kernelSeq_sq hτ u v k)
    calc ‖kernelV τ u v‖ = ‖(kernelV τ u v : Seq)‖ := rfl
      _ ≤ Real.sqrt (4 * (‖u‖ * ‖v‖) ^ 2 * ∑' k, weight k * heatFactor τ k ^ 2) := hle
      _ = 2 * Real.sqrt (∑' k, weight k * heatFactor τ k ^ 2) * ‖u‖ * ‖v‖ := by
        rw [Real.sqrt_mul (by positivity), show (4 : ℝ) * (‖u‖ * ‖v‖) ^ 2 = (2 * (‖u‖ * ‖v‖)) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
        ring
  · refine ⟨0, fun u v => ?_⟩
    have e : kernelV τ u v = 0 := Subtype.ext (lp.ext (funext fun k => by
      show kernelSeq τ u v k = 0
      simp [kernelSeq, hτ]))
    rw [e]
    exact (le_of_eq norm_zero).trans (le_of_eq (by ring))

namespace Internal

private lemma kernelV_ext {x y : V} (h : ∀ k, (x : Seq) k = (y : Seq) k) : x = y :=
  Subtype.ext (lp.ext (funext h))

lemma kernelV_add_left (τ : ℝ) (u u' v : V) : kernelV τ (u + u') v = kernelV τ u v + kernelV τ u' v :=
  kernelV_ext fun k => kernelSeq_add_left τ u u' v k

lemma kernelV_smul_left (τ r : ℝ) (u v : V) : kernelV τ (r • u) v = r • kernelV τ u v :=
  kernelV_ext fun k => kernelSeq_smul_left τ r u v k

lemma kernelV_add_right (τ : ℝ) (u v v' : V) : kernelV τ u (v + v') = kernelV τ u v + kernelV τ u v' :=
  kernelV_ext fun k => kernelSeq_add_right τ u v v' k

lemma kernelV_smul_right (τ r : ℝ) (u v : V) : kernelV τ u (r • v) = r • kernelV τ u v :=
  kernelV_ext fun k => kernelSeq_smul_right τ r u v k

end Internal

/-- The bilinear term of the mild equation on the torus, a bounded bilinear map on `V` for each `τ`.
For `τ > 0`, `coeff (kernel τ u v) k = -½ e^(-4π²|k|²τ) Pₖ (advCoef u v k + advCoef v u k)`, where
`Pₖ = divFree k` is the projection orthogonal to `k`, and for `τ ≤ 0` the map is zero. It is built
from `kernelV τ`, with the bound of `kernelV_crude` as its constant. -/
def kernel (τ : ℝ) : V →L[ℝ] V →L[ℝ] V :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (kernelV τ) (kernelV_add_left τ) (kernelV_smul_left τ) (kernelV_add_right τ)
      (kernelV_smul_right τ))
    (kernelV_crude τ).choose (kernelV_crude τ).choose_spec

end Breakdown.Periodic

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Periodic

section

open MeasureTheory Set Real

/-- For every lattice point `k` and every `x` in `ℝ³`,
`inner ℝ (freq k) x = ∑ i, (k i : ℝ) * x i`. -/
theorem inner_freq (k : Lattice) (x : Space) : inner ℝ (freq k) x = ∑ i, (k i : ℝ) * x i := by
  simp [freq, unitVector, sum_inner, real_inner_smul_left, EuclideanSpace.inner_single_left]

/-- Let `δ > 0` and `w : ℝ → V` with `w a = 0`, and suppose that for all `t₀`, `t` with
`a ≤ t₀ < t ≤ c` and `t ≤ t₀ + δ`, if `w` vanishes on `[a, t₀]` then `w t = 0`. Then `w`
vanishes on `[a, c]`. By induction on `n`, `w t = 0` for every `t` in `[a, c]` with
`t ≤ a + n * δ`. -/
theorem zero_of_blocks {a c δ : ℝ} (hδ : 0 < δ) (w : ℝ → V) (h0 : w a = 0)
    (hstep : ∀ t₀ t : ℝ, a ≤ t₀ → t₀ < t → t ≤ c → t ≤ t₀ + δ →
      (∀ s ∈ Icc a t₀, w s = 0) → w t = 0) :
    ∀ t ∈ Icc a c, w t = 0 := by
  have key : ∀ n : ℕ, ∀ t ∈ Icc a c, t ≤ a + n * δ → w t = 0 := by
    intro n
    induction n with
    | zero =>
      intro t ht htn
      simp only [Nat.cast_zero, zero_mul, add_zero] at htn
      rw [le_antisymm htn ht.1, h0]
    | succ n ih =>
      intro t ht htn
      by_cases hle : t ≤ a + n * δ
      · exact ih t ht hle
      rw [not_le] at hle
      have hn : (0 : ℝ) ≤ n * δ := mul_nonneg (Nat.cast_nonneg n) hδ.le
      refine hstep (a + n * δ) t (by linarith) hle ht.2 (by rw [Nat.cast_succ] at htn; linarith) ?_
      intro s hs
      exact ih s ⟨hs.1, hs.2.trans (hle.le.trans ht.2)⟩ hs.2
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge ((t - a) / δ)
  rw [div_le_iff₀ hδ] at hn
  exact key n t ht (by linarith)

/-- Let `w : ℝ → V` be continuous on `[t₀, t₂]` with `t₀ ≤ t₂`, and suppose that for every
`S ≥ 0` the bound `‖w s‖ ≤ S` for all `s` in `[t₀, t₂]` implies the bound `‖w r‖ ≤ S / 2`
for all `r` in `[t₀, t₂]`. Then `w` vanishes on `[t₀, t₂]`. The hypothesis is applied to the
maximum of `‖w‖` on the interval. -/
theorem zero_on_block {t₀ t₂ : ℝ} (w : ℝ → V) (hcont : ContinuousOn w (Icc t₀ t₂)) (ht : t₀ ≤ t₂)
    (hhalf : ∀ S : ℝ, 0 ≤ S → (∀ s ∈ Icc t₀ t₂, ‖w s‖ ≤ S) → ∀ r ∈ Icc t₀ t₂, ‖w r‖ ≤ S / 2) :
    ∀ r ∈ Icc t₀ t₂, w r = 0 := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (f := fun s => ‖w s‖)
    (nonempty_Icc.2 ht) hcont.norm
  have hb : ∀ s ∈ Icc t₀ t₂, ‖w s‖ ≤ ‖w m‖ := fun s hs => hmax hs
  have hh := hhalf ‖w m‖ (norm_nonneg _) hb m hm
  have h0 : ‖w m‖ ≤ 0 := by linarith
  intro r hr
  exact norm_le_zero_iff.1 ((hb r hr).trans h0)

end

open MeasureTheory Set Real in
open scoped ContDiff in
/-- For all lattice points `a` and `b`, `freq (a + b) = freq a + freq b`. -/
theorem freq_add (a b : Lattice) : freq (a + b) = freq a + freq b := by
  simp [freq, add_smul, Finset.sum_add_distrib]

section

open MeasureTheory Set Real Filter Topology

/-- For every `u` in `V` and every lattice point `k`,
`weight k * ‖coeff u k‖ ^ 2 = ‖(u : Seq) k‖ ^ 2`. The coefficient `coeff u k` is the entry of
the sequence `u` at `k` divided by `√(weight k)`, and `weight k` is positive. -/
theorem weight_mul_sq_coeff (u : V) (k : Lattice) :
    weight k * ‖coeff u k‖ ^ 2 = ‖(u : Seq) k‖ ^ 2 := by
  have hw := Internal.weight_pos k
  rw [coeff, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _),
    inv_pow, sq_sqrt hw.le, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]

/-- If the lattice point `k` is not zero, then `1 ≤ ‖freq k‖`. Some coordinate of `k` is a
nonzero integer, so its square is at least one, and this square is at most `‖freq k‖ ^ 2`. -/
theorem one_le_norm_freq {k : Lattice} (hk : k ≠ 0) : 1 ≤ ‖Periodic.freq k‖ := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h
    exact hk (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  have hz : (1 : ℤ) ≤ k i ^ 2 := by
    rcases lt_trichotomy (k i) 0 with h | h | h
    · nlinarith
    · exact absurd h hi
    · nlinarith
  have h1 : (1 : ℝ) ≤ ((k i : ℤ) : ℝ) ^ 2 := by exact_mod_cast hz
  have h2 : ((k i : ℤ) : ℝ) ^ 2 ≤ ‖Periodic.freq k‖ ^ 2 := by
    rw [Internal.norm_freq_sq]
    exact Finset.single_le_sum (f := fun j => ((k j : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (Periodic.freq k)]

end

section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff

/-- For every `a` in `Seq`, the space `ℓ²(ℤ³; ℂ³)`, `‖a‖ ^ 2 = ∑' k, ‖a k‖ ^ 2`. -/
theorem norm_sq_seq (a : Seq) : ‖a‖ ^ 2 = ∑' k, ‖a k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) a
  simpa [Real.rpow_two] using h

/-- For every lattice point `k`, `1 ≤ weight k`, where
`weight k = 1 + 4 * π ^ 2 * ‖freq k‖ ^ 2`. -/
theorem one_le_weight (k : Lattice) : 1 ≤ weight k := by
  unfold weight
  have : 0 ≤ 4 * π ^ 2 * ‖Periodic.freq k‖ ^ 2 := by positivity
  linarith

end

open MeasureTheory Set Real Filter Topology in
open scoped ENNReal ContDiff in
/-- The vector `freq 0` of the lattice point zero is the zero vector of `ℝ³`. -/
theorem freq_zero : freq 0 = 0 := by simp [freq]

open MeasureTheory Set Real Filter Topology Metric in
open scoped ContDiff in
/-- For every lattice point `m` and every index `i`, the coordinate `i` of the vector `freq m` of
`ℝ³` is the integer `m i`. -/
theorem freq_coord (m : Lattice) (i : Fin 3) : freq m i = (m i : ℝ) := by
  simp [freq, unitVector, Pi.single_apply]

open MeasureTheory Set Real in
/-- For every lattice point `k` and every index `i`, the inner product of `freq k` and the unit
vector `unitVector i` is the integer `k i`. -/
theorem inner_freq_unitVector (k : Lattice) (i : Fin 3) : inner ℝ (freq k) (unitVector i) = k i := by
  rw [inner_freq]
  simp [unitVector]

open MeasureTheory Set Real Filter Topology in
/-- For `α ≥ 1` and every lattice point `k`,
`4 * π ^ 2 * ‖freq k‖ ^ 2 ≤ (2 * π * ‖freq k‖) ^ (2 * α)`. For `k = 0` both sides are zero;
otherwise `1 ≤ 2 * π * ‖freq k‖`, and a real power with such a base increases with the
exponent. -/
theorem sq_le_rpow {α : ℝ} (hα : 1 ≤ α) (k : Periodic.Lattice) :
    4 * π ^ 2 * ‖Periodic.freq k‖ ^ 2 ≤ (2 * π * ‖Periodic.freq k‖) ^ (2 * α) := by
  by_cases hk : k = 0
  · subst hk
    have h0 : Periodic.freq (0 : Periodic.Lattice) = 0 := by simp [Periodic.freq]
    rw [h0, norm_zero, mul_zero, Real.zero_rpow (by linarith)]
    simp
  · have hx : 1 ≤ 2 * π * ‖Periodic.freq k‖ := by
      have := one_le_norm_freq hk
      nlinarith [Real.pi_gt_three]
    have h := Real.rpow_le_rpow_of_exponent_le hx (show (2 : ℝ) ≤ 2 * α by linarith)
    rw [Real.rpow_two] at h
    calc 4 * π ^ 2 * ‖Periodic.freq k‖ ^ 2 = (2 * π * ‖Periodic.freq k‖) ^ 2 := by ring
      _ ≤ _ := h

end Breakdown.Periodic

namespace Breakdown.Periodic

open MeasureTheory Set Real Filter Topology Metric in
open scoped ContDiff in
/-- For a lattice point `j` and an index `i`, `freq (j + Pi.single i 1) = freq j + unitVector i`. -/
theorem freq_add_single (j : Lattice) (i : Fin 3) :
    freq (j + Pi.single i 1) = freq j + unitVector i := by
  ext k
  rw [PiLp.add_apply, Internal.freq_apply, Internal.freq_apply]
  by_cases h : k = i
  · subst h
    simp [unitVector]
  · simp [unitVector, h]

end Breakdown.Periodic
