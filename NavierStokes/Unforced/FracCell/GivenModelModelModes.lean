/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.GivenModelModelFrame
public import PDE.Analysis.Scalar.Discrete
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Fourier.AngularWave

/-!
# Angular modes of the model fields: every mode outside the given harmonics vanishes

## Motivation

The cell calculus expands a field on a circle about the axis in the modes `e^{i n m θ}`, where
`m` is the order of the rotation symmetry. A model field of the cell system is built from the
harmonics `β = 0, ..., J` only. This module proves that its mode of index `n` vanishes when
`n` is none of the `±β`. It serves the analogue with fractional dissipation (question
`unforced`), in the step from the cell system to the data of one cell (the clause on the
modes of the model actuator gradients and of the model pin fields).

## The idea

Call a function of the angle `TrigFree ω` if it is a finite sum `Σ_i c_i e^{i κ_i θ}` with
integers `κ_i ≠ ω` and `-κ_i ≠ ω`. This class is closed under sums, scalar multiples,
conjugation and the real part, and for such `f` the coefficient
`∫_0^{2π} e^{-i ω θ} f(θ) dθ` is zero, because `∫_0^{2π} e^{i k θ} dθ = 0` for `k ≠ 0`. On the
circle `θ ↦ cylPoint r θ z` with `r ≠ 0` the angle of the point is `θ` up to a multiple of
`2π` (and a shift by `π` when `r < 0`), so `e^{i β m cylAngle}` is `(r/|r|)^{β m} e^{i β m θ}`.
Hence the harmonic value of polynomial data is a combination of the `e^{± i β m θ}`, which is
`TrigFree (n m)` when `m > 0` and `n ≠ ±β` for all `β ≤ J`. The frame components of
`tensorOf` are such values times constant signs, and a piecewise field on a mesh is a finite
sum of them. So the mode matrix `modeMat m n` of the piecewise tensor field is zero.

## Main results

* **definition** `Breakdown.FracInternal.GivenModelModelModes.TrigFree`: `f : ℝ → ℂ` is a
  finite sum of `c_i e^{i κ_i θ}` with `κ_i ≠ ω` and `-κ_i ≠ ω`.
* **general lemma** `Breakdown.FracInternal.GivenModelModelModes.tf_integral`: if `f` is
  `TrigFree ω` then `∫_0^{2π} e^{-i ω θ} f(θ) dθ = 0`.
* **general lemma** `Breakdown.FracInternal.GivenModelModelModes.angle_exp`,
  `Breakdown.FracInternal.GivenModelModelModes.azimuth_exp`: for `r ≠ 0`,
  `e^{i cylAngle (cylPoint r θ z)} = (r/|r|) e^{i θ}`, and the same for the power `β m`.
* **all** `Breakdown.FracInternal.GivenModelModelModes.harmonic_tf`,
  `Breakdown.FracInternal.GivenModelModelModes.tensor_tf`,
  `Breakdown.FracInternal.GivenModelModelModes.piecewise_tf`: for `m > 0`, `r ≠ 0` and `n`
  with `β ≠ n`, `-β ≠ n` for all `β ≤ J`, the harmonic value, the frame entries of `tensorOf`
  and those of a piecewise tensor field are `TrigFree (n m)` on the circle of radius `r` at
  height `z`.
* **all** `Breakdown.FracInternal.GivenModelModelModes.modes_zero`: under the same hypotheses,
  for every mesh `M` and polynomial tensor data `Q`,
  `modeMat m n (M.piecewise (fun K => tensorOf m (Q K))) r z = 0`.

There are 24 further declarations: the closure properties of `TrigFree`, coordinates of
`cylPoint`, and the frame at the angle of a point of the circle.

## Relations

The module uses the frame lemmas of `NavierStokes.Unforced.FracCell.GivenModelModelFrame`.
`Breakdown.FracInternal.GivenModelModelModes.modes_zero` is used by
`NavierStokes.Unforced.FracCell.FinalChain` for the clause `linear_modes` of
`Breakdown.CellCert.CellAnalysis.IsCellData`. `NavierStokes.Unforced.FracCell.GivenModelModel`
imports the module.

## What stays open

Nothing: the lemmas hold for all polynomial data as stated. They are stated off the axis,
for `r ≠ 0`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.FracInternal.GivenModelModelModes

open CellCert CellCert.GivenModel CellCert.CellAnalysis SteadyCert Breakdown.FracInternal.GivenModelModelFrame

def TrigFree (ω : ℤ) (f : ℝ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (κ : ι → ℤ), (∀ i, κ i ≠ ω ∧ -κ i ≠ ω) ∧
    ∀ θ, f θ = ∑ i, c i * angularWave (κ i) θ

theorem tf_zero (ω : ℤ) : TrigFree ω 0 :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, fun i => i.elim, fun θ => by simp⟩

theorem tf_add {ω : ℤ} {f g : ℝ → ℂ} (hf : TrigFree ω f) (hg : TrigFree ω g) : TrigFree ω (f + g) := by
  obtain ⟨ι, _, c, κ, hκ, hf⟩ := hf
  obtain ⟨ι', _, c', κ', hκ', hg⟩ := hg
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim c c', Sum.elim κ κ', ?_, fun θ => ?_⟩
  · rintro (i | i)
    · exact hκ i
    · exact hκ' i
  · simp [Fintype.sum_sum_type, hf, hg]

theorem tf_mul {ω : ℤ} {f : ℝ → ℂ} (a : ℂ) (hf : TrigFree ω f) : TrigFree ω (fun θ => a * f θ) := by
  obtain ⟨ι, _, c, κ, hκ, hf⟩ := hf
  exact ⟨ι, inferInstance, fun i => a * c i, κ, hκ, fun θ => by simp [hf, Finset.mul_sum, mul_assoc]⟩

theorem tf_conj {ω : ℤ} {f : ℝ → ℂ} (hf : TrigFree ω f) : TrigFree ω (fun θ => (starRingEnd ℂ) (f θ)) := by
  obtain ⟨ι, _, c, κ, hκ, hf⟩ := hf
  refine ⟨ι, inferInstance, fun i => (starRingEnd ℂ) (c i), fun i => -κ i,
    fun i => ⟨(hκ i).2, by simpa using (hκ i).1⟩, fun θ => ?_⟩
  simp [hf, map_sum, conj_angularWave]

theorem tf_congr {ω : ℤ} {f g : ℝ → ℂ} (hf : TrigFree ω f) (h : ∀ θ, g θ = f θ) : TrigFree ω g := by
  obtain ⟨ι, _, c, κ, hκ, hf⟩ := hf
  exact ⟨ι, inferInstance, c, κ, hκ, fun θ => (h θ).trans (hf θ)⟩

theorem tf_re {ω : ℤ} {f : ℝ → ℂ} (hf : TrigFree ω f) : TrigFree ω (fun θ => (((f θ).re : ℝ) : ℂ)) := by
  refine tf_congr (tf_mul (1 / 2 : ℂ) (tf_add hf (tf_conj hf))) fun θ => ?_
  rw [Complex.re_eq_add_conj]
  simp only [Pi.add_apply]
  ring

theorem tf_sum {ω : ℤ} {α : Type*} (s : Finset α) (g : α → ℝ → ℂ) (h : ∀ K ∈ s, TrigFree ω (g K)) :
    TrigFree ω (fun θ => ∑ K ∈ s, g K θ) := by
  have := Finset.sum_induction g (TrigFree ω) (fun _ _ => tf_add) (tf_zero ω) h
  exact tf_congr this fun θ => by simp [Finset.sum_apply]

theorem tf_wave {ω κ : ℤ} (h1 : κ ≠ ω) (h2 : -κ ≠ ω) (a : ℂ) : TrigFree ω (fun θ => a * angularWave κ θ) :=
  ⟨Unit, inferInstance, fun _ => a, fun _ => κ, fun _ => ⟨h1, h2⟩, fun θ => by simp⟩

theorem tf_integral {ω : ℤ} {f : ℝ → ℂ} (hf : TrigFree ω f) (w : ℝ) (hw : w = (ω : ℝ)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(w * θ : ℝ) * Complex.I) * f θ = 0 := by
  obtain ⟨ι, _, c, κ, hκ, hf⟩ := hf
  have e : ∀ θ : ℝ, Complex.exp (-(w * θ : ℝ) * Complex.I) * f θ = ∑ i, c i * angularWave (κ i - ω) θ := by
    intro θ
    rw [hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold angularWave
    rw [mul_left_comm, ← Complex.exp_add, hw]
    congr 2
    push_cast
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum (f := fun i θ => c i * angularWave (κ i - ω) θ) fun i _ =>
    ((continuous_const.mul (continuous_angularWave _)).intervalIntegrable _ _)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_angularWave_eq_zero _ (sub_ne_zero.2 (hκ i).1), mul_zero]

end Breakdown.FracInternal.GivenModelModelModes

namespace Breakdown.FracInternal.GivenModelModelModes

open CellCert CellCert.GivenModel CellCert.CellAnalysis SteadyCert Breakdown.FracInternal.GivenModelModelFrame

theorem pt_radius (r θ z : ℝ) : cylRadius (cylPoint r θ z) = |r| := by
  unfold cylRadius
  rw [CellCert.CellAnalysis.pt0, CellCert.CellAnalysis.pt1, show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
    have := Real.cos_sq_add_sin_sq θ
    linear_combination r ^ 2 * this]
  exact Real.sqrt_sq_eq_abs r

theorem angle_exp (r θ z : ℝ) (hr : r ≠ 0) :
    Complex.exp ((cylAngle (cylPoint r θ z) : ℂ) * Complex.I) =
      ((r / |r| : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  unfold cylAngle
  set x : ℂ := ((cylPoint r θ z 0 : ℝ) : ℂ) + ((cylPoint r θ z 1 : ℝ) : ℂ) * Complex.I with hxdef
  have hx : x = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [hxdef, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, CellCert.CellAnalysis.pt0, CellCert.CellAnalysis.pt1]
    push_cast
    ring
  have hn : ‖x‖ = |r| := by
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  have key := Complex.norm_mul_exp_arg_mul_I x
  rw [hn] at key
  have ha : ((|r| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.2 hr
  rw [Complex.ofReal_div]
  field_simp
  have hc : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (Complex.I * (θ : ℂ)) := by rw [mul_comm]
  linear_combination key + hx + (r : ℂ) * hc

theorem angle_cos (r θ z : ℝ) (hr : r ≠ 0) :
    Real.cos (cylAngle (cylPoint r θ z)) = r / |r| * Real.cos θ := by
  have h := congrArg Complex.re (angle_exp r θ z hr)
  rw [Complex.exp_ofReal_mul_I_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h
  exact h

theorem angle_sin (r θ z : ℝ) (hr : r ≠ 0) :
    Real.sin (cylAngle (cylPoint r θ z)) = r / |r| * Real.sin θ := by
  have h := congrArg Complex.im (angle_exp r θ z hr)
  rw [Complex.exp_ofReal_mul_I_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h
  exact h

def frameScale (ε : ℝ) (a : Fin 3) : ℝ := if a = 2 then 1 else ε

theorem frame_angle (r θ z : ℝ) (hr : r ≠ 0) (a : Fin 3) :
    frameUnit (cylAngle (cylPoint r θ z)) a = frameScale (r / |r|) a • frameUnit θ a := by
  have hc := angle_cos r θ z hr
  have hs := angle_sin r θ z hr
  fin_cases a <;> ext i <;> fin_cases i <;>
    simp [frameUnit, radialUnit, angularUnit, axialUnit, frameScale, hc, hs]

theorem frameMat_eq (θ : ℝ) (A : Space →L[ℝ] Space) (a b : Fin 3) :
    frameMat θ A a b = inner ℝ (A (frameUnit θ b)) (frameUnit θ a) := by
  fin_cases a <;> fin_cases b <;> rfl

theorem frameMat_cartOp (θ φ : ℝ) (s : Fin 3 → ℝ) (hs : ∀ a, frameUnit φ a = s a • frameUnit θ a)
    (M : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : frameMat θ (cartOpOfFrame φ M) a b = s a * s b * M a b := by
  rw [frameMat_eq, cartOp_apply]
  simp only [hs, sum_inner, real_inner_smul_left, CellCert.CellAnalysis.frame_orth, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq']
  ring

theorem azimuth_exp (m : ℕ) (β : ℕ) (r θ z : ℝ) (hr : r ≠ 0) :
    Complex.exp ((azimuth m (β : ℤ) * cylAngle (cylPoint r θ z) : ℝ) * Complex.I) =
      (((r / |r|) ^ (β * m) : ℝ) : ℂ) * angularWave ((β * m : ℕ) : ℤ) θ := by
  have e1 : ((azimuth m (β : ℤ) * cylAngle (cylPoint r θ z) : ℝ) : ℂ) * Complex.I =
      ((β * m : ℕ) : ℂ) * ((cylAngle (cylPoint r θ z) : ℂ) * Complex.I) := by
    simp only [azimuth]
    push_cast
    ring
  have e2 : angularWave ((β * m : ℕ) : ℤ) θ = Complex.exp ((θ : ℂ) * Complex.I) ^ (β * m) := by
    unfold angularWave
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e1, Complex.exp_nat_mul, angle_exp r θ z hr, mul_pow, e2]
  push_cast
  ring

end Breakdown.FracInternal.GivenModelModelModes

namespace Breakdown.FracInternal.GivenModelModelModes

open CellCert CellCert.GivenModel CellCert.CellAnalysis SteadyCert Breakdown.FracInternal.GivenModelModelFrame

theorem harmonic_tf (m : ℕ) (hm : 0 < m) {d J : ℕ} (P : Fin (J + 1) → CellPoly d) (r z : ℝ) (hr : r ≠ 0) (n : ℤ)
    (hβ : ∀ β : Fin (J + 1), (β : ℤ) ≠ n ∧ -(β : ℤ) ≠ n) :
    TrigFree (n * m) (fun θ => ((harmonicValue m P (cylPoint r θ z) : ℝ) : ℂ)) := by
  refine tf_congr (tf_re (tf_sum Finset.univ (fun (β : Fin (J + 1)) (θ : ℝ) =>
    ((((if (β : ℕ) = 0 then (1 : ℝ) else 2) : ℝ) : ℂ) * evalPoly (P β) |r| |z| *
      (((r / |r|) ^ ((β : ℕ) * m) : ℝ) : ℂ)) * angularWave (((β : ℕ) * m : ℕ) : ℤ) θ)
    fun β _ => tf_wave (natCast_mul_ne_and_neg_ne_mul m hm β n (hβ β).1 (hβ β).2).1 (natCast_mul_ne_and_neg_ne_mul m hm β n (hβ β).1 (hβ β).2).2 _)) fun θ => ?_
  rw [harmonicValue_eq, harmonicAt, pt_radius, CellCert.CellAnalysis.pt_height]
  refine congrArg (fun w : ℂ => ((w.re : ℝ) : ℂ)) (Finset.sum_congr rfl fun β _ => ?_)
  rw [azimuth_exp m (β : ℕ) r θ z hr]
  ring

theorem tensor_tf (m : ℕ) (hm : 0 < m) {d J : ℕ} (P : Fin (J + 1) → Fin 3 → Fin 3 → CellPoly d) (r z : ℝ)
    (hr : r ≠ 0) (n : ℤ) (hβ : ∀ β : Fin (J + 1), (β : ℤ) ≠ n ∧ -(β : ℤ) ≠ n) (a b : Fin 3) :
    TrigFree (n * m) (fun θ => ((frameMat θ (tensorOf m P (cylPoint r θ z)) a b : ℝ) : ℂ)) := by
  refine tf_congr (tf_mul ((frameScale (r / |r|) a * frameScale (r / |r|) b * vectorSign (cylPoint r 0 z) a *
    vectorSign (cylPoint r 0 z) b : ℝ) : ℂ) (harmonic_tf m hm (fun β => P β a b) r z hr n hβ)) fun θ => ?_
  have hs : ∀ c, vectorSign (cylPoint r θ z) c = vectorSign (cylPoint r 0 z) c := fun c => by
    simp [vectorSign, CellCert.CellAnalysis.pt_height]
  unfold tensorOf
  rw [frameMat_cartOp θ _ _ (frame_angle r θ z hr)]
  simp only [hs]
  push_cast
  ring

open Classical in
theorem piecewise_tf (M : CellMesh) (m : ℕ) (hm : 0 < m) {d J : ℕ}
    (Q : Fin M.cellCount → Fin (J + 1) → Fin 3 → Fin 3 → CellPoly d) (r z : ℝ) (hr : r ≠ 0) (n : ℤ)
    (hβ : ∀ β : Fin (J + 1), (β : ℤ) ≠ n ∧ -(β : ℤ) ≠ n) (a b : Fin 3) :
    TrigFree (n * m) (fun θ => ((frameMat θ (M.piecewise (fun K => tensorOf m (Q K)) (cylPoint r θ z)) a b : ℝ) : ℂ)) := by
  refine tf_congr (tf_sum Finset.univ (fun K (θ : ℝ) => if cylPoint r 0 z ∈ M.piece K then
    ((frameMat θ (tensorOf m (Q K) (cylPoint r θ z)) a b : ℝ) : ℂ) else 0) fun K _ => ?_) fun θ => ?_
  · by_cases h : cylPoint r 0 z ∈ M.piece K
    · simp only [h, ite_true]
      exact tensor_tf m hm (Q K) r z hr n hβ a b
    · simp only [h, ite_false]
      exact tf_zero _
  · unfold CellMesh.piecewise
    rw [frameMat_eq, sum_apply, sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    have e := CellCert.GivenModel.piece_iff M K (y := cylPoint r θ z) (y' := cylPoint r 0 z) (by rw [pt_radius, pt_radius])
      (by rw [CellCert.CellAnalysis.pt_height, CellCert.CellAnalysis.pt_height])
    by_cases h : cylPoint r 0 z ∈ M.piece K
    · rw [ite_eq_left h, Set.indicator_of_mem (e.2 h), frameMat_eq]
    · rw [ite_eq_right h, Set.indicator_of_notMem (fun h' => h (e.1 h')), zero_apply, inner_zero_left, Complex.ofReal_zero]

theorem modes_zero (M : CellMesh) (m : ℕ) (hm : 0 < m) {d J : ℕ}
    (Q : Fin M.cellCount → Fin (J + 1) → Fin 3 → Fin 3 → CellPoly d) (r z : ℝ) (hr : r ≠ 0) (n : ℤ)
    (hβ : ∀ β : Fin (J + 1), (β : ℤ) ≠ n ∧ -(β : ℤ) ≠ n) :
    modeMat m n (M.piecewise (fun K => tensorOf m (Q K))) r z = 0 := by
  funext a b
  simp only [modeMat, Pi.zero_apply]
  rw [tf_integral (piecewise_tf M m hm Q r z hr n hβ a b) (azimuth m n) (by simp only [azimuth]; push_cast; ring)]
  simp

end Breakdown.FracInternal.GivenModelModelModes
