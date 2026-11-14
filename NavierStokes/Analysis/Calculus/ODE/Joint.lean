/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Smooth.Families.PathFamily
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Joint parameter and current-time smoothness for linear ODE solutions

The solution of `x' = A (p, s) x + f (p, s)`, `x (a) = x₀ p`, on a fixed interval `[a, b]` is a
function of the pair `(p, t)` of parameter and current time. It is jointly smooth on `U ×ˢ [a, b]`.
The solution on `[a, t]` is pulled back to `[0, 1]` by `affineTime a t s = a + s (t - a)`, which is
`AffineMap.lineMap a t s`. The pulled-back equation has `(p, t)` as a parameter, and its value at
`s = 1` is a bounded linear evaluation of the path-valued solution, so the parametric ODE results of
`ParametricODE` apply. A compact tube argument supplies open coefficient neighborhoods, including
when `t` is an endpoint of `[a, b]`. The resulting `reparamSolution` is smooth near every point of
`U ×ˢ [a, b]` and agrees there with `volterraSolution`, the Volterra extension. These jets feed the
pulse and wave estimates of Section 7.2.

## Main definitions

* `volterraSolution`: the Volterra extension of the solution.
* `affineTime`: the affine pullback of `[0, 1]` to `[a, t]`.
* `reparamSolution`: the value at `s = 1` of the pulled-back solution.

## Main results

* `reparamSolution_contDiffAt`: the reparametrized solution is jointly smooth.
* `reparamSolution_eq_volterraSolution`: it agrees with the Volterra extension.
-/

public section

namespace NavierStokes.JointODE

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

universe u

variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a b : ℝ}

/-- The extension constructed by the Volterra inverse, jointly indexed. -/
@[expose] noncomputable def volterraSolution (hab : a ≤ b) (A : P × ℝ → E →L[ℝ] E)
    (x₀ : P → E) (f : P × ℝ → E) (z : P × ℝ) : E :=
  ParametricODE.solutionExtension hab (CompactSmoothFamily.family (Icc a b) A z.1) (x₀ z.1)
    (CompactSmoothFamily.family (Icc a b) f z.1) z.2

/-- The affine time change from the unit interval to `[a,t]`. -/
noncomputable def affineTime (a t s : ℝ) : ℝ := a + s * (t - a)

/-- `affineTime a t` starts at `a`. -/
@[simp] private theorem affineTime_zero (a t : ℝ) : affineTime a t 0 = a := by
  simp [affineTime]

/-- `affineTime a t` ends at `t`. -/
@[simp] private theorem affineTime_one (a t : ℝ) : affineTime a t 1 = t := by
  simp [affineTime]

/-- For `t ∈ [a, b]` and `s ∈ [0, 1]`, the point `affineTime a t s` lies in `[a, b]`. -/
theorem affineTime_mem {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc (0 : ℝ) 1) :
    affineTime a t s ∈ Icc a b := by
  simpa only [affineTime, smul_eq_mul] using
    (convex_Icc a b).add_smul_sub_mem (left_mem_Icc.2 (ht.1.trans ht.2)) ht hs

/-- The derivative of `affineTime a t` in the unit-interval variable is `t - a`. -/
private theorem hasDerivAt_affineTime (a t s : ℝ) :
    HasDerivAt (affineTime a t) (t - a) s := by cas

/-- `(p,t,s)` is sent to the original coefficient argument `(p,a+s(t-a))`. -/
noncomputable def timeMap (a : ℝ) (w : (P × ℝ) × ℝ) : P × ℝ :=
  (w.1.1, affineTime a w.1.2 w.2)

/-- The time map `((p, t), s) ↦ (p, affineTime a t s)` is smooth. -/
theorem contDiff_timeMap (a : ℝ) : ContDiff ℝ ∞ (timeMap (P := P) a) :=
  contDiff_fst.fst.prodMk
    (contDiff_const.add (contDiff_snd.mul (contDiff_fst.snd.sub contDiff_const)))

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Both the linear coefficient and the source acquire the time-change factor. -/
noncomputable def rescale (a : ℝ) (F : P × ℝ → W) (w : (P × ℝ) × ℝ) : W :=
  (w.1.2 - a) • F (timeMap a w)

/-- Pulling back a function smooth on `U ×ˢ V` along `timeMap a` gives a function smooth on any
product set that `timeMap a` maps into `U ×ˢ V`. -/
theorem rescale_contDiffOn {U : Set P} {V : Set ℝ}
    {Q : Set (P × ℝ)} {S : Set ℝ} (F : P × ℝ → W)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ V))
    (hmap : MapsTo (timeMap a) (Q ×ˢ S) (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (rescale a F) (Q ×ˢ S) :=
  (contDiff_fst.snd.sub contDiff_const).contDiffOn.smul
    (hF.comp (contDiff_timeMap a).contDiffOn hmap)

omit [NormedSpace ℝ P] in
/-- For `(p, t) ∈ U ×ˢ [a, b]`, the pulled-back slice `s ↦ F (p, affineTime a t s)` is continuous on
`[0, 1]`. -/
private theorem rescale_slice_continuousOn {U : Set P} (F : P × ℝ → W)
    (hF : ContinuousOn F (U ×ˢ Icc a b)) {z : P × ℝ} (hz : z ∈ U ×ˢ Icc a b) :
    ContinuousOn (fun s ↦ rescale a F (z, s)) (Icc (0 : ℝ) 1) := by
  have ht : Continuous (affineTime a z.2) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hc : ContinuousOn (fun s : ℝ ↦ F (z.1, affineTime a z.2 s)) (Icc (0 : ℝ) 1) :=
    hF.comp (continuousOn_const.prodMk ht.continuousOn)
      (fun s hs ↦ ⟨hz.1, affineTime_mem hz.2 hs⟩)
  exact (continuousOn_const (c := z.2 - a)).smul hc

/-- A new solution on the fixed unit interval, evaluated at its fixed right endpoint. -/
noncomputable def reparamSolution (a : ℝ) (A : P × ℝ → E →L[ℝ] E)
    (x₀ : P → E) (f : P × ℝ → E) (z : P × ℝ) : E :=
  SmoothPathFamily.odeFamily (a := 0) (b := 1) zero_le_one
    (rescale a A) (fun q ↦ x₀ q.1) (rescale a f) z ⟨1, zero_le_one, le_rfl⟩

/-- This representative is smooth on an open neighborhood of every
point of the original closed parameter/time domain. -/
theorem reparamSolution_contDiffAt (U : Set P) (V : Set ℝ)
    (hU : IsOpen U) (hV : IsOpen V) (hI : Icc a b ⊆ V)
    (A : P × ℝ → E →L[ℝ] E) (x₀ : P → E) (f : P × ℝ → E)
    (hA : ContDiffOn ℝ ∞ A (U ×ˢ V)) (hx₀ : ContDiffOn ℝ ∞ x₀ U)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) {z : P × ℝ} (hz : z ∈ U ×ˢ Icc a b) :
    ContDiffAt ℝ ∞ (reparamSolution a A x₀ f) z := by
  let Ω : Set ((P × ℝ) × ℝ) := (timeMap a) ⁻¹' (U ×ˢ V)
  have hΩ : IsOpen Ω := (hU.prod hV).preimage (contDiff_timeMap a).continuous
  have hsubset : ({z} : Set (P × ℝ)) ×ˢ Icc (0 : ℝ) 1 ⊆ Ω := by
    rintro ⟨q, s⟩ ⟨rfl, hs⟩
    exact ⟨hz.1, hI (affineTime_mem hz.2 hs)⟩
  obtain ⟨Q, S, hQ, hS, hzQ, hIS, hQS⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hΩ hsubset
  have hzQ' : z ∈ Q := hzQ (mem_singleton z)
  have hmap : MapsTo (timeMap a) (Q ×ˢ S) (U ×ˢ V) := hQS
  have hinit : ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ x₀ q.1) Q :=
    hx₀.comp contDiffOn_fst fun q hq ↦ (hmap (show (q, (0 : ℝ)) ∈ Q ×ˢ S from
      ⟨hq, hIS ⟨le_rfl, zero_le_one⟩⟩)).1
  have hpath := SmoothPathFamily.contDiffOn_odeFamily_of_joint
    (a := 0) (b := 1) zero_le_one Q S hQ hS hIS
    (rescale a A) (fun q ↦ x₀ q.1) (rescale a f)
    (rescale_contDiffOn A hA hmap) hinit (rescale_contDiffOn f hf hmap)
  have hev := (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (ContinuousMap.evalCLM ℝ (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1))).comp_contDiffOn hpath
  exact (hev z hzQ').contDiffAt (hQ.mem_nhds hzQ')

omit [NormedSpace ℝ P] in
/-- The extension solves the original ODE at every point of the closed interval. -/
private theorem volterraSolution_hasDerivAt (hab : a ≤ b) {U : Set P}
    (A : P × ℝ → E →L[ℝ] E) (x₀ : P → E) (f : P × ℝ → E)
    (hA : ContinuousOn A (U ×ˢ Icc a b)) (hf : ContinuousOn f (U ×ˢ Icc a b))
    {p : P} (hp : p ∈ U) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (fun s ↦ volterraSolution hab A x₀ f (p, s))
      (A (p, t) (volterraSolution hab A x₀ f (p, t)) + f (p, t)) t := by
  have hAc := CompactSmoothFamily.slice_continuous hA hp
  have hfc := CompactSmoothFamily.slice_continuous hf hp
  have hd := ParametricODE.solutionExtension_hasDerivAt hab
    (CompactSmoothFamily.family (Icc a b) A p) (x₀ p) (CompactSmoothFamily.family (Icc a b) f p)
    ⟨t, ht⟩
  unfold volterraSolution
  simpa only [CompactSmoothFamily.family_apply (Icc a b) A p hAc,
    CompactSmoothFamily.family_apply (Icc a b) f p hfc] using hd

omit [NormedSpace ℝ P] in
/-- Uniqueness identifies the fixed-unit-interval construction with the
Volterra solution at every parameter and every time in the closed interval. -/
theorem reparamSolution_eq_volterraSolution (hab : a ≤ b) {U : Set P}
    (A : P × ℝ → E →L[ℝ] E) (x₀ : P → E) (f : P × ℝ → E)
    (hA : ContinuousOn A (U ×ˢ Icc a b)) (hf : ContinuousOn f (U ×ˢ Icc a b))
    {z : P × ℝ} (hz : z ∈ U ×ˢ Icc a b) :
    reparamSolution a A x₀ f z = volterraSolution hab A x₀ f z := by
  let B : ℝ → E →L[ℝ] E := fun s ↦ rescale a A (z, s)
  let g : ℝ → E := fun s ↦ rescale a f (z, s)
  let y : ℝ → E := ParametricODE.solutionExtension (a := 0) (b := 1) zero_le_one
    (CompactSmoothFamily.family (Icc (0 : ℝ) 1) (rescale a A) z) (x₀ z.1)
    (CompactSmoothFamily.family (Icc (0 : ℝ) 1) (rescale a f) z)
  let w : ℝ → E := fun s ↦ volterraSolution hab A x₀ f (z.1, affineTime a z.2 s)
  have hB : ContinuousOn B (Icc (0 : ℝ) 1) := rescale_slice_continuousOn A hA hz
  have hg : ContinuousOn g (Icc (0 : ℝ) 1) := rescale_slice_continuousOn f hf hz
  have hBc : Continuous (fun s : Icc (0 : ℝ) 1 ↦ rescale a A (z, s)) := hB.domRestrict
  have hgc : Continuous (fun s : Icc (0 : ℝ) 1 ↦ rescale a f (z, s)) := hg.domRestrict
  have hy : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt y (B s (y s) + g s) s := by
    intro s hs
    have hd := ParametricODE.solutionExtension_hasDerivAt (a := 0) (b := 1) zero_le_one
      (CompactSmoothFamily.family (Icc (0 : ℝ) 1) (rescale a A) z) (x₀ z.1)
      (CompactSmoothFamily.family (Icc (0 : ℝ) 1) (rescale a f) z) ⟨s, hs⟩
    simpa only [CompactSmoothFamily.family_apply (Icc (0 : ℝ) 1) (rescale a A) z hBc,
      CompactSmoothFamily.family_apply (Icc (0 : ℝ) 1) (rescale a f) z hgc] using hd
  have hw : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt w (B s (w s) + g s) s := by
    intro s hs
    have hd := (volterraSolution_hasDerivAt hab A x₀ f hA hf hz.1
      (affineTime_mem hz.2 hs)).scomp s (hasDerivAt_affineTime a z.2 s)
    simpa only [w, B, g, rescale, timeMap, Function.comp_def,
      _root_.smul_apply, smul_add] using hd
  have hinit : y 0 = w 0 := by
    simp only [y, w, volterraSolution, ParametricODE.solutionExtension, affineTime_zero,
      intervalIntegral.integral_same, add_zero]
  have heq := TangentODE.linear_solution_unique zero_le_one B g hB hy hw hinit
  have h1 := heq (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  have hy1 : y 1 = reparamSolution a A x₀ f z :=
    ParametricODE.solutionExtension_coe zero_le_one _ _ _ ⟨1, zero_le_one, le_rfl⟩
  rw [hy1] at h1
  simpa only [w, affineTime_one, Prod.mk.eta] using h1

end

end NavierStokes.JointODE
