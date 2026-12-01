/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/ReferencePropagator.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Affine.LinearFlow
public import Euler.Torus.Amplification.ReferenceRiccati
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The normalized transverse model and its forward propagator

Relative to the reference solution, the reference system is triangular: for `h = V/v_g` and
`l = (U - YV)/(s v_g)` it reads `h' = s l`, `l' = -2 s (1 + e) l`.
`TorusEuler.ReferencePropagator.triangular_propagator_abs_add_le` shows that
`|h(b)| + |l(b)| ≤ |h(a)| + |l(a)|` for `a ≤ b` along every solution, when `s ≥ 0` and `e ≥ 0` are
continuous. `TorusEuler.ReferencePropagator.hasDerivWithinAt_normalized` derives the triangular
system from the Riccati equation for `Y`, and `Euler.Torus.Amplification.ReferenceComparison` turns
the inequality into the bound `2` for the propagator in the maximum norm.

## Motivation

Why does the comparison of a wave with the reference solution lose only powers of the length of
the window, and no exponential? Because, relative to the reference solution, the reference
system (2.6) of the paper is triangular, and its propagator is bounded uniformly in time and in
`ε`. This module carries the passage after Lemma 2.4 (Section 2.2): the triangular system (2.8)
for `h = V/v_g` and `l = (U - Y V)/(s v_g)`, and the inequality
`|h(τ₂)| + |l(τ₂)| ≤ |h(τ₁)| + |l(τ₁)|` for `τ₁ ≤ τ₂`. Lemma 2.5 uses this bound in place of a
Gronwall estimate.

## The idea

Let `Y` solve the Riccati equation (2.7), let `v_g = exp(∫ Y)`, and let `(U, V)` solve the
reference system. Dividing by `v_g` removes the growth: `h' = (U - Y V)/v_g = s l`. For `l`, the
Riccati equation and `s'/s = -ετxs²` give `l' = -2 s (1 + e) l`, where `e` is the function of
Lemma 2.4, for which `Y = s (1 + e) - ετxs²/2`. The second equation is scalar, so
`l(t) = B(a, t) l(a)` with `B = exp(-∫ₐᵗ 2 s (1 + e))`, a number in `(0, 1]`. The first is then
integrated: `h(t) = h(a) + A(a, t) l(a)` with `A = ∫ₐᵗ s B`. Since `e ≥ 0`,
`s B ≤ s (1 + e) B = -B'/2`, hence `0 ≤ A ≤ (1 - B)/2`. So
`|h(t)| + |l(t)| ≤ |h(a)| + (A + B) |l(a)| ≤ |h(a)| + |l(a)|`.

## Main results

* **definition** `TorusEuler.ReferencePropagator.normalizedH` and
  `TorusEuler.ReferencePropagator.normalizedL`: the variables `h = V/v_g` and
  `l = (U - Y V)/(s v_g)`.
* **lemma** `TorusEuler.ReferencePropagator.hasDerivWithinAt_normalized`: if `Y` solves the
  Riccati equation (2.7) on `[0, T]` and `(U, V)` satisfies the reference system (2.6) at a time
  `t` of `[0, T]`, then `h' = s l` and `l' = -2 s (1 + e) l` at `t`, which is (2.8).
* **definition** `TorusEuler.ReferencePropagator.decay` and
  `TorusEuler.ReferencePropagator.transfer`: the entries `B(a, t)` and `A(a, t)` of the
  propagator of the triangular system.
* **lemma** `TorusEuler.ReferencePropagator.triangular_propagator_formula`: for continuous
  functions `s` and `e` on `[a, b]`, every solution of the triangular system satisfies
  `h(t) = h(a) + A(a, t) l(a)` and `l(t) = B(a, t) l(a)`.
* **lemma** `TorusEuler.ReferencePropagator.triangular_coefficient_bounds`: if moreover `s ≥ 0`
  and `e ≥ 0`, then `0 < B(a, b) ≤ 1` and `0 ≤ A(a, b) ≤ (1 - B(a, b))/2`.
* **lemma** `TorusEuler.ReferencePropagator.triangular_propagator_abs_add_le`: under the same
  hypotheses, `|h(b)| + |l(b)| ≤ |h(a)| + |l(a)|` for every solution, `a ≤ b`.
* **lemma** `TorusEuler.ReferencePropagator.hasDerivWithinAt_referenceV`: for `Y` continuous on
  `[0, T]`, `v_g' = Y v_g` on `[0, T]`.
* **lemma** `TorusEuler.ReferencePropagator.hasDerivWithinAt_primitive`: for `f` continuous on
  `[a, b]` and `c`, `t` in `[a, b]`, the primitive `u ↦ ∫_c^u f` has the derivative `f t` at `t`
  within `[a, b]`.

## Relations

The functions `s`, the coefficients of the reference system, the form of `Y` and `v_g` are in
`Euler.Torus.Amplification.ReferenceRiccati` (`TorusEuler.ReferenceRiccati.s`,
`TorusEuler.ReferenceRiccati.damping`, `TorusEuler.ReferenceRiccati.driving`,
`TorusEuler.ReferenceRiccati.deviation`, `TorusEuler.ReferenceRiccati.referenceV`). The solution
formula uses uniqueness for linear equations, `TorusEuler.linearODE_unique_of_mem`
(`Euler.Torus.Affine.LinearFlow`).

`Euler.Torus.Amplification.ReferenceComparison` turns
`TorusEuler.ReferencePropagator.triangular_propagator_abs_add_le` into the bound `2` for the
propagator in the maximum norm and uses `TorusEuler.ReferencePropagator.hasDerivWithinAt_normalized`
for the reference solution. `Euler.Torus.Amplification.GrowingAmplitudeNorm` and
`Euler.Torus.Amplification.GrowingAmplitudePropagator` work in the variables
`TorusEuler.ReferencePropagator.normalizedH` and `TorusEuler.ReferencePropagator.normalizedL`.

## What stays open

The statements are about the reference system without error; the system with the error matrix of
Lemma 2.3 is treated in `Euler.Torus.Amplification.ReferenceComparison`. In the statements about the
propagator the functions `s` and `e` are arbitrary continuous nonnegative functions. That `e ≥ 0`
for the Riccati solution is `TorusEuler.ReferenceRiccati.riccati_deviation_bounds`. The bound is
forward in time only.
-/

@[expose] public section

open Set MeasureTheory

namespace TorusEuler.ReferencePropagator

open ReferenceRiccati

noncomputable section

/-- The primitive of a continuous function from any base point: if `f` is continuous on `[a, b]`
and `c` and `t` lie in `[a, b]`, then `u ↦ ∫_c^u f` has the derivative `f t` at `t` within
`[a, b]`, also at the two endpoints. The reference amplitude, the entries of the propagator and
the Grönwall inequality of `Euler.Torus.Amplification.ReferenceComparison` are differentiated
with it. It is the fundamental theorem of calculus of Mathlib, one-sided at the endpoints. -/
theorem hasDerivWithinAt_primitive {f : ℝ → ℝ} {a b c t : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u => ∫ r in c..u, f r) (f t) (Icc a b) t := by
  let _ : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hf.mono (uIcc_subset_Icc hc ht)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

/-- For `Y` continuous on `[0, T]`, the reference amplitude `v_g = exp (∫₀ᵗ Y)` satisfies
`v_g' = Y v_g` at every time of `[0, T]`, with the derivative taken within `[0, T]`. This is the
equation `V' = U` for the reference solution `(U, V) = (Y v_g, v_g)`, and it enters every change
to the variables `(h, l)`. The proof is the fundamental theorem of calculus and the chain
rule. -/
theorem hasDerivWithinAt_referenceV {Y : ℝ → ℝ} {T t : ℝ}
    (hY : ContinuousOn Y (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (referenceV Y) (Y t * referenceV Y t) (Icc 0 T) t := by
  unfold referenceV
  exact (hasDerivWithinAt_primitive hY (left_mem_Icc.2 (ht.1.trans ht.2)) ht).exp.congr_deriv
    (mul_comm _ _)

/-- The first normalized component $V/v_g$. It is the variable `h` of (2.8), and it is constant
equal to one on the reference solution. -/
def normalizedH (Y V : ℝ → ℝ) (t : ℝ) : ℝ := V t / referenceV Y t

/-- The second normalized component $(U-YV)/(s v_g)$. It is the variable `l` of (2.8), and it
vanishes on the reference solution, for which `U = Y V`. -/
def normalizedL (ε : ℝ) (Y U V : ℝ → ℝ) (t : ℝ) : ℝ :=
  (U t - Y t * V t) / (s ε t * referenceV Y t)

/-- The exact triangular system for an unperturbed transverse path, with one-sided
derivatives included at the endpoints. Precisely: let `Y` solve the Riccati equation (2.7) on
`[0, T]`, and at a time `t` of `[0, T]` let `U' = s² ((1 - ε x) V - 2 ε τ x U)` and `V' = U`,
which is the reference system (2.6). Then `h' = s l` and `l' = -2 s (1 + e) l` at `t`, where
`e` is `deviation ε Y`. This is (2.8); the bound for the reference propagator is proved for
this system. The proof differentiates the two quotients and uses the Riccati equation and the
derivative of `s`. -/
theorem hasDerivWithinAt_normalized {ε T t : ℝ} {Y U V : ℝ → ℝ}
    (hY : ∀ r ∈ Icc 0 T, HasDerivWithinAt Y (rhs ε r (Y r)) (Icc 0 T) r)
    (ht : t ∈ Icc 0 T)
    (hU : HasDerivWithinAt U (-damping ε t * U t + driving ε t * V t) (Icc 0 T) t)
    (hV : HasDerivWithinAt V (U t) (Icc 0 T) t) :
    HasDerivWithinAt (normalizedH Y V) (s ε t * normalizedL ε Y U V t) (Icc 0 T) t ∧
    HasDerivWithinAt (normalizedL ε Y U V)
      (-(2 * s ε t * (1 + deviation ε Y t)) * normalizedL ε Y U V t) (Icc 0 T) t := by
  have hg := hasDerivWithinAt_referenceV (HasDerivWithinAt.continuousOn hY) ht
  have hg₀ := (referenceV_pos Y t).ne'
  have hs := (hasDerivAt_s ε t).hasDerivWithinAt (s := Icc 0 T)
  have hs₀ := (s_pos ε t).ne'
  have hproduct := hs.mul hg
  have hdiff := hU.sub ((hY t ht).mul hV)
  constructor
  · refine (hV.div hg hg₀).congr_deriv ?_
    unfold normalizedL
    field_simp
  · refine (hdiff.div hproduct (mul_ne_zero hs₀ hg₀)).congr_deriv ?_
    unfold rhs normalizedL deviation
    simp only [Pi.mul_apply, Pi.sub_apply]
    field_simp
    ring

/-- The diagonal coefficient of the forward propagator for the triangular system:
`B(a, t) = exp (-∫ₐᵗ 2 s (1 + e))`, for which `l(t) = B(a, t) l(a)`. Here `scale` is `s` and
`deviation` is `e`. -/
def decay (scale deviation : ℝ → ℝ) (a t : ℝ) : ℝ :=
  Real.exp (-(∫ r in a..t, 2 * scale r * (1 + deviation r)))

/-- The off-diagonal coefficient of the forward propagator for the triangular system:
`A(a, t) = ∫ₐᵗ s(r) B(a, r) dr`, for which `h(t) = h(a) + A(a, t) l(a)`. -/
def transfer (scale deviation : ℝ → ℝ) (a t : ℝ) : ℝ :=
  ∫ r in a..t, scale r * decay scale deviation a r

/-- The diagonal coefficient equals one when the two times agree. -/
@[simp] theorem decay_self (scale deviation : ℝ → ℝ) (a : ℝ) :
    decay scale deviation a a = 1 := by simp [decay]

/-- The off-diagonal coefficient vanishes when the two times agree. -/
@[simp] theorem transfer_self (scale deviation : ℝ → ℝ) (a : ℝ) :
    transfer scale deviation a a = 0 := by simp [transfer]

/-- The diagonal coefficient is positive. -/
theorem decay_pos (scale deviation : ℝ → ℝ) (a t : ℝ) :
    0 < decay scale deviation a t := Real.exp_pos _

private theorem hasDerivWithinAt_decay {scale e : ℝ → ℝ} {a b t : ℝ}
    (hs : ContinuousOn scale (Icc a b)) (he : ContinuousOn e (Icc a b)) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (decay scale e a)
      (-(2 * scale t * (1 + e t)) * decay scale e a t) (Icc a b) t := by
  have h : ContinuousOn (fun r => 2 * scale r * (1 + e r)) (Icc a b) :=
    (continuousOn_const.mul hs).mul (continuousOn_const.add he)
  unfold decay
  exact (hasDerivWithinAt_primitive h (left_mem_Icc.2 (ht.1.trans ht.2)) ht).neg.exp.congr_deriv
    (mul_comm _ _)

private theorem hasDerivWithinAt_transfer {scale e : ℝ → ℝ} {a b t : ℝ}
    (hs : ContinuousOn scale (Icc a b)) (he : ContinuousOn e (Icc a b)) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (transfer scale e a) (scale t * decay scale e a t) (Icc a b) t :=
  hasDerivWithinAt_primitive
    (hs.mul (HasDerivWithinAt.continuousOn (fun _ hr => hasDerivWithinAt_decay hs he hr)))
    (left_mem_Icc.2 (ht.1.trans ht.2)) ht

/-- The forward triangular propagator maps $(h(a),l(a))$ to
$(h(a)+A(a,t)l(a), B(a,t)l(a))$. Precisely: if `scale` and `e` are continuous on `[a, b]` and
`h`, `l` satisfy `h' = scale * l` and `l' = -2 * scale * (1 + e) * l` on `[a, b]`, then
`h t = h a + transfer scale e a t * l a` and `l t = decay scale e a t * l a` for `t` in
`[a, b]`. The explicit propagator is what makes the bound for (2.8) elementary. The proof
identifies `l` and then `h` with the stated expressions by uniqueness for linear equations. -/
theorem triangular_propagator_formula {scale e h l : ℝ → ℝ} {a b : ℝ}
    (hs : ContinuousOn scale (Icc a b)) (he : ContinuousOn e (Icc a b))
    (hh : ∀ t ∈ Icc a b, HasDerivWithinAt h (scale t * l t) (Icc a b) t)
    (hl : ∀ t ∈ Icc a b, HasDerivWithinAt l (-(2 * scale t * (1 + e t)) * l t) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    h t = h a + transfer scale e a t * l a ∧ l t = decay scale e a t * l a := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 (ht.1.trans ht.2)
  let C (r : ℝ) : ℝ →L[ℝ] ℝ := (-(2 * scale r * (1 + e r))) • ContinuousLinearMap.id ℝ ℝ
  have hC : ContinuousOn C (Icc a b) :=
    ((continuousOn_const.mul hs).mul (continuousOn_const.add he)).neg.smul continuousOn_const
  have hl_eq : EqOn l (fun r => decay scale e a r * l a) (Icc a b) := by
    apply linearODE_unique_of_mem (A := C) ordConnected_Icc ha hC
    · simpa [C] using hl
    · intro r hr
      simpa only [C, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        mul_assoc] using (hasDerivWithinAt_decay hs he hr).mul_const (l a)
    · simp
  have hdiff : EqOn (fun r => h r - (h a + transfer scale e a r * l a))
      (fun _ => 0) (Icc a b) := by
    apply linearODE_unique_of_mem (A := fun _ => 0) ordConnected_Icc ha continuousOn_const
    · intro r hr
      exact ((hh r hr).sub (((hasDerivWithinAt_transfer hs he hr).mul_const (l a)).const_add
        (h a))).congr_deriv (by simp [hl_eq hr, mul_assoc])
    · exact fun r _ => by simpa using hasDerivWithinAt_const r (Icc a b) (0 : ℝ)
    · simp
  exact ⟨sub_eq_zero.mp (hdiff ht), hl_eq ht⟩

/-- The off-diagonal transfer is nonnegative and consumes at most half the loss
of the decaying coefficient: if `a ≤ b` and `scale ≥ 0`, `e ≥ 0` are continuous on `[a, b]`, then
`0 < B ≤ 1` and `0 ≤ A ≤ (1 - B)/2` for `B = decay scale e a b` and `A = transfer scale e a b`.
This is the inequality `∫ s |l| ≤ (|l(τ₁)| - |l(τ₂)|)/2` of the paper, written for the
propagator. The proof shows that `2 A + B` does not increase in the final time, because its
derivative is `-2 scale * e * B ≤ 0`. -/
theorem triangular_coefficient_bounds {scale e : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hs : ContinuousOn scale (Icc a b)) (he : ContinuousOn e (Icc a b))
    (hs₀ : ∀ t ∈ Icc a b, 0 ≤ scale t) (he₀ : ∀ t ∈ Icc a b, 0 ≤ e t) :
    (0 < decay scale e a b ∧ decay scale e a b ≤ 1) ∧
      (0 ≤ transfer scale e a b ∧ transfer scale e a b ≤ (1 - decay scale e a b) / 2) := by
  have hdecay : decay scale e a b ≤ 1 := by
    rw [decay, ← Real.exp_zero, Real.exp_le_exp]
    exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hab (fun r hr => by
      have := hs₀ r hr
      have := he₀ r hr
      positivity))
  have htransfer : 0 ≤ transfer scale e a b :=
    intervalIntegral.integral_nonneg hab (fun r hr =>
      mul_nonneg (hs₀ r hr) (decay_pos scale e a r).le)
  let F (r : ℝ) := 2 * transfer scale e a r + decay scale e a r
  have hF (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt F (-(2 * scale r * e r * decay scale e a r)) (Icc a b) r := by
    refine (((hasDerivWithinAt_transfer hs he hr).const_mul 2).add
      (hasDerivWithinAt_decay hs he hr)).congr_deriv ?_
    ring
  have hanti : AntitoneOn F (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (HasDerivWithinAt.continuousOn hF)
      (fun r hr => (hF r (interior_subset hr)).mono interior_subset) ?_
    intro r hr
    have := hs₀ r (interior_subset hr)
    have := he₀ r (interior_subset hr)
    have := (decay_pos scale e a r).le
    exact neg_nonpos.mpr (by positivity)
  have hlimit := hanti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  simp [F] at hlimit
  exact ⟨⟨decay_pos scale e a b, hdecay⟩, htransfer, by linarith⟩

/-- The triangular flow contracts the sum norm on the two normalized coordinates: if `a ≤ b`,
`scale ≥ 0` and `e ≥ 0` are continuous on `[a, b]`, and `h' = scale * l`,
`l' = -2 * scale * (1 + e) * l` on `[a, b]`, then `|h b| + |l b| ≤ |h a| + |l a|`. This is the
estimate after (2.8) in the paper; it gives the bound `2` for the reference propagator in the
maximum norm, uniformly in the two times and in `ε`, which replaces Gronwall's inequality in
Lemma 2.5. The proof inserts the solution formula and uses `A + B ≤ 1`. -/
theorem triangular_propagator_abs_add_le {scale e h l : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hs : ContinuousOn scale (Icc a b)) (he : ContinuousOn e (Icc a b))
    (hs₀ : ∀ t ∈ Icc a b, 0 ≤ scale t) (he₀ : ∀ t ∈ Icc a b, 0 ≤ e t)
    (hh : ∀ t ∈ Icc a b, HasDerivWithinAt h (scale t * l t) (Icc a b) t)
    (hl : ∀ t ∈ Icc a b, HasDerivWithinAt l (-(2 * scale t * (1 + e t)) * l t) (Icc a b) t) :
    |h b| + |l b| ≤ |h a| + |l a| := by
  obtain ⟨hhb, hlb⟩ := triangular_propagator_formula hs he hh hl (right_mem_Icc.2 hab)
  obtain ⟨⟨hB₀, hB₁⟩, hA₀, hA₁⟩ := triangular_coefficient_bounds hab hs he hs₀ he₀
  rw [hhb, hlb]
  calc
    |h a + transfer scale e a b * l a| + |decay scale e a b * l a| ≤
        |h a| + (transfer scale e a b + decay scale e a b) * |l a| := by
      have h := abs_add_le (h a) (transfer scale e a b * l a)
      rw [abs_mul, abs_of_nonneg hA₀] at h
      rw [abs_mul, abs_of_pos hB₀, add_mul]
      linarith
    _ ≤ |h a| + |l a| := by
      exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) (by linarith)) _

end

end TorusEuler.ReferencePropagator
