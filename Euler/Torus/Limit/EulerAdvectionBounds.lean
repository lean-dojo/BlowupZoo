/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EulerAdvectionBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.PeriodicLift
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Limits of the advection term, and a periodic pressure from limits of gradients

The advection term `(∇U) U` converges uniformly when `U` and `∇U` do and the limits are bounded, and
a uniform limit of gradients of periodic pressures is again such a gradient.
`TorusEuler.exists_periodic_meanZero_pressure_of_uniform_gradient` is the second fact: if the `P j`
are differentiable and periodic on `ℝ³` and `∇P j → g` uniformly, some periodic `p` of mean zero has
the gradient `g`. The first is `TorusEuler.tendstoUniformlyOn_clm_apply_of_bounded`, which
`Euler.Torus.Limit.PeriodicEulerLimit` uses. Lemmas on derivatives of periodic and odd fields, such
as `TorusEuler.SpatiallyPeriodic.fderiv`, are used across the library.

## Motivation

Section 8.1 of the paper (proof of Proposition 8.1) passes to the limit in the equations of the
stages. Two things are needed for that. Does uniform convergence of the velocities and of their
gradients give uniform convergence of the advection term `(∇U) U`? And is a uniform limit of
gradients of periodic pressures again the gradient of a periodic pressure of mean zero? This
module answers both, and it collects the facts on derivatives of periodic and of odd fields that
many modules of the library use.

## The idea

For the product, `A v - B w = (A - B) v + B (v - w)`. If the limits `B` and `w` are bounded on
the set, then `v` is bounded along the convergence, and both terms are uniformly small.

For the pressure, subtract from each pressure its value at the origin. The new functions vanish
at the origin and have the same gradients, which converge uniformly. On the connected space `ℝ³`
this gives convergence at every point, and the limit `q` has the gradient `g`: this is the
theorem on uniform limits of derivatives. The limit is periodic as a limit of periodic
functions. Subtracting its mean over the cube `[-1/2, 1/2]³` gives a pressure of mean zero with
the same gradient.

## Main results

* **lemma** `TorusEuler.tendstoUniformlyOn_clm_apply_of_bounded`: for continuous linear maps
  `A i x` and vectors `v i x` of real normed spaces, along any filter and on any set `s`: if
  `A → B` and `v → w` uniformly on `s`, with `‖B x‖ ≤ C` and `‖w x‖ ≤ M` on `s`, then
  `A i x (v i x) → B x (w x)` uniformly on `s`.
* **lemma** `TorusEuler.exists_periodic_meanZero_pressure_of_uniform_gradient`: if the functions
  `P j : ℝ³ → ℝ` are differentiable and periodic and their gradients converge to `g` uniformly on
  `ℝ³`, then there is a periodic `p` with integral zero over the centered cell and with gradient
  `g x` at every point `x`. Nothing is assumed about the values of the `P j`.
* **lemma** `TorusEuler.SpatiallyPeriodic.fderiv` and `TorusEuler.SpatiallyPeriodic.gradient`:
  the derivative and the gradient of a differentiable periodic function on `ℝ³` are periodic.
* **lemma** `TorusEuler.fderiv_is_periodic`: the derivative of a periodic function on `ℝ³` with
  values in a real normed space is periodic; no differentiability is assumed.
* **lemma** `TorusEuler.spatiallyPeriodic_iteratedFDeriv`: every iterated derivative of a
  periodic function on `ℝ³` is periodic; no differentiability is assumed.
* **lemma** `TorusEuler.even_fderiv_of_odd`: the derivative of an odd map between real normed
  spaces is even; no differentiability is assumed.

## Relations

The module uses the centered cell of `Euler.Torus.Flow.PeriodicLift` and Mathlib.
`TorusEuler.tendstoUniformlyOn_clm_apply_of_bounded` rests on the product estimate
`TorusEuler.norm_clm_apply_sub_le`. It passes the quadratic term of the projected equation to the
limit in `Euler.Torus.Limit.PeriodicEulerLimit`, and the tensor `u ⊗ u` to the final time in
`TorusEuler.tendsto_l1_tensor_of_uniform_velocity` (`Euler.Torus.Limit.OffOriginPressure`). The
pressure lemma is used by
`TorusEuler.exists_endpointPressure_of_uniformCutoffs` (`Euler.Torus.Endpoint.PressureRecovery`):
a field that the Leray projection annihilates is a uniform limit of gradients of trigonometric
pressures. That module gives the pressure of the endpoint problem (Appendix A of the paper) and,
through `TorusEuler.exists_periodicPressure_of_lerayComplement`, the pressure of the limit
solution. The lemmas on periodic and odd derivatives are used in the folders `Fourier/`,
`Induction/`, `Hierarchy/`, `Endpoint/` and `Paper/`, for instance for the parity of the pressure
in `Euler.Torus.Induction.ParentPressureParity`.

## What stays open

The uniform convergences and the bounds for the limits are hypotheses; the modules named above
supply them. The pressure lemma gives a pressure that is differentiable with the gradient `g`. It
does not give more regularity, and it does not say that the pressures `P j` converge.
-/

@[expose] public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff Topology

namespace TorusEuler

section Advection

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The product estimate for the action of a velocity gradient on a velocity. -/
theorem norm_clm_apply_sub_le (A B : E →L[ℝ] F) (v w : E) :
    ‖A v - B w‖ ≤ ‖A - B‖ * ‖v‖ + ‖B‖ * ‖v - w‖ := by
  have h : A v - B w = (A - B) v + B (v - w) := by
    simp only [sub_apply, map_sub]
    abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add ((A - B).le_opNorm v) (B.le_opNorm (v - w)))

/-- Uniform limits of spatial gradients and velocities pass through their pointwise
application when both limiting fields are bounded on the set.

For continuous linear maps `A i x` and vectors `v i x` of real normed spaces, along any filter
`L` and on any set `s`: if `A → B` and `v → w` uniformly on `s`, and `‖B x‖ ≤ C` and `‖w x‖ ≤ M`
for `x ∈ s`, then `A i x (v i x) → B x (w x)` uniformly on `s`. The limit of the stages uses it
for the quadratic term of the projected equation and for the tensor `u ⊗ u`. The proof takes `i`
so late that both differences are below `min 1 (ε / (M + 1 + C))`; then `‖v i x‖ ≤ M + 1`, and
`norm_clm_apply_sub_le` bounds the difference of the products by `ε`. -/
theorem tendstoUniformlyOn_clm_apply_of_bounded {ι α : Type*} {L : Filter ι} {s : Set α}
    {A : ι → α → E →L[ℝ] F} {B : α → E →L[ℝ] F} {v : ι → α → E} {w : α → E}
    (hA : TendstoUniformlyOn A B L s) (hv : TendstoUniformlyOn v w L s)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hB : ∀ x ∈ s, ‖B x‖ ≤ C) (hw : ∀ x ∈ s, ‖w x‖ ≤ M) :
    TendstoUniformlyOn (fun n x => A n x (v n x)) (fun x => B x (w x)) L s := by
  rw [Metric.tendstoUniformlyOn_iff] at hA hv ⊢
  intro ε hε
  have hpos : 0 < M + 1 + C := by linarith
  let δ := min 1 (ε / (M + 1 + C))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hpos)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (M + 1 + C) ≤ ε := (le_div_iff₀ hpos).mp (min_le_right _ _)
  filter_upwards [hA δ hδ, hv δ hδ] with n hnA hnv x hx
  have hdA : ‖A n x - B x‖ < δ := by simpa [dist_comm, dist_eq_norm] using hnA x hx
  have hdv : ‖v n x - w x‖ < δ := by simpa [dist_comm, dist_eq_norm] using hnv x hx
  have hnv' : ‖v n x‖ ≤ M + 1 := by
    calc
      ‖v n x‖ ≤ ‖v n x - w x‖ + ‖w x‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + M := add_le_add (hdv.le.trans hδ₁) (hw x hx)
      _ = M + 1 := add_comm _ _
  rw [dist_comm, dist_eq_norm]
  calc
    ‖A n x (v n x) - B x (w x)‖
        ≤ ‖A n x - B x‖ * ‖v n x‖ + ‖B x‖ * ‖v n x - w x‖ :=
      norm_clm_apply_sub_le _ _ _ _
    _ ≤ ‖A n x - B x‖ * (M + 1) + C * δ :=
      add_le_add (mul_le_mul_of_nonneg_left hnv' (norm_nonneg _))
        (mul_le_mul (hB x hx) hdv.le (norm_nonneg _) hC)
    _ < δ * (M + 1) + C * δ := add_lt_add_left
      (mul_lt_mul_of_pos_right hdA (add_pos_of_nonneg_of_pos hM zero_lt_one)) _
    _ = δ * (M + 1 + C) := by rw [mul_comm C δ, ← mul_add]
    _ ≤ ε := hδε

end Advection

/-- Differentiation preserves the lattice periods of a differentiable lift: if `f` on `ℝ³`, with
values in a real normed space, is periodic and differentiable, then its derivative is periodic.
The library uses it wherever a periodic field is differentiated, for instance for the advection
term `(∇u) u` of a periodic velocity. The proof differentiates the identity `f (z + a) = f z` in
`z`, for a lattice vector `a`. -/
theorem SpatiallyPeriodic.fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec3 → F} (hper : SpatiallyPeriodic f) (hf : Differentiable ℝ f) :
    SpatiallyPeriodic (fderiv ℝ f) := by
  intro n x
  let a := latticeVector n
  have h := (hf (x + a)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)
  have heq : (fun z => f (z + a)) = f := funext (hper n)
  change HasFDerivAt (fun z => f (z + a)) _ x at h
  rw [heq, ContinuousLinearMap.comp_id] at h
  exact h.fderiv.symm

/-- The derivative of a map of space that commutes with the lattice translations has
the lattice periods. -/
theorem fderiv_lattice_equivariant {f : Vec3 → Vec3}
    (hf : ∀ (n : Fin 3 → ℤ) a, f (a + latticeVector n) = f a + latticeVector n) :
    SpatiallyPeriodic (fderiv ℝ f) := by
  intro n a
  have h := congrArg (fun q : Vec3 → Vec3 => fderiv ℝ q a) (funext (hf n))
  simpa only [fderiv_comp_add_right, fderiv_add_const] using h

/-- The derivative of a spatially periodic function on `ℝ³`, with values in any real normed
space, has the lattice periods. No differentiability is assumed: where the function is not
differentiable, both sides are zero. The periodicity of the gradients of the parent velocity and
of the fields of the Hölder theory uses it. The proof differentiates `f (z + a) = f z` in `z` with
the rule for a translation of the argument. -/
theorem fderiv_is_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec3 → F} (hf : SpatiallyPeriodic f) : SpatiallyPeriodic (fderiv ℝ f) := by
  intro n a
  have h := congrArg (fun q : Vec3 → F => fderiv ℝ q a) (funext (hf n))
  simpa only [fderiv_comp_add_right] using h

/-- The gradient of a differentiable periodic scalar function on `ℝ³` is periodic. This is
`SpatiallyPeriodic.fderiv` read through the identification of a linear form with a vector; the
library applies it to pressures. -/
theorem SpatiallyPeriodic.gradient {p : Vec3 → ℝ} (hper : SpatiallyPeriodic p)
    (hp : Differentiable ℝ p) : SpatiallyPeriodic (gradient p) :=
  fun n x => congrArg (InnerProductSpace.toDual ℝ Vec3).symm (hper.fderiv hp n x)

/-- The gradient of a smooth scalar function is smooth. -/
theorem contDiff_gradient {p : Vec3 → ℝ} (h : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (gradient p) :=
  (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (h.fderiv_right (m := ∞) (by simp))

/-- The derivative of an odd function is even: for every odd map `f` between real normed spaces,
`fderiv ℝ f (-x) = fderiv ℝ f x` for all `x`. No differentiability is assumed, since Mathlib's
derivative is zero where `f` is not differentiable. The library uses it for the parity of the
advection term of an odd velocity, from which `Euler.Torus.Induction.ParentPressureParity`
derives that the pressure is even. The proof differentiates `f ∘ (-id) = -f` by the chain rule
for the linear isometry `-id`. -/
theorem even_fderiv_of_odd {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Function.Odd f) : Function.Even (fderiv ℝ f) := by
  intro x
  let N : E ≃L[ℝ] E := (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).toContinuousLinearEquiv
  have hfun : f ∘ N = -f := funext hf
  have h := N.comp_right_fderiv (f := f) (x := x)
  rw [hfun, fderiv_neg] at h
  ext v
  have hv := DFunLike.congr_fun h v
  change -(fderiv ℝ f x v) = fderiv ℝ f (-x) (-v) at hv
  rw [map_neg] at hv
  exact (neg_injective hv).symm

/-- The iterated derivatives of a lift have the lattice periods of the lift: if `f` on `ℝ³` is
periodic, then so is its iterated derivative of every order `m`. No differentiability is assumed.
The limits away from the lattice and the jets of the projected momentum use it
(`Euler.Torus.Limit.OffOriginPressureAssembly`, `Euler.Torus.Limit.PeriodicEulerMomentumJets`).
The proof: the iterated derivative commutes with a translation of the variable, and `f` is
unchanged by a lattice translation. -/
theorem spatiallyPeriodic_iteratedFDeriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Vec3 → F} (hper : SpatiallyPeriodic f) (m : ℕ) :
    SpatiallyPeriodic (iteratedFDeriv ℝ m f) := by
  intro n x
  rw [← iteratedFDeriv_comp_add_right]
  exact congrArg (fun g : Vec3 → F => iteratedFDeriv ℝ m g x) (funext (hper n))

private theorem centeredCell_volume_real_pos : 0 < (volume : Measure Vec3).real centeredCell := by
  have hball : Metric.ball (0 : Vec3) (1 / 2) ⊆ centeredCell := by
    intro x hx i
    have hnorm : ‖x‖ < (1 : ℝ) / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    exact abs_le.mp ((PiLp.norm_apply_le x i).trans hnorm.le)
  have hInterior : (interior centeredCell).Nonempty :=
    ⟨0, interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))⟩
  exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hInterior).ne'
    isCompact_centeredCell.measure_ne_top

/-- A uniform limit of gradients of differentiable periodic pressures is the gradient of a
periodic mean-zero pressure. The values of the approximating pressures need not be prescribed.

The hypotheses: every `P j : ℝ³ → ℝ` is differentiable and periodic, and the gradients of the
`P j` converge to `g` uniformly on `ℝ³`. The conclusion: there is a periodic `p` with integral
zero over the centered cell whose gradient at every point `x` is `g x`.
`exists_endpointPressure_of_uniformCutoffs` uses it to recover a pressure from a field that the
Leray projection annihilates. The proof normalizes the `P j` to vanish at the origin, obtains
their pointwise limit `q` with gradient `g` from the theorem on uniform limits of derivatives on
the connected space `ℝ³`, and subtracts from `q` its mean over the cell. -/
theorem exists_periodic_meanZero_pressure_of_uniform_gradient {P : ℕ → Vec3 → ℝ} {g : Vec3 → Vec3}
    (hP : ∀ j, Differentiable ℝ (P j)) (hPer : ∀ j, SpatiallyPeriodic (P j))
    (hg : TendstoUniformly (fun j => gradient (P j)) g atTop) :
    ∃ p : Vec3 → ℝ, SpatiallyPeriodic p ∧ (∫ x in centeredCell, p x) = 0 ∧
      ∀ x, HasGradientAt p (g x) x := by
  -- normalize the pressures to vanish at the origin; the gradients do not change
  let Q (j : ℕ) (x : Vec3) := P j x - P j 0
  let dual := InnerProductSpace.toDual ℝ Vec3
  have hg' : TendstoUniformly (fun j x => dual (gradient (P j) x)) (fun x => dual (g x)) atTop :=
    dual.isometry.uniformContinuous.comp_tendstoUniformly hg
  have hQ (j : ℕ) (x : Vec3) : HasFDerivAt (Q j) (dual (gradient (P j) x)) x :=
    ((hP j x).hasGradientAt.hasFDerivAt).sub_const _
  have hzero : Cauchy (map (fun j => Q j 0) atTop) := by
    simpa only [Q, sub_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).cauchy_map
  -- the normalized pressures converge at every point, since their gradients converge uniformly
  have hqExists (x : Vec3) : ∃ y : ℝ, Tendsto (fun j => Q j x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchy_map_of_uniformCauchySeqOn_fderiv isOpen_univ
      isPreconnected_univ (hg'.tendstoUniformlyOn (s := univ)).uniformCauchySeqOn
      (fun j y _ => hQ j y) (mem_univ 0) (mem_univ x) hzero)
  choose q hq using hqExists
  -- the limit `q` has the gradient `g`, and it is periodic
  have hqGrad (x : Vec3) : HasGradientAt q (g x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hasFDerivAt_of_tendstoUniformly hg' hQ hq x
  have hqPer : SpatiallyPeriodic q := by
    intro k x
    exact tendsto_nhds_unique_of_eventuallyEq (hq (x + latticeVector k)) (hq x)
      (Eventually.of_forall fun j => by simp only [Q, hPer j k x])
  -- subtract the mean of `q` over the cell
  let c := (∫ x in centeredCell, q x) / (volume : Measure Vec3).real centeredCell
  refine ⟨fun x => q x - c, fun k x => congrArg (· - c) (hqPer k x), ?_, ?_⟩
  · have hqCont : Continuous q := continuous_iff_continuousAt.mpr
      (fun x => (hqGrad x).differentiableAt.continuousAt)
    have hqInt : IntegrableOn q centeredCell :=
      ContinuousOn.integrableOn_compact isCompact_centeredCell hqCont.continuousOn
    have hcInt : IntegrableOn (fun _ : Vec3 => c) centeredCell :=
      integrableOn_const isCompact_centeredCell.measure_ne_top
    rw [integral_sub hqInt hcInt, setIntegral_const, smul_eq_mul, mul_comm]
    have hc : c * (volume : Measure Vec3).real centeredCell = ∫ x in centeredCell, q x :=
      div_mul_cancel₀ _ centeredCell_volume_real_pos.ne'
    rw [hc, sub_self]
  · intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (hqGrad x).hasFDerivAt.sub_const c

end TorusEuler
