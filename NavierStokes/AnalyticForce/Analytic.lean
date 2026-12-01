/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.AnalyticForce.Companion
import NavierStokes.AnalyticForce.GaussianAnalytic
import Questions.NavierStokes

/-!
# The companion fields are real-analytic in space before the singular time

## Motivation

Are the velocity, the pressure and the force of the companion flow real-analytic in the space
variable at the times before the singular time (question `analytic`, Hou's third question,
"Could this blowup be built with a real-analytic force?", thought experiment `analytic-force`)?
Let `(u, p, f, K)` be a flow with the properties of Theorem 1.1 at a viscosity `ν`
(`NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K`) and let `ρ` be admissible
widths (`Admissible u p ρ`). The companion fields `velocity u ρ`, `pressure p ρ`,
`force ν u p f ρ` of `NavierStokes.AnalyticForce.Companion` are built from Gaussian averages in
space with the positive widths `ρ n` on time slabs. This file proves that at every time
`0 < t < 1` the three functions `velocity u ρ (t, ·)`, `pressure p ρ (t, ·)`,
`force ν u p f ρ (t, ·)` are real-analytic on `ℝ³`.

## The idea

Near a time of `(0, 1)` the companion velocity is a finite sum of Gaussian averages of smooth
fields with compact support, and so is its time derivative. A Gaussian average of a continuous
function with compact support is real-analytic. The force is the residual of the companion
velocity and pressure: the time derivative of the velocity, plus the advection term, minus `ν`
times the Laplacian, plus the gradient of the pressure. Each of these four terms is analytic in
space, because derivatives in space, sums and bilinear expressions of analytic functions are
analytic. In Lean the three steps are `SlabField.eventually_temporalDerivative`,
`analyticOnNhd_integral_gaussian_translate` of `NavierStokes.AnalyticForce.GaussianAnalytic`,
and `residual_companion`.

## Main results

* **general lemma** `NavierStokes.AnalyticForce.analyticOnNhd_mollify`: the Gaussian average of
  width `ρ ≠ 0` of a field is real-analytic in space at every time at which the slice of the field
  is continuous with compact support.
* **general lemma** `NavierStokes.AnalyticForce.SlabField.eventually_temporalDerivative`: for every
  slab field (`SlabField`) and all widths, near a time of `(0, 1)` the companion velocity and its
  time derivative are finite sums of Gaussian averages of smooth fields with compact support,
  with coefficients that depend on the time only.
* **general lemma** `NavierStokes.AnalyticForce.analyticOnNhd_velocity`, `analyticOnNhd_pressure`:
  for every slab field and widths that are not zero, the companion velocity and the companion
  pressure are real-analytic in space at every time `0 < t < 1`. The velocity and the pressure
  of a flow of Theorem 1.1 are slab fields (`slabField_velocity`, `slabField_pressure`).
* **construction** `NavierStokes.AnalyticForce.analyticOnNhd_force`: the companion force, for
  every flow with the properties of Theorem 1.1 and all admissible widths, is real-analytic in
  space at every time `0 < t < 1`.

## Relations

* Uses, of this folder: the companion fields and `residual_companion`, `slabField_velocity`,
  `slabField_pressure`, `piece_eq_zero` of `NavierStokes.AnalyticForce.Companion`; `bump`,
  `wide` and `exists_finset_bump` of `NavierStokes.AnalyticForce.TimePartition`; `mollify`,
  `mollify_eq_integral`, `fderiv_mollify`, `mollify_clm_comp` of
  `NavierStokes.AnalyticForce.Gaussian`; `analyticOnNhd_integral_gaussian_translate` of
  `NavierStokes.AnalyticForce.GaussianAnalytic`.
* Uses, of the older library: `NavierStokesR3.ProblemStatement.CandidateProperties`,
  `NavierStokesR3.ProblemStatement.navierStokesResidual` and `NavierStokesR3.TimeCut.cut`.
* Uses, of Mathlib: `AnalyticOnNhd.fderiv`, `Finset.analyticOnNhd_sum` and
  `ContinuousLinearMap.analyticAt_bilinear`.
* Used by `NavierStokes.AnalyticForce.UniformAnalytic` (`eventually_add_tsum_piece`,
  `SlabField.eventually_temporalDerivative`, `mollifyTimeDeriv`, `SlabField.timeDeriv_cut`), by
  `NavierStokes.AnalyticForce.Slice` and `NavierStokes.AnalyticForce.Potential`
  (`hasCompactSupport_slice`), and by `analyticCompanion` of
  `NavierStokes.AnalyticForce.Theorem` (`analyticOnNhd_velocity`, `analyticOnNhd_pressure`,
  `analyticOnNhd_force`).
* Bounds that are uniform on compact sets of times are in
  `NavierStokes.AnalyticForce.UniformAnalytic`; the statements for every viscosity `ν > 0` are
  in `NavierStokes.AnalyticForce.Theorem`.

## What stays open

Analyticity is in the space variable at each fixed time. Nothing is proved here about
analyticity in time or jointly in space and time. The theorems are stated for the times
`0 < t < 1` only; nothing is proved here at the times `t ≥ 1`.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace NavierStokes.AnalyticForce

open NavierStokes.ProblemStatement (Space SpaceTime VelocityField PressureField
  temporalDerivative spatialDerivative advection pressureGradient spatialLaplacian
  coordinateVector)
open NavierStokesR3.ProblemStatement (CandidateProperties navierStokesResidual)
open NavierStokesR3.TimeCut (cut)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Gaussian averages are analytic in space -/

omit [NormedSpace ℝ F] in
/-- The slices in space of a field with compact support have compact support. -/
theorem hasCompactSupport_slice {w : SpaceTime → F} (hs : HasCompactSupport w) (t : ℝ) :
    HasCompactSupport fun y : Space ↦ w (t, y) := by
  refine HasCompactSupport.intro (hs.isCompact.image continuous_snd) fun y hy ↦ ?_
  exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hy ⟨(t, y), hmem, rfl⟩

/-- **The Gaussian average is analytic in space.** For a field `w` on space-time whose slice
at the time `t` is continuous with compact support, and a width `ρ ≠ 0`, the function
`x ↦ mollify ρ w (t, x)` is real-analytic on `ℝ³`.

Why it matters: near every time of `(0, 1)` the companion fields are finite sums of such
averages, so their analyticity in space comes from this statement.

Proof idea: the average is a constant times the integral of `exp (-‖y‖ ^ 2) • w (t, x - ρ • y)`
in `y` (`mollify_eq_integral`), and this integral is analytic in `x` by
`analyticOnNhd_integral_gaussian_translate`. -/
theorem analyticOnNhd_mollify {w : SpaceTime → F} {t : ℝ}
    (hc : Continuous fun y : Space ↦ w (t, y)) (hs : HasCompactSupport fun y : Space ↦ w (t, y))
    {ρ : ℝ} (hρ : ρ ≠ 0) : AnalyticOnNhd ℝ (fun x : Space ↦ mollify ρ w (t, x)) univ := by
  have h := analyticOnNhd_integral_gaussian_translate (h := fun y : Space ↦ w (t, y)) hc hs hρ
  have heq : (fun x : Space ↦ mollify ρ w (t, x)) = (gaussMass.real univ)⁻¹ •
      fun x : Space ↦ ∫ y, Real.exp (-‖y‖ ^ 2) • w (t, x - ρ • y) :=
    funext fun x ↦ mollify_eq_integral ρ w t x
  rw [heq]
  exact h.const_smul

/-! ## The companion fields near a time of `(0, 1)` -/

variable {g : SpaceTime → F} {K : Set Space}

/-- A correction is the bump times the Gaussian average minus the bump times the field. -/
theorem piece_eq (g : SpaceTime → F) (n : ℤ) (ρ : ℝ) (t : ℝ) (x : Space) :
    piece g n ρ (t, x) =
      bump n t • mollify ρ (cut (wide n) g) (t, x) - bump n t • g (t, x) := by
  simp only [piece, cut]
  by_cases hb : bump n t = 0
  · rw [hb]
    simp
  · rw [wide_eq_one hb, one_smul, smul_sub]

/-- **Near a time of `(0, 1)` a field plus its correction is a finite sum of Gaussian
averages.** There is a finite set `s` of indices such that, for all times `t'` near `t` and all
`x`, `g (t', x) + ∑' n, piece g n (ρ n) (t', x)` is the sum over `n ∈ s` of
`bump n t' • mollify (ρ n) (wide n g) (t', x)`. -/
theorem eventually_add_tsum_piece (g : SpaceTime → F) (ρ : ℤ → ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ s : Finset ℤ, ∀ᶠ t' in 𝓝 t, ∀ x : Space, g (t', x) + ∑' n, piece g n (ρ n) (t', x) =
      ∑ n ∈ s, bump n t' • mollify (ρ n) (cut (wide n) g) (t', x) := by
  obtain ⟨s, hs⟩ := exists_finset_bump ht
  refine ⟨s, hs.mono fun t' h x ↦ ?_⟩
  obtain ⟨h0, h1⟩ := h
  have htsum : ∑' n, piece g n (ρ n) (t', x) = ∑ n ∈ s, piece g n (ρ n) (t', x) :=
    tsum_eq_sum fun n hn ↦ piece_eq_zero g (ρ n) (z := (t', x)) (h0 n hn)
  rw [htsum, Finset.sum_congr rfl fun n _ ↦ piece_eq g n (ρ n) t' x, Finset.sum_sub_distrib,
    ← Finset.sum_smul, h1, one_smul]
  abel

/-- **The companion of a slab field is analytic in space** at every time of `(0, 1)`, for
widths that are not zero. -/
theorem SlabField.analyticOnNhd_add_tsum_piece (hg : SlabField g K) {ρ : ℤ → ℝ}
    (hρ : ∀ n, ρ n ≠ 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    AnalyticOnNhd ℝ (fun x : Space ↦ g (t, x) + ∑' n, piece g n (ρ n) (t, x)) univ := by
  obtain ⟨s, hs⟩ := eventually_add_tsum_piece g ρ ht
  have heq : (fun x : Space ↦ g (t, x) + ∑' n, piece g n (ρ n) (t, x)) =
      ∑ n ∈ s, bump n t • fun x : Space ↦ mollify (ρ n) (cut (wide n) g) (t, x) := by
    funext x
    rw [hs.self_of_nhds x]
    simp
  rw [heq]
  exact Finset.analyticOnNhd_sum s fun n _ ↦
    (analyticOnNhd_mollify ((hg.contDiff_cut_wide n).continuous.comp (Continuous.prodMk_right t))
      (hasCompactSupport_slice (hg.hasCompactSupport_cut_wide n) t) (hρ n)).const_smul

/-! ## Operators in space keep analyticity -/

/-- An analytic family of linear maps applied to an analytic family of vectors is analytic. -/
private theorem analyticOnNhd_clm_apply {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : Space → Space →L[ℝ] G} {b : Space → Space} (hA : AnalyticOnNhd ℝ A univ)
    (hb : AnalyticOnNhd ℝ b univ) : AnalyticOnNhd ℝ (fun x ↦ A x (b x)) univ := fun x _ ↦
  ((ContinuousLinearMap.id ℝ (Space →L[ℝ] G)).analyticAt_bilinear (A x, b x)).comp₂
    (hA x (mem_univ x)) (hb x (mem_univ x))

variable {v : VelocityField} {q : PressureField}

/-- The advection term of a velocity whose slice at time `t` is analytic is analytic in space. -/
private theorem analyticOnNhd_advection {t : ℝ}
    (hv : AnalyticOnNhd ℝ (fun x : Space ↦ v (t, x)) univ) :
    AnalyticOnNhd ℝ (fun x : Space ↦ advection v t x) univ :=
  analyticOnNhd_clm_apply hv.fderiv hv

/-- The Laplacian of a velocity whose slice at time `t` is analytic is analytic in space. -/
private theorem analyticOnNhd_spatialLaplacian {t : ℝ}
    (hv : AnalyticOnNhd ℝ (fun x : Space ↦ v (t, x)) univ) :
    AnalyticOnNhd ℝ (fun x : Space ↦ spatialLaplacian v t x) univ := by
  have h1 : ∀ i : Fin 3, AnalyticOnNhd ℝ
      (fun y : Space ↦ spatialDerivative v t y (coordinateVector i)) univ := fun i ↦
    (ContinuousLinearMap.apply ℝ Space (coordinateVector i)).comp_analyticOnNhd hv.fderiv
  have h2 : ∀ i : Fin 3, AnalyticOnNhd ℝ (fun x : Space ↦
      fderiv ℝ (fun y : Space ↦ spatialDerivative v t y (coordinateVector i)) x
        (coordinateVector i)) univ := fun i ↦
    (ContinuousLinearMap.apply ℝ Space (coordinateVector i)).comp_analyticOnNhd (h1 i).fderiv
  have heq : (fun x : Space ↦ spatialLaplacian v t x) = ∑ i : Fin 3, fun x : Space ↦
      fderiv ℝ (fun y : Space ↦ spatialDerivative v t y (coordinateVector i)) x
        (coordinateVector i) := by
    funext x
    simp [spatialLaplacian]
  rw [heq]
  exact Finset.analyticOnNhd_sum _ fun i _ ↦ h2 i

/-- The gradient of a pressure whose slice at time `t` is analytic is analytic in space. -/
private theorem analyticOnNhd_pressureGradient {t : ℝ}
    (hq : AnalyticOnNhd ℝ (fun x : Space ↦ q (t, x)) univ) :
    AnalyticOnNhd ℝ (fun x : Space ↦ pressureGradient q t x) univ := by
  have h1 : ∀ i : Fin 3, AnalyticOnNhd ℝ (fun x : Space ↦
      (fderiv ℝ (fun y : Space ↦ q (t, y)) x (coordinateVector i)) • coordinateVector i)
      univ := fun i ↦
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (coordinateVector i)).comp
      (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i))).comp_analyticOnNhd hq.fderiv
  have heq : (fun x : Space ↦ pressureGradient q t x) = ∑ i : Fin 3, fun x : Space ↦
      (fderiv ℝ (fun y : Space ↦ q (t, y)) x (coordinateVector i)) • coordinateVector i := by
    funext x
    simp [pressureGradient]
  rw [heq]
  exact Finset.analyticOnNhd_sum _ fun i _ ↦ h1 i

/-! ## The time derivative of the companion velocity -/

variable {u : VelocityField} {p : PressureField} {ρ : ℤ → ℝ}

/-- The Gaussian average in space of the time derivative of `wide n(t) u`. It is the time
derivative of the Gaussian average of `wide n(t) u`; this is a step of the proof of
`SlabField.eventually_temporalDerivative`. -/
def mollifyTimeDeriv (u : VelocityField) (n : ℤ) (ρ : ℝ) : VelocityField :=
  mollify ρ fun z ↦ fderiv ℝ (cut (wide n) u) z ((1 : ℝ), (0 : Space))

/-- The time derivative of `wide n(t) u` is continuous with compact support. -/
theorem SlabField.timeDeriv_cut (hu : SlabField u K) (n : ℤ) :
    Continuous (fun z ↦ fderiv ℝ (cut (wide n) u) z ((1 : ℝ), (0 : Space))) ∧
      HasCompactSupport fun z ↦ fderiv ℝ (cut (wide n) u) z ((1 : ℝ), (0 : Space)) :=
  ⟨(hu.boundedSmooth_cut_wide n).fderiv.contDiff.continuous.clm_apply continuous_const,
    ((hu.hasCompactSupport_cut_wide n).fderiv ℝ).comp_left
      (g := fun L : SpaceTime →L[ℝ] Space ↦ L ((1 : ℝ), (0 : Space))) (by simp)⟩

/-- **The companion velocity and its time derivative near a time of `(0, 1)`.** There is a
finite set `s` of indices such that, for all times `t'` near `t` and all `x`, the companion
velocity is the sum over `n ∈ s` of `bump n t' • mollify (ρ n) (wide n u) (t', x)` and its time
derivative is the sum over `n ∈ s` of `bump n t' • mollifyTimeDeriv u n (ρ n) (t', x)` and
`deriv (bump n) t' • mollify (ρ n) (wide n u) (t', x)`.

Why it matters: the time derivative of the companion velocity is a term of the companion force,
and this formula gives its analyticity in space (`SlabField.analyticOnNhd_temporalDerivative`).

Proof idea: near `t` only the bumps with index in `s` are not zero (`eventually_add_tsum_piece`).
Each term is differentiated in time with the product rule, and the time derivative of a Gaussian
average is the Gaussian average of the time derivative. -/
@[answers analytic : lemma]
theorem SlabField.eventually_temporalDerivative (hu : SlabField u K) (ρ : ℤ → ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ s : Finset ℤ, ∀ᶠ t' in 𝓝 t, ∀ x : Space,
      velocity u ρ (t', x) = ∑ n ∈ s, bump n t' • mollify (ρ n) (cut (wide n) u) (t', x) ∧
      temporalDerivative (velocity u ρ) t' x =
        ∑ n ∈ s, (bump n t' • mollifyTimeDeriv u n (ρ n) (t', x) +
          deriv (bump n) t' • mollify (ρ n) (cut (wide n) u) (t', x)) := by
  -- near `t` the companion velocity is a finite sum of Gaussian averages
  obtain ⟨s, hs⟩ := eventually_add_tsum_piece u ρ ht
  refine ⟨s, hs.eventually_nhds.mono fun t' hs' x ↦ ⟨hs'.self_of_nhds x, ?_⟩⟩
  -- the same formula at the times near `t'`, at the fixed point `x`
  have hev : (fun τ : ℝ ↦ velocity u ρ (τ, x)) =ᶠ[𝓝 t'] fun τ ↦
      ∑ n ∈ s, bump n τ • mollify (ρ n) (cut (wide n) u) (τ, x) :=
    hs'.mono fun τ h ↦ h x
  -- the time derivative of each term, by the product rule
  have hterm : ∀ n ∈ s, HasDerivAt
      (fun τ : ℝ ↦ bump n τ • mollify (ρ n) (cut (wide n) u) (τ, x))
      (bump n t' • mollifyTimeDeriv u n (ρ n) (t', x) +
        deriv (bump n) t' • mollify (ρ n) (cut (wide n) u) (t', x)) t' := by
    intro n _
    have hW := hu.boundedSmooth_cut_wide n
    have hb : HasDerivAt (bump n) (deriv (bump n) t') t' :=
      ((contDiff_bump n).differentiable (by simp) t').hasDerivAt
    have hMd : HasFDerivAt (mollify (ρ n) (cut (wide n) u))
        (fderiv ℝ (mollify (ρ n) (cut (wide n) u)) (t', x)) (t', x) :=
      ((hW.mollify (ρ n)).contDiff.differentiable (by simp) (t', x)).hasFDerivAt
    have hpath : HasDerivAt (fun τ : ℝ ↦ ((τ, x) : SpaceTime)) ((1 : ℝ), (0 : Space)) t' :=
      (hasDerivAt_id t').prodMk (hasDerivAt_const t' x)
    -- the time derivative of the average is the average of the time derivative
    have hM : HasDerivAt (fun τ : ℝ ↦ mollify (ρ n) (cut (wide n) u) (τ, x))
        (mollifyTimeDeriv u n (ρ n) (t', x)) t' := by
      have h1 := hMd.comp_hasDerivAt t' hpath
      obtain ⟨C, hC⟩ := hW.fderiv.exists_norm_le
      have h2 : fderiv ℝ (mollify (ρ n) (cut (wide n) u)) (t', x) ((1 : ℝ), (0 : Space)) =
          mollifyTimeDeriv u n (ρ n) (t', x) := by
        rw [fderiv_mollify hW (ρ n)]
        exact (mollify_clm_comp hW.fderiv.contDiff.continuous hC
          (ContinuousLinearMap.apply ℝ Space ((1 : ℝ), (0 : Space))) (ρ n) (t', x)).symm
      rw [h2] at h1
      exact h1
    exact hb.smul hM
  -- the derivative of the finite sum is the sum of the derivatives
  have hsum := HasDerivAt.fun_sum hterm
  unfold temporalDerivative
  rw [hev.fderiv_eq, hsum.hasFDerivAt.fderiv]
  simp

/-- **The time derivative of the companion velocity is analytic in space** at every time of
`(0, 1)`, for widths that are not zero. -/
theorem SlabField.analyticOnNhd_temporalDerivative (hu : SlabField u K) (hρ : ∀ n, ρ n ≠ 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    AnalyticOnNhd ℝ (fun x : Space ↦ temporalDerivative (velocity u ρ) t x) univ := by
  obtain ⟨s, hs⟩ := hu.eventually_temporalDerivative ρ ht
  have hformula : (fun x : Space ↦ temporalDerivative (velocity u ρ) t x) =
      ∑ n ∈ s, ((bump n t • fun x : Space ↦ mollifyTimeDeriv u n (ρ n) (t, x)) +
        deriv (bump n) t • fun x : Space ↦ mollify (ρ n) (cut (wide n) u) (t, x)) := by
    funext x
    rw [(hs.self_of_nhds x).2]
    simp
  rw [hformula]
  exact Finset.analyticOnNhd_sum s fun n _ ↦
    ((analyticOnNhd_mollify ((hu.timeDeriv_cut n).1.comp (Continuous.prodMk_right t))
      (hasCompactSupport_slice (hu.timeDeriv_cut n).2 t) (hρ n)).const_smul).add
    ((analyticOnNhd_mollify ((hu.contDiff_cut_wide n).continuous.comp (Continuous.prodMk_right t))
      (hasCompactSupport_slice (hu.hasCompactSupport_cut_wide n) t) (hρ n)).const_smul)

/-! ## The companion fields are analytic in space -/

/-- **The companion velocity is real-analytic in space** at every time `0 < t < 1`, for a slab
field `u` and widths that are not zero.

Why it matters: this is the velocity part of the property `analytic` of `AnalyticBlowup` in
`NavierStokes.AnalyticForce.Theorem`, and the advection term and the Laplacian of the companion
force are analytic in space because of it.

Proof idea: near the time `t` the companion velocity is a finite sum of Gaussian averages
(`eventually_add_tsum_piece`), and each of them is analytic in space
(`analyticOnNhd_mollify`). -/
theorem analyticOnNhd_velocity (hu : SlabField u K) (hρ : ∀ n, ρ n ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : AnalyticOnNhd ℝ (fun x : Space ↦ velocity u ρ (t, x)) univ :=
  hu.analyticOnNhd_add_tsum_piece hρ ht

/-- **The companion pressure is real-analytic in space** at every time `0 < t < 1`, for a slab
field `p` and widths that are not zero.

Why it matters: this is the pressure part of the property `analytic` of `AnalyticBlowup` in
`NavierStokes.AnalyticForce.Theorem`, and the pressure gradient in the companion force is
analytic in space because of it.

Proof idea: the same as for the velocity (`SlabField.analyticOnNhd_add_tsum_piece`). -/
theorem analyticOnNhd_pressure {K' : Set Space} (hp : SlabField p K') (hρ : ∀ n, ρ n ≠ 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    AnalyticOnNhd ℝ (fun x : Space ↦ pressure p ρ (t, x)) univ :=
  hp.analyticOnNhd_add_tsum_piece hρ ht

/-- **The companion force is real-analytic in space** at every time `0 < t < 1`, for a flow
`(u, p, f, K)` with the properties of Theorem 1.1 at viscosity `ν` and admissible widths `ρ`.

Why it matters: this is the answer to question `analytic` in the space variable: the force of
the companion flow is real-analytic in space at every time of `(0, 1)`; nothing is said about
analyticity in time.

Proof idea: it is the residual of the companion velocity and pressure (`residual_companion`),
whose slices are analytic, and the time derivative of the companion velocity is analytic in
space (`SlabField.analyticOnNhd_temporalDerivative`). -/
@[answers analytic : construction]
theorem analyticOnNhd_force {ν : ℝ} {f : VelocityField} (h : CandidateProperties ν u p f K)
    (hρ : Admissible u p ρ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    AnalyticOnNhd ℝ (fun x : Space ↦ force ν u p f ρ (t, x)) univ := by
  have hu := slabField_velocity h
  have hne : ∀ n, ρ n ≠ 0 := fun n ↦ (hρ.pos n).ne'
  have hv := analyticOnNhd_velocity hu hne ht
  have hq := analyticOnNhd_pressure (slabField_pressure h) hne ht
  have heq : (fun x : Space ↦ force ν u p f ρ (t, x)) =
      (fun x : Space ↦ temporalDerivative (velocity u ρ) t x) +
        (fun x : Space ↦ advection (velocity u ρ) t x) -
        ν • (fun x : Space ↦ spatialLaplacian (velocity u ρ) t x) +
        fun x : Space ↦ pressureGradient (pressure p ρ) t x := by
    funext x
    rw [← residual_companion h hρ ht x]
    rfl
  rw [heq]
  exact (((hu.analyticOnNhd_temporalDerivative hne ht).add (analyticOnNhd_advection hv)).sub
    (analyticOnNhd_spatialLaplacian hv).const_smul).add (analyticOnNhd_pressureGradient hq)

end NavierStokes.AnalyticForce
