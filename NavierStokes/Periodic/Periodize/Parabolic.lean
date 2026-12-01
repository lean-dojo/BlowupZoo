/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Scaling.Parabolic.Definitions
import NavierStokes.Periodic.Periodize.PDE
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Shift
import PDE.Common.Euclidean

/-!
# Parabolic compression with singular time fixed at one

This is the scaling step of Corollary 10.6: for `l > 1` the compressed fields
`l u (l²(t-1)+1, l x)`, `l² p (…)` and `l³ f (…)`, with velocity and pressure extended
by zero before time zero, are again a candidate at the same viscosity, with spatial
support `l⁻¹ K` (`compressedCandidate`).

The operators transform homogeneously under `pull a l`: the time derivative and
Laplacian gain `a l²`, the divergence and gradient gain `a l`, and advection gains
`a² l`, so the residual is multiplied by `l³` (`pull_residual`). Across time zero
the zero extension solves the equation because the flow and the force vanish
there (`zeroBefore_residual`). The kinetic energy is multiplied by `l⁻¹` and the
speed blowup at time one is kept.

## Main results

* `pull_residual`: the residual of the compressed pair is `l³` times the original one.
* `zeroBefore_residual`: the zero extension solves the equation across time zero.
* `compressedCandidate`: the compressed fields form a candidate.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Corollary 10.6, first paragraph: the compressed fields.
-/

noncomputable section

namespace NavierStokesR3.ParabolicScaling

open NavierStokes.ProblemStatement Set Filter
open scoped ContDiff Topology

/-- Compression is spatial rescaling of the field read on the affine clock. -/
private theorem pull_eq_rescale {V : Type*} [SMul ℝ V] (a l : ℝ) (g : SpaceTime → V) :
    pull a l g = ViscosityScaling.rescale a l (fun z ↦ g (clock l z.1, z.2)) :=
  rfl

/-- The time derivative of a compressed field picks up the factor `a l²`. -/
private theorem pull_temporalDerivative (a l : ℝ) (u : VelocityField) (t : ℝ) (x : ℝ^3) :
    temporalDerivative (pull a l u) t x =
      (a * l ^ 2) • temporalDerivative u (clock l t) (l • x) := by
  set g : ℝ → ℝ^3 := fun s ↦ u (s, l • x)
  change deriv (fun s ↦ a • g (l ^ 2 * (s - 1) + 1)) t = (a * l ^ 2) • deriv g (clock l t)
  rw [deriv_fun_const_smul_field, deriv_comp_sub_const (f := fun w ↦ g (l ^ 2 * w + 1)),
    deriv_comp_mul_left (f := fun y ↦ g (y + 1)), deriv_comp_add_const, smul_smul]
  rfl

/-- With velocity amplitude `l` and pressure amplitude `l²`, the residual of the compressed
pair is `l³` times the original residual at the compressed point. -/
theorem pull_residual (ν l : ℝ) (u : VelocityField) (p : PressureField) (t : ℝ) (x : ℝ^3) :
    ProblemStatement.navierStokesResidual ν (pull l l u) (pull (l ^ 2) l p) t x =
      l ^ 3 • ProblemStatement.navierStokesResidual ν u p (clock l t) (l • x) := by
  have h1 : l * l ^ 2 = l ^ 3 := by ring
  have h2 : l ^ 2 * l = l ^ 3 := by ring
  have h3 : ν * l ^ 3 = l ^ 3 * ν := mul_comm _ _
  rw [ProblemStatement.navierStokesResidual, pull_temporalDerivative, pull_eq_rescale l l u,
    pull_eq_rescale]
  simp only [ViscosityScaling.rescale_advection, ViscosityScaling.rescale_laplacian,
    ViscosityScaling.rescale_gradient, ProblemStatement.navierStokesResidual,
    smul_add, smul_sub, smul_smul, h1, h2, h3]
  rfl

/-- The zero extension of a flow at rest near time zero solves the equation with the
original force at every time before one. -/
private theorem zeroBefore_residual {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}
    (hc : ProblemStatement.CandidateProperties ν u p f K)
    (hrest : ∀ t : ℝ, |t| ≤ 3 / 8 → ∀ x : ℝ^3, u (t, x) = 0 ∧ p (t, x) = 0)
    {t : ℝ} (ht : t < 1) (x : ℝ^3) :
    ProblemStatement.navierStokesResidual ν (zeroBefore u) (zeroBefore p) t x = f (t, x) := by
  by_cases ht0 : 0 < t
  · rw [NavierStokes.PeriodicLocalization.residual_viscosity_congr ν (z := (t, x))
      (zeroBefore_eventuallyEq_of_pos u ht0) (zeroBefore_eventuallyEq_of_pos p ht0)]
    exact hc.navier_stokes t ⟨ht0, ht⟩ x
  · rw [NavierStokes.PeriodicLocalization.residual_viscosity_congr ν (z := (t, x))
      (zeroBefore_eventuallyEq_zero (fun s hs y ↦ (hrest s hs y).1) (by linarith))
      (zeroBefore_eventuallyEq_zero (fun s hs y ↦ (hrest s hs y).2) (by linarith))]
    rw [hc.force_support.eq_zero_of_nonpos (le_of_not_gt ht0)]
    simp [ProblemStatement.navierStokesResidual, temporalDerivative, advection,
      spatialLaplacian, spatialDerivative, pressureGradient]

/-- A uniform kinetic-energy bound on `[0, 1)` survives compression: the energy is
multiplied by `l⁻¹`. -/
private theorem velocity_energy_bounded {u : VelocityField} {l : ℝ}
    (hu : ProblemStatement.UniformFiniteEnergy (Ico 0 1) u) (hl : 1 < l) :
    ProblemStatement.UniformFiniteEnergy (Ico 0 1) (velocity l u) := by
  have hp : 0 < l := lt_trans zero_lt_one hl
  have htime : ProblemStatement.UniformFiniteEnergy (Ico 0 1)
      (fun z ↦ zeroBefore u (clock l z.1, z.2)) := by
    obtain ⟨E, hE, hu⟩ := hu
    refine ⟨E, hE, ?_⟩
    intro t ht
    by_cases hc : 0 ≤ clock l t
    · simpa only [ProblemStatement.SquareIntegrableAtTime, ProblemStatement.kineticEnergy,
        zeroBefore, ite_eq_left hc] using hu (clock l t) ⟨hc, clock_lt_one hp ht.2⟩
    · constructor
      · simp [ProblemStatement.SquareIntegrableAtTime, zeroBefore, hc]
      · simpa [ProblemStatement.kineticEnergy, zeroBefore, hc] using hE
  exact htime.spatial_smul l l hp.ne'

/-- Compression preserves unbounded speed as `t ↑ 1`. -/
private theorem velocity_speed_unbounded {u : VelocityField} {l : ℝ}
    (hu : SpeedUnboundedAtOne u) (hl : 1 < l) :
    SpeedUnboundedAtOne (velocity l u) := by
  have hp : 0 < l := lt_trans zero_lt_one hl
  have hq : 0 < l ^ 2 := sq_pos_of_pos hp
  have hq1 : 1 ≤ l ^ 2 := by nlinarith
  intro M hM δ hδ
  obtain ⟨t, x, ht, hδt, hMtx⟩ := hu M hM δ hδ
  let s : ℝ := (t - 1) / l ^ 2 + 1
  have hs1 : s < 1 := by
    dsimp [s]
    have : (t - 1) / l ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith [ht.2]) hq
    linarith
  have hts : t ≤ s := by
    have hprod : (t - 1) * (l ^ 2 - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (by linarith)
    have hd : t - 1 ≤ (t - 1) / l ^ 2 := (le_div_iff₀ hq).2 (by nlinarith)
    dsimp [s]
    linarith
  have hclock : clock l s = t := by
    dsimp [clock, s]
    field_simp
    ring
  refine ⟨s, l⁻¹ • x, ⟨lt_of_lt_of_le ht.1 hts, hs1⟩, lt_of_lt_of_le hδt hts, ?_⟩
  simp only [velocity, pull, hclock, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  rw [zeroBefore_eq_of_nonneg u ht.1.le, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  nlinarith

/-- Compression preserves smoothness on any set of times the clock maps into `T`. -/
private theorem pull_smooth_on {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SpaceTime → V} {S T : Set ℝ} (hg : ContDiffOn ℝ ∞ g (T ×ˢ univ))
    (a l : ℝ) (hST : MapsTo (clock l) S T) :
    ContDiffOn ℝ ∞ (pull a l g) (S ×ˢ univ) :=
  (hg.comp (((contDiff_fst.sub (contDiff_const (c := (1 : ℝ)))).const_smul (l ^ 2)).add
    (contDiff_const (c := (1 : ℝ))) |>.prodMk (contDiff_snd.const_smul l)).contDiffOn
    fun _ hz ↦ ⟨hST (And.left hz), mem_univ _⟩).const_smul a

/-- After compression, every time slice before one of `g` extended by zero is supported
in `l⁻¹ K`. -/
private theorem pull_zeroBefore_support {V : Type*} [Zero V] [SMulZeroClass ℝ V]
    {g : SpaceTime → V} {K : Set ℝ^3}
    (hg : ∀ t ∈ Ico (0 : ℝ) 1, tsupport (fun x ↦ g (t, x)) ⊆ K)
    (a : ℝ) {l : ℝ} (hl : 0 < l) {t : ℝ} (ht : t < 1) :
    tsupport (fun x ↦ pull a l (zeroBefore g) (t, x)) ⊆
      (fun x : ℝ^3 ↦ l⁻¹ • x) '' K := by
  refine ProblemStatement.tsupport_spatialScale_subset (f := fun y ↦ zeroBefore g (clock l t, y))
    ?_ a l hl.ne'
  by_cases ht0 : 0 ≤ clock l t
  · simpa only [zeroBefore, ite_eq_left ht0] using hg _ ⟨ht0, clock_lt_one hl ht⟩
  · simp [zeroBefore, ht0]

/-- The compressed fields form a candidate at the same viscosity with support `l⁻¹ K`. -/
theorem compressedCandidate {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}
    (hc : ProblemStatement.CandidateProperties ν u p f K)
    (hrest : ∀ t : ℝ, |t| ≤ 3 / 8 → ∀ x : ℝ^3, u (t, x) = 0 ∧ p (t, x) = 0)
    {l : ℝ} (hl : 1 < l) :
    ProblemStatement.CandidateProperties ν (velocity l u) (pressure l p) (force l f)
      ((fun x : ℝ^3 ↦ l⁻¹ • x) '' K) := by
  have hl0 : 0 < l := by linarith
  have hmaps : MapsTo (clock l) (Ico 0 1) (Iio 1) := fun t ht ↦ clock_lt_one hl0 ht.2
  refine {
    velocity_smooth := pull_smooth_on (zeroBefore_smooth_on hc.velocity_smooth
      fun t ht x ↦ (hrest t ht x).1) _ _ hmaps
    pressure_smooth := pull_smooth_on (zeroBefore_smooth_on hc.pressure_smooth
      fun t ht x ↦ (hrest t ht x).2) _ _ hmaps
    support_compact := hc.support_compact.image (continuous_id.const_smul l⁻¹)
    velocity_support := fun t ht ↦ pull_zeroBefore_support hc.velocity_support _ hl0 ht.2
    pressure_support := fun t ht ↦ pull_zeroBefore_support hc.pressure_support _ hl0 ht.2
    force_smooth := (hc.force_smooth.comp (((contDiff_fst.sub contDiff_const).const_smul
      (l ^ 2)).add contDiff_const |>.prodMk (contDiff_snd.const_smul l))).const_smul _
    force_support := ?_
    zero_initial_velocity := fun x ↦ by
      simp only [velocity, pull]
      rw [zeroBefore_eq_zero_of_le (z := (clock l 0, l • x))
        (fun t ht y ↦ (hrest t ht y).1) (by linarith [clock_zero_nonpos hl.le]), smul_zero]
    divergence_free := ?_
    navier_stokes := fun t ht x ↦ by
      rw [velocity, pressure, pull_residual,
        zeroBefore_residual hc hrest (clock_lt_one hl0 ht.2)]
      rfl
    energy_bounded := velocity_energy_bounded hc.energy_bounded hl
    speed_unbounded := velocity_speed_unbounded hc.speed_unbounded hl
  }
  · have he : force l f = fun z : SpaceTime ↦ l ^ 3 • f (l ^ 2 * z.1 + (1 - l ^ 2), l • z.2) := by
      funext z
      simp only [force, pull, clock]
      ring_nf
    rw [he]
    exact hc.force_support.affineScale _ _ _ _ hl0.ne' (by positivity) (by nlinarith)
  · intro t ht x
    rw [velocity, pull_eq_rescale, ViscosityScaling.rescale_divergence]
    by_cases hs : 0 ≤ clock l t
    · have he : (fun y ↦ zeroBefore u (clock l t, y)) = fun y ↦ u (clock l t, y) := by
        funext y; exact zeroBefore_eq_of_nonneg u hs
      simp only [spatialDivergence, spatialDerivative, he]
      change (l * l) * spatialDivergence u (clock l t) (l • x) = 0
      rw [hc.divergence_free _ ⟨hs, clock_lt_one hl0 ht.2⟩, mul_zero]
    · have he : (fun y ↦ zeroBefore u (clock l t, y)) = fun _ ↦ 0 := by
        funext y; exact zeroBefore_eq_zero_of_neg u (lt_of_not_ge hs)
      simp [spatialDivergence, spatialDerivative, he]

end NavierStokesR3.ParabolicScaling
