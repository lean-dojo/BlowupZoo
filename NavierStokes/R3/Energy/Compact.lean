/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Analysis.Periodic.Uniqueness
import NavierStokes.R3.Integration.Compact.TimeIntegral
import NavierStokes.R3.Energy.ScalarBound
import NavierStokes.R3.Energy.CompactForceBound
import PDE.Analysis.Calculus.IntegrationByParts.CompactSupport
import PDE.FDeriv.PartialDeriv.Support
import PDE.Analysis.Integration.InnerProductByParts
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Energy of compactly supported fields on Euclidean three-space

For a smooth solution whose spatial slices have compact support, integration by parts on `ℝ³` gives
the energy identity `d/dt ∫|u|² = -2 ∫|∇u|² + 2 ∫ f · u`: the transport and pressure terms integrate
to zero and the Laplacian gives the dissipation. This is the starting point of the energy bound of
Lemma 10.4. All integrals are Lebesgue integrals, with compact support supplying integrability. The
integrations by parts are LeanPDE's `PDE.Analysis.integral_mul_partialDeriv_eq_neg` and
`PDE.Analysis.integral_inner_laplacian_eq_neg_sum`.

## Main definitions

* `l2Sq`: the squared spatial `L²` norm.
* `dissipation`: the dissipation `∑ᵢ ∫ ‖∂ᵢu‖²`.

## Main results

* `integral_laplacian_energy`: `∫ ⟪u, Δu⟫ = -∑ᵢ ∫ ‖∂ᵢu‖²` for compactly supported slices.
* `energy_balance`: the forced energy balance on `ℝ³`.
* `uniform_finite_energy`: a uniform kinetic energy bound before time one.

## Implementation notes

For `uniform_finite_energy` we bound the forcing term by Young's inequality (`force_work_le`) and
close with an integrating factor (`ScalarEnergyBound.forced_gronwall_uniform`) instead of the
square-root argument of Lemma 10.4. The resulting bound, `e` times a bound for `‖f(s)‖₂²`, is
cruder but is all `CandidateProperties` asks for; the sharp bound (10.13) is
`candidate_energy_dissipation_le`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 10.3: equation (10.14) and the energy bound of Lemma 10.4.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology BigOperators ContDiff InnerProductSpace

namespace NavierStokesR3.CompactEnergy

open NavierStokes.ProblemStatement
open NavierStokes.PeriodicUniqueness
open PDE (contDiff_top_partialDeriv fderiv_apply_eq_sum_smul_partialDeriv partialDeriv_apply)

/-- The pointwise inner product with a compactly supported field has compact support. -/
private theorem compact_inner_left {f g : ℝ^3 → ℝ^3} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ ⟪f x, g x⟫_ℝ) := by
  apply hf.mono
  intro x hx
  contrapose hx
  simp only [mem_support, not_not] at hx ⊢
  rw [hx, inner_zero_left]

/-- The squared norm of a compactly supported field has compact support. -/
theorem compact_norm_sq {f : ℝ^3 → ℝ^3} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ ‖f x‖ ^ 2) := by
  exact hf.comp_left (g := fun v : ℝ^3 ↦ ‖v‖ ^ 2) (by simp)

/-- The squared norm of a continuous compactly supported field is integrable. -/
theorem integrable_norm_sq {f : ℝ^3 → ℝ^3} (hf : Continuous f)
    (hcf : HasCompactSupport f) : Integrable (fun x ↦ ‖f x‖ ^ 2) :=
  (hf.norm.pow 2).integrable_of_hasCompactSupport (compact_norm_sq hcf)

/-- Each component of a compactly supported field has compact support. -/
theorem compact_component {f : ℝ^3 → ℝ^3} (hf : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (fun x ↦ f x i) :=
  hf.comp_left (g := fun v : ℝ^3 ↦ v i) rfl

/-- The inner product of continuous fields, one compactly supported, is integrable. -/
theorem integrable_inner_left {f g : ℝ^3 → ℝ^3} (hf : Continuous f)
    (hg : Continuous g) (hcf : HasCompactSupport f) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) :=
  (hf.inner hg).integrable_of_hasCompactSupport (compact_inner_left hcf)

/-- Integration against a compactly supported vector field transfers a
directional derivative to its divergence. -/
theorem integral_fderiv_apply {f : ℝ^3 → ℝ} {v : ℝ^3 → ℝ^3}
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v) (hcv : HasCompactSupport v) :
    (∫ x, fderiv ℝ f x (v x)) =
      -(∫ x, f x * ∑ i : Fin 3, ∂[i] v x i) := by
  have hleft : (fun x ↦ fderiv ℝ f x (v x)) =
      (fun x ↦ ∑ i : Fin 3, v x i * ∂[i] f x) := by
    funext x
    exact fderiv_apply_eq_sum_smul_partialDeriv f x (v x)
  have hright : (fun x ↦ f x * ∑ i : Fin 3, ∂[i] v x i) =
      (fun x ↦ ∑ i : Fin 3, f x * ∂[i] v x i) := by
    funext x
    exact Finset.mul_sum _ _ _
  have hIl (i : Fin 3) : Integrable (fun x ↦ v x i * ∂[i] f x) :=
    Continuous.integrable_of_hasCompactSupport
      ((component_contDiff hv i).continuous.mul (contDiff_top_partialDeriv hf).continuous)
      (compact_component hcv i).mul_right
  have hIr (i : Fin 3) : Integrable (fun x ↦ f x * ∂[i] v x i) :=
    Continuous.integrable_of_hasCompactSupport
      (hf.continuous.mul (component_contDiff (contDiff_top_partialDeriv hv) i).continuous)
      (compact_component (hcv.partialDeriv i) i).mul_left
  rw [hleft, hright, integral_finsetSum _ (fun i _ ↦ hIl i),
    integral_finsetSum _ (fun i _ ↦ hIr i), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [partialDeriv_apply i i (hv.differentiable (by simp) _), mul_comm] using
    PDE.Analysis.integral_mul_partialDeriv_eq_neg i ((component_contDiff hv i).of_le (by simp))
      (hf.of_le (by simp)) (compact_component hcv i)

/-- `∫ Df · v = 0` for a compactly supported divergence-free field `v`. -/
private theorem integral_fderiv_apply_zero {f : ℝ^3 → ℝ} {v : ℝ^3 → ℝ^3}
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v) (hcv : HasCompactSupport v)
    (hdiv : ∀ x, (∑ i : Fin 3, ∂[i] v x i) = 0) :
    (∫ x, fderiv ℝ f x (v x)) = 0 := by
  rw [integral_fderiv_apply hf hv hcv]
  simp only [hdiv, mul_zero, integral_zero, neg_zero]

/-- `∫ ⟪u, Δu⟫ = -∑ᵢ ∫ ‖∂ᵢu‖²` for compactly supported slices. -/
theorem integral_laplacian_energy {u : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ u (t, x)))
    (hcu : HasCompactSupport (fun x : ℝ^3 ↦ u (t, x))) :
    (∫ x, ⟪u (t, x), spatialLaplacian u t x⟫_ℝ) =
      -(∑ i : Fin 3, ∫ x, ‖∂[i] (fun y ↦ u (t, y)) x‖ ^ 2) :=
  PDE.Analysis.integral_inner_laplacian_eq_neg_sum (hu.of_le (by simp)) hcu

/-- The full squared spatial L2 norm with ordinary Euclidean volume. -/
def l2Sq (u : VelocityField) (t : ℝ) : ℝ := ∫ x : ℝ^3, ‖u (t, x)‖ ^ 2

/-- The formal time derivative of the energy, `∫ 2⟪u, ∂ₜu⟫`. -/
def energyRate (u : VelocityField) (t : ℝ) : ℝ :=
  ∫ x : ℝ^3, 2 * ⟪u (t, x), temporalDerivative u t x⟫_ℝ

/-- Young's inequality `2 ∫ ⟪u, f⟫ ≤ ‖u‖² + ‖f‖²` bounds the forcing term of the energy
balance. -/
theorem force_work_le {u f : VelocityField} {t : ℝ}
    (hu : Continuous (fun x : ℝ^3 ↦ u (t, x)))
    (hf : Continuous (fun x : ℝ^3 ↦ f (t, x)))
    (hcu : HasCompactSupport (fun x : ℝ^3 ↦ u (t, x)))
    (hfi : Integrable (fun x : ℝ^3 ↦ ‖f (t, x)‖ ^ 2)) :
    2 * (∫ x, ⟪u (t, x), f (t, x)⟫_ℝ) ≤ l2Sq u t + l2Sq f t := by
  have hui := integrable_norm_sq hu hcu
  have hip := integrable_inner_left hu hf hcu
  rw [← integral_const_mul]
  unfold l2Sq
  rw [← integral_add hui hfi]
  apply integral_mono (hip.const_mul 2) (hui.add hfi)
  intro x
  have hi := (le_abs_self ⟪u (t, x), f (t, x)⟫_ℝ).trans
    (abs_real_inner_le_norm (u (t, x)) (f (t, x)))
  dsimp only [Pi.add_apply] at *
  nlinarith [sq_nonneg (‖u (t, x)‖ - ‖f (t, x)‖)]

/-- The dissipation `∑ᵢ ∫ ‖∂ᵢu‖²`. -/
def dissipation (u : VelocityField) (t : ℝ) : ℝ :=
  ∑ i : Fin 3, ∫ x : ℝ^3, ‖∂[i] (fun y ↦ u (t, y)) x‖ ^ 2

/-- The dissipation is nonnegative. -/
theorem dissipation_nonneg (u : VelocityField) (t : ℝ) : 0 ≤ dissipation u t :=
  Finset.sum_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _))

/-- The exact forced Navier–Stokes energy balance on all of Euclidean space. -/
theorem energy_balance {u f : VelocityField} {p : PressureField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ u (t, x)))
    (hp : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ p (t, x)))
    (hf : Continuous (fun x : ℝ^3 ↦ f (t, x)))
    (hcu : HasCompactSupport (fun x : ℝ^3 ↦ u (t, x)))
    (hdiv : ∀ x, spatialDivergence u t x = 0)
    (hNS : ∀ x, navierStokesResidual u p t x = f (t, x)) :
    energyRate u t = -2 * dissipation u t + 2 * ∫ x, ⟪u (t, x), f (t, x)⟫_ℝ := by
  have hL := (hu.inner ℝ (spatialLaplacian_contDiff hu)).continuous
  have hN :=
    (hu.inner ℝ ((hu.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply hu)).continuous
  have hP := (hu.inner ℝ (pressureGradient_contDiff hp)).continuous
  have hF : Continuous (fun x : ℝ^3 ↦ ⟪u (t, x), f (t, x)⟫_ℝ) := hu.continuous.inner hf
  have hiL : Integrable (fun x ↦ ⟪u (t, x), spatialLaplacian u t x⟫_ℝ) :=
    hL.integrable_of_hasCompactSupport (compact_inner_left hcu)
  have hiN : Integrable (fun x ↦ ⟪u (t, x), advection u t x⟫_ℝ) :=
    hN.integrable_of_hasCompactSupport (compact_inner_left hcu)
  have hiP : Integrable (fun x ↦ ⟪u (t, x), pressureGradient p t x⟫_ℝ) :=
    hP.integrable_of_hasCompactSupport (compact_inner_left hcu)
  have hiF : Integrable (fun x ↦ ⟪u (t, x), f (t, x)⟫_ℝ) :=
    hF.integrable_of_hasCompactSupport (compact_inner_left hcu)
  have hiLN : Integrable (fun x ↦ ⟪u (t, x), spatialLaplacian u t x⟫_ℝ -
      ⟪u (t, x), advection u t x⟫_ℝ) := hiL.sub hiN
  have hiLNP : Integrable (fun x ↦ ⟪u (t, x), spatialLaplacian u t x⟫_ℝ -
      ⟪u (t, x), advection u t x⟫_ℝ - ⟪u (t, x), pressureGradient p t x⟫_ℝ) := hiLN.sub hiP
  have hEq : (fun x ↦ ⟪u (t, x), temporalDerivative u t x⟫_ℝ) =
      (fun x ↦ ⟪u (t, x), spatialLaplacian u t x⟫_ℝ -
        ⟪u (t, x), advection u t x⟫_ℝ - ⟪u (t, x), pressureGradient p t x⟫_ℝ +
        ⟪u (t, x), f (t, x)⟫_ℝ) := by
    funext x
    have heq : temporalDerivative u t x =
        spatialLaplacian u t x - advection u t x - pressureGradient p t x + f (t, x) := by
      have h := hNS x
      unfold navierStokesResidual at h
      rw [← h]
      abel
    rw [heq]
    simp only [inner_add_right, inner_sub_right]
  unfold energyRate
  rw [integral_const_mul, hEq,
    integral_add hiLNP hiF,
    integral_sub hiLN hiP, integral_sub hiL hiN,
    integral_laplacian_energy hu hcu]
  -- The pressure term is `∫ Dp · u` and the transport term is `½ ∫ D|u|² · u`; both vanish
  -- because `u` is divergence free.
  have hpressure : (∫ x, ⟪u (t, x), pressureGradient p t x⟫_ℝ) = 0 := by
    simp only [inner_pressureGradient]
    exact integral_fderiv_apply_zero hp hu hcu hdiv
  have htransport : (∫ x, ⟪u (t, x), advection u t x⟫_ℝ) = 0 := by
    have h := integral_fderiv_apply_zero (hu.norm_sq ℝ) hu hcu hdiv
    have hfun : (fun x ↦ fderiv ℝ (fun y ↦ ‖u (t, y)‖ ^ 2) x (u (t, x))) =
        (fun x ↦ 2 * ⟪u (t, x), advection u t x⟫_ℝ) := funext fun x ↦ fderiv_normsq hu x _
    rw [hfun, integral_const_mul] at h
    linarith
  rw [hpressure, htransport]
  simp only [sub_zero, dissipation]
  ring

/-- A slice with closed support in a compact set has compact support. -/
theorem slice_compact {u : VelocityField} {K : Set ℝ^3}
    (hK : IsCompact K) {t : ℝ} (hsupp : tsupport (fun x ↦ u (t, x)) ⊆ K) :
    HasCompactSupport (fun x ↦ u (t, x)) :=
  hK.of_isClosed_subset (isClosed_tsupport _) hsupp

/-- A slice with closed support in `K` vanishes off `K`. -/
theorem zero_outside {u : VelocityField} {K : Set ℝ^3} {t : ℝ}
    (hsupp : tsupport (fun x ↦ u (t, x)) ⊆ K) {x : ℝ^3} (hx : x ∉ K) :
    u (t, x) = 0 :=
  image_eq_zero_of_notMem_tsupport (f := fun y ↦ u (t, y)) (fun h ↦ hx (hsupp h))

/-- The energy of a field smooth on a slab, with slices supported in a fixed compact set, is
continuous in time. -/
theorem l2Sq_continuousOn {a b : ℝ} {u : VelocityField} {K : Set ℝ^3}
    (hK : IsCompact K) (hu : ContDiffOn ℝ ∞ u (slab a b))
    (hsupp : ∀ t ∈ Icc a b, tsupport (fun x ↦ u (t, x)) ⊆ K) :
    ContinuousOn (l2Sq u) (Icc a b) := by
  have hF : ContinuousOn (fun z : SpaceTime ↦ ‖u z‖ ^ 2) (Icc a b ×ˢ univ) :=
    (hu.norm_sq ℝ).continuousOn
  apply CompactTimeIntegral.continuousOn_integral hK hF
  intro t ht x hx
  rw [zero_outside (hsupp t ht) hx]
  simp

/-- Differentiation under the ordinary whole-space energy integral follows
from joint smoothness and fixed compact spatial support. -/
theorem energy_hasDerivAt {a b t : ℝ} {u : VelocityField} {K : Set ℝ^3}
    (hK : IsCompact K) (hu : ContDiffOn ℝ ∞ u (slab a b))
    (hsupp : ∀ r ∈ Icc a b, tsupport (fun x ↦ u (r, x)) ⊆ K)
    (ht : t ∈ Ioo a b) : HasDerivAt (l2Sq u) (energyRate u t) t := by
  have hF : ContDiffOn ℝ 1 (fun z : SpaceTime ↦ ‖u z‖ ^ 2) (Icc a b ×ˢ univ) :=
    (hu.norm_sq ℝ).of_le (by simp)
  refine CompactTimeIntegral.hasDerivAt_integral_of_contDiffOn_of_hasDerivAt hK hF ?_ ht ?_
  · intro r hr x hx
    rw [zero_outside (hsupp r hr) hx]
    simp
  · intro x
    exact energy_density_derivative (time_differentiable_at_interior hu ht x)

/-- A smooth compact force yields one uniform bound for the kinetic energy
before time one. The proof includes square integrability at every time, then
uses the PDE-derived energy inequality and a scalar integrating factor. -/
theorem uniform_finite_energy {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}
    (hK : IsCompact K)
    (hu : ContDiffOn ℝ ∞ u preSingularDomain)
    (hp : ContDiffOn ℝ ∞ p preSingularDomain)
    (hsupp : ∀ t ∈ Ico (0 : ℝ) 1, tsupport (fun x ↦ u (t, x)) ⊆ K)
    (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f)
    (hinitial : ∀ x : ℝ^3, u (0, x) = 0)
    (hdiv : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, spatialDivergence u t x = 0)
    (hNS : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, navierStokesResidual u p t x = f (t, x)) :
    ProblemStatement.UniformFiniteEnergy (Ico (0 : ℝ) 1) u := by
  obtain ⟨C, hC, hforce⟩ := CompactForceBound.exists_uniform_l2sq_bound hf.continuous hcf
  refine ⟨(1 / 2 : ℝ) * (C * Real.exp 1),
    mul_nonneg (by norm_num) (mul_nonneg hC (Real.exp_pos _).le), ?_⟩
  intro t ht
  have hsub : slab 0 t ⊆ preSingularDomain := by
    intro z hz
    exact ⟨⟨hz.1.1, lt_of_le_of_lt hz.1.2 ht.2⟩, hz.2⟩
  have huT := hu.mono hsub
  have hpT := hp.mono hsub
  have hsuppT : ∀ r ∈ Icc (0 : ℝ) t, tsupport (fun x ↦ u (r, x)) ⊆ K := by
    intro r hr
    exact hsupp r ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
  have hzero : l2Sq u 0 = 0 := by simp [l2Sq, hinitial]
  have hbound : l2Sq u t ≤ C * Real.exp 1 := by
    apply ScalarEnergyBound.forced_gronwall_uniform ht.1 ht.2.le hC
      (l2Sq_continuousOn hK huT hsuppT) hzero
      (fun r hr ↦ energy_hasDerivAt hK huT hsuppT hr) _ t ⟨ht.1, le_rfl⟩
    intro r hr
    have hrT : r ∈ Icc (0 : ℝ) t := ⟨hr.1.le, hr.2.le⟩
    have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ht.2⟩
    have hrf := hforce r ⟨hr.1.le, hr1.2.le⟩
    have hur := huT.contDiff_prodMk_right hrT
    have hfr : Continuous (fun x : ℝ^3 ↦ f (r, x)) :=
      hf.continuous.comp (continuous_const.prodMk continuous_id)
    have hcur := slice_compact hK (hsuppT r hrT)
    have hyoung := force_work_le hur.continuous hfr hcur hrf.1
    rw [energy_balance hur (hpT.contDiff_prodMk_right hrT) hfr hcur (hdiv r hr1) (hNS r hr1)]
    have hfC : l2Sq f r ≤ C := hrf.2
    linarith [dissipation_nonneg u r]
  refine ⟨integrable_norm_sq (huT.contDiff_prodMk_right ⟨ht.1, le_rfl⟩).continuous
    (slice_compact hK (hsupp t ht)), ?_⟩
  exact mul_le_mul_of_nonneg_left hbound (by norm_num)

end NavierStokesR3.CompactEnergy
