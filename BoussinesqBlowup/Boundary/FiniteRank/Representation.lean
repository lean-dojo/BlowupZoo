/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.Split

/-!
# Separated representations of the approximate solutions

## Motivation

When do the two hypotheses of the split theorem hold, and when does the functional `c_ω` commute
with the Duhamel integrals of the modes? This module proves both from a separated representation
of the vorticity of the approximate solutions (step 2 of the outline, the finite-rank split; the
formula for `c_ω(ω̂₂)` is used in step 3; question `bb-steps`).

## The idea

The approximate space-time solutions of Part II, Section 3 are finite combinations of fixed
spatial functions with scalar coefficients in time: corrected spline snapshots interpolated by
piecewise cubic polynomials in time, and the analytic correction fields multiplied by the
solutions of the correction ODE. For such a separated representation
`ω̂_m(τ) = ∑_k φ_{m k}(τ) G_{m k}` the Duhamel integral is again a finite combination of the
`G_{m k}`, with the scalar integrals `∫₀ᵗ a(s) φ_{m k}(t - s) ds` as coefficients. So every linear
functional commutes with it by linearity alone: no integral in space is exchanged with an
integral in time. The only analytic input is for `c_ω`, an integral over the quadrant against the
kernel `f_*(y) = y₁ y₂ / |y|⁴` (`strainKernel`): it is additive on functions `G` for which `f_* G`
is integrable there.

The kernels `K_{l m}(τ) = ℓ_l(ω̂_m(τ))` of the Volterra system of the split are then the
combinations `∑_k φ_{m k}(τ) ℓ_l(G_{m k})`. They are measurable and bounded on every `[0, T]` as
the coefficients are, and they have the jumps of the coefficients at the stopping time.

## Main results

* `FiniteRankData.SeparatedVorticity`: a separated representation of the vorticity components of
  the approximate solutions, with time coefficients measurable and bounded on every `[0, T]` and
  spatial functions `G_{m k}` with `f_* G_{m k}` integrable on the quadrant (definition).
* `strainAtOrigin_sum_smul`, `strainAtOrigin_sub`, `FiniteRankData.linearFunctional_sum_smul`:
  `c_ω` and the functionals of the modes are linear on functions whose strain integrands are
  integrable (all such functions).
* `FiniteRankData.SeparatedVorticity.hasVolterraKernel`: a separated representation gives
  `FiniteRankData.HasVolterraKernel` (all finite-rank data with a separated representation).
* `FiniteRankData.SeparatedVorticity.admitsSplitOn`: with the continuity of the functionals of `W`
  and the integrability of `f_* ω(t)` on the quadrant it gives `FiniteRankData.AdmitsSplitOn`
  (all perturbations `W` and all sets `S` of nonnegative times with these two properties).
* `FiniteRankData.SeparatedVorticity.hasDerivWithJump_kernel`: if the time coefficients of a mode
  are integrals of their derivatives with a jump at its stopping time, so are its kernels (all
  modes and functionals).
* `FiniteRankData.SeparatedVorticity.strainAtOrigin_duhamelSum` and
  `FiniteRankData.SeparatedVorticity.strainAtOrigin_finiteRankPart`: `c_ω` of a Duhamel sum, and
  of the finite-rank part, is the sum of the scalar Duhamel integrals of the kernels `c_ω(ω̂_m)`,
  the identity behind the ODE of `c_ω` in Part I (5.74)-(5.77) (all coefficients continuous on
  `[0, t]`).

## Relations

The two hypotheses `FiniteRankData.HasVolterraKernel` and `FiniteRankData.AdmitsSplitOn`, the
kernels `FiniteRankData.kernel` and the integrability lemma
`FiniteRankData.intervalIntegrable_mul_kernel` are from `FiniteRank/Split.lean`. The jumps are
combined with `PDE.Analysis.Evolution.hasDerivWithJump_sum_smul` of PDEAtlas.
`strainAtOrigin_finiteRankPart` is `strainAtOrigin_duhamelSum` for the coefficients of the split.

`FiniteRank/JetEvolution.lean` builds a `SeparatedVorticity` from the separated representation of
the bundle (`FiniteRankData.SeparatedSolution.toSeparatedVorticity`).
`Stability/FiniteRankStability.lean` uses `hasVolterraKernel` for the split, and
`FiniteRank/WellPosedSplit.lean` uses `admitsSplitOn` for the perturbation of a solution.
`Stability/StrainComponents.lean` uses `kernel_eq`, `hasDerivWithJump_kernel` and
`strainAtOrigin_finiteRankPart` for the strain functional of the finite-rank part, and
`Stability/StrainOde.lean` uses `hasVolterraKernel`. For 3D Euler,
`EulerBlowup/Boundary/Stability/StrainScalars.lean` uses `strainAtOrigin_duhamelSum`. Only this
module uses `FiniteRankData.linearFunctional_sum_smul` and `duhamel_omega_eq`.

## What stays open

The separated representation is a hypothesis: the integrability of `f_* G_{m k}` and the bounds
of the time coefficients are fields of `FiniteRankData.SeparatedVorticity`, not proved here for
any data. The continuity in time of the functionals of `W` and the integrability of `f_* ω(t)`
are hypotheses of `admitsSplitOn`. The time derivative of `c_ω(ω̂₂)` is not in this module.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set PDE.Analysis.Evolution
open scoped Interval

set_option linter.missingDocs true

/-- `c_ω` of a finite combination of functions whose strain integrands are integrable. -/
theorem strainAtOrigin_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (G : ι → ℝ^2 → ℝ)
    (h : ∀ k ∈ s, IntegrableOn (fun y ↦ strainKernel y * G k y) quadrant) :
    strainAtOrigin (∑ k ∈ s, c k • G k) = ∑ k ∈ s, c k * strainAtOrigin (G k) := by
  have hpt : (fun y ↦ strainKernel y * (∑ k ∈ s, c k • G k) y) =
      fun y ↦ ∑ k ∈ s, c k * (strainKernel y * G k y) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  unfold strainAtOrigin
  rw [hpt, integral_finsetSum _ fun k hk ↦ (h k hk).const_mul (c k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]
  ring

/-- `c_ω` is additive on functions whose strain integrands are integrable. -/
theorem strainAtOrigin_sub {f g : ℝ^2 → ℝ}
    (hf : IntegrableOn (fun y ↦ strainKernel y * f y) quadrant)
    (hg : IntegrableOn (fun y ↦ strainKernel y * g y) quadrant) :
    strainAtOrigin (f - g) = strainAtOrigin f - strainAtOrigin g := by
  have hpt : (fun y ↦ strainKernel y * (f - g) y) =
      fun y ↦ strainKernel y * f y - strainKernel y * g y := by
    funext y
    simp [mul_sub]
  unfold strainAtOrigin
  rw [hpt, integral_sub hf hg]
  ring

namespace FiniteRankData

variable (D : FiniteRankData)

/-- The linear functionals of the modes on finite combinations of functions whose strain
integrands are integrable. -/
theorem linearFunctional_sum_smul (l : Option (Fin D.approx.rank)) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (G : ι → ℝ^2 → ℝ)
    (h : ∀ k ∈ s, IntegrableOn (fun y ↦ strainKernel y * G k y) quadrant) :
    D.linearFunctional l (∑ k ∈ s, c k • G k) = ∑ k ∈ s, c k * D.linearFunctional l (G k) := by
  rcases l with _ | i
  · exact strainAtOrigin_sum_smul s c G h
  · simp [linearFunctional, map_sum, map_smul]

/-- A separated representation `ω̂_m(τ) = ∑_{k < N_m} φ_{m k}(τ) G_{m k}` of the vorticity
components of the approximate solutions, with locally bounded measurable time coefficients and
spatial functions whose strain integrands `f_* G_{m k}` are integrable on the quadrant. -/
structure SeparatedVorticity where
  /-- The number of spatial functions of each mode. -/
  size : D.Mode → ℕ
  /-- The time coefficients `φ_{m k}`. -/
  coeff : ∀ m, Fin (size m) → ℝ → ℝ
  /-- The spatial functions `G_{m k}`. -/
  field : ∀ m, Fin (size m) → ℝ^2 → ℝ
  /-- The representation. -/
  omega_eq : ∀ m τ, (D.solution m τ).omega = ∑ k, coeff m k τ • field m k
  /-- The coefficients are a.e. strongly measurable on every `[0, T]`. -/
  aestronglyMeasurable_coeff : ∀ m k T,
    AEStronglyMeasurable (coeff m k) (volume.restrict (Icc 0 T))
  /-- The coefficients are bounded on every `[0, T]`. -/
  bounded_coeff : ∀ m k T, ∃ M, ∀ s ∈ Icc 0 T, |coeff m k s| ≤ M
  /-- The strain integrands of the spatial functions are integrable on the quadrant. -/
  integrableOn_strain : ∀ m k, IntegrableOn (fun y ↦ strainKernel y * field m k y) quadrant

namespace SeparatedVorticity

variable {D}

/-- With a separated representation the scalar kernel is `K_{lm}(τ) = ∑_k φ_{mk}(τ) ℓ_l(G_{mk})`:
the linear functional passes through the finite sum, because the strain integrands are integrable.
-/
theorem kernel_eq (R : D.SeparatedVorticity) (l : Option (Fin D.approx.rank)) (m : D.Mode) (τ : ℝ) :
    D.kernel l m τ = ∑ k, R.coeff m k τ * D.linearFunctional l (R.field m k) := by
  rw [kernel, R.omega_eq]
  exact D.linearFunctional_sum_smul l _ _ _ fun k _ ↦ R.integrableOn_strain m k

/-- The vorticity component of a Duhamel term of a mode is the finite combination of the spatial
functions with the scalar Duhamel integrals of the coefficients. -/
theorem duhamel_omega_eq (R : D.SeparatedVorticity) {a : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ContinuousOn a (Icc 0 t))
    (m : D.Mode) :
    (duhamel a (D.solution m) t).omega =
      ∑ k, (∫ s in 0..t, a s * R.coeff m k (t - s)) • R.field m k := by
  funext x
  have hint : ∀ k, IntervalIntegrable (fun s ↦ a s * R.coeff m k (t - s)) volume 0 t := fun k ↦
    intervalIntegrable_mul_kernel ht (R.aestronglyMeasurable_coeff m k t)
      (R.bounded_coeff m k t) ha
  change (∫ s in 0..t, a s * (D.solution m (t - s)).omega x) = _
  simp only [R.omega_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  simp_rw [← mul_assoc]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ (hint k).mul_const (R.field m k x)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← intervalIntegral.integral_mul_const]

/-- With a separated representation, the strain integrand `f_* ω` of the vorticity `ω` of a Duhamel
term of a mode is integrable on the quadrant, for a coefficient that is continuous on `[0, t]`. -/
theorem integrableOn_strain_duhamel (R : D.SeparatedVorticity) {a : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ContinuousOn a (Icc 0 t)) (m : D.Mode) :
    IntegrableOn (fun y ↦ strainKernel y * (duhamel a (D.solution m) t).omega y) quadrant := by
  rw [R.duhamel_omega_eq ht ha m]
  have : (fun y ↦ strainKernel y *
      (∑ k, (∫ s in 0..t, a s * R.coeff m k (t - s)) • R.field m k) y) =
      fun y ↦ ∑ k, (∫ s in 0..t, a s * R.coeff m k (t - s)) *
        (strainKernel y * R.field m k y) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [this]
  exact integrable_finsetSum _ fun k _ ↦ (R.integrableOn_strain m k).const_mul _

/-- **A separated representation gives the Volterra kernel hypothesis.** The split theorem
`exists_finiteRank_split` asks for it. Proof: the kernels are finite combinations of the time
coefficients (`kernel_eq`), so they are measurable and bounded as the coefficients are; a
functional commutes with the Duhamel integral of a mode because that integral is a finite
combination of the spatial functions (`duhamel_omega_eq`). -/
theorem hasVolterraKernel (R : D.SeparatedVorticity) : D.HasVolterraKernel where
  aestronglyMeasurable_kernel l m T := by
    have : D.kernel l m = fun τ ↦ ∑ k, R.coeff m k τ * D.linearFunctional l (R.field m k) :=
      funext (R.kernel_eq l m)
    rw [this]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (R.aestronglyMeasurable_coeff m k T).mul_const _
  bounded_kernel l m T := by
    choose M hM using fun k ↦ R.bounded_coeff m k T
    refine ⟨∑ k, M k * |D.linearFunctional l (R.field m k)|, fun s hs ↦ ?_⟩
    rw [R.kernel_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM k s hs) (abs_nonneg _)
  linearFunctional_duhamel l m a t ht ha := by
    rw [R.duhamel_omega_eq ht ha m,
      D.linearFunctional_sum_smul l _ _ _ fun k _ ↦ R.integrableOn_strain m k]
    simp_rw [R.kernel_eq, Finset.mul_sum, ← mul_assoc]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (intervalIntegrable_mul_kernel ht (R.aestronglyMeasurable_coeff m k t)
        (R.bounded_coeff m k t) ha).mul_const (D.linearFunctional l (R.field m k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_mul_const]

/-- **A separated representation gives the admissibility of `W`**, given the continuity of the
functionals of `W` and the integrability of `f_* ω(t)` on the quadrant for `t ∈ S`. This is the
second hypothesis of the split theorem. Proof: for `c_ω` the additivity on `W` minus Duhamel
integrals is `strainAtOrigin_sub`, with the integrability of the strain integrands of the
Duhamel terms; for the functionals of the velocity approximation it is linearity. -/
theorem admitsSplitOn (R : D.SeparatedVorticity) {P : FrozenProfile}
    {W : ℝ → PerturbationState} {S : Set ℝ} (hS : ∀ t ∈ S, 0 ≤ t)
    (hlin : ∀ l, ContinuousOn (fun t ↦ D.linearFunctional l (W t).omega) S)
    (hnl : ∀ k : Fin 2, ContinuousOn (fun t ↦ P.nonlinearFunctional (W t) k.castSucc) S)
    (hW : ∀ t ∈ S, IntegrableOn (fun y ↦ strainKernel y * (W t).omega y) quadrant) :
    D.AdmitsSplitOn P W S where
  continuousOn_linearFunctional := hlin
  continuousOn_nonlinearFunctional := hnl
  linearFunctional_sub_sum l t ht a ha := by
    rcases l with _ | i
    · have hterm : ∀ m ∈ Finset.univ, IntegrableOn
          (fun y ↦ strainKernel y * (duhamel (a m) (D.solution m) t).omega y) quadrant :=
        fun m _ ↦ R.integrableOn_strain_duhamel (hS t ht) (ha m) m
      have hsum := strainAtOrigin_sum_smul Finset.univ (fun _ ↦ 1)
        (fun m ↦ (duhamel (a m) (D.solution m) t).omega) hterm
      simp only [one_smul, one_mul] at hsum
      have hint : IntegrableOn (fun y ↦ strainKernel y *
          (∑ m, (duhamel (a m) (D.solution m) t).omega) y) quadrant := by
        have : (fun y ↦ strainKernel y * (∑ m, (duhamel (a m) (D.solution m) t).omega) y) =
            fun y ↦ ∑ m, strainKernel y * (duhamel (a m) (D.solution m) t).omega y := by
          funext y
          rw [Finset.sum_apply, Finset.mul_sum]
        rw [this]
        exact integrable_finsetSum _ hterm
      change strainAtOrigin _ = strainAtOrigin _ - ∑ m, strainAtOrigin _
      rw [strainAtOrigin_sub (hW t ht) hint, hsum]
    · simp [linearFunctional, map_sub, map_sum]

/-- If the time coefficients of a mode are primitives with jumps at its stopping time, so are the
kernels of the mode, with the derivatives and jumps combined through the functionals of the
spatial functions. The ODE of `c_ω` uses it for the kernels `c_ω(ω̂_m)`. Proof: the kernel is a
finite combination of the coefficients, and `hasDerivWithJump_sum_smul` of PDEAtlas. -/
theorem hasDerivWithJump_kernel (R : D.SeparatedVorticity) (l : Option (Fin D.approx.rank))
    (m : D.Mode) {φ' : Fin (R.size m) → ℝ → ℝ} {J : Fin (R.size m) → ℝ}
    (h : ∀ k, HasDerivWithJump (R.coeff m k) (φ' k) (D.stoppingTime m) (J k)) :
    HasDerivWithJump (D.kernel l m)
      (fun τ ↦ ∑ k, D.linearFunctional l (R.field m k) • φ' k τ) (D.stoppingTime m)
      (∑ k, D.linearFunctional l (R.field m k) • J k) := by
  have hk : D.kernel l m = fun τ ↦ ∑ k, D.linearFunctional l (R.field m k) • R.coeff m k τ :=
    funext fun τ ↦ by
      rw [R.kernel_eq]
      simp [mul_comm]
  rw [hk]
  exact hasDerivWithJump_sum_smul _ _ fun k _ ↦ h k

/-- The strain `c_ω` of a Duhamel sum `∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds` with coefficients
continuous on `[0, t]` is the sum of the scalar Duhamel integrals
`∑_m ∫₀ᵗ a_m(s) c_ω(ω̂_m(t - s)) ds`. It turns the strain of the finite-rank part into scalar
integrals in time. Proof: `c_ω` is additive over the modes because each Duhamel term has an
integrable strain integrand, and it commutes with each Duhamel integral by `hasVolterraKernel`. -/
theorem strainAtOrigin_duhamelSum (R : D.SeparatedVorticity) {a : D.Mode → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) :
    strainAtOrigin (D.duhamelSum a t).omega =
      ∑ m, ∫ s in 0..t, a m s * D.kernel none m (t - s) := by
  rw [FiniteRankData.duhamelSum, PerturbationState.sum_omega]
  have hsum := strainAtOrigin_sum_smul Finset.univ (fun _ ↦ 1)
    (fun m ↦ (duhamel (a m) (D.solution m) t).omega)
    fun m _ ↦ R.integrableOn_strain_duhamel ht (hc m) m
  simp only [one_smul, one_mul] at hsum
  rw [hsum]
  exact Finset.sum_congr rfl fun m _ ↦
    R.hasVolterraKernel.linearFunctional_duhamel none m _ t ht (hc m)

/-- The strain `c_ω(ω̂₂(t))` of the finite-rank part is the sum of the scalar Duhamel integrals
`∑_m ∫₀ᵗ a_m(s) c_ω(ω̂_m(t - s)) ds`, Part I (5.74)-(5.77). It is `strainAtOrigin_duhamelSum`
for the coefficients of the split. -/
theorem strainAtOrigin_finiteRankPart (R : D.SeparatedVorticity) {P : FrozenProfile}
    {W₁ W : ℝ → PerturbationState} {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (W s) m) (Icc 0 t)) :
    strainAtOrigin (finiteRankPart P D W₁ W t).omega =
      ∑ m, ∫ s in 0..t, D.coefficient P (W₁ s) (W s) m * D.kernel none m (t - s) :=
  R.strainAtOrigin_duhamelSum ht hc

end SeparatedVorticity

end FiniteRankData

end Boussinesq.BoundaryBlowup
