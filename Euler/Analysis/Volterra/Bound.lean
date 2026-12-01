/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Euler.Analysis.Volterra.FixedPoint

/-!
# A priori bounds for singular Volterra equations

Let `k ≥ 0` be integrable on `(0, T]`; it may be singular at zero. A nonnegative continuous `y`
with `y(t) ≤ a + γ ∫₀ᵗ k(r) y(t - r) dr` on `[0, T]` satisfies `y(t) ≤ 2 a exp(λ t)` as soon as
`γ ∫₀ᵀ k(r) exp(-λ r) dr ≤ 1/2`, and such a `λ ≥ 0` exists for every `γ`. Hence a mild solution
`u(t) = a(t) + ∫₀ᵗ K(r) F(t - r, u(t - r)) dr` with `‖K(r)‖ ≤ k(r)` whose nonlinearity grows at
most linearly along it, `‖F(t, u(t))‖ ≤ α + γ ‖u(t)‖`, has `‖u‖ ≤ 2 (‖a‖ + α ∫₀ᵀ k) exp(λ T)`.
For the heat kernel, with `k(r) = 1 + C_ν r^{-1/2}`, this bounds the viscous correction of §3.6 one
Sobolev order above its energy estimate, which takes the place of heat maximal regularity there.

## Main results

* `exists_decay`: the damped mass `∫₀ᵀ k(r) exp(-λ r) dr` is at most any `ε > 0` for some `λ ≥ 0`.
* `scalar_bound`: the scalar inequality above.
* `mild_norm_le`: the bound for mild solutions.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
-/

public section

noncomputable section

namespace Euler.VolterraConvolution

open MeasureTheory Set Filter
open scoped Topology

/-- For `k` integrable on `(0, T]` and `ε > 0` there is `λ ≥ 0` with
`∫₀ᵀ k(r) exp(-λ r) dr ≤ ε`. -/
theorem exists_decay {T : ℝ} {k : ℝ → ℝ} (hk : IntegrableOn k (Ioc 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam : ℝ, 0 ≤ lam ∧ ∫ r in Ioc 0 T, k r * Real.exp (-(lam * r)) ≤ ε := by
  have h : Tendsto (fun n : ℕ ↦ ∫ r in Ioc 0 T, k r * Real.exp (-((n : ℝ) * r))) atTop
      (𝓝 (∫ _r in Ioc 0 T, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun r ↦ ‖k r‖)
    · intro n
      exact hk.aestronglyMeasurable.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable
    · exact hk.norm
    · intro n
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with r hr
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) hr.1.le)))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with r hr
      have he : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * r))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const hr.1)
      simpa only [mul_zero] using he.const_mul (k r)
  rw [integral_zero] at h
  obtain ⟨n, hn⟩ := (h.eventually (Iic_mem_nhds hε)).exists
  exact ⟨n, Nat.cast_nonneg n, hn⟩

/-- **Singular Grönwall bound.** Let `k ≥ 0` be integrable on `(0, T]` and `y ≥ 0` continuous with
`y(t) ≤ a + γ ∫₀ᵗ k(r) y(t - r) dr` on `[0, T]`. If `γ ∫₀ᵀ k(r) exp(-λ r) dr ≤ 1/2` with `λ ≥ 0`,
then `y(t) ≤ 2 a exp(λ t)` on `[0, T]`. -/
theorem scalar_bound {T : ℝ} (hT : 0 ≤ T) {k y : ℝ → ℝ} (hk : IntegrableOn k (Ioc 0 T))
    (hk0 : ∀ r ∈ Ioc 0 T, 0 ≤ k r) (hy : Continuous y) (hy0 : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    {a γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hsmall : γ * ∫ r in Ioc 0 T, k r * Real.exp (-(lam * r)) ≤ 1 / 2)
    (hineq : ∀ t ∈ Icc 0 T, y t ≤ a + γ * ∫ r in Ioc 0 t, k r * y (t - r))
    {t : ℝ} (ht : t ∈ Icc 0 T) : y t ≤ 2 * a * Real.exp (lam * t) := by
  have hexp : Continuous (fun r : ℝ ↦ Real.exp (-(lam * r))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
    (hy.mul hexp).continuousOn
  have hle : ∀ r ∈ Icc 0 T, y r ≤ y s * Real.exp (-(lam * s)) * Real.exp (lam * r) := by
    intro r hr
    have h : y r * Real.exp (-(lam * r)) ≤ y s * Real.exp (-(lam * s)) := hmax hr
    calc y r = y r * Real.exp (-(lam * r)) * Real.exp (lam * r) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ y s * Real.exp (-(lam * s)) * Real.exp (lam * r) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  have hsT : Ioc 0 s ⊆ Ioc 0 T := Ioc_subset_Ioc_right hs.2
  have hdamp : IntegrableOn (fun r ↦ k r * Real.exp (-(lam * r))) (Ioc 0 T) :=
    hk.mul_continuousOn_of_subset hexp.continuousOn measurableSet_Ioc isCompact_Icc
      Ioc_subset_Icc_self
  have hconv : IntegrableOn (fun r ↦ k r * y (s - r)) (Ioc 0 s) :=
    (hk.mono_set hsT).mul_continuousOn_of_subset
      (hy.comp (continuous_const.sub continuous_id)).continuousOn measurableSet_Ioc isCompact_Icc
      Ioc_subset_Icc_self
  have hI : ∫ r in Ioc 0 s, k r * y (s - r) ≤
      y s * ∫ r in Ioc 0 T, k r * Real.exp (-(lam * r)) := by
    calc ∫ r in Ioc 0 s, k r * y (s - r)
        ≤ ∫ r in Ioc 0 s, y s * (k r * Real.exp (-(lam * r))) := by
          apply setIntegral_mono_on hconv ((hdamp.mono_set hsT).const_mul _) measurableSet_Ioc
          intro r hr
          have h := hle (s - r) ⟨sub_nonneg.mpr hr.2, (sub_le_self s hr.1.le).trans hs.2⟩
          have he : -(lam * s) + lam * (s - r) = -(lam * r) := by ring
          rw [mul_assoc, ← Real.exp_add, he] at h
          calc k r * y (s - r) ≤ k r * (y s * Real.exp (-(lam * r))) :=
                mul_le_mul_of_nonneg_left h (hk0 r (hsT hr))
            _ = y s * (k r * Real.exp (-(lam * r))) := by ring
      _ = y s * ∫ r in Ioc 0 s, k r * Real.exp (-(lam * r)) := integral_const_mul _ _
      _ ≤ y s * ∫ r in Ioc 0 T, k r * Real.exp (-(lam * r)) := by
          apply mul_le_mul_of_nonneg_left _ (hy0 s hs)
          apply setIntegral_mono_set hdamp ?_ hsT.eventuallySubset
          filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with r hr
          exact mul_nonneg (hk0 r hr) (Real.exp_pos _).le
  have h2 : y s ≤ 2 * a := by
    have h3 : γ * ∫ r in Ioc 0 s, k r * y (s - r) ≤ y s / 2 := by
      calc γ * ∫ r in Ioc 0 s, k r * y (s - r)
          ≤ γ * (y s * ∫ r in Ioc 0 T, k r * Real.exp (-(lam * r))) :=
            mul_le_mul_of_nonneg_left hI hγ
        _ = y s * (γ * ∫ r in Ioc 0 T, k r * Real.exp (-(lam * r))) := by ring
        _ ≤ y s * (1 / 2) := mul_le_mul_of_nonneg_left hsmall (hy0 s hs)
        _ = y s / 2 := by ring
    have h1 := hineq s hs
    linarith
  calc y t ≤ y s * Real.exp (-(lam * s)) * Real.exp (lam * t) := hle t ht
    _ ≤ 2 * a * Real.exp (lam * t) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact (mul_le_of_le_one_right (hy0 s hs)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam hs.1)))).trans h2

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : ℝ) (hT : 0 ≤ T) (K : ℝ → Y →L[ℝ] X) (k : ℝ → ℝ)
variable (hK : ContinuousOn (fun p : ℝ × Y ↦ K p.1 p.2) (Ioi 0 ×ˢ (univ : Set Y)))
variable (hk : IntegrableOn k (Ioc 0 T)) (hk0 : ∀ r ∈ Ioc 0 T, 0 ≤ k r)
variable (hbound : ∀ r ∈ Ioc 0 T, ∀ y, ‖K r y‖ ≤ k r * ‖y‖)

include hK hk hk0 hbound in
/-- A mild solution `u(t) = a(t) + ∫₀ᵗ K(r) F(t - r, u(t - r)) dr` whose nonlinearity grows at most
linearly along it, `‖F(t, u(t))‖ ≤ α + γ ‖u(t)‖`, satisfies
`‖u‖ ≤ 2 (‖a‖ + α ∫₀ᵀ k) exp(λ T)` whenever `γ ∫₀ᵀ k(r) exp(-λ r) dr ≤ 1/2` and `λ ≥ 0`. -/
theorem mild_norm_le (a : C(Icc (0 : ℝ) T, X)) (F : Icc (0 : ℝ) T → X → Y)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × X ↦ F p.1 p.2)) (u : C(Icc (0 : ℝ) T, X))
    (hu : ∀ t : Icc (0 : ℝ) T, u t = a t + ∫ r in (0 : ℝ)..t.val,
      K r (F (projIcc 0 T hT (t.val - r)) (u (projIcc 0 T hT (t.val - r)))))
    (α γ lam : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hgrow : ∀ t, ‖F t (u t)‖ ≤ α + γ * ‖u t‖)
    (hsmall : γ * ∫ r in Ioc 0 T, k r * Real.exp (-(lam * r)) ≤ 1 / 2) :
    ‖u‖ ≤ 2 * (‖a‖ + α * kernelMass T k) * Real.exp (lam * T) := by
  let f := pathNonlinearity T F hF u
  let y : ℝ → ℝ := fun t ↦ ‖extendPath T hT u t‖
  have hy : Continuous y := (extendPath_continuous T hT u).norm
  have hmass : 0 ≤ kernelMass T k := kernelMass_nonneg T k hk0
  have hbase : 0 ≤ ‖a‖ + α * kernelMass T k := add_nonneg (norm_nonneg a) (mul_nonneg hα hmass)
  have hineq : ∀ t ∈ Icc 0 T,
      y t ≤ (‖a‖ + α * kernelMass T k) + γ * ∫ r in Ioc 0 t, k r * y (t - r) := by
    intro t ht
    have htT : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have hcausal : IntegrableOn (causalIntegrand T hT K f ⟨t, ht⟩) (Ioc 0 T) :=
      causalIntegrand_integrable T hT K k hK hk hk0 hbound f ⟨t, ht⟩
    have hint : IntegrableOn (fun r ↦ K r (extendPath T hT f (t - r))) (Ioc 0 t) :=
      (hcausal.mono_set htT).congr_fun
        (fun r hr ↦ by simp only [causalIntegrand, indicator, mem_Iic, hr.2, ite_true])
        measurableSet_Ioc
    have hkt : IntegrableOn k (Ioc 0 t) := hk.mono_set htT
    have hky : IntegrableOn (fun r ↦ k r * y (t - r)) (Ioc 0 t) :=
      hkt.mul_continuousOn_of_subset (hy.comp (continuous_const.sub continuous_id)).continuousOn
        measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
    have hpt : ∀ r ∈ Ioc 0 t,
        ‖K r (extendPath T hT f (t - r))‖ ≤ α * k r + γ * (k r * y (t - r)) := by
      intro r hr
      calc ‖K r (extendPath T hT f (t - r))‖
          ≤ k r * ‖extendPath T hT f (t - r)‖ := hbound r (htT hr) _
        _ ≤ k r * (α + γ * y (t - r)) :=
            mul_le_mul_of_nonneg_left (hgrow _) (hk0 r (htT hr))
        _ = α * k r + γ * (k r * y (t - r)) := by ring
    have hval : u ⟨t, ht⟩ = a ⟨t, ht⟩ + ∫ r in Ioc 0 t, K r (extendPath T hT f (t - r)) := by
      have h := hu ⟨t, ht⟩
      rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (⟨t, ht⟩ : Icc (0 : ℝ) T).val from ht.1)]
        at h
      exact h
    have hyt : y t = ‖u ⟨t, ht⟩‖ := by
      change ‖u (projIcc 0 T hT t)‖ = _
      rw [projIcc_of_mem hT ht]
    have hm : ∫ r in Ioc 0 t, k r ≤ kernelMass T k :=
      setIntegral_mono_set hk (ae_restrict_of_forall_mem measurableSet_Ioc hk0) htT.eventuallySubset
    rw [hyt, hval]
    calc ‖a ⟨t, ht⟩ + ∫ r in Ioc 0 t, K r (extendPath T hT f (t - r))‖
        ≤ ‖a‖ + ∫ r in Ioc 0 t, ‖K r (extendPath T hT f (t - r))‖ :=
          (norm_add_le _ _).trans
            (add_le_add (a.norm_coe_le_norm _) (norm_integral_le_integral_norm _))
      _ ≤ ‖a‖ + ∫ r in Ioc 0 t, (α * k r + γ * (k r * y (t - r))) :=
          add_le_add le_rfl (setIntegral_mono_on hint.norm
            ((hkt.const_mul α).add (hky.const_mul γ)) measurableSet_Ioc hpt)
      _ = ‖a‖ + α * (∫ r in Ioc 0 t, k r) + γ * ∫ r in Ioc 0 t, k r * y (t - r) := by
          rw [integral_add (hkt.const_mul α) (hky.const_mul γ), integral_const_mul,
            integral_const_mul]
          ring
      _ ≤ (‖a‖ + α * kernelMass T k) + γ * ∫ r in Ioc 0 t, k r * y (t - r) := by
          have h := mul_le_mul_of_nonneg_left hm hα
          linarith
  apply (ContinuousMap.norm_le _
    (mul_nonneg (mul_nonneg zero_le_two hbase) (Real.exp_pos _).le)).mpr
  intro t
  have h := scalar_bound hT hk hk0 hy (fun r _ ↦ norm_nonneg _) hγ hlam hsmall hineq t.property
  have hyt : y t.val = ‖u t‖ := by
    change ‖u (projIcc 0 T hT t.val)‖ = _
    rw [projIcc_of_mem hT t.property]
  rw [hyt] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hlam))
    (mul_nonneg zero_le_two hbase))

end Euler.VolterraConvolution
