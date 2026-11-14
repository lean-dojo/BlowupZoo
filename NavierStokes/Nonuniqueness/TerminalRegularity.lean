/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalCutoffSmoothness
public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalVelocitySmoothness
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Smoothness of the physical velocity up to time one

The physical velocity of the ancient family is smooth on `(0, 1) × ℝ³`
(`contDiffAt_physicalVelocity_of_coefficients`). The smoothness extends to the closed end
`t = 1`: the velocity is smooth on `(0, 1] × ℝ³`, with one-sided derivatives at `t = 1`
(`contDiffOn_physicalVelocity_Ioc`).

The profile part `t^{-1/2} Ũ(x / √t)` and the cutoff part `-e^{tΔ} w` are smooth at all positive
times. For the correction part `u_cor(t) = t^{-1/2} U_cor(log t, x / √t)`:

* the physical cutoff field and the physical profile are smooth paths at all positive times, so
  the cutoff forcing path and the linear coefficient path are smooth on `(0, ∞)`;
* the equation `∂ₜ u_cor = Δ u_cor + Π g` holds on `(0, 1)` and its right side is continuous on
  `(0, 1]`, so `u_cor` has a one-sided derivative at `t = 1`, and the time bootstrap runs on
  `(0, 1]`: `u_cor` is `Cʲ` on `(0, 1]` in vector `Hᵐ⁺¹` for every `j` and every `m` with
  `3 < 2m`;
* for each finite order `r`, a `Cʳ` path on `(0, 1]` agrees there with a `Cʳ` path on an open
  interval `(0, 1 + δ)`, `δ` depending on `r` (`ContDiffOn.exists_extension_Ioc`, a reflection
  across `t = 1`), whose classical representative is jointly `Cʳ`; on `(0, 1] × ℝ³` it is the
  correction part.

## Implementation notes

The paper proves smoothness for positive times by a bootstrap in the Duhamel formula (Section 2.2)
and does not treat the closed end `t = 1` separately; the one-sided time bootstrap and the
reflection above are ours, needed because the statement asks for smoothness on `(0, 1] × ℝ³`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v2](https://arxiv.org/abs/2509.25116v2).
  Theorem 1, smoothness for positive times, from the conclusion of its proof in Section 2.2.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Analysis.Evolution
open NavierStokes.SobolevConvection NavierStokes.Selfsimilar
open scoped NNReal ENNReal Sobolev

/-! ### Extension past the right end of a half-open interval -/

namespace ContDiffOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The reflected extension: `v t` for `t ≤ b`, and `∑ᵢ cᵢ v(b - lᵢ (t - b))` for `t > b`. -/
private noncomputable def glue (b : ℝ) {N : ℕ} (c l : Fin N → ℝ) (v : ℝ → E) (t : ℝ) : E :=
  if t ≤ b then v t else ∑ i, c i • v (b - l i * (t - b))

variable {a b δ : ℝ} {N : ℕ} {c l : Fin N → ℝ} {v : ℝ → E}

/-- Up to `b` the extension is the function itself. -/
private theorem glue_of_le {t : ℝ} (ht : t ≤ b) : glue b c l v t = v t := ite_eq_left ht

/-- Beyond `b` the extension is the reflected sum. -/
private theorem glue_of_lt {t : ℝ} (ht : b < t) :
    glue b c l v t = ∑ i, c i • v (b - l i * (t - b)) := ite_eq_right (not_le.mpr ht)

/-- With coefficients of sum one, the extension is the reflected sum on `[b, ∞)`. -/
private theorem glue_eq_of_le (hc : ∑ i, c i = 1) {t : ℝ} (ht : b ≤ t) :
    glue b c l v t = ∑ i, c i • v (b - l i * (t - b)) := by
  rcases ht.lt_or_eq with h | rfl
  · exact glue_of_lt h
  · rw [glue_of_le le_rfl, sub_self]
    simp only [mul_zero, sub_zero]
    rw [← Finset.sum_smul, hc, one_smul]

/-- The reflected points of `[b, b + δ)` lie in `(a, b]`. -/
private theorem reflect_mem_Ioc (hl : ∀ i, 0 < l i) (hδ : ∀ i, l i * δ < b - a) {t : ℝ}
    (ht : t ∈ Ico b (b + δ)) (i : Fin N) : b - l i * (t - b) ∈ Ioc a b := by
  constructor
  · have : l i * (t - b) < l i * δ := mul_lt_mul_of_pos_left (by linarith [ht.2]) (hl i)
    linarith [hδ i]
  · have : 0 ≤ l i * (t - b) := mul_nonneg (hl i).le (by linarith [ht.1])
    linarith

/-- The reflected points of `(b, b + δ)` lie in `(a, b)`. -/
private theorem reflect_mem_Ioo (hl : ∀ i, 0 < l i) (hδ : ∀ i, l i * δ < b - a) {t : ℝ}
    (ht : t ∈ Ioo b (b + δ)) (i : Fin N) : b - l i * (t - b) ∈ Ioo a b := by
  refine ⟨(reflect_mem_Ioc hl hδ ⟨ht.1.le, ht.2⟩ i).1, ?_⟩
  have : 0 < l i * (t - b) := mul_pos (hl i) (by linarith [ht.1])
  linarith

/-- The reflection `t ↦ b - l (t - b)` has derivative `-l`. -/
private theorem hasDerivAt_reflect (l t : ℝ) : HasDerivAt (fun s ↦ b - l * (s - b)) (-l) t := by
  simpa using (((hasDerivAt_id t).sub_const b).const_mul l).const_sub b

/-- A function continuous on `(a, b]` has a continuous extension on `(a, b + δ)`. -/
private theorem continuousOn_glue (hab : a < b) (hl : ∀ i, 0 < l i)
    (hδ : ∀ i, l i * δ < b - a) (hc : ∑ i, c i = 1) (hv : ContinuousOn v (Ioc a b)) :
    ContinuousOn (glue b c l v) (Ioo a (b + δ)) := by
  have hR : ContinuousOn (fun s ↦ ∑ i, c i • v (b - l i * (s - b))) (Ico b (b + δ)) := by
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.smul ?_
    refine hv.comp (by fun_prop) fun s hs ↦ reflect_mem_Ioc hl hδ hs i
  intro t ht
  apply ContinuousAt.continuousWithinAt
  rcases lt_trichotomy t b with htb | rfl | htb
  · refine (hv.continuousAt (Ioc_mem_nhds ht.1 htb)).congr ?_
    filter_upwards [Iio_mem_nhds htb] with s hs
    exact (glue_of_le hs.le).symm
  · have h₁ : ContinuousWithinAt (glue t c l v) (Iic t) t :=
      ((hv t ⟨hab, le_rfl⟩).mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE hab)).congr
        (fun s hs ↦ glue_of_le hs) (glue_of_le le_rfl)
    have h₂ : ContinuousWithinAt (glue t c l v) (Ici t) t :=
      ((hR t ⟨le_rfl, by linarith [ht.2]⟩).mono_of_mem_nhdsWithin
        (Ico_mem_nhdsGE (by linarith [ht.2]))).congr (fun s hs ↦ glue_eq_of_le hc hs)
        (glue_eq_of_le hc le_rfl)
    have h := h₁.union h₂
    rwa [Iic_union_Ici, continuousWithinAt_univ] at h
  · refine (hR.continuousAt (Ico_mem_nhds htb ht.2)).congr ?_
    filter_upwards [Ioi_mem_nhds htb] with s hs
    exact (glue_of_lt hs).symm

/-- The extension of a function differentiable on `(a, b]` has, at every point of
`(a, b + δ)`, the derivative given by the extension of `derivWithin v (Ioc a b)` with the
coefficients `cᵢ (-lᵢ)`. -/
private theorem hasDerivAt_glue (hab : a < b) (hl : ∀ i, 0 < l i)
    (hδ : ∀ i, l i * δ < b - a) (hc₀ : ∑ i, c i = 1) (hc₁ : ∑ i, c i * (-l i) = 1)
    (hv : DifferentiableOn ℝ v (Ioc a b)) {t : ℝ} (ht : t ∈ Ioo a (b + δ)) :
    HasDerivAt (glue b c l v)
      (glue b (fun i ↦ c i * (-l i)) l (derivWithin v (Ioc a b)) t) t := by
  rcases lt_trichotomy t b with htb | rfl | htb
  · rw [glue_of_le htb.le]
    refine ((hv t ⟨ht.1, htb.le⟩).hasDerivWithinAt.hasDerivAt
      (Ioc_mem_nhds ht.1 htb)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds htb] with s hs
    exact glue_of_le hs.le
  · have hvb : HasDerivWithinAt v (derivWithin v (Ioc a t) t) (Iic t) t :=
      (hv t ⟨hab, le_rfl⟩).hasDerivWithinAt.mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE hab)
    have h₁ : HasDerivWithinAt (glue t c l v) (derivWithin v (Ioc a t) t) (Iic t) t :=
      hvb.congr (fun s hs ↦ glue_of_le hs) (glue_of_le le_rfl)
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        HasDerivWithinAt (fun s ↦ c i • v (t - l i * (s - t)))
          ((c i * (-l i)) • derivWithin v (Ioc a t) t) (Ici t) t := by
      intro i _
      have hg : HasDerivWithinAt (fun s ↦ t - l i * (s - t)) (-l i) (Ici t) t :=
        (hasDerivAt_reflect (l i) t).hasDerivWithinAt
      have hd : HasDerivWithinAt v (derivWithin v (Ioc a t) t) (Iic t)
          (t - l i * (t - t)) := by simpa using hvb
      have h := (hd.scomp t hg fun s hs ↦ ?_).const_smul (c i)
      · rw [smul_smul] at h
        exact h
      · have : 0 ≤ l i * (s - t) := mul_nonneg (hl i).le (by linarith [mem_Ici.mp hs])
        simp only [mem_Iic]
        linarith
    have h₂ : HasDerivWithinAt (glue t c l v) (derivWithin v (Ioc a t) t) (Ici t) t := by
      have h := HasDerivWithinAt.fun_sum hterm
      rw [← Finset.sum_smul, hc₁, one_smul] at h
      exact h.congr (fun s hs ↦ glue_eq_of_le hc₀ hs) (glue_eq_of_le hc₀ le_rfl)
    have h := h₁.union h₂
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
    rwa [glue_of_le le_rfl]
  · rw [glue_of_lt htb]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        HasDerivAt (fun s ↦ c i • v (b - l i * (s - b)))
          ((c i * (-l i)) • derivWithin v (Ioc a b) (b - l i * (t - b))) t := by
      intro i _
      have hs := reflect_mem_Ioo hl hδ ⟨htb, ht.2⟩ i
      have hd : HasDerivAt v (derivWithin v (Ioc a b) (b - l i * (t - b)))
          (b - l i * (t - b)) :=
        (hv _ ⟨hs.1, hs.2.le⟩).hasDerivWithinAt.hasDerivAt (Ioc_mem_nhds hs.1 hs.2)
      have h := (hd.scomp t (hasDerivAt_reflect (l i) t)).const_smul (c i)
      rw [smul_smul] at h
      exact h
    refine (HasDerivAt.fun_sum hterm).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds htb] with s hs
    exact glue_of_lt hs

/-- **The reflected extension is `Cʳ`.** If `v` is `Cʳ` on `(a, b]` and the coefficients
satisfy the moment conditions `∑ᵢ cᵢ (-lᵢ)ᵏ = 1` for `k ≤ r`, the extension is `Cʳ` on
`(a, b + δ)`. -/
private theorem contDiffOn_glue (hab : a < b) (hl : ∀ i, 0 < l i)
    (hδ : ∀ i, l i * δ < b - a) :
    ∀ (r : ℕ) (v : ℝ → E) (c : Fin N → ℝ), ContDiffOn ℝ r v (Ioc a b) →
      (∀ k ≤ r, ∑ i, c i * (-l i) ^ k = 1) → ContDiffOn ℝ r (glue b c l v) (Ioo a (b + δ)) := by
  intro r
  induction r with
  | zero =>
    intro v c hv hc
    rw [Nat.cast_zero, contDiffOn_zero] at hv ⊢
    exact continuousOn_glue hab hl hδ (by simpa using hc 0 le_rfl) hv
  | succ r ih =>
    intro v c hv hc
    have hv₁ : DifferentiableOn ℝ v (Ioc a b) :=
      hv.differentiableOn (by simp)
    have hc₀ : ∑ i, c i = 1 := by simpa using hc 0 (Nat.zero_le _)
    have hc₁ : ∑ i, c i * (-l i) = 1 := by simpa using hc 1 (by omega)
    have hd := fun t (ht : t ∈ Ioo a (b + δ)) ↦ hasDerivAt_glue hab hl hδ hc₀ hc₁ hv₁ ht
    rw [show ((r + 1 : ℕ) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hv' : ContDiffOn ℝ r (derivWithin v (Ioc a b)) (Ioc a b) :=
      hv.derivWithin (uniqueDiffOn_Ioc a b) (by norm_cast)
    have hc' : ∀ k ≤ r, ∑ i, (c i * (-l i)) * (-l i) ^ k = 1 := by
      intro k hk
      rw [← hc (k + 1) (by omega)]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    exact (ih _ _ hv' hc').congr fun t ht ↦ (hd t ht).deriv

/-- Coefficients for the reflection with nodes `1, …, N`: `∑ᵢ cᵢ (-(i + 1))ᵏ = 1` for
`k < N`, by invertibility of the Vandermonde matrix. -/
private theorem exists_reflection_coefficients (N : ℕ) :
    ∃ c : Fin N → ℝ, ∀ k : Fin N, ∑ i, c i * (-((i : ℝ) + 1)) ^ (k : ℕ) = 1 := by
  let M := Matrix.vandermonde fun i : Fin N ↦ -((i : ℝ) + 1)
  have hinj : Function.Injective fun i : Fin N ↦ -((i : ℝ) + 1) := by
    intro i j h
    simp only [neg_inj, add_left_inj, Nat.cast_inj] at h
    exact Fin.ext h
  have hdet : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
  refine ⟨Matrix.vecMul (fun _ ↦ (1 : ℝ)) M⁻¹, fun k ↦ ?_⟩
  have h : Matrix.vecMul (Matrix.vecMul (fun _ ↦ (1 : ℝ)) M⁻¹) M = fun _ ↦ 1 := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M hdet, Matrix.vecMul_one]
  have hk := congrFun h k
  simp only [Matrix.vecMul, dotProduct, M, Matrix.vandermonde_apply] at hk
  exact hk

end ContDiffOn

/-- **Extension past the right end.** A function that is `Cʳ` on `(a, b]` agrees on `(a, b]`
with a function that is `Cʳ` on `(a, b + δ)` for some `δ > 0`. -/
theorem ContDiffOn.exists_extension_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E} {a b : ℝ} (hab : a < b) {r : ℕ} (hv : ContDiffOn ℝ r v (Set.Ioc a b)) :
    ∃ δ > 0, ∃ w : ℝ → E, ContDiffOn ℝ r w (Set.Ioo a (b + δ)) ∧ Set.EqOn w v (Set.Ioc a b) := by
  let l : Fin (r + 1) → ℝ := fun i ↦ (i : ℝ) + 1
  have hl : ∀ i, 0 < l i := fun i ↦ by positivity
  set δ := (b - a) / (r + 2) with hδdef
  have hr2 : (0 : ℝ) < r + 2 := by positivity
  have hδ0 : 0 < δ := div_pos (by linarith) hr2
  have hδ : ∀ i, l i * δ < b - a := by
    intro i
    have hi : l i ≤ r + 1 := by
      have : (i : ℕ) + 1 ≤ r + 1 := i.isLt
      simp only [l]
      exact_mod_cast this
    calc l i * δ ≤ (r + 1) * δ := mul_le_mul_of_nonneg_right hi hδ0.le
      _ < (r + 2) * δ := mul_lt_mul_of_pos_right (by linarith) hδ0
      _ = b - a := by rw [hδdef]; field_simp
  obtain ⟨c, hc⟩ := ContDiffOn.exists_reflection_coefficients (r + 1)
  refine ⟨δ, hδ0, ContDiffOn.glue b c l v,
    ContDiffOn.contDiffOn_glue hab hl hδ r v c hv fun k hk ↦ hc ⟨k, by omega⟩,
    fun t ht ↦ ContDiffOn.glue_of_le ht.2⟩

namespace NavierStokes.Nonuniqueness

set_option linter.missingDocs true

/-! ### The field and coefficient paths at all positive times -/

namespace UnstableProfile

variable (D : UnstableProfile) {R : ℝ}

/-- The physical cutoff field is a smooth path at all positive times in `W^{k,r}`, for an
exponent `r ≥ 4` with `H³(ℝ³) ⊂ Lʳ`. -/
theorem contDiffOn_physicalCutoffSobolev_Ioi (hR : 0 < R) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr : 4 ≤ r)
    (hq : ∀ U : W^{3,2}(ℝ^3), MemLp (baseRepresentative U) r (domainMeasure 3 univ)) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffSobolev D R k hr) (Ioi 0) := by
  let _ : NormedSpace ℝ (Fin 3 → W^{k,r}(ℝ^3)) := Pi.normedSpace
  refine (contDiffOn_const.add ((vectorHilbertEmbeddingCLM k hq).contDiff.comp_contDiffOn
    (D.contDiffOn_cutoffIncrement hR (k + 3)))).neg.congr
    fun t ht ↦ D.physicalCutoffSobolev_eq hR hr hq k ht

/-- The physical factor composed with the logarithm is smooth at positive times. -/
theorem contDiffOn_physicalFactor_log_Ioi :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ physicalFactor (Real.log t)) (Ioi 0) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) physicalFactor :=
    Real.contDiff_exp.comp ((contDiff_id.div_const 2).neg)
  exact hf.comp_contDiffOn (Real.contDiffOn_log.mono fun t ht ↦ ne_of_gt ht)

/-- The physical profile is a smooth path at all positive times in every `W^{k,∞}`. -/
theorem contDiffOn_physicalProfileWkTop_Ioi (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (physicalProfileWkTop D k) (Ioi 0) := by
  let _ : NormedSpace ℝ (Fin 3 → W^{k,∞}(ℝ^3)) := Pi.normedSpace
  have h := (D.contDiffOn_top_profileIncrement (three_lt_two_mul_add_three k)).comp
    contDiffOn_physicalFactor_log_Ioi fun t _ ↦ physicalFactor_pos (Real.log t)
  refine (contDiffOn_const.add
    ((vectorHilbertEmbeddingCLM k memLp_top_baseRepresentative_three).contDiff.comp_contDiffOn
      h)).congr fun t _ ↦ D.physicalProfileWkTop_eq k t

/-- The physical profile is a smooth path at all positive times in every `W^{k,4}`. -/
theorem contDiffOn_physicalProfileWkFour_Ioi (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (physicalProfileWkFour D k) (Ioi 0) := by
  let _ : NormedSpace ℝ (Fin 3 → W^{k,4}(ℝ^3)) := Pi.normedSpace
  have h := (D.contDiffOn_top_profileIncrement (three_lt_two_mul_add_three k)).comp
    contDiffOn_physicalFactor_log_Ioi fun t _ ↦ physicalFactor_pos (Real.log t)
  refine (contDiffOn_const.add
    ((vectorHilbertEmbeddingCLM k memLp_four_baseRepresentative_three).contDiff.comp_contDiffOn
      h)).congr fun t _ ↦ D.physicalProfileWkFour_eq k t

end UnstableProfile

section Paths

variable {D : UnstableProfile} {R s : ℝ}

/-- The linear coefficient path is smooth at all positive times. -/
theorem contDiffOn_physicalCoefficient_Ioi (hR : 0 < R) (m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (physicalCoefficient D R m) (Ioi 0) := by
  let _ : NormedSpace ℝ (Fin 3 → W^{m + 1 + 1,∞}(ℝ^3)) := Pi.normedSpace
  let _ : NormedSpace ℝ (Fin 3 → W^{m + 1,∞}(ℝ^3)) := Pi.normedSpace
  let _ : NormedSpace ℝ (Fin 3 → Fin 3 → W^{m + 1,∞}(ℝ^3)) := Pi.normedSpace
  have hcut := D.contDiffOn_physicalCutoffSobolev_Ioi hR le_top
    memLp_top_baseRepresentative_three (m + 2)
  have hprof := D.contDiffOn_physicalProfileWkTop_Ioi (m + 2)
  have h₁ : ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ profileTransport (m + 1)
      (physicalCutoffSobolev D R (m + 2) le_top t)) (Ioi 0) :=
    (profileTransportCLM (n := 3) (m + 1)).contDiff.comp_contDiffOn hcut
  have h₂ : ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ profileConvection (m + 1)
      (physicalProfileWkTop D (m + 2) t)) (Ioi 0) :=
    ((velocityTransportCLM (n := 3) (m + 1)).contDiff.comp_contDiffOn
      ((profileVelocity (n := 3) (m + 1)).contDiff.comp_contDiffOn hprof)).add
      ((stretchingCLM (n := 3) (m + 1)).contDiff.comp_contDiffOn
        ((profileGradient (n := 3) (m + 1)).contDiff.comp_contDiffOn hprof))
  exact (h₁.sub h₂).congr fun t ht ↦ physicalCoefficient_eq ht

/-- The cutoff forcing path is smooth at all positive times. -/
theorem contDiffOn_physicalCutoffForcing_Ioi (hR : 0 < R) (m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffForcing D R m) (Ioi 0) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  let _ : NormedSpace ℝ (Fin 3 → W^{m + 1,4}(ℝ^3)) := Pi.normedSpace
  let _ : NormedSpace ℝ (Fin 3 → W^{m + 1 + 1,4}(ℝ^3)) := Pi.normedSpace
  have hcut := fun k ↦ D.contDiffOn_physicalCutoffSobolev_Ioi hR le_rfl
    memLp_four_baseRepresentative_three k
  have hprof := D.contDiffOn_physicalProfileWkFour_Ioi
  have hL := (lebesgueConvection (n := 3) (m + 1)).isBoundedBilinearMap.contDiff
    (n := (⊤ : ℕ∞))
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ -leraySobolev 3 (m + 1)
      (lebesgueConvection (m + 1) (physicalCutoffSobolev D R (m + 1) le_rfl t)
          (physicalCutoffSobolev D R (m + 2) le_rfl t) +
        lebesgueConvection (m + 1) (physicalProfileWkFour D (m + 1) t)
          (physicalCutoffSobolev D R (m + 2) le_rfl t) +
        lebesgueConvection (m + 1) (physicalCutoffSobolev D R (m + 1) le_rfl t)
          (physicalProfileWkFour D (m + 2) t))) (Ioi 0) :=
    ((leraySobolev 3 (m + 1)).contDiff.comp_contDiffOn
      (((hL.comp_contDiffOn ((hcut (m + 1)).prodMk (hcut (m + 2)))).add
        (hL.comp_contDiffOn ((hprof (m + 1)).prodMk (hcut (m + 2))))).add
        (hL.comp_contDiffOn ((hcut (m + 1)).prodMk (hprof (m + 2)))))).neg
  exact h.congr fun t ht ↦ physicalCutoffForcing_eq ht

/-! ### The correction on `(0, 1]` -/

/-- **The equation of the correction up to time one.** Above the threshold radius and for
`s ∈ [0, 1]`, at every `t ∈ (0, 1]` the physical correction in vector `Hᵐ⁺¹` has the derivative
`Δ u_cor(t) + Π g(t)` within `(0, 1]`; at `t = 1` it is a one-sided derivative, the limit of the
derivatives on `(0, 1)`. -/
theorem hasDerivWithinAt_physicalCorrection_Ioc (hR : D.ancientThreshold ≤ R)
    (hs : s ∈ Icc (0 : ℝ) 1) {m : ℕ} (hm : (3 : ℝ) < 2 * m) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    HasDerivWithinAt (physicalCorrection D R s m hm)
      (vectorLaplacian 3 (m + 1) (physicalCorrection D R s (m + 2)
          (three_lt_two_mul_succ (three_lt_two_mul_succ hm)) t) +
        leraySobolev 3 (m + 1) (physicalForcing D R s m hm t)) (Ioc 0 1) t := by
  set F : ℝ → VectorH 3 (m + 1) := fun τ ↦ vectorLaplacian 3 (m + 1)
    (physicalCorrection D R s (m + 2) (three_lt_two_mul_succ (three_lt_two_mul_succ hm)) τ) +
      leraySobolev 3 (m + 1) (physicalForcing D R s m hm τ) with hF
  have hFc : ContinuousOn F (Ioc 0 1) :=
    ((vectorLaplacian 3 (m + 1)).continuous.comp_continuousOn
      (continuousOn_physicalCorrection hR hs (m + 2) _)).add
      ((leraySobolev 3 (m + 1)).continuous.comp_continuousOn
        (continuousOn_physicalForcing hR hs m hm))
  have hd : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt (physicalCorrection D R s m hm) (F τ) τ :=
    fun τ hτ ↦ hasDerivAt_physicalCorrection hR hs hm hτ
  rcases ht.2.lt_or_eq with h1 | rfl
  · exact (hd t ⟨ht.1, h1⟩).hasDerivWithinAt
  · have hdiff : DifferentiableOn ℝ (physicalCorrection D R s m hm) (Ioo 0 1) :=
      fun τ hτ ↦ (hd τ hτ).differentiableAt.differentiableWithinAt
    have hlim : ContinuousWithinAt (physicalCorrection D R s m hm) (Ioo 0 1) 1 :=
      ((continuousOn_physicalCorrection hR hs m hm) 1 ⟨one_pos, le_rfl⟩).mono
        Ioo_subset_Ioc_self
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT one_pos
    have hlim' : Tendsto (fun τ ↦ deriv (physicalCorrection D R s m hm) τ) (𝓝[<] 1)
        (𝓝 (F 1)) := by
      have h₁ : Tendsto F (𝓝[<] 1) (𝓝 (F 1)) :=
        (hFc 1 ⟨one_pos, le_rfl⟩).tendsto.mono_left
          (nhdsWithin_le_of_mem (mem_of_superset hmem Ioo_subset_Ioc_self))
      refine h₁.congr' ?_
      filter_upwards [hmem] with τ hτ
      exact (hd τ hτ).deriv.symm
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hlim hmem hlim').mono fun τ hτ ↦ hτ.2

/-- **The time bootstrap on `(0, 1]`.** Above the threshold radius and for `s ∈ [0, 1]`, if at
every order `j` the physical forcings are `Cʲ` on `(0, 1]` in every vector `Hᵐ⁺¹` whenever the
physical corrections are, then the physical corrections are `Cʲ` on `(0, 1]` in every vector
`Hᵐ⁺¹` for every `j`. -/
theorem contDiffOn_physicalCorrection_Ioc_of_forcing (hR : D.ancientThreshold ≤ R)
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hg : ∀ j : ℕ, (∀ (m : ℕ) (hm : (3 : ℝ) < 2 * m),
        ContDiffOn ℝ j (physicalCorrection D R s m hm) (Ioc 0 1)) →
      ∀ (m : ℕ) (hm : (3 : ℝ) < 2 * m), ContDiffOn ℝ j (physicalForcing D R s m hm) (Ioc 0 1)) :
    ∀ (j m : ℕ) (hm : (3 : ℝ) < 2 * m),
      ContDiffOn ℝ j (physicalCorrection D R s m hm) (Ioc 0 1) := by
  intro j
  induction j with
  | zero =>
    intro m hm
    exact contDiffOn_zero.mpr (continuousOn_physicalCorrection hR hs m hm)
  | succ j ih =>
    intro m hm
    have hd := fun t (ht : t ∈ Ioc (0 : ℝ) 1) ↦
      hasDerivWithinAt_physicalCorrection_Ioc hR hs hm ht
    rw [show ((j + 1 : ℕ) : WithTop ℕ∞) = (j : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioc 0 1)]
    refine ⟨fun t ht ↦ (hd t ht).differentiableWithinAt, by simp, ?_⟩
    have hc : ContDiffOn ℝ j (fun t ↦ vectorLaplacian 3 (m + 1) (physicalCorrection D R s
        (m + 2) (three_lt_two_mul_succ (three_lt_two_mul_succ hm)) t) +
          leraySobolev 3 (m + 1) (physicalForcing D R s m hm t)) (Ioc 0 1) :=
      ((vectorLaplacian 3 (m + 1)).contDiff.comp_contDiffOn (ih (m + 2) _)).add
        ((leraySobolev 3 (m + 1)).contDiff.comp_contDiffOn (hg j ih m hm))
    exact hc.congr fun t ht ↦ (hd t ht).derivWithin ((uniqueDiffOn_Ioc 0 1) t ht)

/-- **Time regularity of the correction up to time one.** Above the threshold radius and for
`s ∈ [0, 1]`, the physical correction is `Cʲ` on `(0, 1]` with values in every vector `Hᵐ⁺¹`,
for every `j`. -/
theorem contDiffOn_physicalCorrection_Ioc (hR : D.ancientThreshold ≤ R)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∀ (j m : ℕ) (hm : (3 : ℝ) < 2 * m),
      ContDiffOn ℝ j (physicalCorrection D R s m hm) (Ioc 0 1) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (D.one_le_ancientThreshold.trans hR)
  refine contDiffOn_physicalCorrection_Ioc_of_forcing hR hs fun j hu m hm ↦ ?_
  have hm' := three_lt_two_mul_succ hm
  have hj : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hf := (contDiffOn_physicalCutoffForcing_Ioi (D := D) hR0 m).mono
    (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
  have hA := (contDiffOn_physicalCoefficient_Ioi (D := D) hR0 m).mono
    (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
  have hc : ContDiffOn ℝ j (fun t ↦ physicalCutoffForcing D R m t +
      physicalCoefficient D R m t (physicalCorrection D R s (m + 1) hm' t) -
      mixedConvection (m + 1) hm' (physicalCorrection D R s m hm t)
        (physicalCorrection D R s (m + 1) hm' t)) (Ioc 0 1) :=
    ((hf.of_le hj).add ((hA.of_le hj).clm_apply (hu (m + 1) hm'))).sub
      (((mixedConvection (m + 1) hm').contDiff.comp_contDiffOn (hu m hm)).clm_apply
        (hu (m + 1) hm'))
  exact hc.congr fun t ht ↦ physicalForcing_eq hR hs hm ht.1 ht.2

/-- **Joint smoothness of the correction field up to time one.** Above the threshold radius and
for `s ∈ [0, 1]`, the correction part `t^{-1/2} U_cor(log t, x / √t)` of the physical velocity is
jointly smooth on `(0, 1] × ℝ³`, one-sided at `t = 1`. -/
theorem contDiffOn_physicalCorrectionField_Ioc (hR : D.ancientThreshold ≤ R)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ^3 ↦
      (Real.sqrt p.1)⁻¹ • correctionField D R s (Real.log p.1) ((Real.sqrt p.1)⁻¹ • p.2))
      (Ioc 0 1 ×ˢ univ) := by
  refine contDiffOn_infty.mpr fun r ↦ ?_
  have hm : (3 : ℝ) < 2 * ((r + 3 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hk := three_lt_two_mul_succ_sub_one hm
  have hr : ((3 : ℕ) : ℝ) < 2 * (((r + 3 + 1 : ℕ) : ℝ) - (r : ℝ) - 1) := by
    push_cast
    linarith
  refine contDiffOn_piLp' 2 fun j ↦ ?_
  have hu : ContDiffOn ℝ r (fun t ↦ physicalCorrection D R s (r + 3) hm t j) (Ioc 0 1) :=
    (contDiffOn_piLp 2).mp (contDiffOn_physicalCorrection_Ioc hR hs r (r + 3) hm) j
  obtain ⟨δ, hδ, w, hw, hwv⟩ := hu.exists_extension_Ioc one_pos
  have h := PDE.Hyperbolic.NonlinearWave.Cauchy.contDiffOn_joint_classicalRepresentative
    isOpen_Ioo hk hr hw
  have hsub : Ioc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ^3)) ⊆ Ioo 0 (1 + δ) ×ˢ univ :=
    prod_mono (Ioc_subset_Ioo_right (by linarith)) subset_rfl
  refine (h.mono hsub).congr fun p hp ↦ ?_
  have heq := congrFun
    (classicalRepresentativeCLM_physicalCorrection hR hs hm hp.1.1 hp.1.2 j) p.2
  rw [hwv hp.1]
  exact heq.symm

end Paths

/-! ### The physical velocity -/

/-- **Smoothness of the physical velocity up to time one.** Above the threshold radius and for
`s ∈ [0, 1]`, the physical velocity is jointly smooth on `(0, 1] × ℝ³`, with one-sided
derivatives at `t = 1`. -/
theorem contDiffOn_physicalVelocity_Ioc (D : UnstableProfile) {R s : ℝ}
    (hR : D.ancientThreshold ≤ R) (hs : s ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ^3 ↦ physicalVelocity D R s (PDE.Common.timeSpaceCons p.1 p.2))
      (Ioc 0 1 ×ˢ univ) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (D.one_le_ancientThreshold.trans hR)
  have hsub : Ioc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ^3)) ⊆ {p | 0 < p.1} := fun p hp ↦ hp.1.1
  have hΦ := (((contDiffOn_profileField D).mono hsub).sub
    ((contDiffOn_gaussianFlow_localizationRemainder D hR0).mono hsub)).add
    (contDiffOn_physicalCorrectionField_Ioc hR hs)
  refine hΦ.congr fun p hp ↦ ?_
  exact physicalVelocity_timeSpaceCons_eq D R s hp.1.1 p.2

end NavierStokes.Nonuniqueness
