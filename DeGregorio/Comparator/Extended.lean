/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import DeGregorio.Comparator.Dilation
import DeGregorio.Comparator.Solution
import DeGregorio.Dynamics.Convergence.Origin
import DeGregorio.Dynamics.Similarity.Asymptotics
import DeGregorio.Dynamics.Similarity.Quotient

/-!
# Theorem 1 with uniqueness, smoothness, the rate, the self-similar form and Remarks 1.3, 1.4

`DeGregorioBlowup.deGregorio_blowup_extended` restates Theorem 1 of Chen, Hou and Huang
(arXiv:1905.06387v3) in the vocabulary of `ComparatorChallenges/DeGregorioBlowupExtended.lean`,
readings (R1)-(R9), together with the following properties of the same solution. Its statement
uses only Mathlib and the definitions of the statement file.

* Uniqueness and smoothness: with its velocity `u`, the solution is the only classical solution
  from the datum in the class `IsClassicalSolutionFrom` of the statement (reading (R9)) on the
  common time interval, and `w` and `u` are `C^∞` in `(x, t)` on `ℝ × [0, T)`. Both come from
  `DeGregorio.blowup_unique`.
* The self-similar form `(1.5)`: with the profile `Ω` and the rates of Definition 1.1,
  `w(x, t) = Ω(x / (T - t)^γ) / ((T - t) |c_ω|) + o(1/(T - t))` uniformly in `x`. Since the
  self-similar solution has sup norm `‖Ω‖_∞ / ((T - t) |c_ω|)`, the relative uniform error tends
  to zero.
* The blowup rate `(T - t) ‖w(·, t)‖_∞ → ‖Ω‖_∞ / |c_ω|`.
* Remark 1.3, `|w(x, t)| ≤ M |x|` on `ℝ × [0, T)`, and Remark 1.4 in the form
  `w(x, t) → (s / |c_ω|) x` uniformly on bounded intervals up to the blowup time, where `s` is the
  slope of `Ω` at the origin.
* The weighted `H¹` bound in qualitative form: `Ω` has a negative slope `s` at `0`, and
  `(Ω' - s)² / x²` and `(Ω - s x)² / x⁴` are integrable on `(0, ∞)`; near the origin the paper's
  weights satisfy `φ ≍ x⁻⁴` and `ψ ≍ x⁻²`. The quantitative bound `E(F - f₀)² ≤ E_*²` for the
  dynamic limit `F` and the reference `f₀` of the formalization is
  `DeGregorio.Dynamics.LocalInitialization.profile_energy`.

The exported profile is the dynamic limit `F` dilated by `|c|`, `Ω(x) = F(|c| x)`: the dynamic
scales obey `C_ω ~ |c| (T - t)` and `C_l ~ 1 / (|c| (T - t))`, so `(1.5)` with
`(T - t)^γ = (T - t)⁻¹` holds for `Ω`. Definition 1.1 holds for `Ω` with the spatial factor
multiplied by `|c|` (`IsExpandingAsymptoticallySelfSimilarSingularity.comp_mul`).

## Main results

* `isClassicalSolutionFrom_iff`: the classical class of the statement, with the Hilbert transform
  as a principal value at every point, is `DeGregorio.IsClassicalSolutionFrom`, with the `L²`
  Hilbert transform.
* `deGregorio_blowup_extended`: the extended Theorem 1.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal ContDiff

namespace DeGregorioBlowup

section Classical

open PDE.Analysis

/-- The classical solutions of the statement, with the Hilbert transform as a principal value at
every point, are those of `DeGregorio.IsClassicalSolutionFrom`, with the `L²` Hilbert transform:
for compactly supported `C¹` slices the two transforms agree. -/
theorem isClassicalSolutionFrom_iff {w₀ : ℝ → ℝ} {T : ℝ} {w u : ℝ → ℝ → ℝ} :
    DeGregorioBlowup.IsClassicalSolutionFrom w₀ T w u ↔
      DeGregorio.IsClassicalSolutionFrom w₀ T ⟨w, u⟩ := by
  constructor
  · intro h
    have hslice {t : ℝ} (ht : t ∈ Ico 0 T) : ContDiff ℝ 1 (w · t) ∧ HasCompactSupport (w · t) := by
      obtain ⟨L, hL⟩ := h.support t ht.2
      refine ⟨h.regular.comp_contDiff (contDiff_id.prodMk contDiff_const)
        fun x ↦ ⟨mem_univ x, ht⟩, HasCompactSupport.intro (K := Icc (-L) L) isCompact_Icc
        fun x hx ↦ hL t ⟨ht.1, le_rfl⟩ x (le_of_not_ge fun h ↦ hx (abs_le.mp h))⟩
    refine ⟨h.regular, fun t ht x ↦ ?_, fun x t ht ↦ ?_, fun t ht ↦ ?_, h.velocity_zero,
      h.support, h.initial⟩
    · obtain ⟨v, hv, -⟩ := h.biotSavart t ht x
      exact hv.differentiableAt
    · simpa only [one_mul] using h.equation t ht x
    · have hd : deriv (u · t) = hilbertPV (w · t) := funext fun x ↦ by
        obtain ⟨v, hv, hH⟩ := h.biotSavart t ht x
        rw [hv.deriv, (hasHilbertTransformAt_iff.mp hH).hilbertPV_eq]
      change IsHilbertPair (w · t) (deriv (u · t))
      rw [hd]
      exact IsHilbertPair.of_contDiff_one_compactSupport (hslice ht).1 (hslice ht).2
  · intro h
    refine ⟨h.vorticity_contDiffOn, fun t ht x ↦ ?_, h.velocity_zero,
      fun t ht x ↦ by simpa only [one_mul] using h.transport ht, h.support, h.initial⟩
    have hC := h.contDiff_one_vorticity ht
    have hc := h.hasCompactSupport_vorticity ht
    obtain ⟨K, hK⟩ := hC.lipschitzWith_of_hasCompactSupport hc one_ne_zero
    refine ⟨_, ?_, hasHilbertTransformAt_iff.mpr
      (hasHilbertPV_of_lipschitzWith_compactSupport hK hc x)⟩
    rw [show (u · t) = _ from h.velocity_eq ht]
    exact hasDerivAt_hilbertPVVelocity_of_contDiff_one_compactSupport hC hc x

end Classical

open DeGregorio DeGregorio.Dynamics DeGregorio.DynamicRescalingData
open DeGregorio.Stability.EvolvedSpatial SobolevSpace.GraphSpace DeGregorio.Profiles

/-- Theorem 1 of Chen, Hou and Huang with the uniqueness of the solution and its velocity in the
classical class, their joint smoothness, the self-similar form `(1.5)`, the blowup rate,
Remarks 1.3 and 1.4, the local limit `w(x, t) → (s / |c_ω|) x`, and the weighted `H¹`
regularity of the profile at the origin, all for one solution and one profile. -/
theorem deGregorio_blowup_extended :
    ∃ w₀ : ℝ → ℝ, ContDiff ℝ ∞ w₀ ∧ HasCompactSupport w₀ ∧
      ∃ T > 0, ∃ w : ℝ → ℝ → ℝ, IsClassicalSolution T w ∧ (∀ x, w x 0 = w₀ x) ∧
        ∃ u : ℝ → ℝ → ℝ, DeGregorioBlowup.IsClassicalSolutionFrom w₀ T w u ∧
          (∀ (T' : ℝ) (w' u' : ℝ → ℝ → ℝ), DeGregorioBlowup.IsClassicalSolutionFrom w₀ T' w' u' →
            ∀ t ∈ Ico 0 (min T T'), ∀ x, w' x t = w x t ∧ u' x t = u x t) ∧
          ContDiffOn ℝ ∞ (Function.uncurry w) (univ ×ˢ Ico 0 T) ∧
          ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ico 0 T) ∧
        ∃ Ω : ℝ → ℝ, ∃ cl cω : ℝ,
          IsExpandingAsymptoticallySelfSimilarSingularity T w Ω cl cω ∧
          scalingExponent cl cω = -1 ∧ HasCompactSupport Ω ∧
          ∃ Ω', HasH1Derivative Ω Ω' ∧
            (∀ ε > 0, ∀ᶠ t in 𝓝[<] T, ∀ x,
              (T - t) * |w x t - Ω (x / (T - t) ^ scalingExponent cl cω) / ((T - t) * |cω|)| ≤
                ε) ∧
            Tendsto (fun t ↦ (T - t) * ⨆ x, |w x t|) (𝓝[<] T) (𝓝 ((⨆ x, |Ω x|) / |cω|)) ∧
            (∃ M, ∀ t ∈ Ico 0 T, ∀ x, |w x t| ≤ M * |x|) ∧
            (∀ R, ∃ M, ∀ t ∈ Ico 0 T, ∀ x ∈ Icc (-R) R, |w x t| ≤ M) ∧
            ∃ s < 0, HasDerivAt Ω s 0 ∧
              (∀ R, ∀ ε > 0, ∀ᶠ t in 𝓝[<] T, ∀ x ∈ Icc (-R) R, |w x t - s / |cω| * x| ≤ ε) ∧
              IntegrableOn (fun x ↦ (Ω' x - s) ^ 2 / x ^ 2) (Ioi 0) ∧
              IntegrableOn (fun x ↦ (Ω x - s * x) ^ 2 / x ^ 4) (Ioi 0) := by
  obtain ⟨p, g, h⟩ := DeGregorio.blowup_unique
  dsimp only at h
  obtain ⟨-, ⟨blow⟩, hw0, -, -, -, -, hC1, hinit, hclass, hunique, -, hsmooth, hsmooth'⟩ := h
  obtain ⟨hclassical, hsingular, hH1⟩ := solution_of_blowup p g blow hw0 hC1 hinit
  have hq0 : 0 < |blow.rate| := abs_pos.mpr blow.rate_neg.ne
  have hexp : scalingExponent blow.rate blow.rate = -1 := blow.similarity_exponent
  have hslope : exactSlopes 0 < 0 := exactSlopes_zero_lt_neg_one_half.trans (by norm_num)
  obtain ⟨M, -, hM⟩ := p.exists_abs_physical_vorticity_le g
  refine ⟨p.datum, p.smooth, p.compact, _, blow.lifetime_pos, _, hclassical,
    fun x ↦ congrFun hw0 x, _, isClassicalSolutionFrom_iff.mpr hclass,
    fun T' w' u' h' ↦ hunique T' ⟨w', u'⟩ (isClassicalSolutionFrom_iff.mp h'), hsmooth, hsmooth',
    _, blow.rate, blow.rate, hsingular.comp_mul hq0, hexp, ?_, _,
    hH1.comp_mul hq0, ?_, ?_, ⟨M, hM⟩, p.exists_abs_physical_vorticity_le_of_mem_Icc g,
    |blow.rate| * exactSlopes 0, mul_neg_of_pos_of_neg hq0 hslope, ?_, ?_, ?_, ?_⟩
  · -- The dilated profile has compact support.
    simpa only [smul_eq_mul] using blow.compact_profile.comp_smul hq0.ne'
  · -- The self-similar form (1.5).
    intro ε hε
    have hu := Metric.tendstoUniformly_iff.mp
      (p.tendstoUniformly_sub_asymptoticFields blow.toPhysicalStationaryLimit) ε hε
    filter_upwards [hu, self_mem_nhdsWithin] with t ht htT x
    have hTt : 0 < (ofRates g.forwardRate g.forwardRate).lifetime - t := sub_pos.mpr htT
    have hx := (ht x).le
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_mul, abs_of_pos hTt] at hx
    rw [hexp, Real.rpow_neg_one, div_inv_eq_mul]
    convert hx using 4
    simp only [PhysicalStationaryLimit.asymptoticFields, expandingSelfSimilarFields]
    rw [mul_comm x, mul_comm _ |blow.rate|]
  · -- The blowup rate.
    have hsurj : Function.Surjective fun x : ℝ ↦ |blow.rate| * x :=
      fun y ↦ ⟨y / |blow.rate|, mul_div_cancel₀ y hq0.ne'⟩
    rw [hsurj.iSup_comp fun y ↦ |realLineRepresentative blow.profile y|]
    exact p.tendsto_remainingTime_mul_iSup blow.toPhysicalStationaryLimit
  · -- The slope of the dilated profile at the origin.
    have h := (p.hasDerivAt_profile_zero blow.toPhysicalStationaryLimit).comp_of_eq (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_mul |blow.rate|) (by rw [id, mul_zero])
    rw [mul_one, mul_comm] at h
    exact h
  · -- At a fixed point the solution converges to the line through the origin with slope `s₀`.
    intro R ε hε
    have hu := Metric.tendstoUniformlyOn_iff.mp (p.tendstoUniformlyOn_physical_vorticity g R) ε hε
    filter_upwards [hu] with t ht x hx
    rw [mul_div_cancel_left₀ _ hq0.ne', abs_sub_comm, ← Real.dist_eq]
    exact (ht x hx).le
  · -- The dilated derivative in the weighted space.
    have h0 := (integrableOn_Ioi_comp_mul_left_iff _ 0 hq0).mpr (by
      rw [mul_zero]
      exact p.integrableOn_profileDeriv_sub_slope blow.toPhysicalStationaryLimit)
    have h : IntegrableOn (fun x ↦ |blow.rate| ^ 4 *
        ((realLineCoordinateCLM (singleDerivIndex 1 0) blow.profile (|blow.rate| * x) -
          exactSlopes 0) ^ 2 / (|blow.rate| * x) ^ 2)) (Ioi 0) :=
      h0.const_mul _
    refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
    have hq1 := hq0.ne'
    field_simp
  · -- The dilated profile in the weighted space.
    have h0 := (integrableOn_Ioi_comp_mul_left_iff _ 0 hq0).mpr (by
      rw [mul_zero]
      exact p.integrableOn_profile_sub_slope blow.toPhysicalStationaryLimit)
    have h : IntegrableOn (fun x ↦ |blow.rate| ^ 4 *
        ((realLineRepresentative blow.profile (|blow.rate| * x) -
          exactSlopes 0 * (|blow.rate| * x)) ^ 2 / (|blow.rate| * x) ^ 4)) (Ioi 0) :=
      h0.const_mul _
    refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
    have hq1 := hq0.ne'
    field_simp

end DeGregorioBlowup
