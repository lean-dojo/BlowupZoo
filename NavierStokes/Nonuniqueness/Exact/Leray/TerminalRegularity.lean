/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.TerminalRegularity
import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.PhysicalSolution

/-!
# Smoothness of the physical velocity up to time one, for every localization and correction

## Motivation

Theorem 1 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 1) says that the solutions are "smooth
for positive times", on `ℝ³ × [0, 1]`. The staged chain of PDEAtlas gives smoothness on the open
slab `(0, 1) × ℝ³`. Level 8 extends it to the closed end `t = 1` for the solutions of its own
family. Is the velocity of every localization and every correction smooth on `(0, 1] × ℝ³`?

## The idea

Yes, by the argument of level 8. The profile part `t^{-1/2} Ũ(x/√t)` and the cutoff part
`-e^{tΔ} w` are smooth at all positive times. For the correction part
`u_cor(t) = t^{-1/2} U_cor(log t, x/√t)`:

* the physical cutoff field and the physical profile are smooth paths at all positive times, so
  the forcing path and the coefficient path are smooth on `(0, ∞)`;
* the equation `∂ₜ u_cor = Δ u_cor + Π g` holds on `(0, 1)`, and its right side is continuous
  on `(0, 1]`. So `u_cor` has a one-sided derivative at `t = 1`, and the induction over the
  order of the time derivative runs on `(0, 1]`;
* for each finite order `r`, a `Cʳ` path on `(0, 1]` agrees there with a `Cʳ` path on an open
  interval `(0, 1 + δ)` (`ContDiffOn.exists_extension_Ioc` of level 8), whose classical
  representative is jointly `Cʳ`.

## Main results

All for **all** unstable profiles of PDEAtlas and **all** localizations `L` of the far field.

* `contDiffOn_physicalCutoffSobolev_Ioi`, `contDiffOn_physicalCoefficient_Ioi`,
  `contDiffOn_physicalCutoffForcing_Ioi`: the physical cutoff field, the coefficient path and the
  forcing path are smooth at all positive times.
* `hasDerivWithinAt_physicalCorrection_Ioc` (**all** corrections, all `m` with `3 < 2m`, all
  `0 < t ≤ 1`): the equation of the correction in vector `Hᵐ⁺¹`, one-sided at `t = 1`.
* `contDiffOn_physicalCorrection_Ioc` (**all** corrections, all `j`, all `m` with `3 < 2m`): the
  physical correction is `Cʲ` on `(0, 1]` in vector `Hᵐ⁺¹`.
* `contDiffOn_physicalVelocity_Ioc` (**all** corrections): the physical velocity is smooth on
  `(0, 1] × ℝ³`, one-sided at `t = 1`.

## Relations

The proofs are those of level 8's `NavierStokes.Nonuniqueness.TerminalRegularity`, with its
remainder replaced by the remainder of `L` and its path replaced by `U_cor`. Level 8's
`contDiffOn_physicalVelocity_Ioc` is the case of the explicit localization and the path of the
ancient correction. Uses level 8's `ContDiffOn.exists_extension_Ioc`,
`UnstableProfile.contDiffOn_physicalProfileWkTop_Ioi` and
`UnstableProfile.contDiffOn_physicalProfileWkFour_Ioi`, which do not depend on the localization,
and the staged `physicalForcing_eq`, `hasDerivAt_physicalCorrection` and
`classicalRepresentativeCLM_physicalCorrection`. Used by `lerayHopfFamily_of_isCorrection` of
`Exact.Leray.Solution` and by `scripts/ConclusionRelations.lean`.

## What stays open

Nothing in this file. The module is general theory for PDEAtlas. It stays here because the
extension lemma and the two profile paths that it uses are in level 8, which is not edited.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Analysis.Evolution
open NavierStokes.SobolevConvection NavierStokes.Selfsimilar
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

/-! ### The field and coefficient paths at all positive times -/


variable {D : UnstableProfile} (L : D.Localization)

/-- The physical cutoff field is a smooth path at all positive times in `W^{k,r}`, for an
exponent `r ≥ 4`. -/
theorem contDiffOn_physicalCutoffSobolev_Ioi {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr : 4 ≤ r) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffSobolev L k hr) (Ioi 0) := by
  let _ : NormedSpace ℝ (Fin 3 → W^{k,r}(ℝ^3)) := Pi.normedSpace
  refine (contDiffOn_const.add
    ((vectorHilbertEmbeddingCLM k (le_trans (by norm_num) hr)).contDiff.comp_contDiffOn
      (L.contDiffOn_cutoffIncrement (k + 3)))).neg.congr
    fun t ht ↦ L.physicalCutoffSobolev_eq hr k ht


section Paths

variable {D : UnstableProfile} {L : D.Localization} {Uc : ℝ → VectorH 3 3}

/-- The linear coefficient path is smooth at all positive times. -/
theorem contDiffOn_physicalCoefficient_Ioi (m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (physicalCoefficient L m) (Ioi 0) := by
  let _ : NormedSpace ℝ (Fin 3 → W^{m + 1 + 1,∞}(ℝ^3)) := Pi.normedSpace
  let _ : NormedSpace ℝ (Fin 3 → W^{m + 1,∞}(ℝ^3)) := Pi.normedSpace
  let _ : NormedSpace ℝ (Fin 3 → Fin 3 → W^{m + 1,∞}(ℝ^3)) := Pi.normedSpace
  have hcut := L.contDiffOn_physicalCutoffSobolev_Ioi le_top (m + 2)
  have hprof := D.contDiffOn_physicalProfileWkTop_Ioi (m + 2)
  have h₁ : ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ profileTransport (m + 1)
      (physicalCutoffSobolev L (m + 2) le_top t)) (Ioi 0) :=
    (profileTransportCLM (n := 3) (m + 1)).contDiff.comp_contDiffOn hcut
  have h₂ : ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ profileConvection (m + 1)
      (physicalProfileWkTop D (m + 2) t)) (Ioi 0) :=
    ((velocityTransportCLM (n := 3) (m + 1)).contDiff.comp_contDiffOn
      ((profileVelocity (n := 3) (m + 1)).contDiff.comp_contDiffOn hprof)).add
      ((stretchingCLM (n := 3) (m + 1)).contDiff.comp_contDiffOn
        ((profileGradient (n := 3) (m + 1)).contDiff.comp_contDiffOn hprof))
  exact (h₁.sub h₂).congr fun t ht ↦ physicalCoefficient_eq ht

/-- The cutoff forcing path is smooth at all positive times. -/
theorem contDiffOn_physicalCutoffForcing_Ioi (m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffForcing L m) (Ioi 0) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  let _ : NormedSpace ℝ (Fin 3 → W^{m + 1,4}(ℝ^3)) := Pi.normedSpace
  let _ : NormedSpace ℝ (Fin 3 → W^{m + 1 + 1,4}(ℝ^3)) := Pi.normedSpace
  have hcut := fun k ↦ L.contDiffOn_physicalCutoffSobolev_Ioi le_rfl k
  have hprof := D.contDiffOn_physicalProfileWkFour_Ioi
  have hL := (lebesgueConvection (n := 3) (m + 1)).isBoundedBilinearMap.contDiff
    (n := (⊤ : ℕ∞))
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ -leraySobolev 3 (m + 1)
      (lebesgueConvection (m + 1) (physicalCutoffSobolev L (m + 1) le_rfl t)
          (physicalCutoffSobolev L (m + 2) le_rfl t) +
        lebesgueConvection (m + 1) (physicalProfileWkFour D (m + 1) t)
          (physicalCutoffSobolev L (m + 2) le_rfl t) +
        lebesgueConvection (m + 1) (physicalCutoffSobolev L (m + 1) le_rfl t)
          (physicalProfileWkFour D (m + 2) t))) (Ioi 0) :=
    ((leraySobolev 3 (m + 1)).contDiff.comp_contDiffOn
      (((hL.comp_contDiffOn ((hcut (m + 1)).prodMk (hcut (m + 2)))).add
        (hL.comp_contDiffOn ((hprof (m + 1)).prodMk (hcut (m + 2))))).add
        (hL.comp_contDiffOn ((hcut (m + 1)).prodMk (hprof (m + 2)))))).neg
  exact h.congr fun t ht ↦ physicalCutoffForcing_eq ht

/-! ### The correction on `(0, 1]` -/

/-- **The equation of the correction up to time one.** For every correction, at every `t ∈ (0, 1]`
the physical correction in vector `Hᵐ⁺¹` has the derivative `Δ u_cor(t) + Π g(t)` within `(0, 1]`;
at `t = 1` it is a one-sided derivative, the limit of the derivatives on `(0, 1)`. -/
theorem hasDerivWithinAt_physicalCorrection_Ioc (hUc : L.IsCorrection Uc) {m : ℕ} (hm :
    (3 : ℝ) < 2 * m) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    HasDerivWithinAt (physicalCorrection L Uc m hm)
      (vectorLaplacian 3 (m + 1) (physicalCorrection L Uc (m + 2)
          (three_lt_two_mul_succ (three_lt_two_mul_succ hm)) t) +
        leraySobolev 3 (m + 1) (physicalForcing L Uc m hm t)) (Ioc 0 1) t := by
  set F : ℝ → VectorH 3 (m + 1) := fun τ ↦ vectorLaplacian 3 (m + 1)
    (physicalCorrection L Uc (m + 2) (three_lt_two_mul_succ (three_lt_two_mul_succ hm)) τ) +
      leraySobolev 3 (m + 1) (physicalForcing L Uc m hm τ) with hF
  have hFc : ContinuousOn F (Ioc 0 1) :=
    ((vectorLaplacian 3 (m + 1)).continuous.comp_continuousOn
      (continuousOn_physicalCorrection hUc (m + 2) _)).add
      ((leraySobolev 3 (m + 1)).continuous.comp_continuousOn
        (continuousOn_physicalForcing hUc m hm))
  have hd : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt (physicalCorrection L Uc m hm) (F τ) τ :=
    fun τ hτ ↦ hasDerivAt_physicalCorrection hUc hm hτ
  rcases ht.2.lt_or_eq with h1 | rfl
  · exact (hd t ⟨ht.1, h1⟩).hasDerivWithinAt
  · have hdiff : DifferentiableOn ℝ (physicalCorrection L Uc m hm) (Ioo 0 1) :=
      fun τ hτ ↦ (hd τ hτ).differentiableAt.differentiableWithinAt
    have hlim : ContinuousWithinAt (physicalCorrection L Uc m hm) (Ioo 0 1) 1 :=
      ((continuousOn_physicalCorrection hUc m hm) 1 ⟨one_pos, le_rfl⟩).mono
        Ioo_subset_Ioc_self
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT one_pos
    have hlim' : Tendsto (fun τ ↦ deriv (physicalCorrection L Uc m hm) τ) (𝓝[<] 1)
        (𝓝 (F 1)) := by
      have h₁ : Tendsto F (𝓝[<] 1) (𝓝 (F 1)) :=
        (hFc 1 ⟨one_pos, le_rfl⟩).tendsto.mono_left
          (nhdsWithin_le_of_mem (mem_of_superset hmem Ioo_subset_Ioc_self))
      refine h₁.congr' ?_
      filter_upwards [hmem] with τ hτ
      exact (hd τ hτ).deriv.symm
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hlim hmem hlim').mono fun τ hτ ↦ hτ.2

/-- **The time bootstrap on `(0, 1]`.** For every correction, if at
every order `j` the physical forcings are `Cʲ` on `(0, 1]` in every vector `Hᵐ⁺¹` whenever the
physical corrections are, then the physical corrections are `Cʲ` on `(0, 1]` in every vector
`Hᵐ⁺¹` for every `j`. -/
theorem contDiffOn_physicalCorrection_Ioc_of_forcing (hUc : L.IsCorrection Uc)
    (hg : ∀ j : ℕ, (∀ (m : ℕ) (hm : (3 : ℝ) < 2 * m),
        ContDiffOn ℝ j (physicalCorrection L Uc m hm) (Ioc 0 1)) →
      ∀ (m : ℕ) (hm : (3 : ℝ) < 2 * m), ContDiffOn ℝ j (physicalForcing L Uc m hm) (Ioc 0 1)) :
    ∀ (j m : ℕ) (hm : (3 : ℝ) < 2 * m),
      ContDiffOn ℝ j (physicalCorrection L Uc m hm) (Ioc 0 1) := by
  intro j
  induction j with
  | zero =>
    intro m hm
    exact contDiffOn_zero.mpr (continuousOn_physicalCorrection hUc m hm)
  | succ j ih =>
    intro m hm
    have hd := fun t (ht : t ∈ Ioc (0 : ℝ) 1) ↦
      hasDerivWithinAt_physicalCorrection_Ioc hUc hm ht
    rw [show ((j + 1 : ℕ) : WithTop ℕ∞) = (j : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioc 0 1)]
    refine ⟨fun t ht ↦ (hd t ht).differentiableWithinAt, by simp, ?_⟩
    have hc : ContDiffOn ℝ j (fun t ↦ vectorLaplacian 3 (m + 1) (physicalCorrection L Uc
        (m + 2) (three_lt_two_mul_succ (three_lt_two_mul_succ hm)) t) +
          leraySobolev 3 (m + 1) (physicalForcing L Uc m hm t)) (Ioc 0 1) :=
      ((vectorLaplacian 3 (m + 1)).contDiff.comp_contDiffOn (ih (m + 2) _)).add
        ((leraySobolev 3 (m + 1)).contDiff.comp_contDiffOn (hg j ih m hm))
    exact hc.congr fun t ht ↦ (hd t ht).derivWithin ((uniqueDiffOn_Ioc 0 1) t ht)

/-- **Time regularity of the correction up to time one.** For every correction, the physical
correction is `Cʲ` on `(0, 1]` with values in every vector `Hᵐ⁺¹`, for every `j`. -/
theorem contDiffOn_physicalCorrection_Ioc (hUc : L.IsCorrection Uc) :
    ∀ (j m : ℕ) (hm : (3 : ℝ) < 2 * m),
      ContDiffOn ℝ j (physicalCorrection L Uc m hm) (Ioc 0 1) := by
  refine contDiffOn_physicalCorrection_Ioc_of_forcing hUc fun j hu m hm ↦ ?_
  have hm' := three_lt_two_mul_succ hm
  have hj : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hf := (contDiffOn_physicalCutoffForcing_Ioi (L := L) m).mono
    (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
  have hA := (contDiffOn_physicalCoefficient_Ioi (L := L) m).mono
    (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
  have hc : ContDiffOn ℝ j (fun t ↦ physicalCutoffForcing L m t +
      physicalCoefficient L m t (physicalCorrection L Uc (m + 1) hm' t) -
      mixedConvection (m + 1) hm' (physicalCorrection L Uc m hm t)
        (physicalCorrection L Uc (m + 1) hm' t)) (Ioc 0 1) :=
    ((hf.of_le hj).add ((hA.of_le hj).clm_apply (hu (m + 1) hm'))).sub
      (((mixedConvection (m + 1) hm').contDiff.comp_contDiffOn (hu m hm)).clm_apply
        (hu (m + 1) hm'))
  exact hc.congr fun t ht ↦ physicalForcing_eq hUc hm ht.1 ht.2

/-- **Joint smoothness of the correction field up to time one.** For every correction, the
correction part `t^{-1/2} U_cor(log t, x / √t)` of the physical velocity is jointly smooth on
`(0, 1] × ℝ³`, one-sided at `t = 1`. -/
theorem contDiffOn_physicalCorrectionField_Ioc (hUc : L.IsCorrection Uc) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ^3 ↦
      (Real.sqrt p.1)⁻¹ • correctionField Uc (Real.log p.1) ((Real.sqrt p.1)⁻¹ • p.2))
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
  have hu : ContDiffOn ℝ r (fun t ↦ physicalCorrection L Uc (r + 3) hm t j) (Ioc 0 1) :=
    (contDiffOn_piLp 2).mp (contDiffOn_physicalCorrection_Ioc hUc r (r + 3) hm) j
  obtain ⟨δ, hδ, w, hw, hwv⟩ := hu.exists_extension_Ioc one_pos
  have h := PDE.Hyperbolic.NonlinearWave.Cauchy.contDiffOn_joint_classicalRepresentative
    isOpen_Ioo hk hr hw
  have hsub : Ioc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ^3)) ⊆ Ioo 0 (1 + δ) ×ˢ univ :=
    prod_mono (Ioc_subset_Ioo_right (by linarith)) subset_rfl
  refine (h.mono hsub).congr fun p hp ↦ ?_
  have heq := congrFun
    (classicalRepresentativeCLM_physicalCorrection hUc hm hp.1.1 hp.1.2 j) p.2
  rw [hwv hp.1]
  exact heq.symm

end Paths

/-! ### The physical velocity -/

/-- **Smoothness of the physical velocity up to time one.** For every correction, the physical
velocity is jointly smooth on `(0, 1] × ℝ³`, with one-sided derivatives at `t = 1`. -/
theorem contDiffOn_physicalVelocity_Ioc {D : UnstableProfile} {L : D.Localization}
    {Uc : ℝ → VectorH 3 3} (hUc : L.IsCorrection Uc) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ^3 ↦ physicalVelocity L Uc (PDE.Common.timeSpaceCons p.1 p.2))
      (Ioc 0 1 ×ˢ univ) := by
  have hsub : Ioc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ^3)) ⊆ {p | 0 < p.1} := fun p hp ↦ hp.1.1
  have hΦ := (((contDiffOn_profileField D).mono hsub).sub
    ((contDiffOn_gaussianFlow_localizationRemainder L).mono hsub)).add
    (contDiffOn_physicalCorrectionField_Ioc hUc)
  refine hΦ.congr fun p hp ↦ ?_
  exact physicalVelocity_timeSpaceCons_eq L Uc hp.1.1 p.2

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
