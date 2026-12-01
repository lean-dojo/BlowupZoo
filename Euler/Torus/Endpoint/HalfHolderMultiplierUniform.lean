/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HalfHolderMultiplierUniform.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.HalfHolderFourierMultiplier
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The multiplier bound on Hölder fields, with a constant that does not depend on the value space

The norm of a Fourier multiplier on Hölder fields is bounded through five derivatives of its symbol
`A` on `1/2 ≤ ‖ξ‖ ≤ 2`, with constants that depend only on the dyadic cutoff. By
`TorusEuler.exists_norm_universal_homogeneousHalfHolderMultiplier_le_mass`, for all complex Banach
spaces of values the norm is at most `C` times the derivative mass of the localized symbol plus
`‖A(0)‖`. `TorusEuler.exists_annularLocalize_mass_universal_le` bounds that mass by `C M` when the
derivatives of `A` up to order five are at most `M` on the annulus.
`Euler.Torus.Endpoint.FreezingConcreteMultipliers` and `Euler.Torus.Endpoint.MixedProjectionUniform`
combine the two.

## Motivation

The bound (A.6) in the proof of Lemma A.2 of the paper (Appendix A) says that the frozen
multiplier is bounded on `C^{0,1/2}` by a constant `C₀` that is a polynomial in
`2 + μ⁻¹ + ‖B‖`; the constant comes from five derivatives of the symbol on an annulus. The lemma
is used for the value spaces `H = ℝ³` and `H = L²(I; ℝ³)`, and in the construction the second
occurs for time intervals of every length. Does the constant of the multiplier bound depend on
the value space? This module shows that it depends only on the cutoff of the dyadic
decomposition: these are the cutoff-dependent multiplier estimates, uniform in the Banach value
spaces. Lemma A.2 gives Theorem A.1 and through it Theorem 4.2, where the uniformity gives a
bound for the mean correction that does not depend on the length of the time slab.

## The idea

The norm of the multiplier with symbol `A` is at most `14` times the bound of its dyadic blocks
plus `‖A(0)‖`. The bound of the blocks is a fixed multiple of the moment `∫ ‖K(y)‖ √‖y‖ dy` of
the kernel `K` of the localized symbol `σ(ξ) = (ψ(ξ) - ψ(2 ξ)) A(ξ)`, and this moment is at most
a universal constant times the derivative mass of `σ`, that is, integrals of its derivatives up
to order five. All constants in these steps are numbers or integrals that involve the cutoff `ψ`
only. Finally `σ` is supported in the annulus `1/2 ≤ |ξ| ≤ 2`, and by the Leibniz rule its
derivatives up to order five are bounded by those of `A` there, times a constant of the cutoff.

## Main results

* **lemma** `TorusEuler.exists_annularLocalize_mass_universal_le`: for a smooth cutoff `ψ` that
  is one on the unit ball and zero outside the ball of radius two there is `C ≥ 0` such that,
  for all complex normed spaces `E`, `F` and every symbol `A` with values in the bounded
  operators from `E` to `F` that is smooth away from zero: if the derivatives of `A` of order
  `n ≤ 5` are bounded by `M` on `1/2 ≤ ‖ξ‖ ≤ 2`, then the derivative mass of the localized symbol
  is at most `C M`.
* **lemma** `TorusEuler.exists_norm_universal_homogeneousHalfHolderMultiplier_le_mass`: for such
  a cutoff there is `C ≥ 0` such that, for all complex Banach spaces `E`, `F` and every symbol
  `A` that is smooth away from zero, the multiplier with symbol `A` on half-Hölder fields has
  norm at most `C` times the derivative mass of the localized symbol plus `‖A(0)‖`.

## Relations

The multiplier, its blocks and the bound by the blocks are
`TorusEuler.homogeneousHalfHolderMultiplier` and
`TorusEuler.norm_homogeneousHalfHolderMultiplier_le`, and the moment is bounded by
`TorusEuler.compactMultiplierKernel_halfMoment_le`
(`Euler.Torus.Endpoint.HalfHolderFourierMultiplier`). The derivative mass and its bound on a
ball are `TorusEuler.multiplierDerivativeMass` and
`TorusEuler.multiplierDerivativeMass_le_of_support`
(`Euler.Torus.Endpoint.DyadicMultiplierKernel`).
`Euler.Torus.Endpoint.FreezingConcreteMultipliers` combines the two statements with the bounds
for five derivatives of the frozen symbols, and `Euler.Torus.Endpoint.MixedProjectionUniform`
with those of the path-valued Leray symbol.

## What stays open

The constants are not computed: they contain suprema of derivatives of the cutoff and two
integrals. The bounds for five derivatives of a particular symbol on the annulus are supplied
by the modules that use the statements. The two statements are stated for all value spaces in
fixed universes, which is what uniformity means here.
-/

@[expose] public section

open ContinuousLinearMap MeasureTheory Set UnitAddTorus
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap

universe u v

namespace TorusEuler

noncomputable section

/-- The localization mass constant depends on the cutoff alone. Let `ψ` be a smooth function on
`ℝ³` that is one on the unit ball and zero at norm at least two. There is `C ≥ 0` such that for
all complex normed spaces `E`, `F`, every symbol `A` with values in the bounded operators from
`E` to `F` that is smooth away from zero, and every `M ≥ 0`: if the derivatives of `A` of order
`n ≤ 5` have norm at most `M` on the annulus `1/2 ≤ ‖ξ‖ ≤ 2`, then
`multiplierDerivativeMass (annularLocalize ψ A) ≤ C M`. With it the constant of the multiplier
bound sees a symbol only through five derivatives on the annulus
(`Euler.Torus.Endpoint.FreezingConcreteMultipliers`). The proof bounds the derivatives of the
localized symbol by the Leibniz rule, with the suprema of the derivatives of the cutoff on the
ball of radius two, and applies `multiplierDerivativeMass_le_of_support`. -/
theorem exists_annularLocalize_mass_universal_le {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1) (hout : ∀ ξ, 2 ≤ ‖ξ‖ → ψ ξ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
        [NormedAddCommGroup F] [NormedSpace ℂ F],
      ∀ {A : Vec3 → E →L[ℂ] F}, ContDiffOn ℝ ∞ A ({0}ᶜ : Set Vec3) →
        ∀ {M : ℝ}, 0 ≤ M →
          (∀ n ≤ 5, ∀ ξ : Vec3, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 →
            ‖iteratedFDeriv ℝ n A ξ‖ ≤ M) →
          multiplierDerivativeMass (annularLocalize ψ A) ≤ C * M := by
  let χ := fun ξ : Vec3 => ψ ξ - ψ ((2 : ℝ) • ξ)
  have hχ : ContDiff ℝ ∞ χ := hψ.sub (hψ.comp (contDiff_id.const_smul (2 : ℝ)))
  let ball := Metric.closedBall (0 : Vec3) 2
  -- the derivatives of the cutoff difference up to order five are bounded on the ball by `K`
  have hχjet (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ ξ ∈ ball, ‖iteratedFDeriv ℝ n χ ξ‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec3) 2).bddAbove_image
      (hχ.continuous_iteratedFDeriv (m := n) (by simp)).norm.continuousOn
    exact ⟨max 0 C, le_max_left _ _, fun ξ hξ =>
      (hC ⟨ξ, hξ, rfl⟩).trans (le_max_right _ _)⟩
  choose cutoffJet hcutoffJet hχbound using hχjet
  let K := ∑ n ∈ Finset.range 6, cutoffJet n
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => hcutoffJet i
  have hKbound (n : ℕ) (hn : n ≤ 5) (ξ : Vec3) (hξ : ξ ∈ ball) :
      ‖iteratedFDeriv ℝ n χ ξ‖ ≤ K :=
    (hχbound n ξ hξ).trans (Finset.single_le_sum (fun i _ => hcutoffJet i)
      (Finset.mem_range.mpr (by omega)))
  let C : ℝ := 12 * max 1 2 * (2 ^ (5 : ℕ) * K) * volume.real ball
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro E F iE iEc iF iFc A hA M hM hjet
  let σ := annularLocalize ψ A
  let annulus : Set Vec3 := (fun ξ : Vec3 => ‖ξ‖) ⁻¹' Icc (1 / 2 : ℝ) 2
  -- the localized symbol is supported in the annulus
  have hsupp : tsupport σ ⊆ annulus := by
    apply closure_minimal _ (isClosed_Icc.preimage continuous_norm)
    intro ξ hξ
    refine ⟨le_of_not_gt ?_, le_of_not_gt ?_⟩
    · intro h
      exact hξ (annularLocalize_zero_of_small hunit A ξ h.le)
    · intro h
      exact hξ (annularLocalize_zero_of_large hout A ξ h.le)
  have hball : tsupport σ ⊆ ball := fun ξ hξ => by
    simpa only [ball, Metric.mem_closedBall, dist_zero_right] using (hsupp hξ).2
  -- the Leibniz rule on the annulus: derivatives of `σ` up to order five are at most `2 ^ 5 K M`
  have hderiv (n : ℕ) (hn : n ≤ 5) (ξ : Vec3) :
      ‖iteratedFDeriv ℝ n σ ξ‖ ≤ (2 ^ (5 : ℕ) * K) * M := by
    by_cases hξ : ξ ∈ annulus
    · have hmin : (1 / 2 : ℝ) ≤ ‖ξ‖ := hξ.1
      have hmax : ‖ξ‖ ≤ 2 := hξ.2
      have hξb : ξ ∈ ball := by simpa only [ball, Metric.mem_closedBall, dist_zero_right]
      let s : Set Vec3 := {0}ᶜ
      have hs : IsOpen s := isOpen_compl_singleton
      have hξs : ξ ∈ s := by
        change ξ ∉ ({0} : Set Vec3)
        simp only [mem_singleton_iff]
        exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by norm_num) hmin))
      have hAs : ContDiffOn ℝ ∞ A s := hA
      have h := norm_iteratedFDerivWithin_smul_le hχ.contDiffOn hAs hs.uniqueDiffOn hξs
        (n := n) (by simp)
      rw [iteratedFDerivWithin_of_isOpen n hs hξs] at h
      have hχwithin (i : ℕ) : iteratedFDerivWithin ℝ i χ s ξ = iteratedFDeriv ℝ i χ ξ :=
        iteratedFDerivWithin_of_isOpen i hs hξs
      have hAwithin (i : ℕ) : iteratedFDerivWithin ℝ i A s ξ = iteratedFDeriv ℝ i A ξ :=
        iteratedFDerivWithin_of_isOpen i hs hξs
      simp only [hχwithin, hAwithin] at h
      refine h.trans ?_
      calc
        _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * K * M := by
          apply Finset.sum_le_sum
          intro i hi
          have hin := Finset.mem_range.mp hi
          gcongr
          · exact hKbound i (by omega) ξ hξb
          · exact hjet (n - i) ((Nat.sub_le _ _).trans hn) ξ hmin hmax
        _ = ((2 : ℝ) ^ n * K) * M := by
          have hchoose : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
            exact_mod_cast Nat.sum_range_choose n
          rw [← Finset.sum_mul, ← Finset.sum_mul, hchoose]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hK) hM
    · rw [Function.notMem_support.mp (fun h => hξ (hsupp (support_iteratedFDeriv_subset n h))),
        norm_zero]
      positivity
  refine (multiplierDerivativeMass_le_of_support hball hderiv).trans_eq ?_
  unfold C
  ring

/-- The homogeneous multiplier bound uses a constant independent of its value spaces. Let `ψ` be
a smooth function on `ℝ³` that is one on the unit ball and zero at norm at least two. There is
`C ≥ 0` such that for all complex Banach spaces `E`, `F` and every symbol `A` with values in the
bounded operators from `E` to `F` that is smooth away from zero, the operator
`homogeneousHalfHolderMultiplier` with symbol `A` and cutoff `ψ` has norm at most
`C * multiplierDerivativeMass (annularLocalize ψ A) + ‖A 0‖` on half-Hölder fields. This is the
bound (A.6) of the paper with the dependence on the symbol made explicit, and with one constant
for the two value spaces of Lemma A.2 and for all lengths of the time interval
(`Euler.Torus.Endpoint.FreezingConcreteMultipliers`, `Euler.Torus.Endpoint.MixedProjectionUniform`).
The proof starts from `norm_homogeneousHalfHolderMultiplier_le` and bounds the constant of the
blocks, a moment of the kernel, by `compactMultiplierKernel_halfMoment_le`. -/
theorem exists_norm_universal_homogeneousHalfHolderMultiplier_le_mass
    {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1)
    (hout : ∀ ξ, 2 ≤ ‖ξ‖ → ψ ξ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
        [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [CompleteSpace E],
      ∀ {A : Vec3 → E →L[ℂ] F} (hA : ContDiffOn ℝ ∞ A ({0}ᶜ : Set Vec3)),
        ‖homogeneousHalfHolderMultiplier hψ hunit hout hA‖ ≤
          C * multiplierDerivativeMass (annularLocalize ψ A) + ‖A 0‖ := by
  let B := ∫ y, ‖iteratedFDeriv ℝ 1
    (cutoffSchwartzKernel (fun ξ h => hout ξ h.le) hψ : Vec3 → ℂ) y‖
  let J := ∫ y : Vec3, (1 + ‖y‖) ^ (-(4 : ℝ))
  let C₀ : ℝ := 32 * ((1 + 2 * Real.pi) * (4 : ℝ) ^ 5)
  let C : ℝ := 14 * max 1 (8 * B) * C₀ * J
  have hJ : 0 ≤ J := integral_nonneg fun _ => by positivity
  have hmax : 0 ≤ max 1 (8 * B) := zero_le_one.trans (le_max_left _ _)
  refine ⟨C, by unfold C C₀; positivity, ?_⟩
  intro E F iE iEc iF iFc iCF iCE A hA
  apply (norm_homogeneousHalfHolderMultiplier_le hψ hunit hout hA).trans
  apply add_le_add_left
  let σ := annularLocalize ψ A
  let hc := annularLocalize_compact hout A
  let hs := annularLocalize_smooth hψ hunit hA
  have hmoment := compactMultiplierKernel_halfMoment_le hc hs
  change 14 * (max 1 (8 * B) * ∫ y, ‖compactMultiplierKernel hc hs y‖ * Real.sqrt ‖y‖) ≤
    C * multiplierDerivativeMass σ
  calc
    _ ≤ 14 * (max 1 (8 * B) * ((32 * ((1 + 2 * Real.pi) * (4 : ℝ) ^ 5 *
        multiplierDerivativeMass σ)) * J)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmoment hmax) (by norm_num)
    _ = _ := by dsimp only [C, C₀]; ring

end

end TorusEuler
