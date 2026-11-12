/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Packets.Budgets.Homogeneity
import Euler.Original.Transverse.Packets.Primary.Homogeneity
import Euler.Analysis.Parameters.Sobolev.Algebra.Scaling
import Euler.Analysis.Time.Gluing.Elapsed.Weight

/-!
# Arbitrary forcing amplitudes

The transverse inverse is linear, so a bound proved for forcing of unit amplitude transfers to
any amplitude by scaling. The transfer applies to the joined inverse of §3.4 and lets one
radius serve every amplitude in Lemma 3.2(b).

## Main results

* `pair_amplitude_bound`: an operator homogeneous in the pair (forcing, initial data) and bounded
  at unit amplitude is bounded with factor `A` at amplitude `A`.
* `amplitude_bound`: the same for an operator of the forcing alone.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4: Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2, 7, 8.3 and 8.4.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.PacketProfileRecursion Euler.ContinuousTimeWeight
  Euler.ParameterWordGevrey Euler.Gevrey
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} {ι : Type*} [Fintype ι]

/-- An operator that is homogeneous in the pair (forcing, initial data) and bounded at unit
amplitude is bounded with factor `A` when the forcing and the initial data both have amplitude
`A`. -/
theorem pair_amplitude_bound
    (S : ∀ {r : VectorField}, Forcing P D r → InitialData P D → C(Icc (0 : ℝ) D.T, LiftL2 P))
    (hs : ∀ {r} (G : Forcing P D r) (I : InitialData P D),
      ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (S G I)))
    (hm : ∀ {r r'} (G : Forcing P D r) (H : Forcing P D r') (I J : InitialData P D) (a : ℝ),
      H.path = a • G.path → J.value = a • I.value → S H J = a • S G I)
    (g : C(Icc (0 : ℝ) D.T, ℝ)) (hg : ∀ t, 0 < g t)
    (directions : ι → LiftTangent) (q : ℕ) (R C : ℝ) (d e : ℕ)
    (hunit : ∀ {r} (G : Forcing P D r) (I : InitialData P D),
      (∀ n, block directions q (fun a ↦ pathTranslate P a
        (normalize g hg (HistoryData.forcingPath G))) n 0 ≤ majorant R d n) →
      (∀ n, block directions q (fun a ↦ translate P a (I.value : CylinderL2 P U)) n 0 ≤
          majorant R d n) →
      ∀ n, block directions q (fun a ↦ pathTranslate P a (normalize g hg (S G I))) n 0 ≤ C *
        majorant R e n)
    {r : VectorField} (G : Forcing P D r) (I : InitialData P D) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ n, block directions q (fun a ↦ pathTranslate P a
      (normalize g hg (HistoryData.forcingPath G))) n 0 ≤ A * majorant R d n)
    (hi : ∀ n, block directions q (fun a ↦ translate P a (I.value : CylinderL2 P U)) n 0 ≤ A *
      majorant R d n)
    (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a (normalize g hg (S G I))) n 0 ≤
      (C*A)*majorant R e n := by
  by_cases hz : A = 0
  · have hf := value_zero_of_block_zero_bound directions q
      (fun a ↦ pathTranslate P a (normalize g hg (HistoryData.forcingPath G))) 0
      (by simpa only [hz,zero_mul] using hb 0)
    have ht : pathTranslate P 0 (normalize g hg (HistoryData.forcingPath G)) =
        normalize g hg (HistoryData.forcingPath G) := by norm_num
    rw [ht] at hf
    have hfull : HistoryData.forcingPath G = 0 := by
      have he := congrArg (weight g) hf
      rw [weight_normalize,map_zero] at he
      exact he
    have hp : G.path = 0 := by
      have he := congrArg (projectPath P D.support D.support_measurable) hfull
      rw [project_include,map_zero] at he
      exact he
    have hinitial := value_zero_of_block_zero_bound directions q
      (fun a ↦ translate P a (I.value : CylinderL2 P U)) 0
      (by simpa only [hz,zero_mul] using hi 0)
    rw [translate_zero] at hinitial
    have hv : I.value = 0 := Subtype.ext hinitial
    have hS : S G I = 0 := by
      have he := hm G G I I 0 (hp.trans (zero_smul ℝ G.path).symm)
        (hv.trans (zero_smul ℝ I.value).symm)
      simpa only [zero_smul] using he
    simp only [hS,map_zero,block_zero_function,hz,mul_zero,zero_mul,le_refl]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hz)
    let H := G.smul A⁻¹
    let J := I.smul A⁻¹
    have hinput : HistoryData.forcingPath H = A⁻¹ • HistoryData.forcingPath G := by rfl
    have hH (j : ℕ) : block directions q (fun a ↦ pathTranslate P a
        (normalize g hg (HistoryData.forcingPath H))) j 0 ≤ majorant R d j := by
      have he : (fun a ↦ pathTranslate P a (normalize g hg (HistoryData.forcingPath H))) =
          fun a ↦ A⁻¹ • pathTranslate P a (normalize g hg (HistoryData.forcingPath G)) := by
        funext a
        rw [hinput,map_smul,map_smul]
      rw [he]
      simpa only [one_mul] using block_normalize_bound directions q
        (fun a ↦ pathTranslate P a (normalize g hg (HistoryData.forcingPath G)))
        (normalize_orbit_contDiff P g hg _ G.path_orbit) A hApos R 1 d j 0
        (by simpa only [one_mul] using hb j)
    have hJ (j : ℕ) : block directions q
        (fun a ↦ translate P a (J.value : CylinderL2 P U)) j 0 ≤ majorant R d j := by
      have he : (fun a ↦ translate P a (J.value : CylinderL2 P U)) =
          fun a ↦ A⁻¹ • translate P a (I.value : CylinderL2 P U) := by
        funext a
        change translate P a (A⁻¹ • (I.value : CylinderL2 P U)) = _
        rw [map_smul]
      rw [he]
      simpa only [one_mul] using block_normalize_bound directions q
        (fun a ↦ translate P a (I.value : CylinderL2 P U)) I.orbit A hApos R 1 d j 0
        (by simpa only [one_mul] using hi j)
    have hrestore : S G I = A • S H J := by
      rw [hm G H I J A⁻¹ rfl rfl,smul_smul,mul_inv_cancel₀ hz,one_smul]
    exact (block_restore_bound directions q
      (fun a ↦ pathTranslate P a (normalize g hg (S H J)))
      (fun a ↦ pathTranslate P a (normalize g hg (S G I)))
      (normalize_orbit_contDiff P g hg (S H J) (hs H J)) A hA
      (fun a ↦ by rw [hrestore,map_smul,map_smul]) R C e n 0
      (hunit H J hH hJ n)).trans_eq (by ring)

/-- A homogeneous operator's unit-amplitude bound extends to every nonnegative amplitude without
changing its radius or its derivative shifts. -/
theorem amplitude_bound
    (S : ∀ {r : VectorField}, Forcing P D r → C(Icc (0 : ℝ) D.T, LiftL2 P))
    (hs : ∀ {r} (G : Forcing P D r), ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (S G)))
    (hm : ∀ {r r'} (G : Forcing P D r) (H : Forcing P D r') (a : ℝ),
      H.path = a • G.path → S H = a • S G)
    (g : C(Icc (0 : ℝ) D.T, ℝ)) (hg : ∀ t, 0 < g t)
    (directions : ι → LiftTangent) (q : ℕ) (R C : ℝ) (d e : ℕ)
    (hunit : ∀ {r} (G : Forcing P D r),
      (∀ n, block directions q (fun a ↦ pathTranslate P a
        (normalize g hg (HistoryData.forcingPath G))) n 0 ≤ majorant R d n) →
      ∀ n, block directions q (fun a ↦ pathTranslate P a (normalize g hg (S G))) n 0 ≤ C *
        majorant R e n)
    {r : VectorField} (G : Forcing P D r) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ n, block directions q (fun a ↦ pathTranslate P a
      (normalize g hg (HistoryData.forcingPath G))) n 0 ≤ A * majorant R d n)
    (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a (normalize g hg (S G))) n 0 ≤
      (C*A)*majorant R e n :=
  pair_amplitude_bound (fun G _ ↦ S G) (fun G _ ↦ hs G) (fun G H _ _ a he _ ↦ hm G H a he) g hg
    directions q R C d e (fun G _ hf _ ↦ hunit G hf) G (InitialData.zero (P := P) D) A hA hb
    (fun n ↦ by
      simpa only [InitialData.zero, ZeroMemClass.coe_zero, map_zero, block_zero_function] using
        (block_nonneg directions q _ n 0).trans (hb n)) n

end Euler.TransversePacketProvider
