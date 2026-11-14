/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Profile.Budget.Basic

/-!
# Freezing a packet field at one time

Evaluating a packet field at a fixed time and extending it constantly in time gives a packet
field with the same spatial word bounds. When the word bound is for a field normalized by a time
weight `g`, the frozen field pays `g t`, which keeps the initial amplitude factor of the source.
The profile budgets of the high, corrector and mean parts pass to their frozen versions.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

open scoped ContDiff

namespace Euler.ContinuousTimeFreeze

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Freezing at time `t`: the map sending a path `p` to the constant path with value `p t`. -/
@[expose] def freezePath (t : K) : C(K, E) →L[ℝ] C(K, E) :=
  (ContinuousLinearMap.const ℝ K).comp (ContinuousMap.evalCLM ℝ t)

omit [CompactSpace K] in
/-- Evaluation of a frozen path. -/
@[simp] theorem freezePath_apply (t s : K) (p : C(K, E)) : freezePath t p s = p t := by rfl

/-- Freezing has operator norm at most one. -/
private theorem freezePath_norm (t : K) : ‖freezePath (E := E) t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg p)).2
  intro _
  exact p.norm_coe_le_norm t

end Euler.ContinuousTimeFreeze

namespace Euler.PacketCylinderField.Field

open Set MeasureTheory Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.CylinderSmoothOrbit Euler.CylinderSobolev Euler.ContinuousTimeFreeze
  Euler.ParameterWordGevrey Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}

/-- Freezing commutes with translation. -/
private theorem freezePath_translate (t : Icc (0 : ℝ) T) (p : C(Icc (0 : ℝ) T, LiftL2 P))
    (a : LiftTangent) :
    pathTranslate P a (freezePath t p) = freezePath t (pathTranslate P a p) := by rfl

/-- The packet field frozen at time `t`. -/
@[expose] def freeze (G : Field P T raw) (t : Icc (0 : ℝ) T) :
    Field P T (fun z ↦ raw (t, z.2)) :=
  ofLifted (freezePath t G.path)
    (by
      have he : (fun a : LiftTangent ↦ pathTranslate P a (freezePath t G.path)) =
          freezePath t ∘ (fun a : LiftTangent ↦ pathTranslate P a G.path) :=
        funext (freezePath_translate t G.path)
      rw [he]
      exact (freezePath t).contDiff.comp G.orbit)
    (fun _ ↦ pointField P G.path G.orbit t)
    (fun _ ↦ Euler.MetricTransport.smoothField_continuous P _
      (pointField_smooth P G.path G.orbit t))
    (fun _ ↦ pointField_ae P G.path G.orbit t)
    (fun _ x θ ↦ G.raw_eq t x θ)

/-- The path of a frozen field is the frozen path. -/
@[simp] theorem freeze_path (G : Field P T raw) (t : Icc (0 : ℝ) T) :
    (G.freeze t).path = freezePath t G.path := by rfl

/-- Freezing preserves word bounds. -/
theorem WordBound.freeze {G : Field P T raw} {q d : ℕ} {R A : ℝ}
    (hG : G.WordBound q R A d) (t : Icc (0 : ℝ) T) :
    (G.freeze t).WordBound q R A d := by
  intro n
  have he : (fun a : LiftTangent ↦ pathTranslate P a (G.freeze t).path) =
      freezePath t ∘ (fun a : LiftTangent ↦ pathTranslate P a G.path) :=
    funext (freezePath_translate t G.path)
  rw [he]
  exact (block_comp_clm_le_of_norm_le_one standardDirection q (freezePath (E := LiftL2 P) t)
    (freezePath_norm t) (fun a : LiftTangent ↦ pathTranslate P a G.path) G.orbit n 0).trans (hG n)

/-- The frozen field is the frozen normalized field times `g t`. -/
private theorem freeze_normalized_restore (G : Field P T raw) (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t) (t : Icc (0 : ℝ) T) :
    (G.freeze t).path = (((G.normalized hT g hg).freeze t).smul (g t)).path := by
  apply ContinuousMap.ext
  intro s
  change G.path t = g t • ((g t)⁻¹ • G.path t)
  rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hg t)), one_smul]

/-- A word bound for the normalized field gives one for the frozen field with amplitude
`g t · A`. -/
private theorem WordBound.freeze_normalized {G : Field P T raw} {q d : ℕ} {R A : ℝ}
    (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
    (hG : (G.normalized hT g hg).WordBound q R A d) (t : Icc (0 : ℝ) T) :
    (G.freeze t).WordBound q R (g t*A) d := by
  have h := (hG.freeze t).smul (g t)
  rw [abs_of_pos (hg t)] at h
  exact h.of_path_eq (G.freeze t) (G.freeze_normalized_restore hT g hg t)

end Euler.PacketCylinderField.Field

namespace Euler.PacketCylinderField.ProfileBudget

open Set Euler.PacketProfileRecursion Euler.PacketTimeProfile Euler.PacketShiftArithmetic

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 ≤ T} {support : Set ℝ^3}
  {a : Profile} {G : ProfileRegularity P T hT support a}
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ} {p : ℕ}

/-- Word bound for the frozen high part. -/
theorem high_freeze (hG : ProfileBudget G S R p) (t : Icc (0 : ℝ) T) :
    (G.high.freeze t).WordBound 6 R (S.high p t) (highShift p) := by
  simpa only [mul_one] using hG.high.freeze_normalized hT (S.high p) (S.high_pos p) t

/-- Word bound for the frozen corrector. -/
theorem corrector_freeze (hG : ProfileBudget G S R p) (t : Icc (0 : ℝ) T) :
    (G.corrector.freeze t).WordBound 6 R (S.high p t) (highShift p) := by
  simpa only [mul_one] using hG.corrector.freeze_normalized hT (S.high p) (S.high_pos p) t

/-- Word bound for the frozen mean part. -/
theorem mean_freeze (hG : ProfileBudget G S R p) (t : Icc (0 : ℝ) T) :
    (G.mean.freeze t).WordBound 6 R (S.mean p t) (meanShift p) := by
  simpa only [mul_one] using hG.mean.freeze_normalized hT (S.mean p) (S.mean_pos p) t

end Euler.PacketCylinderField.ProfileBudget
