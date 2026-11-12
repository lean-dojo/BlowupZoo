/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Evolution.Difference
public import Euler.LocalTheory.Sobolev.H3.Norms

/-!
# `H³` stability of Euler solutions

The difference energy bound gives stability. For two Euler evolutions `U` and `V`, the envelope
`40 √(E₃(V - U) + δ²)` majorizes the `H³` difference and satisfies `X' ≤ C (X + X²)`, where `C`
depends on an `H⁴` bound `M` of `U`. A scalar comparison lemma bounds such an `X` by `2ε e^{3CT}`
while this stays below `1/2`. Letting the regularization `δ` equal the initial size gives
`‖V(t) - U(t)‖_{H³} ≤ 640 ε e^{3CT}`. This is the difference estimate of §5.1 used for uniqueness
and convergence, and the bootstrap after (6.5) in §6.2. The constant `1800` of
`stabilityConstant` is `20 · 3600 / 40`: the `3600` of `difference_energy_bound`, the factor `20`
in the derivative of the envelope, and its scale `40`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.1 and 6.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.1 and 19.
-/

public section

section

noncomputable section

namespace EulerOrdinarySobolev

open Set Real

/-- Scalar comparison: `X' ≤ C (X + X²)`, `X(0) ≤ ε` and `2ε e^{3CT} ≤ 1/2` give
`X(t) ≤ 2ε e^{3CT}` on `[0, T]`. -/
private theorem quadratic_stability_within (X X' : ℝ → ℝ) (C ε T : ℝ)
    (hC : 0 < C) (hε : 0 < ε)
    (hsmall : 2 * ε * exp (3 * C * T) ≤ 1 / 2)
    (hcont : ContinuousOn X (Icc 0 T)) (hinit : X 0 ≤ ε)
    (hder : ∀ t ∈ Ico 0 T, HasDerivWithinAt X (X' t) (Icc 0 T) t)
    (hineq : ∀ t ∈ Ico 0 T, X' t ≤ C * (X t + (X t) ^ 2)) :
    ∀ t ∈ Icc 0 T, X t ≤ 2 * ε * exp (3 * C * T) := by
  let F : ℝ → ℝ := fun t ↦ 2 * ε * exp (3 * C * t)
  have hF (t : ℝ) : HasDerivAt F (3 * C * F t) t := by dsimp only [F]; cas
  have hFp (t : ℝ) : 0 < F t := by dsimp [F]; positivity
  have hbound : ∀ t ∈ Icc 0 T, X t ≤ F t := by
    apply image_le_of_deriv_right_lt_deriv_boundary hcont
      (fun t ht ↦ (hder t ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    · simpa only [F, mul_zero, exp_zero, mul_one] using (hinit.trans (by linarith : ε ≤ 2 * ε))
    · exact hF
    · intro t ht he
      have hFt : F t ≤ 1 / 2 := by
        calc
          F t ≤ 2 * ε * exp (3 * C * T) := by dsimp [F]; gcongr; exact ht.2.le
          _ ≤ _ := hsmall
      have hb := hineq t ht
      rw [he] at hb
      have hfsq : (F t) ^ 2 ≤ F t := by nlinarith [hFp t]
      have hh := mul_le_mul_of_nonneg_left hfsq hC.le
      nlinarith [mul_pos hC (hFp t)]
  intro t ht
  apply (hbound t ht).trans
  dsimp [F]
  gcongr
  exact ht.2

end EulerOrdinarySobolev

end

end

section

/-! A regularized H³ norm of the Euler difference satisfies the
quadratic stability inequality. The regularization only removes the
square-root singularity at a vanishing difference. -/

noncomputable section

namespace EulerOrdinarySobolev

open Set Real MeasureTheory Euler.VolterraConvolution
open scoped ContDiff

/-- The stability constant `1 + 1800 C_P (1 + M)` for an `H⁴` bound `M` of the reference
solution. -/
def stabilityConstant (M : ℝ) : ℝ := 1 + 1800 * h3ProductConstant * (1 + M)

/-- The stability constant is positive. -/
theorem stabilityConstant_pos {M : ℝ} (hM : 0 ≤ M) : 0 < stabilityConstant M := by
  have hC := h3ProductConstant_nonneg
  unfold stabilityConstant
  positivity

/-- The difference energy bound in envelope form: with `s = √(e + δ²)`,
`20 e'/s ≤ C (40 s + (40 s)²)`. -/
private theorem regularized_energy_bound (e ep M δ : ℝ) (he : 0 ≤ e) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hp : ep ≤ 3600 * h3ProductConstant * (M + sqrt e) * e) :
    20 * ep / sqrt (e + δ ^ 2) ≤ stabilityConstant M *
      (40 * sqrt (e + δ ^ 2) + (40 * sqrt (e + δ ^ 2)) ^ 2) := by
  let s := sqrt (e + δ ^ 2)
  have hs : 0 < s := sqrt_pos.mpr (by nlinarith)
  have hs2 : s ^ 2 = e + δ ^ 2 := sq_sqrt (by positivity)
  have he2 : e ≤ s ^ 2 := by nlinarith [sq_nonneg δ]
  have hse : sqrt e ≤ 40 * s := by cas
  have hC := h3ProductConstant_nonneg
  have hb : ep ≤ 3600 * h3ProductConstant * (M + 40 * s) * s ^ 2 := by
    apply hp.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hse) (by positivity)) he2
      he (by positivity)
  have hd : 20 * ep / s ≤ 1800 * h3ProductConstant * (M + 40 * s) * (40 * s) := by
    apply (div_le_iff₀ hs).mpr
    exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 20)).trans_eq (by ring)
  apply hd.trans
  have hx : 0 ≤ 40 * s := by positivity
  have ha : (M + 40 * s) * (40 * s) ≤ (1 + M) * (40 * s + (40 * s) ^ 2) := by nlinarith
  calc
    _ = (1800 * h3ProductConstant) * ((M + 40 * s) * (40 * s)) := by ring
    _ ≤ (1800 * h3ProductConstant) * ((1 + M) * (40 * s + (40 * s) ^ 2)) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ = (1800 * h3ProductConstant * (1 + M)) * (40 * s + (40 * s) ^ 2) := by ring
    _ ≤ stabilityConstant M * (40 * s + (40 * s) ^ 2) :=
      mul_le_mul_of_nonneg_right (by unfold stabilityConstant; linarith)
        (add_nonneg hx (sq_nonneg _))

namespace Evolution

variable {T : ℝ} {hT : 0 ≤ T}

/-- The envelope `40 √(E₃(V - U) + δ²)` of the `H³` difference. -/
def normEnvelope (U V : Evolution T hT) (δ : ℝ) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ 40 * sqrt (U.energyPath V t + δ ^ 2),
    continuous_const.mul (((U.energyPath V).continuous.add continuous_const).sqrt)⟩

/-- The derivative `20 E₃'/√(E₃ + δ²)` of the envelope. -/
def envelopeDerivative (U V : Evolution T hT) (δ : ℝ) (t : Icc (0 : ℝ) T) : ℝ :=
  20 * U.energyDerivative V t / sqrt (U.energyPath V t + δ ^ 2)

/-- The difference energy is nonnegative. -/
private theorem energyPath_nonneg (U V : Evolution T hT) (t : Icc (0 : ℝ) T) :
    0 ≤ U.energyPath V t :=
  wordEnergy_nonneg 3 _

/-- The envelope has derivative `envelopeDerivative` on `[0, T]`. -/
private theorem normEnvelope_hasDerivWithinAt (U V : Evolution T hT) (δ : ℝ) (hδ : 0 < δ)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (U.normEnvelope V δ)) (U.envelopeDerivative V δ t)
      (Icc (0 : ℝ) T) t := by
  have he : extendPath T hT (U.energyPath V) t = U.energyPath V t := by
    simp only [extendPath, projIcc_of_mem hT t.property]
  have hp : 0 < U.energyPath V t + δ ^ 2 := by nlinarith [U.energyPath_nonneg V t]
  have h := (((U.energy_hasDerivWithinAt V t).add_const (δ ^ 2)).sqrt (by linarith)).const_mul 40
  have hd : 40 *
      (U.energyDerivative V t / (2 * sqrt (extendPath T hT (U.energyPath V) t + δ ^ 2))) =
      U.envelopeDerivative V δ t := by
    rw [he]
    unfold envelopeDerivative
    ring
  exact h.congr_deriv hd

/-- The envelope satisfies `X' ≤ C (X + X²)` with `C` the stability constant. -/
private theorem envelopeDerivative_bound (U V : Evolution T hT) (M δ : ℝ)
    (hM : ∀ t, WordBound 4 M (U.velocity t)) (hδ : 0 < δ) (t : Icc (0 : ℝ) T) :
    U.envelopeDerivative V δ t ≤ stabilityConstant M *
      (U.normEnvelope V δ t + (U.normEnvelope V δ t) ^ 2) :=
  regularized_energy_bound _ _ M δ (U.energyPath_nonneg V t)
    (wordBound_nonneg (hM t)) hδ (U.energyDerivative_bound V M hM t)

/-- The envelope majorizes the `H³` difference. -/
private theorem normEnvelope_majorizes (U V : Evolution T hT) (δ : ℝ) (t : Icc (0 : ℝ) T) :
    tensorNorm 3 (U.difference V t) ≤ U.normEnvelope V δ t := by
  apply (tensorNorm_le_sqrt_energy _).trans
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ)))
    (by norm_num : (0 : ℝ) ≤ 40)

/-- With `δ = ε`, an initial difference at most `ε` gives an initial envelope at most `320 ε`. -/
private theorem normEnvelope_initial (U V : Evolution T hT) (ε : ℝ) (hε : 0 < ε)
    (hinit : tensorNorm 3 (U.difference V ⟨0, le_rfl, hT⟩) ≤ ε) :
    U.normEnvelope V ε ⟨0, le_rfl, hT⟩ ≤ 320 * ε := by
  have hs := tensorNorm_nonneg 3 (U.difference V ⟨0, le_rfl, hT⟩)
  have hb := energy_le_tensorNorm_sq (U.difference V ⟨0, le_rfl, hT⟩)
  have he := U.energyPath_nonneg V ⟨0, le_rfl, hT⟩
  have hp := pow_le_pow_left₀ hs hinit 2
  have hroot := sq_sqrt (show 0 ≤ U.energyPath V ⟨0, le_rfl, hT⟩ + ε ^ 2 by positivity)
  have hr : sqrt (U.energyPath V ⟨0, le_rfl, hT⟩ + ε ^ 2) ≤ 8 * ε := by
    change U.energyPath V ⟨0, le_rfl, hT⟩ ≤ _ at hb
    nlinarith [sqrt_nonneg (U.energyPath V ⟨0, le_rfl, hT⟩ + ε ^ 2)]
  change 40 * sqrt _ ≤ 320 * ε
  nlinarith

/-- `H³` stability: an initial difference at most `ε` with `640 ε e^{3CT} ≤ 1/2` gives
`‖V(t) - U(t)‖_{H³} ≤ 640 ε e^{3CT}` on `[0, T]`. -/
theorem h3_stability (U V : Evolution T hT) (M ε : ℝ)
    (hM : ∀ t, WordBound 4 M (U.velocity t)) (hε : 0 < ε)
    (hinit : tensorNorm 3 (U.difference V ⟨0, le_rfl, hT⟩) ≤ ε)
    (hsmall : 640 * ε * exp (3 * stabilityConstant M * T) ≤ 1 / 2)
    (t : Icc (0 : ℝ) T) :
    tensorNorm 3 (U.difference V t) ≤ 640 * ε * exp (3 * stabilityConstant M * T) := by
  have hMp := stabilityConstant_pos (wordBound_nonneg (hM ⟨0, le_rfl, hT⟩))
  have hb := quadratic_stability_within
    (extendPath T hT (U.normEnvelope V ε))
    (fun r ↦ U.envelopeDerivative V ε (projIcc 0 T hT r))
    (stabilityConstant M) (320 * ε) T hMp (by positivity)
    (by nlinarith [hsmall]) (extendPath_continuous T hT (U.normEnvelope V ε)).continuousOn
    (by
      simpa only [extendPath, projIcc_of_mem hT ⟨le_rfl, hT⟩] using
        U.normEnvelope_initial V ε hε hinit)
    (fun r hr ↦ by
      have h := U.normEnvelope_hasDerivWithinAt V ε hε ⟨r, hr.1, hr.2.le⟩
      simpa only [projIcc_of_mem hT ⟨hr.1, hr.2.le⟩] using h)
    (fun r hr ↦ by
      simpa only [extendPath, projIcc_of_mem hT ⟨hr.1, hr.2.le⟩] using
        U.envelopeDerivative_bound V M ε hM hε ⟨r, hr.1, hr.2.le⟩)
    t t.property
  apply (U.normEnvelope_majorizes V ε t).trans
  have hb' : U.normEnvelope V ε t ≤ 2 * (320 * ε) * exp (3 * stabilityConstant M * T) := by
    simpa only [extendPath, projIcc_of_mem hT t.property] using hb
  exact hb'.trans_eq (by ring)

end Evolution
end EulerOrdinarySobolev

end

end
