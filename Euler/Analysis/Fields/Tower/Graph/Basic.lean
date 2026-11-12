/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Graph.Path
public import Euler.Correction.AllOrder.Correction.Data

/-!
# Graph restrictions of field tower derivatives

For a field tower on `ℝ³ × ℝ/Pℤ`, a smooth representative `f`, and a continuous phase
`θ : ℝ³ → ℝ/Pℤ`, the graph restriction `x ↦ ∂_w f(t, x, θ(x))` of every derivative word is a
continuous path in `L²(ℝ³)`. The trace estimate costs one angular derivative and no frequency
factor: `‖graph‖²_{L²} ≤ (2/P + 2P) ‖A(t)‖²_{Hᵠ}` for any order `q ≥ n + 1`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.AllOrderCorrectionData.FieldTower

open Set MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CylinderSobolev Euler.StrongSmoothJet Euler.MetricTransport
  Euler.TransportDerivatives Euler.CylinderGraphTrace
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (A : Euler.AllOrderCorrectionData.FieldTower P T)

/-- The word `w` of length `n ≤ s` of the `Hˢ` realization, as a continuous path in `L²` of the
cylinder. -/
def derivativeWordPath (s n : ℕ) (w : Fin n → Fin 4) (hn : n ≤ s) :
    C(Icc (0 : ℝ) T,LiftL2 P) :=
  (wordOperator P (⟨⟨n,Nat.lt_succ_of_le hn⟩,w⟩ : SobolevWord s)).compLeftContinuous
    ℝ (Icc (0 : ℝ) T) (A.realization s)

variable (f : Icc (0 : ℝ) T → LiftDomain P → ℝ^3)
  (hf : ∀ t x, ContDiff ℝ ∞ (localFieldLift P (f t) x))
  (hrep : ∀ t, (A.field t : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] f t)

include hf hrep in
/-- The word path is a.e. the iterated derivative `∂_w f(t)` of any smooth representative. -/
private theorem derivativeWordPath_ae (s n : ℕ) (w : Fin n → Fin 4) (hn : n ≤ s)
    (t : Icc (0 : ℝ) T) :
    (A.derivativeWordPath s n w hn t : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P]
      iteratedFieldDerivative P w (f t) := by
  have h := jet_word_ae P hn (value P (A.realization s t))
    (toJet P (A.realization s t)) w (f t)
    (by simpa only [A.value_eq] using hrep t) (hf t)
  rw [toJet_word P (A.realization s t) hn w] at h
  exact h

/-- Each word path is bounded by the `Hˢ` norm. -/
private theorem derivativeWordPath_norm_le (s n : ℕ) (w : Fin n → Fin 4) (hn : n ≤ s)
    (t : Icc (0 : ℝ) T) :
    ‖A.derivativeWordPath s n w hn t‖ ≤ ‖A.realization s t‖ :=
  word_norm_le P (A.realization s t) (⟨⟨n,Nat.lt_succ_of_le hn⟩,w⟩ : SobolevWord s)

variable (θ : ℝ^3 → AddCircle P) (hθ : Continuous θ)

include hf hrep in
/-- The angular derivative of `∂_w f(t)` is the word `0 :: w` of any realization of order
`q ≥ n + 1`. -/
private theorem graphWord_angular_ae (n : ℕ) (w : Fin n → Fin 4)
    (q : ℕ) (hq : n + 1 ≤ q) (t : Icc (0 : ℝ) T) :
    (A.derivativeWordPath q (n+1) (Fin.cons 0 w) hq t :
      LiftDomain P → ℝ^3) =ᵐ[liftMeasure P]
      fieldDerivative P (0,1) (iteratedFieldDerivative P w (f t)) := by
  simpa only [iteratedFieldDerivative_succ,Fin.cons_zero,Fin.tail_cons,
    standardDirection_zero] using
    A.derivativeWordPath_ae f hf hrep q (n+1) (Fin.cons 0 w) hq t

/-- The graph restriction `x ↦ ∂_w f(t, x, θ(x))` of the word `w`, as a continuous path in
`L²(ℝ³)`. -/
@[expose] def graphWordPath (n : ℕ) (w : Fin n → Fin 4) :
    C(Icc (0 : ℝ) T, Lp (ℝ^3) 2 (volume : Measure (ℝ^3))) :=
  Euler.CylinderGraphTrace.graphPath P
    (A.derivativeWordPath (n+1) n w (by omega))
    (A.derivativeWordPath (n+1) (n+1) (Fin.cons 0 w) le_rfl)
    (fun t ↦ iteratedFieldDerivative P w (f t))
    (fun t ↦ iteratedFieldDerivative_smooth P w (f t) (hf t))
    (by exact A.derivativeWordPath_ae f hf hrep (n+1) n w (by omega))
    (by exact A.graphWord_angular_ae f hf hrep n w (n+1) le_rfl) θ hθ

/-- The graph word path is a.e. the graph restriction of `∂_w f(t)`. -/
theorem graphWordPath_ae (n : ℕ) (w : Fin n → Fin 4) (t : Icc (0 : ℝ) T) :
    (A.graphWordPath f hf hrep θ hθ n w t : ℝ^3 → ℝ^3) =ᵐ[volume]
      fun x ↦ iteratedFieldDerivative P w (f t) (x, θ x) :=
  graphPathValue_ae P _ _ _ _ _ _ θ hθ t

/-- Trace bound: `‖graphWordPath t‖² ≤ (2/P + 2P) ‖A(t)‖²_{Hᵠ}` for every `q ≥ n + 1`. -/
theorem graphWordPath_norm_sq_le (n : ℕ) (w : Fin n → Fin 4)
    (q : ℕ) (hq : n + 1 ≤ q) (t : Icc (0 : ℝ) T) :
    ‖A.graphWordPath f hf hrep θ hθ n w t‖^2 ≤
      (2/P+2*P)*‖A.realization q t‖^2 := by
  have h := graph_norm_sq_le P
    (iteratedFieldDerivative P w (f t))
    (iteratedFieldDerivative_smooth P w (f t) (hf t))
    (A.derivativeWordPath q n w (by omega) t)
    (A.derivativeWordPath q (n+1) (Fin.cons 0 w) hq t)
    (A.derivativeWordPath_ae f hf hrep q n w (by omega) t)
    (A.graphWord_angular_ae f hf hrep n w q hq t) θ hθ _
    (A.graphWordPath_ae f hf hrep θ hθ n w t)
  have h0 := pow_le_pow_left₀ (norm_nonneg _)
    (A.derivativeWordPath_norm_le q n w (by omega) t) 2
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    (A.derivativeWordPath_norm_le q (n+1) (Fin.cons 0 w) hq t) 2
  have hP : 0 < P := Fact.out
  calc
    _ ≤ _ := h
    _ ≤ (2/P)*‖A.realization q t‖^2+(2*P)*‖A.realization q t‖^2 :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
        (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ = _ := by ring

end Euler.AllOrderCorrectionData.FieldTower
