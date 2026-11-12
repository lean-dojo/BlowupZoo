/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Algebra.Real

import Euler.Analysis.Sobolev.Embedding.StrongSmoothJet
public import Euler.Analysis.Sobolev.Words.Level
public import Euler.Analysis.Transport.Commutator.FunctionalVelocity

/-!
# Norms of the transport drift

The drift in §3.6 is `b = (κ(zₐ + e), m₀ · (zₐ + e))`, a fixed linear map applied to the velocity.
Its size is measured by applying that map to each derivative word before taking norms, which keeps
the cancellations inside the map. The level, block and weighted drift norms are continuous and
subadditive, are compared with the weighted Sobolev norm of the velocity, and agree with the
classical norms on smooth representatives.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevDriftNorm

open MeasureTheory Filter Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.MetricTransport Euler.H6Pressure Euler.H6Nonlinear
  Euler.JetProductBounds Euler.SobolevGevreyOperators Euler.FunctionalVelocity Euler.StrongSmoothJet
  Euler.RealCylinder
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Postcomposition of a derivative coordinate with the fixed drift map. -/
def driftWordOperator {s : ℕ} (L : ℝ^3 →L[ℝ] ℝ^4) (w : SobolevWord s) :
    SobolevSpace period s →L[ℝ] Lp (ℝ^4) 2 (liftMeasure period) :=
  (L.compLpL 2 (liftMeasure period)).comp (wordOperator period w)

/-- The exact sum of L² norms of drift derivatives at one total derivative order. -/
@[expose] def driftLevelNorm {s : ℕ} (n : ℕ) (L : ℝ^3 →L[ℝ] ℝ^4)
    (u : SobolevSpace period s) : ℝ :=
  ∑ w : Fin n → Fin 4, ‖L.compLpL 2 (liftMeasure period) ((toJet period u).word w)‖

/-- The drift norm at one external order, including all derivatives in the fixed base Sobolev
block. -/
@[expose] def driftBlockNorm {s : ℕ} (q n : ℕ) (L : ℝ^3 →L[ℝ] ℝ^4)
    (u : SobolevSpace period s) : ℝ :=
  ∑ r ∈ Finset.range (q+1), driftLevelNorm period (n+r) L u

/-- The weighted drift norm, retaining cancellations in the fixed velocity map. -/
@[expose] def weightedDriftNorm {s : ℕ} (q N : ℕ) (ρ : ℝ) (L : ℝ^3 →L[ℝ] ℝ^4)
    (u : SobolevSpace period s) : ℝ :=
  ∑ n ∈ Finset.range (N+1), Euler.PacketWeights.weight ρ n * driftBlockNorm period q n L u

/-- The drift applied to a jet word is the corresponding drift word operator. -/
private theorem driftWordOperator_eq {s n : ℕ} (hn : n ≤ s) (L : ℝ^3 →L[ℝ] ℝ^4)
    (w : Fin n → Fin 4) (u : SobolevSpace period s) :
    L.compLpL 2 (liftMeasure period) ((toJet period u).word w) =
      driftWordOperator period L ⟨⟨n, Nat.lt_succ_of_le hn⟩, w⟩ u := by
  rw [toJet_word period u hn]
  rfl

/-- The drift level norm is nonnegative. -/
private theorem driftLevelNorm_nonneg {s : ℕ} (n : ℕ) (L : ℝ^3 →L[ℝ] ℝ^4)
    (u : SobolevSpace period s) : 0 ≤ driftLevelNorm period n L u :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- The drift block norm is nonnegative. -/
private theorem driftBlockNorm_nonneg {s : ℕ} (q n : ℕ) (L : ℝ^3 →L[ℝ] ℝ^4)
    (u : SobolevSpace period s) : 0 ≤ driftBlockNorm period q n L u :=
  Finset.sum_nonneg fun _ _ ↦ driftLevelNorm_nonneg period _ L u

/-- The weighted drift norm is nonnegative. -/
theorem weightedDriftNorm_nonneg {s : ℕ} (q N : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (L : ℝ^3 →L[ℝ] ℝ^4) (u : SobolevSpace period s) :
    0 ≤ weightedDriftNorm period q N ρ L u :=
  Finset.sum_nonneg fun n _ ↦ mul_nonneg (Euler.PacketWeights.weight_pos hρ n).le
    (driftBlockNorm_nonneg period q n L u)

/-- Valid drift coordinates are continuous on the complete finite Sobolev space. -/
private theorem continuous_driftLevelNorm {s n : ℕ} (hn : n ≤ s) (L : ℝ^3 →L[ℝ] ℝ^4) :
    Continuous (driftLevelNorm period (s := s) n L) := by
  unfold driftLevelNorm
  apply continuous_finsetSum
  intro w _
  simp_rw [driftWordOperator_eq period hn]
  exact (driftWordOperator period L ⟨⟨n, Nat.lt_succ_of_le hn⟩, w⟩).continuous.norm

/-- The drift block norm is continuous on the finite Sobolev space. -/
private theorem continuous_driftBlockNorm {s q n : ℕ} (h : n + q ≤ s) (L : ℝ^3 →L[ℝ] ℝ^4) :
    Continuous (driftBlockNorm period (s := s) q n L) := by
  apply continuous_finsetSum
  intro r hr
  exact continuous_driftLevelNorm period (by have := Finset.mem_range.mp hr; omega) L

/-- Joint continuity in radius and field follows from finite sums of continuous linear
coordinates. -/
private theorem continuous_weightedDriftNorm_pair {s : ℕ} (q N : ℕ) (hN : N + q ≤ s)
    (L : ℝ^3 →L[ℝ] ℝ^4) :
    Continuous (fun p : ℝ × SobolevSpace period s ↦ weightedDriftNorm period q N p.1 L p.2) := by
  apply continuous_finsetSum
  intro n hn
  have hw : Continuous (fun p : ℝ × SobolevSpace period s ↦ Euler.PacketWeights.weight p.1 n) := by
    unfold Euler.PacketWeights.weight
    fun_prop
  exact hw.mul ((continuous_driftBlockNorm period
    (by have := Finset.mem_range.mp hn; omega : n+q ≤ s) L).comp continuous_snd)

/-- The weighted drift norm is continuous on the finite Sobolev space. -/
theorem continuous_weightedDriftNorm {s : ℕ} (q N : ℕ) (hN : N + q ≤ s) (ρ : ℝ)
    (L : ℝ^3 →L[ℝ] ℝ^4) : Continuous (weightedDriftNorm period (s := s) q N ρ L) :=
  (continuous_weightedDriftNorm_pair period q N hN L).comp (continuous_const.prodMk continuous_id)

/-- The drift norm is subadditive without discarding its directional cancellations. -/
private theorem driftLevelNorm_add_le {s n : ℕ} (hn : n ≤ s) (L : ℝ^3 →L[ℝ] ℝ^4)
    (u v : SobolevSpace period s) :
    driftLevelNorm period n L (u + v) ≤ driftLevelNorm period n L u +
      driftLevelNorm period n L v := by
  unfold driftLevelNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  simp_rw [driftWordOperator_eq period hn]
  rw [map_add]
  exact norm_add_le _ _

/-- Triangle inequality for the weighted drift norm. -/
theorem weightedDriftNorm_add_le {s : ℕ} (q N : ℕ) (hN : N + q ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (L : ℝ^3 →L[ℝ] ℝ^4) (u v : SobolevSpace period s) :
    weightedDriftNorm period q N ρ L (u+v) ≤
      weightedDriftNorm period q N ρ L u + weightedDriftNorm period q N ρ L v := by
  unfold weightedDriftNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Euler.PacketWeights.weight_pos hρ n).le
  unfold driftBlockNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun r hr ↦ driftLevelNorm_add_le period
    (by have := Finset.mem_range.mp hn; have := Finset.mem_range.mp hr; omega) L u v

/-- The drift level norm is at most `‖L‖` times the Sobolev level norm. This coarse comparison
is used for the correction field, not for the prescribed drift. -/
private theorem driftLevelNorm_le {s : ℕ} (n : ℕ) (L : ℝ^3 →L[ℝ] ℝ^4)
    (u : SobolevSpace period s) :
    driftLevelNorm period n L u ≤ ‖L‖ * levelNorm period (toJet period u) n := by
  rw [levelNorm_eq_words, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ ↦
    ((L.compLpL 2 (liftMeasure period)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right L.norm_compLpL_le (norm_nonneg _))

/-- The weighted drift norm is at most `‖L‖` times the weighted Sobolev norm. -/
private theorem weightedDriftNorm_le_weightedNorm {s : ℕ} (q N : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (L : ℝ^3 →L[ℝ] ℝ^4) (u : SobolevSpace period s) :
    weightedDriftNorm period q N ρ L u ≤ ‖L‖ * weightedNorm period q N ρ u := by
  unfold weightedDriftNorm weightedNorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have h : driftBlockNorm period q n L u ≤ ‖L‖ * blockNorm period (toJet period u) q n := by
    unfold driftBlockNorm blockNorm
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ ↦ driftLevelNorm_le period (n+r) L u
  exact (mul_le_mul_of_nonneg_left h (Euler.PacketWeights.weight_pos hρ n).le).trans_eq (by ring)

/-- For four contractive coordinate functionals, the weighted drift norm is at most twice the
weighted Sobolev norm. -/
theorem weightedDriftNorm_velocityMap_le {s : ℕ} (q N : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) (u : SobolevSpace period s) :
    weightedDriftNorm period q N ρ (velocityMap L) u ≤ 2 * weightedNorm period q N ρ u :=
  (weightedDriftNorm_le_weightedNorm period q N ρ hρ (velocityMap L) u).trans
    (mul_le_mul_of_nonneg_right (velocityMap_norm_le_two L hL)
          (weightedNorm_nonneg period q N ρ hρ u))

section Classical

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- External-word Sobolev blocks equal the sum over the corresponding total derivative orders. -/
private theorem wordSobolevNorm_eq_total (q n : ℕ) (f : LiftDomain period → F) :
    wordSobolevNorm period q n f = ∑ r ∈ Finset.range (q+1),
      ∑ w : Fin (n + r) → Fin 4,
        (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal := by
  induction n generalizing f with
  | zero =>
    simp only [wordSobolevNorm_zero, liftSobolevNorm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Nat.zero_add]
  | succ n ih =>
    rw [wordSobolevNorm_succ]
    simp_rw [ih]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [show n+1+r = (n+r)+1 by omega, ← Fintype.sum_prod_type']
    symm
    exact Fintype.sum_equiv (Euler.SpatialSobolevInverse.SpatialJet.wordSnocEquiv (n+r))
      (fun w ↦ (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal)
      (fun v ↦ (eLpNorm (iteratedFieldDerivative period v.2
        (Euler.TransportDerivatives.fieldDerivative period (standardDirection v.1) f)) 2
            (liftMeasure period)).toReal)
      (fun w ↦ by
        change (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal =
          (eLpNorm (iteratedFieldDerivative period (Fin.init w)
            (Euler.TransportDerivatives.fieldDerivative period
                    (standardDirection (w (Fin.last (n + r)))) f)) 2
              (liftMeasure period)).toReal
        rw [word_init_last period w f])

end Classical

/-- Each postcomposed strong word agrees almost everywhere with the classical drift derivative. -/
private theorem driftWord_ae {s n : ℕ} (hn : n ≤ s) (L : ℝ^3 →L[ℝ] ℝ^4)
    (w : Fin n → Fin 4) (u : SobolevSpace period s) (f : LiftDomain period → ℝ^3)
    (hu : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    (L.compLpL 2 (liftMeasure period) ((toJet period u).word w) : LiftDomain period → ℝ^4)
      =ᵐ[liftMeasure period] iteratedFieldDerivative period w (L ∘ f) := by
  rw [iteratedFieldDerivative_postcomp period L w f hf]
  filter_upwards [L.coeFn_compLpL ((toJet period u).word w),
    jet_word_ae period hn (value period u) (toJet period u) w f hu hf] with x hx hy
  rw [hx, hy]
  rfl

/-- On a smooth representative, the drift level norm is the classical one. -/
private theorem driftLevelNorm_eq_classical {s n : ℕ} (hn : n ≤ s) (L : ℝ^3 →L[ℝ] ℝ^4)
    (u : SobolevSpace period s) (f : LiftDomain period → ℝ^3)
    (hu : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    driftLevelNorm period n L u = ∑ w : Fin n → Fin 4,
      (eLpNorm (iteratedFieldDerivative period w (L ∘ f)) 2 (liftMeasure period)).toReal := by
  apply Finset.sum_congr rfl
  intro w _
  rw [Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae (driftWord_ae period hn L w u f hu hf))

/-- The rough drift block is the classical external-word Sobolev norm on every smooth
representative. -/
private theorem driftBlockNorm_eq_classical {s q n : ℕ} (h : n + q ≤ s) (L : ℝ^3 →L[ℝ] ℝ^4)
    (u : SobolevSpace period s) (f : LiftDomain period → ℝ^3)
    (hu : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    driftBlockNorm period q n L u = wordSobolevNorm period q n (L ∘ f) := by
  rw [wordSobolevNorm_eq_total]
  apply Finset.sum_congr rfl
  intro r hr
  exact driftLevelNorm_eq_classical period (by have := Finset.mem_range.mp hr; omega) L u f hu hf

/-- Exact representative identity for the finite weighted drift norm. -/
theorem weightedDriftNorm_eq_classical {s : ℕ} (q N : ℕ) (hN : N + q ≤ s) (ρ : ℝ)
    (L : ℝ^3 →L[ℝ] ℝ^4) (u : SobolevSpace period s) (f : LiftDomain period → ℝ^3)
    (hu : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    weightedDriftNorm period q N ρ L u =
      ∑ n ∈ Finset.range (N + 1), Euler.PacketWeights.weight ρ n *
        wordSobolevNorm period q n (L ∘ f) := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [driftBlockNorm_eq_classical period (by have := Finset.mem_range.mp hn; omega) L u f hu hf]

end Euler.SobolevDriftNorm
