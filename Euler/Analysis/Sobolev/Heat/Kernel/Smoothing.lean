/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Sobolev.Words.Derivatives
public import Euler.Analysis.Pressure.Regularity.JetIdentities

/-!
# Lifting one-derivative smoothing to the Sobolev scale

Suppose a bounded operator on `L²(ℝ³ × 𝕋)` commutes with translations and maps into
fields with strong first derivatives, each bounded by a constant times the input. Then its
derivatives are bounded operators, and applying it to every derivative coordinate adds
one full level to any strong derivative jet. The result is a bounded map `H^q → H^{q+1}`
whose norm does not depend on `q`. This is how the `L²` smoothing estimate for the heat
kernel becomes the one-derivative gain used in §3.6.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevSmoothing

open Euler.LiftedGradientSpace Euler.PressureSpatialRegularity Euler.SpatialSobolevInverse
  Euler.CylinderSobolev Euler.CylinderSobolevSpace
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

variable (A : LiftL2 period →L[ℝ] LiftL2 period) (C : ℝ)
variable (hD : ∀ i : Fin 4, ∀ f : LiftL2 period, ∃ g : LiftL2 period,
  HasDerivAt (fun t ↦ translation period (translationPath period (standardDirection i) t) (A f)) g
      0 ∧
    ‖g‖ ≤ C * ‖f‖)

/-- Uniqueness of strong derivatives makes each smoothing derivative a bounded
linear L² operator, with additivity and homogeneity supplied by that interface. -/
@[expose] def smoothingDerivativeOperator (i : Fin 4) : LiftL2 period →L[ℝ] LiftL2 period :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ Classical.choose (hD i f)
      map_add' := by
        intro f g
        apply (Classical.choose_spec (hD i (f + g))).1.unique
        simpa only [map_add] using
          (Classical.choose_spec (hD i f)).1.fun_add (Classical.choose_spec (hD i g)).1
      map_smul' := by
        intro r f
        apply (Classical.choose_spec (hD i (r • f))).1.unique
        simpa only [map_smul, Pi.smul_def, RingHom.id_apply] using
          (Classical.choose_spec (hD i f)).1.const_smul r }
    C (fun f ↦ (Classical.choose_spec (hD i f)).2)

/-- The bounded derivative operator retains its strong-derivative characterization. -/
theorem smoothingDerivativeOperator_hasDerivAt (i : Fin 4) (f : LiftL2 period) :
    HasDerivAt (fun t ↦ translation period (translationPath period (standardDirection i) t) (A f))
      (smoothingDerivativeOperator period A C hD i f) 0 :=
  (Classical.choose_spec (hD i f)).1

/-- The bounded derivative operator retains the smoothing estimate. -/
private theorem smoothingDerivativeOperator_bound (i : Fin 4) (f : LiftL2 period) :
    ‖smoothingDerivativeOperator period A C hD i f‖ ≤ C * ‖f‖ :=
  (Classical.choose_spec (hD i f)).2

/-- Differentiating a translation-commuting smoothing operator preserves translation commutation. -/
theorem smoothingDerivative_translation
    (hA : ∀ a f, A (translation period a f) = translation period a (A f))
    (i : Fin 4) (a : LiftDomain period) (f : LiftL2 period) :
    translation period a (smoothingDerivativeOperator period A C hD i f) =
      smoothingDerivativeOperator period A C hD i (translation period a f) := by
  have hd := (translation period a).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (smoothingDerivativeOperator_hasDerivAt period A C hD i f)
  have he : (fun t ↦ translation period a
      (translation period (translationPath period (standardDirection i) t) (A f))) =
      fun t ↦ translation period (translationPath period (standardDirection i) t)
        (A (translation period a f)) := by
    funext t
    rw [hA]
    exact translations_commute period a _ _
  change HasDerivAt (fun t ↦ translation period a
    (translation period (translationPath period (standardDirection i) t) (A f)))
    (translation period a (smoothingDerivativeOperator period A C hD i f)) 0 at hd
  rw [he] at hd
  exact hd.unique (smoothingDerivativeOperator_hasDerivAt period A C hD i (translation period a f))

/-- A smoothing operator adds one complete level to any finite strong derivative jet. -/
@[expose] def gainJet {q : ℕ} {f : LiftL2 period}
    (hA : ∀ a f, A (translation period a f) = translation period a (A f))
    (J : SpatialJet period standardDirection q f) : SpatialJet period standardDirection (q + 1)
    (A f) :=
  .succ (fun i ↦ smoothingDerivativeOperator period A C hD i f)
    (fun i ↦ Euler.PressureJetIdentities.SpatialJet.map
      (smoothingDerivativeOperator period A C hD i)
      (smoothingDerivative_translation period A C hD hA i) J)
    (fun i ↦ smoothingDerivativeOperator_hasDerivAt period A C hD i f)

/-- Smoothing has a bound independent of the derivative order. Estimate each word
in the array directly: the empty word costs `‖A‖`, and every nonempty word costs
`C`. Passing through a sum of derivative norms would introduce an unnecessary
factor depending on the Sobolev order. -/
theorem gain_bound {q : ℕ} (hC : 0 ≤ C)
    (hA : ∀ a f, A (translation period a f) = translation period a (A f))
    (u : SobolevSpace period q) :
    ‖jetLift period A (gainJet period A C hD hA) u‖ ≤ max ‖A‖ C * ‖u‖ := by
  change ‖(jetLift period A (gainJet period A C hD hA) u).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg
        (mul_nonneg (le_max_of_le_left (norm_nonneg A)) (norm_nonneg u))).mpr
  rintro ⟨⟨n, hn⟩, w⟩
  cases n with
  | zero =>
    change ‖(gainJet period A C hD hA (toJet period u)).word w‖ ≤ _
    rw [SpatialJet.word_zero]
    exact (A.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (value_norm_le period u) (norm_nonneg A)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u)))
  | succ n =>
    change ‖(gainJet period A C hD hA (toJet period u)).word w‖ ≤ _
    rw [gainJet, SpatialJet.word_succ, Euler.PressureJetIdentities.SpatialJet.map_word]
    have h := smoothingDerivativeOperator_bound period A C hD (w (Fin.last n))
      ((toJet period u).word (Fin.init w))
    rw [toJet_word period u (by omega)] at h
    rw [toJet_word period u (by omega)]
    exact h.trans ((mul_le_mul_of_nonneg_left
      (word_norm_le period u ⟨⟨n, by omega⟩, Fin.init w⟩) hC).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)))

/-- A bounded map H^q to H^(q+1), obtained from L² smoothing derivatives. -/
@[expose] def gainOperator (q : ℕ) (hC : 0 ≤ C)
    (hA : ∀ a f, A (translation period a f) = translation period a (A f)) :
    SobolevSpace period q →L[ℝ] SobolevSpace period (q + 1) :=
  (jetLift period A (gainJet period A C hD hA)).mkContinuous
    (max ‖A‖ C) (gain_bound period A C hD hC hA)

end Euler.SobolevSmoothing
