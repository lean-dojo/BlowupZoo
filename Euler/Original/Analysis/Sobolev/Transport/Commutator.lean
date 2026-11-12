/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Transport.Commutator.FunctionalVelocity
public import Euler.Analysis.Sobolev.Words.Level
public import Euler.Original.Analysis.Gevrey.Correction.Split

/-!
# The external transport commutator

For an external derivative word `w`, the commutator `D^w(z · D e) - z · D(D^w e)` contains no
derivative of `e` beyond order `|w|`. It is a bounded bilinear map on finite Sobolev spaces that
agrees on smooth representatives with the classical commutator, and its Sobolev norm equals the
classical `H⁶` norm of the source. It feeds the commutator terms of the weighted energy estimate
(3.55) in §3.6.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevTransportCommutator

open MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.MetricTransport Euler.SobolevWordLevel Euler.SobolevTransport Euler.SobolevL2Product
  Euler.FunctionalVelocity Euler.H6Nonlinear Euler.VectorCylinder Euler.ExternalTransportCommutator
  Euler.TransportDerivatives
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited seminormed group instance on bounded bilinear maps between Sobolev spaces. -/
local instance commutatorBilinearGroup (q r : ℕ) : SeminormedAddCommGroup
    (SobolevSpace period q →L[ℝ] SobolevSpace period q →L[ℝ] SobolevSpace period r) := inferInstance

/-- The difference `D^w(z · D e) - z · D(D^w e)`, with all operands on their Sobolev domains. -/
@[expose] def externalCommutator {s : ℕ} (hs : 6 ≤ s) (n : ℕ) (w : Fin n → Fin 4) (hn : n + 6 ≤ s)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    SobolevSpace period (s+1) →L[ℝ] SobolevSpace period (s+1) →L[ℝ] SobolevSpace period 6 :=
  ((ContinuousLinearMap.compL ℝ (SobolevSpace period (s + 1)) (SobolevSpace period s)
          (SobolevSpace period 6)
    (wordAtLevel period 6 n w hn)).comp (transportBilinear period hs L hL)) -
  (transportBilinear period (by norm_num : 6 ≤ 6) L hL).bilinearComp
    (restrictOperator period (by omega : 7 ≤ s+1)) (wordAtLevel period 7 n w (by omega : n+7 ≤ s+1))

/-- Explicit Sobolev operands of the transport commutator. -/
theorem externalCommutator_apply {s : ℕ} (hs : 6 ≤ s) (n : ℕ) (w : Fin n → Fin 4) (hn : n + 6 ≤ s)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s + 1)) :
    externalCommutator period hs n w hn L hL u v =
      wordAtLevel period 6 n w hn (transportBilinear period hs L hL u v) -
      transportBilinear period (by norm_num : 6 ≤ 6) L hL
        (restrictOperator period (by omega : 7 ≤ s+1) u)
        (wordAtLevel period 7 n w (by omega : n+7 ≤ s+1) v) := by rfl

/-- The Sobolev transport is the classical transport by its assembled four-dimensional velocity. -/
theorem transport_ae_velocityMap {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s + 1)) (f g : LiftDomain period → ℝ^3)
    (hu : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    (value period (transportBilinear period hs L hL u v) : LiftDomain period → ℝ^3)
      =ᵐ[liftMeasure period]
      transportField period 3 (velocityMap L ∘ f) g := by
  have heq : (fun x ↦ ∑ i : Fin 4, L i (f x) • fieldDerivative period (standardDirection i) g x) =
      transportField period 3 (velocityMap L ∘ f) g := by rfl
  rw [← heq]
  exact transportBilinear_ae period hs L hL u v f g hu hv hg

/-- The difference of a word `Dʷ T` of a Sobolev field `T` that represents `b · ∇e` and an `L²`
field `Y` that represents `b · ∇(Dʷ e)` represents the classical commutator `[Dʷ, b · ∇] e`. -/
theorem transportCommutator_ae_of_terms {s : ℕ} (q n : ℕ) (w : Fin n → Fin 4) (hn : n + q ≤ s)
    (T : SobolevSpace period s) (Y : LiftL2 period) (b : LiftDomain period → ℝ^4)
    (e : LiftDomain period → ℝ^3) (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hT : (value period T : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period]
      transportField period 3 b e)
    (hY : (Y : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period]
      transportField period 3 b (iteratedFieldDerivative period w e)) :
    ((value period (wordAtLevel period q n w hn T) - Y : LiftL2 period) :
        LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] transportCommutator period w b e := by
  filter_upwards [Lp.coeFn_sub (value period (wordAtLevel period q n w hn T)) Y,
      wordAtLevel_ae period q n w hn T _ hT (transportField_smooth period b e hb he), hY]
    with x hx h1 h2
  simp only [Pi.sub_apply] at hx
  exact hx.trans (by rw [h1, h2]; rfl)

/-- On smooth representatives the bounded Sobolev commutator is the classical derivative
commutator. -/
private theorem externalCommutator_ae {s : ℕ} (hs : 6 ≤ s) (n : ℕ) (w : Fin n → Fin 4)
    (hn : n + 6 ≤ s) (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s + 1)) (f g : LiftDomain period → ℝ^3)
    (hu : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    (value period (externalCommutator period hs n w hn L hL u v) : LiftDomain period → ℝ^3)
      =ᵐ[liftMeasure period]
      transportCommutator period w (velocityMap L ∘ f) g := by
  have hw := wordAtLevel_ae period 7 n w (by omega : n+7 ≤ s+1) v g hv hg
  have hsecond := transport_ae_velocityMap period (by norm_num : 6 ≤ 6) L hL
    (restrictOperator period (by omega : 7 ≤ s+1) u) (wordAtLevel period 7 n w (by omega) v)
    f (iteratedFieldDerivative period w g) hu hw (iteratedFieldDerivative_smooth period w g hg)
  rw [externalCommutator_apply]
  change ((valueOperator period 6) (_-_) : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] _
  rw [map_sub]
  exact transportCommutator_ae_of_terms period 6 n w hn (transportBilinear period hs L hL u v)
    _ (velocityMap L ∘ f) g (postcomp_smooth period (velocityMap L) f hf) hg
    (transport_ae_velocityMap period hs L hL u v f g hu hv hg) hsecond

omit [Fact (0 < period)] in
/-- The classical external transport commutator is smooth for smooth fields. -/
private theorem transportCommutator_smooth {n : ℕ} (w : Fin n → Fin 4)
    (b : LiftDomain period → ℝ^4) (g : LiftDomain period → ℝ^3)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (transportCommutator period w b g) x) := by
  intro x
  exact (iteratedFieldDerivative_smooth period w (transportField period 3 b g)
    (transportField_smooth period b g hb hg) x).sub
    (transportField_smooth period b (iteratedFieldDerivative period w g) hb
          (iteratedFieldDerivative_smooth period w g hg) x)

/-- The Sobolev commutator norm equals the classical `H⁶` norm of the source whenever smooth
representatives are available. -/
theorem externalCommutator_sumNorm {s : ℕ} (hs : 6 ≤ s) (n : ℕ) (w : Fin n → Fin 4) (hn : n + 6 ≤ s)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s + 1)) (f g : LiftDomain period → ℝ^3)
    (hu : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    sumNorm period (externalCommutator period hs n w hn L hL u v) =
      liftSobolevNorm period 6 (transportCommutator period w (velocityMap L ∘ f) g) :=
  sumNorm_eq_classical period _ _ (externalCommutator_ae period hs n w hn L hL u v f g hu hv hf hg)
    (transportCommutator_smooth period w _ g (postcomp_smooth period (velocityMap L) f hf) hg)

end Euler.SobolevTransportCommutator
