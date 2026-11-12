/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Recursion.PrefixLocality
public import Euler.Packets.Cylinder.Recursion.KnownForce

/-!
# Support of the high forcing

Outside the support `S`, the prefix high fields vanish and the means are angle independent. The
interactions there are angle independent and are removed by the angle mean, so the high forcing
vanishes outside `S`. Time derivatives of fields vanishing outside `S` vanish there too.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5: the support of the oscillatory coefficients in `|y| ≤ 1/2`.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set MeasureTheory ContinuousLinearMap Euler.PacketPointJets Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)]

/-- The time derivative of a field vanishing outside `S` vanishes outside `S`. -/
private theorem Field.timeDerivative_zero_outside {raw raw_t : VectorField}
    (G : Field P T raw) (H : Field P T raw_t) (hT : 0 < T)
    (hd : TimeDerivative hT.le G H) (S : Set ℝ^3)
    (hs : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ, raw (t, (x, θ)) = 0)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) (hx : x ∉ S) (θ : ℝ) :
    raw_t (t, (x, θ)) = 0 := by
  have h₁ := G.raw_hasDerivWithinAt hT.le H hd t x θ
  have h₂ : HasDerivWithinAt (fun r ↦ raw (r, (x, θ))) (0 : ℝ^3) (Icc (0 : ℝ) T) t :=
    (hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) T) (0 : ℝ^3)).congr_of_mem
      (fun r hr ↦ hs ⟨r, hr⟩ x hx θ) t.property
  exact (h₁.derivWithin ((uniqueDiffOn_Icc hT) _ t.property)).symm.trans
    (h₂.derivWithin ((uniqueDiffOn_Icc hT) _ t.property))

variable {O : Operators} {p : ℕ} {a : ℕ → Profile}

/-- Outside `S` the known forcing is angle independent. -/
private theorem PrefixFields.knownForce_angleIndependent (F : PrefixFields P T p a)
    (C : CoefficientData P T O) (hp : 1 ≤ p) (hT : 0 < T)
    {corrector_t : VectorField} (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector (p - 1) (by omega)) Ct)
    (S : Set ℝ^3) (hS : IsClosed S) (L : PrefixLocality T p a S)
    (hpressure : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ,
      pressureGradient (a (p-1)).highPressure (t, (x, θ)) = 0)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) (hx : x ∉ S) (θ : ℝ) :
    Euler.PacketProfileRecursion.knownForce O p a (t, (x, θ)) =
      Euler.PacketProfileRecursion.knownForce O p a (t, (x, 0)) := by
  have hlin (s : ℝ) : linearPart (O.strain (t, (x, s)))
      (slicedJet O.interval (a (p-1)).corrector (t, (x, s))) = 0 := by
    change (slicedJet O.interval (a (p-1)).corrector (t, (x, s))).2 timeDirection +
      O.strain (t, (x, s)) ((a (p-1)).corrector (t, (x, s))) = 0
    rw [C.interval_eq, (F.corrector (p-1) (by omega)).slicedJet_temporal hT Ct hCt]
    rw [(F.corrector (p-1) (by omega)).timeDerivative_zero_outside Ct hT hCt S
      (L.corrector_zero (p-1) (by omega)) t x hx s, L.corrector_zero (p-1) (by omega) t x hx s,
      map_zero, add_zero]
  have hpr (s : ℝ) : slowPressure (O.inverseFrame (t, (x, s)))
      (pressureJet (a (p-1)).highPressure (t, (x, s))) = 0 := by
    change (O.inverseFrame (t, (x, s))).adjoint
      (pressureGradient (a (p-1)).highPressure (t, (x, s))) = 0
    rw [hpressure t x hx s, map_zero]
  unfold Euler.PacketProfileRecursion.knownForce
  rw [hlin θ, hlin 0, hpr θ, hpr 0, F.nonlinear_angleIndependent C hp S hS L t x hx θ]

/-- The high forcing vanishes outside `S`. -/
theorem PrefixFields.highForce_zero_outside (F : PrefixFields P T p a)
    (C : CoefficientData P T O) (hp : 2 ≤ p) (hT : 0 < T)
    {corrector_t : VectorField} (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le
      (F.corrector (p - 1)
        (Nat.sub_lt (lt_of_lt_of_le (Nat.zero_lt_succ 1) hp) (Nat.zero_lt_succ 0))) Ct)
    (S : Set ℝ^3) (hS : IsClosed S) (L : PrefixLocality T p a S)
    (hpressure : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ,
      pressureGradient (a (p-1)).highPressure (t, (x, θ)) = 0)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) (hx : x ∉ S) (θ : ℝ) :
    Euler.PacketProfileRecursion.highForce O p a (t, (x, θ)) = 0 := by
  have hknown := F.knownForce_angleIndependent C (by omega) hT Ct hCt S hS L hpressure t x hx
  have hmean : Euler.PacketProfileRecursion.meanForce O p a (t, (x, θ)) =
      Euler.PacketProfileRecursion.knownForce O p a (t, (x, θ)) := by
    unfold Euler.PacketProfileRecursion.meanForce Euler.PacketProfileRecursion.angleMean
    rw [C.period_eq]
    have he : (fun s : ℝ ↦ Euler.PacketProfileRecursion.knownForce O p a (t, (x, s))) =
        fun _ : ℝ ↦ Euler.PacketProfileRecursion.knownForce O p a (t, (x, 0)) := funext hknown
    rw [he, intervalIntegral.integral_const, sub_zero, smul_smul,
      inv_mul_cancel₀ (ne_of_gt (Fact.out : 0 < P)), one_smul, hknown θ]
  have hfast : fastAdvection (O.normal (t, (x, θ)))
      (slicedJet O.interval (meanResult O p a).1 (t, (x, θ)))
      (slicedJet O.interval (a 1).high (t, (x, θ))) = 0 := by
    change inner ℝ (O.normal (t, (x, θ))) ((meanResult O p a).1 (t, (x, θ))) •
      (slicedJet O.interval (a 1).high (t, (x, θ))).2 angleDirection = 0
    rw [slicedJet_angle, raw_fderiv_zero_outside S hS (L.high_zero 1 (by omega)) t x hx θ,
      zero_apply, smul_zero]
  change Euler.PacketProfileRecursion.knownForce O p a (t, (x, θ)) -
    Euler.PacketProfileRecursion.meanForce O p a (t, (x, θ)) - _ = 0
  rw [hmean, hfast, sub_self, sub_zero]

end Euler.PacketCylinderField
