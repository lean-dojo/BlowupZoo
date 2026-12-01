/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Curl.Classical.PressureCurl
public import Euler.Packets.Cylinder.Field.Basic

/-!
# Linear algebra of field witnesses

Field witnesses are closed under the operations used by the finite packet assembly: congruence of
raw fields, zero, sums, negation, differences, scalar multiples and finite sums. A lifted path
with a continuous representative also gives a witness.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set MeasureTheory ContinuousLinearMap Finset Euler.LiftedGradientSpace
  Euler.CylinderSmoothOrbit Euler.LpCylinderTranslation Euler.MetricTransport
  Euler.PacketProfileRecursion
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] {raw raw' : VectorField}

/-- The witness given by a lifted `L²` path with smooth orbit and a continuous representative
`f` that agrees with the raw field. -/
@[expose] def ofLifted (p : C(Icc (0 : ℝ) T, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
    (f : Icc (0 : ℝ) T → LiftDomain P → ℝ^3) (hc : ∀ t, Continuous (f t))
    (hrep : ∀ t, (p t : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] f t)
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t, (x, θ)) = f t (x, (θ : AddCircle P))) :
    Field P T raw where
  path := p
  orbit := hp
  raw_eq t x θ := by
    exact (he t x θ).trans (congrFun
      (Measure.eq_of_ae_eq ((hrep t).symm.trans (pointField_ae P p hp t))
        (hc t) (smoothField_continuous P _ (pointField_smooth P p hp t))) (x, (θ : AddCircle P)))

/-- Transport a witness to a raw field that agrees with it for times in `[0, T]`. -/
@[expose] def congr (G : Field P T raw)
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw' (t, (x, θ)) = raw (t, (x, θ))) :
    Field P T raw' where
  path := G.path
  orbit := G.orbit
  raw_eq t x θ := (he t x θ).trans (G.raw_eq t x θ)

/-- The witness of the zero field. -/
@[expose] def zero (P T : ℝ) [Fact (0 < P)] : Field P T (0 : VectorField) :=
  ofLifted 0 (by simpa only [map_zero] using (contDiff_const :
      ContDiff ℝ ∞ (fun _ : LiftTangent ↦ (0 : C(Icc (0 : ℝ) T, LiftL2 P)))))
    (fun _ _ ↦ 0) (fun _ ↦ continuous_const)
    (fun _ ↦ Lp.coeFn_zero ℝ^3 2 (liftMeasure P)) (fun _ _ _ ↦ rfl)

/-- The zero field is its own time derivative. -/
theorem zero_time (hT : 0 ≤ T) : TimeDerivative hT (zero P T) (zero P T) := by
  intro t
  exact hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) T) (0 : LiftL2 P)

/-- The witness of a sum. -/
@[expose] def add (G : Field P T raw) (H : Field P T raw') : Field P T (raw+raw') :=
  ofLifted (G.path+H.path) (by simpa only [map_add] using G.orbit.add H.orbit)
    (fun t x ↦ pointField P G.path G.orbit t x+pointField P H.path H.orbit t x)
    (fun t ↦ (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t)).add
      (smoothField_continuous P _ (pointField_smooth P H.path H.orbit t)))
    (fun t ↦ by
      filter_upwards [Lp.coeFn_add (G.path t) (H.path t), pointField_ae P G.path G.orbit t,
        pointField_ae P H.path H.orbit t] with x ha hg hh
      exact ha.trans (congrArg₂ (·+·) hg hh))
    (fun t x θ ↦ by simp only [Pi.add_apply, G.raw_eq, H.raw_eq])

/-- The witness of a negation. -/
@[expose] def neg (G : Field P T raw) : Field P T (-raw) :=
  ofLifted (-G.path) (by simpa only [map_neg] using G.orbit.neg)
    (fun t x ↦ -pointField P G.path G.orbit t x)
    (fun t ↦ (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t)).neg)
    (fun t ↦ by
      filter_upwards [Lp.coeFn_neg (G.path t), pointField_ae P G.path G.orbit t] with x hn hg
      exact hn.trans (congrArg Neg.neg hg))
    (fun t x θ ↦ by simp only [Pi.neg_apply, G.raw_eq])

/-- The witness of a difference. -/
@[expose] def sub (G : Field P T raw) (H : Field P T raw') : Field P T (raw-raw') :=
  (G.add H.neg).congr (fun t x θ ↦ by simp only [sub_eq_add_neg])

/-- The witness of a scalar multiple. -/
@[expose] def smul (G : Field P T raw) (c : ℝ) : Field P T (c • raw) :=
  ofLifted (c • G.path) (by simpa only [map_smul] using G.orbit.const_smul c)
    (fun t x ↦ c • pointField P G.path G.orbit t x)
    (fun t ↦ (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t)).const_smul c)
    (fun t ↦ by
      filter_upwards [Lp.coeFn_smul c (G.path t), pointField_ae P G.path G.orbit t] with x hs hg
      exact hs.trans (congrArg (c • ·) hg))
    (fun t x θ ↦ by simp only [Pi.smul_apply, G.raw_eq])

/-- The witness of a finite sum. -/
@[expose] def finsetSum {ι : Type*} (s : Finset ι) (f : ι → VectorField)
    (G : ∀ i, Field P T (f i)) : Field P T (∑ i ∈ s, f i) :=
  ofLifted (∑ i ∈ s, (G i).path)
    (by simpa only [map_sum] using ContDiff.sum (fun i _ ↦ (G i).orbit))
    (fun t x ↦ ∑ i ∈ s, pointField P (G i).path (G i).orbit t x)
    (fun t ↦ continuous_finsetSum s (fun i _ ↦
      smoothField_continuous P _ (pointField_smooth P (G i).path (G i).orbit t)))
    (fun t ↦ by
      have he : (∑ i ∈ s, (G i).path) t = ∑ i ∈ s, (G i).path t :=
        map_sum (ContinuousMap.evalCLM ℝ t) (fun i ↦ (G i).path) s
      have hall : ∀ᵐ x ∂liftMeasure P, ∀ i ∈ s,
          (G i).path t x = pointField P (G i).path (G i).orbit t x :=
        (Filter.eventually_all_finset s).mpr (fun i _ ↦ pointField_ae P (G i).path (G i).orbit t)
      filter_upwards [Lp.coeFn_fun_finsetSum s (fun i ↦ (G i).path t), hall] with x hs hg
      exact (congrArg (fun u : LiftL2 P ↦ u x) he).trans
        (hs.trans (sum_congr rfl (fun i hi ↦ hg i hi))))
    (fun t x θ ↦ by
      rw [Finset.sum_apply]
      exact sum_congr rfl (fun i _ ↦ (G i).raw_eq t x θ))

/-- The path of a sum. -/
@[simp] theorem add_path (G : Field P T raw) (H : Field P T raw') :
    (G.add H).path = G.path+H.path := by rfl

/-- The path of a negation. -/
@[simp] theorem neg_path (G : Field P T raw) : (G.neg).path = -G.path := by rfl

/-- The path of a scalar multiple. -/
@[simp] theorem smul_path (G : Field P T raw) (c : ℝ) : (G.smul c).path = c • G.path := by rfl

end Euler.PacketCylinderField.Field
