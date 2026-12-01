/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Jets.SpatialInvariance
public import Euler.Packets.Coefficients.Basic
public import Euler.Packets.Cylinder.Jets.Known

/-!
# Locality of the prefix profiles

If the prefix high coefficients and correctors vanish outside `S` and the prefix means are angle
independent, then outside `S` the known jets are angle independent, the fast advection drops, and
the nonlinear forcing is constant in angle.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5: the support of the oscillatory coefficients in `|y| ≤ 1/2`.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Finset Euler.PacketPointJets Euler.PacketProfileRecursion Euler.FiniteGrades

/-- Support of the prefix high coefficients and correctors in `S`, and angle independence of the
prefix means. -/
structure PrefixLocality (T : ℝ) (p : ℕ) (a : ℕ → Profile) (S : Set ℝ^3) : Prop where
  /-- The high coefficients vanish outside `S`. -/
  high_zero : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ,
    (a i).high (t, (x, θ)) = 0
  /-- The correctors vanish outside `S`. -/
  corrector_zero : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ,
    (a i).corrector (t, (x, θ)) = 0
  /-- The means are angle independent. -/
  mean_angle : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
    (a i).mean (t, (x, θ)) = (a i).mean (t, (x, 0))

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {p : ℕ} {a : ℕ → Profile}

/-- Outside `S` the known jets are angle independent. -/
private theorem PrefixFields.knownJet_angleIndependent (F : PrefixFields P T p a) (O : Operators)
    (hp : 1 ≤ p) (S : Set ℝ^3) (hS : IsClosed S) (L : PrefixLocality T p a S)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) (hx : x ∉ S) (i : ℕ) :
    AngleIndependentJet (fun θ ↦ knownJets O p a (t, (x, θ)) i) := by
  classical
  by_cases hi : i < p
  · by_cases hz : i = 0
    · subst i
      simpa only [knownJets, history, hi, ite_true, velocityJet] using AngleIndependentJet.zero
    · have ha := slicedJet_angleIndependent_of_support O.interval S hS (L.high_zero i hi) t x hx
      have hb := (F.mean i hi).slicedJet_angleIndependent O.interval (L.mean_angle i hi) t x
      have hc := slicedJet_angleIndependent_of_support O.interval S hS
        (L.corrector_zero (i-1) (by omega)) t x hx
      simpa only [knownJets, history, hi, ite_true, velocityJet, hz, ite_false] using
          (ha.add hb).add hc
  · by_cases he : i = p
    · subst i
      simpa only [knownJets, history, hi, ite_false, ite_true] using
        slicedJet_angleIndependent_of_support O.interval S hS
          (L.corrector_zero (p-1) (by omega)) t x hx
    · simpa only [knownJets, history, hi, ite_false, he] using AngleIndependentJet.zero

/-- The slow advection of angle-independent jets is angle independent. -/
theorem AngleIndependentJet.slowAdvection {J K : ℝ → VectorJet}
    (hJ : AngleIndependentJet J) (hK : AngleIndependentJet K)
    (A : ℝ → ℝ^3 →L[ℝ] ℝ^3) (hA : ∀ θ, A θ = A 0) (θ : ℝ) :
    Euler.PacketPointJets.slowAdvection (A θ) (J θ) (K θ) =
      Euler.PacketPointJets.slowAdvection (A 0) (J 0) (K 0) := by
  change (K θ).2 (spatialInjection (A θ (J θ).1)) = (K 0).2 (spatialInjection (A 0 (J 0).1))
  rw [hA θ, hJ.value θ, hK.spatial θ]

/-- The fast advection into an angle-independent jet vanishes. -/
private theorem AngleIndependentJet.fastAdvection_zero {K : ℝ → VectorJet}
    (hK : AngleIndependentJet K) (m : ℝ^3) (J : VectorJet) (θ : ℝ) :
    Euler.PacketPointJets.fastAdvection m J (K θ) = 0 := by
  change inner ℝ m J.1 • (K θ).2 angleDirection = 0
  rw [hK.angular θ, smul_zero]

/-- Outside `S` the nonlinear forcing is angle independent. -/
theorem PrefixFields.nonlinear_angleIndependent (F : PrefixFields P T p a)
    (C : CoefficientData P T O) (hp : 1 ≤ p) (S : Set ℝ^3) (hS : IsClosed S)
    (L : PrefixLocality T p a S) (t : Icc (0 : ℝ) T) (x : ℝ^3) (hx : x ∉ S) (θ : ℝ) :
    nonlinearGrade (p+1) p (O.inverseFrame (t, (x, θ))) (O.normal (t, (x, θ)))
        (knownJets O p a (t, (x, θ))) =
      nonlinearGrade (p+1) p (O.inverseFrame (t, (x, 0))) (O.normal (t, (x, 0)))
        (knownJets O p a (t, (x, 0))) := by
  have hJ := F.knownJet_angleIndependent O hp S hS L t x hx
  have hA : ∀ θ, O.inverseFrame (t, (x, θ)) = O.inverseFrame (t, (x, 0)) := by
    intro s
    rw [C.inverse.raw_eq, C.inverse.raw_eq]
  have hs (i j : ℕ) := (hJ i).slowAdvection (hJ j) (fun s ↦ O.inverseFrame (t, (x, s))) hA θ
  have hf (i j : ℕ) : fastAdvection (O.normal (t, (x, θ)))
      (knownJets O p a (t, (x, θ)) i) (knownJets O p a (t, (x, θ)) j) =
      fastAdvection (O.normal (t, (x, 0)))
        (knownJets O p a (t, (x, 0)) i) (knownJets O p a (t, (x, 0)) j) := by
    rw [(hJ j).fastAdvection_zero, (hJ j).fastAdvection_zero]
  unfold nonlinearGrade convolution
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    split_ifs
    · exact hs i j
    · rfl
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    split_ifs
    · exact hf i j
    · rfl

end Euler.PacketCylinderField
