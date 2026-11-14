/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Pressure.Scalar.PressureGradient
public import Euler.Packets.Field.Sliced.Assembly

/-!
# Gradient witnesses of scalar pressures

A gradient witness records that a scalar pressure is smooth in `(x, θ)` and that its lifted
gradient is a packet field with slices in the lifted gradient space. Witnesses are closed under
the finite packet assembly: sums, scalar multiples, truncation, assembly and evaluation of grade
families. A compact cylinder pressure gives a witness, and a witness gives the coordinate
pressure field.

## Main definitions

* `Euler.PacketPressure.GradientWitness`: a scalar pressure with a smooth lifted gradient in the
  gradient space.
* `Euler.PacketPressure.GradientWitness.add`, `Euler.PacketPressure.GradientWitness.smul`,
  `Euler.PacketPressure.GradientWitness.finsetSum`,
  `Euler.PacketPressure.GradientWitness.assembleFamily`,
  `Euler.PacketPressure.GradientWitness.evaluateFamily`: closure under the packet assembly.
* `Euler.PacketPressure.GradientWitness.compact`: the witness of a compact cylinder pressure.
* `Euler.PacketCoordinates.pressureField`: the coordinate pressure field of a witness.

## Main results

* `Euler.PacketPressure.rawGradient_sum`: the lifted gradient of a finite sum.
* `Euler.PacketCoordinates.pressureField_mem`: the coordinate pressure field lies in the gradient
  space.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketPressure

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Finset Euler.PacketPointJets
  Euler.PacketProfileRecursion Euler.PacketCylinderField Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.CylinderScalarPrimitive Euler.FiniteGrades
open scoped ContDiff

/-- Components of the lifted gradient. -/
private theorem rawGradient_component (κ : ℝ) (m : ℝ^3) (p : ScalarField) (z : Domain)
    (i : Fin 3) :
    rawGradient κ m p z i =
      κ * fderiv ℝ (fun y ↦ p (z.1, y)) z.2 (EuclideanSpace.single i 1, 0) +
        fderiv ℝ (fun y ↦ p (z.1, y)) z.2 (0, 1) * m i := by
  rw [rawGradient, pressureGradient_eq_spatialDual, pressureJet_angle]
  have h := toDual_symm_apply (𝕜 := ℝ) (x := EuclideanSpace.single i 1)
    (y := (fderiv ℝ (fun y ↦ p (z.1, y)) z.2).comp (inl ℝ ℝ^3 ℝ))
  have hi : ((toDual ℝ ℝ^3).symm
      ((fderiv ℝ (fun y ↦ p (z.1, y)) z.2).comp (inl ℝ ℝ^3 ℝ))) i =
      fderiv ℝ (fun y ↦ p (z.1, y)) z.2 (EuclideanSpace.single i 1, 0) := by
    simpa only [EuclideanSpace.inner_single_right, conj_trivial, one_mul, comp_apply,
        inl_apply] using h
  convert! congrArg (fun a : ℝ ↦ κ*a +
    fderiv ℝ (fun y ↦ p (z.1, y)) z.2 (0, 1)*m i) hi using 1

/-- The lifted gradient of zero vanishes. -/
private theorem rawGradient_zero (κ : ℝ) (m : ℝ^3) : rawGradient κ m 0 = 0 := by
  funext z
  simp [rawGradient, pressureGradient, pressureJet_zero]

/-- The lifted gradient is additive. -/
private theorem rawGradient_add (κ : ℝ) (m : ℝ^3) (p q : ScalarField) (z : Domain)
    (hp : DifferentiableAt ℝ (fun y ↦ p (z.1, y)) z.2)
    (hq : DifferentiableAt ℝ (fun y ↦ q (z.1, y)) z.2) :
    rawGradient κ m (p+q) z = rawGradient κ m p z + rawGradient κ m q z := by
  ext i
  change rawGradient κ m (p+q) z i = rawGradient κ m p z i + rawGradient κ m q z i
  simp only [rawGradient_component, Pi.add_apply, fderiv_fun_add hp hq, add_apply]
  change κ * (_+_) + (_+_) * m i = (κ*_+_*m i)+(κ*_+_*m i)
  ring

/-- The lifted gradient commutes with scalars. -/
private theorem rawGradient_smul (κ : ℝ) (m : ℝ^3) (c : ℝ) (p : ScalarField) (z : Domain)
    (hp : DifferentiableAt ℝ (fun y ↦ p (z.1, y)) z.2) :
    rawGradient κ m (c • p) z = c • rawGradient κ m p z := by
  ext i
  change rawGradient κ m (c • p) z i = c * rawGradient κ m p z i
  simp only [rawGradient_component, Pi.smul_apply, fderiv_fun_const_smul hp, smul_apply]
  change κ*(c*_) + (c*_)*m i = c*(κ*_+_*m i)
  ring

/-- The lifted gradient of a finite sum. -/
private theorem rawGradient_sum {ι : Type*} (κ : ℝ) (m : ℝ^3) (s : Finset ι)
    (p : ι → ScalarField) (z : Domain)
    (hp : ∀ i ∈ s, DifferentiableAt ℝ (fun y ↦ p i (z.1, y)) z.2) :
    rawGradient κ m (∑ i ∈ s, p i) z = ∑ i ∈ s, rawGradient κ m (p i) z := by
  classical
  ext j
  simp only [WithLp.ofLp_sum, Finset.sum_apply, rawGradient_component,
    fderiv_fun_sum hp, _root_.sum_apply]
  change κ*(∑ i ∈ s, _) + (∑ i ∈ s, _)*m j =
    ∑ i ∈ s, (κ*_+_*m j)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]

/-- A scalar pressure whose lifted gradient is a smooth `L²` field in the gradient space. -/
structure GradientWitness (P T κ : ℝ) [Fact (0 < P)] (m : ℝ^3) (p : ScalarField) where
  /-- Each time slice is smooth in `(x, θ)`. -/
  smooth : ∀ t : Icc (0 : ℝ) T, ContDiff ℝ ∞ (fun y ↦ p (t, y))
  /-- The lifted gradient as a packet field. -/
  field : Field P T (rawGradient κ m p)
  /-- Each slice lies in the lifted gradient space. -/
  gradient_mem : ∀ t : Icc (0 : ℝ) T, field.path t ∈ gradientSpace P κ m

namespace GradientWitness

variable {P T κ : ℝ} [Fact (0 < P)] {m : ℝ^3} {p q : ScalarField}

/-- Transport along an equality of pressures. -/
def congr (G : GradientWitness P T κ m p) (h : p = q) : GradientWitness P T κ m q := h ▸ G

/-- Transport along an equality of time endpoints. -/
@[expose] def changeTime {T' : ℝ} (G : GradientWitness P T κ m p) (h : T = T') :
    GradientWitness P T' κ m p := h ▸ G

/-- The witness of the zero pressure. -/
def zero (P T κ : ℝ) [Fact (0 < P)] (m : ℝ^3) : GradientWitness P T κ m 0 where
  smooth _ := contDiff_const
  field := (Field.zero P T).congr (fun _ _ _ ↦ congrFun (rawGradient_zero κ m) _)
  gradient_mem _ := (gradientSpace P κ m).zero_mem

/-- The witness of a sum. -/
def add (G : GradientWitness P T κ m p) (H : GradientWitness P T κ m q) :
    GradientWitness P T κ m (p+q) where
  smooth t := (G.smooth t).add (H.smooth t)
  field := (G.field.add H.field).congr (fun t x θ ↦
    rawGradient_add κ m p q (t, (x, θ))
      ((G.smooth t).differentiable (by simp) _) ((H.smooth t).differentiable (by simp) _))
  gradient_mem t := (gradientSpace P κ m).add_mem (G.gradient_mem t) (H.gradient_mem t)

/-- The witness of a scalar multiple. -/
def smul (G : GradientWitness P T κ m p) (c : ℝ) : GradientWitness P T κ m (c • p) where
  smooth t := (G.smooth t).const_smul c
  field := (G.field.smul c).congr (fun t x θ ↦
    rawGradient_smul κ m c p (t, (x, θ)) ((G.smooth t).differentiable (by simp) _))
  gradient_mem t := (gradientSpace P κ m).smul_mem c (G.gradient_mem t)

/-- The witness of a finite sum. -/
def finsetSum {ι : Type*} (s : Finset ι) (p : ι → ScalarField)
    (G : ∀ i, GradientWitness P T κ m (p i)) :
    GradientWitness P T κ m (∑ i ∈ s, p i) where
  smooth t := by
    simpa only [Finset.sum_apply] using ContDiff.sum (fun i (_ : i ∈ s) ↦ (G i).smooth t)
  field := (Field.finsetSum s (fun i ↦ rawGradient κ m (p i)) (fun i ↦ (G i).field)).congr
    (fun t x θ ↦ by
      rw [rawGradient_sum κ m s p (t, (x, θ))
        (fun i _ ↦ ((G i).smooth t).differentiable (by simp) _)]
      exact (Finset.sum_apply _ _ _).symm)
  gradient_mem t := by
    change (∑ i ∈ s, (G i).field.path) t ∈ gradientSpace P κ m
    rw [show (∑ i ∈ s, (G i).field.path) t = ∑ i ∈ s, (G i).field.path t from
      map_sum (ContinuousMap.evalCLM ℝ t) _ s]
    exact (gradientSpace P κ m).sum_mem (fun i _ ↦ (G i).gradient_mem t)

/-- Witnesses of a truncated grade family. -/
def truncateFamily (N : ℕ) (p : ℕ → ScalarField)
    (G : ∀ i, i ≤ N → GradientWitness P T κ m (p i)) (n : ℕ) :
    GradientWitness P T κ m (truncate N p n) := by
  by_cases hn : n ≤ N
  · exact (G n hn).congr (truncate_of_le N n p hn).symm
  · exact (zero P T κ m).congr (truncate_of_gt N n p (by omega)).symm

/-- Witnesses of an assembled grade family. -/
def assembleFamily (N : ℕ) (p q : ℕ → ScalarField)
    (G : ∀ i, i ≤ N → GradientWitness P T κ m (p i))
    (H : ∀ i, i ≤ N → GradientWitness P T κ m (q i)) :
    (n : ℕ) → GradientWitness P T κ m (assemble N p q n)
  | 0 => (truncateFamily N p G 0).congr (by simp only [assemble, shiftUp, add_zero])
  | n+1 => (truncateFamily N p G (n+1)).add (truncateFamily N q H n)

/-- The witness of the evaluated grade sum. -/
def evaluateFamily (N : ℕ) (r : ℝ) (p : ℕ → ScalarField)
    (G : ∀ i, GradientWitness P T κ m (p i)) :
    GradientWitness P T κ m (fieldSum N r p) :=
  (finsetSum (range (N+1)) (fun i ↦ r^i • p i) (fun i ↦ (G i).smul (r^i))).congr (by
    funext z
    simp only [fieldSum, evaluate, Finset.sum_apply, Pi.smul_apply])

/-- The witness of a compact cylinder pressure. -/
def compact (p : ScalarField) (q : C(Icc (0 : ℝ) T, CylinderL2 P ℝ))
    (hq : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a q))
    (he : ∀ (t : Icc (0 : ℝ) T) x θ,
      p (t, (x, θ)) = scalarPointField P q hq t (x, (θ : AddCircle P)))
    (S : Set ℝ^3) (hS : IsCompact S)
    (hz : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ, p (t, (x, θ)) = 0) :
    GradientWitness P T κ m p where
  smooth := scalarRaw_smooth p q hq he
  field := liftedGradientField P p q hq he κ m
  gradient_mem := liftedGradientField_mem P p q hq he κ m S hS hz

end GradientWitness
end Euler.PacketPressure

namespace Euler.PacketCoordinates

open Set Euler.TransversePacketProvider Euler.PacketPressure Euler.PacketCylinderField
  Euler.PacketProfileRecursion Euler.LiftedGradientSpace Euler.PacketPointJets

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)
  (k : ℝ) (hk : k ≠ 0) {p : ScalarField}

/-- The coordinate pressure field `k² (k⁻¹ ∇ₓ p + ∂θ p m₀)` of a witness. -/
@[expose] def pressureField (G : GradientWitness P D.T k⁻¹ D.m₀ p) :
    Field P D.T (coordinatePressure D k p) :=
  (G.field.smul (k^2)).congr (fun t x θ ↦ by
    change k • pressureGradient p (t, (x, θ)) +
      k^2 • ((pressureJet p (t, (x, θ))).2 angleDirection • D.m₀) =
      k^2 • (k⁻¹ • pressureGradient p (t, (x, θ)) +
        (pressureJet p (t, (x, θ))).2 angleDirection • D.m₀)
    simp only [smul_add, smul_smul]
    rw [show k^2*k⁻¹ = k by field_simp [hk]])

/-- The coordinate pressure field lies in the gradient space. -/
theorem pressureField_mem (G : GradientWitness P D.T k⁻¹ D.m₀ p)
    (t : Icc (0 : ℝ) D.T) :
    (pressureField D k hk G).path t ∈ gradientSpace P k⁻¹ D.m₀ :=
  (gradientSpace P k⁻¹ D.m₀).smul_mem (k^2) (G.gradient_mem t)

end Euler.PacketCoordinates
