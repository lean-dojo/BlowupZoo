/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Residual.Coordinate

/-!
# The lifted gradient of a compact scalar pressure

A compactly supported scalar cylinder path with smooth translation orbit gives the lifted
gradient `κ ∇ₓ p + ∂θ p m` as a packet field, and each time slice lies in the closed lifted
gradient space.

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

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.PacketPointJets
  Euler.PacketProfileRecursion Euler.PacketCylinderField Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.CylinderScalarPrimitive Euler.CylinderSmoothOrbit
  Euler.CylinderSobolev Euler.LiftedWeakDerivative
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {T : ℝ}

/-- The lifted gradient `κ ∇ₓ p + ∂θ p m`. -/
@[expose] def rawGradient (κ : ℝ) (m : ℝ^3) (p : ScalarField) (z : Domain) : ℝ^3 :=
  κ • pressureGradient p z + (pressureJet p z).2 angleDirection • m

omit [Fact (0 < P)] in
/-- The raw lifted gradient agrees with the lifted gradient of the cylinder function. -/
private theorem rawGradient_cover (κ : ℝ) (m : ℝ^3) (p : ScalarField)
    (φ : LiftDomain P → ℝ) (t : ℝ)
    (he : ∀ x θ, p (t, (x, θ)) = φ (x, (θ : AddCircle P))) (x : ℝ^3) (θ : ℝ) :
    rawGradient κ m p (t, (x, θ)) = liftedGradient P κ m φ (x, (θ : AddCircle P)) := by
  have hd : fderiv ℝ (fun y : LiftTangent ↦ p (t, y)) (x, θ) =
      fieldFDeriv P φ (x, (θ : AddCircle P)) := by
    have hh : (fun y : LiftTangent ↦ p (t, y)) =
        fun y ↦ φ (y.1, (y.2 : AddCircle P)) := funext (fun y ↦ he y.1 y.2)
    rw [hh, coverField_fderiv]
  let A := fieldFDeriv P φ (x, (θ : AddCircle P))
  have hi (i : Fin 3) : ((toDual ℝ ℝ^3).symm (A.comp (inl ℝ ℝ^3 ℝ))) i =
      A (EuclideanSpace.single i 1, 0) := by
    have h := toDual_symm_apply (𝕜 := ℝ) (x := EuclideanSpace.single i 1)
      (y := A.comp (inl ℝ ℝ^3 ℝ))
    simpa only [EuclideanSpace.inner_single_right, conj_trivial, one_mul, comp_apply,
        inl_apply] using h
  rw [rawGradient, pressureGradient_eq_spatialDual, pressureJet_angle, hd]
  ext i
  change κ*((toDual ℝ ℝ^3).symm (A.comp (inl ℝ ℝ^3 ℝ))) i + A (0, 1)*m i =
    κ*A (EuclideanSpace.single i 1, 0)+m i*A (0, 1)
  rw [hi]
  ring

variable (p : ScalarField) (q : C(Icc (0 : ℝ) T, CylinderL2 P ℝ))
  (hq : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a q))
  (he : ∀ (t : Icc (0 : ℝ) T) x θ, p (t, (x, θ)) = scalarPointField P q hq t (x, (θ : AddCircle P)))

/-- The angular gradient `∂θ p m` as a field. -/
@[expose] def angularGradientField (m : ℝ^3) :
    Field P T (fun z ↦ (pressureJet p z).2 angleDirection • m) :=
  (((scalarEmbeddingField p q hq he).derivative 0).map
    ((toSpanSingleton ℝ m).comp scalarProject)).congr (fun t x θ ↦ by
      have hd : fderiv ℝ (fun y ↦ scalarEmbed (p (t, y))) (x, θ) =
          scalarEmbed.comp (fderiv ℝ (fun y ↦ p (t, y)) (x, θ)) :=
        (scalarEmbed.hasFDerivAt.comp (x, θ)
          (((scalarRaw_smooth p q hq he t).differentiable (by simp)) (x, θ)).hasFDerivAt).fderiv
      simp only [pressureJet_angle, hd, comp_apply, project_embed, toSpanSingleton_apply,
        standardDirection_zero])

/-- The lifted gradient as a field. -/
def liftedGradientField (κ : ℝ) (m : ℝ^3) : Field P T (rawGradient κ m p) :=
  ((scalarGradientField p q hq he).smul κ).add (angularGradientField P p q hq he m)

include he in
/-- The scalar slices have compact support when `p` vanishes outside `S`. -/
private theorem scalarPointField_compact (S : Set ℝ^3) (hS : IsCompact S)
    (hz : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ, p (t, (x, θ)) = 0)
    (t : Icc (0 : ℝ) T) : HasCompactSupport (scalarPointField P q hq t) := by
  apply HasCompactSupport.intro (hS.prod (isCompact_univ : IsCompact (univ : Set (AddCircle P))))
  intro z hzs
  have hzS : z.1 ∉ S := by simpa only [mem_prod, mem_univ, and_true] using hzs
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective z.2
  have hh := he t z.1 θ
  rw [hθ] at hh
  exact hh.symm.trans (hz t z.1 hzS θ)

/-- Each slice of the lifted gradient lies in the lifted gradient space. -/
theorem liftedGradientField_mem (κ : ℝ) (m : ℝ^3) (S : Set ℝ^3) (hS : IsCompact S)
    (hz : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ, p (t, (x, θ)) = 0)
    (t : Icc (0 : ℝ) T) :
    (liftedGradientField P p q hq he κ m).path t ∈ gradientSpace P κ m := by
  apply testGradient_mem P κ m
  refine ⟨scalarPointField P q hq t, ⟨scalarPointField_compact P p q hq he S hS hz t,
    scalarPointField_smooth P q hq t⟩, ?_⟩
  let G := liftedGradientField P p q hq he κ m
  filter_upwards [pointField_ae P G.path G.orbit t] with z hG
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective z.2
  have hraw := G.raw_eq t z.1 θ
  have hgrad := rawGradient_cover P κ m p (scalarPointField P q hq t) t (he t) z.1 θ
  rw [hθ] at hraw hgrad
  exact hG.trans (hraw.symm.trans hgrad)

end Euler.PacketPressure
