/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.SlowCurl.Time
public import Euler.Analysis.Cylinder.Potential.Weight

/-!
# Time weights and the slow curl

The slow curl commutes with multiplication by a scalar time profile, so the normalized curl `Q/g`
satisfies the slow-curl estimates with the same radius and no bound on `g`.

## Main results

* `term_weight`: each slow-curl term commutes with weighting
* `path_weight`: the slow curl commutes with weighting
* `path_normalize`: the slow curl commutes with normalization by a positive profile
* `normalized_path_block_bound`: the normalized curl has the same radius, with one spatial
  derivative
* `derivative_normalize`: this is C_t/g, so no derivative or extremum of the profile is needed
* `normalized_derivative_block_bound`: the normalized slow-curl derivative satisfies the same-radius
  estimate

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSlowCurl

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderSobolev
  Euler.LpCylinderTranslation Euler.MeanCoefficients Euler.ParameterWordGevrey Euler.Gevrey
  Euler.ContinuousTimeWeight Euler.CylinderPotential
open scoped ContDiff BoundedContinuousFunction

section General

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,LiftL2 P) := inferInstance

variable (g : C(K, ℝ)) (G : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
  (p : C(K, LiftL2 P)) (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))

include hp in
/-- Each slow-curl term commutes with weighting. -/
private theorem term_weight (i : Fin 3) : term P G (weight g p) i = weight g (term P G p i) := by
  unfold term
  rw [derivativePath_weight P g p hp i.succ, fullMultiplier_weight]

include hp in
/-- The slow curl commutes with weighting. -/
private theorem path_weight : path P G (weight g p) = weight g (path P G p) := by
  unfold path
  simp_rw [term_weight P g G p hp]
  exact (map_sum (weight g) _ _).symm

include hp in
/-- The slow curl commutes with normalization by a positive profile. -/
private theorem path_normalize (hg : ∀ t, 0 < g t) :
    path P G (normalize g hg p) = normalize g hg (path P G p) :=
  path_weight P (reciprocal g hg) G p hp

include hp in
/-- The normalized curl has the same radius, with one spatial derivative. -/
theorem normalized_path_block_bound (hg : ∀ t, 0 < g t)
    (hG : ContDiff ℝ ∞ (translateCoefficientPath G))
    (q : ℕ) (Rc C R D : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hbG : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath G) a‖ ≤ C * majorant Rc 0 n)
    (d : ℕ) (hbp : ∀ n, block standardDirection q
      (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg p)) n 0 ≤ D*majorant R d n)
    (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg (path P G p))) n 0 ≤
      (9*sobolevCoefficientAmplitude (Fin 4) q Rc C*D)*majorant R (d+1) n := by
  rw [← path_normalize P g G p hp hg]
  exact path_block_bound P G hG (normalize g hg p)
    (weighted_orbit P (reciprocal g hg) p hp) q Rc C R D hRc hC hD hR hbG d hbp n

end General

section Time

variable (P : ℝ) [Fact (0 < P)] (T : ℝ)
  (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
  (G G₁ : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
  (p f : C(Icc (0 : ℝ) T, LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a f))

include hp hf in
/-- This is C_t/g, so no derivative or extremum of the profile is needed. -/
private theorem derivative_normalize :
    normalize g hg (derivative P T G G₁ p f) =
      derivative P T G G₁ (normalize g hg p) (normalize g hg f) := by
  unfold derivative Euler.ContinuousTimeWeight.normalize
  rw [map_add, path_weight P (reciprocal g hg) G₁ p hp,
    path_weight P (reciprocal g hg) G f hf]

include hp hf in
/-- The normalized slow-curl derivative satisfies the same-radius estimate. -/
theorem normalized_derivative_block_bound
    (hG : ContDiff ℝ ∞ (translateCoefficientPath G))
    (hG₁ : ContDiff ℝ ∞ (translateCoefficientPath G₁))
    (q : ℕ) (Rc C R D : ℝ) (hRc : 0 ≤ Rc)
    (hR : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hbG : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath G) a‖ ≤ C * majorant Rc 0 n)
    (hbG₁ : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath G₁) a‖ ≤ C * majorant Rc 0 n)
    (d : ℕ)
    (hbp : ∀ n, block standardDirection q
      (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg p)) n 0 ≤ D*majorant R d n)
    (hbf : ∀ n, block standardDirection q
      (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg f)) n 0 ≤ D*majorant R d n)
    (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg (derivative P T G G₁ p f))) n 0 ≤
      (18*sobolevCoefficientAmplitude (Fin 4) q Rc C*D)*majorant R (d+1) n := by
  -- `C ≥ 0`, since it bounds the norm of the path at order `0`, where the majorant is `1`.
  have hC : 0 ≤ C := by simpa [majorant] using (norm_nonneg _).trans (hbG 0 0)
  rw [derivative_normalize P T g hg G G₁ p f hp hf]
  rcases le_or_gt 0 D with hD | hD
  · exact derivative_block_bound P T G G₁ hG hG₁ (normalize g hg p) (normalize g hg f)
      (weighted_orbit P (reciprocal g hg) p hp) (weighted_orbit P (reciprocal g hg) f hf)
      q Rc C R D hRc hC hD hR hbG hbG₁ d hbp hbf n
  -- `D < 0` forces `R = 0`, so the right side vanishes and the bound with `D = 0` applies.
  have hR0 : 0 ≤ R := (sobolevCoefficientRadius_nonneg (ι := Fin 4) Rc hRc).trans hR
  have hmaj : ∀ e m, 0 ≤ majorant R e m := fun e m ↦ majorant_nonneg R hR0 e m
  have hm0 : majorant R d 0 = 0 :=
    le_antisymm (by nlinarith [(block_nonneg _ _ _ _ _).trans (hbp 0), hmaj d 0]) (hmaj d 0)
  have hRz : R = 0 := by
    unfold majorant at hm0
    exact (pow_eq_zero_iff'.mp ((mul_eq_zero.1 hm0).resolve_right (by positivity))).1
  have hm : majorant R (d + 1) n = 0 := by
    unfold majorant
    rw [hRz, zero_pow (by omega), zero_mul]
  have h := derivative_block_bound P T G G₁ hG hG₁ (normalize g hg p) (normalize g hg f)
    (weighted_orbit P (reciprocal g hg) p hp) (weighted_orbit P (reciprocal g hg) f hf)
    q Rc C R 0 hRc hC le_rfl hR hbG hbG₁ d
    (fun m ↦ (hbp m).trans (mul_le_mul_of_nonneg_right hD.le (hmaj d m)))
    (fun m ↦ (hbf m).trans (mul_le_mul_of_nonneg_right hD.le (hmaj d m))) n
  rw [hm, mul_zero] at h ⊢
  exact h

end Time

end Euler.CylinderSlowCurl
