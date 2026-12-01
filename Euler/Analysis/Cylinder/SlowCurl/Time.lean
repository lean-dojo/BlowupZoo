/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.SlowCurl.Basic
import Euler.Analysis.Cylinder.Lp.FullTime

/-!
# Bounds and time derivative of the slow curl

The slow curl satisfies same-radius mixed-word estimates with one spatial derivative. If `p` has
time derivative `f` and `G` has time derivative `G₁`, the slow curl has time derivative
`curl_{G₁} p + curl_G f`, both in L² and for the classical representatives.

## Main definitions

* `derivative`: the time derivative `curl_{G₁} p + curl_G f` of the slow curl

## Main results

* `path_block_bound`: one spatial derivative consumes one shift; the external radius is unchanged
* `derivative_orbit`: the slow-curl derivative has a smooth orbit
* `path_hasDerivWithinAt`: the slow curl has `derivative` as its time derivative
* `derivative_block_bound`: the true curl time derivative retains the same radius and one spatial
  shift

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

section

noncomputable section

namespace Euler.CylinderSlowCurl

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderSmoothOrbit
  Euler.CylinderSobolev Euler.LpCylinderTranslation Euler.LpCylinderRectangular
  Euler.MeanCoefficients Euler.PacketPiola Euler.ParameterWordGevrey Euler.Gevrey
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (LiftTangent →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (LiftTangent →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,LiftL2 P) := inferInstance

variable
  (G : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
  (hG : ContDiff ℝ ∞ (translateCoefficientPath G))
  (p : C(K, LiftL2 P)) (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))

include hG hp in
/-- One spatial derivative consumes one shift; the external radius is unchanged. -/
theorem path_block_bound (q : ℕ) (Rc C R D : ℝ)
    (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hbG : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath G) a‖ ≤ C * majorant Rc 0 n)
    (d : ℕ) (hbp : ∀ n, block standardDirection q
      (fun a : LiftTangent ↦ pathTranslate P a p) n 0 ≤ D*majorant R d n) (n : ℕ) :
    block standardDirection q (fun a : LiftTangent ↦ pathTranslate P a (path P G p)) n 0 ≤
      (9*sobolevCoefficientAmplitude (Fin 4) q Rc C*D)*majorant R (d+1) n := by
  have ht (i : Fin 3) :
      block standardDirection q (fun a : LiftTangent ↦ pathTranslate P a (term P G p i)) n 0 ≤
        (3*sobolevCoefficientAmplitude (Fin 4) q Rc C*D)*majorant R (d+1) n := by
    have h := product_orbit_block_bound P (curlCoefficientPath i G)
      (curlCoefficientPath_orbit i G hG)
      standardDirection standardDirection_norm_le q (derivativePath P p i.succ)
      (derivativePath_orbit P p hp i.succ)
      Rc C R D hRc hC hD hR
      (fun j a ↦ curlCoefficientPath_bound i G hG j (C*majorant Rc 0 j) (hbG j) a)
      (d+1) (derivativePath_majorant P p hp i.succ q R D d hbp) n
    exact h
  let f := fun i : Fin 3 ↦ fun a : LiftTangent ↦ pathTranslate P a (term P G p i)
  have he : (fun a : LiftTangent ↦ pathTranslate P a (path P G p)) = f 0+(f 1+f 2) := by
    funext a
    simp [path, Fin.sum_univ_succ, f]
  rw [he]
  have h₀ := term_orbit P G hG p hp 0
  have h₁ := term_orbit P G hG p hp 1
  have h₂ := term_orbit P G hG p hp 2
  have hs₀ := block_add_le (E := C(K,LiftL2 P)) standardDirection q
    (f 0) (f 1+f 2) h₀ (h₁.add h₂) n (0 : LiftTangent)
  have hs₁ := block_add_le (E := C(K,LiftL2 P)) standardDirection q
    (f 1) (f 2) h₁ h₂ n (0 : LiftTangent)
  have hsum := hs₀.trans (add_le_add (ht 0) (hs₁.trans (add_le_add (ht 1) (ht 2))))
  exact hsum.trans_eq (by ring)

end Euler.CylinderSlowCurl

end

end

section

/-! Time differentiation and bounds for the slow-curl path. -/

noncomputable section

namespace Euler.CylinderSlowCurl

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderSmoothOrbit
  Euler.LpCylinderTranslation Euler.LpCylinderRectangular Euler.MeanCoefficients Euler.PacketPiola
  Euler.ParameterWordGevrey Euler.Gevrey Euler.VolterraConvolution Euler.CylinderSobolev
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] (T : ℝ) (hT : 0 ≤ T)
  (G G₁ : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
  (hG : ContDiff ℝ ∞ (translateCoefficientPath G))
  (hG₁ : ContDiff ℝ ∞ (translateCoefficientPath G₁))
  (p f : C(Icc (0 : ℝ) T, LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a f))

/-- The time derivative `curl_{G₁} p + curl_G f` of the slow curl. -/
@[expose] def derivative : C(Icc (0 : ℝ) T,LiftL2 P) := path P G₁ p + path P G f

include hG hG₁ hp hf in
/-- The slow-curl derivative has a smooth orbit. -/
theorem derivative_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (derivative P T G G₁ p f)) := by
  simp only [derivative, map_add]
  exact (path_orbit P G₁ hG₁ p hp).add (path_orbit P G hG f hf)

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance

variable
  (hGt : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : ℝ^3,
    HasDerivWithinAt (fun r ↦ extendPath (Y := ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) T hT G r y)
      (extendPath (Y := ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) T hT G₁ t y) (Icc (0 : ℝ) T) t)
  (hd : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT p) (f t) (Icc (0 : ℝ) T) t)

include hp hf hGt hd in
/-- The slow curl has `derivative` as its time derivative. -/
theorem path_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (path P G p))
      (derivative P T G G₁ p f t) (Icc (0 : ℝ) T) t := by
  have hcoeff (i : Fin 3) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) (y : ℝ^3) :
      HasDerivWithinAt (fun s ↦ extendPath T hT (curlCoefficientPath i G) s y)
        (extendPath T hT (curlCoefficientPath i G₁) r y) (Icc (0 : ℝ) T) r :=
    (curlCoefficient i).hasFDerivAt.comp_hasDerivWithinAt r (hGt r hr y)
  have hterm (i : Fin 3) : HasDerivWithinAt (extendPath T hT (term P G p i))
      (term P G₁ p i t + term P G f i t) (Icc (0 : ℝ) T) t :=
    fullProduct_hasDerivWithinAt P T hT (curlCoefficientPath i G) (curlCoefficientPath i G₁)
      (hcoeff i) (derivativePath P p i.succ) (derivativePath P f i.succ)
      (wordPath_hasDerivWithinAt P T hT p f hp hf hd (fun _ : Fin 1 ↦ i.succ)) t
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ ↦ hterm i)
  convert h using 1 <;> try rfl
  simp [derivative, path, Finset.sum_add_distrib]

include hG hG₁ hp hf in
/-- The true curl time derivative retains the same radius and one spatial shift. -/
theorem derivative_block_bound (q : ℕ) (Rc C R D : ℝ)
    (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hbG : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath G) a‖ ≤ C * majorant Rc 0 n)
    (hbG₁ : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath G₁) a‖ ≤ C * majorant Rc 0 n)
    (d : ℕ)
    (hbp : ∀ n, block standardDirection q (fun a : LiftTangent ↦ pathTranslate P a p) n 0 ≤
      D*majorant R d n)
    (hbf : ∀ n, block standardDirection q (fun a : LiftTangent ↦ pathTranslate P a f) n 0 ≤
      D*majorant R d n) (n : ℕ) :
    block standardDirection q
    (fun a : LiftTangent ↦ pathTranslate P a (derivative P T G G₁ p f)) n 0 ≤
      (18*sobolevCoefficientAmplitude (Fin 4) q Rc C*D)*majorant R (d+1) n := by
  have he : (fun a : LiftTangent ↦ pathTranslate P a (derivative P T G G₁ p f)) =
      (fun a : LiftTangent ↦ pathTranslate P a (path P G₁ p)) +
        (fun a : LiftTangent ↦ pathTranslate P a (path P G f)) := by rfl
  rw [he]
  calc
    _ ≤ block standardDirection q (fun a : LiftTangent ↦ pathTranslate P a (path P G₁ p)) n 0 +
        block standardDirection q (fun a : LiftTangent ↦ pathTranslate P a (path P G f)) n 0 :=
      block_add_le standardDirection q _ _ (path_orbit P G₁ hG₁ p hp) (path_orbit P G hG f hf) n 0
    _ ≤ (9*sobolevCoefficientAmplitude (Fin 4) q Rc C*D)*majorant R (d+1) n +
        (9*sobolevCoefficientAmplitude (Fin 4) q Rc C*D)*majorant R (d+1) n :=
      add_le_add (path_block_bound P G₁ hG₁ p hp q Rc C R D hRc hC hD hR hbG₁ d hbp n)
        (path_block_bound P G hG f hf q Rc C R D hRc hC hD hR hbG d hbf n)
    _ = _ := by ring

end Euler.CylinderSlowCurl

end

end
