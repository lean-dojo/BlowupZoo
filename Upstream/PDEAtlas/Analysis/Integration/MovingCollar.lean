module

public import PDE.Analysis.Integration.Rectangle.MixedPrimitive
public import PDE.Analysis.MeasureTheory.AffineVolume
public import Mathlib.Analysis.Calculus.Deriv.Add
public import PDE.Analysis.Integration.ParametricIntervalSmooth.Local

/-!
# Differentiating the complement of a moving inner rectangle

## Motivation
What is the signed boundary charge when both faces translate and the outer edges stay fixed?

## The idea
Integrate over the two side strips separately, reversing the right integral. The two
endpoint contributions are opposite. First integrate across the fixed transverse range;
no spatial derivative of the density in either integration variable is needed.

## Main results
* `setIntegral_coordinateRectangle_collar` (all): planar Fubini for the two closed strips.
* `hasDerivAt_intervalCollar` (all): the two signed faces on a coordinate slice.
* `hasDerivAt_rectangularCollar` (all): the strip and face integrals on a rectangle.

## Relations
Uses `hasDerivAt_intervalIntegral_moving_right_of_continuousOn` on two disjoint neighborhoods
when the intervening region contains a pole.

## What stays open
The signed identity specifies no bound for either trace or the volume integral.
-/

public noncomputable section
open MeasureTheory Set PDE.Common
namespace PDE.Analysis

/-- The signed derivative of a collar between two fixed outer edges and two translating
inner faces. The two regularity strips need not meet, so the central pole is excluded. -/
theorem hasDerivAt_intervalCollar {U : Set ℝ} {F D : ℝ → ℝ → ℝ} {a b r p l₁ h₁ l₂ h₂ : ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (ha : a ∈ Icc l₁ h₁) (hb : b ∈ Icc l₂ h₂)
    (hl : p - r ∈ Ioo l₁ h₁) (hr : p + r ∈ Ioo l₂ h₂)
    (hF : ContinuousOn F.uncurry (U ×ˢ (Icc l₁ h₁ ∪ Icc l₂ h₂)))
    (hD : ContinuousOn D.uncurry (U ×ˢ (Icc l₁ h₁ ∪ Icc l₂ h₂)))
    (hd : ∀ q ∈ U, ∀ s ∈ Icc l₁ h₁ ∪ Icc l₂ h₂, HasDerivAt (fun v ↦ F v s) (D q s) q) :
    HasDerivAt (fun q ↦ (∫ s in a..q - r, F q s) + ∫ s in q + r..b, F q s)
      ((∫ s in a..p - r, D p s) + (∫ s in p + r..b, D p s) + (F p (p - r) - F p (p + r))) p := by
  have half {l h c : ℝ} {L : ℝ → ℝ} (hc : c ∈ Icc l h) (hL : L p ∈ Ioo l h)
      (hs : Icc l h ⊆ Icc l₁ h₁ ∪ Icc l₂ h₂) (dL : HasDerivAt L 1 p) :=
    hasDerivAt_intervalIntegral_moving_right_of_continuousOn hU hp hc hL
      (hF.mono (Set.prod_mono_right hs)) (hD.mono (Set.prod_mono_right hs))
      (fun q hq s hmem ↦ hd q hq s (hs hmem)) dL
  have left := half ha hl subset_union_left ((hasDerivAt_id p).sub_const r)
  have right := half hb hr subset_union_right ((hasDerivAt_id p).add_const r)
  convert HasDerivAt.sub left right using 1
  · funext q; rw [intervalIntegral.integral_symm b (q + r)]; rfl
  · rw [intervalIntegral.integral_symm b (p + r)]; dsimp; ring

/-- Integrate a collar along its fixed transverse interval. Its moving faces have a signed
difference of transverse integrals; only the center derivative of the density is needed. -/
theorem hasDerivAt_rectangularCollar {U : Set ℝ} {F D : (ℝ × ℝ) × ℝ → ℝ}
    {a b r p l₁ h₁ l₂ h₂ c d : ℝ} (hU : IsOpen U) (hp : p ∈ U)
    (ha : a ∈ Icc l₁ h₁) (hb : b ∈ Icc l₂ h₂) (hl : p - r ∈ Ioo l₁ h₁) (hr : p + r ∈ Ioo l₂ h₂)
    (hF : ContinuousOn F ((U ×ˢ (Icc l₁ h₁ ∪ Icc l₂ h₂)) ×ˢ uIcc c d))
    (hD : ContinuousOn D ((U ×ˢ (Icc l₁ h₁ ∪ Icc l₂ h₂)) ×ˢ uIcc c d))
    (hd : ∀ q ∈ U, ∀ s ∈ Icc l₁ h₁ ∪ Icc l₂ h₂, ∀ t ∈ uIcc c d,
      HasDerivAt (fun v ↦ F ((v, s), t)) (D ((q, s), t)) q) :
    let S := fun (G : (ℝ × ℝ) × ℝ → ℝ) q s ↦ ∫ t in c..d, G ((q, s), t)
    HasDerivAt (fun q ↦ (∫ s in a..q - r, S F q s) + ∫ s in q + r..b, S F q s)
      ((∫ s in a..p - r, S D p s) + (∫ s in p + r..b, S D p s) +
        (S F p (p - r) - S F p (p + r))) p := by
  intro S
  apply hasDerivAt_intervalCollar (F := S F) (D := S D) hU hp ha hb hl hr
    (continuousOn_intervalIntegral hF) (continuousOn_intervalIntegral hD)
  intro q hq s hs
  have slice {G : (ℝ × ℝ) × ℝ → ℝ}
      (hG : ContinuousOn G ((U ×ˢ (Icc l₁ h₁ ∪ Icc l₂ h₂)) ×ˢ uIcc c d)) :
      ContinuousOn (fun z : ℝ × ℝ ↦ G ((z.1, s),z.2)) (U ×ˢ uIcc c d) :=
    hG.comp (by fun_prop : Continuous (fun z : ℝ × ℝ ↦ ((z.1, s),z.2))).continuousOn
      (fun _ hz ↦ ⟨⟨hz.1, hs⟩, hz.2⟩)
  let J := fun v t ↦ ContinuousLinearMap.toSpanSingleton ℝ (D ((v, s), t))
  have hj : ContinuousOn J.uncurry (U ×ˢ uIcc c d) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp_continuousOn (slice hD)
  have hv := hasFDerivAt_intervalIntegral_of_continuousOn (F := fun v t ↦ F ((v, s), t)) hU
    (slice hF) hj (fun v hv t ht ↦ (hd v hv s hs t ht).hasFDerivAt) hq
  have hjq : IntervalIntegrable (J q) volume c d :=
    (hj.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht ↦ ⟨hq, ht⟩)).intervalIntegrable
  apply hv.hasDerivAt.congr_deriv
  rw [ContinuousLinearMap.intervalIntegral_apply hjq]
  simp only [J, S, ContinuousLinearMap.toSpanSingleton_apply_one]

/-- Fubini on a closed rectangle minus an inner column. Only the remaining strips need
to be integrable: the two shared faces have zero planar volume. -/
theorem setIntegral_coordinateRectangle_collar {f : ℝ^2 → ℝ} {a l h b c d : ℝ}
    (hal : a ≤ l) (hlh : l < h) (hhb : h ≤ b) (hcd : c ≤ d)
    (hL : IntegrableOn f (coordinateRectangle a l c d))
    (hR : IntegrableOn f (coordinateRectangle h b c d)) :
    ∫ y in coordinateRectangle a b c d \ coordinateRectangle l h c d, f y =
      (∫ s in a..l, ∫ t in c..d, f !₂[s, t]) + ∫ s in h..b, ∫ t in c..d, f !₂[s, t] := by
  have off (v : ℝ) : ∀ᵐ y : ℝ^2, y 0 ≠ v := by
    apply ae_iff.mpr
    simpa only [not_not] using volume_coordinate_eq (n := 2) 0 v
  have sets : coordinateRectangle a b c d \ coordinateRectangle l h c d =ᵐ[volume]
      coordinateRectangle a l c d ∪ coordinateRectangle h b c d := by
    filter_upwards [off l, off h] with y hyl hyh
    simp only [Set.mem_sdiff, mem_coordinateRectangle, mem_Icc, mem_union]
    grind
  have disj : Disjoint (coordinateRectangle a l c d) (coordinateRectangle h b c d) := by
    apply Set.disjoint_left.mpr
    intro y left right
    exact hlh.not_ge (right.1.1.trans left.1.2)
  rw [setIntegral_congr_set sets,
    setIntegral_union disj (measurableSet_coordinateRectangle ..) hL hR,
    setIntegral_coordinateRectangle_of_integrableOn hal hcd hL,
    setIntegral_coordinateRectangle_of_integrableOn hhb hcd hR]

end PDE.Analysis
