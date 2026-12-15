module

public import BoussinesqBlowup.Boundary.Stability.HolderLargeDistance
public import BoussinesqBlowup.Boundary.Stability.HolderEstimate
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# Separated pairs at the last mesh radius

## Motivation
How much does an absolute exterior error cost when the partner can lie past the last cell?

## The idea
Split at the last square. Use separation inside it and the radial gap bound outside it;
the absolute exterior error is divided by the square root of that same mesh radius.

## Main results
* `holderGap_mul_add_le_separated_mesh` (all): maximum of the two complete endpoint costs.
* `holderGap_mul_abs_sub_le_buffered_exterior` (all): a finite buffer for short pairs.

* `holderGap_mul_abs_sub_le_exterior_pairs` (all): joint short- and long-pair costs.

* `FrozenProfile.correctedHolderDamping_le_of_secants` (all): corrected damping at either base.

## Relations
Uses `holderGap_mul_add_le_exterior` and `holderGap_le_div_sqrt`.

## What stays open
The short-pair comparison needs the derivative budget on the buffer. The damping and nonlocal
terms still have to be checked at both physical bases.
-/

@[expose] public noncomputable section

open PDE

namespace Boussinesq.BoundaryBlowup

/-- On separated pairs the gap weight pays at most the inverse square root of the separation. -/
theorem holderGap_le_div_sqrt_of_le (j : Fin 3) {h : ℝ^2} {ρ : ℝ} (hρ : 0 < ρ)
    (hle : ρ ≤ ‖h‖) : holderGap j h ≤ holderGapBound j / √ρ := by
  have hg := holderGap_le_div_sqrt j (norm_pos_iff.mp (hρ.trans_le hle))
  have hG := (mul_nonneg (holderGap_nonneg j h) (Real.sqrt_nonneg _)).trans
    (holderGap_mul_sqrt_norm_le j h)
  exact hg.trans (div_le_div_of_nonneg_left hG (Real.sqrt_pos.2 hρ) (Real.sqrt_le_sqrt hle))

/-- For an inner base and a separated partner, bound the sum of endpoint costs on the mesh
or outside it, carrying an additive exterior error at the same last radius. -/
theorem holderGap_mul_add_le_separated_mesh {Y Y₂ ρ M N err : ℝ} (hY : √2 * Y₂ < Y)
    (hρ : 0 < ρ) (herr : 0 ≤ err) (j : Fin 3) {p q : ℝ^2} (hp : p ∈ boxRegion Y₂)
    (hq : q ∈ quadrant) (hsep : ρ ≤ ‖p - q‖) {B : ℝ^2 → ℝ}
    (hB : ∀ x ∈ quadrant, 0 ≤ B x) (hmesh : ∀ x ∈ boxRegion Y, B x ≤ M)
    (hext : ∀ x ∈ farRegion Y, (B x - err) / √‖x‖ ≤ N) :
    holderGap j (p - q) * (B p + B q) ≤ max (holderGapBound j / √ρ * (2 * M))
      (holderGapBound j * √(SeparatedPairBudget.farFactor Y Y₂) * (M / √Y + (N + err / √Y))) := by
  have hY₂ := hp.1.1.le.trans hp.2.1
  have hYY : Y₂ ≤ Y := (le_mul_of_one_le_left hY₂ (by norm_num : 1 ≤ √2)).trans hY.le
  have hMp := hmesh p (boxRegion_mono hYY hp)
  rcases mem_boxRegion_or_mem_farRegion (Y := Y) hq with hqY | hqY
  · apply le_trans _ (le_max_left ..)
    have hg := holderGap_le_div_sqrt_of_le j hρ hsep
    apply mul_le_mul hg _ (add_nonneg (hB p hp.1) (hB q hq)) ((holderGap_nonneg j _).trans hg)
    linarith only [hMp, hmesh q hqY]
  · apply le_trans _ (le_max_right ..)
    apply holderGap_mul_add_le_exterior hY j hp hqY (hB p hp.1) (hB q hq) hMp
    have hy := hp.1.1.trans_le (hp.2.1.trans hYY)
    have he := div_le_div_of_nonneg_left herr (Real.sqrt_pos.2 hy)
      (Real.sqrt_le_sqrt (lt_norm_of_mem_farRegion hqY).le)
    have hN := hext q hqY
    rw [sub_div] at hN
    linarith only [he, hN]

/-- A derivative check for the assembled scalar outside the buffered square pays its
weighted difference on every short exterior pair, including those straddling the last mesh face. -/
theorem holderGap_mul_abs_sub_le_buffered_exterior {f : ℝ^2 → ℝ} {Y ρ A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ y ∈ quadrant, Y - ρ ≤ y 0 ∨ Y - ρ ≤ y 1 → DifferentiableAt ℝ f y)
    (hbound : ∀ y ∈ quadrant, Y - ρ ≤ y 0 ∨ Y - ρ ≤ y 1 → ∀ i, |∂[i] f y| ≤ A)
    (j : Fin 3) {p q : ℝ^2} (hp : p ∈ quadrant) (hq : q ∈ quadrant)
    (hfar : p ∈ farRegion Y ∨ q ∈ farRegion Y) (hnear : ‖p - q‖ ≤ ρ) :
    holderGap j (p - q) * |f p - f q| ≤ holderGapBound j * (√2 * A) * √ρ := by
  let out := fun y : ℝ^2 ↦ Y - ρ ≤ y 0 ∨ Y - ρ ≤ y 1
  have buffer {u v : ℝ^2} (hu : u ∈ farRegion Y) (huv : ‖u - v‖ ≤ ρ) : out u ∧ out v := by
    have hboth (i : Fin 2) (hi : Y < u i) : Y - ρ ≤ u i ∧ Y - ρ ≤ v i := by
      have hd : |u i - v i| ≤ ρ := (EuclideanSpace.abs_apply_le_norm (u - v) i).trans huv
      constructor <;> linarith only [hi, (abs_le.mp hd).2, (norm_nonneg _).trans huv]
    rcases hu.2 with h | h
    · obtain ⟨hu, hv⟩ := hboth 0 h; exact ⟨Or.inl hu, Or.inl hv⟩
    · obtain ⟨hu, hv⟩ := hboth 1 h; exact ⟨Or.inr hu, Or.inr hv⟩
  obtain ⟨hp', hq'⟩ : out p ∧ out q := hfar.elim (buffer · hnear)
    (fun h ↦ (buffer h (by rwa [norm_sub_rev])).symm)
  have hdiff := PDE.Analysis.abs_sub_le_of_partialDeriv_le_offSquare
    (fun y h k ↦ hf y ⟨h, k⟩) (fun y h k h' ↦ hbound y ⟨h, k⟩ h' 0)
    (fun y h k h' ↦ hbound y ⟨h, k⟩ h' 1) hp.1 hp.2 hq.1 hq.2 hp' hq'
  have hLip : |f p - f q| ≤ A * (√2 * ‖p - q‖) := by
    rw [← mul_add] at hdiff
    exact hdiff.trans (mul_le_mul_of_nonneg_left
      (PDE.Analysis.abs_add_abs_le_sqrt_two_mul_norm (p - q)) hA)
  have hg := holderGap_mul_sqrt_norm_le j (p - q)
  have hg₀ := (mul_nonneg (holderGap_nonneg j _) (Real.sqrt_nonneg _)).trans hg
  calc holderGap j (p - q) * |f p - f q| ≤ holderGap j (p - q) * (A * (√2 * ‖p - q‖)) :=
        mul_le_mul_of_nonneg_left hLip (holderGap_nonneg ..)
    _ = (holderGap j (p - q) * √‖p - q‖) * (√2 * A) * √‖p - q‖ := by
      conv_lhs => rw [← Real.sq_sqrt (norm_nonneg (p - q))]
      ring
    _ ≤ _ := by gcongr

/-- For one assembled scalar a single value and derivative certificate covers every pair
with an exterior endpoint, regardless of which endpoint is the base and whether the pair crosses
the mesh face. All bounds refer to that scalar, not its separate addends. -/
theorem holderGap_mul_abs_sub_le_exterior_pairs {f : ℝ^2 → ℝ} {Y ρ A I E : ℝ}
    (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hf : ∀ y ∈ quadrant, Y - ρ ≤ y 0 ∨ Y - ρ ≤ y 1 → DifferentiableAt ℝ f y)
    (hbound : ∀ y ∈ quadrant, Y - ρ ≤ y 0 ∨ Y - ρ ≤ y 1 → ∀ i, |∂[i] f y| ≤ A)
    (hmesh : ∀ y ∈ boxRegion Y, |f y| ≤ I) (hext : ∀ y ∈ farRegion Y, |f y| ≤ E)
    (j : Fin 3) {p q : ℝ^2} (hp : p ∈ quadrant) (hq : q ∈ quadrant)
    (hfar : p ∈ farRegion Y ∨ q ∈ farRegion Y) :
    holderGap j (p - q) * |f p - f q| ≤ max (holderGapBound j * (√2 * A) * √ρ)
      (holderGapBound j / √ρ * (E + max E I)) := by
  rcases le_total ‖p - q‖ ρ with hshort | hlong
  · exact (holderGap_mul_abs_sub_le_buffered_exterior hA hf hbound j hp hq hfar hshort).trans
      (le_max_left ..)
  have hall (y) (hy : y ∈ quadrant) : |f y| ≤ max E I :=
    (mem_boxRegion_or_mem_farRegion (Y := Y) hy).elim
      (fun h ↦ (hmesh y h).trans (le_max_right ..)) (fun h ↦ (hext y h).trans (le_max_left ..))
  have hsum : |f p - f q| ≤ E + max E I := by
    apply (abs_sub _ _).trans
    rcases hfar with h | h
    · exact add_le_add (hext _ h) (hall _ hq)
    · simpa only [add_comm] using add_le_add (hext _ h) (hall _ hp)
  have hg := holderGap_le_div_sqrt_of_le j hρ hlong
  exact (mul_le_mul hg hsum (abs_nonneg _) ((holderGap_nonneg ..).trans hg)).trans (le_max_right ..)

/-- If all nonzero coordinate gaps expand at rate at least `c`, their weighted logarithmic
gap rate is at most `-c/2`. Tied coordinates incur no secant requirement. -/
theorem holderGapRate_le_of_secants (j : Fin 3) {h e : ℝ^2} (hh : h ≠ 0) {c : ℝ}
    (hsec : ∀ i, h i ≠ 0 → c ≤ e i / h i) :
    FrozenProfile.holderGapRate j h e ≤ -(c / 2) := by
  have rate (i : Fin 2) : (if h i = 0 then |(c • h) i| else if 0 < h i then (c • h) i
      else -(c • h) i) ≤ (if h i = 0 then |e i| else if 0 < h i then e i else -e i) := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    split_ifs with hz hp
    · simp [hz]
    · exact (le_div_iff₀ hp).mp (hsec i hz)
    · exact neg_le_neg ((le_div_iff_of_neg (lt_of_le_of_ne (not_lt.mp hp) hz)).mp (hsec i hz))
  rw [← holderGapRate_smul_self j hh c]
  unfold FrozenProfile.holderGapRate
  simp only [div_neg, neg_le_neg_iff]
  have hq₁ := holderGapCoeff_pos j 0
  have hq₂ := holderGapCoeff_pos j 1
  have hq₃ := holderGapCoeff_pos j 2
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left (rate 0) (by positivity))
    (mul_le_mul_of_nonneg_left (rate 1) (by positivity))

/-- A lower bound on the active velocity secants pays the gap part of the corrected damping.
The one-point damping is evaluated at the chosen physical base; the dilation is exact. -/
theorem FrozenProfile.correctedHolderDamping_le_of_secants (P : FrozenProfile) (j : Fin 3)
    (U : ℝ^2 → ℝ^2) (p : ℝ^2) {x z : ℝ^2} (hneq : x ≠ z) {c : ℝ}
    (hsec : ∀ i, (x - z) i ≠ 0 → c ≤ (P.numericalVelocity x + U x -
      (P.numericalVelocity z + U z)) i / (x - z) i) :
    P.holderDampingCoefficient j p x z + P.holderGapCorrection j U x z ≤
      P.dampingCoefficient j (holderWeight j) p - (P.spatialRate + c) / 2 := by
  have he : P.numericalTransport x + U x - (P.numericalTransport z + U z) =
      P.spatialRate • (x - z) + (P.numericalVelocity x + U x - (P.numericalVelocity z + U z)) := by
    simp only [FrozenProfile.numericalTransport, smul_sub]; abel
  have hr := holderGapRate_le_of_secants j (sub_ne_zero.mpr hneq) (e := P.numericalTransport x +
      U x - (P.numericalTransport z + U z)) (c := P.spatialRate + c) (by
    intro i hi
    rw [he, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_div, mul_div_cancel_right₀ _ hi]
    exact add_le_add le_rfl (hsec i hi))
  unfold FrozenProfile.holderDampingCoefficient FrozenProfile.holderGapCorrection
  linarith only [hr]

end Boussinesq.BoundaryBlowup
