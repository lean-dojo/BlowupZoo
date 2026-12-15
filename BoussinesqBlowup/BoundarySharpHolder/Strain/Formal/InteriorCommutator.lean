import Upstream.PDEAtlas.Analysis.Calculus.Taylor.CoefficientBudget
import Upstream.PDEAtlas.Analysis.Calculus.Taylor.PlanarCoefficients
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.InteriorWindow
import Upstream.PDEAtlas.Analysis.Integration.TranslatedHolder

/-!
# The moving weight commutator inside the quadrant

## Motivation
What must the two translated rectangular commutator rows of Part II pay for?

## The idea
On the common offset box write the weight difference as a relative weight change times
the weighted vorticity. One term uses its directional increment and one its pointwise envelope.

## Main results
* `holderWeight_linearCoeff_rows`, `holderWeight_quadraticCoeff_rows` (all): coefficient bounds.
* `holderWeight_relative_eq_taylor` (all): the five coefficients for the actual positive weight.
* `box_commutator_pair_le` (all): the two costs for any Hessian entry on interior boxes.

## Relations
Uses `integral_box_commutator_translate` and `HolderSpace.integral_translated_coeff_pair_le`.

## What stays open
Numerical derivative extrema and kernel moments remain inputs. No wall-crossing window is priced.
-/

noncomputable section

open Metric MeasureTheory Set Filter Topology PDE.Common
open IncompressibleFlow.SharpHolder IncompressibleFlow GreenFunction PotentialTheory.Planar
open scoped ENNReal NNReal

namespace Boussinesq.BoundaryBlowup

/-- All derivatives of the positive radial Hölder weights exist off the origin. -/
theorem contDiffAt_holderWeight (k : Fin 3) {y : ℝ^2} (hy : y ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (holderWeight k) y := by
  apply ContDiffAt.sum
  intro j _; exact contDiffAt_const.mul (PDE.Analysis.Radial.contDiffAt_norm_rpow _ hy)

/-- Both bounds for either linear coefficient of the actual relative weight, using the
first two derivatives of the inverse weight on one center segment. -/
theorem holderWeight_linearCoeff_rows (k : Fin 3) (i j : Fin 2) (a : ℝ^2) {lo hi W A C B : ℝ} :
    let line := PDE.coordinateLine i a
    let w := holderWeight k
    let H := PDE.partialDeriv j (fun y ↦ (w y)⁻¹)
    (∀ u ∈ uIcc lo hi, line u ∈ quadrant ∧ |w (line u)| ≤ W ∧
      |PDE.partialDeriv i w (line u)| ≤ A ∧ |H (line u)| ≤ C ∧
      |PDE.partialDeriv i H (line u)| ≤ B) →
    let F := fun u ↦ w (line u) * H (line u)
    (∀ u ∈ uIcc lo hi, |F u| ≤ W * C) ∧ |F hi - F lo| ≤ (A * C + W * B) * |hi - lo| := by
  intro line w H row
  apply PDE.Analysis.coordinateProduct_abs_and_increment_le i a w H
  · intro u hu
    obtain ⟨hq, hw, ha, _, _⟩ := row u hu
    exact ⟨differentiableAt_holderWeight k (ne_zero_of_mem_quadrant hq), hw, ha⟩
  · intro u hu
    obtain ⟨hq, _, _, hc, hb⟩ := row u hu
    have hn := ne_zero_of_mem_quadrant hq
    have hd := (contDiffAt_holderWeight (n := 2) k hn).inv (holderWeight_pos k hn).ne'
    exact ⟨(hd.partialDeriv (k := 1) j (by norm_num)).differentiableAt (by norm_num), hc, hb⟩

/-- Both bounds for any quadratic coefficient of the actual relative weight. Only the
weight and its first partial are needed at the centers; the second and third inverse-weight
partials are bounded on the points swept out by the offset. The triangle weight costs half. -/
theorem holderWeight_quadraticCoeff_rows (k : Fin 3) (i j l : Fin 2) (a s : ℝ^2)
    {lo hi W A C B : ℝ} :
    let line := PDE.coordinateLine i a
    let w := holderWeight k
    let H := PDE.partialDeriv j (PDE.partialDeriv l (fun y ↦ (w y)⁻¹))
    (∀ u ∈ uIcc lo hi, line u ∈ quadrant ∧ |w (line u)| ≤ W ∧ |PDE.partialDeriv i w (line u)| ≤ A) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ uIcc lo hi, let y := line u + t • s
      y ∈ quadrant ∧ |H y| ≤ C ∧ |PDE.partialDeriv i H y| ≤ B) →
    let Q := fun u ↦ w (line u) * ∫ t in (0 : ℝ)..1, (1 - t) * H (line u + t • s)
    (∀ u ∈ uIcc lo hi, |Q u| ≤ W * C / 2) ∧ |Q hi - Q lo| ≤ (A * C + W * B) * |hi - lo| / 2 := by
  intro line w H center swept
  apply PDE.Analysis.triangularCoeff_abs_and_increment_le i a s w H
  · intro u hu
    obtain ⟨hq, hw, ha⟩ := center u hu
    exact ⟨differentiableAt_holderWeight k (ne_zero_of_mem_quadrant hq), hw, ha⟩
  · intro t ht u hu
    obtain ⟨hq, hc, hb⟩ := swept t ht u hu
    have hn := ne_zero_of_mem_quadrant hq
    have hd := (contDiffAt_holderWeight (n := 3) k hn).inv (holderWeight_pos k hn).ne'
    exact ⟨((hd.partialDeriv (k := 2) l (by norm_num)).partialDeriv (k := 1) j
      (by norm_num)).differentiableAt (by norm_num), hc, hb⟩

/-- The relative weight coefficient on an interior offset is exactly the five monomials of
Part II p. 37. No new regularity of the vorticity or numerical coefficient bound is needed. -/
theorem holderWeight_relative_eq_taylor (k : Fin 3) {x s : ℝ^2} (hx : x ∈ quadrant)
    (hy : s + x ∈ quadrant) :
    let w := holderWeight k
    let f := fun y ↦ (w y)⁻¹
    let H := fun i j : Fin 2 ↦ w x * ∫ t in (0 : ℝ)..1,
      (1 - t) * PDE.partialDeriv i (PDE.partialDeriv j f) (x + t • s)
    w x / w (s + x) - 1 = (w x * PDE.partialDeriv 0 f x) * s 0 +
      (w x * PDE.partialDeriv 1 f x) * s 1 + (s 0 ^ 2 * H 0 0 +
        2 * s 0 * s 1 * H 0 1 + s 1 ^ 2 * H 1 1) := by
  intro w f H
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 2 f (x + t • s) := by
    have h := convex_quadrant hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
    rw [show (1 - t) • x + t • (s + x) = x + t • s by module] at h
    have hn := ne_zero_of_mem_quadrant h
    exact (contDiffAt_holderWeight (n := 2) k hn).inv (holderWeight_pos k hn).ne'
  have he := PDE.Analysis.quadratic_taylor_planar_coefficients hf
  dsimp only at he
  have hpos : w x ≠ 0 := (holderWeight_pos k (ne_zero_of_mem_quadrant hx)).ne'
  calc
    _ = w x * (f (x + s) - f x) := by
      dsimp [f]; rw [add_comm s x, mul_sub, mul_inv_cancel₀ hpos, div_eq_mul_inv]
    _ = _ := by rw [he]; dsimp [H]; ring

/-- The common moving-window term of (4.51). One charge uses the actual directional seminorm
of the weighted vorticity; the other uses its pointwise envelope times the coefficient change.
This applies to any of the three Hessian kernels on boxes inside the quadrant. -/
theorem box_commutator_pair_le {ω ψ : ℝ^2 → ℝ} (hψ : IsHalfPlaneStream ω ψ)
    (i l j : Fin 2) {x z : ℝ^2} (hline : ∀ m ≠ j, x m = z m) (a b₁ b₂ : ℝ)
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hQ : box a b₁ b₂ x ∪ box a b₁ b₂ z ⊆ quadrant)
    {D : Set (ℝ^2)} (hD : box a b₁ b₂ x ∪ box a b₁ b₂ z ⊆ D)
    (hf : HolderSpace.directionalSeminorm j (1 / 2) D (fun y ↦ ω y * holderWeight 0 y) ≠ ⊤)
    (E : ℝ^2 → ℝ) :
    let w := holderWeight 0
    let q := fun u s ↦ w u / w (s + u) - 1
    let K := hessianKernel i l
    let T := box a b₁ b₂ 0
    let G := fun u ↦ ∫ y in box a b₁ b₂ u, K (u - y) * (w u - w y) * ω y
    IntegrableOn (fun s ↦ |K (-s) * q z s|) T →
    IntegrableOn (fun s ↦ |K (-s) * (q x s - q z s)| * E s) T →
    (∀ᵐ s ∂volume.restrict T, |ω (s + x) * w (s + x)| ≤ E s) →
    |G x - G z| ≤ (HolderSpace.directionalSeminorm j (1 / 2) D (fun y ↦ ω y * w y)).toReal *
      ‖x - z‖ ^ (1 / 2 : ℝ) * (∫ s in T, |K (-s) * q z s|) +
        ∫ s in T, |K (-s) * (q x s - q z s)| * E s := by
  intro w q K T G hi hj he
  have rep (u : ℝ^2) (hu : u ∈ quadrant) (hs : box a b₁ b₂ u ⊆ quadrant) := by
    have hm : Measurable w := by unfold w holderWeight; fun_prop
    have tr := integral_box_commutator_translate K w ω a b₁ b₂ u
      (fun y hy ↦ (holderWeight_pos 0 (ne_zero_of_mem_quadrant (hs hy))).ne')
    have hr := integrableOn_hessianKernel_weight_difference (isCompact_box u) i l u hm
      (fun y hy ↦ (differentiableAt_holderWeight 0 (ne_zero_of_mem_quadrant (hs hy))).continuousAt
        |>.continuousWithinAt) (differentiableAt_holderWeight 0 (ne_zero_of_mem_quadrant hu))
      (hψ.continuousOn_source.mono hs)
    exact And.intro (tr.1.mp hr) tr.2
  obtain ⟨ix, ex⟩ := rep x hx (subset_union_left.trans hQ)
  obtain ⟨iz, ez⟩ := rep z hz (subset_union_right.trans hQ)
  change |(∫ y in box a b₁ b₂ x, _) - ∫ y in box a b₁ b₂ z, _| ≤ _
  rw [ex, ez]
  apply HolderSpace.integral_translated_coeff_pair_le (measurableSet_box _) hline _ hf
    ix iz hi hj he
  intro s hs
  have hmem (u : ℝ^2) : s + u ∈ box a b₁ b₂ u := by
    change s ∈ (· + u) ⁻¹' box a b₁ b₂ u; rwa [preimage_add_right_box]
  exact ⟨hD (Or.inl (hmem x)), hD (Or.inr (hmem z))⟩

end Boussinesq.BoundaryBlowup
