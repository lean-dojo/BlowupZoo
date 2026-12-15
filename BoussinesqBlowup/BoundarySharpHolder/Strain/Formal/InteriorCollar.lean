import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.InteriorCommutator
import Upstream.PDEAtlas.Analysis.Integration.MovingCollar
import Upstream.PDEAtlas.Analysis.Integration.PlanarCommutator
import Upstream.PDEAtlas.Elliptic.Planar.HessianMomentScale
import Upstream.PDEAtlas.Elliptic.Planar.MixedMomentPrice
import Upstream.PDEAtlas.Analysis.Approximation.CollarGrid
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.FaceMoments

/-!
# The two signed faces of the physical interior commutator

## Motivation
Which trace terms enter (4.52) as the inner rectangle translates inside a fixed cell?

## The idea
Keep the vorticity at the fixed integration point. Only the kernel and center weight are
differentiated. Two null coordinate faces do not affect the area integral but their traces
contribute, with opposite signs, to its derivative.

## Main results
* `holderWeight_hasDerivAt_collar` (all): the iterated derivative in any continuous chart.
* `holderWeight_hasDerivWithinAt_coordinateCollar` (all): the planar collar on a center set.
* `holderWeight_gridCollar_estimates` (all): the signed derivative and increments on a closed cell.
* `holderWeight_faceIntegral_le` (all): one physical face segment from local polynomial caps.
* `holderWeight_faceIntegral_le_of_derivatives` (all): price a physical face from the ordinary
  weight derivatives on its segments and the weighted vorticity on the face itself.

## Relations
Uses `hasDerivAt_rectangularCollar`, `setIntegral_coordinateRectangle_collar` and the
smoothness of the Hessian kernel and of `holderWeight` off the origin.

## What stays open
The strip and face budgets on the padded grid, wall cases and exterior are not proved.
-/

noncomputable section

open Metric MeasureTheory Set Filter Topology PDE.Common
open IncompressibleFlow.SharpHolder IncompressibleFlow GreenFunction PotentialTheory.Planar
namespace Boussinesq.BoundaryBlowup

/-- On the two interior strips the fixed physical vorticity is never differentiated.
Only the Hessian kernel and the center weight contribute to the volume derivative. -/
theorem holderWeight_hasDerivAt_collar {ω : ℝ^2 → ℝ} (hω : ContinuousOn ω quadrant)
    (i j : Fin 2) (k : Fin 3) (x₀ e : ℝ^2) (Y : ℝ × ℝ → ℝ^2) (hY : Continuous Y)
    {U : Set ℝ} {a b r p l₁ h₁ l₂ h₂ c d : ℝ} (hU : IsOpen U) (hp : p ∈ U)
    (ha : a ∈ Icc l₁ h₁) (hb : b ∈ Icc l₂ h₂) (hl : p - r ∈ Ioo l₁ h₁) (hr : p + r ∈ Ioo l₂ h₂) :
    let X := fun q : ℝ ↦ x₀ + q • e
    let K := hessianKernel i j
    let w := holderWeight k
    let F := fun x y ↦ K (x - y) * (w x - w y) * ω y
    let D := fun x y ↦ (fderiv ℝ K (x - y) e * (w x - w y) + K (x - y) * fderiv ℝ w x e) * ω y
    let S := fun (G : ℝ^2 → ℝ^2 → ℝ) q s ↦ ∫ t in c..d, G (X q) (Y (s, t))
    (∀ q ∈ U, ∀ s ∈ Icc l₁ h₁ ∪ Icc l₂ h₂, ∀ t ∈ uIcc c d,
      X q ∈ quadrant ∧ Y (s, t) ∈ quadrant ∧ X q ≠ Y (s, t)) →
    HasDerivAt (fun q ↦ (∫ s in a..q - r, S F q s) + ∫ s in q + r..b, S F q s)
      ((∫ s in a..p - r, S D p s) + (∫ s in p + r..b, S D p s) +
        (S F p (p - r) - S F p (p + r))) p := by
  intro X K w F D S geom
  let xx := fun z : (ℝ × ℝ) × ℝ ↦ X z.1.1
  let yy := fun z : (ℝ × ℝ) × ℝ ↦ Y (z.1.2, z.2)
  have hx : Continuous xx := by dsimp [xx, X]; fun_prop
  have hy : Continuous yy := hY.comp (by fun_prop)
  apply PDE.Analysis.hasDerivAt_rectangularCollar (F := fun z ↦ F (xx z) (yy z))
    (D := fun z ↦ D (xx z) (yy z)) hU hp ha hb hl hr
  · intro z hz
    obtain ⟨hq, ht, hn⟩ := geom _ hz.1.1 _ hz.1.2 _ hz.2
    have hk := (contDiffAt_hessianKernel (n := 1) i j (sub_ne_zero.mpr hn)).continuousAt
    have hw := (contDiffAt_holderWeight (n := 1) k (ne_zero_of_mem_quadrant hq)).continuousAt
    have hv := (contDiffAt_holderWeight (n := 1) k (ne_zero_of_mem_quadrant ht)).continuousAt
    have ho := (hω.continuousAt (isOpen_quadrant.mem_nhds ht)).comp (f := yy) hy.continuousAt
    exact (((hk.comp (f := xx - yy) (hx.sub hy).continuousAt).mul
      ((hw.comp (f := xx) hx.continuousAt).sub (hv.comp (f := yy) hy.continuousAt))).mul
        ho).continuousWithinAt
  · intro z hz
    obtain ⟨hq, ht, hn⟩ := geom _ hz.1.1 _ hz.1.2 _ hz.2
    have hk := contDiffAt_hessianKernel (n := 1) i j (sub_ne_zero.mpr hn)
    have hw := contDiffAt_holderWeight (n := 1) k (ne_zero_of_mem_quadrant hq)
    have hv := contDiffAt_holderWeight (n := 1) k (ne_zero_of_mem_quadrant ht)
    have dk := (hk.continuousAt_fderiv one_ne_zero).clm_apply (continuousAt_const (y := e))
    have dw := (hw.continuousAt_fderiv one_ne_zero).clm_apply (continuousAt_const (y := e))
    have ho := (hω.continuousAt (isOpen_quadrant.mem_nhds ht)).comp (f := yy) hy.continuousAt
    have term₁ := (dk.comp (f := xx - yy) (hx.sub hy).continuousAt).mul
      ((hw.continuousAt.comp (f := xx) hx.continuousAt).sub
        (hv.continuousAt.comp (f := yy) hy.continuousAt))
    have term₂ := (hk.continuousAt.comp (f := xx - yy) (hx.sub hy).continuousAt).mul
      (dw.comp (f := xx) hx.continuousAt)
    exact ((term₁.add term₂).mul ho).continuousWithinAt
  · intro q hq s hs t ht
    obtain ⟨hc, _, hn⟩ := geom q hq s hs t ht
    have dx : HasDerivAt X e q := by
      simpa only [Pi.add_apply, id_eq, one_smul, zero_add] using
        ((hasDerivAt_id q).smul_const e).const_add x₀
    have hk :=
      (differentiableAt_hessianKernel i j (sub_ne_zero.mpr hn)).hasFDerivAt.comp_hasDerivAt q
      (dx.sub_const (Y (s, t)))
    have hw :=
      (differentiableAt_holderWeight k (ne_zero_of_mem_quadrant hc)).hasFDerivAt.comp_hasDerivAt
        q dx
    simpa only [xx, yy, F, D, K, w, Pi.mul_apply, Function.comp_apply, Pi.sub_apply] using
      (hk.mul (hw.sub_const (w (Y (s, t))))).mul_const (ω (Y (s, t)))

/-- The signed derivative on the isometric image of the physical collar. The chart
transports its domain, not its physical vorticity or the indices of the kernel. -/
theorem holderWeight_hasDerivWithinAt_coordinateCollar {ω : ℝ^2 → ℝ} (hω : ContinuousOn ω quadrant)
    (i j : Fin 2) (k : Fin 3) (x₀ e : ℝ^2) (T : ℝ^2 ≃ₗᵢ[ℝ] ℝ^2)
    {U J : Set ℝ} {a b r p l₁ h₁ l₂ h₂ c d : ℝ} (hU : IsOpen U) (hp : p ∈ U) (hJ : p ∈ J)
    (ha : a ∈ Icc l₁ h₁) (hb : b ∈ Icc l₂ h₂) (hl : p - r ∈ Ioo l₁ h₁)
    (hr : p + r ∈ Ioo l₂ h₂) (hrad : 0 < r) (hcd : c ≤ d)
    (faces : ∀ q ∈ U, q ∈ J → a ≤ q - r ∧ q - r ≤ h₁ ∧ l₂ ≤ q + r ∧ q + r ≤ b) :
    let X := fun q : ℝ ↦ x₀ + q • e
    let K := hessianKernel i j
    let w := holderWeight k
    let F := fun x y ↦ K (x - y) * (w x - w y) * ω y
    let D := fun x y ↦ (fderiv ℝ K (x - y) e * (w x - w y) + K (x - y) * fderiv ℝ w x e) * ω y
    let S := fun (G : ℝ^2 → ℝ^2 → ℝ) q s ↦ ∫ t in c..d, G (X q) (T !₂[s, t])
    (∀ q ∈ U, ∀ s ∈ Icc l₁ h₁ ∪ Icc l₂ h₂, ∀ t ∈ uIcc c d,
      X q ∈ quadrant ∧ T !₂[s, t] ∈ quadrant ∧ X q ≠ T !₂[s, t]) →
    HasDerivWithinAt (fun q ↦ ∫ y in T '' (PDE.Analysis.coordinateRectangle a b c d \
        PDE.Analysis.coordinateRectangle (q - r) (q + r) c d), F (X q) y)
      ((∫ s in a..p - r, S D p s) + (∫ s in p + r..b, S D p s) +
        (S F p (p - r) - S F p (p + r))) J p := by
  intro X K w F D S geom
  let Y := fun z : ℝ × ℝ ↦ T !₂[z.1, z.2]
  have hy : Continuous Y := by
    apply T.continuous.comp
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    apply continuous_pi
    intro m
    fin_cases m <;> first | exact continuous_fst | exact continuous_snd
  have der := holderWeight_hasDerivAt_collar hω i j k x₀ e Y hy hU hp ha hb hl hr geom
  apply der.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ hJ
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hp), self_mem_nhdsWithin] with q hq hj
  obtain ⟨hleft, htop, hbot, hright⟩ := faces q hq hj
  rw [(LinearIsometryEquiv.measurePreserving T).setIntegral_image_emb
    T.toHomeomorph.measurableEmbedding]
  apply PDE.Analysis.setIntegral_coordinateRectangle_collar hleft (by linarith) hright hcd
  all_goals
    apply ContinuousOn.integrableOn_compact (PDE.Analysis.isCompact_coordinateRectangle ..)
    intro y hy
    have hs : y 0 ∈ Icc l₁ h₁ ∪ Icc l₂ h₂ := by
      first | exact Or.inl ⟨ha.1.trans hy.1.1, hy.1.2.trans htop⟩
            | exact Or.inr ⟨hbot.trans hy.1.1, hy.1.2.trans hb.2⟩
    obtain ⟨hx, hys, hne⟩ := geom q hq _ hs _ (by simpa [uIcc_of_le hcd] using hy.2)
    have hrepr : !₂[y 0, y 1] = y := by ext m; fin_cases m <;> rfl
    rw [hrepr] at hys hne
    have hk := (contDiffAt_hessianKernel (n := 1) i j (sub_ne_zero.mpr hne)).continuousAt
    have hw := (contDiffAt_holderWeight (n := 1) k (ne_zero_of_mem_quadrant hys)).continuousAt
    have hf : ContinuousAt (F (X q)) (T y) :=
      ((hk.comp (f := fun v ↦ X q - v) (continuousAt_const.sub continuousAt_id)).mul
        (continuousAt_const.sub hw)).mul (hω.continuousAt (isOpen_quadrant.mem_nhds hys))
    exact (hf.comp T.continuous.continuousAt).continuousWithinAt

/-- On a closed interior cell, differentiate along the requested coordinate axis, even
at an inward endpoint. A bound on the signed volume and two traces pays every increment
in this direction. The choice of axis does not move a budget from one row to another. -/
theorem holderWeight_gridCollar_estimates {ω : ℝ^2 → ℝ} (hω : ContinuousOn ω quadrant)
    (i j : Fin 2) (k : Fin 3) {A B r z c d : ℝ}
    (hr : B - A < r) (hA : 0 < A - r) (hz : 0 < z) (hc : 0 < c) (hcd : c ≤ d)
    (axis : Fin 2 := 0) :
    let T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) axis)
    let X := fun q : ℝ ↦ T !₂[q, z]
    let e : ℝ^2 := T !₂[1, 0]
    let K := hessianKernel i j
    let w := holderWeight k
    let F := fun x y ↦ K (x - y) * (w x - w y) * ω y
    let D := fun x y ↦ (fderiv ℝ K (x - y) e * (w x - w y) + K (x - y) * fderiv ℝ w x e) * ω y
    let S := fun (G : ℝ^2 → ℝ^2 → ℝ) q s ↦ ∫ t in c..d, G (X q) (T !₂[s, t])
    let V := fun q ↦ ∫ y in T '' (PDE.Analysis.coordinateRectangle (A - r) (B + r) c d \
      PDE.Analysis.coordinateRectangle (q - r) (q + r) c d), F (X q) y
    let charge := fun p ↦ (∫ s in A - r..p - r, S D p s) + (∫ s in p + r..B + r, S D p s) +
      (S F p (p - r) - S F p (p + r))
    (∀ p ∈ Icc A B, HasDerivWithinAt V (charge p) (Icc A B) p) ∧
      ∀ {C q v}, (∀ p ∈ Icc A B, |charge p| ≤ C) → q ∈ Icc A B → v ∈ Icc A B →
        |V v - V q| ≤ C * |v - q| := by
  intro T X e K w F D S V charge
  have hT : MapsTo T quadrant quadrant := by
    intro y hy
    fin_cases axis
    · change 0 < T y 0 ∧ 0 < T y 1
      simpa [T, LinearIsometryEquiv.piLpCongrLeft_apply] using
        (show 0 < y 0 ∧ 0 < y 1 from hy)
    · obtain ⟨hzero, hone⟩ := coordinateSwap_apply y
      exact ⟨hzero ▸ hy.2, hone ▸ hy.1⟩
  have deriv (p : ℝ) (hp : p ∈ Icc A B) : HasDerivWithinAt V (charge p) (Icc A B) p := by
    let δ := min (A - r) (r - (B - A)) / 4
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hd₁ : 4 * δ ≤ A - r := by
      dsimp [δ]
      linarith [min_le_left (A - r) (r - (B - A))]
    have hd₂ : 4 * δ ≤ r - (B - A) := by
      dsimp [δ]
      linarith [min_le_right (A - r) (r - (B - A))]
    have xeq (q : ℝ) : T !₂[0, z] + q • e = X q := by
      change T !₂[0, z] + q • T !₂[1, 0] = T !₂[q, z]
      rw [← T.map_smul, ← T.map_add]
      apply congrArg T
      ext m; fin_cases m <;> simp [PiLp.add_apply, PiLp.smul_apply]
    have der := holderWeight_hasDerivWithinAt_coordinateCollar hω i j k (T !₂[0, z]) e T
      (U := Ioo (A - δ) (B + δ)) (J := Icc A B)
      (l₁ := A - r - δ) (h₁ := B - r + δ)
      (l₂ := A + r - δ) (h₂ := B + r + δ) (a := A - r) (b := B + r)
      (r := r) (c := c) (d := d)
      isOpen_Ioo (p := p) (by constructor <;> linarith [hp.1, hp.2]) hp
      (by constructor <;> linarith [hp.1, hp.2]) (by constructor <;> linarith [hp.1, hp.2])
      (by constructor <;> linarith [hp.1, hp.2]) (by constructor <;> linarith [hp.1, hp.2])
      (by linarith [hp.1, hp.2]) hcd (fun q hq hJ ↦ by
        exact ⟨by linarith [hJ.1], by linarith [hJ.2], by linarith [hJ.1], by linarith [hJ.2]⟩)
    simp only [xeq] at der
    apply der
    intro q hq s hs t ht
    rw [uIcc_of_le hcd] at ht
    have hst : 0 < s ∧ s ≠ q := by
      rcases hs with hs | hs <;> constructor
      · linarith [hs.1]
      · exact ne_of_lt (by linarith [hs.2, hq.1])
      · linarith [hs.1, hp.1, hp.2]
      · exact ne_of_gt (by linarith [hs.1, hq.2])
    refine ⟨hT ⟨?_, hz⟩, hT ⟨hst.1, hc.trans_le ht.1⟩, ?_⟩
    · change 0 < q
      linarith [hq.1, hp.1, hp.2]
    · intro he
      exact hst.2 (congrArg (fun y : ℝ^2 ↦ y 0) (T.injective he)).symm
  refine ⟨deriv, fun {_ _ _} hC hq hv ↦ ?_⟩
  exact (convex_Icc A B).norm_image_sub_le_of_norm_hasDerivWithin_le deriv hC hq hv

/-- Price one actual face of the collar in either tangential direction. Only the kernel
is reflected when reducing the unsigned integral to the tabulated primitives: the source
and the two weight values are evaluated at their original physical points. -/
theorem holderWeight_faceIntegral_le {ω : ℝ^2 → ℝ} (hω : ContinuousOn ω quadrant)
    (entry axis : Fin 2) (k : Fin 3) (x : ℝ^2) {b lo left right hi W : ℝ}
    (hb : b ≠ 0) (hlo : lo ≤ left) (ordered : left ≤ right) (hhi : right ≤ hi)
    (away : ∀ t ∈ Ioo lo hi, t ≠ 0 ∧ t ≠ b ∧ t ≠ -b)
    (coeff : Fin 3 → ℝ) (hc : ∀ j, 0 ≤ coeff j) (hW : 0 ≤ W) :
    let T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) axis)
    let Y := fun t : ℝ ↦ x - T !₂[t, b]
    (∀ t ∈ Icc left right, Y t ∈ quadrant) → (∀ t ∈ Icc left right, |ω (Y t)| ≤ W) →
    (∀ t ∈ Icc left right, |holderWeight k x - holderWeight k (Y t)| ≤
      ∑ j, coeff j * |t ^ (j : ℕ)|) →
    |∫ t in left..right, hessianKernel 0 entry (x - Y t) *
      (holderWeight k x - holderWeight k (Y t)) * ω (Y t)| ≤
      ∑ j, (coeff j * W) *
        |faceMomentPrimitive entry j b hi - faceMomentPrimitive entry j b lo| := by
  intro T Y hQ hsource hweight
  have hZ : Continuous (fun t : ℝ ↦ (!₂[t, b] : ℝ^2)) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i; fin_cases i <;> first | exact continuous_id | exact continuous_const
  have hY : Continuous Y := continuous_const.sub (T.continuous.comp hZ)
  have hdiff (t : ℝ) : x - Y t = T !₂[t, b] := sub_sub_cancel x _
  have hk (t : ℝ) : |hessianKernel 0 entry (x - Y t)| = |hessianKernel 0 entry !₂[t,b]| := by
    rw [hdiff]
    fin_cases axis
    · have hid : T !₂[t, b] = !₂[t, b] := by
        ext i; simp [T, LinearIsometryEquiv.piLpCongrLeft_apply]
      rw [hid]
    · fin_cases entry
      · exact (congrArg abs (hessianKernel_zero_zero_swap !₂[t, b])).trans (abs_neg _)
      · exact congrArg abs (hessianKernel_zero_one_swap !₂[t, b])
  refine abs_integral_le_faceMoments entry hb hlo ordered hhi away ?_ _
    (fun j ↦ mul_nonneg (hc j) hW) ?_
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ordered]
    intro t ht
    have hn : x - Y t ≠ 0 := by
      rw [hdiff, EmbeddingLike.map_ne_zero_iff]
      exact fun he ↦ hb (congrArg (fun z : ℝ^2 ↦ z 1) he)
    have hker := (contDiffAt_hessianKernel 0 entry hn (n := 0)).continuousAt
    have hw := (contDiffAt_holderWeight (n := 0) k
      (ne_zero_of_mem_quadrant (hQ t ht))).continuousAt
    have hK : ContinuousAt (fun s ↦ hessianKernel 0 entry (x - Y s)) t :=
      ContinuousAt.comp (f := fun s ↦ x - Y s) (x := t) hker (continuous_const.sub hY).continuousAt
    have hD : ContinuousAt (fun s ↦ holderWeight k x - holderWeight k (Y s)) t :=
      continuousAt_const.sub (ContinuousAt.comp (f := Y) (x := t) hw hY.continuousAt)
    exact (hK.mul hD).continuousWithinAt.mul ((hω.comp hY.continuousOn hQ) t ht)
  · intro t ht
    simp only [abs_mul, hk]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hweight t ht) (abs_nonneg _))
      (hsource t ht) (abs_nonneg _) (mul_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (abs_nonneg _)))).trans_eq ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring

open PDE PDE.Analysis

/-- Group the ordinary weight increment by its tangential degree on either oriented face.
The Hessian bounds are required along each actual center-to-source segment. -/
theorem holderWeight_face_taylor_le (axis : Fin 2) (k : Fin 3) (x : ℝ^2) (b t : ℝ)
    (G : Fin 2 → ℝ) (H : Fin 2 → Fin 2 → ℝ) :
    let swap := Equiv.swap (0 : Fin 2) axis
    let T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ swap
    let s := -T !₂[t, b]
    let w := holderWeight k
    let coeff : Fin 3 → ℝ := ![G (swap 1) * |b| + H (swap 1) (swap 1) * b ^ 2 / 2,
      G axis + H 0 1 * |b|, H axis axis / 2]
    (∀ u ∈ Icc (0 : ℝ) 1, x + u • s ≠ 0) → (∀ i, |partialDeriv i w x| ≤ G i) →
    (∀ i j, i ≤ j → ∀ u ∈ Icc (0 : ℝ) 1, |partialDeriv i (partialDeriv j w) (x + u • s)| ≤ H i j) →
    |w x - w (x + s)| ≤ ∑ j, coeff j * |t ^ (j : ℕ)| := by
  intro swap T s w coeff hn hG hH
  rw [abs_sub_comm]
  apply (abs_sub_le_planar_taylor G H (fun u hu ↦ contDiffAt_holderWeight k (hn u hu)) hG hH).trans
  apply le_of_eq
  fin_cases axis
  · simp only [Fin.isValue, Fin.zero_eta, Equiv.swap_self, PiLp.neg_apply,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_refl, Equiv.refl_apply,
      Matrix.cons_val_zero, abs_neg, Matrix.cons_val_one, Matrix.cons_val_fin_one, even_two,
      Even.neg_pow, abs_pow, Fin.sum_univ_three, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero,
      mul_one, Nat.one_mod, pow_one, Matrix.cons_val, Nat.mod_succ, sq_abs, s, T, swap, coeff]
    ring
  · simp only [Fin.isValue, Fin.mk_one, PiLp.neg_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply, Equiv.symm_swap, Equiv.swap_apply_left, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, abs_neg, Equiv.swap_apply_right, Matrix.cons_val_zero, even_two,
      Even.neg_pow, abs_pow, Fin.sum_univ_three, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero,
      mul_one, Nat.one_mod, pow_one, Matrix.cons_val, Nat.mod_succ, sq_abs, s, T, swap, coeff]
    ring

/-- Integrate the physical weighted-source majorant using the three signed face primitives on
a sign cell. Only the kernel coordinates are exchanged; the vorticity stays at its physical site. -/
theorem holderWeight_faceIntegral_le_of_derivatives {ω : ℝ^2 → ℝ} (hω : ContinuousOn ω quadrant)
    (entry axis : Fin 2) (k : Fin 3) (x : ℝ^2) {b lo left right hi E I : ℝ}
    (hb : b ≠ 0) (hlo : lo ≤ left) (ordered : left ≤ right) (hhi : right ≤ hi)
    (away : ∀ t ∈ Ioo lo hi, t ≠ 0 ∧ t ≠ b ∧ t ≠ -b) (φ : ℝ^2 → ℝ)
    (hE : 0 ≤ E) (hI : 0 ≤ I) (G : Fin 2 → ℝ) (H : Fin 2 → Fin 2 → ℝ) :
    let swap := Equiv.swap (0 : Fin 2) axis
    let T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ swap
    let Y := fun t : ℝ ↦ x - T !₂[t, b]
    let w := holderWeight k
    let coeff : Fin 3 → ℝ := ![G (swap 1) * |b| + H (swap 1) (swap 1) * b ^ 2 / 2,
      G axis + H 0 1 * |b|, H axis axis / 2]
    (∀ t ∈ Icc left right, Y t ∈ quadrant ∧ 0 < φ (Y t) ∧ |ω (Y t) * φ (Y t)| ≤ E ∧
      (φ (Y t))⁻¹ ≤ I) →
    (∀ t ∈ Icc left right, ∀ u ∈ Icc (0 : ℝ) 1, x + u • (-T !₂[t, b]) ≠ 0) →
    (∀ i, |partialDeriv i w x| ≤ G i) →
    (∀ i j, i ≤ j → ∀ t ∈ Icc left right, ∀ u ∈ Icc (0 : ℝ) 1,
      |partialDeriv i (partialDeriv j w) (x + u • (-T !₂[t, b]))| ≤ H i j) →
    |∫ t in left..right, hessianKernel 0 entry (x - Y t) * (w x - w (Y t)) * ω (Y t)| ≤
      ∑ j, (coeff j * (E * I)) *
        |faceMomentPrimitive entry j b hi - faceMomentPrimitive entry j b lo| := by
  intro swap T Y w coeff hsource hn hG hH
  have gpos i := (abs_nonneg _).trans (hG i)
  have hpos i j (hij : i ≤ j) := (abs_nonneg _).trans
    (hH i j hij left ⟨le_rfl, ordered⟩ 0 ⟨le_rfl, zero_le_one⟩)
  apply holderWeight_faceIntegral_le hω entry axis k x hb hlo ordered hhi away coeff _
    (mul_nonneg hE hI)
  · exact fun t ht ↦ (hsource t ht).1
  · intro t ht
    obtain ⟨_, hp, hs, hi⟩ := hsource t ht
    rw [abs_mul, abs_of_pos hp] at hs
    exact ((le_div_iff₀ hp).mpr hs).trans
      (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hi hE)
  · intro t ht
    simpa only [Y, sub_eq_add_neg] using holderWeight_face_taylor_le axis k x b t G H
      (hn t ht) hG (fun i j hij ↦ hH i j hij t ht)
  · intro j
    have hg₀ := gpos (swap 1); have hg₁ := gpos axis
    have hh₀ := hpos (swap 1) (swap 1) le_rfl; have hh₁ := hpos axis axis le_rfl
    have hh₂ := hpos 0 1 (by decide)
    fin_cases j
    · exact add_nonneg (mul_nonneg hg₀ (abs_nonneg _))
        (div_nonneg (mul_nonneg hh₀ (sq_nonneg _)) (by norm_num))
    · exact add_nonneg hg₁ (mul_nonneg hh₂ (abs_nonneg _))
    · exact div_nonneg hh₁ (by norm_num)

end Boussinesq.BoundaryBlowup
