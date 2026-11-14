/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Similarity.Coordinates
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Fixed-order bounds for the physical similarity coordinates

The similarity coordinates of Section 3.1, (3.2), and Lemma 4.1 solve `q - z ^ 2 q ^ a = τ` for
`q`, with `τ = 1 - t`. Lemma 4.1 differentiates them once; here every order is bounded. The jets of
`g ∘ inverseCoordinates` are computed through the inverse Jacobian (`iteratedFDeriv_comp_inverse`)
and are bounded on the compact normalized set `q = 1`, `|η| ≤ 1`. The anisotropic dilation then
gives a loss of one power of `q` per derivative (`homogeneous_derivative_bound`).

## Main definitions

* `inverseCoordinates`: the map `(τ, x, z) ↦ (q, x, z)`.
* `dilation`: the anisotropic dilation, of weight one in time and squared radius and weight `D`
  in the axial variable.
* `physicalQ`, `physicalEta`, `physicalX`: the coordinates `q`, `η` and `x / q` as functions of
  physical time.

## Main results

* `iteratedFDeriv_comp_inverse`: jets of `g ∘ inverseCoordinates` through the inverse Jacobian.
* `homogeneous_derivative_bound`: homogeneous functions of the coordinates lose one power of `q`
  per derivative.
* `physical_coordinate_derivative_bounds`: the `n`-th derivatives of `q`, `η` and `x / q` in
  physical time are at most `C q ^ (-n)`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 3.1 and Lemma 4.1: the similarity coordinates (3.2) and their derivatives of every
  order.
-/

public section

noncomputable section

open Set Filter Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.PhysicalCoordinateBounds

open SimilarityCoordinates

/-- Points `(t, (x, z))`. -/
abbrev Point := ℝ × (ℝ × ℝ)

/-- The axial weight `D = (1 - a) / 2`. -/
@[expose] noncomputable def D (a : ℝ) : ℝ := (1 - a) / 2

/-- The open half-space `t > 0`. -/
@[expose] noncomputable def positiveTime : Set Point := {p | 0 < p.1}

/-- The similarity coordinate `q`, the positive solution of `q - z ^ 2 q ^ a = t`. -/
@[expose] noncomputable def qCoord (a : ℝ) (p : Point) : ℝ := coordinateQ a (p.1, p.2.2)

/-- The map `(t, (x, z)) ↦ (q, (x, z))`. -/
@[expose] noncomputable def inverseCoordinates (a : ℝ) (p : Point) : Point := (qCoord a p, p.2)

/-- The differential of `inverseCoordinates`, written at the image point `(q, (x, z))`. -/
noncomputable def inverseDifferential (a : ℝ) (y : Point) : Point →L[ℝ] Point :=
  (((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ × ℝ)).comp
    ((scalarSlope a y.2.2 y.1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    (2 * y.2.2 * y.1 ^ a / scalarSlope a y.2.2 y.1) •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) +
    (0 : Point →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- Evaluation of `inverseDifferential`. -/
@[simp] private theorem inverseDifferential_apply (a : ℝ) (y v : Point) :
    inverseDifferential a y v =
      ((v.1 + 2 * y.2.2 * y.1 ^ a * v.2.2) / scalarSlope a y.2.2 y.1, v.2) := by
  apply Prod.ext
  · change (scalarSlope a y.2.2 y.1)⁻¹ * v.1 +
      (2 * y.2.2 * y.1 ^ a / scalarSlope a y.2.2 y.1) * v.2.2 + 0 = _
    ring
  · change (0 : ℝ × ℝ) + v.2 = v.2
    exact zero_add _

/-- The half-space `t > 0` is open. -/
theorem positiveTime_isOpen : IsOpen positiveTime :=
  isOpen_lt continuous_const continuous_fst

/-- `q` is positive for positive time. -/
theorem qCoord_pos {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {p : Point}
    (hp : p ∈ positiveTime) : 0 < qCoord a p :=
  (coordinateQ_spec ha ha1 (p := (p.1, p.2.2)) hp).1

/-- `q` is smooth for positive time. -/
theorem qCoord_contDiffAt {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {p : Point}
    (hp : p ∈ positiveTime) : ContDiffAt ℝ ∞ (qCoord a) p :=
  (coordinateQ_smooth ha ha1 (p := (p.1, p.2.2)) hp).comp p
    (contDiffAt_fst.prodMk contDiffAt_snd.snd)

/-- `inverseCoordinates` is smooth for positive time. -/
private theorem inverseCoordinates_contDiffAt {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {p : Point}
    (hp : p ∈ positiveTime) : ContDiffAt ℝ ∞ (inverseCoordinates a) p :=
  (qCoord_contDiffAt ha ha1 hp).prodMk contDiffAt_snd

/-- The slope `1 - a z ^ 2 q ^ (a - 1)` is positive at the image of a positive-time point. -/
private theorem inverseCoordinates_slope_pos {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {p : Point}
    (hp : p ∈ positiveTime) : 0 < scalarSlope a p.2.2 (qCoord a p) := by
  have hq := coordinateQ_spec ha ha1 (p := (p.1, p.2.2)) hp
  exact scalarSlope_pos ha ha1 hq.1
    (by change 0 < forwardScalar a p.2.2 (coordinateQ a (p.1, p.2.2)); rwa [hq.2])

/-- The derivative of `inverseCoordinates` is `inverseDifferential` at the image point. -/
private theorem inverseCoordinates_hasFDerivAt {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {p : Point}
    (hp : p ∈ positiveTime) :
    HasFDerivAt (inverseCoordinates a) (inverseDifferential a (inverseCoordinates a p)) p := by
  have hq :=
    ((coordinateQ_smooth ha ha1 (p := (p.1, p.2.2)) hp).differentiableAt (by simp)).hasFDerivAt
  have hm : HasFDerivAt (fun p : Point ↦ (p.1, p.2.2))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.comp p hasFDerivAt_snd)
  have hc := (hq.comp p hm).prodMk hasFDerivAt_snd
  have heq : inverseDifferential a (inverseCoordinates a p) =
      ((fderiv ℝ (coordinateQ a) (p.1, p.2.2)).comp
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))).prod
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [inverseDifferential_apply]
    change ((v.1 + 2 * p.2.2 * qCoord a p ^ a * v.2.2) /
      scalarSlope a p.2.2 (qCoord a p), v.2) =
      (fderiv ℝ (coordinateQ a) (p.1, p.2.2) (v.1, v.2.2), v.2)
    rw [coordinateQ_fderiv_apply ha ha1 (p := (p.1, p.2.2)) hp]
    rfl
  rw [heq]
  exact hc

/-- `inverseDifferential` is smooth where `q > 0` and the slope is nonzero. -/
private theorem inverseDifferential_contDiffAt {a : ℝ} {y : Point}
    (hy : 0 < y.1) (hs : scalarSlope a y.2.2 y.1 ≠ 0) :
    ContDiffAt ℝ ∞ (inverseDifferential a) y := by
  have hm : ContDiffAt ℝ ∞ (fun y : Point ↦ scalarSlope a y.2.2 y.1) y :=
    contDiffAt_const.sub (((contDiffAt_snd.snd.pow 2).mul contDiffAt_const).mul
      (contDiffAt_fst.rpow_const_of_ne hy.ne'))
  have hn : ContDiffAt ℝ ∞ (fun y : Point ↦ 2 * y.2.2 * y.1 ^ a) y :=
    (contDiffAt_const.mul contDiffAt_snd.snd).mul
      (contDiffAt_fst.rpow_const_of_ne hy.ne')
  exact (contDiffAt_const.clm_comp (((hm.inv hs).smul contDiffAt_const).add
    ((hn.div hm hs).smul contDiffAt_const))).add contDiffAt_const

/-- Inverse jets, computed by recursively differentiating through
the inverse Jacobian. This definition assumes no derivative estimates. -/
noncomputable def inverseJet (a : ℝ) (g : Point → ℝ) :
    (n : ℕ) → Point → Point[×n]→L[ℝ] ℝ
  | 0, y => (continuousMultilinearCurryFin0 ℝ Point ℝ).symm (g y)
  | n + 1, y =>
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ Point) ℝ).symm
      ((fderiv ℝ (inverseJet a g n) y).comp (inverseDifferential a y))

/-- Every inverse jet is smooth where `q > 0` and the slope is nonzero. -/
theorem inverseJet_contDiffAt {a : ℝ} {g : Point → ℝ} {y : Point}
    (hy : 0 < y.1) (hs : scalarSlope a y.2.2 y.1 ≠ 0)
    (hg : ContDiffAt ℝ ∞ g y) (n : ℕ) :
    ContDiffAt ℝ ∞ (inverseJet a g n) y := by
  induction n with
  | zero =>
    exact hg.continuousLinearMap_comp
      ((continuousMultilinearCurryFin0 ℝ Point ℝ).symm : ℝ →L[ℝ] Point[×0]→L[ℝ] ℝ)
  | succ n ih =>
    exact ((ih.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_comp
      (inverseDifferential_contDiffAt hy hs)).continuousLinearMap_comp
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ Point) ℝ).symm :
          (Point →L[ℝ] Point[×n]→L[ℝ] ℝ) →L[ℝ] Point[×(n + 1)]→L[ℝ] ℝ)

/-- The `n`-th derivative of `g ∘ inverseCoordinates` is the inverse jet at the image point. -/
theorem iteratedFDeriv_comp_inverse {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {g : Point → ℝ} (hg : ContDiffOn ℝ ∞ g positiveTime)
    (n : ℕ) {p : Point} (hp : p ∈ positiveTime) :
    iteratedFDeriv ℝ n (g ∘ inverseCoordinates a) p =
      inverseJet a g n (inverseCoordinates a p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have heq : iteratedFDeriv ℝ n (g ∘ inverseCoordinates a) =ᶠ[𝓝 p]
        (inverseJet a g n ∘ inverseCoordinates a) := by
      filter_upwards [positiveTime_isOpen.mem_nhds hp] with p' hp'
      exact ih hp'
    have hq := qCoord_pos ha ha1 hp
    have hj := inverseJet_contDiffAt hq (inverseCoordinates_slope_pos ha ha1 hp).ne'
      (hg.contDiffAt (positiveTime_isOpen.mem_nhds
        (show inverseCoordinates a p ∈ positiveTime from hq))) n
    change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ Point) ℝ).symm
      (fderiv ℝ (iteratedFDeriv ℝ n (g ∘ inverseCoordinates a)) p) = _
    rw [heq.fderiv_eq]
    rw [fderiv_comp p (hj.differentiableAt (by simp))
      ((inverseCoordinates_contDiffAt ha ha1 hp).differentiableAt (by simp)),
      (inverseCoordinates_hasFDerivAt ha ha1 hp).fderiv]
    rfl

/-- The compact set `q = 1`, `x ∈ [lo, hi]`, `|z| ≤ 1`. -/
noncomputable def normalizedCompact (lo hi : ℝ) : Set Point :=
  ({1} : Set ℝ) ×ˢ (Icc lo hi ×ˢ Icc (-1 : ℝ) 1)

/-- The slope is positive on the normalized compact set. -/
private theorem normalized_slope_pos {a lo hi : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {y : Point} (hy : y ∈ normalizedCompact lo hi) : 0 < scalarSlope a y.2.2 y.1 := by
  have hy1 : y.1 = 1 := hy.1
  have hz : y.2.2 ^ 2 ≤ 1 := by nlinarith [hy.2.2.1, hy.2.2.2]
  have haz := mul_le_mul_of_nonneg_left hz ha.le
  simp only [scalarSlope, hy1, Real.one_rpow, mul_one]
  nlinarith

/-- Each inverse jet is bounded on the normalized compact set. -/
private theorem exists_normalized_jet_bound {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {g : Point → ℝ} (hg : ContDiffOn ℝ ∞ g positiveTime) (lo hi : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ normalizedCompact lo hi, ‖inverseJet a g n y‖ ≤ C := by
  have hc : ContinuousOn (inverseJet a g n) (normalizedCompact lo hi) := by
    intro y hy
    have hq : 0 < y.1 := by rw [show y.1 = 1 from hy.1]; norm_num
    exact (inverseJet_contDiffAt hq (normalized_slope_pos ha ha1 hy).ne'
      (hg.contDiffAt (positiveTime_isOpen.mem_nhds
        (show y ∈ positiveTime from hq))) n).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ :=
    (isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn hc
  exact ⟨max C 0 + 1, by positivity, fun y hy ↦ (hC y hy).trans (by linarith [le_max_left C 0])⟩

/-- The physical dilation: time and squared radius have weight one, while
the axial variable has weight `D = (1-a)/2`. -/
noncomputable def dilation (a r : ℝ) : Point →L[ℝ] Point :=
  (r • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((r • ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (((r ^ D a) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- Evaluation of `dilation`. -/
@[simp] theorem dilation_apply (a r : ℝ) (p : Point) :
    dilation a r p = (r * p.1, (r * p.2.1, r ^ D a * p.2.2)) := by rfl

/-- Dilation by `r` undoes dilation by `r⁻¹`. -/
private theorem dilation_inv_cancel {r : ℝ} (hr : 0 < r) (a : ℝ) (p : Point) :
    dilation a r (dilation a r⁻¹ p) = p := by
  ext <;> simp [dilation_apply, Real.inv_rpow hr.le, hr.ne', (Real.rpow_pos_of_pos hr (D a)).ne']

/-- Positive dilations preserve positive time. -/
private theorem dilation_positive {r : ℝ} (hr : 0 < r) (a : ℝ) {p : Point}
    (hp : p ∈ positiveTime) : dilation a r p ∈ positiveTime := mul_pos hr hp

/-- The forward map `q - z ^ 2 q ^ a` is homogeneous of degree one under the dilation. -/
private theorem forwardScalar_dilation {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (a z : ℝ) :
    forwardScalar a (r ^ D a * z) (r * q) = r * forwardScalar a z q := by
  unfold forwardScalar D
  cas

/-- `inverseCoordinates` commutes with the dilation, since `q` is homogeneous of degree one. -/
private theorem inverseCoordinates_dilation {a r : ℝ} (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r)
    {p : Point} (hp : p ∈ positiveTime) :
    inverseCoordinates a (dilation a r p) = dilation a r (inverseCoordinates a p) := by
  refine Prod.ext (eq_coordinateQ ha ha1 (p := (r * p.1, r ^ D a * p.2.2))
    (mul_pos hr hp) (mul_pos hr (qCoord_pos ha ha1 hp)) ?_).symm rfl
  rw [forwardScalar_dilation hr (qCoord_pos ha ha1 hp)]
  exact congrArg (r * ·) (coordinateQ_spec ha ha1 (p := (p.1, p.2.2)) hp).2

/-- The normalized axial coordinate `η = z / q ^ D`. -/
@[expose] noncomputable def etaCoord (a : ℝ) (p : Point) : ℝ := p.2.2 / qCoord a p ^ D a

/-- The normalized radial coordinate `x / q`. -/
noncomputable def xCoord (a : ℝ) (p : Point) : ℝ := p.2.1 / qCoord a p

/-- After dilating by `q⁻¹`, the inverse coordinates are `(1, (x / q, η))`, which lies in
`normalizedCompact lo hi` when `x / q ∈ [lo, hi]`. -/
private theorem normalized_mem {a lo hi : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {p : Point} (hp : p ∈ positiveTime) (hx : xCoord a p ∈ Icc lo hi) :
    inverseCoordinates a (dilation a (qCoord a p)⁻¹ p) ∈ normalizedCompact lo hi := by
  have hq := qCoord_pos ha ha1 hp
  have hn : inverseCoordinates a (dilation a (qCoord a p)⁻¹ p) =
      (1, (xCoord a p, etaCoord a p)) := by
    rw [inverseCoordinates_dilation ha ha1 (inv_pos.mpr hq) hp]
    simp only [dilation_apply, inverseCoordinates, xCoord, etaCoord, Real.inv_rpow hq.le]
    ext <;> simp [hq.ne', div_eq_mul_inv, mul_comm]
  rw [hn]
  refine ⟨rfl, hx, ?_⟩
  have he := coordinateEta_abs_lt_one ha ha1 (p := (p.1, p.2.2)) hp
  exact ⟨(abs_lt.mp he).1.le, (abs_lt.mp he).2.le⟩

/-- Iterated derivative of `F ∘ L` for a linear `L` and `F` smooth on an open set. -/
private theorem iteratedFDeriv_comp_linear_open {F : Point → ℝ} {s : Set Point}
    (hs : IsOpen s) (hF : ContDiffOn ℝ ∞ F s) (L : Point →L[ℝ] Point)
    (n : ℕ) {p : Point} (hp : L p ∈ s) :
    iteratedFDeriv ℝ n (F ∘ L) p =
      (iteratedFDeriv ℝ n F (L p)).compContinuousLinearMap (fun _ ↦ L) := by
  have hs' := hs.preimage L.continuous
  have hd := L.iteratedFDerivWithin_comp_right hF hs.uniqueDiffOn hs'.uniqueDiffOn hp
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  rwa [iteratedFDerivWithin_of_isOpen n hs' hp, iteratedFDerivWithin_of_isOpen n hs hp] at hd

/-- The dilation by `r ≥ 0` has norm at most `max r (r ^ D)`. -/
private theorem norm_dilation_le {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    ‖dilation a r‖ ≤ max r (r ^ D a) := by
  have hB : 0 ≤ max r (r ^ D a) := hr.trans (le_max_left _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  have h1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h2 : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have h3 : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  simp only [dilation_apply, Prod.norm_def, norm_mul, Real.norm_of_nonneg hr,
    Real.norm_of_nonneg (Real.rpow_nonneg hr _)]
  exact max_le
    (mul_le_mul (le_max_left _ _) h1 (norm_nonneg _) hB)
    (max_le (mul_le_mul (le_max_left _ _) h2 (norm_nonneg _) hB)
      (mul_le_mul (le_max_right _ _) h3 (norm_nonneg _) hB))

/-- The constant `max 1 (qbig ^ (1 - D))` used in the inverse-dilation bound. -/
noncomputable def scaleFactor (a qbig : ℝ) : ℝ := max 1 (qbig ^ (1 - D a))

/-- For `0 < q ≤ qbig`, the dilation by `q⁻¹` has norm at most `scaleFactor a qbig / q`. -/
private theorem norm_inverse_dilation_le {a q qbig : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hqb : q ≤ qbig) : ‖dilation a q⁻¹‖ ≤ scaleFactor a qbig / q := by
  have he : 0 ≤ 1 - D a := by dsimp [D]; linarith
  have hpow : q ^ (1 - D a) ≤ scaleFactor a qbig :=
    (Real.rpow_le_rpow hq.le hqb he).trans (le_max_right _ _)
  have hfirst : q⁻¹ ≤ scaleFactor a qbig / q := by
    rw [div_eq_mul_inv]
    change q⁻¹ ≤ max 1 (qbig ^ (1 - D a)) * q⁻¹
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (le_max_left (1 : ℝ) (qbig ^ (1 - D a))) (inv_nonneg.mpr hq.le)
  have hlast : q⁻¹ ^ D a ≤ scaleFactor a qbig / q := by
    rw [Real.inv_rpow hq.le, ← Real.rpow_neg hq.le]
    rw [show -D a = (1 - D a) - 1 by ring, Real.rpow_sub_one hq.ne']
    exact div_le_div_of_nonneg_right hpow hq.le
  exact (norm_dilation_le (inv_nonneg.mpr hq.le) a).trans (max_le hfirst hlast)

/-- Pulling a smooth function back by `inverseCoordinates` keeps it smooth for positive time. -/
theorem pullback_contDiffOn {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {g : Point → ℝ} (hg : ContDiffOn ℝ ∞ g positiveTime) :
    ContDiffOn ℝ ∞ (g ∘ inverseCoordinates a) positiveTime := by
  intro p hp
  exact ((hg.contDiffAt (positiveTime_isOpen.mem_nhds
    (show inverseCoordinates a p ∈ positiveTime from qCoord_pos ha ha1 hp))).comp p
      (inverseCoordinates_contDiffAt ha ha1 hp)).contDiffWithinAt

/-- A homogeneous smooth function of the inverse coordinates has loss at
most `n`, independent of its degree. No derivative bound is an input. -/
theorem homogeneous_derivative_bound {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {g : Point → ℝ} (hg : ContDiffOn ℝ ∞ g positiveTime)
    (hhom : ∀ r > 0, ∀ y ∈ positiveTime, g (dilation a r y) = r ^ b * g y)
    (lo hi qbig : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ positiveTime, qCoord a p ≤ qbig → xCoord a p ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ n (g ∘ inverseCoordinates a) p‖ ≤ C * qCoord a p ^ (b - n) := by
  let F := g ∘ inverseCoordinates a
  have hF := pullback_contDiffOn ha ha1 hg
  have hhomF : ∀ r > 0, ∀ y ∈ positiveTime, F (dilation a r y) = r ^ b * F y := by
    intro r hr y hy
    dsimp only [F, comp_apply]
    rw [inverseCoordinates_dilation ha ha1 hr hy]
    exact hhom r hr _ (qCoord_pos ha ha1 hy)
  obtain ⟨K, hK, hbound⟩ := exists_normalized_jet_bound ha ha1 hg lo hi n
  refine ⟨K * scaleFactor a qbig ^ n, mul_pos hK
    (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _), ?_⟩
  intro p hp hqb hx
  let q := qCoord a p
  let L := dilation a q⁻¹
  have hq : 0 < q := qCoord_pos ha ha1 hp
  have hLp : L p ∈ positiveTime := dilation_positive (inv_pos.mpr hq) a hp
  have heq : F =ᶠ[𝓝 p] q ^ b • (F ∘ L) := by
    filter_upwards [positiveTime_isOpen.mem_nhds hp] with y hy
    change F y = q ^ b * F (L y)
    have he := hhomF q hq (L y) (dilation_positive (inv_pos.mpr hq) a hy)
    rwa [dilation_inv_cancel hq] at he
  have hcomp : ContDiffAt ℝ (n : WithTop ℕ∞) (F ∘ L) p :=
    ((hF.contDiffAt (positiveTime_isOpen.mem_nhds hLp)).comp p L.contDiff.contDiffAt).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  have hjet : ‖iteratedFDeriv ℝ n F (L p)‖ ≤ K := by
    rw [iteratedFDeriv_comp_inverse ha ha1 hg n hLp]
    exact hbound _ (normalized_mem ha ha1 hp hx)
  have hLn : ‖L‖ ^ n ≤ (scaleFactor a qbig / q) ^ n :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_inverse_dilation_le ha hq hqb) n
  rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds,
    iteratedFDeriv_const_smul_apply hcomp,
    norm_smul (q ^ b : ℝ) (iteratedFDeriv ℝ n (F ∘ L) p),
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hq b).le,
    iteratedFDeriv_comp_linear_open positiveTime_isOpen hF L n hLp]
  calc
    _ ≤ q ^ b * (‖iteratedFDeriv ℝ n F (L p)‖ * ∏ _ : Fin n, ‖L‖) :=
      mul_le_mul_of_nonneg_left
        (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
        (Real.rpow_pos_of_pos hq b).le
    _ = q ^ b * (‖iteratedFDeriv ℝ n F (L p)‖ * ‖L‖ ^ n) := by simp
    _ ≤ q ^ b * (K * (scaleFactor a qbig / q) ^ n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hjet hLn (by positivity) hK.le)
        (Real.rpow_pos_of_pos hq b).le
    _ = K * scaleFactor a qbig ^ n * q ^ (b - n) := by
      rw [Real.rpow_sub hq, Real.rpow_natCast, div_pow]
      ring

/-- The power `q ^ b` as a function of `(q, (x, z))`. -/
noncomputable def powerLift (b : ℝ) (y : Point) : ℝ := y.1 ^ b

/-- The axial coordinate `z / q ^ D` as a function of `(q, (x, z))`. -/
noncomputable def etaLift (a : ℝ) (y : Point) : ℝ := y.2.2 / y.1 ^ D a

/-- The radial coordinate `x / q` as a function of `(q, (x, z))`. -/
noncomputable def xLift (y : Point) : ℝ := y.2.1 / y.1

/-- `powerLift b` is smooth for `q > 0`. -/
theorem powerLift_contDiffOn (b : ℝ) : ContDiffOn ℝ ∞ (powerLift b) positiveTime := by
  intro y hy
  exact (contDiffAt_fst.rpow_const_of_ne (ne_of_gt hy)).contDiffWithinAt

/-- `etaLift` is smooth for `q > 0`. -/
theorem etaLift_contDiffOn (a : ℝ) : ContDiffOn ℝ ∞ (etaLift a) positiveTime := by
  intro y hy
  exact (contDiffAt_snd.snd.div (contDiffAt_fst.rpow_const_of_ne (ne_of_gt hy))
    (Real.rpow_pos_of_pos hy (D a)).ne').contDiffWithinAt

/-- `xLift` is smooth for `q > 0`. -/
theorem xLift_contDiffOn : ContDiffOn ℝ ∞ xLift positiveTime := by
  intro y hy
  exact (contDiffAt_snd.fst.div contDiffAt_fst (ne_of_gt hy)).contDiffWithinAt

/-- `powerLift b` is homogeneous of degree `b`. -/
theorem powerLift_homogeneous (a b : ℝ) {r : ℝ} (hr : 0 < r)
    {y : Point} (hy : y ∈ positiveTime) :
    powerLift b (dilation a r y) = r ^ b * powerLift b y :=
  Real.mul_rpow hr.le (show 0 ≤ y.1 from le_of_lt hy)

/-- `etaLift` is homogeneous of degree zero. -/
theorem etaLift_homogeneous (a : ℝ) {r : ℝ} (hr : 0 < r)
    {y : Point} (hy : y ∈ positiveTime) :
    etaLift a (dilation a r y) = r ^ (0 : ℝ) * etaLift a y := by
  simp only [etaLift, dilation_apply]
  rw [Real.mul_rpow hr.le (show 0 ≤ y.1 from le_of_lt hy), Real.rpow_zero, one_mul]
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hr (D a)).ne'

/-- `xLift` is homogeneous of degree zero. -/
theorem xLift_homogeneous (a : ℝ) {r : ℝ} (hr : 0 < r)
    {y : Point} :
    xLift (dilation a r y) = r ^ (0 : ℝ) * xLift y := by cas

/-- The isometry `(t, y) ↦ (-t, y)`. -/
noncomputable def timeReflection : Point ≃ₗᵢ[ℝ] Point where
  toLinearEquiv := LinearEquiv.prodCongr (LinearEquiv.neg ℝ) (LinearEquiv.refl ℝ (ℝ × ℝ))
  norm_map' := by norm_num

/-- The time reversal `(t, y) ↦ (1 - t, y)`. -/
noncomputable def timeShift (p : Point) : Point := (1 - p.1, p.2)

/-- `timeShift` is a translate of `timeReflection`. -/
private theorem timeShift_eq (p : Point) :
    timeShift p = ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + timeReflection p := by
  apply Prod.ext
  · change 1 - p.1 = 1 + -p.1
    ring
  · change p.2 = (0 : ℝ × ℝ) + p.2
    simp

/-- Composing with `timeShift` does not change jet norms. -/
theorem norm_iteratedFDeriv_timeShift (F : Point → ℝ) (n : ℕ) (p : Point) :
    ‖iteratedFDeriv ℝ n (F ∘ timeShift) p‖ = ‖iteratedFDeriv ℝ n F (timeShift p)‖ := by
  have heq : (F ∘ timeShift) =
      (fun y ↦ F (((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + y)) ∘ timeReflection := by
    funext y
    exact congrArg F (timeShift_eq y)
  rw [heq, timeReflection.norm_iteratedFDeriv_comp_right,
    iteratedFDeriv_comp_add_left, ← timeShift_eq]

/-- Physical coordinates use `(t,s,z)`. The exponent parameter here is
`a = 2h`, so these definitions agree with the coordinates used by NaturalCore. -/
noncomputable def physicalQ (a : ℝ) : Point → ℝ := qCoord a ∘ timeShift

/-- The coordinate `η` in physical time, before the blow-up time `1`. -/
noncomputable def physicalEta (a : ℝ) : Point → ℝ := etaCoord a ∘ timeShift

/-- The coordinate `x / q` in physical time. -/
noncomputable def physicalX (a : ℝ) : Point → ℝ := xCoord a ∘ timeShift

/-- The physical `q` is positive before time `1`. -/
theorem physicalQ_pos {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {p : Point} (hp : p.1 < 1) :
    0 < physicalQ a p := qCoord_pos ha ha1 (sub_pos.mpr hp)

/-- The physical `η` has absolute value below one. -/
theorem physicalEta_abs_lt_one {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {p : Point} (hp : p.1 < 1) : |physicalEta a p| < 1 :=
  coordinateEta_abs_lt_one ha ha1 (p := (1 - p.1, p.2.2)) (sub_pos.mpr hp)

/-- The physical `q` is smooth before time `1`. -/
theorem physicalQ_contDiffAt {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {p : Point} (hp : p.1 < 1) : ContDiffAt ℝ ∞ (physicalQ a) p :=
  (qCoord_contDiffAt ha ha1 (p := timeShift p) (sub_pos.mpr hp)).comp p
    ((contDiffAt_const.sub contDiffAt_fst).prodMk contDiffAt_snd)

/-- The physical `η` is smooth before time `1`. -/
theorem physicalEta_contDiffAt {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {p : Point} (hp : p.1 < 1) : ContDiffAt ℝ ∞ (physicalEta a) p :=
  contDiffAt_snd.snd.div ((physicalQ_contDiffAt ha ha1 hp).rpow_const_of_ne
    (physicalQ_pos ha ha1 hp).ne') (Real.rpow_pos_of_pos (physicalQ_pos ha ha1 hp) (D a)).ne'

/-- The physical `x / q` is smooth before time `1`. -/
theorem physicalX_contDiffAt {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {p : Point} (hp : p.1 < 1) : ContDiffAt ℝ ∞ (physicalX a) p :=
  contDiffAt_snd.fst.div (physicalQ_contDiffAt ha ha1 hp) (physicalQ_pos ha ha1 hp).ne'

/-- In physical time, a smooth function of the inverse coordinates that is homogeneous of
degree `b` has `n`-th derivative at most `C q ^ (b - n)`. -/
private theorem physical_homogeneous_bound {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {g : Point → ℝ} (hg : ContDiffOn ℝ ∞ g positiveTime)
    (hhom : ∀ r > 0, ∀ y ∈ positiveTime, g (dilation a r y) = r ^ b * g y)
    (lo hi qbig : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Point, p.1 < 1 →
      physicalQ a p ≤ qbig → physicalX a p ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ n ((g ∘ inverseCoordinates a) ∘ timeShift) p‖ ≤
        C * physicalQ a p ^ (b - n) := by
  obtain ⟨C, hC, hbound⟩ := homogeneous_derivative_bound ha ha1 hg hhom lo hi qbig n
  refine ⟨C, hC, fun p hp hq hx ↦ ?_⟩
  rw [norm_iteratedFDeriv_timeShift]
  exact hbound (timeShift p) (sub_pos.mpr hp) hq hx

/-- The `n`-th derivative of `q ^ b` in physical time is at most `C q ^ (b - n)`. -/
theorem physical_power_derivative_bound {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (b lo hi qbig : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Point, p.1 < 1 →
      physicalQ a p ≤ qbig → physicalX a p ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ n (fun y ↦ physicalQ a y ^ b) p‖ ≤
        C * physicalQ a p ^ (b - n) :=
  physical_homogeneous_bound ha ha1 (powerLift_contDiffOn b)
    (fun _r hr _y hy ↦ powerLift_homogeneous a b hr hy) lo hi qbig n

/-- The `n`-th derivative of the physical `q` is at most `C q ^ (1 - n)`. -/
theorem physical_q_derivative_bound {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (lo hi qbig : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Point, p.1 < 1 →
      physicalQ a p ≤ qbig → physicalX a p ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ n (physicalQ a) p‖ ≤ C * physicalQ a p ^ (1 - (n : ℝ)) := by
  simpa only [Real.rpow_one] using physical_power_derivative_bound ha ha1 1 lo hi qbig n

/-- One common constant controls all three coordinate functions, with the
same explicit loss `n`. The constant depends only on the fixed geometry
and the derivative order. -/
theorem physical_coordinate_derivative_bounds {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (lo hi qbig : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Point, p.1 < 1 →
      physicalQ a p ≤ qbig → physicalX a p ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ n (physicalQ a) p‖ ≤ C * physicalQ a p ^ (-(n : ℝ)) ∧
      ‖iteratedFDeriv ℝ n (physicalEta a) p‖ ≤ C * physicalQ a p ^ (-(n : ℝ)) ∧
      ‖iteratedFDeriv ℝ n (physicalX a) p‖ ≤ C * physicalQ a p ^ (-(n : ℝ)) := by
  obtain ⟨Cq, hCq, hq⟩ := physical_q_derivative_bound ha ha1 lo hi qbig n
  obtain ⟨Ce, _, he⟩ := physical_homogeneous_bound ha ha1 (etaLift_contDiffOn a)
    (fun _r hr _y hy ↦ etaLift_homogeneous a hr hy) lo hi qbig n
  obtain ⟨Cx, _, hx⟩ := physical_homogeneous_bound ha ha1 xLift_contDiffOn
    (fun _r hr _y hy ↦ xLift_homogeneous a hr) lo hi qbig n
  simp only [zero_sub] at he hx
  let B := max qbig 1
  let C := max (Cq * B) (max Ce Cx)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hqC : Cq * B ≤ C := le_max_left _ _
  have heC : Ce ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hxC : Cx ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, (mul_pos hCq hB).trans_le hqC, ?_⟩
  intro p hp hqb hxp
  have hpq := physicalQ_pos ha ha1 hp
  have hw : 0 ≤ physicalQ a p ^ (-(n : ℝ)) := (Real.rpow_pos_of_pos hpq _).le
  refine ⟨?_, (he p hp hqb hxp).trans (mul_le_mul_of_nonneg_right heC hw),
    (hx p hp hqb hxp).trans (mul_le_mul_of_nonneg_right hxC hw)⟩
  calc
    _ ≤ Cq * physicalQ a p ^ (1 - (n : ℝ)) := hq p hp hqb hxp
    _ = (Cq * physicalQ a p) * physicalQ a p ^ (-(n : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hpq, Real.rpow_one]
      ring
    _ ≤ (Cq * B) * physicalQ a p ^ (-(n : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hqb.trans (le_max_left _ _)) hCq.le) hw
    _ ≤ C * physicalQ a p ^ (-(n : ℝ)) := mul_le_mul_of_nonneg_right hqC hw

end NavierStokes.PhysicalCoordinateBounds
