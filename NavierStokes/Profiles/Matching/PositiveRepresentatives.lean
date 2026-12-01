/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

public import NavierStokes.Waves.Primary.Assembly.Representatives

/-!
# Positive-time representatives and the stable inverse branch

The labels of (6.8) carry representatives `x_{0,a}^ℓ ∈ B_{ℓ,a} ∩ A_ℓ` in the slow chart `(R, Z, T)`.
Here each representative is taken at positive time, where the physical fields are defined. To get
compact bounds uniform as `τ → 0`, the similarity scale is instead recovered from the relation
`q - z² q^{2h} = τ` of (3.2) on its stable branch `∂q > 0`, which stays regular across the face
`τ = 0`; `stableInverse_smoothAt` gives smoothness there and `stableInverse_eq_inverseMap`
identifies it with the totalized inverse at positive time. The main result is
`exists_positive_reference_charts`, and `representative_target_margin` transfers cone margins from
the extended reference data.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.2: the labels and representatives of (6.8), with the scale `q` recovered from (3.2).
-/

public section

open NavierStokes.PhaseCalculus (Slow)

noncomputable section

namespace NavierStokes.PositiveRepresentatives

open Set Filter Function
open scoped Topology ContDiff InnerProductSpace
open SimilarityCoordinates

/-- The open half-space `T > 0` of the slow chart. -/
noncomputable def positiveTime : Set Slow := {p | 0 < p.2.2}
/-- The part of a set with `T > 0`. -/
noncomputable def positivePart (K : Set Slow) : Set Slow := K ∩ positiveTime
/-- Labels whose cell meets the positive-time part of `K`, the index set `I_ℓ` of (6.8). -/
@[expose] noncomputable def ActiveLabel (K : Set Slow) :=
  PrimaryRepresentatives.ActiveLabel (positivePart K)
/-- The representative `x_{0,a}^ℓ` of (6.8), chosen in the positive-time part of the cell. -/
noncomputable def representative (K : Set Slow) (L : ActiveLabel K) : Slow :=
  PrimaryRepresentatives.representative (positivePart K) L

/-- The positive-time half-space is open. -/
theorem positiveTime_open : IsOpen positiveTime :=
  isOpen_lt continuous_const continuous_snd.snd

/-- The positive-time half-space is convex. -/
private theorem positiveTime_convex : Convex ℝ positiveTime :=
  convex_halfSpace_gt ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).isLinear 0

/-- The representative lies in `K`. -/
theorem representative_mem (K : Set Slow) (L : ActiveLabel K) : representative K L ∈ K :=
  (PrimaryRepresentatives.representative_mem (positivePart K) L).1

/-- The representative has positive time. -/
theorem representative_time_pos (K : Set Slow) (L : ActiveLabel K) :
    0 < (representative K L).2.2 :=
  (PrimaryRepresentatives.representative_mem (positivePart K) L).2

/-- The representative lies in the support of its cell mask. -/
theorem representative_mem_tsupport (K : Set Slow) (L : ActiveLabel K) :
    representative K L ∈ tsupport (PrimaryRepresentatives.nativeMask L.val.1 L.val.2) :=
  PrimaryRepresentatives.representative_mem_tsupport (positivePart K) L

/-- Every point of the enlarged two-mesh box is within `3 S*⁻³` of the representative. -/
theorem representative_enlarged_distance (K : Set Slow) (L : ActiveLabel K)
    {p : Slow} (hp : p ∈ PrimaryRepresentatives.gridBox L.val.1 L.val.2 2) :
    ‖p - representative K L‖ ≤ 3 / ChartScales.S L.val.1 ^ 3 :=
  PrimaryRepresentatives.representative_enlarged_distance (positivePart K) L hp

/-- A physical point at positive time where the mask of label `L` is nonzero makes `L` an active
label of the reference compact set. -/
theorem physicalMask_has_positive_representative {h a b : ℝ}
    (L : PartitionedCovariance.UnsignedLabel) (hL : 1 ≤ L.1)
    {q : ℝ} {x : SlotColoring.Position} (hq : 0 < q) (hR : 0 ≤ x 0) (hT : 0 < x 2)
    (he : forwardScalar (2 * h) (x 1) q = x 2)
    (hX : x 0 ^ 2 / (2 * q) ∈ Icc a b)
    (hm : PartitionedCovariance.mask (CoordinateAlgebra.D h) L q x ≠ 0) :
    ∃ A : ActiveLabel (PrimaryRepresentatives.referenceCompact h a b), A.val = L := by
  refine PrimaryRepresentatives.physicalMask_active _ _ L hL
    ⟨PrimaryRepresentatives.physicalMask_normalized_mem L hq hR hT.le he hX hm, ?_⟩ hm
  rw [PrimaryRepresentatives.normalizedSlow_coordinates]
  exact div_pos hT (ChartScales.Q_pos _)

/-! ## A smooth inverse on the stable branch, including its zero-time face -/

/-- The stable branch `q > 0`, `∂q (q - z² q^a) > 0` of the similarity relation. -/
noncomputable def stableSource (a : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < scalarSlope a p.2 p.1}

/-- The image of the stable branch under `(q, z) ↦ (q - z² q^a, z)`. -/
noncomputable def stableTarget (a : ℝ) : Set (ℝ × ℝ) := forwardMap a '' stableSource a

/-- The stable branch is open. -/
private theorem stableSource_open (a : ℝ) : IsOpen (stableSource a) :=
  ContinuousOn.isOpen_inter_preimage (f := fun x : ℝ × ℝ ↦ scalarSlope a x.2 x.1) (t := Ioi 0)
    (s := {p | 0 < p.1})
    (fun p (hp : 0 < p.1) ↦ (continuousAt_const.sub (((continuousAt_snd.pow 2).mul
      continuousAt_const).mul (continuousAt_fst.rpow_const (Or.inl hp.ne')))).continuousWithinAt)
    (isOpen_lt continuous_const continuous_fst) isOpen_Ioi

/-- Where `q - z² q^a ≥ 0` and `0 ≤ a`, the slope is at least `1 - a`. -/
private theorem scalarSlope_lower_of_nonnegative {a q z : ℝ} (ha : 0 ≤ a) (hq : 0 < q)
    (hf : 0 ≤ forwardScalar a z q) : 1 - a ≤ scalarSlope a z q := by
  have hs : z ^ 2 * q ^ a / q ≤ 1 := (div_le_one hq).mpr (by
    dsimp only [forwardScalar] at hf
    linarith)
  have hm := mul_le_mul_of_nonneg_left hs ha
  rw [scalarSlope, Real.rpow_sub_one hq.ne']
  calc
    1 - a ≤ 1 - a * (z ^ 2 * q ^ a / q) := by linarith
    _ = _ := by ring

/-- For `0 ≤ a ≤ 1` the slope is nondecreasing in `q`. -/
private theorem scalarSlope_mono {a z q r : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : 0 < q) (hqr : q ≤ r) : scalarSlope a z q ≤ scalarSlope a z r := by
  have hp := Real.rpow_le_rpow_of_nonpos hq hqr (sub_nonpos.mpr ha1)
  have hm := mul_le_mul_of_nonneg_left hp (mul_nonneg (sq_nonneg z) ha)
  dsimp only [scalarSlope]
  linarith

/-- `∂q (q - z² q^a) = 1 - a z² q^{a-1}`. -/
private theorem forwardScalar_hasDerivAt {a z q : ℝ} (hq : q ≠ 0) :
    HasDerivAt (forwardScalar a z) (scalarSlope a z q) q := by
  have hd := (hasDerivAt_id q).sub
    (((hasDerivAt_id q).rpow_const (p := a) (Or.inl hq)).const_mul (z ^ 2))
  convert! hd using 1
  simp [scalarSlope, mul_assoc]

/-- From a point of positive slope, `q - z² q^a` is strictly increasing to the right. -/
private theorem forwardScalar_lt_on_stable {a z q r : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : 0 < q) (hm : 0 < scalarSlope a z q) (hqr : q < r) :
    forwardScalar a z q < forwardScalar a z r := by
  have hd (s : ℝ) (hs : s ∈ Icc q r) := forwardScalar_hasDerivAt (a := a) (z := z)
    (hq.trans_le hs.1).ne'
  have hmono : StrictMonoOn (forwardScalar a z) (Icc q r) :=
    strictMonoOn_of_deriv_pos (convex_Icc q r)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt) (fun s hs ↦ by
        rw [(hd s (interior_subset hs)).deriv]
        exact hm.trans_le (scalarSlope_mono ha ha1 hq (interior_subset hs).1))
  exact hmono ⟨le_rfl, hqr.le⟩ ⟨hqr.le, le_rfl⟩ hqr

/-- The forward map is injective on the stable branch. -/
private theorem forwardMap_injOn_stable {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    InjOn (forwardMap a) (stableSource a) := by
  rintro ⟨q, z⟩ hq ⟨r, w⟩ hr he
  have hz : z = w := congrArg Prod.snd he
  subst w
  have hf : forwardScalar a z q = forwardScalar a z r := congrArg Prod.fst he
  refine Prod.ext (le_antisymm ?_ ?_) rfl <;> refine le_of_not_gt fun hlt ↦ ?_
  · exact (forwardScalar_lt_on_stable ha ha1 hr.1 hr.2 hlt).ne hf.symm
  · exact (forwardScalar_lt_on_stable ha ha1 hq.1 hq.2 hlt).ne hf

/-- The inverse of the forward map on its stable target, defined by choice and totalized off the
target. -/
noncomputable def stableInverse (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if hp : p ∈ stableTarget a then Classical.choose hp else (1, p.2)

/-- On the stable target the inverse lands in the stable branch and is a right inverse. -/
theorem stableInverse_spec {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ stableTarget a) :
    stableInverse a p ∈ stableSource a ∧ forwardMap a (stableInverse a p) = p := by
  simp only [stableInverse, dite_eq_left hp]
  exact Classical.choose_spec hp

/-- The inverse is a left inverse on the stable branch. -/
theorem stableInverse_forwardMap {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ stableSource a) : stableInverse a (forwardMap a p) = p := by
  have hs := stableInverse_spec (show forwardMap a p ∈ stableTarget a from ⟨p, hp, rfl⟩)
  exact forwardMap_injOn_stable ha ha1 hs.1 hp hs.2

/-- The stable target is open, by the inverse function theorem. -/
theorem stableTarget_open (a : ℝ) : IsOpen (stableTarget a) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p, hp, rfl⟩
  have hsm := forwardMap_smooth (a := a) hp.1.ne'
  have hder := forwardMap_hasFDerivAt (a := a) hp.1.ne' hp.2.ne'
  have hs := hsm.hasStrictFDerivAt hder (by simp)
  rw [← hs.map_nhds_eq_of_equiv]
  change forwardMap a ⁻¹' stableTarget a ∈ 𝓝 p
  filter_upwards [(stableSource_open a).mem_nhds hp] with x hx
  exact ⟨x, hx, rfl⟩

/-- The stable inverse is smooth on the stable target, including its face `τ = 0`. -/
theorem stableInverse_smoothAt {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ stableTarget a) : ContDiffAt ℝ ∞ (stableInverse a) p := by
  rcases hp with ⟨q, hq, rfl⟩
  have hsm := forwardMap_smooth (a := a) hq.1.ne'
  have hder := forwardMap_hasFDerivAt (a := a) hq.1.ne' hq.2.ne'
  have hs := hsm.hasStrictFDerivAt hder (by simp)
  have hinv : ∀ᶠ x in 𝓝 q, stableInverse a (forwardMap a x) = x := by
    filter_upwards [(stableSource_open a).mem_nhds hq] with x hx
    exact stableInverse_forwardMap ha ha1 hx
  have heq := hs.localInverse_unique hinv
  exact (hsm.to_localInverse hder (by simp)).congr_of_eventuallyEq heq

/-- For `0 < a < 1`, every point with `τ > 0` lies in the stable target. -/
theorem positiveTime_mem_stableTarget {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {p : ℝ × ℝ} (hp : 0 < p.1) : p ∈ stableTarget a := by
  have hq := coordinateQ_spec ha ha1 hp
  refine ⟨(coordinateQ a p, p.2), ⟨hq.1, ?_⟩, Prod.ext hq.2 rfl⟩
  exact scalarSlope_pos ha ha1 hq.1 (by rwa [hq.2])

/-- At positive time the stable inverse is the totalized inverse `inverseMap`. -/
theorem stableInverse_eq_inverseMap {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {p : ℝ × ℝ} (hp : 0 < p.1) : stableInverse a p = inverseMap a p := by
  have hs := stableInverse_spec (positiveTime_mem_stableTarget ha ha1 hp)
  have hz : (stableInverse a p).2 = p.2 := by
    simpa only [forwardMap] using congrArg (fun x : ℝ × ℝ ↦ x.2) hs.2
  apply Prod.ext
  · change _ = coordinateQ a p
    apply eq_coordinateQ ha ha1 hp hs.1.1
    have hq := congrArg Prod.fst hs.2
    simpa only [forwardMap, hz] using hq
  · exact hz

/-! ## The closed reference set lies inside the regular stable target -/

/-- The forward map `(R, Z, q) ↦ (R, Z, q - Z² q^{2h})` on slow coordinates. -/
noncomputable def forwardSlow (h : ℝ) (p : Slow) : Slow :=
  (p.1, (p.2.1, forwardScalar (2 * h) p.2.1 p.2.2))

/-- The compact source set `√a ≤ R ≤ 2√b`, `|Z| ≤ 2`, `1/2 ≤ q ≤ 2`, `q - Z² q^{2h} ≥ 0`,
`R²/(2q) ∈ [a, b]`, whose forward image is the closed active band `A_ℓ` of (6.8). -/
private noncomputable def liftedReference (h a b : ℝ) : Set Slow :=
  Icc (Real.sqrt a) (2 * Real.sqrt b) ×ˢ (Icc (-2 : ℝ) 2 ×ˢ Icc (1 / 2 : ℝ) 2) ∩
    {p | 0 ≤ (forwardSlow h p).2.2 ∧ a * (2 * p.2.2) ≤ p.1 ^ 2 ∧ p.1 ^ 2 ≤ b * (2 * p.2.2)}

/-- The active reference set is the forward image of the compact lifted reference, so it is closed
and equals the reference compact set. -/
private theorem referenceCompact_eq_activeReference {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) :
    PrimaryRepresentatives.referenceCompact h a b =
        PrimaryRepresentatives.activeReference h a b := by
  have hc : Continuous (forwardSlow h) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.sub
      ((continuous_snd.fst.pow 2).mul
        ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 * h)).comp continuous_snd.snd))))
  have hK : IsCompact (liftedReference h a b) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      ((isClosed_le continuous_const hc.snd.snd).inter
        ((isClosed_le (continuous_const.mul (continuous_const.mul continuous_snd.snd))
          (continuous_fst.pow 2)).inter
          (isClosed_le (continuous_fst.pow 2)
            (continuous_const.mul (continuous_const.mul continuous_snd.snd)))))
  have he : PrimaryRepresentatives.activeReference h a b =
      forwardSlow h '' liftedReference h a b := by
    refine Subset.antisymm (fun p hp ↦ ?_) ?_
    · have hb := PrimaryRepresentatives.activeReference_subset_box hh hh1 ha hab hp
      rcases hp with ⟨_, hT, rho, hrho, he, hX⟩
      have hrhopos : 0 < rho := lt_of_lt_of_le (by norm_num) hrho.1
      refine ⟨(p.1, (p.2.1, rho)), ⟨⟨hb.1, hb.2.1, hrho⟩, ?_, ?_, ?_⟩,
          Prod.ext rfl (Prod.ext rfl he)⟩
      · simpa only [forwardSlow, he] using hT
      · exact (le_div_iff₀ (by positivity : 0 < 2 * rho)).mp hX.1
      · exact (div_le_iff₀ (by positivity : 0 < 2 * rho)).mp hX.2
    · rintro _ ⟨p, hp, rfl⟩
      have hrho : 0 < p.2.2 := lt_of_lt_of_le (by norm_num) hp.1.2.2.1
      exact ⟨(Real.sqrt_nonneg a).trans hp.1.1.1, hp.2.1, p.2.2, hp.1.2.2, rfl,
        (le_div_iff₀ (by positivity : 0 < 2 * p.2.2)).mpr hp.2.2.1,
        (div_le_iff₀ (by positivity : 0 < 2 * p.2.2)).mpr hp.2.2.2⟩
  rw [PrimaryRepresentatives.referenceCompact, he]
  exact (hK.image hc).isClosed.closure_eq

/-- Slow points with `R > 0` in the stable target, where `q` is a smooth function of `(Z, T)`. -/
noncomputable def stableDomain (h : ℝ) : Set Slow :=
  {p | 0 < p.1 ∧ (p.2.2, p.2.1) ∈ stableTarget (2 * h)}

/-- The similarity scale `q` on the stable domain, solving `q - Z² q^{2h} = T`. -/
noncomputable def stableQ (h : ℝ) (p : Slow) : ℝ :=
  (stableInverse (2 * h) (p.2.2, p.2.1)).1

/-- The similarity parameter `η = Z/q^D`. -/
noncomputable def stableEta (h : ℝ) (p : Slow) : ℝ :=
  p.2.1 / stableQ h p ^ CoordinateAlgebra.D h

/-- The similarity radius `X = R²/(2q)`. -/
noncomputable def stableX (h : ℝ) (p : Slow) : ℝ := p.1 ^ 2 / (2 * stableQ h p)

/-- The inner coordinates `(X, η)` of a slow point. -/
noncomputable def stableInner (h : ℝ) (p : Slow) : ℝ × ℝ := (stableX h p, stableEta h p)

/-- The stable domain is open. -/
private theorem stableDomain_open (h : ℝ) : IsOpen (stableDomain h) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((stableTarget_open (2 * h)).preimage (continuous_snd.snd.prodMk continuous_snd.fst))

/-- On the stable domain `q > 0` and `q - Z² q^{2h} = T`. -/
theorem stableQ_spec {h : ℝ} {p : Slow} (hp : p ∈ stableDomain h) :
    0 < stableQ h p ∧ forwardScalar (2 * h) p.2.1 (stableQ h p) = p.2.2 := by
  have hs := stableInverse_spec hp.2
  refine ⟨hs.1.1, ?_⟩
  have hz : (stableInverse (2 * h) (p.2.2, p.2.1)).2 = p.2.1 := by
    simpa only [forwardMap] using congrArg (fun x : ℝ × ℝ ↦ x.2) hs.2
  have hq := congrArg (fun x : ℝ × ℝ ↦ x.1) hs.2
  simpa only [forwardMap, hz, stableQ] using hq

/-- `q` is smooth on the stable domain. -/
theorem stableQ_smoothAt {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2)
    {p : Slow} (hp : p ∈ stableDomain h) : ContDiffAt ℝ ∞ (stableQ h) p :=
  ((stableInverse_smoothAt (by linarith) (by linarith) hp.2).comp p
    (contDiffAt_snd.snd.prodMk contDiffAt_snd.fst)).fst

/-- The inner coordinates are smooth on the stable domain. -/
theorem stableInner_smoothAt {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2)
    {p : Slow} (hp : p ∈ stableDomain h) : ContDiffAt ℝ ∞ (stableInner h) p := by
  have hq := stableQ_smoothAt hh hh1 hp
  have hpos := (stableQ_spec hp).1
  exact ((contDiffAt_fst.pow 2).div (contDiffAt_const.mul hq) (by positivity)).prodMk
    (contDiffAt_snd.fst.div (hq.rpow_const_of_ne hpos.ne')
      (Real.rpow_pos_of_pos hpos _).ne')

/-- At positive time the stable `q` is the chart `q`. -/
theorem stableQ_eq_chartQ {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : Slow} (hp : 0 < p.2.2) : stableQ h p = SimilarityHomogeneity.chartQ h p := by
  unfold stableQ
  rw [stableInverse_eq_inverseMap (by linarith) (by linarith) hp]
  rfl

/-- At positive time the stable inner coordinates are the chart ones. -/
theorem stableInner_eq_chartInner {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : Slow} (hp : 0 < p.2.2) : stableInner h p = SimilarityHomogeneity.chartInner h p := by
  apply Prod.ext
  · change p.1 ^ 2 / (2 * stableQ h p) = (p.1 ^ 2 / 2) / SimilarityHomogeneity.chartQ h p
    rw [stableQ_eq_chartQ hh hh1 hp]
    ring
  · change p.2.1 / stableQ h p ^ CoordinateAlgebra.D h =
      p.2.1 / SimilarityHomogeneity.chartQ h p ^ ((1 - 2 * h) / 2)
    rw [stableQ_eq_chartQ hh hh1 hp, show CoordinateAlgebra.D h = (1 - 2 * h) / 2 by
      unfold CoordinateAlgebra.D; ring]

/-- The reference compact set lies in the stable domain. -/
theorem referenceCompact_subset_stableDomain {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) :
    PrimaryRepresentatives.referenceCompact h a b ⊆ stableDomain h := by
  intro p hp
  have hR := PrimaryRepresentatives.referenceCompact_radius_pos hh hh1 ha hab hp
  rw [referenceCompact_eq_activeReference hh hh1 ha hab] at hp
  obtain ⟨_, hT, rho, hrho, he, _⟩ := hp
  have hrhopos : 0 < rho := lt_of_lt_of_le (by norm_num) hrho.1
  refine ⟨hR, ⟨(rho, p.2.1), ⟨hrhopos, ?_⟩, Prod.ext he rfl⟩⟩
  have hm := scalarSlope_lower_of_nonnegative (show 0 ≤ 2 * h by linarith) hrhopos
    (show 0 ≤ forwardScalar (2 * h) p.2.1 rho by rwa [he])
  linarith

/-- On the reference compact set `q ∈ [1/2, 2]` and `X ∈ [a, b]`. -/
theorem stableQ_bounds_reference {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) {p : Slow}
    (hp : p ∈ PrimaryRepresentatives.referenceCompact h a b) :
    stableQ h p ∈ Icc (1 / 2 : ℝ) 2 ∧ stableX h p ∈ Icc a b := by
  rw [referenceCompact_eq_activeReference hh hh1 ha hab] at hp
  obtain ⟨_, hT, rho, hrho, he, hX⟩ := hp
  have hrhopos : 0 < rho := lt_of_lt_of_le (by norm_num) hrho.1
  have hm := scalarSlope_lower_of_nonnegative (show 0 ≤ 2 * h by linarith) hrhopos
    (show 0 ≤ forwardScalar (2 * h) p.2.1 rho by rwa [he])
  have hs : (rho, p.2.1) ∈ stableSource (2 * h) := ⟨hrhopos, by dsimp; linarith⟩
  have ht : forwardMap (2 * h) (rho, p.2.1) = (p.2.2, p.2.1) := Prod.ext he rfl
  have hq := congrArg (fun x : ℝ × ℝ ↦ x.1)
    (stableInverse_forwardMap (by linarith : 0 ≤ 2 * h) (by linarith : 2 * h ≤ 1) hs)
  rw [ht] at hq
  change stableQ h p = rho at hq
  simpa only [stableX, hq] using And.intro hrho hX

/-- `η² = Z² q^{2h}/q`. -/
private theorem stableEta_sq {h : ℝ} {p : Slow} (hp : p ∈ stableDomain h) :
    stableEta h p ^ 2 = p.2.1 ^ 2 * stableQ h p ^ (2 * h) / stableQ h p := by
  have hq := (stableQ_spec hp).1
  unfold stableEta
  rw [div_pow, ← Real.rpow_mul_natCast hq.le,
    show CoordinateAlgebra.D h * (2 : ℕ) = 1 - 2 * h by unfold CoordinateAlgebra.D; ring,
    Real.rpow_sub hq, Real.rpow_one]
  field_simp

/-- On the reference compact set `η ∈ [-1, 1]`. -/
theorem stableEta_mem_reference {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) {p : Slow}
    (hp : p ∈ PrimaryRepresentatives.referenceCompact h a b) : stableEta h p ∈ Icc (-1) 1 := by
  have hd := referenceCompact_subset_stableDomain hh hh1 ha hab hp
  have hq := stableQ_spec hd
  have ht := (PrimaryRepresentatives.referenceCompact_subset_box hh hh1 ha hab hp).2.2.1
  have hs : stableEta h p ^ 2 ≤ 1 := by
    rw [stableEta_sq hd]
    apply (div_le_one hq.1).mpr
    dsimp only [forwardScalar] at hq
    linarith [hq.2]
  exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hs)

/-- An open neighborhood of the reference set in the stable domain on which `q ∈ (1/4, 4)` and
`X ∈ (a/2, 2b)`. Its positive-time part is the physical domain. -/
noncomputable def boundedDomain (h a b : ℝ) : Set Slow :=
  stableDomain h ∩ {p | stableQ h p ∈ Ioo (1 / 4 : ℝ) 4 ∧ stableX h p ∈ Ioo (a / 2) (2 * b)}

/-- The bounded domain is open. -/
private theorem boundedDomain_open {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (a b : ℝ) :
    IsOpen (boundedDomain h a b) :=
  ContinuousOn.isOpen_inter_preimage (f := fun p ↦ (stableQ h p, stableX h p))
    (t := Ioo (1 / 4 : ℝ) 4 ×ˢ Ioo (a / 2) (2 * b))
    (fun _ hp ↦ ((stableQ_smoothAt hh hh1 hp).continuousAt.prodMk
      (stableInner_smoothAt hh hh1 hp).fst.continuousAt).continuousWithinAt)
    (stableDomain_open h) (isOpen_Ioo.prod isOpen_Ioo)

/-- The reference compact set lies in the bounded domain. -/
private theorem referenceCompact_subset_boundedDomain {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) :
    PrimaryRepresentatives.referenceCompact h a b ⊆ boundedDomain h a b := by
  intro p hp
  have hb := stableQ_bounds_reference hh hh1 ha hab hp
  refine ⟨referenceCompact_subset_stableDomain hh hh1 ha hab hp, ?_, ?_⟩
  · exact ⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩
  · exact ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩

/-- The open box of half-width three meshes around grid point `k` at level `n`; the enlarged support
uses two meshes. -/
noncomputable def openGrid (n : ℕ) (k : SlotColoring.Grid) : Set Slow :=
  let s := SquaredPartition.nativeSpacing n
  Ioo (s * (k 0 : ℝ) - 3 * s) (s * (k 0 : ℝ) + 3 * s) ×ˢ
    (Ioo (s * (k 1 : ℝ) - 3 * s) (s * (k 1 : ℝ) + 3 * s) ×ˢ
      Ioo (s * (k 2 : ℝ) - 3 * s) (s * (k 2 : ℝ) + 3 * s))

/-- The positive-time part of the open three-mesh box. -/
noncomputable def positiveCell (n : ℕ) (k : SlotColoring.Grid) : Set Slow :=
  openGrid n k ∩ positiveTime

/-- Positive cells are open. -/
theorem positiveCell_open (n : ℕ) (k : SlotColoring.Grid) : IsOpen (positiveCell n k) :=
  (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).inter positiveTime_open

/-- Positive cells are convex. -/
theorem positiveCell_convex (n : ℕ) (k : SlotColoring.Grid) : Convex ℝ (positiveCell n k) :=
  ((convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))).inter positiveTime_convex

/-- The open box lies in the closed three-mesh box. -/
private theorem openGrid_subset_gridBox (n : ℕ) (k : SlotColoring.Grid) :
    openGrid n k ⊆ PrimaryRepresentatives.gridBox n k 3 := by
  intro p hp j
  have hj : (SquaredPartition.nativeSpacing n * (k j : ℝ) - 3 * SquaredPartition.nativeSpacing n <
      PrimaryRepresentatives.position p j) ∧
      PrimaryRepresentatives.position p j <
        SquaredPartition.nativeSpacing n * (k j : ℝ) + 3 * SquaredPartition.nativeSpacing n := by
    fin_cases j
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2
  exact abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩

/-- The closed two-mesh box lies in the open three-mesh box. -/
private theorem gridBox_two_subset_openGrid {n : ℕ} (hn : 1 ≤ n) (k : SlotColoring.Grid) :
    PrimaryRepresentatives.gridBox n k 2 ⊆ openGrid n k := by
  intro p hp
  have hs := SquaredPartition.nativeSpacing_pos hn
  have hc (j : Fin 3) :
      SquaredPartition.nativeSpacing n * (k j : ℝ) - 3 * SquaredPartition.nativeSpacing n <
      PrimaryRepresentatives.position p j ∧
      PrimaryRepresentatives.position p j <
        SquaredPartition.nativeSpacing n * (k j : ℝ) + 3 * SquaredPartition.nativeSpacing n := by
    have hj := abs_le.mp (hp j)
    constructor <;> linarith [hj.1, hj.2]
  exact ⟨hc 0, hc 1, hc 2⟩

/-- The representative lies in its positive cell. -/
theorem representative_mem_cell (K : Set Slow) (L : ActiveLabel K) :
    representative K L ∈ positiveCell L.val.1 L.val.2 := by
  have hs := SquaredPartition.nativeSpacing_pos L.property.1
  have hr := PrimaryRepresentatives.nativeMask_tsupport_subset L.property.1 L.val.2
    (representative_mem_tsupport K L)
  refine ⟨gridBox_two_subset_openGrid L.property.1 L.val.2 (fun j ↦ ?_),
      representative_time_pos K L⟩
  exact (hr j).trans (by nlinarith)

/-- The positive part of the two-mesh box lies in the positive cell. -/
theorem enlarged_positive_subset_cell {n : ℕ} (hn : 1 ≤ n) (k : SlotColoring.Grid) :
    PrimaryRepresentatives.gridBox n k 2 ∩ positiveTime ⊆ positiveCell n k :=
  fun _ hp ↦ ⟨gridBox_two_subset_openGrid hn k hp.1, hp.2⟩

/-- The positive cells eventually lie in any open neighborhood of the compact reference set. No
lower bound for their positive time is used. -/
private theorem positiveCell_eventually_subset {K U : Set Slow} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ N : ℕ, ∀ L : ActiveLabel K, N ≤ L.val.1 → positiveCell L.val.1 L.val.2 ⊆ U := by
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  have hmesh : Tendsto (fun n : ℕ ↦ 4 * SquaredPartition.nativeSpacing n) atTop (𝓝 0) := by
    convert! PrimaryRepresentatives.grid_mesh_tendsto_zero.const_mul (4 / 3 : ℝ) using 1
    · funext n
      simp only [SquaredPartition.nativeSpacing]
      ring
    · norm_num
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 hmesh).2 r hr)
  refine ⟨N, fun L hL p hp ↦ hsub ?_⟩
  apply Metric.mem_cthickening_of_dist_le p (representative K L) r K (representative_mem K L)
  have h0 := PrimaryRepresentatives.nativeMask_tsupport_subset L.property.1 L.val.2
    (representative_mem_tsupport K L)
  have hd := PrimaryRepresentatives.gridBox_distance (openGrid_subset_gridBox _ _ hp.1) h0
  have hd' : ‖p - representative K L‖ ≤ 4 * SquaredPartition.nativeSpacing L.val.1 := by linarith
  simpa only [dist_eq_norm] using hd'.trans (hN _ hL).le

/-- The norm bound `max (2√b + 1) 3` for points of the base chart. -/
noncomputable def cellBound (b : ℝ) : ℝ := max (2 * Real.sqrt b + 1) 3

/-- On the base chart `√a/2 ≤ R` and `‖p‖ ≤ cellBound b`. -/
private theorem baseChart_norm_bound {a b : ℝ} (ha : 0 < a) {p : Slow}
    (hp : p ∈ PrimaryRepresentatives.baseChart a b) :
    Real.sqrt a / 2 ≤ p.1 ∧ ‖p‖ ≤ cellBound b := by
  have hR : 0 < p.1 := (half_pos (Real.sqrt_pos.mpr ha)).trans hp.1.1
  refine ⟨hp.1.1.le, ?_⟩
  change max |p.1| (max |p.2.1| |p.2.2|) ≤ cellBound b
  rw [abs_of_pos hR]
  exact max_le (hp.1.2.le.trans (le_max_left _ _)) (max_le
    ((abs_le.mpr ⟨hp.2.1.1.le, hp.2.1.2.le⟩).trans (le_max_right _ _))
    ((abs_le.mpr ⟨by linarith [hp.2.2.1], hp.2.2.2.le⟩).trans (le_max_right _ _)))

/-- The same positive representative and a convex open domain work for every positive-time point in
its enlarged two-mesh box, with coordinate ranges uniform as time approaches zero. -/
theorem exists_positive_reference_charts {h a b : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ N : ℕ, ∀ L : ActiveLabel (PrimaryRepresentatives.referenceCompact h a b), N ≤ L.val.1 →
      IsOpen (positiveCell L.val.1 L.val.2) ∧ Convex ℝ (positiveCell L.val.1 L.val.2) ∧
      representative (PrimaryRepresentatives.referenceCompact h a b) L ∈
          positiveCell L.val.1 L.val.2 ∧
      PrimaryRepresentatives.gridBox L.val.1 L.val.2 2 ∩ positiveTime ⊆
          positiveCell L.val.1 L.val.2 ∧
      ∀ p ∈ positiveCell L.val.1 L.val.2,
        0 < p.1 ∧ Real.sqrt a / 2 ≤ p.1 ∧ ‖p‖ ≤ cellBound b ∧ 0 < p.2.2 ∧
          SimilarityHomogeneity.chartQ h p ∈ Ioo (1 / 4 : ℝ) 4 ∧
          SimilarityHomogeneity.chartX h p ∈ Ioo (a / 2) (2 * b) := by
  obtain ⟨N, hN⟩ := positiveCell_eventually_subset
    (PrimaryRepresentatives.referenceCompact_isCompact hh.le hh1 ha hab)
    ((boundedDomain_open hh.le hh1.le a b).inter (PrimaryRepresentatives.baseChart_open a b))
    (show PrimaryRepresentatives.referenceCompact h a b ⊆
        boundedDomain h a b ∩ PrimaryRepresentatives.baseChart a b from fun _ hp ↦
      ⟨referenceCompact_subset_boundedDomain hh.le hh1 ha hab hp,
        PrimaryRepresentatives.referenceCompact_subset_baseChart hh.le hh1 ha hab hp⟩)
  refine ⟨N, fun L hL ↦ ⟨positiveCell_open _ _, positiveCell_convex _ _,
    representative_mem_cell _ L, enlarged_positive_subset_cell L.property.1 _, ?_⟩⟩
  intro p hp
  have hb := (hN L hL hp).1
  have hnorm := baseChart_norm_bound ha (hN L hL hp).2
  have hT : 0 < p.2.2 := hp.2
  refine ⟨hb.1.1, hnorm.1, hnorm.2, hT, ?_, ?_⟩
  · have hqb := hb.2.1
    rwa [stableQ_eq_chartQ hh hh1 hT] at hqb
  · have he := congrArg Prod.fst (stableInner_eq_chartInner hh hh1 hT)
    change stableX h p = SimilarityHomogeneity.chartX h p at he
    exact he ▸ hb.2.2

/-! ## Pullbacks through the stable inverse -/

/-- The pullback `q^k f(X, η)` of a profile field to slow coordinates through the stable inverse. -/
noncomputable def stablePullback (h exponent : ℝ) (f : (ℝ × ℝ) → ℝ) (p : Slow) : ℝ :=
  stableQ h p ^ exponent * f (stableInner h p)

/-- The pullback of a smooth field is smooth on the stable domain. -/
theorem stablePullback_smoothAt {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2)
    (exponent : ℝ) {f : (ℝ × ℝ) → ℝ} {p : Slow} (hp : p ∈ stableDomain h)
    (hf : ContDiffAt ℝ ∞ f (stableInner h p)) : ContDiffAt ℝ ∞ (stablePullback h exponent f) p :=
  ((stableQ_smoothAt hh hh1 hp).rpow_const_of_ne (stableQ_spec hp).1.ne').mul
    (hf.comp p (stableInner_smoothAt hh hh1 hp))

/-! ## Compact reference data are transferred only at positive time -/

/-- Reference functions on the compact closure are continuous extensions, identified with the
physical data only at positive time; this gives uniform parameter bounds at all representatives. -/
theorem representative_parameter_bounds {K : Set Slow} (hK : IsCompact K)
    {F Fext : Slow → ℝ} {g gext : Slow → ℝ^2}
    (hF : ContinuousOn Fext K) (hg : ContinuousOn gext K)
    (hR : ∀ p ∈ K, 0 < p.1)
    (hc : ∀ p ∈ K, PrimaryRepresentatives.ReferenceCone (Fext p) (gext p))
    (hFeq : EqOn F Fext (positivePart K)) (hgeq : EqOn g gext (positivePart K)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ L : ActiveLabel K,
      PrimaryRepresentatives.ParameterBounds M (representative K L).1
        (F (representative K L)) (g (representative K L)) := by
  obtain ⟨M, hM, hb⟩ := PrimaryRepresentatives.compact_parameter_bounds hK hF hg hR hc
  refine ⟨M, hM, fun L ↦ ?_⟩
  have hr : representative K L ∈ positivePart K :=
    ⟨representative_mem K L, representative_time_pos K L⟩
  rw [hFeq hr, hgeq hr]
  exact hb _ hr.1

/-- The target-direction margin passes from continuous extended reference data to the positive-time
target at every point of each enlarged box, uniformly in the label. -/
theorem representative_target_margin {K : Set Slow} (hK : IsCompact K)
    {F Fext : Slow → ℝ} {g gext T Text : Slow → ℝ^2}
    (hF : ContinuousOn Fext K) (hg : ContinuousOn gext K) (hT : ContinuousOn Text K)
    (hc : ∀ p ∈ K, PrimaryRepresentatives.ReferenceCone (Fext p) (gext p))
    (ht : ∀ p ∈ K, PrimaryRepresentatives.TargetCone (Fext p) (gext p) (Text p))
    (hFeq : EqOn F Fext (positivePart K)) (hgeq : EqOn g gext (positivePart K))
    (hTeq : EqOn T Text (positivePart K)) :
    ∃ u eta : ℝ, 0 < u ∧ 0 < eta ∧ ∃ N : ℕ,
      ∀ L : ActiveLabel K, N ≤ L.val.1 → ∀ p ∈ positivePart K,
        p ∈ PrimaryRepresentatives.gridBox L.val.1 L.val.2 2 →
          ⟪T p, PrimaryRepresentatives.normalDirection (g (representative K L))⟫_ℝ ≤ -eta ∧
          |PrimaryRepresentatives.c0 (F (representative K L)) (g (representative K L)) *
            ⟪T p, PrimaryRepresentatives.transverseDirection (g (representative K L))⟫_ℝ /
            ⟪T p, PrimaryRepresentatives.normalDirection (g (representative K L))⟫_ℝ| + eta ≤
              PrimaryRepresentatives.slopeRatio u := by
  obtain ⟨u, eta, delta, hu, heta, hdelta, hb⟩ :=
    PrimaryRepresentatives.compact_mixed_target_margin hK hF hg hT hc ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.1 PrimaryRepresentatives.grid_mesh_tendsto_zero).2 delta hdelta)
  refine ⟨u, eta, hu, heta, N, fun L hL p hp hbox ↦ ?_⟩
  have hr : representative K L ∈ positivePart K :=
    ⟨representative_mem K L, representative_time_pos K L⟩
  have hd : dist p (representative K L) < delta := by
    simpa only [dist_eq_norm] using (representative_enlarged_distance K L hbox).trans_lt (hN _ hL)
  have hm := hb _ hr.1 p hp.1 hd
  rwa [← hFeq hr, ← hgeq hr, ← hTeq hp] at hm

end NavierStokes.PositiveRepresentatives
