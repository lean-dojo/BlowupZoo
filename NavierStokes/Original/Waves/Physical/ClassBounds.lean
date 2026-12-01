/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Physical.LabelSums
import NavierStokes.Original.Waves.Signed.Request

/-!
# Uniform weighted coefficients in physical band powers

Definitions 6.4 and 6.5 state the weighted coefficient classes on a strip with flat edge weights.
They give bounds `‖D^j f_{l,n}(x)‖ ≤ A ε_n^α S_n^p` with `A` and `p` chosen before the label and the
band: the exponential flatness of the edge weight absorbs every inverse power of the edge distance.
The second part collects the chart tools used by the physical sums.

## Main definitions

* `FlatGeometry`: flat edge geometry of a strip through a radial coordinate.
* `physicalLoss`: the loss exponent of a rescaled physical field.
* `cylindricalMap`, `cylindricalDomain`: the Cartesian-to-cylindrical coefficient map and the
  padded annulus on which it is used.

## Main results

* `UniformClass.edge_absorbed`: uniform jet bounds with no edge factor.
* `composition_jet_bound`: the higher chain rule bound.
* `cylindricalMap_positiveJets`: the positive jets of the cylindrical map are uniformly bounded
  on the padded annulus.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Definitions 6.4 and 6.5: the bounds (6.24) and (6.29), with the edge weight of (6.23)
  absorbing every power of `δ⁻¹`.
-/

noncomputable section

namespace NavierStokes.PhysicalClassBounds

open Set Function Filter WeightedClasses LabelSumBounds
open scoped Topology ContDiff BigOperators

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*}

/-- Flat edge geometry of a strip: through a radial coordinate `ρ` with values in `(0, L)`, the
strip edge distance and edge weight are `delta L ρ` and `zeta cL cR L ρ`, with `cL, cR > 0`. -/
structure FlatGeometry (s : StripData D) (cL cR L : ℝ) (ρ : D → ℝ) : Prop where
  /-- The left radial-weight coefficient is positive. -/
  left_pos : 0 < cL
  /-- The right radial-weight coefficient is positive. -/
  right_pos : 0 < cR
  /-- The radial position lies strictly between zero and the interval length. -/
  position : ∀ x ∈ s.domain, ρ x ∈ Ioo 0 L
  /-- The strip edge distance equals the primitive edge-distance weight at the radial position. -/
  delta_eq : ∀ x ∈ s.domain, s.delta x = WeightedRadialPrimitive.delta L (ρ x)
  /-- The strip radial weight equals the weighted-primitive radial weight at the radial
  position. -/
  zeta_eq : ∀ x ∈ s.domain, s.zeta x = WeightedRadialPrimitive.zeta cL cR L (ρ x)

/-- `edge a x ^ c = edge (c a) x` for `x > 0`. -/
private theorem edge_rpow {x : ℝ} (hx : 0 < x) (a c : ℝ) :
    FlatCutoff.edge a x ^ c = FlatCutoff.edge (c * a) x := by
  rw [FlatCutoff.edge_of_pos a hx, FlatCutoff.edge_of_pos (c * a) hx,
    ← Real.exp_mul]
  congr 1
  ring

/-- `zeta cL cR L x ^ c = zeta (c cL) (c cR) L x` on `(0, L)`. -/
theorem zeta_rpow {L x : ℝ} (hx : x ∈ Ioo 0 L) (cL cR c : ℝ) :
    WeightedRadialPrimitive.zeta cL cR L x ^ c = WeightedRadialPrimitive.zeta
      (c * cL) (c * cR) L x := by
  rw [WeightedRadialPrimitive.zeta, Real.mul_rpow (FlatCutoff.edge_nonneg _ _)
    (FlatCutoff.edge_nonneg _ _), edge_rpow hx.1,
    edge_rpow (sub_pos.mpr hx.2), WeightedRadialPrimitive.zeta]

/-- The moving strips of `LocalSignedRequest` have flat edge geometry in the log radial position. -/
theorem movingStrip_flatGeometry {coord : ℝ} (U : LocalSignedRequest.SlowRegion coord)
    {a b cL cR : ℝ} (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε S : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1)
    (hS : ∀ n, 1 ≤ S n) :
    FlatGeometry (LocalSignedRequest.movingStripData U a b cL cR ha hcL hcR ε S hε hεone hS)
      cL cR (WeightedRadialPrimitive.logLength a b)
      (fun x ↦ WeightedRadialPrimitive.logPosition a
        (LocalSignedRequest.profileMap coord x).1) := by
  refine ⟨hcL, hcR, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  intro x hx
  exact WeightedRadialPrimitive.logPosition_mem ha
    ((LocalSignedRequest.movingStrip_domain U a b cL cR ha hcL hcR ε S hε hεone hS x).mp hx).2

/-- If the weights of a uniform class are at most `ζ^c`, the jets on the strip are bounded by
`A ε_n^α slow_n^p` with no edge factor, uniformly in the label and the band. -/
theorem UniformClass.edge_absorbed {s : StripData D} {cL cR L : ℝ} {ρ : D → ℝ}
    (hg : FlatGeometry s cL cR L ρ) {c α : ℝ} (hc : 0 < c)
    {w : ι → ℕ → D → ℝ} {f : ι → ℕ → D → E}
    (hf : UniformClass s w α f)
    (hw : ∀ l n x, x ∈ s.domain → w l n x ≤ s.zeta x ^ c) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ p : ℕ, ∀ l n x, x ∈ s.domain → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (f l n) x‖ ≤ A * s.epsilon n ^ α * s.slow n ^ p := by
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  -- exponential flatness absorbs the inverse edge powers, uniformly at both ends
  obtain ⟨K, hK, hKx⟩ := WeightedRadialPrimitive.weight_uniform_bound
    (mul_pos hc hg.left_pos) (mul_pos hc hg.right_pos) L p
  refine ⟨C * K, mul_nonneg hC hK, p, ?_⟩
  intro l n x hx j hj
  have hρ := hg.position x hx
  have hK' : (max 1 (s.delta x)⁻¹) ^ p * s.zeta x ^ c ≤ K := by
    rw [hg.delta_eq x hx, hg.zeta_eq x hx, max_eq_right ((one_le_inv₀
      (WeightedRadialPrimitive.delta_pos hρ)).mpr (WeightedRadialPrimitive.delta_le_one L _)),
      zeta_rpow hρ]
    simpa only [WeightedRadialPrimitive.weight, div_eq_mul_inv, inv_pow, mul_comm] using hKx _ hρ
  have he : 0 ≤ s.epsilon n ^ α := (Real.rpow_pos_of_pos (s.epsilon_pos n) α).le
  have hs : 0 ≤ s.slow n ^ p := pow_nonneg (zero_le_one.trans (s.one_le_slow n)) _
  calc
    _ ≤ majorant s (w l) α C p n x := hb l n x hx j hj
    _ ≤ C * s.epsilon n ^ α * s.growth n x ^ p * s.zeta x ^ c :=
      mul_le_mul_of_nonneg_left (hw l n x hx)
        (mul_nonneg (mul_nonneg hC he) (pow_nonneg (s.growth_nonneg n x) _))
    _ = (C * s.epsilon n ^ α * s.slow n ^ p) *
        ((max 1 (s.delta x)⁻¹) ^ p * s.zeta x ^ c) := by
      rw [StripData.growth, mul_pow]
      ring
    _ ≤ (C * s.epsilon n ^ α * s.slow n ^ p) * K :=
      mul_le_mul_of_nonneg_left hK' (mul_nonneg (mul_nonneg hC he) hs)
    _ = _ := by ring

section CommonCoordinates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Higher chain rule bound: if the jets of `g` at `φ x` are at most `A` and the positive jets of
`φ` at `x` are at most `B ≥ 1`, then `‖D^j (g ∘ φ)(x)‖ ≤ m! A B^m` for `j ≤ m`. -/
theorem composition_jet_bound {g : D → E} {φ : X → D} {U : Set X}
    (hg : ContDiff ℝ ∞ g) (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    {x : X} (hx : x ∈ U) (m : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hgb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g (φ x)‖ ≤ A)
    (hφb : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i φ x‖ ≤ B) :
    ∀ j ≤ m, ‖iteratedFDeriv ℝ j (g ∘ φ) x‖ ≤ (m.factorial : ℝ) * A * B ^ m := by
  intro j hj
  have hb := norm_iteratedFDerivWithin_comp_le hg.contDiffOn hφ
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
    uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ φ U) hx
    (C := A) (D := B)
    (fun i hi ↦ by rw [iteratedFDerivWithin_univ]; exact hgb i (hi.trans hj))
    (fun i hi hij ↦ by
      rw [iteratedFDerivWithin_of_isOpen i hU hx]
      exact (hφb i hi (hij.trans hj)).trans (by simpa using pow_le_pow_right₀ hB hi))
  rw [iteratedFDerivWithin_of_isOpen j hU hx] at hb
  exact hb.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hA)
    (pow_le_pow_right₀ hB hj) (by positivity) (by positivity))

end CommonCoordinates

/-- The loss exponent `waveLoss h m - σ` for a physical field rescaled by `q^σ`. -/
noncomputable def physicalLoss (h σ : ℝ) (m : ℕ) : ℝ :=
  PhysicalGraphBounds.waveLoss h m - σ

/-! ### The Cartesian-to-cylindrical coefficient map -/

/-- Cylindrical coefficient variables: radius, slow pair and auxiliary coordinate. -/
abbrev CylindricalPoint := ℝ × ((ℝ × ℝ) × Plane)

/-- Euclidean radius `√(y₁² + y₂²)` of a plane point. -/
noncomputable def cartesianRadius (y : Plane) : ℝ :=
  Real.sqrt (y.1 ^ 2 + y.2 ^ 2)

/-- The radius is smooth off the origin. -/
theorem cartesianRadius_smooth :
    ContDiffOn ℝ ∞ cartesianRadius {y : Plane | y ≠ 0} := by
  intro y hy
  exact (((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt
    (PhysicalGraphBounds.sum_sq_pos hy).ne').contDiffWithinAt

/-- Projection of a lifted point onto its slow pair `(T, Z)` and its auxiliary coordinate. -/
noncomputable def slowFast : PhysicalGraphBounds.LiftPoint →L[ℝ]
    ((ℝ × ℝ) × Plane) :=
  (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp PhysicalGraphBounds.liftZT).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp PhysicalGraphBounds.liftZT)).prod
    (ContinuousLinearMap.snd ℝ PhysicalGraphBounds.ChartPoint Plane)

/-- Evaluation of `slowFast`. -/
@[simp] private theorem slowFast_apply (x : PhysicalGraphBounds.LiftPoint) :
    slowFast x = ((x.1.1, x.1.2.2.2), x.2) := rfl

/-- `‖slowFast‖ ≤ 1`. -/
theorem norm_slowFast_le : ‖slowFast‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  rw [one_mul, slowFast_apply]
  change max (max ‖x.1.1‖ ‖x.1.2.2.2‖) ‖x.2‖ ≤ ‖x‖
  exact max_le (max_le
    ((le_max_left ‖x.1.1‖ ‖x.1.2‖).trans (le_max_left _ _))
    ((le_max_right ‖x.1.2.2.1‖ ‖x.1.2.2.2‖).trans
      ((le_max_right ‖x.1.2.1‖ ‖x.1.2.2‖).trans
        ((le_max_right ‖x.1.1‖ ‖x.1.2‖).trans (le_max_left _ _)))))
    (le_max_right _ _)

/-- The Cartesian-to-cylindrical coefficient map: radius of the horizontal part, slow pair,
auxiliary coordinate. -/
noncomputable def cylindricalMap (x : PhysicalGraphBounds.LiftPoint) : CylindricalPoint :=
  (cartesianRadius (PhysicalGraphBounds.liftXY x), slowFast x)

/-- Lifted points whose horizontal radius lies in `(a / 2, b + 1)`. -/
noncomputable def cylindricalDomain (a b : ℝ) : Set PhysicalGraphBounds.LiftPoint :=
  (fun x ↦ ‖PhysicalGraphBounds.liftXY x‖) ⁻¹' Ioo (a / 2) (b + 1)

/-- The padded annulus domain is open. -/
theorem cylindricalDomain_open (a b : ℝ) : IsOpen (cylindricalDomain a b) :=
  isOpen_Ioo.preimage PhysicalGraphBounds.liftXY.continuous.norm

/-- The padded annulus domain avoids the axis for `a > 0`. -/
theorem cylindricalDomain_axisFree {a b : ℝ} (ha : 0 < a)
    {x : PhysicalGraphBounds.LiftPoint} (hx : x ∈ cylindricalDomain a b) :
    PhysicalGraphBounds.liftXY x ≠ 0 := by
  intro he
  have hp : a / 2 < ‖PhysicalGraphBounds.liftXY x‖ := hx.1
  rw [he, norm_zero] at hp
  linarith

/-- The cylindrical map is smooth on the padded annulus domain. -/
theorem cylindricalMap_smooth {a b : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ ∞ cylindricalMap (cylindricalDomain a b) :=
  (cartesianRadius_smooth.comp PhysicalGraphBounds.liftXY.contDiff.contDiffOn
    (fun _ hx ↦ cylindricalDomain_axisFree ha hx)).prodMk slowFast.contDiff.contDiffOn

/-- The positive jets of the cylindrical map are uniformly bounded on the padded annulus,
independently of the slow and auxiliary coordinates. -/
theorem cylindricalMap_positiveJets {a b : ℝ} (ha : 0 < a) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ cylindricalDomain a b, ∀ j, 1 ≤ j → j ≤ m →
      ‖iteratedFDeriv ℝ j cylindricalMap x‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := JetBounds.compact_jet_bound
    PhysicalGraphBounds.axisFree_open cartesianRadius_smooth
    (PhysicalGraphBounds.isCompact_annulus (a / 2) (b + 1))
    (PhysicalGraphBounds.annulus_axisFree (half_pos ha)) m
  refine ⟨B, hB, ?_⟩
  intro x hx j hj hjm
  have haxis := cylindricalDomain_axisFree ha hx
  have hann : PhysicalGraphBounds.liftXY x ∈ PhysicalGraphBounds.annulus (a / 2) (b + 1) := by
    refine ⟨?_, hx.1.le⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2.le
  have hrad : ContDiffAt ℝ ∞ (cartesianRadius ∘ PhysicalGraphBounds.liftXY) x :=
    (cartesianRadius_smooth.contDiffAt (PhysicalGraphBounds.axisFree_open.mem_nhds haxis)).comp x
      PhysicalGraphBounds.liftXY.contDiff.contDiffAt
  have hrb : ‖iteratedFDeriv ℝ j (cartesianRadius ∘ PhysicalGraphBounds.liftXY) x‖ ≤ B := by
    exact (JetBounds.norm_jet_comp_linear PhysicalGraphBounds.axisFree_open
      cartesianRadius_smooth PhysicalGraphBounds.liftXY haxis j).trans
      ((mul_le_mul (hb j hjm _ hann)
        (pow_le_one₀ (norm_nonneg _) PhysicalGraphBounds.norm_liftXY_le)
        (by positivity) (zero_le_one.trans hB)).trans_eq (mul_one B))
  change ‖iteratedFDeriv ℝ j
    (fun y ↦ ((cartesianRadius ∘ PhysicalGraphBounds.liftXY) y, slowFast y)) x‖ ≤ B
  rw [iteratedFDeriv_prodMk (hi := le_rfl) (hrad.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))
    (slowFast.contDiff.contDiffAt.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)), ContinuousMultilinearMap.opNorm_prod]
  exact max_le hrb ((ParametricKernelBounds.norm_iteratedFDeriv_linear_le slowFast _ hj x).trans
    (norm_slowFast_le.trans hB))

/-- The `(x, y)` part of the common lift is the rescaled radial projection. -/
theorem liftXY_commonLift (h : ℝ) (n d : ℕ) (z : ProblemStatement.SpaceTime) :
    PhysicalGraphBounds.liftXY (PhysicalWaveSum.commonLift h n d z) =
      PhysicalGraphBounds.scaledRadial n z := by
  change PhysicalGraphBounds.liftXY (PhysicalGraphBounds.physicalLift h n z) = _
  exact PhysicalGraphBounds.liftXY_physicalLift h n z

/-- On the common lift, the cylindrical map gives the radius of the scaled horizontal point, the
scaled slow pair and the inverse-covered auxiliary coordinate. -/
theorem cylindricalMap_commonLift (h : ℝ) (n d : ℕ) (z : ProblemStatement.SpaceTime) :
    cylindricalMap (PhysicalWaveSum.commonLift h n d z) =
      (cartesianRadius (PhysicalGraphBounds.scaledRadial n z),
        (((1 - z.1) / ChartScales.Q n, ChartScales.Q n ^ (-CoordinateAlgebra.D h) * z.2 2),
          (CommonCoverSolve.coverPower d).symm (PhysicalGraphBounds.nativeGraph h n z))) := by
  rw [cylindricalMap, liftXY_commonLift, slowFast_apply]
  simp only [PhysicalWaveSum.commonLift, Function.comp_apply, PhysicalWaveSum.downLift_apply,
    PhysicalGraphBounds.physicalLift, PhysicalGraphBounds.physicalChart_time]
  simp [PhysicalGraphBounds.physicalChart, PhysicalGraphBounds.chartLinear_apply]

/-- Points over the annulus lift into the padded annulus domain. -/
theorem commonLift_mem_cylindricalDomain {a b : ℝ} (ha : 0 < a)
    (h : ℝ) (n d : ℕ) (z : ProblemStatement.SpaceTime)
    (hz : PhysicalGraphBounds.scaledRadial n z ∈ PhysicalGraphBounds.annulus a b) :
    PhysicalWaveSum.commonLift h n d z ∈ cylindricalDomain a b := by
  change a / 2 < ‖PhysicalGraphBounds.liftXY (PhysicalWaveSum.commonLift h n d z)‖ ∧
    ‖PhysicalGraphBounds.liftXY (PhysicalWaveSum.commonLift h n d z)‖ < b + 1
  rw [liftXY_commonLift]
  have hlo : a ≤ ‖PhysicalGraphBounds.scaledRadial n z‖ := hz.2
  have hhi : ‖PhysicalGraphBounds.scaledRadial n z‖ ≤ b := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1
  constructor <;> linarith

end NavierStokes.PhysicalClassBounds
