/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import NavierStokes.Waves.Phase.Estimates
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

public import NavierStokes.Waves
public import NavierStokes.Profiles.Similarity.Homogeneity
import CAS.CEGA
public import NavierStokes.Torus.Charts.PhaseCalculus
public import NavierStokes.Waves.Phase.MovingFrame

/-!
# Grid representatives and uniform primary reference parameters

The primary pulses of Section 7 of the paper freeze the slow parameters
at one point per grid label. The representative is chosen in the
intersection of the closed mask support with a fixed compact active set, so
its distance to every point of the enlarged box is controlled by the mesh.
On the compact set, continuity gives one constant bounding every reference
parameter (frequency, shear, `λ₀`, `c₀` and their reciprocals) at every
representative. The target cone condition gets a uniform margin once the
mesh is fine enough, which is the positivity needed for Proposition 7.5.

## Main definitions

* `ActiveLabel`, `representative`: the active labels and their representatives.
* `lambda0`, `c0`: the reference growth rate and eigenvector slope.
* `ReferenceCone`: the strict shear conditions.
* `ParameterBounds`: one constant for every reference parameter.
* `TargetCone`: the target cone condition.

## Main results

* `representative_enlarged_distance`: the distance bound for representatives.
* `compact_parameter_bounds`: one constant on a compact set.
* `compact_mixed_target_margin`: a uniform target margin.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 7.1: the representatives, the frame `N`, `K`, the parameters `λ₀`, `c₀` and the
  uniform margin of the cone condition (7.1).
-/

public section

open NavierStokes.PhaseCalculus (Slow)
open NavierStokes.SlotColoring (Grid Position)

noncomputable section

namespace NavierStokes.PrimaryRepresentatives

open Set Function Filter
open scoped ContDiff Topology InnerProductSpace

/-- Unsigned labels: level and grid cell. -/
abbrev Label := PartitionedCovariance.UnsignedLabel

/-- A slow point as a position vector. -/
@[expose] noncomputable def position (q : Slow) : Position := ![q.1, q.2.1, q.2.2]
/-- A position vector as a slow point. -/
noncomputable def slow (x : Position) : Slow := (x 0, (x 1, x 2))

/-- `position` inverts `slow`: `position (slow x) = x`. -/
@[simp] theorem position_slow (x : Position) : position (slow x) = x := by
  ext j
  fin_cases j <;> rfl

@[simp] private theorem slow_position (q : Slow) : slow (position q) = q := rfl

/-- The position map is smooth. -/
private theorem position_smooth : ContDiff ℝ ∞ position := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact contDiff_fst
  · exact contDiff_snd.fst
  · exact contDiff_snd.snd

/-- The native slow mask of grid cell `k` at level `n`. -/
noncomputable def nativeMask (n : ℕ) (k : Grid) (q : Slow) : ℝ :=
  SquaredPartition.slowMask n k (position q)

/-- The closed box of `a` mesh widths around grid cell `k`. -/
@[expose] noncomputable def gridBox (n : ℕ) (k : Grid) (a : ℝ) : Set Slow :=
  {q | ∀ j, |position q j - SquaredPartition.nativeSpacing n * (k j : ℝ)| ≤
    a * SquaredPartition.nativeSpacing n}

/-- The native slow mask of every grid cell is smooth. -/
theorem nativeMask_smooth (n : ℕ) (k : Grid) : ContDiff ℝ ∞ (nativeMask n k) :=
  (SquaredPartition.slowMask_smooth n k).comp position_smooth

/-- The native mask is supported in the one-mesh box. -/
theorem nativeMask_tsupport_subset {n : ℕ} (hn : 1 ≤ n) (k : Grid) :
    tsupport (nativeMask n k) ⊆ gridBox n k 1 := by
  refine closure_minimal ?_ (by
    simp only [gridBox, Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le
      (((continuous_apply j).comp position_smooth.continuous).sub continuous_const).abs
        continuous_const)
  intro q hq j
  have hx : position q ∈ tsupport (SquaredPartition.slowMask n k) := subset_closure hq
  have hj := SquaredPartition.slowMask_tsupport_subset hn k hx j (mem_univ _)
  change |position q j - SquaredPartition.nativeSpacing n * (k j : ℝ)| ≤
    1 * SquaredPartition.nativeSpacing n
  rw [one_mul, abs_le]
  constructor <;> linarith [hj.1, hj.2]

/-- Points of two boxes around the same cell are within the sum of their widths. -/
theorem gridBox_distance {n : ℕ} {k : Grid} {a b : ℝ} {q q₀ : Slow}
    (hq : q ∈ gridBox n k a) (h₀ : q₀ ∈ gridBox n k b) :
    ‖q - q₀‖ ≤ (a + b) * SquaredPartition.nativeSpacing n := by
  rw [← slow_position q, ← slow_position q₀]
  have h (j) : |position q j - position q₀ j| ≤ (a + b) * SquaredPartition.nativeSpacing n := by
    have ht := abs_sub_le (position q j)
      (SquaredPartition.nativeSpacing n * (k j : ℝ)) (position q₀ j)
    rw [abs_sub_comm (SquaredPartition.nativeSpacing n * (k j : ℝ))] at ht
    linarith [hq j, h₀ j]
  exact max_le (h 0) (max_le (h 1) (h 2))

/-- The labels whose closed mask support meets the active set `K`. -/
@[expose] noncomputable def ActiveLabel (K : Set Slow) :=
  {L : Label // 1 ≤ L.1 ∧ (K ∩ tsupport (nativeMask L.1 L.2)).Nonempty}

/-- The chosen representative of an active label. -/
noncomputable def representative (K : Set Slow) (L : ActiveLabel K) : Slow :=
  Classical.choose L.property.2

/-- The representative of an active label lies in the active set `K`. -/
theorem representative_mem (K : Set Slow) (L : ActiveLabel K) : representative K L ∈ K :=
  (Classical.choose_spec L.property.2).1

/-- The representative of an active label lies in the closed support of the label's native
mask. -/
theorem representative_mem_tsupport (K : Set Slow) (L : ActiveLabel K) :
    representative K L ∈ tsupport (nativeMask L.val.1 L.val.2) :=
  (Classical.choose_spec L.property.2).2

/-- The sharp bound furnished by a one-mesh support and a two-mesh pad. -/
theorem representative_enlarged_distance (K : Set Slow) (L : ActiveLabel K)
    {q : Slow} (hq : q ∈ gridBox L.val.1 L.val.2 2) :
    ‖q - representative K L‖ ≤ 3 / ChartScales.S L.val.1 ^ 3 := by
  have h₀ := nativeMask_tsupport_subset L.property.1 L.val.2 (representative_mem_tsupport K L)
  simpa only [show (2 : ℝ) + 1 = 3 by norm_num, SquaredPartition.nativeSpacing,
    div_eq_mul_inv] using gridBox_distance hq h₀

/-- The normalized slow point of a position at level `n`. -/
noncomputable def normalizedSlow (D : ℝ) (n : ℕ) (x : Position) : Slow :=
  slow (SquaredPartition.slowCoordinates D n x)

/-- The physical slot width is the scaled native spacing. -/
theorem width_eq_scaled_spacing (D : ℝ) (n : ℕ) (j : Fin 3) :
    SlotColoring.width D j n = ChartScales.Q n ^ SlotColoring.axisExponent D j *
      SquaredPartition.nativeSpacing n := by
  unfold SlotColoring.width
  rw [SlotColoring.spacing_eq_scaled_mesh]
  simp only [ChartScales.Q, SquaredPartition.nativeSpacing, ChartScales.S, one_div]

/-- The physical mask is the dyadic mask times the native mask at the
normalized point. -/
theorem physicalMask_nativeMask (D : ℝ) (L : Label) (q : ℝ) (x : Position) :
    PartitionedCovariance.mask D L q x = SquaredPartition.dyadicMask (L.1 : ℤ) q *
      nativeMask L.1 L.2 (normalizedSlow D L.1 x) := by rfl

/-- Every nonzero physical mask on the active set produces one of
the labels for which the representative was constructed. -/
theorem physicalMask_active (K : Set Slow) (D : ℝ) (L : Label)
    (hL : 1 ≤ L.1) {q : ℝ} {x : Position}
    (hx : normalizedSlow D L.1 x ∈ K) (hm : PartitionedCovariance.mask D L q x ≠ 0) :
    ∃ A : ActiveLabel K, A.val = L := by
  refine ⟨⟨L, hL, normalizedSlow D L.1 x, hx, ?_⟩, rfl⟩
  apply subset_closure
  rw [physicalMask_nativeMask] at hm
  exact (mul_ne_zero_iff.mp hm).2

/-- The mesh `3 / S n ^ 3` tends to zero. -/
theorem grid_mesh_tendsto_zero :
    Tendsto (fun n : ℕ ↦ 3 / ChartScales.S n ^ 3) atTop (𝓝 0) := by
  have hS : Tendsto (fun n : ℕ ↦ ChartScales.S n ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp PhaseEstimates.chart_S_tendsto_atTop
  have hi : Tendsto (fun n : ℕ ↦ (ChartScales.S n ^ 3)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    hS.inv_tendsto_atTop
  simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul (3 : ℝ)

/-! ## Reference frame and exact unstable-mode parameters -/

/-- The unit shear direction. -/
noncomputable def normalDirection (g : ℝ^2) : ℝ^2 := ‖g‖⁻¹ • g
/-- The unit direction orthogonal to the shear. -/
noncomputable def transverseDirection (g : ℝ^2) : ℝ^2 :=
  -MovingFrameODE.quarterTurn (normalDirection g)
/-- The coupling `2 F g₀ / ‖g‖`. -/
noncomputable def coupling (F : ℝ) (g : ℝ^2) : ℝ := 2 * F * normalDirection g 0
/-- The reference growth rate `λ₀`. -/
noncomputable def lambda0 (F : ℝ) (g : ℝ^2) : ℝ :=
  Real.sqrt (-(coupling F g) * (coupling F g + ‖g‖))
/-- The reference eigenvector slope `c₀ = λ₀ / coupling`. -/
noncomputable def c0 (F : ℝ) (g : ℝ^2) : ℝ := lambda0 F g / coupling F g

/-- Primitive strict shear conditions. The last inequality is the positive
opening of the unstable two-dimensional reference system. -/
structure ReferenceCone (F : ℝ) (g : ℝ^2) : Prop where
  /-- The reference frequency is positive. -/
  frequency_pos : 0 < F
  /-- The first component of the reference shear is negative. -/
  theta_neg : g 0 < 0
  /-- The reference cone has positive opening parameter. -/
  opening_pos : 0 < 2 * F * g 0 + ‖g‖ ^ 2

/-- The shear of the reference cone is nonzero. -/
theorem ReferenceCone.shear_ne_zero {F : ℝ} {g : ℝ^2} (h : ReferenceCone F g) : g ≠ 0 := by
  intro hg
  simpa [hg] using h.theta_neg

/-- In the shear coordinates of the paper, `a > 0` and `a²+b² > 2a`
give the reference cone. -/
theorem referenceCone_of_shear_coordinates {F a b : ℝ} (hF : 0 < F) (ha : 0 < a)
    (hv : 2 * a < a ^ 2 + b ^ 2) : ReferenceCone F (F • !₂[-a, b]) := by
  refine ⟨hF, ?_, ?_⟩
  · change F * -a < 0
    exact mul_neg_of_pos_of_neg hF (neg_neg_of_pos ha)
  · have hn := EuclideanSpace.norm_sq_fin_two (F • !₂[-a, b])
    change ‖F • !₂[-a, b]‖ ^ 2 = (F * -a) ^ 2 + (F * b) ^ 2 at hn
    change 0 < 2 * F * (F * -a) + ‖F • !₂[-a, b]‖ ^ 2
    rw [hn]
    nlinarith [mul_pos (sq_pos_of_pos hF) (sub_pos.mpr hv)]

/-- The shear direction of a nonzero shear has norm one. -/
theorem normalDirection_unit {g : ℝ^2} (hg : g ≠ 0) : ‖normalDirection g‖ = 1 := by
  simp only [normalDirection, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)

/-- The transverse direction of a nonzero shear has norm one. -/
theorem transverseDirection_unit {g : ℝ^2} (hg : g ≠ 0) : ‖transverseDirection g‖ = 1 := by
  rw [transverseDirection, norm_neg, PhaseEstimates.quarterTurn_norm, normalDirection_unit hg]

/-- A quarter turn takes the transverse direction to the shear direction. -/
theorem quarterTurn_transverseDirection (g : ℝ^2) :
    MovingFrameODE.quarterTurn (transverseDirection g) = normalDirection g := by
  rw [transverseDirection, map_neg, MovingFrameODE.quarterTurn_square, neg_neg]

/-- The transverse direction is orthogonal to the shear. -/
theorem transverseDirection_inner_shear (g : ℝ^2) :
    ⟪transverseDirection g, g⟫_ℝ = 0 := by
  rw [transverseDirection, normalDirection, map_smul, inner_neg_left, real_inner_smul_left,
    real_inner_comm, MovingFrameODE.inner_quarterTurn_self]
  ring

/-- The coupling in terms of the shear: `coupling F g = 2 F g₀ / ‖g‖`. -/
theorem coupling_eq (F : ℝ) (g : ℝ^2) : coupling F g = (2 * F * g 0) / ‖g‖ := by
  rw [coupling, show normalDirection g 0 =
      g 0 / ‖g‖ by simp [normalDirection, div_eq_mul_inv, mul_comm]]
  ring

/-- The coupling is negative in the reference cone. -/
theorem ReferenceCone.coupling_neg {F : ℝ} {g : ℝ^2} (h : ReferenceCone F g) :
    coupling F g < 0 := by
  rw [coupling_eq]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [h.frequency_pos]) h.theta_neg)
    (norm_pos_iff.mpr h.shear_ne_zero)

/-- Coupling plus shear norm is positive in the reference cone. -/
private theorem ReferenceCone.coupling_add_norm_pos {F : ℝ} {g : ℝ^2} (h : ReferenceCone F g) :
    0 < coupling F g + ‖g‖ := by
  have hg := norm_pos_iff.mpr h.shear_ne_zero
  have he : coupling F g + ‖g‖ = (2 * F * g 0 + ‖g‖ ^ 2) / ‖g‖ := by
    rw [coupling_eq]
    field_simp
  rw [he]
  exact div_pos h.opening_pos hg

private theorem ReferenceCone.lambda0_pos {F : ℝ} {g : ℝ^2} (h : ReferenceCone F g) :
    0 < lambda0 F g :=
  Real.sqrt_pos.mpr (mul_pos (neg_pos.mpr h.coupling_neg) h.coupling_add_norm_pos)

/-- In the reference cone, `λ₀ ^ 2 = -(coupling F g) * (coupling F g + ‖g‖)`. -/
theorem ReferenceCone.lambda0_sq {F : ℝ} {g : ℝ^2} (h : ReferenceCone F g) :
    lambda0 F g ^ 2 = -(coupling F g) * (coupling F g + ‖g‖) :=
  Real.sq_sqrt (mul_pos (neg_pos.mpr h.coupling_neg) h.coupling_add_norm_pos).le

/-- The slope `c₀` is negative in the reference cone. -/
theorem ReferenceCone.c0_neg {F : ℝ} {g : ℝ^2} (h : ReferenceCone F g) : c0 F g < 0 :=
  div_neg_of_pos_of_neg h.lambda0_pos h.coupling_neg

/-- In the reference cone, `λ₀ / c₀` is the coupling `2 F n₀`, with `n` the shear direction. -/
theorem ReferenceCone.lambda0_div_c0 {F : ℝ} {g : ℝ^2} (h : ReferenceCone F g) :
    lambda0 F g / c0 F g = 2 * F * normalDirection g 0 := by
  rw [c0, div_div_eq_mul_div, mul_div_cancel_left₀ _ h.lambda0_pos.ne']
  rfl

/-- The product `λ₀ c₀` in terms of the shear. -/
theorem ReferenceCone.lambda0_mul_c0 {F : ℝ} {g : ℝ^2} (h : ReferenceCone F g) :
    lambda0 F g * c0 F g = -(2 * F * normalDirection g 0 + ‖g‖) := by
  change lambda0 F g * (lambda0 F g / coupling F g) = -(coupling F g + ‖g‖)
  rw [← mul_div_assoc, ← pow_two, h.lambda0_sq]
  field_simp [h.coupling_neg.ne]

section Continuity

variable {X : Type*} [TopologicalSpace X] {K : Set X} {F : X → ℝ} {g : X → ℝ^2}

private theorem normalDirection_continuousOn (hg : ContinuousOn g K)
    (hne : ∀ q ∈ K, g q ≠ 0) : ContinuousOn (fun q ↦ normalDirection (g q)) K :=
  (hg.norm.inv₀ (fun q hq ↦ norm_ne_zero_iff.mpr (hne q hq))).smul hg

private theorem coupling_continuousOn (hF : ContinuousOn F K) (hg : ContinuousOn g K)
    (hne : ∀ q ∈ K, g q ≠ 0) : ContinuousOn (fun q ↦ coupling (F q) (g q)) K := by
  exact (continuousOn_const.mul hF).mul
    ((PiLp.continuous_apply 2 _ 0).comp_continuousOn (normalDirection_continuousOn hg hne))

private theorem lambda0_continuousOn (hF : ContinuousOn F K) (hg : ContinuousOn g K)
    (hne : ∀ q ∈ K, g q ≠ 0) : ContinuousOn (fun q ↦ lambda0 (F q) (g q)) K := by
  have hc := coupling_continuousOn hF hg hne
  exact (hc.neg.mul (hc.add hg.norm)).sqrt

/-- `c₀` is continuous in the slow point on the reference cone. -/
private theorem c0_continuousOn (hF : ContinuousOn F K) (hg : ContinuousOn g K)
    (hc : ∀ q ∈ K, ReferenceCone (F q) (g q)) : ContinuousOn (fun q ↦ c0 (F q) (g q)) K :=
  (lambda0_continuousOn hF hg (fun q hq ↦ (hc q hq).shear_ne_zero)).div
    (coupling_continuousOn hF hg (fun q hq ↦ (hc q hq).shear_ne_zero))
    (fun q hq ↦ (hc q hq).coupling_neg.ne)

end Continuity

/-- The nine reference scalars and reciprocals bounded by `ParameterBounds`. -/
private noncomputable def parameterScalars (F : Slow → ℝ) (g : Slow → ℝ^2) (q : Slow) : Fin 9 → ℝ :=
  ![q.1, F q, ‖g q‖, lambda0 (F q) (g q), c0 (F q) (g q),
    q.1⁻¹, ‖g q‖⁻¹, (lambda0 (F q) (g q))⁻¹, (c0 (F q) (g q))⁻¹]

/-- The same constant controls every representative parameter and reciprocal. -/
structure ParameterBounds (M R F : ℝ) (g : ℝ^2) : Prop where
  /-- The reference radius is at most the common parameter bound. -/
  radius : R ≤ M
  /-- The reference frequency has absolute value at most the parameter bound. -/
  frequency : |F| ≤ M
  /-- The reference shear norm is at most the common parameter bound. -/
  shear : ‖g‖ ≤ M
  /-- The reference growth rate is at most the common parameter bound. -/
  lambda : lambda0 F g ≤ M
  /-- The reference modal ratio has absolute value at most the parameter bound. -/
  ratio : |c0 F g| ≤ M
  /-- The reciprocal reference radius is at most the common parameter bound. -/
  radius_inv : R⁻¹ ≤ M
  /-- The reciprocal shear norm is at most the common parameter bound. -/
  shear_inv : ‖g‖⁻¹ ≤ M
  /-- The reciprocal reference growth rate is at most the parameter bound. -/
  lambda_inv : (lambda0 F g)⁻¹ ≤ M
  /-- The reciprocal absolute modal ratio is at most the parameter bound. -/
  ratio_inv : |c0 F g|⁻¹ ≤ M

/-- On a compact set one constant bounds all reference scalars. -/
theorem compact_parameter_bounds {K : Set Slow} (hK : IsCompact K)
    {F : Slow → ℝ} {g : Slow → ℝ^2} (hF : ContinuousOn F K) (hg : ContinuousOn g K)
    (hR : ∀ q ∈ K, 0 < q.1) (hc : ∀ q ∈ K, ReferenceCone (F q) (g q)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ q ∈ K, ParameterBounds M q.1 (F q) (g q) := by
  have hcont : ContinuousOn (parameterScalars F g) K := by
    have hn : ∀ q ∈ K, g q ≠ 0 := fun q hq ↦ (hc q hq).shear_ne_zero
    have hlam := lambda0_continuousOn hF hg hn
    have hc0 := c0_continuousOn hF hg hc
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact continuous_fst.continuousOn
    · exact hF
    · exact hg.norm
    · exact hlam
    · exact hc0
    · exact continuous_fst.continuousOn.inv₀ (fun q hq ↦ (hR q hq).ne')
    · exact hg.norm.inv₀ (fun q hq ↦ norm_ne_zero_iff.mpr (hn q hq))
    · exact hlam.inv₀ (fun q hq ↦ (hc q hq).lambda0_pos.ne')
    · exact hc0.inv₀ (fun q hq ↦ (hc q hq).c0_neg.ne)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max 1 B, le_max_left _ _, fun q hq ↦ ?_⟩
  have hb (i : Fin 9) : |parameterScalars F g q i| ≤ max 1 B := by
    exact (norm_le_pi_norm (parameterScalars F g q) i).trans
      ((hB q hq).trans (le_max_right _ _))
  have hgq : 0 < ‖g q‖ := norm_pos_iff.mpr (hc q hq).shear_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [parameterScalars, abs_of_pos (hR q hq)] using hb 0
  · simpa [parameterScalars] using hb 1
  · simpa [parameterScalars] using hb 2
  · simpa [parameterScalars, abs_of_pos (hc q hq).lambda0_pos] using hb 3
  · simpa [parameterScalars] using hb 4
  · simpa [parameterScalars, abs_of_pos (inv_pos.mpr (hR q hq))] using hb 5
  · simpa [parameterScalars, abs_of_pos (inv_pos.mpr hgq)] using hb 6
  · simpa [parameterScalars, abs_of_pos (inv_pos.mpr (hc q hq).lambda0_pos)] using hb 7
  · simpa [parameterScalars, abs_inv] using hb 8

/-- Parameter bounds are monotone in the constant. -/
theorem ParameterBounds.mono {M M' R F : ℝ} {g : ℝ^2}
    (h : ParameterBounds M R F g) (hMM' : M ≤ M') : ParameterBounds M' R F g :=
  ⟨h.radius.trans hMM', h.frequency.trans hMM', h.shear.trans hMM', h.lambda.trans hMM',
    h.ratio.trans hMM', h.radius_inv.trans hMM', h.shear_inv.trans hMM',
    h.lambda_inv.trans hMM', h.ratio_inv.trans hMM'⟩

/-- Parameter bounds give lower bounds `M⁻¹` on the positive parameters. -/
theorem ParameterBounds.positive_lower {M R F : ℝ} {g : ℝ^2}
    (h : ParameterBounds M R F g) (hR : 0 < R) (hc : ReferenceCone F g) :
    M⁻¹ ≤ R ∧ M⁻¹ ≤ ‖g‖ ∧ M⁻¹ ≤ lambda0 F g ∧ M⁻¹ ≤ |c0 F g| := by
  exact ⟨inv_le_of_inv_le₀ hR h.radius_inv,
    inv_le_of_inv_le₀ (norm_pos_iff.mpr hc.shear_ne_zero) h.shear_inv,
    inv_le_of_inv_le₀ hc.lambda0_pos h.lambda_inv,
    inv_le_of_inv_le₀ (abs_pos.mpr hc.c0_neg.ne) h.ratio_inv⟩

/-! ## A fixed compact set from the normalized similarity range -/

/-- Normalized active points, including the limiting time face `T = 0`. -/
@[expose] noncomputable def activeReference (h a b : ℝ) : Set Slow :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.2 ∧ ∃ q ∈ Icc (1 / 2 : ℝ) 2,
    SimilarityCoordinates.forwardScalar (2 * h) p.2.1 q = p.2.2 ∧
      p.1 ^ 2 / (2 * q) ∈ Icc a b}

/-- A closed box containing the normalized active points. -/
@[expose] noncomputable def referenceBox (a b : ℝ) : Set Slow :=
  Icc (Real.sqrt a) (2 * Real.sqrt b) ×ˢ (Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2)

/-- The closure of the normalized active points. -/
@[expose]
noncomputable def referenceCompact (h a b : ℝ) : Set Slow := closure (activeReference h a b)

/-- Normalized active points lie in the reference box. -/
theorem activeReference_subset_box {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) : activeReference h a b ⊆ referenceBox a b := by
  rintro p ⟨hR, hT, q, hq, he, hX⟩
  have hq0 : 0 < q := by linarith [hq.1]
  have hb : 0 < b := ha.trans_le hab
  have hp : 0 < q ^ (2 * h) := Real.rpow_pos_of_pos hq0 _
  have hfactor : q ^ (2 * h) * (q ^ (1 - 2 * h) - p.2.1 ^ 2) = p.2.2 := by
    rw [← SimilarityCoordinates.forwardScalar_factor hq0]
    exact he
  have hZ : p.2.1 ^ 2 ≤ q ^ (1 - 2 * h) := by nlinarith
  have hqpow : q ^ (1 - 2 * h) ≤ 2 := by
    calc
      q ^ (1 - 2 * h) ≤ (2 : ℝ) ^ (1 - 2 * h) :=
        Real.rpow_le_rpow hq0.le hq.2 (by linarith)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one _
  have hRlo := (le_div_iff₀ (show 0 < 2 * q by positivity)).mp hX.1
  have hRhi := (div_le_iff₀ (show 0 < 2 * q by positivity)).mp hX.2
  have hRlower : a ≤ p.1 ^ 2 := by nlinarith [hq.1]
  have hRupper : p.1 ^ 2 ≤ 4 * b := by nlinarith [hq.2]
  have hsa := Real.sq_sqrt ha.le
  have hsb := Real.sq_sqrt hb.le
  have hTq : p.2.2 ≤ q := by
    dsimp [SimilarityCoordinates.forwardScalar] at he
    nlinarith [sq_nonneg p.2.1]
  refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨hT, hTq.trans hq.2⟩⟩⟩
  · nlinarith [Real.sqrt_nonneg a]
  · nlinarith [Real.sqrt_nonneg b]
  · nlinarith
  · nlinarith

/-- For `0 ≤ h < 1 / 2` and `0 < a ≤ b`, the reference compact set lies in the closed box
`referenceBox a b`. -/
theorem referenceCompact_subset_box {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) : referenceCompact h a b ⊆ referenceBox a b :=
  closure_minimal (activeReference_subset_box hh hh1 ha hab)
    (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc))

/-- For `0 ≤ h < 1 / 2` and `0 < a ≤ b`, the reference compact set is compact. -/
theorem referenceCompact_isCompact {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) : IsCompact (referenceCompact h a b) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
    isClosed_closure (referenceCompact_subset_box hh hh1 ha hab)

/-- For `0 ≤ h < 1 / 2` and `0 < a ≤ b`, the points of the reference compact set have positive
radius. -/
theorem referenceCompact_radius_pos {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) {q : Slow} (hq : q ∈ referenceCompact h a b) : 0 < q.1 :=
  (Real.sqrt_pos.mpr ha).trans_le (referenceCompact_subset_box hh hh1 ha hab hq).1.1

/-- One explicit convex chart containing the whole normalized compact set. -/
@[expose] noncomputable def baseChart (a b : ℝ) : Set Slow :=
  Ioo (Real.sqrt a / 2) (2 * Real.sqrt b + 1) ×ˢ
    (Ioo (-3 : ℝ) 3 ×ˢ Ioo (-1 : ℝ) 3)

/-- The base chart is open. -/
theorem baseChart_open (a b : ℝ) : IsOpen (baseChart a b) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

/-- The reference compact set lies in the base chart. -/
theorem referenceCompact_subset_baseChart {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) : referenceCompact h a b ⊆ baseChart a b := by
  intro q hq
  obtain ⟨hR, hZ, hT⟩ := referenceCompact_subset_box hh hh1 ha hab hq
  have hsa := Real.sqrt_pos.mpr ha
  exact ⟨⟨by linarith [hR.1], by linarith [hR.2]⟩,
    ⟨⟨by linarith [hZ.1], by linarith [hZ.2]⟩,
      ⟨by linarith [hT.1], by linarith [hT.2]⟩⟩⟩

/-- The coordinates of the normalized slow point at level `n`: `x₀ / Qₙ ^ (1 / 2)`,
`x₁ / Qₙ ^ D` and `x₂ / Qₙ`. -/
theorem normalizedSlow_coordinates (D : ℝ) (n : ℕ) (x : Position) :
    normalizedSlow D n x =
      (x 0 / ChartScales.Q n ^ (1 / 2 : ℝ),
          (x 1 / ChartScales.Q n ^ D, x 2 / ChartScales.Q n)) := by
  simp [normalizedSlow, slow, SquaredPartition.slowCoordinates, SlotColoring.axisExponent]

/-- The physical similarity equation and the dyadic mask put every
active point into the same compact reference set, whatever its label. -/
theorem physicalMask_normalized_mem {h a b : ℝ} (L : Label) {q : ℝ} {x : Position}
    (hq : 0 < q) (hR : 0 ≤ x 0) (hT : 0 ≤ x 2)
    (he : SimilarityCoordinates.forwardScalar (2 * h) (x 1) q = x 2)
    (hX : x 0 ^ 2 / (2 * q) ∈ Icc a b)
    (hm : PartitionedCovariance.mask (CoordinateAlgebra.D h) L q x ≠ 0) :
    normalizedSlow (CoordinateAlgebra.D h) L.1 x ∈ referenceCompact h a b := by
  apply subset_closure
  have hQ := ChartScales.Q_pos L.1
  have hQp : 0 < ChartScales.Q L.1 ^ CoordinateAlgebra.D h := Real.rpow_pos_of_pos hQ _
  rw [physicalMask_nativeMask] at hm
  have hd : q ∈ support (SquaredPartition.dyadicMask (L.1 : ℤ)) := (mul_ne_zero_iff.mp hm).1
  rw [SquaredPartition.dyadicMask_support, SquaredPartition.integerQ_nat] at hd
  have hqn : q / ChartScales.Q L.1 ∈ Icc (1 / 2 : ℝ) 2 := by
    constructor
    · apply (le_div_iff₀ hQ).mpr
      linarith [hd.1]
    · exact (div_le_iff₀ hQ).mpr hd.2.le
  have hs := SimilarityHomogeneity.forwardScalar_scale hQ (div_pos hq hQ) (2 * h)
    (x 1 / ChartScales.Q L.1 ^ CoordinateAlgebra.D h)
  have hD : (1 - 2 * h) / 2 = CoordinateAlgebra.D h := by
    unfold CoordinateAlgebra.D
    ring
  rw [hD, mul_div_cancel₀ _ hQp.ne', mul_div_cancel₀ _ hQ.ne', he] at hs
  have hnormeq : SimilarityCoordinates.forwardScalar (2 * h)
      (x 1 / ChartScales.Q L.1 ^ CoordinateAlgebra.D h) (q / ChartScales.Q L.1) =
      x 2 / ChartScales.Q L.1 := by grind
  have hroot : (ChartScales.Q L.1 ^ (1 / 2 : ℝ)) ^ 2 = ChartScales.Q L.1 := by cas
  have hratio : (x 0 / ChartScales.Q L.1 ^ (1 / 2 : ℝ)) ^ 2 /
      (2 * (q / ChartScales.Q L.1)) = x 0 ^ 2 / (2 * q) := by grind
  rw [normalizedSlow_coordinates]
  refine ⟨div_nonneg hR (Real.rpow_pos_of_pos hQ _).le, div_nonneg hT hQ.le,
    q / ChartScales.Q L.1, hqn, hnormeq, ?_⟩
  simpa only [hratio] using hX

/-! ## One target-direction parameter, with uniform mixed-point slack -/

/-- The ratio of transverse to normal target components, scaled by `c₀`. -/
noncomputable def targetRatio (F : ℝ) (g T : ℝ^2) : ℝ :=
  |c0 F g * ⟪T, transverseDirection g⟫_ℝ / ⟪T, normalDirection g⟫_ℝ|

/-- `T` is a continuous target direction, including at zero-amplitude edges. -/
structure TargetCone (F : ℝ) (g T : ℝ^2) : Prop where
  /-- The target has strictly negative projection onto the reference normal. -/
  inward : ⟪T, normalDirection g⟫_ℝ < 0
  /-- The normalized target ratio is strictly smaller than one. -/
  ratio_lt_one : targetRatio F g T < 1

/-- The slope ratio `u / √(1 + u²)`. -/
noncomputable def slopeRatio (u : ℝ) : ℝ := u / Real.sqrt (1 + u ^ 2)

/-- A continuous positive diagonal on a compact set stays positive at
nearby pairs, with one distance independent of the base point. -/
private theorem compact_diagonal_positive {K : Set Slow} (hK : IsCompact K)
    {f : Slow × Slow → ℝ} (hf : ContinuousOn f (K ×ˢ K))
    (hpos : ∀ q ∈ K, 0 < f (q, q)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q₀ ∈ K, ∀ q ∈ K, dist q q₀ < δ → 0 < f (q₀, q) := by
  have hd : ContinuousOn (fun q ↦ f (q, q)) K :=
    hf.comp (continuous_id.prodMk continuous_id).continuousOn (fun _ hq ↦ ⟨hq, hq⟩)
  obtain ⟨m, hm, hmb⟩ := IsCompact.exists_forall_le' (a := (0 : ℝ)) hK hd hpos
  obtain ⟨δ, hδ, hb⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod hK).uniformContinuousOn_of_continuous hf)
    (m / 2) (half_pos hm)
  refine ⟨δ, hδ, fun q₀ h₀ q hq hdist ↦ ?_⟩
  have hp : dist (q₀, q) (q₀, q₀) < δ := by cas
  have hh := hb (q₀, q) ⟨h₀, hq⟩ (q₀, q₀) ⟨h₀, h₀⟩ hp
  rw [Real.dist_eq] at hh
  have hlo := (abs_lt.mp hh).1
  linarith [hmb q₀ h₀]

/-- The mixed-point cone has a positive margin uniform in both points,
with one slope parameter `u` strictly above the supremum of the ratios. -/
theorem compact_mixed_target_margin {K : Set Slow} (hK : IsCompact K)
    {F : Slow → ℝ} {g T : Slow → ℝ^2}
    (hF : ContinuousOn F K) (hg : ContinuousOn g K) (hT : ContinuousOn T K)
    (hc : ∀ q ∈ K, ReferenceCone (F q) (g q))
    (ht : ∀ q ∈ K, TargetCone (F q) (g q) (T q)) :
    ∃ u η δ : ℝ, 0 < u ∧ 0 < η ∧ 0 < δ ∧ ∀ q₀ ∈ K, ∀ q ∈ K, dist q q₀ < δ →
      ⟪T q, normalDirection (g q₀)⟫_ℝ ≤ -η ∧
      |c0 (F q₀) (g q₀) * ⟪T q, transverseDirection (g q₀)⟫_ℝ /
        ⟪T q, normalDirection (g q₀)⟫_ℝ| + η ≤ slopeRatio u := by
  have hn := normalDirection_continuousOn hg (fun q hq ↦ (hc q hq).shear_ne_zero)
  have hk : ContinuousOn (fun q ↦ transverseDirection (g q)) K :=
    (MovingFrameODE.quarterTurn.continuous.comp_continuousOn hn).neg
  have hc0 := c0_continuousOn hF hg hc
  obtain ⟨m, hm, hmb⟩ := IsCompact.exists_forall_le' (a := (0 : ℝ)) hK (hT.inner hn).fun_neg
    (fun q hq ↦ neg_pos.mpr (ht q hq).inward)
  obtain ⟨e, he, heb⟩ := IsCompact.exists_forall_le' (a := (0 : ℝ)) hK
    (continuousOn_const.fun_sub ((hc0.mul (hT.inner hk)).div (hT.inner hn)
      (fun q hq ↦ (ht q hq).inward.ne)).abs)
    (fun q hq ↦ sub_pos.mpr (ht q hq).ratio_lt_one)
  set r := max 0 (1 - e)
  obtain ⟨u, hu, hur⟩ : ∃ u : ℝ, 0 < u ∧ r < slopeRatio u := by
    have hr : 0 ≤ r := le_max_left _ _
    have hr1 : r < 1 := max_lt one_pos (by linarith)
    have hsq : 0 < 1 - r ^ 2 := by nlinarith
    let u := (Real.sqrt (1 - r ^ 2))⁻¹
    have hu : 0 < u := inv_pos.mpr (Real.sqrt_pos.mpr hsq)
    have hp : u ^ 2 * (1 - r ^ 2) = 1 := by grind
    have hroot : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsquare : (r * Real.sqrt (1 + u ^ 2)) ^ 2 < u ^ 2 := by cas
    refine ⟨u, hu, (lt_div_iff₀ hroot).mpr ?_⟩
    by_contra! hn
    have hbad := pow_le_pow_left₀ hu.le hn 2
    linarith
  set s := slopeRatio u
  have h₁ {V : Type} [TopologicalSpace V] {f : Slow → V} (hf : ContinuousOn f K) :
      ContinuousOn (fun z : Slow × Slow ↦ f z.1) (K ×ˢ K) :=
    hf.comp continuous_fst.continuousOn (fun _ hq ↦ hq.1)
  have ha : ContinuousOn (fun z : Slow × Slow ↦ -⟪T z.2, normalDirection (g z.1)⟫_ℝ) (K ×ˢ K) :=
    ((hT.comp continuous_snd.continuousOn (fun _ ↦ And.right)).inner (h₁ hn)).neg
  have hb : ContinuousOn (fun z : Slow × Slow ↦ (s + r) / 2 * -⟪T z.2, normalDirection (g z.1)⟫_ℝ -
      |c0 (F z.1) (g z.1) * ⟪T z.2, transverseDirection (g z.1)⟫_ℝ|) (K ×ˢ K) :=
    (continuousOn_const.mul ha).sub
      ((h₁ hc0).mul ((hT.comp continuous_snd.continuousOn (fun _ ↦ And.right)).inner (h₁ hk))).abs
  have ha' : ContinuousOn (fun z : Slow × Slow ↦ -⟪T z.2, normalDirection (g z.1)⟫_ℝ - m / 2)
      (K ×ˢ K) := ha.sub continuousOn_const
  obtain ⟨δ₁, hδ₁, hpa⟩ := compact_diagonal_positive hK ha' (fun q hq ↦ by linarith [hmb q hq])
  obtain ⟨δ₂, hδ₂, hpb⟩ := compact_diagonal_positive hK hb (fun q hq ↦ by
    have hin := (ht q hq).inward
    have hr : |c0 (F q) (g q) * ⟪T q, transverseDirection (g q)⟫_ℝ| ≤
        r * -⟪T q, normalDirection (g q)⟫_ℝ := by
      have he := heb q hq
      simp only [Pi.mul_apply, Pi.div_apply, abs_div, abs_of_neg hin] at he
      exact (div_le_iff₀ (neg_pos.mpr hin)).mp (by linarith [le_max_right 0 (1 - e)])
    nlinarith [mul_pos (sub_pos.mpr hur) (neg_pos.mpr hin)])
  let η := min (m / 2) ((s - r) / 2)
  refine ⟨u, η, min δ₁ δ₂, hu, lt_min (half_pos hm) (half_pos (sub_pos.mpr hur)),
    lt_min hδ₁ hδ₂, fun q₀ h₀ q hq hd ↦ ?_⟩
  have ha := hpa q₀ h₀ q hq (hd.trans_le (min_le_left _ _))
  have hb := hpb q₀ h₀ q hq (hd.trans_le (min_le_right _ _))
  dsimp only at ha hb
  have hneg : ⟪T q, normalDirection (g q₀)⟫_ℝ < 0 := by linarith
  refine ⟨by linarith [min_le_left (m / 2) ((s - r) / 2)], ?_⟩
  rw [abs_div, abs_of_neg hneg]
  have hlt : |c0 (F q₀) (g q₀) * ⟪T q, transverseDirection (g q₀)⟫_ℝ| /
      -⟪T q, normalDirection (g q₀)⟫_ℝ < (s + r) / 2 :=
    (div_lt_iff₀ (neg_pos.mpr hneg)).mpr (by linarith)
  linarith [min_le_right (m / 2) ((s - r) / 2)]

/-- The target cone is invariant under positive scaling. -/
theorem TargetCone.pos_smul {F : ℝ} {g T : ℝ^2} (h : TargetCone F g T)
    {a : ℝ} (ha : 0 < a) : TargetCone F g (a • T) := by
  refine ⟨?_, ?_⟩
  · rw [real_inner_smul_left]
    exact mul_neg_of_pos_of_neg ha h.inward
  · have hr := h.ratio_lt_one
    unfold targetRatio at hr ⊢
    rwa [real_inner_smul_left, real_inner_smul_left, mul_left_comm, mul_div_mul_left _ _ ha.ne']

end NavierStokes.PrimaryRepresentatives
