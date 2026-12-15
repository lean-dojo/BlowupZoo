import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ModePairing

/-!
# Using the integral formula on the operator domain

## Motivation
Which vorticities allowed in the four fields of Lemma 2.3 can use the canonical integral?

## The idea
Both radial regimes of the elliptic weight are covered by the decaying weight. The source is
continuous on the open quadrant by the Poisson equation, even with the Hölder switch off.

## Main results
* `abs_weighted_source_le_velocityControl_ratio` (all): the local source envelope.
* `weightedNorm_elliptic_lt_top_of_velocityControl` (all): no finite-energy premise.
* `VelocityModeParameters.integralApproximation_apply_of_control` (all): the integral formula
  for all three source weights under the stream, global control and (5.66) hypotheses.
* `VelocityApproximation.HasModes.approx_eq_of_energy` (all): agreement of the supplied and
  constructed approximations where the supplied functionals are identified by (4.65).

## Relations
Uses `integralApproximation_apply_of_elliptic` and `IsHalfPlaneStream.poisson`.

## What stays open
A different approximation specified only on the finite-energy class need not agree here.
-/

open MeasureTheory Set
open scoped ENNReal
namespace Boussinesq.BoundaryBlowup

/-- Every source weight of Lemma 2.3 is positive in the open quadrant. -/
theorem velocityNormWeight_pos (k : Fin 3) {y : ℝ^2} (hy : y ∈ quadrant) :
    0 < velocityNormWeight k y := by
  fin_cases k
  · exact decayWeight_pos 0 hy
  · exact (decayWeight_pos 0 hy).trans_le (decayWeight_le_growWeight 0 y)
  · have h := IncompressibleFlow.norm_pos_of_mem_quadrant hy
    change 0 < ellipticWeight y; unfold ellipticWeight; positivity

/-- The sup part of finite velocity control bounds the source on its actual pointwise domain. -/
theorem abs_mul_le_velocityControl {γ : Fin 2 → ℝ} {s : ℝ≥0∞} {φ ω : ℝ^2 → ℝ}
    {D₀ D₁ : Set (ℝ^2)} {y : ℝ^2} (hy : y ∈ D₀)
    (hV : velocityControl γ s φ ω D₀ D₁ < ⊤) :
    |ω y * φ y| ≤ (velocityControl γ s φ ω D₀ D₁).toReal := by
  have hv : ‖ω y * φ y‖ₑ ≤ supNormOn D₀ (fun u ↦ ω u * φ u) :=
    le_iSup₂ (f := fun u (_ : u ∈ D₀) ↦ ‖ω u * φ u‖ₑ) y hy
  have h := (hv.trans (le_max_left ..)).trans (ENNReal.ofReal_toReal hV.ne).ge
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h

/-- Transfer the pointwise source bound to a nonnegative weight `w`. In a translated
commutator the resulting envelope is `V w/φ`, evaluated at the translated point. -/
theorem abs_weighted_source_le_velocityControl_ratio {γ : Fin 2 → ℝ} {s : ℝ≥0∞}
    {φ ω : ℝ^2 → ℝ} {D₀ D₁ : Set (ℝ^2)} {y : ℝ^2} (hy : y ∈ D₀)
    (hV : velocityControl γ s φ ω D₀ D₁ < ⊤) (hp : 0 < φ y) {w : ℝ} (hw : 0 ≤ w) :
    |ω y * w| ≤ (velocityControl γ s φ ω D₀ D₁).toReal * (w / φ y) := by
  have h := abs_mul_le_velocityControl hy hV
  rw [abs_mul, abs_of_pos hp] at h
  rw [abs_mul, abs_of_nonneg hw, ← mul_div_assoc, le_div_iff₀ hp, mul_right_comm]
  exact mul_le_mul_of_nonneg_right h hw

/-- Finiteness in any source norm of (2.19) gives finite elliptic norm: at small radius use the
most singular decaying power and at large radius use its half-power term. -/
theorem weightedNorm_elliptic_lt_top_of_velocityControl {ω : ℝ^2 → ℝ} {k : Fin 3}
    {γ : Fin 2 → ℝ} {s : ℝ≥0∞} {D : Set (ℝ^2)}
    (hc : velocityControl γ s (velocityNormWeight k) ω quadrant D < ⊤) :
    weightedNorm ω ellipticWeight < ⊤ := by
  let C : ℝ := 1 + 1 / (3 / 5)
  have hC : 1 ≤ C := by norm_num [C]
  let N := weightedNorm ω (velocityNormWeight k)
  have hN : N < ⊤ := lt_of_le_of_lt (le_max_left ..) hc
  refine lt_of_le_of_lt (b := ENNReal.ofReal (C * N.toReal)) (iSup₂_le fun y hy ↦ ?_)
    ENNReal.ofReal_lt_top
  have hr := IncompressibleFlow.norm_pos_of_mem_quadrant hy
  have he : 0 ≤ ellipticWeight y := by unfold ellipticWeight; positivity
  have hdec : ellipticWeight y ≤ C * decayWeight 0 y := by
    have hrad : ‖y‖ ^ (-2 : ℝ) ≤ ‖y‖ ^ (-(12/5) : ℝ) + ‖y‖ ^ (-(1/2) : ℝ) := by
      rcases le_total ‖y‖ 1 with h | h
      · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge hr h (by norm_num))
          (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity)
          (Real.rpow_le_rpow_of_exponent_le h (by norm_num))
    have h := mul_le_mul_of_nonneg_left hrad (Real.rpow_nonneg (abs_nonneg (y 0)) (-(1/2) : ℝ))
    rw [decayWeight_zero_expand]
    unfold ellipticWeight; dsimp [C]
    nlinarith [mul_nonneg (Real.rpow_nonneg (abs_nonneg (y 0)) (-(1/2) : ℝ))
      (Real.rpow_nonneg hr.le (-(12/5) : ℝ)), Real.rpow_nonneg hr.le (-(1/6) : ℝ)]
  have hw : ellipticWeight y ≤ C * |velocityNormWeight k y| := by
    fin_cases k
    · exact hdec.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (zero_le_one.trans hC))
    · exact hdec.trans (mul_le_mul_of_nonneg_left ((decayWeight_le_growWeight 0 y).trans
        (le_abs_self _)) (zero_le_one.trans hC))
    · exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hC)
  have hb := (enorm_le_weightedNorm (f := ω) (ρ := velocityNormWeight k) hy).trans
    (ENNReal.ofReal_toReal hN.ne).ge
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, abs_mul] at hb
  rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg he]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans ((mul_left_comm _ _ _).le.trans
    (mul_le_mul_of_nonneg_left hb (zero_le_one.trans hC)))

/-- In the open quadrant the vorticity is continuous, since it is the Laplacian of a C² stream. -/
theorem IsHalfPlaneStream.continuousOn_source {ω ψ : ℝ^2 → ℝ} (hψ : IsHalfPlaneStream ω ψ) :
    ContinuousOn ω quadrant := by
  have hlap : ContinuousOn (fun y ↦ -PDE.laplacian ψ y) quadrant := by
    unfold PDE.laplacian
    have hreg {y : ℝ^2} (hy : y ∈ quadrant) := hψ.contDiffOn.contDiffAt
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy.2)
    exact (continuousOn_finsetSum _ fun i _ y hy ↦ (PDE.contDiffAt_partialDeriv 0
      (PDE.contDiffAt_partialDeriv 1 (hreg hy) i) i).continuousAt.continuousWithinAt).neg
  exact hlap.congr fun y hy ↦ (hψ.poisson y hy.2).symm

/-- Each mode product is integrable under its (5.66) budget on the whole operator domain. -/
theorem VelocityModeParameters.integrableOn_mul_kernel_of_control (p : VelocityModeParameters)
    (i : Fin p.rank)
    {ω ψ : ℝ^2 → ℝ} (hψ : IsHalfPlaneStream ω ψ) {k : Fin 3} {γ : Fin 2 → ℝ}
    {s : ℝ≥0∞} {D : Set (ℝ^2)}
    (hc : velocityControl γ s (velocityNormWeight k) ω quadrant D < ⊤)
    {c : ℝ} (hb : ∫⁻ y in quadrant, ENNReal.ofReal (|p.kernel i y| / functionalWeight y) ≤
      ENNReal.ofReal c) : IntegrableOn (fun y ↦ ω y * p.kernel i y) quadrant := by
  exact p.integrableOn_mul_kernel_of_elliptic i
    (hψ.continuousOn_source.aestronglyMeasurable isOpen_quadrant.measurableSet)
    (weightedNorm_elliptic_lt_top_of_velocityControl hc) hb

/-- Under (5.66), the finite-rank summand of (4.50) is the mode integral for a stream in any
of the three control norms, without a finite-energy assumption on its vorticity. -/
theorem VelocityModeParameters.integralApproximation_apply_of_control (p : VelocityModeParameters)
    {ω ψ : ℝ^2 → ℝ} (hψ : IsHalfPlaneStream ω ψ) {k : Fin 3} {γ : Fin 2 → ℝ}
    {s : ℝ≥0∞} {D : Set (ℝ^2)}
    (hc : velocityControl γ s (velocityNormWeight k) ω quadrant D < ⊤)
    {c : Fin p.rank → ℝ} (hb : ∀ i, ∫⁻ y in quadrant,
      ENNReal.ofReal (|p.kernel i y| / functionalWeight y) ≤ ENNReal.ofReal (c i))
    (component : VelocityComponent) (x : ℝ^2) : p.integralApproximation.approx ω component x =
      ∫ y in quadrant, ω y * ∑ i, p.kernel i y * p.mode i component x :=
  p.integralApproximation_apply (fun i ↦ p.integrableOn_mul_kernel_of_control i hψ hc (hb i)) _ _

/-- The supplied and constructed approximations agree on each finite-energy source on which
the supplied functionals equal their integrals. H3 supplies this identification for odd sources. -/
theorem VelocityApproximation.HasModes.approx_eq_of_energy {A : VelocityApproximation}
    {p : VelocityModeParameters} (hm : A.HasModes p) {ω : ℝ^2 → ℝ}
    (hf : energy₃ ⟨ω, 0, 0⟩ < ⊤)
    (hid : ∀ i, A.functional i ω = ∫ y in quadrant, ω y * A.kernel i y)
    {c : Fin A.rank → ℝ} (hb : ∀ i, ∫⁻ y in quadrant,
      ENNReal.ofReal (|A.kernel i y| / functionalWeight y) ≤ ENNReal.ofReal (c i))
    (component : VelocityComponent) (x : ℝ^2) :
    A.approx ω component x = p.integralApproximation.approx ω component x := by
  let e := finCongr hm.rank_eq
  apply (Finset.sum_congr rfl fun i _ ↦ ?_).trans ((e.sum_comp fun j ↦
    p.integralApproximation.functional j ω * p.mode j component x))
  have h := hb i
  rw [hm.kernel_eq] at h
  rw [hid, hm.kernel_eq, hm.mode_eq, p.integralApproximation_functional_of_energy (e i) h hf]
  rfl

end Boussinesq.BoundaryBlowup
