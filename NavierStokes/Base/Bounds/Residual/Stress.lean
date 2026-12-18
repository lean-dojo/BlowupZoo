/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base.Bounds.Residual.Rates
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Stress rates of the summed slow base

Section 5.4 sums the coefficient tuples of Proposition 5.3 with cutoffs, and the residual of
the summed base is the cylindrical divergence of an annular stress, as in (5.41), plus a
remainder. Along a physical approach to the axis, the profile derivatives, the radial powers
`(2 E) ^ c` and the stress operator lose a fixed power of the chart variable per derivative,
so the difference between the summed stress and the stress of an uncut prefix has a finite jet
rate. These rates feed the residual bound (5.36) of Lemma 5.4.

## Main definitions

* `stressForce`: the tangential stress operator applied to angular and axial stresses.
* `baseStressForce`, `prefixStressForce`: the stress force of the summed base and of an uncut
  prefix.
* `baseResidual`: the residual of the summed base beyond its stress force.
* `FiniteIdentities`: the exact residual identity for every uncut prefix.

## Main results

* `stress_prefix_rate`: the rate of the summed stress force minus the prefix stress force. The
  derivative of a profile tail has a finite jet rate, and the stress operator loses `1 + M`
  powers in that rate.
* `navierStokesResidual_eq_baseStressForce_add_baseResidual`: the residual splits as stress force
  plus base residual.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 5.4: the stress part of the residual bound (5.36); Proposition 5.5: the residual identity
  (5.41).
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.BaseResidual

open SlowBorelBase

section ProfileDerivatives

open ProblemStatement DiagonalResidual

/-- The derivative of a profile in the chart direction `v`. -/
noncomputable def profileDerivative (v : Chart) (F : Chart → ℝ) (p : Chart) : ℝ :=
  fderiv ℝ F p v

/-- The chart derivative of a profile, read at the profile point of `z`. -/
noncomputable def cartesianDerivative (v : Chart) (F : Chart → ℝ) (z : SpaceTime) : ℝ :=
  profileDerivative v F (AxisymmetricFields.profilePoint z.1 z.2)

/-- Directional derivatives of smooth profiles are smooth. -/
private theorem profileDerivative_smooth {F : Chart → ℝ} (hF : ContDiffOn ℝ ∞ F profilePast)
    (v : Chart) : ContDiffOn ℝ ∞ (profileDerivative v F) profilePast :=
  (hF.fderiv_of_isOpen profilePast_isOpen (by simp)).clm_apply contDiffOn_const

/-- The Cartesian directional derivative of a smooth profile is smooth before time `1`. -/
private theorem cartesianDerivative_smooth {F : Chart → ℝ} (hF : ContDiffOn ℝ ∞ F profilePast)
    (v : Chart) : ContDiffOn ℝ ∞ (cartesianDerivative v F) past :=
  (profileDerivative_smooth hF v).comp AxisymmetricFields.contDiff_profilePoint.contDiffOn
    (fun _ hz ↦ ⟨hz.1, mem_univ _⟩)

/-- On a compact set near the axis, the `m`-th jet of a Cartesian derivative of the profile
remainder beyond the uncut prefix of length `J` is bounded by
`C * q ^ (h * (J + 1) + b - 2 * (m + 1))`. -/
private theorem derivative_fixed_prefix_bound {a : ℕ → ℕ} {h : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2)
    {f : ℕ → Inner → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j)) (lo hi b : ℝ)
    (ha : AdmissibleScales h f (innerBox lo hi) a)
    {K : Set SpaceTime} (hK : IsCompact K) (v : Chart) (J m : ℕ) (hm : m + 1 ≤ J + 3) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ z ∈ K, z.1 < 1 →
      (cartesianChart h z).1 < δ → (cartesianChart h z).2.1 ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ m (cartesianDerivative v
        (fun p ↦ physicalProfile a h b f p - physicalUncutPrefix h b f J p)) z‖ ≤
          C * (cartesianChart h z).1 ^ (h * (J + 1) + b - 2 * (m + 1)) := by
  obtain ⟨δ, C, hδ, hC, hb⟩ := powered_fixed_prefix_bound hh hh1 hf lo hi b ha J (m + 1) hm
  simp only [Nat.cast_add, Nat.cast_one] at hb
  obtain ⟨D, hD, hDb⟩ := profilePoint_jet_bound (V := ℝ) hK m
  let L := ContinuousLinearMap.apply ℝ ℝ v
  let B := 1 + ‖L‖ * C
  refine ⟨δ, (m.factorial : ℝ) * B * D ^ m, hδ, by positivity, ?_⟩
  intro z hz ht hq hX
  let F : Chart → ℝ := fun p ↦ physicalProfile a h b f p - physicalUncutPrefix h b f J p
  have hF : ContDiffOn ℝ ∞ F profilePast := by
    intro p hp
    exact ((physicalProfile_smoothAt ha.strictMono hh hh1 hf b hp.1).sub
      (physicalUncutPrefix_smoothAt hh hh1 hf b J hp.1)).contDiffWithinAt
  have hp : AxisymmetricFields.profilePoint z.1 z.2 ∈ profilePast := ⟨ht, mem_univ _⟩
  have hc := hDb (profileDerivative v F) (fun p hp ↦ (profileDerivative_smooth hF v).contDiffAt
      (profilePast_isOpen.mem_nhds ⟨hp, mem_univ _⟩)) z hz ht
    (B * (cartesianChart h z).1 ^ (h * (J + 1) + b - 2 * (m + 1)))
    (fun i hi ↦ by
      calc
        _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ (i + 1) F (AxisymmetricFields.profilePoint z.1 z.2)‖ :=
          ResidualStability.norm_jet_linear_map_fderiv L profilePast_isOpen hF hp i
        _ ≤ ‖L‖ * (C * (cartesianChart h z).1 ^ (h * (J + 1) + b - 2 * (m + 1))) :=
          mul_le_mul_of_nonneg_left (hb (i + 1) (by omega) _ ht hq hX) (norm_nonneg L)
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
            (Real.rpow_nonneg (physicalChart_positive hh hh1 ht).le _))
  exact hc.trans_eq (by ring)

/-- The derivative of the tail beyond the uncut prefix of length `J` has finite rate
`h * (J + 1) + b - 2 * (M + 1)`. -/
private theorem derivative_prefix_rate {l : Filter SpaceTime} {a : ℕ → ℕ} {h lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h lo hi)
    {f : ℕ → Inner → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j)) (b : ℝ)
    (ha : AdmissibleScales h f (innerBox lo hi) a)
    (v : Chart) (J M : ℕ) (hM : M + 1 ≤ J + 3) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (cartesianDerivative v (fun p ↦ physicalProfile a h b f p - physicalUncutPrefix h b f J p))
      M (h * (J + 1) + b - 2 * (M + 1)) := by
  have hq := A.positive_small hh hh1
  apply finiteJetRate_of_jetRate (hq.mono (fun _ hx ↦ hx.1))
  intro m hm
  obtain ⟨δ, C, hδ, hC, hb⟩ := derivative_fixed_prefix_bound hh hh1 hf lo hi b ha A.compact v
    J m (by omega)
  have hr : JetRate l (fun z ↦ (cartesianChart h z).1)
      (cartesianDerivative v (fun p ↦ physicalProfile a h b f p - physicalUncutPrefix h b f J p))
      m (h * (J + 1) + b - 2 * (m + 1)) := by
    refine ⟨C, hC.le, ?_⟩
    filter_upwards [A.in_carrier, A.past, A.radial, A.small hδ] with z hz ht hX hsmall
    exact hb z hz ht hsmall hX
  apply hr.weaken hq
  have hmR : (m : ℝ) ≤ M := by exact_mod_cast hm
  linarith

end ProfileDerivatives

section AnnularFactors

open ProblemStatement DiagonalResidual

/-- Space-time points before time `1` off the axis. -/
noncomputable def annularPast : Set SpaceTime :=
  {z | z.1 < 1 ∧ 0 < AxisymmetricFields.radialEnergy z.2}

/-- The annular past is open. -/
theorem annularPast_isOpen : IsOpen annularPast :=
  (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt continuous_const
      ((AxisymmetricFields.contDiff_radialEnergy (n := ∞)).continuous.comp continuous_snd))

/-- The annular past lies in the past. -/
private theorem annularPast_subset : annularPast ⊆ past := fun _ hz ↦ ⟨hz.1, mem_univ _⟩

/-- A physical approach with `lo > 0` eventually stays off the axis. -/
private theorem PhysicalApproach.in_annularPast {l : Filter SpaceTime} {h lo hi : ℝ}
    (A : PhysicalApproach l h lo hi) (hh : 0 < h) (hh1 : h < 1 / 2) (hlo : 0 < lo) :
    ∀ᶠ z in l, z ∈ annularPast := by
  filter_upwards [A.past, A.radial] with z ht hX
  refine ⟨ht, ?_⟩
  have hq := physicalChart_positive hh hh1 (p := AxisymmetricFields.profilePoint z.1 z.2) ht
  have hx : 0 < (cartesianChart h z).2.1 := hlo.trans_le hX.1
  change 0 < (AxisymmetricFields.profilePoint z.1 z.2).2.1
  rw [← SlowExpansionResidual.q_mul_X hh hh1 ht]
  exact mul_pos hq hx

/-- The radial power `(2 E)^c`, where `E = (x² + y²)/2`. -/
noncomputable def radialPower (c : ℝ) (z : SpaceTime) : ℝ :=
  (2 * AxisymmetricFields.radialEnergy z.2) ^ c

/-- The radial power is smooth off the axis. -/
private theorem radialPower_smooth (c : ℝ) : ContDiffOn ℝ ∞ (radialPower c) annularPast := by
  intro z hz
  exact ((contDiffAt_const.mul (AxisymmetricFields.contDiff_radialEnergy.contDiffAt.comp z
    contDiffAt_snd)).rpow_const_of_ne (show 2 * AxisymmetricFields.radialEnergy z.2 ≠ 0 by
      have := hz.2; positivity)).contDiffWithinAt

/-- The radial power has finite jet rate `c - M` along a physical approach off the axis. -/
private theorem radialPower_rate {l : Filter SpaceTime} {h lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h lo hi) (hlo : 0 < lo)
    (c : ℝ) (M : ℕ) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1) (radialPower c) M (c - M) := by
  let U : Set Inner := {w | 0 < w.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hKU : innerBox lo hi ⊆ U := fun w hw ↦ hlo.trans_le hw.1.1
  have hf : ContDiffOn ℝ ∞ (fun w : Inner ↦ (2 * w.1) ^ c) U := by
    intro w hw
    have hwpos : 0 < w.1 := hw
    exact ((contDiffAt_const.mul contDiffAt_fst).rpow_const_of_ne
      (mul_ne_zero (by norm_num) hwpos.ne')).contDiffWithinAt
  have hq := A.positive_small hh hh1
  have hr : FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (cartesianMonomial h c (fun w ↦ (2 * w.1) ^ c)) M (c - M) := by
    apply finiteJetRate_of_jetRate (hq.mono (fun _ hz ↦ hz.1))
    intro m hm
    obtain ⟨C, hC, hb⟩ := cartesian_monomial_bound_on hh hh1 hU (innerBox_isCompact lo hi)
      hKU hf c lo hi A.compact m
    have hr : JetRate l (fun z ↦ (cartesianChart h z).1)
        (cartesianMonomial h c (fun w ↦ (2 * w.1) ^ c)) m (c - m) := by
      refine ⟨C, hC.le, ?_⟩
      filter_upwards [A.in_carrier, A.past, A.radial, hq] with z hz ht hX hqz
      exact hb z hz ht hqz.2 hX (physicalChart_inner_mem hh hh1 ht hX)
    exact hr.weaken hq (sub_le_sub_left (by exact_mod_cast hm) c)
  apply finiteRate_congr_on hr annularPast_isOpen (A.in_annularPast hh hh1 hlo)
  intro z hz
  -- Before time `1`, the radial power is the Cartesian monomial of `(2X)^c`.
  have hq := SimilarityProfile.q_pos hh hh1 (p := AxisymmetricFields.profilePoint z.1 z.2) hz.1
  have hX : 0 ≤ (cartesianChart h z).2.1 :=
    div_nonneg (AxisymmetricFields.radialEnergy_nonneg z.2) hq.le
  have hs := SlowExpansionResidual.q_mul_X hh hh1
    (p := AxisymmetricFields.profilePoint z.1 z.2) hz.1
  change SimilarityProfile.q h (AxisymmetricFields.profilePoint z.1 z.2) ^ c *
      (2 * (cartesianChart h z).2.1) ^ c = (2 * (AxisymmetricFields.profilePoint z.1 z.2).2.1) ^ c
  rw [← hs, mul_left_comm 2]
  exact (Real.mul_rpow hq.le (by positivity)).symm

end AnnularFactors

section StressOperator

open ProblemStatement DiagonalResidual

/-- The tangential radial stress operator. -/
noncomputable def stressForce (theta axial : Chart → ℝ) (z : SpaceTime) : ℝ^3 :=
  SlowResidualMatching.tangentialStressForce theta axial z.1 z.2

/-- A chart profile read at the profile point of `z`. -/
noncomputable def liftProfile (F : Chart → ℝ) (z : SpaceTime) : ℝ :=
  F (AxisymmetricFields.profilePoint z.1 z.2)

/-- The scalar coefficient of the angular stress force. -/
noncomputable def stressAngularScalar (theta : Chart → ℝ) (z : SpaceTime) : ℝ :=
  -2 * (cartesianDerivative (0, (1, 0)) theta z +
    2 * radialPower (-1) z * liftProfile theta z)

/-- The scalar coefficient of the axial stress force. -/
noncomputable def stressAxialScalar (axial : Chart → ℝ) (z : SpaceTime) : ℝ :=
  -(radialPower (1 / 2) z * cartesianDerivative (0, (1, 0)) axial z +
    radialPower (-(1 / 2)) z * liftProfile axial z)

/-- The lift of a smooth profile is smooth before time `1`. -/
private theorem liftProfile_smooth {F : Chart → ℝ} (hF : ContDiffOn ℝ ∞ F profilePast) :
    ContDiffOn ℝ ∞ (liftProfile F) past :=
  hF.comp AxisymmetricFields.contDiff_profilePoint.contDiffOn (fun _ hz ↦ ⟨hz.1, mem_univ _⟩)

/-- Off the axis, the stress force is the potential of its two scalar coefficients. -/
private theorem stressForce_eq_scalars (theta axial : Chart → ℝ) {z : SpaceTime}
    (hs : 0 < AxisymmetricFields.radialEnergy z.2) :
    stressForce theta axial z =
      potentialFromScalars (stressAngularScalar theta) (stressAxialScalar axial) z := by
  let r := Real.sqrt (2 * AxisymmetricFields.radialEnergy z.2)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hr2 : r ^ 2 = 2 * AxisymmetricFields.radialEnergy z.2 := Real.sq_sqrt (by positivity)
  have hp : radialPower (1 / 2) z = r := (Real.sqrt_eq_rpow _).symm
  have hn : radialPower (-(1 / 2)) z = r⁻¹ := by
    unfold radialPower
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  have hm : radialPower (-1) z = (r ^ 2)⁻¹ := by
    rw [radialPower, Real.rpow_neg_one, hr2]
  ext i
  fin_cases i <;>
    simp only [stressForce, SlowResidualMatching.tangentialStressForce,
        LeadingStress.radialDivergence, stressAngularScalar, stressAxialScalar,
        potentialFromScalars, hp, hn, hm, cartesianDerivative, profileDerivative, liftProfile,
        SimilarityProfile.partialS, AxisymmetricResidual.pack, AxisymmetricFields.profilePoint,
        coordinateVector, PiLp.single_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Fin.zero_eta, Fin.isValue, ↓reduceIte, one_mul, mul_one]
  all_goals norm_num [Fin.ext_iff]
  all_goals dsimp only [r] at hr hr2 ⊢
  all_goals simp only [Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)] at hr hr2 ⊢
  all_goals field_simp [hr]

/-- The two scalar coefficients of the stress force of smooth stresses are smooth off the axis. -/
private theorem stressScalars_smooth {theta axial : Chart → ℝ}
    (ht : ContDiffOn ℝ ∞ theta profilePast) (ha : ContDiffOn ℝ ∞ axial profilePast) :
    ContDiffOn ℝ ∞ (stressAngularScalar theta) annularPast ∧
      ContDiffOn ℝ ∞ (stressAxialScalar axial) annularPast :=
  ⟨contDiffOn_const.mul (((cartesianDerivative_smooth ht (0, (1, 0))).mono annularPast_subset).add
      ((contDiffOn_const.mul (radialPower_smooth (-1))).mul
        ((liftProfile_smooth ht).mono annularPast_subset))),
    (((radialPower_smooth (1 / 2)).mul
      ((cartesianDerivative_smooth ha (0, (1, 0))).mono annularPast_subset)).add
      ((radialPower_smooth (-(1 / 2))).mul ((liftProfile_smooth ha).mono annularPast_subset))).neg⟩

/-- The stress force of smooth stresses is smooth off the axis. -/
theorem stressForce_smooth {theta axial : Chart → ℝ}
    (ht : ContDiffOn ℝ ∞ theta profilePast) (ha : ContDiffOn ℝ ∞ axial profilePast) :
    ContDiffOn ℝ ∞ (stressForce theta axial) annularPast := by
  obtain ⟨hs0, hs1⟩ := stressScalars_smooth ht ha
  apply (potentialFromScalars_smooth hs0 hs1).congr
  intro z hz
  exact stressForce_eq_scalars theta axial hz.2

/-- The stress force of a difference of differentiable stresses is the difference of the stress
forces. -/
private theorem stressForce_sub {theta axial theta' axial' : Chart → ℝ} {z : SpaceTime}
    (ht : DifferentiableAt ℝ theta (AxisymmetricFields.profilePoint z.1 z.2))
    (ha : DifferentiableAt ℝ axial (AxisymmetricFields.profilePoint z.1 z.2))
    (ht' : DifferentiableAt ℝ theta' (AxisymmetricFields.profilePoint z.1 z.2))
    (ha' : DifferentiableAt ℝ axial' (AxisymmetricFields.profilePoint z.1 z.2)) :
    stressForce (fun p ↦ theta p - theta' p) (fun p ↦ axial p - axial' p) z =
      stressForce theta axial z - stressForce theta' axial' z := by
  ext i
  fin_cases i <;>
    simp [stressForce, SlowResidualMatching.tangentialStressForce, LeadingStress.radialDivergence,
      SimilarityProfile.partialS, fderiv_fun_sub ht ht', fderiv_fun_sub ha ha',
      AxisymmetricResidual.pack, coordinateVector] <;> ring

/-- A constant multiple keeps the finite jet rate. -/
theorem scalarConst_rate {l : Filter SpaceTime} {q : SpaceTime → ℝ}
    {F : SpaceTime → ℝ} {U : Set SpaceTime} {M : ℕ} {r : ℝ}
    (hF : FiniteJetRate l q F M r) (hU : IsOpen U) (hlU : ∀ᶠ z in l, z ∈ U)
    (hs : ContDiffOn ℝ ∞ F U) (c : ℝ) :
    FiniteJetRate l q (fun z ↦ c * F z) M r :=
  finiteRate_linear hF hU hlU hs (c • ContinuousLinearMap.id ℝ ℝ)

/-- If the stresses and their radial derivatives have finite rate `r`, the stress force has
finite rate `r - 1 - M`. -/
private theorem stressForce_rate {l : Filter SpaceTime} {h lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h lo hi) (hlo : 0 < lo)
    {theta axial : Chart → ℝ} (ht : ContDiffOn ℝ ∞ theta profilePast)
    (ha : ContDiffOn ℝ ∞ axial profilePast) (M : ℕ) (r : ℝ)
    (htv : FiniteJetRate l (fun z ↦ (cartesianChart h z).1) (liftProfile theta) M r)
    (hav : FiniteJetRate l (fun z ↦ (cartesianChart h z).1) (liftProfile axial) M r)
    (htd : FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (cartesianDerivative (0, (1, 0)) theta) M r)
    (had : FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (cartesianDerivative (0, (1, 0)) axial) M r) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1) (stressForce theta axial)
      M (r - 1 - M) := by
  have hq := A.positive_small hh hh1
  have hq0 := hq.mono (fun _ hx ↦ hx.1)
  have hU := annularPast_isOpen
  have hlU := A.in_annularPast hh hh1 hlo
  have hts := (liftProfile_smooth ht).mono annularPast_subset
  have has := (liftProfile_smooth ha).mono annularPast_subset
  have htds := (cartesianDerivative_smooth ht (0, (1, 0))).mono annularPast_subset
  have hads := (cartesianDerivative_smooth ha (0, (1, 0))).mono annularPast_subset
  have hr0 := radialPower_rate hh hh1 A hlo (-1) M
  have hrp := finiteRate_weaken (radialPower_rate hh hh1 A hlo (1 / 2) M) hq
    (show -1 - (M : ℝ) ≤ 1 / 2 - M by linarith)
  have hrn := finiteRate_weaken (radialPower_rate hh hh1 A hlo (-(1 / 2)) M) hq
    (show -1 - (M : ℝ) ≤ -(1 / 2) - M by linarith)
  have hpt := finiteRate_bilinear hr0 htv hU hlU hq0 (radialPower_smooth (-1)) hts
    (ContinuousLinearMap.mul ℝ ℝ)
  have hpa := finiteRate_bilinear hrp had hU hlU hq0 (radialPower_smooth (1 / 2)) hads
    (ContinuousLinearMap.mul ℝ ℝ)
  have hqa := finiteRate_bilinear hrn hav hU hlU hq0 (radialPower_smooth (-(1 / 2))) has
    (ContinuousLinearMap.mul ℝ ℝ)
  have hexp : -1 - (M : ℝ) + r = r - 1 - M := by ring
  rw [hexp] at hpt hpa hqa
  have hpt2 := scalarConst_rate hpt hU hlU ((radialPower_smooth (-1)).mul hts) 2
  have hdt := finiteRate_weaken htd hq (show r - 1 - M ≤ r by
    have := Nat.cast_nonneg (α := ℝ) M; linarith)
  have hs0 := scalarConst_rate (finiteRate_add hdt hpt2 hU hlU htds
    (contDiffOn_const.mul ((radialPower_smooth (-1)).mul hts))) hU hlU
    (htds.add (contDiffOn_const.mul ((radialPower_smooth (-1)).mul hts))) (-2)
  have hs1 := scalarConst_rate (finiteRate_add hpa hqa hU hlU
    ((radialPower_smooth (1 / 2)).mul hads) ((radialPower_smooth (-(1 / 2))).mul has)) hU hlU
    (((radialPower_smooth (1 / 2)).mul hads).add ((radialPower_smooth (-(1 / 2))).mul has)) (-1)
  obtain ⟨hsc0, hsc1⟩ := stressScalars_smooth ht ha
  have hs0' : FiniteJetRate l (fun z ↦ (cartesianChart h z).1) (stressAngularScalar theta)
      M (r - 1 - M) := by
        convert! hs0 using 1
        funext z
        change -2 * (_ + 2 * radialPower (-1) z * liftProfile theta z) = -2 * (_ + 2 * (_ * _))
        ring
  have hs1' : FiniteJetRate l (fun z ↦ (cartesianChart h z).1) (stressAxialScalar axial)
      M (r - 1 - M) := by
    simp only [neg_one_mul] at hs1 ⊢
    exact hs1
  have hb := potentialFromScalars_rate hU hlU hq0 A.compact A.in_carrier hsc0 hsc1 hs0' hs1'
  apply finiteRate_congr_on hb hU hlU
  intro z hz
  exact (stressForce_eq_scalars theta axial hz.2).symm

end StressOperator

section StressPrefix

open ProblemStatement DiagonalResidual

/-- The angular stress of the uncut prefix of length `J`. -/
noncomputable def prefixStressTheta (J : ℕ) (h C : ℝ) (d : Coefficients) : Chart → ℝ :=
  physicalUncutPrefix h (-CoordinateAlgebra.A h - 1 / 2) (bundleComponent C d 3) J

/-- The axial stress of the uncut prefix of length `J`. -/
noncomputable def prefixStressAxial (J : ℕ) (h C : ℝ) (d : Coefficients) : Chart → ℝ :=
  physicalUncutPrefix h (-CoordinateAlgebra.A h - 1 / 2) (bundleComponent C d 4) J

/-- The stress force of the summed base. -/
noncomputable def baseStressForce (a : ℕ → ℕ) (h C : ℝ) (d : Coefficients) : VelocityField :=
  stressForce (baseStressTheta a h C d) (baseStressAxial a h C d)

/-- The stress force of the uncut prefix of length `J`. -/
noncomputable def prefixStressForce (J : ℕ) (h C : ℝ) (d : Coefficients) : VelocityField :=
  stressForce (prefixStressTheta J h C d) (prefixStressAxial J h C d)

/-- An uncut physical prefix of smooth coefficients is smooth. -/
private theorem prefixProfile_smooth {h b : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {f : ℕ → Inner → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j)) (J : ℕ) :
    ContDiffOn ℝ ∞ (physicalUncutPrefix h b f J) profilePast :=
  fun _p hp ↦ (physicalUncutPrefix_smoothAt hh hh1 hf b J hp.1).contDiffWithinAt

/-- The base stress force is smooth off the axis. -/
theorem baseStressForce_smooth {a : ℕ → ℕ} (ha : StrictMono a) {h : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d : Coefficients} (hd : SmoothCoefficients d) (C : ℝ) :
    ContDiffOn ℝ ∞ (baseStressForce a h C d) annularPast :=
  stressForce_smooth (physicalProfile_smoothOn ha hh hh1 (bundleComponent_smooth hd C 3) _)
    (physicalProfile_smoothOn ha hh hh1 (bundleComponent_smooth hd C 4) _)

/-- The prefix stress force is smooth off the axis. -/
theorem prefixStressForce_smooth {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {d : Coefficients} (hd : SmoothCoefficients d) (J : ℕ) (C : ℝ) :
    ContDiffOn ℝ ∞ (prefixStressForce J h C d) annularPast :=
  stressForce_smooth (prefixProfile_smooth hh hh1 (bundleComponent_smooth hd C 3) J)
    (prefixProfile_smooth hh hh1 (bundleComponent_smooth hd C 4) J)

/-- The summed stress force minus the stress force of the uncut prefix of length `J` has finite
rate `h * (J + 1) - A h - 1 / 2 - 3 * (M + 1)`. -/
theorem stress_prefix_rate {l : Filter SpaceTime} {a : ℕ → ℕ} {h C lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h lo hi) (hlo : 0 < lo)
    {d : Coefficients} (hd : SmoothCoefficients d)
    (ha : AdmissibleScales h (coefficientBundle C d) (innerBox lo hi) a)
    (J M : ℕ) (hM : M + 1 ≤ J + 3) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ baseStressForce a h C d z - prefixStressForce J h C d z)
      M (h * (J + 1) - CoordinateAlgebra.A h - 1 / 2 - 3 * (M + 1)) := by
  let b := -CoordinateAlgebra.A h - 1 / 2
  let ft := bundleComponent C d 3
  let fa := bundleComponent C d 4
  let T : Chart → ℝ := fun p ↦ physicalProfile a h b ft p - physicalUncutPrefix h b ft J p
  let Z : Chart → ℝ := fun p ↦ physicalProfile a h b fa p - physicalUncutPrefix h b fa J p
  have hts : ContDiffOn ℝ ∞ T profilePast :=
    (physicalProfile_smoothOn ha.strictMono hh hh1 (bundleComponent_smooth hd C 3) b).sub
      (prefixProfile_smooth hh hh1 (bundleComponent_smooth hd C 3) J)
  have hzs : ContDiffOn ℝ ∞ Z profilePast :=
    (physicalProfile_smoothOn ha.strictMono hh hh1 (bundleComponent_smooth hd C 4) b).sub
      (prefixProfile_smooth hh hh1 (bundleComponent_smooth hd C 4) J)
  have hq := A.positive_small hh hh1
  have ht0 := cartesian_prefix_finiteJetRate hh hh1 A (bundleComponent_smooth hd C 3) b
    (admissible_component hd ha 3) J M (by omega)
  have hz0 := cartesian_prefix_finiteJetRate hh hh1 A (bundleComponent_smooth hd C 4) b
    (admissible_component hd ha 4) J M (by omega)
  have ht1 := derivative_prefix_rate hh hh1 A (bundleComponent_smooth hd C 3) b
    (admissible_component hd ha 3) (0, (1, 0)) J M hM
  have hz1 := derivative_prefix_rate hh hh1 A (bundleComponent_smooth hd C 4) b
    (admissible_component hd ha 4) (0, (1, 0)) J M hM
  have hr := stressForce_rate hh hh1 A hlo hts hzs M (h * (J + 1) + b - 2 * (M + 1))
    (finiteRate_weaken ht0 hq (by linarith)) (finiteRate_weaken hz0 hq (by linarith)) ht1 hz1
  have he : h * (J + 1) + b - 2 * ((M : ℝ) + 1) - 1 - M =
      h * (J + 1) - CoordinateAlgebra.A h - 1 / 2 - 3 * (M + 1) := by dsimp [b]; ring
  rw [he] at hr
  apply finiteRate_congr_on hr annularPast_isOpen (A.in_annularPast hh hh1 hlo)
  intro z hz
  apply stressForce_sub
  · exact (physicalProfile_smoothAt ha.strictMono hh hh1 (bundleComponent_smooth hd C 3) b
      (p := AxisymmetricFields.profilePoint z.1 z.2) hz.1).differentiableAt (by simp)
  · exact (physicalProfile_smoothAt ha.strictMono hh hh1 (bundleComponent_smooth hd C 4) b
      (p := AxisymmetricFields.profilePoint z.1 z.2) hz.1).differentiableAt (by simp)
  · exact (physicalUncutPrefix_smoothAt hh hh1 (bundleComponent_smooth hd C 3) b J
      (p := AxisymmetricFields.profilePoint z.1 z.2) hz.1).differentiableAt (by simp)
  · exact (physicalUncutPrefix_smoothAt hh hh1 (bundleComponent_smooth hd C 4) b J
      (p := AxisymmetricFields.profilePoint z.1 z.2) hz.1).differentiableAt (by simp)

end StressPrefix

section FiniteTailRates

open ProblemStatement DiagonalResidual SlowExpansionResidual SlowResidualMatching

/-- Points before time `1` whose inner chart point lies in `U`. -/
noncomputable def chartedDomain (h : ℝ) (U : Set Inner) : Set SpaceTime :=
  {z | z.1 < 1 ∧ (cartesianChart h z).2 ∈ U}

/-- The charted domain of an open set is open. -/
theorem chartedDomain_isOpen {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {U : Set Inner} (hU : IsOpen U) : IsOpen (chartedDomain h U) :=
  (SimilarityProfile.isOpen_physicalDomain hh hh1 hU).preimage
    (AxisymmetricFields.contDiff_profilePoint (n := ∞)).continuous

/-- A physical approach eventually enters the charted domain of any neighborhood of its box. -/
theorem PhysicalApproach.in_chartedDomain {l : Filter SpaceTime} {h lo hi : ℝ}
    (A : PhysicalApproach l h lo hi) (hh : 0 < h) (hh1 : h < 1 / 2)
    {U : Set Inner} (hU : innerBox lo hi ⊆ U) :
    ∀ᶠ z in l, z ∈ chartedDomain h U := by
  filter_upwards [A.past, A.radial] with z ht hX
  exact ⟨ht, hU (physicalChart_inner_mem hh hh1 ht hX)⟩

/-- A Cartesian monomial of a smooth profile is smooth on the charted domain. -/
theorem monomial_smoothOn {h b : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {U : Set Inner} (hU : IsOpen U) {f : Inner → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (cartesianMonomial h b f) (chartedDomain h U) := by
  intro z hz
  exact (cartesianMonomial_smoothAt hh hh1 hz.1
    (hf.contDiffAt (hU.mem_nhds hz.2))).contDiffWithinAt

/-- A finite sum of Cartesian monomials with weights at least `bmin` has finite rate `bmin - M`. -/
theorem finset_monomial_rate {l : Filter SpaceTime} {h lo hi : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h lo hi)
    {U : Set Inner} (hU : IsOpen U) (hKU : innerBox lo hi ⊆ U)
    {ι : Type*} (s : Finset ι) (f : ι → Inner → ℝ) (b : ι → ℝ) (bmin : ℝ)
    (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) U) (hmin : ∀ i ∈ s, bmin ≤ b i) (M : ℕ) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ ∑ i ∈ s, cartesianMonomial h (b i) (f i) z) M (bmin - M) := by
  classical
  have hq := A.positive_small hh hh1
  apply finiteJetRate_of_jetRate (hq.mono (fun _ hz ↦ hz.1))
  intro m hm
  obtain ⟨C, hC, hb⟩ := cartesian_finite_monomials_bound hh hh1 hU
    (innerBox_isCompact lo hi) hKU (fun i : s ↦ f i) (fun i ↦ hf i i.property)
    (fun i ↦ b i) bmin lo hi (fun i ↦ hmin i i.property) A.compact m
  have hr : JetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ ∑ i : s, cartesianMonomial h (b i) (f i) z) m (bmin - m) := by
    refine ⟨C, hC.le, ?_⟩
    filter_upwards [A.in_carrier, A.past, A.radial, hq] with z hz ht hX hqz
    exact hb z hz ht hqz.2 hX (physicalChart_inner_mem hh hh1 ht hX)
  have he : (fun z ↦ ∑ i : s, cartesianMonomial h (b i) (f i) z) =
      (fun z ↦ ∑ i ∈ s, cartesianMonomial h (b i) (f i) z) := by
    funext z
    exact Finset.sum_coe_sort s (fun i : ι ↦ cartesianMonomial h (b i) (f i) z)
  rw [he] at hr
  exact hr.weaken hq (sub_le_sub_left (by exact_mod_cast hm) bmin)

/-- The radial vector `(x, y, 0)`. -/
noncomputable def radialVector (z : SpaceTime) : ℝ^3 :=
  z.2 0 • coordinateVector 0 + z.2 1 • coordinateVector 1

/-- The angular vector `(-y, x, 0)`. -/
noncomputable def angularVector (z : SpaceTime) : ℝ^3 :=
  -z.2 1 • coordinateVector 0 + z.2 0 • coordinateVector 1

/-- The radial vector is smooth. -/
theorem radialVector_smooth : ContDiff ℝ ∞ radialVector :=
  (((AxisymmetricFields.projection 0).contDiff.comp contDiff_snd).smul contDiff_const).add
    (((AxisymmetricFields.projection 1).contDiff.comp contDiff_snd).smul contDiff_const)

/-- The angular vector is smooth. -/
theorem angularVector_smooth : ContDiff ℝ ∞ angularVector :=
  ((((AxisymmetricFields.projection 1).contDiff.comp contDiff_snd).neg).smul contDiff_const).add
    (((AxisymmetricFields.projection 0).contDiff.comp contDiff_snd).smul contDiff_const)

/-- The field `R (x, y, 0) + A (-y, x, 0) + Z e_z`. -/
noncomputable def assembleComponents (R A Z : SpaceTime → ℝ) (z : SpaceTime) : ℝ^3 :=
  R z • radialVector z + A z • angularVector z + Z z • coordinateVector 2

/-- The assembled field in Cartesian components. -/
theorem assembleComponents_eq_pack (R A Z : SpaceTime → ℝ) (z : SpaceTime) :
    assembleComponents R A Z z =
      AxisymmetricResidual.pack (z.2 0 * R z - z.2 1 * A z)
        (z.2 1 * R z + z.2 0 * A z) (Z z) := by
  ext i
  fin_cases i <;> simp [assembleComponents, radialVector, angularVector,
    AxisymmetricResidual.pack, coordinateVector] <;> ring

/-- The assembled field inherits a common finite rate from its three components. -/
theorem assembleComponents_rate {l : Filter SpaceTime} {q : SpaceTime → ℝ}
    {U B : Set SpaceTime} (hU : IsOpen U) (hlU : ∀ᶠ z in l, z ∈ U)
    (hB : IsCompact B) (hlB : ∀ᶠ z in l, z ∈ B) (hq : ∀ᶠ z in l, 0 < q z)
    {R A Z : SpaceTime → ℝ} (hR : ContDiffOn ℝ ∞ R U) (hA : ContDiffOn ℝ ∞ A U)
    (hZ : ContDiffOn ℝ ∞ Z U) {M : ℕ} {r : ℝ}
    (hrR : FiniteJetRate l q R M r) (hrA : FiniteJetRate l q A M r)
    (hrZ : FiniteJetRate l q Z M r) : FiniteJetRate l q (assembleComponents R A Z) M r := by
  have hr := finiteRate_bilinear hrR (finiteRate_compact (q := q) radialVector_smooth hB hlB M)
    hU hlU hq hR radialVector_smooth.contDiffOn (ContinuousLinearMap.lsmul ℝ ℝ)
  have ha := finiteRate_bilinear hrA (finiteRate_compact (q := q) angularVector_smooth hB hlB M)
    hU hlU hq hA angularVector_smooth.contDiffOn (ContinuousLinearMap.lsmul ℝ ℝ)
  simp only [add_zero] at hr ha
  have hz := finiteRate_linear hrZ hU hlU hZ (basisInjection 2)
  exact finiteRate_add (finiteRate_add hr ha hU hlU (hR.smul radialVector_smooth.contDiffOn)
    (hA.smul angularVector_smooth.contDiffOn)) hz hU hlU
      ((hR.smul radialVector_smooth.contDiffOn).add (hA.smul angularVector_smooth.contDiffOn))
      (hZ.smul contDiffOn_const)

/-- The transport tail as a space-time field. -/
noncomputable def transportTailField (N : ℕ) (h e α : ℝ)
    (v u f : ℕ → Inner → ℝ) (z : SpaceTime) : ℝ :=
  transportTail N (cartesianChart h z).1 h e α v u f (cartesianChart h z).2

/-- The radial pressure tail divided by `2E`, as a space-time field. -/
noncomputable def radialTailField (N : ℕ) (h C : ℝ) (f : SlowProfiles) (z : SpaceTime) : ℝ :=
  pressureTail N (cartesianChart h z).1 h C f (cartesianChart h z).2 /
    (2 * AxisymmetricFields.radialEnergy z.2)

/-- The transport tail field is a finite sum of Cartesian monomials. -/
theorem transportTailField_eq (N : ℕ) (h e α : ℝ) (v u f : ℕ → Inner → ℝ) :
    transportTailField N h e α v u f =
      (fun z ↦ ∑ i ∈ transportIndices N,
        cartesianMonomial h (transportPower N h e i) (transportTerm N h e α v u f i) z) := by
  funext z
  exact transportTail_eq_finite_monomials N (cartesianChart h z).1 h e α v u f
      (cartesianChart h z).2

end FiniteTailRates

section TruncationRate

open ProblemStatement DiagonalResidual SlowExpansionResidual SlowResidualMatching

/-- The radial tail as a finite sum of Cartesian monomials. -/
noncomputable def radialTailExpression (N : ℕ) (h C : ℝ) (f : SlowProfiles) (z : SpaceTime) : ℝ :=
  ∑ i ∈ pressureIndices N, cartesianMonomial h (pressurePower N h i - 1)
    (fun w ↦ pressureTerm N h C f i w / (2 * w.1)) z

/-- Off the axis, the monomial expression equals the radial tail field. -/
theorem radialTailExpression_eq {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (N : ℕ) (C : ℝ) (f : SlowProfiles) {z : SpaceTime} (hz : z ∈ annularPast) :
    radialTailExpression N h C f z = radialTailField N h C f z :=
  (radialTail_eq_finite_monomials hh hh1 N C f hz.1 hz.2).symm

end TruncationRate

section NonlinearAssembly

open ProblemStatement DiagonalResidual ResidualStability SlowExpansionResidual

/-- The residual of the summed base beyond its stress force. -/
noncomputable def baseResidual (a : ℕ → ℕ) (h C : ℝ) (d : Coefficients) (z : SpaceTime) : ℝ^3 :=
  navierStokesResidual (baseVelocity a h C d) (basePressure a h C d) z.1 z.2 -
    baseStressForce a h C d z

/-- The Navier–Stokes residual splits as stress force plus base residual. -/
theorem navierStokesResidual_eq_baseStressForce_add_baseResidual (a : ℕ → ℕ) (h C : ℝ)
    (d : Coefficients) (z : SpaceTime) :
    navierStokesResidual (baseVelocity a h C d) (basePressure a h C d) z.1 z.2 =
      baseStressForce a h C d z + baseResidual a h C d z := by
  unfold baseResidual
  abel

/-- The base pressure is smooth before time `1`. -/
theorem basePressure_smooth {a : ℕ → ℕ} (ha : StrictMono a) {h : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {d : Coefficients} (hd : SmoothCoefficients d) (C : ℝ) :
    ContDiffOn ℝ ∞ (basePressure a h C d) past :=
  cartesianProfile_smooth ha hh hh1 (bundleComponent_smooth hd C 2)

/-- The prefix pressure is smooth before time `1`. -/
theorem prefixPressure_smooth {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {d : Coefficients} (hd : SmoothCoefficients d) (J : ℕ) (C : ℝ) :
    ContDiffOn ℝ ∞ (prefixPressure J h C d) past :=
  cartesianUncutPrefix_smooth hh hh1 (bundleComponent_smooth hd C 2) J

/-- Negation keeps the jet rate. -/
theorem jetRate_neg {l : Filter SpaceTime} {q : SpaceTime → ℝ} {F : SpaceTime → ℝ^3}
    {m : ℕ} {r : ℝ} (hF : JetRate l q F m r) : JetRate l q (fun z ↦ -F z) m r := by
  obtain ⟨C, hC, hb⟩ := hF
  exact ⟨C, hC, hb.mono (fun z hz ↦ by simpa only [norm_jet_neg] using hz)⟩

/-- For every uncut prefix, the Navier–Stokes residual off the axis is the prefix stress force
plus the truncation residual. -/
def FiniteIdentities (h C : ℝ) (d : Coefficients) (f : SlowProfiles) : Prop :=
  ∀ J : ℕ, ∀ z ∈ annularPast,
    navierStokesResidual (prefixVelocity J h C d) (prefixPressure J h C d) z.1 z.2 =
      prefixStressForce J h C d z + truncationResidual J h C f z.1 z.2

end NonlinearAssembly

end NavierStokes.BaseResidual
