/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.SpecialFunctions.Sqrt

public import NavierStokes.Analysis.Smooth.Families.Loop
public import NavierStokes.Profiles.Uniform.Cone
import NavierStokes.Analysis.Parametric.Rephase
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.Field.Periodic

/-!
# Construction of the admissible-cone loop

The loop is built by the variance construction of Lemma C.1, which Lemma 4.11 uses. Shear
vectors are written as `v (1, t) / (1 + t^2)` with ratio `t` of mean `t_s = m` and speed `v > 2`.
Near `v_s = a (1 + t_s^2) ≤ 2` the speed is raised by `ρ = ζ_L(v_s)^2 (v_* - v_s)` with
`v_* = 2 + δ_L/2`, as in (C.9), and the tilt `poissonTilt`, which takes the place of the family
(C.5), has the variance `ρ / a` required in (C.10). The cutoff `ζ_L` equals one below `2 + δ_L/8`
and vanishes above `2 + δ_L/4`, so the loop is constant wherever `v_s` stays above that level. A
change of phase (4.37) gives the loop period one and mean `(a, a t_s)`, which is (C.1).
Compactness turns the strict cone inequalities into the uniform margin (C.2), and the boundary
collars of (C.3) come from the region where the cutoff vanishes. The predicate `InAdmissibleCone`
is the admissible stress cone of Lemma 4.5 written in the coordinates `(A, C) = (a_L, -b_L)`.

## Main definitions

* `constructedA`, `constructedC`: the two coordinates of the loop for fixed data.
* `InAdmissibleCone`: the admissible stress cone in loop coordinates.
* `FamilyChoices`: the constants fixed once for a compact family.
* `familyA`, `familyC`: the loop coordinates of a continuous family.

## Main results

* `constructed_admissibleCone`: the constructed loop lies in the admissible cone.
* `exists_family_choices`: the constants of `FamilyChoices` exist on compact sets.
* `family_pointwise_properties`: period one, mean `(a, a m)` and the cone on `K`.
* `family_joint_contDiffOn`: the family is jointly smooth on `a > 0`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma C.1 and the proof of Lemma 4.11: the loop with (C.1) to (C.3), built by (C.9) and the
  variance requirement (C.10), with the Poisson tilt in place of (C.5), and the change of phase
  (4.37).
-/

public section

namespace NavierStokes.TrueConeLoop

noncomputable section

open Set Filter MeasureTheory
open SmoothLoop LoopMoments ConeAlgebra
open scoped ContDiff Topology Interval

/-- The speed `2 + δ/8` below which the cutoff `ζ_L` equals one. -/
def lowSpeed (δ : ℝ) : ℝ := 2 + δ / 8
/-- The speed `2 + δ/4` above which the cutoff `ζ_L` vanishes. -/
def highSpeed (δ : ℝ) : ℝ := 2 + δ / 4
/-- The target speed `v_* = 2 + δ/2` of (C.9). -/
def targetSpeed (δ : ℝ) : ℝ := 2 + δ / 2

/-- The smooth cutoff `ζ_L` of (C.9), equal to one below `lowSpeed δ` and zero above `highSpeed δ`.
-/
def speedCutoff (δ v : ℝ) : ℝ :=
  1 - Real.smoothTransition ((v - lowSpeed δ) / (δ / 8))

/-- The speed cutoff takes values in `[0, 1]`. -/
private theorem speedCutoff_mem_Icc (δ v : ℝ) : speedCutoff δ v ∈ Icc (0 : ℝ) 1 := by
  have hlo := Real.smoothTransition.nonneg ((v - lowSpeed δ) / (δ / 8))
  have hhi := Real.smoothTransition.le_one ((v - lowSpeed δ) / (δ / 8))
  unfold speedCutoff
  constructor <;> linarith

/-- The speed cutoff equals one at speeds at most `lowSpeed δ`. -/
private theorem speedCutoff_one (δ v : ℝ) (hδ : 0 < δ) (hv : v ≤ lowSpeed δ) :
    speedCutoff δ v = 1 := by
  have harg : (v - lowSpeed δ) / (δ / 8) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (by positivity)
  simp only [speedCutoff, Real.smoothTransition.zero_of_nonpos harg, sub_zero]

/-- The speed cutoff vanishes at speeds at least `highSpeed δ`. -/
private theorem speedCutoff_zero (δ v : ℝ) (hδ : 0 < δ) (hv : highSpeed δ ≤ v) :
    speedCutoff δ v = 0 := by
  have harg : 1 ≤ (v - lowSpeed δ) / (δ / 8) := by
    apply (le_div_iff₀ (by positivity : 0 < δ / 8)).mpr
    dsimp [lowSpeed, highSpeed] at *
    linarith
  simp only [speedCutoff, Real.smoothTransition.one_of_one_le harg, sub_self]

/-- The smooth square root `ζ_L(v) √(v_* - v)` of the speed correction. -/
def correctionRoot (δ v : ℝ) : ℝ := speedCutoff δ v * Real.sqrt (targetSpeed δ - v)
/-- The speed correction `ρ` of (C.9). -/
def correction (δ v : ℝ) : ℝ := correctionRoot δ v ^ 2
/-- The corrected speed `v + ρ` of (C.9). -/
def correctedSpeed (δ v : ℝ) : ℝ := v + correction δ v

/-- The correction root vanishes where the cutoff does. -/
private theorem correctionRoot_zero (δ v : ℝ) (hδ : 0 < δ) (hv : highSpeed δ ≤ v) :
    correctionRoot δ v = 0 := by
  simp only [correctionRoot, speedCutoff_zero δ v hδ hv, zero_mul]

/-- The correction root is smooth, because `v_* - v ≥ δ/4` wherever the cutoff can be nonzero. -/
private theorem correctionRoot_contDiff (δ : ℝ) (hδ : 0 < δ) : ContDiff ℝ ∞ (correctionRoot δ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases hv : v < targetSpeed δ
  · exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (δ / 8)))).contDiffAt.mul
      ((contDiffAt_const.sub contDiffAt_id).sqrt (ne_of_gt (sub_pos.mpr hv)))
  · have hhigh : highSpeed δ < v := by
      dsimp [highSpeed, targetSpeed] at *
      linarith
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ)) v).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hhigh] with w hw
    exact correctionRoot_zero δ w hδ hw.le

/-- The speed correction is `ζ_L(v)^2 (v_* - v)`, as written in (C.9). -/
private theorem correction_formula (δ v : ℝ) (hδ : 0 < δ) :
    correction δ v = speedCutoff δ v ^ 2 * (targetSpeed δ - v) := by
  by_cases hv : highSpeed δ ≤ v
  · simp only [correction, correctionRoot_zero δ v hδ hv, speedCutoff_zero δ v hδ hv,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
  · have hgap : 0 ≤ targetSpeed δ - v := by
      dsimp [targetSpeed, highSpeed] at *
      linarith
    simp only [correction, correctionRoot, mul_pow, Real.sq_sqrt hgap]

/-- Below `highSpeed δ` the speed correction is at most the gap `v_* - v`. -/
private theorem correction_le_gap (δ v : ℝ) (hδ : 0 < δ) (hv : v ≤ highSpeed δ) :
    correction δ v ≤ targetSpeed δ - v := by
  have hz := speedCutoff_mem_Icc δ v
  have hzs : speedCutoff δ v ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  have hgap : 0 ≤ targetSpeed δ - v := by
    dsimp [highSpeed, targetSpeed] at *
    linarith
  rw [correction_formula δ v hδ]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hzs hgap

/-- The corrected speed exceeds two. -/
private theorem correctedSpeed_gt_two (δ v : ℝ) (hδ : 0 < δ) : 2 < correctedSpeed δ v := by
  by_cases hv : v ≤ lowSpeed δ
  · rw [correctedSpeed, correction_formula δ v hδ, speedCutoff_one δ v hδ hv]
    dsimp [targetSpeed]
    linarith
  · have hn : 0 ≤ correction δ v := sq_nonneg _
    dsimp [correctedSpeed, lowSpeed] at *
    linarith

/-- Where the cutoff is active the corrected speed is at most the target speed. -/
private theorem correctedSpeed_le_target_of_active (δ v : ℝ) (hδ : 0 < δ)
    (hactive : speedCutoff δ v ≠ 0) : correctedSpeed δ v ≤ targetSpeed δ := by
  have hv : v ≤ highSpeed δ := by
    by_contra h
    exact hactive (speedCutoff_zero δ v hδ (le_of_lt (lt_of_not_ge h)))
  have h := correction_le_gap δ v hδ hv
  dsimp [correctedSpeed]
  linarith

/-- The root `√(ρ / a)` of the prescribed variance in (C.10). -/
def varianceRoot (a δ v : ℝ) : ℝ := correctionRoot δ v / Real.sqrt a

/-- The variance root is nonnegative. -/
private theorem varianceRoot_nonneg (a δ v : ℝ) : 0 ≤ varianceRoot a δ v :=
  div_nonneg (mul_nonneg (speedCutoff_mem_Icc δ v).1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg a)

/-- The square of the variance root is `ρ / a`. -/
private theorem varianceRoot_sq (a δ v : ℝ) (ha : 0 < a) :
    varianceRoot a δ v ^ 2 = correction δ v / a := by
  simp only [varianceRoot, div_pow, Real.sq_sqrt ha.le, correction]

/-- With `a ≥ a_min > 0` the variance root is at most `√(3 / a_min)`. -/
private theorem varianceRoot_bound (amin a δ v : ℝ) (hmin : 0 < amin) (ha : amin ≤ a)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hv : 0 < v) :
    varianceRoot a δ v ≤ Real.sqrt (3 / amin) := by
  have hap : 0 < a := lt_of_lt_of_le hmin ha
  have hρ : correction δ v ≤ 3 := by
    by_cases hh : highSpeed δ ≤ v
    · simp only [correction, correctionRoot_zero δ v hδ hh]
      norm_num
    · have h := correction_le_gap δ v hδ (le_of_not_ge hh)
      dsimp [targetSpeed] at h
      linarith
  refine Real.le_sqrt_of_sq_le ?_
  rw [varianceRoot_sq a δ v hap]
  exact (div_le_div_of_nonneg_right hρ hap.le).trans
    (div_le_div_of_nonneg_left (by norm_num) hmin ha)

/-- The Poisson tilt is jointly smooth in its mean, coefficient, radius and angle. -/
private theorem poissonTilt_fixed_joint_contDiff (d : ℝ) (hd : d ≠ 0) :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ poissonTilt z.1.1 d z.1.2 z.2.1 z.2.2) := by
  exact poissonTilt_smooth_family _ _ _ _ _ contDiff_fst.fst contDiff_const
    contDiff_fst.snd contDiff_snd.fst contDiff_snd.snd (fun _ ↦ hd)

/-- The uniform bound (C.8): on a compact parameter set with projection margin `d`, every tilt with
radius in `[0, R]` keeps the cone bound `U` above `2 + ε` for one `ε > 0`. -/
private theorem uniform_tilt_cone_margin {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (m p₁ p₂ : X → ℝ)
    (hm : Continuous m) (hp₁ : Continuous p₁) (hp₂ : Continuous p₂)
    (d R : ℝ) (hd : 0 < d)
    (hmargin : ∀ x ∈ K, 2 ≤ p₁ x + p₂ x * m x - d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∀ r ∈ Icc (0 : ℝ) R, ∀ θ : ℝ,
      2 + ε ≤ coneBound (p₁ x + p₂ x * poissonTilt (m x) d (p₂ x) r θ)
        (p₂ x - p₁ x * poissonTilt (m x) d (p₂ x) r θ) := by
  let Q : Set (X × (ℝ × ℝ)) := K ×ˢ (Icc 0 R ×ˢ Icc 0 (2 * Real.pi))
  have hQ : IsCompact Q := hK.prod (isCompact_Icc.prod isCompact_Icc)
  let t : X × (ℝ × ℝ) → ℝ := fun z ↦ poissonTilt (m z.1) d (p₂ z.1) z.2.1 z.2.2
  have ht : Continuous t := (poissonTilt_fixed_joint_contDiff d (ne_of_gt hd)).continuous.comp
    (((hm.comp continuous_fst).prodMk (hp₂.comp continuous_fst)).prodMk
      (continuous_snd.fst.prodMk continuous_snd.snd))
  let P : X × (ℝ × ℝ) → ℝ := fun z ↦ p₁ z.1 + p₂ z.1 * t z
  let J : X × (ℝ × ℝ) → ℝ := fun z ↦ p₂ z.1 - p₁ z.1 * t z
  have hP : Continuous P := (hp₁.comp continuous_fst).add ((hp₂.comp continuous_fst).mul ht)
  have hJ : Continuous J := (hp₂.comp continuous_fst).sub ((hp₁.comp continuous_fst).mul ht)
  have hU : Continuous (fun z ↦ coneBound (P z) (J z)) :=
    UniformCone.continuous_coneBound.comp (hP.prodMk
      (hJ.prodMk (continuous_const : Continuous (fun _ : X × (ℝ × ℝ) ↦ (0 : ℝ)))))
  obtain ⟨ε, hε, hb⟩ := IsCompact.exists_forall_le' (a := (0 : ℝ)) hQ
    (hU.sub continuous_const).continuousOn (fun z hz ↦ by
      apply sub_pos.mpr
      apply coneBound_gt_two
      exact poissonTilt_projection (p₁ z.1) (m z.1) d (p₂ z.1) z.2.1 hd (hmargin z.1 hz.1) z.2.2)
  refine ⟨ε, hε, fun x hx r hr θ ↦ ?_⟩
  obtain ⟨θ₀, hθ₀, heq⟩ := (poissonTilt_periodic (m x) d (p₂ x) r).exists_mem_Ico₀ Real.two_pi_pos θ
  have hbound := hb (x, r, θ₀) ⟨hx, hr, ⟨hθ₀.1, hθ₀.2.le⟩⟩
  dsimp [P, J, t] at hbound
  rw [heq]
  linarith

/-- The nominal speed `v_s = a (1 + t_s^2)` of Lemma C.1. -/
def nominalSpeed (a m : ℝ) : ℝ := a * (1 + m ^ 2)
/-- The speed correction `ρ` evaluated at the nominal speed. -/
def seedRho (a m δ : ℝ) : ℝ := correction δ (nominalSpeed a m)
/-- The corrected loop speed `v = v_s + ρ`. -/
def seedSpeed (a m δ : ℝ) : ℝ := correctedSpeed δ (nominalSpeed a m)
/-- The seed tilt `t_ℓ(θ')`, the tilt family with variance `ρ / a` about the mean `m`. -/
def seedTilt (a m d p δ θ : ℝ) : ℝ :=
  poissonTilt m d p (varianceRoot a δ (nominalSpeed a m)) θ

/-- The seed speed exceeds two. -/
private theorem seedSpeed_gt_two (a m δ : ℝ) (hδ : 0 < δ) : 2 < seedSpeed a m δ :=
  correctedSpeed_gt_two δ (nominalSpeed a m) hδ

/-- The seed tilt is smooth in the auxiliary angle. -/
theorem seedTilt_contDiff (a m d p δ : ℝ) : ContDiff ℝ ∞ (seedTilt a m d p δ) :=
  poissonTilt_contDiff _ _ _ _

/-- The seed tilt is `2π`-periodic. -/
theorem seedTilt_periodic (a m d p δ : ℝ) : Function.Periodic (seedTilt a m d p δ) (2 * Real.pi) :=
  poissonTilt_periodic _ _ _ _

/-- The seed tilt has angular mean `m`. -/
theorem seedTilt_mean (a m d p δ : ℝ) : angularMean (seedTilt a m d p δ) = m :=
  poissonTilt_mean _ _ _ _

/-- The seed tilt has variance `ρ / a` about its mean. -/
theorem seedTilt_variance (a m d p δ : ℝ) (ha : 0 < a) (hd : d ≠ 0) :
    angularMean (fun θ ↦ (seedTilt a m d p δ θ - m) ^ 2) = seedRho a m δ / a := by
  unfold seedTilt
  rw [poissonTilt_variance _ _ _ _ hd, varianceRoot_sq a δ _ ha]
  rfl

/-- Where the cutoff vanishes the seed tilt is the constant `m`. -/
private theorem seedTilt_nominal_of_inactive (a m d p δ : ℝ)
    (hzero : speedCutoff δ (nominalSpeed a m) = 0) : seedTilt a m d p δ = (fun _ ↦ m) := by
  funext θ
  unfold seedTilt varianceRoot correctionRoot
  rw [hzero, zero_mul, zero_div]
  exact poissonTilt_zero_target m d p θ

/-- Where the cutoff vanishes the seed speed is the nominal speed. -/
private theorem seedSpeed_nominal_of_inactive (a m δ : ℝ)
    (hzero : speedCutoff δ (nominalSpeed a m) = 0) : seedSpeed a m δ = nominalSpeed a m := by
  simp only [seedSpeed, correctedSpeed, correction, correctionRoot, hzero,
    zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]

/-- Every seed vector satisfies the cone inequalities: `P_c(t_ℓ) > 2`, `v > 2` and `v < U`, given
the relaxed cone at the nominal data and the uniform bound (C.8). -/
private theorem seed_cone (a m p₁ p₂ d δ R : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hR : Real.sqrt (3 / a) ≤ R)
    (hmargin : 2 ≤ p₁ + p₂ * m - d)
    (hrelaxed : nominalSpeed a m < coneBound (p₁ + p₂ * m) (p₂ - p₁ * m))
    (hU : ∀ r ∈ Icc (0 : ℝ) R, ∀ θ,
      2 + δ ≤ coneBound (p₁ + p₂ * poissonTilt m d p₂ r θ)
        (p₂ - p₁ * poissonTilt m d p₂ r θ)) :
    ∀ θ, 2 < p₁ + p₂ * seedTilt a m d p₂ δ θ ∧
      seedSpeed a m δ < coneBound (p₁ + p₂ * seedTilt a m d p₂ δ θ)
        (p₂ - p₁ * seedTilt a m d p₂ δ θ) := by
  intro θ
  constructor
  · exact poissonTilt_projection p₁ m d p₂ _ hd hmargin θ
  · by_cases hzero : speedCutoff δ (nominalSpeed a m) = 0
    · rw [seedTilt_nominal_of_inactive a m d p₂ δ hzero,
        seedSpeed_nominal_of_inactive a m δ hzero]
      exact hrelaxed
    · have hv0 : 0 < nominalSpeed a m := mul_pos ha (one_add_sq_pos m)
      have hr : varianceRoot a δ (nominalSpeed a m) ∈ Icc (0 : ℝ) R :=
        ⟨varianceRoot_nonneg _ _ _,
          (varianceRoot_bound a a δ _ ha le_rfl hδ hδ₁ hv0).trans hR⟩
      have hu := hU _ hr θ
      have hv := correctedSpeed_le_target_of_active δ (nominalSpeed a m) hδ hzero
      dsimp [targetSpeed] at hv
      change seedSpeed a m δ ≤ 2 + δ / 2 at hv
      change 2 + δ ≤ coneBound (p₁ + p₂ * seedTilt a m d p₂ δ θ)
        (p₂ - p₁ * seedTilt a m d p₂ δ θ) at hu
      linarith

/-- The circle density `a (1 + t_ℓ^2) / (2π v)` of the phase change (4.37). -/
def seedDensity (a m d p δ : ℝ) (ha : 0 < a) (hd : d ≠ 0) (hδ : 0 < δ) : CircleDensity :=
  densityOfTilt (seedTilt a m d p δ) a m (seedRho a m δ) (seedSpeed a m δ) ha
    (lt_trans (by norm_num) (seedSpeed_gt_two a m δ hδ))
    (seedTilt_contDiff a m d p δ) (seedTilt_periodic a m d p δ)
    (seedTilt_mean a m d p δ) (seedTilt_variance a m d p δ ha hd) rfl

/-- The first loop coordinate `a_L = v / (1 + t_ℓ^2)` in the new phase. -/
@[expose] def constructedA (a m d p δ : ℝ) (ha : 0 < a) (hd : d ≠ 0) (hδ : 0 < δ) : ℝ → ℝ :=
  rephase (seedDensity a m d p δ ha hd hδ) (fun θ ↦ loopA (seedSpeed a m δ) (seedTilt a m d p δ θ))

/-- The second loop coordinate `-b_L = v t_ℓ / (1 + t_ℓ^2)` in the new phase. -/
@[expose] def constructedC (a m d p δ : ℝ) (ha : 0 < a) (hd : d ≠ 0) (hδ : 0 < δ) : ℝ → ℝ :=
  rephase (seedDensity a m d p δ ha hd hδ) (fun θ ↦ loopC (seedSpeed a m δ) (seedTilt a m d p δ θ))

/-- The admissible stress cone of Lemma 4.5 for the shear `(A, C)` with fixed vector `(p₁, p₂)`:
`A > 0`, speed above two, `P_c > 2`, and speed below the bound `U(P_c, J_c)`. -/
@[expose] def InAdmissibleCone (p₁ p₂ A C : ℝ) : Prop :=
  0 < A ∧ 2 < A * (1 + (C / A) ^ 2) ∧ 2 < p₁ + p₂ * (C / A) ∧
    A * (1 + (C / A) ^ 2) < coneBound (p₁ + p₂ * (C / A)) (p₂ - p₁ * (C / A))

/-- The constructed loop has period one in the new phase. -/
theorem constructed_periodic (a m d p δ : ℝ) (ha : 0 < a) (hd : d ≠ 0) (hδ : 0 < δ) :
    Function.Periodic (constructedA a m d p δ ha hd hδ) 1 ∧
      Function.Periodic (constructedC a m d p δ ha hd hδ) 1 := by
  have h :=
      periodic_loop_shears (seedTilt a m d p δ) (seedSpeed a m δ) (seedTilt_periodic a m d p δ)
  exact ⟨rephase_periodic _ _ h.1, rephase_periodic _ _ h.2⟩

/-- The constructed loop has mean `(a, a m)` over one period, which is (C.1). -/
theorem constructed_means (a m d p δ : ℝ) (ha : 0 < a) (hd : d ≠ 0) (hδ : 0 < δ) :
    (∫ φ in (0 : ℝ)..1, constructedA a m d p δ ha hd hδ φ) = a ∧
      (∫ φ in (0 : ℝ)..1, constructedC a m d p δ ha hd hδ φ) = a * m := by
  have hs := contDiff_loopA_and_loopC (seedTilt a m d p δ) (seedSpeed a m δ)
      (seedTilt_contDiff a m d p δ)
  have hv : seedSpeed a m δ ≠ 0 := ne_of_gt (lt_trans (by norm_num) (seedSpeed_gt_two a m δ hδ))
  have hmom := angular_rephasing_moments (seedTilt a m d p δ) a m (seedRho a m δ)
    (seedSpeed a m δ) (ne_of_gt ha) hv (seedTilt_contDiff a m d p δ).continuous
    (seedTilt_mean a m d p δ) (seedTilt_variance a m d p δ ha hd) rfl
  constructor
  · unfold constructedA
    rw [integral_rephase _ _ hs.1.continuous]
    change (∫ θ in (0 : ℝ)..(2 * Real.pi),
      loopA (seedSpeed a m δ) (seedTilt a m d p δ θ) *
      (phaseDensity a (seedSpeed a m δ) (seedTilt a m d p δ θ) / (2 * Real.pi))) = a
    simp_rw [← mul_div_assoc, mul_comm (loopA _ _) (phaseDensity _ _ _)]
    rw [intervalIntegral.integral_div]
    exact hmom.2.1
  · unfold constructedC
    rw [integral_rephase _ _ hs.2.continuous]
    change (∫ θ in (0 : ℝ)..(2 * Real.pi),
      loopC (seedSpeed a m δ) (seedTilt a m d p δ θ) *
      (phaseDensity a (seedSpeed a m δ) (seedTilt a m d p δ θ) / (2 * Real.pi))) = a * m
    simp_rw [← mul_div_assoc, mul_comm (loopC _ _) (phaseDensity _ _ _)]
    rw [intervalIntegral.integral_div]
    exact hmom.2.2

/-- Every point of the constructed loop lies in the admissible stress cone. -/
private theorem constructed_admissibleCone (a m p₁ p₂ d δ R : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hR : Real.sqrt (3 / a) ≤ R)
    (hmargin : 2 ≤ p₁ + p₂ * m - d)
    (hrelaxed : nominalSpeed a m < coneBound (p₁ + p₂ * m) (p₂ - p₁ * m))
    (hU : ∀ r ∈ Icc (0 : ℝ) R, ∀ θ,
      2 + δ ≤ coneBound (p₁ + p₂ * poissonTilt m d p₂ r θ)
        (p₂ - p₁ * poissonTilt m d p₂ r θ)) :
    ∀ φ, InAdmissibleCone p₁ p₂ (constructedA a m d p₂ δ ha (ne_of_gt hd) hδ φ)
      (constructedC a m d p₂ δ ha (ne_of_gt hd) hδ φ) := by
  intro φ
  have hv := seedSpeed_gt_two a m δ hδ
  have hvpos : 0 < seedSpeed a m δ := lt_trans (by norm_num) hv
  let θ := (phaseHomeomorph (seedDensity a m d p₂ δ ha (ne_of_gt hd) hδ)).symm φ
  have hc := seed_cone a m p₁ p₂ d δ R ha hd hδ hδ₁ hR hmargin hrelaxed hU θ
  change InAdmissibleCone p₁ p₂ (loopA (seedSpeed a m δ) (seedTilt a m d p₂ δ θ))
    (loopC (seedSpeed a m δ) (seedTilt a m d p₂ δ θ))
  unfold InAdmissibleCone
  rw [loop_slope _ _ (ne_of_gt hvpos), loop_speed]
  exact ⟨loopA_pos _ _ hvpos, hv, hc⟩

/-- Above `highSpeed δ` the constructed loop is the constant shear `(a, a m)`. -/
private theorem constructed_nominal (a m d p δ : ℝ) (ha : 0 < a) (hd : d ≠ 0) (hδ : 0 < δ)
    (hh : highSpeed δ ≤ nominalSpeed a m) :
    constructedA a m d p δ ha hd hδ = (fun _ ↦ a) ∧
      constructedC a m d p δ ha hd hδ = (fun _ ↦ a * m) := by
  have hz := speedCutoff_zero δ (nominalSpeed a m) hδ hh
  have ht := seedTilt_nominal_of_inactive a m d p δ hz
  have hv := seedSpeed_nominal_of_inactive a m δ hz
  constructor <;> funext φ <;> dsimp [constructedA, constructedC, rephase]
  · rw [ht, hv]
    unfold loopA nominalSpeed
    exact mul_div_cancel_right₀ a (ne_of_gt (one_add_sq_pos m))
  · rw [ht, hv]
    unfold loopC nominalSpeed
    have hnz := ne_of_gt (one_add_sq_pos m)
    field_simp

/-- The constants fixed once for a compact family: a lower bound `a_min`, the tilt coefficient
`d_0`, the radius `√(3 / a_min)` and `δ_L` of (C.8). -/
structure FamilyChoices {X : Type*} (a m p₁ p₂ : X → ℝ) (K B : Set X) where
  /-- The lower bound `a_min` of `a` on `K`. -/
  aMin : ℝ
  /-- The tilt coefficient `d_0`. -/
  d : ℝ
  /-- The tilt radius `√(3 / a_min)`. -/
  radius : ℝ
  /-- The cone margin `δ_L` of (C.8). -/
  delta : ℝ
  /-- The common lower bound for the radial coefficient is positive. -/
  aMin_pos : 0 < aMin
  /-- The tilt coefficient is positive. -/
  d_pos : 0 < d
  /-- The tilt radius is the square root of `3/aMin`. -/
  radius_eq : radius = Real.sqrt (3 / aMin)
  /-- The common loop cone margin is positive. -/
  delta_pos : 0 < delta
  /-- The common loop cone margin is at most one. -/
  delta_le_one : delta ≤ 1
  /-- The radial coefficient exceeds the common lower bound throughout the parameter set. -/
  aMin_le : ∀ x ∈ K, aMin ≤ a x
  /-- The nominal projection retains the prescribed margin after subtracting the tilt. -/
  projection_margin : ∀ x ∈ K, 2 ≤ p₁ x + p₂ x * m x - d
  /-- Every Poisson tilt in the full radius-angle family has cone bound at least `2 + δ`. -/
  cone_margin : ∀ x ∈ K, ∀ r ∈ Icc (0 : ℝ) radius, ∀ θ,
    2 + delta ≤ coneBound (p₁ x + p₂ x * poissonTilt (m x) d (p₂ x) r θ)
      (p₂ x - p₁ x * poissonTilt (m x) d (p₂ x) r θ)
  /-- On the boundary set, the nominal speed exceeds the high-speed cutoff. -/
  boundary_inactive : ∀ x ∈ B, highSpeed delta < nominalSpeed (a x) (m x)

/-- The constants of `FamilyChoices` exist for continuous data on compact sets `B ⊆ K` with the
relaxed cone on `K` and `v_s > 2` on `B`. -/
theorem exists_family_choices {X : Type*} [TopologicalSpace X]
    (a m p₁ p₂ : X → ℝ) {K B : Set X} (hK : IsCompact K) (hB : IsCompact B)
    (ha : Continuous a) (hm : Continuous m) (hp₁ : Continuous p₁) (hp₂ : Continuous p₂)
    (haK : ∀ x ∈ K, 0 < a x) (hPK : ∀ x ∈ K, 2 < p₁ x + p₂ x * m x)
    (htrueB : ∀ x ∈ B, 2 < nominalSpeed (a x) (m x)) :
    Nonempty (FamilyChoices a m p₁ p₂ K B) := by
  obtain ⟨amin, hamin, haminle⟩ := IsCompact.exists_forall_le' (a := (0 : ℝ)) hK ha.continuousOn haK
  obtain ⟨ep, hep, heple⟩ := IsCompact.exists_forall_le' (a := (0 : ℝ)) hK
    ((hp₁.fun_add (hp₂.fun_mul hm)).fun_sub continuous_const).continuousOn
    (fun x hx ↦ sub_pos.mpr (hPK x hx))
  let d := ep / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hproj : ∀ x ∈ K, 2 ≤ p₁ x + p₂ x * m x - d := by grind
  let R := Real.sqrt (3 / amin)
  obtain ⟨eu, heu, hmargin⟩ := uniform_tilt_cone_margin hK m p₁ p₂ hm hp₁ hp₂ d R hd hproj
  have hnom : Continuous (fun x ↦ nominalSpeed (a x) (m x)) :=
    ha.mul (continuous_const.add (hm.pow 2))
  obtain ⟨eb, heb, heble⟩ := IsCompact.exists_forall_le' (a := (0 : ℝ)) hB
    (hnom.fun_sub continuous_const).continuousOn (fun x hx ↦ sub_pos.mpr (htrueB x hx))
  let δ := min 1 (min eu eb)
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min heu heb)
  have hδu : δ ≤ eu := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ eb := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨amin, d, R, δ, hamin, hd, rfl, hδ, min_le_left _ _, haminle,
    hproj, ?_, ?_⟩⟩
  · intro x hx r hr θ
    exact (add_le_add_right hδu 2).trans (hmargin x hx r hr θ)
  · intro x hx
    have h := heble x hx
    dsimp [highSpeed]
    linarith

section SmoothFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The seed speed of a smooth family is smooth. -/
private theorem seedSpeed_family_contDiff (a m : E → ℝ) (δ : ℝ)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (fun x ↦ seedSpeed (a x) (m x) δ) := by
  have hn : ContDiff ℝ ∞ (fun x ↦ nominalSpeed (a x) (m x)) :=
    ha.mul (contDiff_const.add (hm.pow 2))
  exact hn.add (((correctionRoot_contDiff δ hδ).comp hn).pow 2)

/-- The seed tilt of a smooth family is smooth on `a > 0` jointly with the auxiliary angle. -/
private theorem seedTilt_family_contDiffOn (a m p : E → ℝ) (d δ : ℝ)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp : ContDiff ℝ ∞ p)
    (hd : d ≠ 0) (hδ : 0 < δ) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ seedTilt (a z.1) (m z.1) d (p z.1) δ z.2)
      ({x | 0 < a x} ×ˢ (univ : Set ℝ)) := by
  let S : Set (E × ℝ) := {x | 0 < a x} ×ˢ (univ : Set ℝ)
  have haf : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ a z.1) S := (ha.comp contDiff_fst).contDiffOn
  have hmf : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ m z.1) S := (hm.comp contDiff_fst).contDiffOn
  have hpf : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ p z.1) S := (hp.comp contDiff_fst).contDiffOn
  have hnom : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ nominalSpeed (a z.1) (m z.1)) S :=
    haf.mul (contDiffOn_const.add (hmf.pow 2))
  have hsqrt : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ Real.sqrt (a z.1)) S :=
    haf.sqrt (fun z hz ↦ ne_of_gt hz.1)
  have hroot : ContDiffOn ℝ ∞
      (fun z : E × ℝ ↦ varianceRoot (a z.1) δ (nominalSpeed (a z.1) (m z.1))) S :=
    ((correctionRoot_contDiff δ hδ).comp_contDiffOn hnom).div hsqrt
      (fun z hz ↦ ne_of_gt (Real.sqrt_pos.mpr hz.1))
  exact (poissonTilt_fixed_joint_contDiff d hd).comp_contDiffOn
    ((hmf.prodMk hpf).prodMk (hroot.prodMk contDiff_snd.contDiffOn))

/-- The uniform circle density, used where `a ≤ 0`. -/
def constantDensity : CircleDensity where
  rate _ := 1 / (2 * Real.pi)
  smooth := contDiff_const
  positive _ := one_div_pos.mpr Real.two_pi_pos
  periodic := fun _ ↦ rfl
  integral_one := by norm_num

/-- The circle density of the family, equal to the seed density where `a > 0`. -/
def familyDensity (a m p : E → ℝ) (d δ : ℝ) (hd : d ≠ 0) (hδ : 0 < δ) : E → CircleDensity :=
  fun x ↦ if hx : 0 < a x then seedDensity (a x) (m x) d (p x) δ hx hd hδ else constantDensity

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Where `a > 0` the family density is the seed density. -/
private theorem familyDensity_eq (a m p : E → ℝ) (d δ : ℝ) (hd : d ≠ 0) (hδ : 0 < δ)
    (x : E) (hx : 0 < a x) :
    familyDensity a m p d δ hd hδ x = seedDensity (a x) (m x) d (p x) δ hx hd hδ := by
  simp only [familyDensity, dite_eq_left hx]

/-- The rate of the family density is jointly smooth on `a > 0`. -/
private theorem familyDensity_rate_contDiffOn (a m p : E → ℝ) (d δ : ℝ)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp : ContDiff ℝ ∞ p)
    (hd : d ≠ 0) (hδ : 0 < δ) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ (familyDensity a m p d δ hd hδ z.1).rate z.2)
      ({x | 0 < a x} ×ˢ (univ : Set ℝ)) := by
  have ht := seedTilt_family_contDiffOn a m p d δ ha hm hp hd hδ
  have hv : ContDiff ℝ ∞ (fun z : E × ℝ ↦ seedSpeed (a z.1) (m z.1) δ) :=
    (seedSpeed_family_contDiff a m δ ha hm hδ).comp contDiff_fst
  have hrat : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦
      phaseDensity (a z.1) (seedSpeed (a z.1) (m z.1) δ)
          (seedTilt (a z.1) (m z.1) d (p z.1) δ z.2) /
        (2 * Real.pi)) ({x | 0 < a x} ×ˢ (univ : Set ℝ)) := by
    exact (((ha.comp contDiff_fst).contDiffOn.mul (contDiffOn_const.add (ht.pow 2))).div
      hv.contDiffOn (fun z _ ↦ ne_of_gt (lt_trans (by norm_num)
        (seedSpeed_gt_two (a z.1) (m z.1) δ hδ)))).div_const _
  apply hrat.congr
  intro z hz
  rw [familyDensity_eq a m p d δ hd hδ z.1 hz.1]
  rfl

/-- The first loop coordinate before the phase change. -/
def unphasedA (a m p : E → ℝ) (d δ : ℝ) (z : E × ℝ) : ℝ :=
  loopA (seedSpeed (a z.1) (m z.1) δ) (seedTilt (a z.1) (m z.1) d (p z.1) δ z.2)

/-- The second loop coordinate before the phase change. -/
def unphasedC (a m p : E → ℝ) (d δ : ℝ) (z : E × ℝ) : ℝ :=
  loopC (seedSpeed (a z.1) (m z.1) δ) (seedTilt (a z.1) (m z.1) d (p z.1) δ z.2)

/-- The loop coordinates before the phase change are jointly smooth on `a > 0`. -/
private theorem unphased_contDiffOn (a m p : E → ℝ) (d δ : ℝ)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp : ContDiff ℝ ∞ p)
    (hd : d ≠ 0) (hδ : 0 < δ) :
    ContDiffOn ℝ ∞ (unphasedA a m p d δ) ({x | 0 < a x} ×ˢ (univ : Set ℝ)) ∧
      ContDiffOn ℝ ∞ (unphasedC a m p d δ) ({x | 0 < a x} ×ˢ (univ : Set ℝ)) := by
  have ht := seedTilt_family_contDiffOn a m p d δ ha hm hp hd hδ
  have hv : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ seedSpeed (a z.1) (m z.1) δ)
      ({x | 0 < a x} ×ˢ (univ : Set ℝ)) :=
    ((seedSpeed_family_contDiff a m δ ha hm hδ).comp contDiff_fst).contDiffOn
  have hden : ContDiffOn ℝ ∞
      (fun z : E × ℝ ↦ 1 + seedTilt (a z.1) (m z.1) d (p z.1) δ z.2 ^ 2)
      ({x | 0 < a x} ×ˢ (univ : Set ℝ)) := contDiffOn_const.add (ht.pow 2)
  have hnz : ∀ z ∈ ({x | 0 < a x} ×ˢ (univ : Set ℝ)),
      1 + seedTilt (a z.1) (m z.1) d (p z.1) δ z.2 ^ 2 ≠ 0 :=
    fun z _ ↦ ne_of_gt (one_add_sq_pos _)
  exact ⟨hv.div hden hnz, (hv.mul ht).div hden hnz⟩

/-- The first loop coordinate `a_L` of the family in the new phase. -/
def familyA (a m p : E → ℝ) (d δ : ℝ) (hd : d ≠ 0) (hδ : 0 < δ) (z : E × ℝ) : ℝ :=
  rephase (familyDensity a m p d δ hd hδ z.1)
    (fun θ ↦ unphasedA a m p d δ (z.1, θ)) z.2

/-- The second loop coordinate `-b_L` of the family in the new phase. -/
def familyC (a m p : E → ℝ) (d δ : ℝ) (hd : d ≠ 0) (hδ : 0 < δ) (z : E × ℝ) : ℝ :=
  rephase (familyDensity a m p d δ hd hδ z.1)
    (fun θ ↦ unphasedC a m p d δ (z.1, θ)) z.2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- At each parameter with `a > 0` the family's first coordinate is the constructed loop. -/
theorem familyA_eq_constructed (a m p : E → ℝ) (d δ : ℝ) (hd : d ≠ 0) (hδ : 0 < δ)
    (x : E) (hx : 0 < a x) :
    (fun φ ↦ familyA a m p d δ hd hδ (x, φ)) = constructedA (a x) (m x) d (p x) δ hx hd hδ := by
  funext φ
  unfold familyA
  rw [familyDensity_eq a m p d δ hd hδ x hx]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- At each parameter with `a > 0` the family's second coordinate is the constructed loop. -/
theorem familyC_eq_constructed (a m p : E → ℝ) (d δ : ℝ) (hd : d ≠ 0) (hδ : 0 < δ)
    (x : E) (hx : 0 < a x) :
    (fun φ ↦ familyC a m p d δ hd hδ (x, φ)) = constructedC (a x) (m x) d (p x) δ hx hd hδ := by
  funext φ
  unfold familyC
  rw [familyDensity_eq a m p d δ hd hδ x hx]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- On `K` the family has period one, mean `(a, a m)`, and lies in the admissible stress cone. -/
theorem family_pointwise_properties (a m p₁ p₂ : E → ℝ) {K B : Set E}
    (c : FamilyChoices a m p₁ p₂ K B)
    (hrelaxed : ∀ x ∈ K, nominalSpeed (a x) (m x) <
      coneBound (p₁ x + p₂ x * m x) (p₂ x - p₁ x * m x)) :
    ∀ x ∈ K,
      Function.Periodic (fun φ ↦ familyA a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos (x, φ))
          1 ∧
      Function.Periodic (fun φ ↦ familyC a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos (x, φ))
          1 ∧
      (∫ φ in (0 : ℝ)..1, familyA a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos (x, φ)) = a x ∧
      (∫ φ in (0 : ℝ)..1, familyC a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos (x, φ)) =
          a x * m x ∧
      ∀ φ, InAdmissibleCone (p₁ x) (p₂ x)
        (familyA a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos (x, φ))
        (familyC a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos (x, φ)) := by
  intro x hx
  have hax : 0 < a x := lt_of_lt_of_le c.aMin_pos (c.aMin_le x hx)
  have hAe := familyA_eq_constructed a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos x hax
  have hCe := familyC_eq_constructed a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos x hax
  have hp := constructed_periodic (a x) (m x) c.d (p₂ x) c.delta hax (ne_of_gt c.d_pos) c.delta_pos
  have hm := constructed_means (a x) (m x) c.d (p₂ x) c.delta hax (ne_of_gt c.d_pos) c.delta_pos
  have hR : Real.sqrt (3 / a x) ≤ c.radius := by
    rw [c.radius_eq]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) c.aMin_pos (c.aMin_le x hx))
  have hc := constructed_admissibleCone (a x) (m x) (p₁ x) (p₂ x) c.d c.delta c.radius hax c.d_pos
    c.delta_pos c.delta_le_one hR (c.projection_margin x hx) (hrelaxed x hx) (c.cone_margin x hx)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hAe]
    exact hp.1
  · rw [hCe]
    exact hp.2
  · simpa only [hAe] using hm.1
  · simpa only [hCe] using hm.2
  · intro φ
    rw [congrFun hAe φ, congrFun hCe φ]
    exact hc φ

omit [NormedSpace ℝ E] in
/-- The family is the constant shear `(a, a m)` on an open neighborhood of `B`, as in (C.3). -/
theorem family_nominal_neighborhood (a m p₁ p₂ : E → ℝ) {K B : Set E}
    (c : FamilyChoices a m p₁ p₂ K B) (ha : Continuous a) (hm : Continuous m) (hBK : B ⊆ K) :
    ∃ N : Set E, IsOpen N ∧ B ⊆ N ∧ N ⊆ {x | 0 < a x} ∧
      ∀ x ∈ N, ∀ φ,
        familyA a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos (x, φ) = a x ∧
        familyC a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos (x, φ) = a x * m x := by
  let N : Set E := {x | 0 < a x} ∩ {x | highSpeed c.delta < nominalSpeed (a x) (m x)}
  have hnom : Continuous (fun x ↦ nominalSpeed (a x) (m x)) :=
      ha.mul (continuous_const.add (hm.pow 2))
  have hN : IsOpen N := (isOpen_lt continuous_const ha).inter (isOpen_lt continuous_const hnom)
  have hBN : B ⊆ N := by
    intro x hx
    exact ⟨lt_of_lt_of_le c.aMin_pos (c.aMin_le x (hBK hx)), c.boundary_inactive x hx⟩
  refine ⟨N, hN, hBN, inter_subset_left, ?_⟩
  intro x hx φ
  have hAe := familyA_eq_constructed a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos x hx.1
  have hCe := familyC_eq_constructed a m p₂ c.d c.delta (ne_of_gt c.d_pos) c.delta_pos x hx.1
  have hn := constructed_nominal (a x) (m x) c.d (p₂ x) c.delta hx.1
    (ne_of_gt c.d_pos) c.delta_pos hx.2.le
  rw [congrFun hAe φ, congrFun hCe φ, hn.1, hn.2]
  exact ⟨rfl, rfl⟩

/-- The family is jointly smooth on `a > 0`. -/
theorem family_joint_contDiffOn [FiniteDimensional ℝ E]
    (a m p : E → ℝ) (d δ : ℝ)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp : ContDiff ℝ ∞ p)
    (hd : d ≠ 0) (hδ : 0 < δ) :
    ContDiffOn ℝ ∞ (familyA a m p d δ hd hδ) ({x | 0 < a x} ×ˢ (univ : Set ℝ)) ∧
      ContDiffOn ℝ ∞ (familyC a m p d δ hd hδ) ({x | 0 < a x} ×ˢ (univ : Set ℝ)) := by
  have hU : IsOpen {x | 0 < a x} := isOpen_lt continuous_const ha.continuous
  have hrate := familyDensity_rate_contDiffOn a m p d δ ha hm hp hd hδ
  have hf := unphased_contDiffOn a m p d δ ha hm hp hd hδ
  exact ⟨ParametricRephase.rephaseFamily_contDiffOn (familyDensity a m p d δ hd hδ)
      (unphasedA a m p d δ) _ hU hrate hf.1,
    ParametricRephase.rephaseFamily_contDiffOn (familyDensity a m p d δ hd hδ)
      (unphasedC a m p d δ) _ hU hrate hf.2⟩

end SmoothFamily

end

end NavierStokes.TrueConeLoop
