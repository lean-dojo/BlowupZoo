/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Cone.Algebra
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.Bound

/-!
# Compact-family uniformity and stability of the stress cone

The admissible stress cone condition of Section 4 (the relaxed cone inequalities (4.21) together
with `v > 2`) is used for families of profiles indexed by a compact parameter set. Continuous
families on such a set have a uniform positive margin, one amplitude threshold beyond which every
member satisfies the cone inequalities, and uniform additive gaps. The second half treats the true
cone with its square-root bound as an open subset of `ℝ × ℝ × ℝ`, so a compact family inside it has
a common perturbation radius.

## Main definitions

* `trueCone`: the open true cone in the coordinates `(P, J, v)`.

## Main results

* `compact_normalized_cone`: one amplitude threshold for a compact family of normalized data.
* `compact_relaxedCone_gap`: uniform additive gaps in the relaxed cone inequalities (4.21).
* `isOpen_trueCone`: the true cone is open.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 4.3: the relaxed and admissible stress cone conditions (4.21); Lemma 4.5: the threshold
  `PK` for a compact set of profile data.
-/

public section

noncomputable section

open Set
open NavierStokes.ConeAlgebra

namespace NavierStokes.UniformCone

variable {X : Type*} [TopologicalSpace X]

/-- Compact normalized data give one amplitude threshold for the entire family. -/
private theorem compact_normalized_cone {K : Set X} (hK : IsCompact K)
    {c j v : X → ℝ} (hc : ContinuousOn c K) (hj : ContinuousOn j K)
    (hv : ContinuousOn v K) (hcpos : ∀ x ∈ K, 0 < c x)
    (hmargin : ∀ x ∈ K, (v x - 2) * j x ^ 2 < 2 * c x ^ 2) :
    ∃ ε p₀ : ℝ, 0 < ε ∧ 0 ≤ p₀ ∧
      (∀ x ∈ K, ε ≤ c x ∧ ε ≤ 2 * c x ^ 2 - (v x - 2) * j x ^ 2) ∧
      ∀ p : ℝ, p₀ < p → ∀ x ∈ K,
        2 < p * c x ∧ v x < coneBound (p * c x) (p * j x) := by
  let d : X → ℝ := fun x ↦ 2 * c x ^ 2 - (v x - 2) * j x ^ 2
  have hd : ContinuousOn d K :=
    (continuousOn_const.mul (hc.pow 2)).sub ((hv.sub continuousOn_const).mul (hj.pow 2))
  have hdpos : ∀ x ∈ K, 0 < d x := fun x hx ↦ sub_pos.mpr (hmargin x hx)
  obtain ⟨εc, hεc, hεcbound⟩ := hK.exists_forall_le' hc hcpos
  obtain ⟨εd, hεd, hεdbound⟩ := hK.exists_forall_le' hd hdpos
  let threshold : X → ℝ := fun x ↦
    max 0 (max (2 / c x) (max (v x / c x) (4 * c x * v x / d x)))
  have ht : ContinuousOn threshold K := by
    apply ContinuousOn.sup continuousOn_const
    apply ContinuousOn.sup
    · exact continuousOn_const.div hc (fun x hx ↦ ne_of_gt (hcpos x hx))
    · apply ContinuousOn.sup
      · exact hv.div hc (fun x hx ↦ ne_of_gt (hcpos x hx))
      · exact ((continuousOn_const.mul hc).mul hv).div hd
          (fun x hx ↦ ne_of_gt (hdpos x hx))
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn ht).bddAbove
  refine ⟨min εc εd, max 0 B, lt_min hεc hεd, le_max_left _ _, ?_, ?_⟩
  · intro x hx
    exact ⟨(min_le_left _ _).trans (hεcbound x hx),
      (min_le_right _ _).trans (hεdbound x hx)⟩
  · intro p hp x hx
    have htx : threshold x < p :=
      lt_of_le_of_lt ((hB (mem_image_of_mem threshold hx)).trans (le_max_right _ _)) hp
    have h₀ : 0 ≤ threshold x := le_max_left _ _
    have h₂ : 2 / c x ≤ threshold x :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hᵥ : v x / c x ≤ threshold x :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hdscale : 4 * c x * v x / d x ≤ threshold x :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hP : 2 < p * c x := (div_lt_iff₀ (hcpos x hx)).mp (lt_of_le_of_lt h₂ htx)
    refine ⟨hP, finite_amplitude_cone (lt_of_le_of_lt h₀ htx) hP ?_ ?_⟩
    · exact (div_lt_iff₀ (hcpos x hx)).mp (lt_of_le_of_lt hᵥ htx)
    · exact (div_lt_iff₀ (hdpos x hx)).mp (lt_of_le_of_lt hdscale htx)

/-- The eventual relaxed-cone inequalities have uniform positive additive
gaps, independent both of the parameter and of the large amplitude. -/
private theorem compact_normalized_cone_gap {K : Set X} (hK : IsCompact K)
    {c j v : X → ℝ} (hc : ContinuousOn c K) (hj : ContinuousOn j K)
    (hv : ContinuousOn v K) (hcpos : ∀ x ∈ K, 0 < c x)
    (hmargin : ∀ x ∈ K, (v x - 2) * j x ^ 2 < 2 * c x ^ 2) :
    ∃ η p₀ : ℝ, 0 < η ∧ 0 ≤ p₀ ∧ ∀ p : ℝ, p₀ < p → ∀ x ∈ K,
      2 + η < p * c x ∧ v x + η < coneBound (p * c x) (p * j x) := by
  obtain ⟨ε, _, hε, _, hbounds, _⟩ := compact_normalized_cone hK hc hj hv hcpos hmargin
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn (hj.pow 2)).bddAbove
  let M : ℝ := max 0 B + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_left (0 : ℝ) B]
  let η : ℝ := ε / (2 * M)
  have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hM)
  have hηM : η * M = ε / 2 := by grind
  have hshift : ∀ x ∈ K, (v x + η - 2) * j x ^ 2 < 2 * c x ^ 2 := by
    intro x hx
    have hjM : j x ^ 2 ≤ M := by
      calc
        j x ^ 2 ≤ B := hB (mem_image_of_mem (fun y ↦ j y ^ 2) hx)
        _ ≤ max 0 B := le_max_right _ _
        _ ≤ M := by dsimp [M]; linarith
    have hηj : η * j x ^ 2 ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left hjM hη.le).trans_eq hηM
    have hd := (hbounds x hx).2
    nlinarith
  obtain ⟨_, p₁, _, hp₁, _, hlarge⟩ := compact_normalized_cone hK hc hj
    (hv.add continuousOn_const) hcpos hshift
  refine ⟨η, max p₁ ((2 + η) / ε), hη,
    hp₁.trans (le_max_left _ _), fun p hp x hx ↦ ?_⟩
  have hpold : p₁ < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hpzero : 0 < p := lt_of_le_of_lt hp₁ hpold
  have hpε : 2 + η < p * ε :=
    (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hp)
  refine ⟨lt_of_lt_of_le hpε (mul_le_mul_of_nonneg_left (hbounds x hx).1 hpzero.le), ?_⟩
  exact (hlarge p hpold x hx).2

/-- The second assertion of Lemma 4.5: the relaxed cone condition (4.21) holds with a common
positive additive gap in both inequalities for every parameter and every sufficiently large
amplitude. -/
theorem compact_relaxedCone_gap {K : Set X} (hK : IsCompact K)
    {a b w : X → ℝ} (ha : ContinuousOn a K) (hb : ContinuousOn b K)
    (hw : ContinuousOn w K) (hapos : ∀ x ∈ K, 0 < a x)
    (hfirst : ∀ x ∈ K, 0 < a x - b x * w x)
    (hsecond : ∀ x ∈ K,
      2 * b x * w x + b x ^ 2 / a x + (a x - 2) * w x ^ 2 < 2) :
    ∃ η p₀ : ℝ, 0 < η ∧ 0 ≤ p₀ ∧ ∀ p : ℝ, p₀ < p → ∀ x ∈ K,
      2 + η < p * (1 - b x * w x / a x) ∧
        a x * (1 + (b x / a x) ^ 2) + η <
          coneBound (p * (1 - b x * w x / a x)) (p * (w x + b x / a x)) := by
  have hane : ∀ x ∈ K, a x ≠ 0 := fun x hx ↦ ne_of_gt (hapos x hx)
  apply compact_normalized_cone_gap hK
  · exact continuousOn_const.sub ((hb.mul hw).div ha hane)
  · exact hw.add (hb.div ha hane)
  · exact ha.mul (continuousOn_const.add ((hb.div ha hane).pow 2))
  · intro x hx
    apply sub_pos.mpr
    exact (div_lt_one (hapos x hx)).mpr (by linarith [hfirst x hx])
  · intro x hx
    have h := normalized_test_negative (hapos x hx) (hsecond x hx)
    linarith

/-- Coordinates `(P,J,v)` for a stress cone datum, with the product metric. -/
abbrev ConeDatum := ℝ × ℝ × ℝ

/-- The exact open true cone, retaining the square-root inequality. -/
@[expose] def trueCone : Set ConeDatum :=
  {z | 2 < z.2.2 ∧ 2 < z.1 ∧ z.2.2 < coneBound z.1 z.2.1}

/-- The square-root cone bound is continuous in the cone coordinates. -/
theorem continuous_coneBound : Continuous (fun z : ConeDatum ↦ coneBound z.1 z.2.1) := by
  unfold coneBound
  exact (continuous_fst.add ((continuous_fst.comp continuous_snd).pow 2 |>.div_const 4)).sub
    (((continuous_fst.comp continuous_snd).abs).mul
      (((continuous_fst.sub continuous_const).div_const 2).add
        ((continuous_fst.comp continuous_snd).pow 2 |>.div_const 16)).sqrt)

/-- The true cone is open. -/
theorem isOpen_trueCone : IsOpen trueCone :=
  (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (continuous_snd.comp continuous_snd) continuous_coneBound))

end NavierStokes.UniformCone
