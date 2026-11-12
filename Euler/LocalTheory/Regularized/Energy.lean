/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Regularized.Flow

/-!
# Energy bounds for regularized Euler flows

A nonnegative energy `X` with `X' ≤ C(1+X)²` and `C·T ≤ (1+X(0))⁻¹/2` stays below
`2X(0)+1` on `[0,T]`. The regularized equation satisfies the tame energy inequality
`E_m' ≤ tameEnergyConstant m·M·E_m` whenever `M` bounds the three words, and the quadratic
form of it for `m = 3`. Together these give the common interval `regularizedTime A` and a
three-word bound `regularizedH3 A` that do not depend on the mollifier. Grönwall then gives
bounds of every order on the same interval. This is the regularized form of (5.2) in §5.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

section

noncomputable section

namespace EulerOrdinarySobolev

open Set

/-- A nonnegative energy with `X' ≤ C(1+X)²` and `C·T ≤ (1+X(0))⁻¹/2` satisfies
`X ≤ 2X(0)+1` on `[0,T]`. -/
private theorem quadratic_energy_bound (T C : ℝ) (hT : 0 ≤ T)
    (X X' : ℝ → ℝ) (hX : ContinuousOn X (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ X t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (X' t) (Icc 0 T) t)
    (hb : ∀ t ∈ Icc 0 T, X' t ≤ C * (1 + X t) ^ 2)
    (hC : 0 ≤ C) (hsmall : C * T ≤ (1 + X 0)⁻¹ / 2)
    (t : ℝ) (ht : t ∈ Icc 0 T) : X t ≤ 2 * X 0 + 1 := by
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hp (r : ℝ) (hr : r ∈ Icc 0 T) : 0 < 1 + X r := by linarith [hpos r hr]
  let f (r : ℝ) := (1 + X r)⁻¹ + C * r
  let f' (r : ℝ) := -(X' r) / (1 + X r) ^ 2 + C
  have hc : ContinuousOn f (Icc 0 T) :=
    ((continuousOn_const.add hX).inv₀ (fun r hr ↦ (hp r hr).ne')).add
      (continuous_const.mul continuous_id).continuousOn
  have hfd (r : ℝ) (hr : r ∈ Icc 0 T) : HasDerivWithinAt f (f' r) (Icc 0 T) r := by
    have hi := ((hd r hr).const_add 1).inv (hp r hr).ne'
    have hl := ((hasDerivAt_id r).const_mul C).hasDerivWithinAt (s := Icc 0 T)
    simpa only [f, f', id_eq, mul_one, Pi.inv_apply] using hi.fun_add hl
  have hfn (r : ℝ) (hr : r ∈ Icc 0 T) : 0 ≤ f' r := by
    have hdv : X' r / (1 + X r) ^ 2 ≤ C := (div_le_iff₀ (sq_pos_of_pos (hp r hr))).mpr (by grind)
    dsimp [f']
    rw [neg_div]
    linarith
  have hm : MonotoneOn f (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hc
      (fun r hr ↦ (hfd r (interior_subset hr)).mono interior_subset)
      (fun r hr ↦ hfn r (interior_subset hr))
  have hmono := hm hz ht ht.1
  dsimp [f] at hmono
  have hCt : C * t ≤ (1 + X 0)⁻¹ / 2 :=
    (mul_le_mul_of_nonneg_left ht.2 hC).trans hsmall
  have hi : (1 : ℝ) / (2 * (1 + X 0)) ≤ 1 / (1 + X t) := by cas
  have hcross := (div_le_div_iff₀ (mul_pos (by norm_num) (hp 0 hz)) (hp t ht)).mp hi
  nlinarith

end EulerOrdinarySobolev

end

end

section

/-! Uniform energy bounds for the regularized flows. Symmetry
and translation commutation transfer the exact energy production to
the smoothed velocity, where the checked Euler cancellations apply. -/

noncomputable section

namespace EulerOrdinarySobolev

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal Euler.VolterraConvolution Finset
open scoped ContDiff Topology

namespace SmoothingOperator

variable (S : SmoothingOperator)

/-- The pairing of a word derivative of `A` with that of the regularized right side, rewritten as a
pairing against the smoothed field. -/
private theorem rhs_pairing (A : SmoothL2Field ℝ^3) {n : ℕ} (w : Fin n → Fin 3) :
    ⟪(wordField A w).toLp, (wordField (S.rhs A.toLp) w).toLp⟫_ℝ=
      ⟪(wordField (S.field A.toLp) w).toLp,
        (wordField (fieldNeg (advectionField (S.field A.toLp) (S.field A.toLp))) w).toLp⟫_ℝ := by
  simp only [rhs, wordField_neg, toLp_fieldNeg, inner_neg_right, field_word, ← S.symmetric]

/-- The tame energy inequality for the regularized right side. -/
private theorem rhs_energy (A : SmoothL2Field ℝ^3) (m : ℕ) (hm : 3 ≤ m)
    (M : ℝ) (hM : WordBound 3 M A) :
    integerEnergyProduction m A (S.rhs A.toLp) ≤ tameEnergyConstant m * M * wordEnergy m A := by
  let B := S.field A.toLp
  have he : fieldNeg (advectionField B B) = eulerRhs B (fieldSub B B) := by
    apply field_ext
    funext x
    simp only [fieldNeg_field, advectionField_field, eulerRhs_field, fieldSub_field, sub_self,
        sub_zero]
  have hp : (fieldSub B B).toLp ∈ gradientSpace := by
    rw [toLp_fieldSub, sub_self]
    exact gradientSpace.zero_mem
  have hb : B.toLp ∈ solenoidalSpace := by
    rw [field_toLp]
    exact S.solenoidal _
  have hx : integerEnergyProduction m A (S.rhs A.toLp) =
      integerEnergyProduction m B (eulerRhs B (fieldSub B B)) := by
    simp only [integerEnergyProduction, S.rhs_pairing, ← he, B]
  rw [hx]
  apply (integer_energy_tame B (fieldSub B B) m hm M
    (S.field_wordBound A 3 M hM) (S.field_divergence A.toLp) hb hp).trans
  exact mul_le_mul_of_nonneg_left (S.field_energy_le A m)
    (mul_nonneg (tameEnergyConstant_nonneg m) (wordBound_nonneg hM))

end SmoothingOperator

namespace RegularizedEvolution

variable {S : SmoothingOperator} {T : ℝ} {hT : 0 ≤ T} (U : RegularizedEvolution S T hT)

/-- The `m`-word energy of a regularized evolution as a continuous path. -/
def energy (m : ℕ) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ wordEnergy m (U.velocity t), wordEnergy_continuous U.velocity U.velocity_continuous m⟩

/-- The energy production of a regularized evolution, the derivative of `energy`. -/
def energyDerivative (m : ℕ) (t : Icc (0 : ℝ) T) : ℝ :=
  integerEnergyProduction m (U.velocity t) (U.derivative t)

/-- `energy m` has derivative `energyDerivative m` within `[0,T]`. -/
private theorem energy_time (m : ℕ) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (U.energy m)) (U.energyDerivative m t) (Icc (0 : ℝ) T) t := by
  apply wordEnergy_hasDerivWithinAt T hT U.velocity U.derivative
    U.velocity_continuous U.derivative_continuous
  intro r hr x
  exact (U.pointwise_time ⟨r, hr.1.le, hr.2.le⟩ x).hasDerivAt (Icc_mem_nhds hr.1 hr.2)

/-- The tame bound `E_m' ≤ tameEnergyConstant m·M·E_m` along a regularized evolution. -/
private theorem energy_tame (m : ℕ) (hm : 3 ≤ m) (M : ℝ) (t : Icc (0 : ℝ) T)
    (hM : WordBound 3 M (U.velocity t)) :
    U.energyDerivative m t ≤ tameEnergyConstant m * M * U.energy m t :=
  S.rhs_energy (U.velocity t) m hm M hM

/-- The quadratic bound `E_3' ≤ tameEnergyConstant 3·(1+E_3)²`. -/
private theorem energy_quadratic (t : Icc (0 : ℝ) T) :
    U.energyDerivative 3 t ≤ tameEnergyConstant 3 * (1 + U.energy 3 t) ^ 2 := by
  have h := U.energy_tame 3 (le_refl 3) _ t (wordBound_sqrt_energy 3 (U.velocity t))
  change U.energyDerivative 3 t ≤
      tameEnergyConstant 3 * Real.sqrt (U.energy 3 t) * U.energy 3 t at h
  apply h.trans
  have hx : 0 ≤ U.energy 3 t := wordEnergy_nonneg 3 _
  have hr : 0 ≤ Real.sqrt (U.energy 3 t) := Real.sqrt_nonneg _
  have hs := Real.sq_sqrt hx
  have hsq : Real.sqrt (U.energy 3 t) * U.energy 3 t ≤ (1 + U.energy 3 t) ^ 2 := by nlinarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsq (tameEnergyConstant_nonneg 3)

/-- On a short enough interval the three-word energy stays below `2E_3(0)+1`. -/
private theorem short_energy
    (hsmall : tameEnergyConstant 3 * T ≤ (1 + U.energy 3 ⟨0, le_rfl, hT⟩)⁻¹ / 2)
    (t : Icc (0 : ℝ) T) : U.energy 3 t ≤ 2 * U.energy 3 ⟨0, le_rfl, hT⟩ + 1 := by
  have hp (r : ℝ) (hr : r ∈ Icc 0 T) : projIcc 0 T hT r = ⟨r, hr⟩ := projIcc_of_mem hT hr
  have h := quadratic_energy_bound T (tameEnergyConstant 3) hT
    (extendPath T hT (U.energy 3)) (fun r ↦ U.energyDerivative 3 (projIcc 0 T hT r))
    ((U.energy 3).continuous.comp continuous_projIcc).continuousOn
    (fun r _hr ↦ wordEnergy_nonneg 3 (U.velocity (projIcc 0 T hT r)))
    (fun r hr ↦ by simpa only [hp r hr] using U.energy_time 3 ⟨r, hr⟩)
    (fun r _hr ↦ U.energy_quadratic (projIcc 0 T hT r)) (tameEnergyConstant_nonneg 3)
    (by simpa only [extendPath, hp 0 ⟨le_rfl, hT⟩] using hsmall) t t.property
  simpa only [extendPath, hp (t : ℝ) t.property, hp 0 ⟨le_rfl, hT⟩] using h

/-- Grönwall bound `E_m(t) ≤ E_m(0)·exp(tameEnergyConstant m·M·T)` under a three-word bound `M`. -/
private theorem energy_uniform (m : ℕ) (hm : 3 ≤ m) (M : ℝ)
    (hM : ∀ t, WordBound 3 M (U.velocity t)) (t : Icc (0 : ℝ) T) :
    wordEnergy m (U.velocity t) ≤ wordEnergy m (U.velocity ⟨0, le_rfl, hT⟩) *
      Real.exp (tameEnergyConstant m * M * T) := by
  have hd (r : ℝ) (hr : r ∈ Ico 0 T) :
      HasDerivWithinAt (extendPath T hT (U.energy m))
        (U.energyDerivative m (projIcc 0 T hT r)) (Icc 0 T) r := by
    simpa only [projIcc_of_mem hT (show r ∈ Icc 0 T from ⟨hr.1, hr.2.le⟩)] using
      U.energy_time m ⟨r, hr.1, hr.2.le⟩
  have he := linear_stability_within (extendPath T hT (U.energy m))
    (fun r ↦ U.energyDerivative m (projIcc 0 T hT r)) (tameEnergyConstant m * M) T
    ((U.energy m).continuous.comp continuous_projIcc).continuousOn hd
    (fun r _hr ↦ U.energy_tame m hm M (projIcc 0 T hT r) (hM _)) t t.property
  have hi : wordEnergy m (U.velocity t) ≤ wordEnergy m (U.velocity ⟨0, le_rfl, hT⟩) *
      Real.exp (tameEnergyConstant m * M * t) := by
    simpa only [extendPath, projIcc_of_mem hT t.property,
      projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩), energy, ContinuousMap.coe_mk]
          using he
  apply hi.trans
  apply mul_le_mul_of_nonneg_left _ (wordEnergy_nonneg m _)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left t.property.2
    (mul_nonneg (tameEnergyConstant_nonneg m) (wordBound_nonneg (hM t)))

end RegularizedEvolution

/-- The common existence time `(2(1+tameEnergyConstant 3)(1+E_3(A)))⁻¹` of the regularized flows
started at `A`. -/
def regularizedTime (A : SmoothL2Field ℝ^3) : ℝ :=
  (2 * (1 + tameEnergyConstant 3) * (1 + wordEnergy 3 A))⁻¹

/-- The common existence time is positive. -/
theorem regularizedTime_pos (A : SmoothL2Field ℝ^3) : 0 < regularizedTime A := by
  have := tameEnergyConstant_nonneg 3
  have := wordEnergy_nonneg 3 A
  unfold regularizedTime
  positivity

/-- The three-word bound `√(2E_3(A)+1)` on `[0, regularizedTime A]`. -/
def regularizedH3 (A : SmoothL2Field ℝ^3) : ℝ := Real.sqrt (2 * wordEnergy 3 A + 1)

/-- Every regularized evolution from `A` has three-word bound `regularizedH3 A` up to
`regularizedTime A`. -/
private theorem regularized_h3 (A : SmoothL2Field ℝ^3) {S : SmoothingOperator}
    (U : RegularizedEvolution S (regularizedTime A) (regularizedTime_pos A).le)
    (hinit : U.velocity ⟨0, le_rfl, (regularizedTime_pos A).le⟩ = A)
    (t : Icc (0 : ℝ) (regularizedTime A)) : WordBound 3 (regularizedH3 A) (U.velocity t) := by
  have he : U.energy 3 ⟨0, le_rfl, (regularizedTime_pos A).le⟩ = wordEnergy 3 A :=
      congrArg (wordEnergy 3) hinit
  have hc : 0 < 1 + tameEnergyConstant 3 := by linarith [tameEnergyConstant_nonneg 3]
  have ha : 0 < 1 + wordEnergy 3 A := by linarith [wordEnergy_nonneg 3 A]
  have hs : tameEnergyConstant 3 * regularizedTime A ≤ (1 + wordEnergy 3 A)⁻¹ / 2 := by
    calc
      _ ≤ (1 + tameEnergyConstant 3) * regularizedTime A := by grind
      _ = _ := by unfold regularizedTime; field_simp [hc.ne', ha.ne']
  have hu := U.short_energy (by simpa only [he] using hs) t
  rw [he] at hu
  intro n hn w
  exact (wordBound_sqrt_energy 3 (U.velocity t) n hn w).trans (Real.sqrt_le_sqrt hu)

/-- Every regularized evolution from `A` has tensor norms of order `q` bounded independently of
the mollifier up to `regularizedTime A`. -/
theorem regularized_all_order (A : SmoothL2Field ℝ^3) (q : ℕ) :
    ∃ C : ℝ, ∀ (S : SmoothingOperator)
      (U : RegularizedEvolution S (regularizedTime A) (regularizedTime_pos A).le),
      U.velocity ⟨0, le_rfl, (regularizedTime_pos A).le⟩ = A →
      ∀ t, tensorNorm q (U.velocity t) ≤ C := by
  let m := max 3 q
  refine ⟨wordCount q * Real.sqrt (wordEnergy m A *
    Real.exp (tameEnergyConstant m * regularizedH3 A * regularizedTime A)), ?_⟩
  intro S U hinit t
  have hu := U.energy_uniform m (le_max_left 3 q) (regularizedH3 A)
    (regularized_h3 A U hinit) t
  rw [hinit] at hu
  apply tensorNorm_le_wordCount
  intro n hn w
  exact (wordBound_sqrt_energy m (U.velocity t) n (hn.trans (le_max_right 3 q)) w).trans
    (Real.sqrt_le_sqrt hu)

end EulerOrdinarySobolev

end

end
