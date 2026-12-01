/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Main
import BoussinesqBlowup.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Support

-- The copyright header ends with the notice that the file is modified from fluid_lean, which
-- Mathlib's header linter does not accept after the authors line.
set_option linter.style.header false

/-!
# The rescaling of the buoyancy constant

`GradientBlowupAt κ` is the body of the blowup statement `GradientBlowup` for one buoyancy constant
`κ`, and `GradientBlowup` is the body for every `κ > 0` (`gradientBlowup_iff`).
`boussinesq_rescale` passes from the body at one `κ' > 0` to the body at every `κ > 0`: it
multiplies the temperature and its force by `c = κ' / κ` and keeps the velocity, the pressure, the
velocity force and the time `T`.

## Main results

* `BoussinesqBlowup.GradientBlowupAt` and `BoussinesqBlowup.gradientBlowup_iff`: the body of the
  statement for one buoyancy constant, and `GradientBlowup` as the body for every `κ > 0`.
* `BoussinesqBlowup.boussinesq_rescale`: the body at one `κ' > 0` gives the body at every `κ > 0`.

## How it works

With `κ c = κ'` the buoyancy term `κ (c θ)` of the scaled solution is the term `κ' θ` of the given
one, so the momentum equation is unchanged, and the temperature equation is linear in `(θ, fθ)`
for a fixed velocity. Smoothness, oddness, compact support, finite energy and the bounds on the
derivatives of the force survive a constant factor. The staircase keeps its times and has its
heights multiplied by `c`, as the gradient of the temperature is. Uniqueness transfers because a
competing solution at `κ`, with its temperature divided by `c`, is a competing solution at `κ'`.
All of this holds for every solution family of the statement, not only for a constructed one.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup

/-- The body of the blowup statement for one buoyancy constant `κ`: a time `T > 0`, a staircase of
heights for `T`, and a smooth odd classical solution of the forced Boussinesq system on `[0, T)`
with smooth odd forces and compactly supported data, in the Lipschitz class up to every earlier
time, whose temperature stays bounded while its gradient reaches half the height of the current
stage and the heights tend to infinity, whose vorticity is unbounded near `T`, and which is
unique among Lipschitz class solutions with the same forces and data. -/
@[expose] def GradientBlowupAt (κ : ℝ) : Prop :=
  ∃ (T : ℝ) (_ : 0 < T) (S : Staircase T)
    (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2),
    ClassicalBoussinesq κ T θ p u fu fθ ∧ (∀ t ∈ Ico 0 T, InClassP (θ t) (u t)) ∧
    (∀ t ∈ Ico 0 T, InClassP (fθ t) (fu t)) ∧
    (∀ T' < T, 0 < T' → InLipschitzClass κ T' θ u fθ fu) ∧
    HasCompactSupport (θ 0) ∧ HasCompactSupport (u 0) ∧
    SmoothForce T (fun z ↦ fθ z.1 z.2) ∧ (∀ i : Fin 2, SmoothForce T (fun z ↦ (fu z.1 z.2) i)) ∧
    (∀ τ ∈ Ico 0 T, ∃ x, gradSize (θ τ) x ≥ S.A (S.stage τ) / 2) ∧
    Tendsto (fun τ ↦ S.A (S.stage τ)) (𝓝[<] T) atTop ∧
    (∃ M, ∀ τ ∈ Ico 0 T, ∀ x, |θ τ x| ≤ M) ∧
    (∀ M : ℝ, ∃ᶠ τ in 𝓝[<] T, ∃ x, |curl2 (u τ) x| ≥ M) ∧
    (∀ T' < T, 0 < T' → ∀ θ' u', InLipschitzClass κ T' θ' u' fθ fu →
        θ' 0 = θ 0 → u' 0 = u 0 → ∀ t ∈ Icc 0 T', θ' t = θ t ∧ u' t = u t)

/-- The statement is the body for every `κ > 0`. -/
theorem gradientBlowup_iff : GradientBlowup ↔ ∀ κ : ℝ, 0 < κ → GradientBlowupAt κ := by rfl

/-- The time derivative commutes with a constant factor. -/
private theorem boussinesq_rescale_aux_pdt (c : ℝ) (θ : ℝ → R2 → ℝ) (t : ℝ) (x : R2) :
    pdt (fun τ y ↦ c * θ τ y) t x = c * pdt θ t x := by
  unfold pdt
  exact derivWithin_const_mul_field c

/-- The gradient size scales by `|c|`. -/
private theorem boussinesq_rescale_aux_gradSize (c : ℝ) (g : R2 → ℝ) (x : R2) :
    gradSize (fun y ↦ c * g y) x = |c| * gradSize g x := by
  unfold gradSize
  rw [show (fun y ↦ c * g y) = c • g from rfl, fderiv_const_smul_field, Pi.smul_apply,
      norm_smul, Real.norm_eq_abs]

/-- Rescaling the temperature and its force by `c` with `κ c = κ'` keeps a solution in the
Lipschitz class, passing from the constant `κ'` to `κ`. -/
private theorem boussinesq_rescale_aux_lip {κ κ' c T' : ℝ} (hκc : κ * c = κ') {θ : ℝ → R2 → ℝ}
    {u : ℝ → R2 → R2}
    {fθ : ℝ → R2 → ℝ} {fu : ℝ → R2 → R2} (h : InLipschitzClass κ' T' θ u fθ fu) :
    InLipschitzClass κ T' (fun t x ↦ c * θ t x) u (fun t x ↦ c * fθ t x) fu := by
  obtain ⟨hlip, ⟨M, hM⟩, ⟨G, hG⟩, hdiv, hθae, hweak⟩ := h
  refine ⟨?_, ⟨max M (|c| * M), fun t ht ↦ ?_⟩, ⟨max G (|c| * G), fun t ht x ↦ ?_⟩, hdiv, ?_, ?_⟩
  · set L : ℝ × R2 →L[ℝ] ℝ × R2 :=
      ContinuousLinearMap.prodMap (c • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ R2)
    have hfun : (fun z : ℝ × R2 ↦ (c * θ z.1 z.2, u z.1 z.2)) =
        L ∘ (fun z : ℝ × R2 ↦ (θ z.1 z.2, u z.1 z.2)) := by
      rfl
    rw [hfun]
    intro x hx
    obtain ⟨K, t, ht, hKt⟩ := hlip hx
    exact ⟨_, t, ht, L.lipschitzWith.comp_lipschitzOnWith hKt⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hM t ht
    refine ⟨h1, h2.const_mul c, h3.trans (le_max_left _ _), ?_⟩
    have : (fun x ↦ c * θ t x) = c • θ t := rfl
    rw [this, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
        ENNReal.toReal_ofReal (abs_nonneg c)]
    exact (mul_le_mul_of_nonneg_left h4 (abs_nonneg c)).trans (le_max_right _ _)
  · obtain ⟨h1, h2⟩ := hG t ht x
    refine ⟨?_, h2.trans (le_max_left _ _)⟩
    have : (fun y ↦ c * θ t y) = c • θ t := rfl
    rw [this, fderiv_const_smul_field, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg c)).trans (le_max_right _ _)
  · filter_upwards [hθae] with z hz
    rw [boussinesq_rescale_aux_pdt, advect_const_mul, ← mul_add, hz]
  · intro φ h1 h2 h3 h4
    have := hweak φ h1 h2 h3 h4
    have hκ : ∀ a : ℝ, κ * (c * a) = κ' * a := fun a ↦ by rw [← mul_assoc, hκc]
    simp_rw [hκ]
    exact this

/-- A constant multiple of a smooth force is a smooth force. -/
private theorem boussinesq_rescale_aux_force (c T : ℝ) {F : ℝ × R2 → ℝ} (h : SmoothForce T F) :
    SmoothForce T (fun z ↦ c * F z) := by
  obtain ⟨hs, ⟨Rb, hRb⟩, hb⟩ := h
  refine ⟨contDiffOn_const.mul hs, ⟨Rb, fun t ht x hx ↦ by
    rw [hRb t ht x hx, mul_zero]⟩, fun k ↦ ?_⟩
  obtain ⟨M, hM⟩ := hb k
  refine ⟨|c| * M, fun z hz ↦ ?_⟩
  have hu : UniqueDiffOn ℝ (Ico (0 : ℝ) T ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  have hf : ContDiffWithinAt ℝ k F (Ico 0 T ×ˢ univ) z := (hs z hz).of_le (by exact_mod_cast le_top)
  have : (fun z ↦ c * F z) = c • F := rfl
  rw [this, iteratedFDerivWithin_const_smul_apply hf hu hz, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hM z hz) (abs_nonneg c)

/-- Rescaling the temperature and its force by `c` with `κ c = κ'` turns a classical solution at
`κ'` into one at `κ`. -/
private theorem boussinesq_rescale_aux_classical {κ κ' c T : ℝ} (hκc : κ * c = κ')
    {θ p : ℝ → R2 → ℝ}
    {u fu : ℝ → R2 → R2}
    {fθ : ℝ → R2 → ℝ} (h : ClassicalBoussinesq κ' T θ p u fu fθ) :
    ClassicalBoussinesq κ T (fun t x ↦ c * θ t x) p u fu (fun t x ↦ c * fθ t x) := by
  obtain ⟨hsθ, hsu, hsp, hdiv, hen, heqθ, hequ⟩ := h
  refine ⟨contDiffOn_const.mul hsθ, hsu, hsp, hdiv, fun t ht ↦
      ⟨(hen t ht).1, (hen t ht).2.const_mul c⟩,
    fun t ht x ↦ ?_, fun t ht x i ↦ ?_⟩
  · rw [boussinesq_rescale_aux_pdt, advect_const_mul, ← mul_add, heqθ t ht x]
  · rw [hequ t ht x i, ← hκc]; ring

/-- A staircase with all heights multiplied by `c > 0` and the same stages. -/
theorem boussinesq_rescale_aux_staircase {T : ℝ} (c : ℝ) (hc : 0 < c) (S : Staircase T) :
    ∃ S' : Staircase T, (∀ τ, S'.stage τ = S.stage τ) ∧ ∀ n, S'.A n = c * S.A n := by
  refine ⟨⟨S.t, (fun n ↦ c * S.A n), S.t_zero, S.t_strictMono, S.t_lt, S.t_tendsto,
      (fun n ↦ mul_pos hc (S.A_pos n)),
    (fun q ↦ ?_)⟩, fun τ ↦ rfl, fun n ↦ rfl⟩
  filter_upwards [S.superexp q] with n hn
  have := mul_le_mul_of_nonneg_left hn hc.le
  nlinarith

/-- The rescaling of the buoyancy constant: the body of the statement at one `κ' > 0` gives it at
every `κ > 0`. -/
theorem boussinesq_rescale (κ κ' : ℝ) (hκ : 0 < κ) (hκ' : 0 < κ') (h : GradientBlowupAt κ') :
    GradientBlowupAt κ := by
  obtain ⟨T, hT, S, θ', p, fθ', u, fu, hcl, hP, hPf, hL, hcθ, hcu, hfθ, hfu, hread,
      htend, hbd, hvort, huniq⟩ := h
  set c : ℝ := κ' / κ with hc
  have hcpos : 0 < c := div_pos hκ' hκ
  have hκc : κ * c = κ' := by rw [hc]; field_simp
  have hc' : κ' * c⁻¹ = κ := by rw [hc, inv_div]; field_simp
  obtain ⟨S', hstage, hA⟩ := boussinesq_rescale_aux_staircase c hcpos S
  refine ⟨T, hT, S', fun t x ↦ c * θ' t x, p, fun t x ↦ c * fθ' t x, u, fu,
    boussinesq_rescale_aux_classical hκc hcl, ?_, ?_, fun T' hT' hT'0 ↦
      boussinesq_rescale_aux_lip hκc (hL T' hT' hT'0),
    ?_, hcu, ?_, hfu, ?_, ?_, ?_, hvort, ?_⟩
  · intro t ht; obtain ⟨h1, h2⟩ := hP t ht
    exact ⟨fun x ↦ by change c * θ' t (-x) = -(c * θ' t x); rw [h1]; ring, h2⟩
  · intro t ht; obtain ⟨h1, h2⟩ := hPf t ht
    exact ⟨fun x ↦ by change c * fθ' t (-x) = -(c * fθ' t x); rw [h1]; ring, h2⟩
  · change HasCompactSupport (fun x ↦ c * θ' 0 x)
    exact hcθ.mul_left
  · exact boussinesq_rescale_aux_force c T hfθ
  · intro τ hτ
    obtain ⟨x, hx⟩ := hread τ hτ
    refine ⟨x, ?_⟩
    rw [hA, hstage, ge_iff_le]
    have h1 : gradSize (fun y ↦ c * θ' τ y) x = |c| * gradSize (θ' τ) x :=
      boussinesq_rescale_aux_gradSize c (θ' τ) x
    change _ ≤ gradSize (fun y ↦ c * θ' τ y) x
    rw [h1, abs_of_pos hcpos]
    have := hx.le
    nlinarith
  · have : (fun τ ↦ S'.A (S'.stage τ)) = fun τ ↦ c * S.A (S.stage τ) := by funext τ; rw [hA, hstage]
    rw [this]; exact htend.const_mul_atTop hcpos
  · obtain ⟨M, hM⟩ := hbd
    exact ⟨|c| * M, fun τ hτ x ↦ by
      change |c * θ' τ x| ≤ _; rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          (hM τ hτ x) (abs_nonneg c)⟩
  · intro T' hT' hT'0 θ'' u'' hL'' h0θ h0u t ht
    have hL2 : InLipschitzClass κ' T' (fun t x ↦ c⁻¹ * θ'' t x) u''
        (fun t x ↦ c⁻¹ * (c * fθ' t x)) fu :=
      boussinesq_rescale_aux_lip hc' hL''
    have hff : (fun t x ↦ c⁻¹ * (c * fθ' t x)) = fθ' := by
      funext t x; rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
    rw [hff] at hL2
    have h0' : (fun x ↦ c⁻¹ * θ'' 0 x) = θ' 0 := by
      funext x; rw [h0θ]; change c⁻¹ * (c * θ' 0 x) =
          θ' 0 x; rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
    obtain ⟨h1, h2⟩ := huniq T' hT' hT'0 (fun t x ↦ c⁻¹ * θ'' t x) u'' hL2 h0' h0u t ht
    refine ⟨?_, h2⟩
    funext x
    have := congrFun h1 x
    change θ'' t x = c * θ' t x
    have h3 : c⁻¹ * θ'' t x = θ' t x := this
    rw [← h3, ← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]

end BoussinesqBlowup
