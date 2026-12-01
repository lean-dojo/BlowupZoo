/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.OperatorEnergy
public import PDE.CoordinateSystems.Spherical.CompactifiedFrameField
import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Parity
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The operator energy of a finite-rank field as a node sum

The energy of `a - P` with `a = L_A φ + ∇π` and `P = tableField s p` a velocity table field is
`s³ · 4π (S₁ + 2 S₂)` with `S₁` the quadrant rule of the squared velocity tables less `p` and the
squared pressure tables and `S₂` the rule with weight `cos β` of the cross table
`∑ₖ (V_k - p_k) G̃_k` (`integral_sq_fieldOperator_sub_eq_nodes`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open CAS.Analysis
open SpectralProfile.CompactifiedTrig MeasureTheory Set
open scoped Topology RealInnerProductSpace BigOperators ENNReal

variable {M L N₁ K₁ : ℕ}

namespace DecayingCoefficients

variable (B : DecayingCoefficients M L) (A : SpectralProfile.CandidateCoefficients N₁ K₁)

/-! ### Parities of the pressure tables -/

/-- The pressure tables are even in `β` about `0` and odd about `π/2`. -/
theorem fieldPressureTrig_parityAtβ {Nβ Nθ : ℕ} (h₁ : 2 * M + 3 ≤ Nβ) (h₂ : 2 * L ≤ Nθ)
    (k : Fin 3) :
    (B.fieldPressureTrig Nβ Nθ k).ParityAtβ 0 true ∧
      (B.fieldPressureTrig Nβ Nθ k).ParityAtβ (Real.pi / 2) false := by
  have hP0 : B.pressureTrig.ParityAtβ 0 true :=
    parityAtβ_true_iff.mpr B.pressureCoefficients.pressureTrig_isEvenAtβ_zero
  have hPπ : B.pressureTrig.ParityAtβ (Real.pi / 2) false :=
    parityAtβ_false_iff.mpr B.pressureCoefficients.pressureTrig_isOddAtβ_pi_div_two
  refine ⟨?_, ?_⟩ <;> fin_cases k <;>
    simp only [fieldPressureTrig, pressureGradient, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] <;>
    trig_parity

/-- The angular parities of the pressure tables: radial even about `0` and `π/2`, polar odd
about both, swirl zero. -/
theorem fieldPressureTrig_parityAtθ {Nβ Nθ : ℕ} (h₁ : 2 * M + 3 ≤ Nβ) (h₂ : 2 * L ≤ Nθ) :
    (B.fieldPressureTrig Nβ Nθ 0).ParityAtθ 0 true ∧
      (B.fieldPressureTrig Nβ Nθ 1).ParityAtθ 0 false ∧
      (B.fieldPressureTrig Nβ Nθ 2).ParityAtθ 0 false ∧
      (B.fieldPressureTrig Nβ Nθ 0).ParityAtθ (Real.pi / 2) true ∧
      (B.fieldPressureTrig Nβ Nθ 1).ParityAtθ (Real.pi / 2) false ∧
      (B.fieldPressureTrig Nβ Nθ 2).ParityAtθ (Real.pi / 2) true := by
  have hP0 : B.pressureTrig.ParityAtθ 0 true :=
    parityAtθ_true_iff.mpr B.pressureCoefficients.pressureTrig_isEvenAtθ_zero
  have hPπ : B.pressureTrig.ParityAtθ (Real.pi / 2) true :=
    parityAtθ_true_iff.mpr B.pressureCoefficients.pressureTrig_isEvenAtθ_pi_div_two
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [fieldPressureTrig, pressureGradient, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    trig_parity

/-- The quotient pressure tables are even in `β` about `0` and `π/2`. -/
theorem fieldPressureQuotientTrig_parityAtβ {Nβ Nθ : ℕ} (h₁ : 2 * M + 2 ≤ Nβ)
    (h₂ : 2 * L ≤ Nθ) (k : Fin 3) :
    (B.fieldPressureQuotientTrig Nβ Nθ k).ParityAtβ 0 true ∧
      (B.fieldPressureQuotientTrig Nβ Nθ k).ParityAtβ (Real.pi / 2) true := by
  have hQ0 := parityAtβ_true_iff.mpr B.pressureQuotientTrig_isEvenAtβ_zero
  have hQπ := parityAtβ_true_iff.mpr B.pressureQuotientTrig_isEvenAtβ_pi_div_two
  refine ⟨?_, ?_⟩ <;> fin_cases k <;>
    simp only [fieldPressureQuotientTrig, pressureQuotientGradient, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] <;>
    trig_parity

/-- The angular parities of the quotient pressure tables, those of the pressure tables. -/
theorem fieldPressureQuotientTrig_parityAtθ {Nβ Nθ : ℕ} (h₁ : 2 * M + 2 ≤ Nβ)
    (h₂ : 2 * L ≤ Nθ) :
    (B.fieldPressureQuotientTrig Nβ Nθ 0).ParityAtθ 0 true ∧
      (B.fieldPressureQuotientTrig Nβ Nθ 1).ParityAtθ 0 false ∧
      (B.fieldPressureQuotientTrig Nβ Nθ 2).ParityAtθ 0 false ∧
      (B.fieldPressureQuotientTrig Nβ Nθ 0).ParityAtθ (Real.pi / 2) true ∧
      (B.fieldPressureQuotientTrig Nβ Nθ 1).ParityAtθ (Real.pi / 2) false ∧
      (B.fieldPressureQuotientTrig Nβ Nθ 2).ParityAtθ (Real.pi / 2) true := by
  have hQ0 := parityAtθ_true_iff.mpr B.pressureQuotientTrig_isEvenAtθ_zero
  have hQπ := parityAtθ_true_iff.mpr B.pressureQuotientTrig_isEvenAtθ_pi_div_two
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [fieldPressureQuotientTrig, pressureQuotientGradient, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    trig_parity

/-! ### The cross table -/

end DecayingCoefficients

/-- Weighted frame tables with the parities of the velocity tables of the operator: even in `β`
about `0` and `π/2`; in `θ` the radial table even about `0` and `π/2`, the polar table odd about
both and the swirl table odd about `0` and even about `π/2`. -/
structure VelocityParity {Dβ Dθ : ℕ} (p : Fin 3 → TrigPoly2 Dβ Dθ ℝ) : Prop where
  /-- All three velocity tables are even in β about zero. -/
  β₀ : ∀ k, (p k).ParityAtβ 0 true
  /-- All three velocity tables are even in β about π/2. -/
  βπ : ∀ k, (p k).ParityAtβ (Real.pi / 2) true
  /-- About θ = 0, the radial table is even and the polar and swirl tables are odd. -/
  θ₀ : (p 0).ParityAtθ 0 true ∧ (p 1).ParityAtθ 0 false ∧ (p 2).ParityAtθ 0 false
  /-- About θ = π/2, the radial and swirl tables are even and the polar table is odd. -/
  θπ : (p 0).ParityAtθ (Real.pi / 2) true ∧ (p 1).ParityAtθ (Real.pi / 2) false ∧
    (p 2).ParityAtθ (Real.pi / 2) true

namespace VelocityParity

variable {Dβ Dθ : ℕ} {p q : Fin 3 → TrigPoly2 Dβ Dθ ℝ}

/-- Componentwise subtraction preserves the velocity boundary parities. -/
theorem sub (hp : VelocityParity p) (hq : VelocityParity q) :
    VelocityParity fun k ↦ p k - q k :=
  ⟨fun k ↦ (hp.β₀ k).sub (hq.β₀ k), fun k ↦ (hp.βπ k).sub (hq.βπ k),
    ⟨hp.θ₀.1.sub hq.θ₀.1, hp.θ₀.2.1.sub hq.θ₀.2.1, hp.θ₀.2.2.sub hq.θ₀.2.2⟩,
    ⟨hp.θπ.1.sub hq.θπ.1, hp.θπ.2.1.sub hq.θπ.2.1, hp.θπ.2.2.sub hq.θπ.2.2⟩⟩

/-- The zero vector of trigonometric tables has all velocity boundary parities. -/
theorem zero : VelocityParity (fun _ ↦ (0 : TrigPoly2 Dβ Dθ ℝ)) :=
  ⟨fun _ θ x ↦ by simp, fun _ θ x ↦ by simp, ⟨fun β x ↦ by simp, fun β x ↦ by simp,
    fun β x ↦ by simp⟩, ⟨fun β x ↦ by simp, fun β x ↦ by simp, fun β x ↦ by simp⟩⟩

/-- The polar and swirl tables vanish on the axis. -/
theorem axis (hp : VelocityParity p) :
    ∀ k, k ≠ 0 → ∀ β, (p k).eval β 0 = 0 ∧ (p k).eval β Real.pi = 0 := by
  intro k hk β
  have odd0 : ∀ q : TrigPoly2 Dβ Dθ ℝ, q.ParityAtθ 0 false → q.eval β 0 = 0 := by
    intro q hq
    have h := hq β 0
    simp only [mul_zero, sub_zero, Bool.cond_false, neg_mul, one_mul] at h
    linarith
  have hπ : ∀ (q : TrigPoly2 Dβ Dθ ℝ) (e : Bool), q.ParityAtθ (Real.pi / 2) e →
      q.eval β Real.pi = cond e 1 (-1) * q.eval β 0 := by
    intro q e hq
    have h := hq β 0
    rwa [show 2 * (Real.pi / 2) - 0 = Real.pi by ring] at h
  rcases (show k = 1 ∨ k = 2 by fin_cases k <;> simp_all) with rfl | rfl
  · have h0 := odd0 _ hp.θ₀.2.1
    exact ⟨h0, by rw [hπ _ _ hp.θπ.2.1, h0, mul_zero]⟩
  · have h0 := odd0 _ hp.θ₀.2.2
    exact ⟨h0, by rw [hπ _ _ hp.θπ.2.2, h0, mul_zero]⟩

/-- The summed squares of tables of the velocity type are symmetric about the equator. -/
theorem sum_sq_pi_sub (hp : VelocityParity p) (β θ : ℝ) :
    ∑ k, (p k).eval β (Real.pi - θ) ^ 2 = ∑ k, (p k).eval β θ ^ 2 := by
  have h : Real.pi - θ = 2 * (Real.pi / 2) - θ := by ring
  rw [Fin.sum_univ_three, Fin.sum_univ_three, h, hp.θπ.1 β θ, hp.θπ.2.1 β θ, hp.θπ.2.2 β θ]
  simp only [Bool.cond_true, Bool.cond_false]
  ring

end VelocityParity

/-- The field with the weighted frame tables `p` at the scale `s`. -/
def tableField {Dβ Dθ : ℕ} (s : ℝ) (p : Fin 3 → TrigPoly2 Dβ Dθ ℝ) : ℝ^3 → ℝ^3 :=
  compactifiedFrameField s fun k β θ ↦ (p k).eval β θ

/-- A table field with positive spatial scale and velocity boundary parities is square
integrable. -/
theorem memLp_two_tableField {Dβ Dθ : ℕ} {s : ℝ} (hs : 0 < s)
    {p : Fin 3 → TrigPoly2 Dβ Dθ ℝ} (hp : VelocityParity p) :
    MemLp (tableField s p) 2 volume :=
  memLp_two_compactifiedFrameField (T := fun k β θ ↦ (p k).eval β θ) hs
    (fun k ↦ (p k).continuous_eval) hp.axis hp.sum_sq_pi_sub

namespace DecayingCoefficients

variable (B : DecayingCoefficients M L) (A : SpectralProfile.CandidateCoefficients N₁ K₁)

/-- The trigonometric field-operator tables have the velocity boundary parities. -/
theorem fieldOperatorTrig_velocityParity : VelocityParity (fieldOperatorTrig A B) :=
  ⟨B.fieldOperatorTrig_parityAtβ_zero A, B.fieldOperatorTrig_parityAtβ_pi_div_two A,
    B.fieldOperatorTrig_parityAtθ_zero A, B.fieldOperatorTrig_parityAtθ_pi_div_two A⟩

/-- The cross table `∑ₖ (V_k - p_k) G̃_k` of the velocity tables less `p` and the quotient pressure
tables. -/
def fieldCrossSubTrig (p : Fin 3 → TrigPoly2 (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) ℝ) :
    TrigPoly2 (2 * N₁ + 2 * M + 6 + (2 * M + 2)) (2 * K₁ + 2 * L + 1 + 2 * L) ℝ :=
  (fieldOperatorTrig A B 0 - p 0).mul (B.fieldPressureQuotientTrig (2 * M + 2) (2 * L) 0) +
    (fieldOperatorTrig A B 1 - p 1).mul (B.fieldPressureQuotientTrig (2 * M + 2) (2 * L) 1) +
    (fieldOperatorTrig A B 2 - p 2).mul (B.fieldPressureQuotientTrig (2 * M + 2) (2 * L) 2)

variable (p : Fin 3 → TrigPoly2 (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) ℝ)

/-- The cross-error table evaluates to the componentwise product of the operator remainder and the
pressure-quotient tables. -/
theorem eval_fieldCrossSubTrig (β θ : ℝ) : (fieldCrossSubTrig B A p).eval β θ =
    ∑ k, (fieldOperatorTrig A B k - p k).eval β θ *
      (B.fieldPressureQuotientTrig (2 * M + 2) (2 * L) k).eval β θ := by
  simp only [fieldCrossSubTrig, eval_add, eval_mul, Fin.sum_univ_three]

/-- With velocity parities for the comparison tables, the cross-error table is even at both
boundaries in each variable. -/
theorem fieldCrossSubTrig_parity (hp : VelocityParity p) :
    (fieldCrossSubTrig B A p).IsEvenAtβ 0 ∧ (fieldCrossSubTrig B A p).IsEvenAtβ (Real.pi / 2) ∧
      (fieldCrossSubTrig B A p).IsEvenAtθ 0 ∧
        (fieldCrossSubTrig B A p).IsEvenAtθ (Real.pi / 2) := by
  have hV := B.fieldOperatorTrig_velocityParity A
  have q := B.fieldPressureQuotientTrig_parityAtβ (Nβ := 2 * M + 2) (Nθ := 2 * L) le_rfl le_rfl
  obtain ⟨y0, y1, y2, x0, x1, x2⟩ :=
    B.fieldPressureQuotientTrig_parityAtθ (Nβ := 2 * M + 2) (Nθ := 2 * L) le_rfl le_rfl
  have a0 := hV.β₀ 0
  have a1 := hV.β₀ 1
  have a2 := hV.β₀ 2
  have b0 := hV.βπ 0
  have b1 := hV.βπ 1
  have b2 := hV.βπ 2
  have a0' := hp.β₀ 0
  have a1' := hp.β₀ 1
  have a2' := hp.β₀ 2
  have b0' := hp.βπ 0
  have b1' := hp.βπ 1
  have b2' := hp.βπ 2
  obtain ⟨z0, z1, z2⟩ := hV.θ₀
  obtain ⟨p0, p1, p2⟩ := hV.θπ
  obtain ⟨z0', z1', z2'⟩ := hp.θ₀
  obtain ⟨p0', p1', p2'⟩ := hp.θπ
  have c0 := (q 0).1
  have c1 := (q 1).1
  have c2 := (q 2).1
  have d0 := (q 0).2
  have d1 := (q 1).2
  have d2 := (q 2).2
  refine ⟨parityAtβ_true_iff.mp ?_, parityAtβ_true_iff.mp ?_, parityAtθ_true_iff.mp ?_,
    parityAtθ_true_iff.mp ?_⟩ <;>
    simp only [fieldCrossSubTrig] <;>
    trig_parity

/-! ### The energy as a node sum -/

/-- The squared weighted frame components of `L_A φ + ∇π - P` summed over the components are
symmetric about the equator. -/
theorem sum_sq_fieldOperator_sub_pi_sub (hp : VelocityParity p) (β θ : ℝ) :
    ∑ k, ((fieldOperatorTrig A B k - p k).eval β (Real.pi - θ) +
        (B.fieldPressureTrig (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) k).eval β
          (Real.pi - θ)) ^ 2 =
      ∑ k, ((fieldOperatorTrig A B k - p k).eval β θ +
        (B.fieldPressureTrig (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) k).eval β θ) ^ 2 := by
  have hv := (B.fieldOperatorTrig_velocityParity A).sub hp
  obtain ⟨p0, p1, p2⟩ := hv.θπ
  obtain ⟨-, -, -, q0, q1, q2⟩ := B.fieldPressureTrig_parityAtθ
    (Nβ := 2 * N₁ + 2 * M + 6) (Nθ := 2 * K₁ + 2 * L + 1) (by omega) (by omega)
  have h : Real.pi - θ = 2 * (Real.pi / 2) - θ := by ring
  rw [Fin.sum_univ_three, Fin.sum_univ_three, h,
    (parityAtθ_true_iff.mp p0) β θ, (parityAtθ_false_iff.mp p1) β θ,
    (parityAtθ_true_iff.mp p2) β θ, (parityAtθ_true_iff.mp q0) β θ,
    (parityAtθ_false_iff.mp q1) β θ, (parityAtθ_true_iff.mp q2) β θ]
  ring

/-- The energy of `L_A φ + ∇π - P`, `P` the field of the tables `p`, as `s³ · 4π` times the
quadrant integral of the squared weighted frame components. -/
theorem lintegral_sq_fieldOperator_sub_eq_quadrant (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (hp : VelocityParity p) :
    ∫⁻ x, ENNReal.ofReal (‖fieldOperator A B x - tableField B.scale p x‖ ^ 2) =
      ENNReal.ofReal (B.scale ^ 3 * (4 * Real.pi *
        ∫ β in (0 : ℝ)..(Real.pi / 2), ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (∑ k, ((fieldOperatorTrig A B k - p k).eval β θ +
            (B.fieldPressureTrig (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) k).eval β θ) ^ 2) *
              Real.sin θ)) :=
  lintegral_sq_norm_eq_quadrant hs
    ((B.memLp_two_fieldOperator A hs (hA ▸ hs)).aestronglyMeasurable.sub
      (memLp_two_tableField hs hp).aestronglyMeasurable)
    (fun _ hx ↦ (B.continuousAt_fieldOperator A hx).sub
      (continuousAt_compactifiedFrameField (T := fun k β θ ↦ (p k).eval β θ) hs
        (fun k ↦ (p k).continuous_eval) hp.axis hx))
    (fun k β θ ↦ (fieldOperatorTrig A B k - p k).eval β θ +
      (B.fieldPressureTrig (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) k).eval β θ)
    (fun k ↦ (fieldOperatorTrig A B k - p k).continuous_eval.add
      (B.fieldPressureTrig _ _ k).continuous_eval)
    (fun _ hβ _ hθ φ k ↦ by
      rw [Pi.sub_apply, inner_sub_right, mul_sub, B.inner_frame_fieldOperator A hs hA hβ hθ φ k,
        tableField, inner_frame_compactifiedFrameField hs hβ hθ φ k, eval_sub]
      ring)
    (B.sum_sq_fieldOperator_sub_pi_sub A p hp)

/-- The quadrant integral of the squared weighted frame components of `L_A φ + ∇π - P` as the
quadrant rule of the squared velocity and pressure tables plus twice the `cos β` rule of the
cross table, for `2N₁ + 2M + 6 < 2N`, `N₁ + 2M + 4 ≤ N` and `2K₁ + 2L + 1 ≤ P`. -/
theorem integral_integral_fieldOperator_sub_eq_nodes (hp : VelocityParity p) {N P : ℕ}
    (hN : 2 * N₁ + 2 * M + 6 < 2 * N) (hN' : N₁ + 2 * M + 4 ≤ N) (hP : 0 < P)
    (hLP : 2 * K₁ + 2 * L + 1 ≤ P) :
    ∫ β in (0 : ℝ)..(Real.pi / 2), ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (∑ k, ((fieldOperatorTrig A B k - p k).eval β θ +
          (B.fieldPressureTrig (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) k).eval β θ) ^ 2) *
            Real.sin θ =
      (∑ j : Fin (N + 1), ∑ n : Fin (P + 1), quarterTrapezoidWeight N j * quarterSinWeight P n *
        ∑ k, ((fieldOperatorTrig A B k - p k).eval (j * Real.pi / (2 * N))
            (n * Real.pi / (2 * P)) ^ 2 +
          (B.fieldPressureTrig (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) k).eval
            (j * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) ^ 2)) +
      2 * ∑ j : Fin (N + 1), ∑ n : Fin (P + 1), quarterSinWeight N j * quarterSinWeight P n *
        (fieldCrossSubTrig B A p).eval (Real.pi / 2 - j * Real.pi / (2 * N))
          (n * Real.pi / (2 * P)) := by
  obtain ⟨V, hVdef⟩ : ∃ V : Fin 3 → TrigPoly2 (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) ℝ,
      V = fun k ↦ fieldOperatorTrig A B k - p k := ⟨_, rfl⟩
  have e : ∀ k, fieldOperatorTrig A B k - p k = V k := fun k ↦ by rw [hVdef]
  simp only [e]
  set G := B.fieldPressureTrig (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1)
  have hv : VelocityParity V := hVdef ▸ (B.fieldOperatorTrig_velocityParity A).sub hp
  have hpt : ∀ β θ, (∑ k, ((V k).eval β θ + (G k).eval β θ) ^ 2) * Real.sin θ =
      (∑ k, ((V k).eval β θ ^ 2 + (G k).eval β θ ^ 2)) * Real.sin θ +
        2 * ((fieldCrossSubTrig B A p).eval β θ * Real.cos β * Real.sin θ) := by
    intro β θ
    have hG : ∀ k, (G k).eval β θ =
        Real.cos β * (B.fieldPressureQuotientTrig (2 * M + 2) (2 * L) k).eval β θ :=
      fun k ↦ B.eval_fieldPressureTrig (by omega) (by omega) le_rfl le_rfl k β θ
    rw [eval_fieldCrossSubTrig]
    simp only [hG, Fin.sum_univ_three, e]
    ring
  simp only [hpt]
  have hc1 : Continuous (Function.uncurry fun β θ ↦
      (∑ k, ((V k).eval β θ ^ 2 + (G k).eval β θ ^ 2)) * Real.sin θ) :=
    (continuous_finsetSum _ fun k _ ↦ ((V k).continuous_eval.pow 2).add
      ((G k).continuous_eval.pow 2)).mul (Real.continuous_sin.comp continuous_snd)
  have hc2 : Continuous (Function.uncurry fun β θ ↦
      2 * ((fieldCrossSubTrig B A p).eval β θ * Real.cos β * Real.sin θ)) :=
    continuous_const.mul (((fieldCrossSubTrig B A p).continuous_eval.mul
      (Real.continuous_cos.comp continuous_fst)).mul (Real.continuous_sin.comp continuous_snd))
  rw [integral_integral_add_of_continuous hc1 hc2]
  congr 1
  · -- the squares, as one family indexed by `Fin 3 ⊕ Fin 3`
    let q : Fin 3 ⊕ Fin 3 → TrigPoly2 (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) ℝ :=
      Sum.elim V G
    have hsum : ∀ β θ, ∑ k, ((V k).eval β θ ^ 2 + (G k).eval β θ ^ 2) =
        ∑ c ∈ Finset.univ, (q c).eval β θ ^ 2 := by
      intro β θ
      rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
      rfl
    simp only [hsum]
    obtain ⟨z0, z1, z2⟩ := hv.θ₀
    obtain ⟨p0, p1, p2⟩ := hv.θπ
    have g := B.fieldPressureTrig_parityAtβ (Nβ := 2 * N₁ + 2 * M + 6)
      (Nθ := 2 * K₁ + 2 * L + 1) (by omega) (by omega)
    obtain ⟨y0, y1, y2, x0, x1, x2⟩ := B.fieldPressureTrig_parityAtθ
      (Nβ := 2 * N₁ + 2 * M + 6) (Nθ := 2 * K₁ + 2 * L + 1) (by omega) (by omega)
    have hβ0 : ∀ c ∈ (Finset.univ : Finset (Fin 3 ⊕ Fin 3)),
        (q c).IsEvenAtβ 0 ∨ (q c).IsOddAtβ 0 := by
      rintro (k | k) _
      · exact Or.inl (parityAtβ_true_iff.mp (hv.β₀ k))
      · exact Or.inl (parityAtβ_true_iff.mp (g k).1)
    have hβπ : ∀ c ∈ (Finset.univ : Finset (Fin 3 ⊕ Fin 3)),
        (q c).IsEvenAtβ (Real.pi / 2) ∨ (q c).IsOddAtβ (Real.pi / 2) := by
      rintro (k | k) _
      · exact Or.inl (parityAtβ_true_iff.mp (hv.βπ k))
      · exact Or.inr (parityAtβ_false_iff.mp (g k).2)
    have hθ0 : ∀ c ∈ (Finset.univ : Finset (Fin 3 ⊕ Fin 3)),
        (q c).IsEvenAtθ 0 ∨ (q c).IsOddAtθ 0 := by
      rintro (k | k) _ <;> simp only [q, Sum.elim_inl, Sum.elim_inr] <;> fin_cases k
      exacts [Or.inl (parityAtθ_true_iff.mp z0), Or.inr (parityAtθ_false_iff.mp z1),
        Or.inr (parityAtθ_false_iff.mp z2), Or.inl (parityAtθ_true_iff.mp y0),
        Or.inr (parityAtθ_false_iff.mp y1), Or.inr (parityAtθ_false_iff.mp y2)]
    have hθπ : ∀ c ∈ (Finset.univ : Finset (Fin 3 ⊕ Fin 3)),
        (q c).IsEvenAtθ (Real.pi / 2) ∨ (q c).IsOddAtθ (Real.pi / 2) := by
      rintro (k | k) _ <;> simp only [q, Sum.elim_inl, Sum.elim_inr] <;> fin_cases k
      exacts [Or.inl (parityAtθ_true_iff.mp p0), Or.inr (parityAtθ_false_iff.mp p1),
        Or.inl (parityAtθ_true_iff.mp p2), Or.inl (parityAtθ_true_iff.mp x0),
        Or.inr (parityAtθ_false_iff.mp x1), Or.inl (parityAtθ_true_iff.mp x2)]
    exact TrigPoly2.integral_integral_sum_sq_mul_sin_eq_rule Finset.univ q hN hP hLP hβ0 hβπ hθ0
      hθπ
  · -- the cross term, by the rule with weight `cos β`
    obtain ⟨e0, eπ, f0, fπ⟩ := B.fieldCrossSubTrig_parity A p hp
    have h2 : ∀ β, ∫ θ in (0 : ℝ)..(Real.pi / 2),
        2 * ((fieldCrossSubTrig B A p).eval β θ * Real.cos β * Real.sin θ) =
          2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
            (fieldCrossSubTrig B A p).eval β θ * Real.cos β * Real.sin θ := fun β ↦
      intervalIntegral.integral_const_mul _ _
    simp only [h2, intervalIntegral.integral_const_mul]
    rw [TrigPoly2.integral_integral_mul_cos_mul_sin_eq_rule (fieldCrossSubTrig B A p) e0 eπ f0 fπ
      (N := N) (P := P) (by omega) (by omega) hP (by omega)]

/-- The energy of `L_A φ + ∇π - P` as `s³ · 4π (S₁ + 2 S₂)`: `S₁` the quadrant rule of the
squared velocity tables less `p` and pressure tables, `S₂` the `cos β` rule of the cross table. -/
theorem integral_sq_fieldOperator_sub_eq_nodes (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (hp : VelocityParity p)
    {N P : ℕ} (hN : 2 * N₁ + 2 * M + 6 < 2 * N) (hN' : N₁ + 2 * M + 4 ≤ N) (hP : 0 < P)
    (hLP : 2 * K₁ + 2 * L + 1 ≤ P) :
    ∫ x, ‖fieldOperator A B x - tableField B.scale p x‖ ^ 2 = B.scale ^ 3 * (4 * Real.pi *
      ((∑ j : Fin (N + 1), ∑ n : Fin (P + 1), quarterTrapezoidWeight N j * quarterSinWeight P n *
        ∑ k, ((fieldOperatorTrig A B k - p k).eval (j * Real.pi / (2 * N))
            (n * Real.pi / (2 * P)) ^ 2 +
          (B.fieldPressureTrig (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) k).eval
            (j * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) ^ 2)) +
      2 * ∑ j : Fin (N + 1), ∑ n : Fin (P + 1), quarterSinWeight N j * quarterSinWeight P n *
        (fieldCrossSubTrig B A p).eval (Real.pi / 2 - j * Real.pi / (2 * N))
          (n * Real.pi / (2 * P)))) := by
  have hI : 0 ≤ ∫ β in (0 : ℝ)..(Real.pi / 2), ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (∑ k, ((fieldOperatorTrig A B k - p k).eval β θ +
        (B.fieldPressureTrig (2 * N₁ + 2 * M + 6) (2 * K₁ + 2 * L + 1) k).eval β θ) ^ 2) *
          Real.sin θ :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun β _ ↦
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ hθ ↦
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
  have hm : AEStronglyMeasurable (fun x ↦ ‖fieldOperator A B x - tableField B.scale p x‖ ^ 2) :=
    ((B.memLp_two_fieldOperator A hs (hA ▸ hs)).aestronglyMeasurable.sub
      (memLp_two_tableField hs hp).aestronglyMeasurable).norm.pow 2
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hm,
    B.lintegral_sq_fieldOperator_sub_eq_quadrant A p hs hA hp,
    ENNReal.toReal_ofReal (by positivity),
    B.integral_integral_fieldOperator_sub_eq_nodes A p hp hN hN' hP hLP]

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
