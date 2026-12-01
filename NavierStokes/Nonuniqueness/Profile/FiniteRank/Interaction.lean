/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.CompactifiedField
public import NavierStokes.Nonuniqueness.Profile.ResidualNodes
public import PDE.CoordinateSystems.Spherical.CompactifiedEnergy
import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Parity

/-!
# Interactions of decaying finite-rank fields at the quadrature nodes

For two decaying finite-rank fields `B` and `C` of the same scale `s`, the transport
`(φ_C · ∇) φ_B = Dφ_B φ_C` has, at the point of radius `s tan β` and polar angle `θ` off the
axis, the weighted frame components `(sin β / cos² β) ⟪e_k, Dφ_B φ_C⟫` given by the convection
tables `interactionTrig B C k` of degrees `(4M + 7, 4L + 1)`
(`inner_frame_interaction`). Each table is even in `β` about `0`, odd about `π/2`, and has the
angular parity of its frame component, so the energy of the interaction is `s³ · 4π` times the
exact quadrant rule on `(N + 1) × (P + 1)` nodes whenever `4M + 7 < 2N` and `4L + 1 ≤ P`
(`lintegral_sq_interaction_eq_nodes`). For a family of fields the sum of all interactions is
bounded from node approximations of the tables within `δ` (`sum_integral_interaction_le`), the
reduction of HWY's `I` (equation (4.31)) to a finite computation.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open CAS.Analysis
open SpectralProfile.CompactifiedTrig MeasureTheory Set
open scoped Topology RealInnerProductSpace BigOperators ENNReal

variable {M L : ℕ}

namespace DecayingCoefficients

variable (B C : DecayingCoefficients M L)

/-- The weighted frame components of the transport `(φ_C · ∇) φ_B` as tables in `(β, θ)`, in the
scale of `B`. -/
def interactionTrig (k : Fin 3) : TrigPoly2 (4 * M + 7) (4 * L + 1) ℝ :=
  convection B.scale C.velocityTrig B.velocityTrig k

/-- At an off-axis point the weighted frame components of `Dφ_B φ_C` are the values of the
interaction tables, when `B` and `C` have the same positive scale. -/
theorem inner_frame_interaction (hs : 0 < B.scale) (hC : C.scale = B.scale) {β θ : ℝ}
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k,
      fderiv ℝ B.cartesianVelocity (point (B.scale * Real.tan β) θ φ)
        (C.cartesianVelocity (point (B.scale * Real.tan β) θ φ))⟫ =
      (B.interactionTrig C k).eval β θ := by
  have hx : point (B.scale * Real.tan β) θ φ ∉ symmetryAxis :=
    point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ
  have hB := B.cartesianVelocity_eventuallyEq hx
  have hCe := C.cartesianVelocity_eventuallyEq hx
  rw [hC] at hCe
  rw [hB.fderiv_eq, hCe.eq_of_nhds]
  exact inner_frame_convection hs hβ hθ φ C.velocityTrig_supported.swirl_coeff_cos_θ
    B.velocityTrig_supported.swirl_coeff_cos_θ (by omega) (by omega) k

/-- The transport `Dφ_B φ_C` is continuous off the origin. -/
theorem continuousAt_interaction {x : ℝ^3} (hx : x ≠ 0) :
    ContinuousAt (fun y ↦ fderiv ℝ B.cartesianVelocity y (C.cartesianVelocity y)) x :=
  ((B.contDiffAt_cartesianVelocity hx).continuousAt_fderiv (by simp)).clm_apply
    C.continuous_cartesianVelocity.continuousAt

/-- The transport `Dφ_B φ_C` is measurable. -/
theorem measurable_interaction :
    Measurable (fun y ↦ fderiv ℝ B.cartesianVelocity y (C.cartesianVelocity y)) :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ^3) (F := ℝ^3)).continuous.measurable.comp
    ((measurable_fderiv ℝ B.cartesianVelocity).prodMk C.continuous_cartesianVelocity.measurable)

/-! ### Parities -/

private theorem interaction_supports :
    (∀ j k l, B.radialTrig.coeff 0 j k l = 0) ∧ (∀ j k l, B.polarTrig.coeff 0 j k l = 0) ∧
    (∀ j k l, B.swirlTrig.coeff 0 j k l = 0) ∧ (∀ i k l, B.swirlTrig.coeff i 0 k l = 0) ∧
    (∀ i k l, C.swirlTrig.coeff i 0 k l = 0) :=
  ⟨B.radialTrig_coeff_cos_β, B.polarTrig_coeff_cos_β, B.swirlTrig_coeff_cos_β,
    B.swirlTrig_coeff_cos_θ, C.swirlTrig_coeff_cos_θ⟩

/-- The interaction tables are even in `β` about `0`. -/
theorem interactionTrig_parityAtβ_zero (k : Fin 3) :
    (B.interactionTrig C k).ParityAtβ 0 true := by
  obtain ⟨s0, s1, s2, t2, u2⟩ := interaction_supports B C
  have h0 := parityAtβ_false_iff.mpr B.radialTrig_isOddAtβ_zero
  have h1 := parityAtβ_false_iff.mpr B.polarTrig_isOddAtβ_zero
  have h2 := parityAtβ_false_iff.mpr B.swirlTrig_isOddAtβ_zero
  have g0 := parityAtβ_false_iff.mpr C.radialTrig_isOddAtβ_zero
  have g1 := parityAtβ_false_iff.mpr C.polarTrig_isOddAtβ_zero
  have g2 := parityAtβ_false_iff.mpr C.swirlTrig_isOddAtβ_zero
  fin_cases k <;>
    simp only [interactionTrig, convection, swirlDivSinθ, velocityTrig, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] <;>
    trig_parity

/-- The interaction tables are odd in `β` about `π/2`. -/
theorem interactionTrig_parityAtβ_pi_div_two (k : Fin 3) :
    (B.interactionTrig C k).ParityAtβ (Real.pi / 2) false := by
  obtain ⟨s0, s1, s2, t2, u2⟩ := interaction_supports B C
  have h0 := parityAtβ_false_iff.mpr B.radialTrig_isOddAtβ_pi_div_two
  have h1 := parityAtβ_false_iff.mpr B.polarTrig_isOddAtβ_pi_div_two
  have h2 := parityAtβ_false_iff.mpr B.swirlTrig_isOddAtβ_pi_div_two
  have g0 := parityAtβ_false_iff.mpr C.radialTrig_isOddAtβ_pi_div_two
  have g1 := parityAtβ_false_iff.mpr C.polarTrig_isOddAtβ_pi_div_two
  have g2 := parityAtβ_false_iff.mpr C.swirlTrig_isOddAtβ_pi_div_two
  fin_cases k <;>
    simp only [interactionTrig, convection, swirlDivSinθ, velocityTrig, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] <;>
    trig_parity

/-- In `θ` about `0` the radial interaction table is even and the polar and swirl tables odd. -/
theorem interactionTrig_parityAtθ_zero :
    (B.interactionTrig C 0).ParityAtθ 0 true ∧ (B.interactionTrig C 1).ParityAtθ 0 false ∧
      (B.interactionTrig C 2).ParityAtθ 0 false := by
  obtain ⟨s0, s1, s2, t2, u2⟩ := interaction_supports B C
  have h0 := parityAtθ_true_iff.mpr B.radialTrig_isEvenAtθ_zero
  have h1 := parityAtθ_false_iff.mpr B.polarTrig_isOddAtθ_zero
  have h2 := parityAtθ_false_iff.mpr B.swirlTrig_isOddAtθ_zero
  have g0 := parityAtθ_true_iff.mpr C.radialTrig_isEvenAtθ_zero
  have g1 := parityAtθ_false_iff.mpr C.polarTrig_isOddAtθ_zero
  have g2 := parityAtθ_false_iff.mpr C.swirlTrig_isOddAtθ_zero
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [interactionTrig, convection, swirlDivSinθ, velocityTrig, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    trig_parity

/-- In `θ` about `π/2` the radial and swirl interaction tables are even and the polar table
odd. -/
theorem interactionTrig_parityAtθ_pi_div_two :
    (B.interactionTrig C 0).ParityAtθ (Real.pi / 2) true ∧
      (B.interactionTrig C 1).ParityAtθ (Real.pi / 2) false ∧
      (B.interactionTrig C 2).ParityAtθ (Real.pi / 2) true := by
  obtain ⟨s0, s1, s2, t2, u2⟩ := interaction_supports B C
  have h0 := parityAtθ_true_iff.mpr B.radialTrig_isEvenAtθ_pi_div_two
  have h1 := parityAtθ_false_iff.mpr B.polarTrig_isOddAtθ_pi_div_two
  have h2 := parityAtθ_true_iff.mpr B.swirlTrig_isEvenAtθ_pi_div_two
  have g0 := parityAtθ_true_iff.mpr C.radialTrig_isEvenAtθ_pi_div_two
  have g1 := parityAtθ_false_iff.mpr C.polarTrig_isOddAtθ_pi_div_two
  have g2 := parityAtθ_true_iff.mpr C.swirlTrig_isEvenAtθ_pi_div_two
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [interactionTrig, convection, swirlDivSinθ, velocityTrig, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    trig_parity

/-- Every interaction table is even or odd about `0` and about `π/2` in each variable. -/
theorem interactionTrig_parity (k : Fin 3) :
    ((B.interactionTrig C k).IsEvenAtβ 0 ∨ (B.interactionTrig C k).IsOddAtβ 0) ∧
    ((B.interactionTrig C k).IsEvenAtβ (Real.pi / 2) ∨
      (B.interactionTrig C k).IsOddAtβ (Real.pi / 2)) ∧
    ((B.interactionTrig C k).IsEvenAtθ 0 ∨ (B.interactionTrig C k).IsOddAtθ 0) ∧
    ((B.interactionTrig C k).IsEvenAtθ (Real.pi / 2) ∨
      (B.interactionTrig C k).IsOddAtθ (Real.pi / 2)) := by
  obtain ⟨z0, z1, z2⟩ := B.interactionTrig_parityAtθ_zero C
  obtain ⟨p0, p1, p2⟩ := B.interactionTrig_parityAtθ_pi_div_two C
  refine ⟨Or.inl (parityAtβ_true_iff.mp (B.interactionTrig_parityAtβ_zero C k)),
    Or.inr (parityAtβ_false_iff.mp (B.interactionTrig_parityAtβ_pi_div_two C k)), ?_, ?_⟩ <;>
    fin_cases k
  · exact Or.inl (parityAtθ_true_iff.mp z0)
  · exact Or.inr (parityAtθ_false_iff.mp z1)
  · exact Or.inr (parityAtθ_false_iff.mp z2)
  · exact Or.inl (parityAtθ_true_iff.mp p0)
  · exact Or.inr (parityAtθ_false_iff.mp p1)
  · exact Or.inl (parityAtθ_true_iff.mp p2)

/-- The squared interaction tables are symmetric about the equator. -/
theorem sq_eval_interactionTrig_pi_sub (k : Fin 3) (β θ : ℝ) :
    (B.interactionTrig C k).eval β (Real.pi - θ) ^ 2 = (B.interactionTrig C k).eval β θ ^ 2 := by
  have h : Real.pi - θ = 2 * (Real.pi / 2) - θ := by ring
  rw [h]
  rcases (B.interactionTrig_parity C k).2.2.2 with he | ho
  · rw [he β θ]
  · rw [ho β θ, neg_sq]

/-! ### The energy of an interaction -/

/-- The energy of `Dφ_B φ_C` is `s³ · 4π` times the quadrant integral of the squared interaction
tables against `sin θ`. -/
theorem lintegral_sq_interaction_eq_quadrant (hs : 0 < B.scale) (hC : C.scale = B.scale) :
    ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ B.cartesianVelocity x (C.cartesianVelocity x)‖ ^ 2) =
      ENNReal.ofReal (B.scale ^ 3 * (4 * Real.pi *
        ∫ β in (0 : ℝ)..(Real.pi / 2), ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (∑ k, (B.interactionTrig C k).eval β θ ^ 2) * Real.sin θ)) :=
  lintegral_sq_norm_eq_quadrant hs (B.measurable_interaction C).aestronglyMeasurable
    (fun _ hx ↦ B.continuousAt_interaction C hx) (fun k β θ ↦ (B.interactionTrig C k).eval β θ)
    (fun k ↦ (B.interactionTrig C k).continuous_eval)
    (fun _ hβ _ hθ φ k ↦ B.inner_frame_interaction C hs hC hβ hθ φ k)
    (fun β θ ↦ Finset.sum_congr rfl fun k _ ↦ B.sq_eval_interactionTrig_pi_sub C k β θ)

/-- The energy of `Dφ_B φ_C` as `s³ · 4π` times the exact quadrant rule on `(N + 1) × (P + 1)`
nodes, for `4M + 7 < 2N` and `4L + 1 ≤ P`. -/
theorem lintegral_sq_interaction_eq_nodes (hs : 0 < B.scale) (hC : C.scale = B.scale)
    {N P : ℕ} (hN : 4 * M + 7 < 2 * N) (hP : 0 < P) (hLP : 4 * L + 1 ≤ P) :
    ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ B.cartesianVelocity x (C.cartesianVelocity x)‖ ^ 2) =
      ENNReal.ofReal (B.scale ^ 3 * (4 * Real.pi *
        ∑ j : Fin (N + 1), ∑ n : Fin (P + 1), quarterTrapezoidWeight N j * quarterSinWeight P n *
          ∑ k, (B.interactionTrig C k).eval (j * Real.pi / (2 * N))
            (n * Real.pi / (2 * P)) ^ 2)) := by
  rw [B.lintegral_sq_interaction_eq_quadrant C hs hC]
  have hp := B.interactionTrig_parity C
  rw [TrigPoly2.integral_integral_sum_sq_mul_sin_eq_rule Finset.univ (B.interactionTrig C)
    (N := N) (P := P) hN hP hLP
    (fun c _ ↦ (hp c).1) (fun c _ ↦ (hp c).2.1) (fun c _ ↦ (hp c).2.2.1)
    (fun c _ ↦ (hp c).2.2.2)]

/-- The interaction energy as a real integral: `∫ ‖Dφ_B φ_C‖² = s³ · 4π` times the node sum. -/
theorem integral_sq_interaction_eq_nodes (hs : 0 < B.scale) (hC : C.scale = B.scale)
    {N P : ℕ} (hN : 4 * M + 7 < 2 * N) (hP : 0 < P) (hLP : 4 * L + 1 ≤ P) :
    ∫ x, ‖fderiv ℝ B.cartesianVelocity x (C.cartesianVelocity x)‖ ^ 2 =
      B.scale ^ 3 * (4 * Real.pi *
        ∑ j : Fin (N + 1), ∑ n : Fin (P + 1), quarterTrapezoidWeight N j * quarterSinWeight P n *
          ∑ k, (B.interactionTrig C k).eval (j * Real.pi / (2 * N))
            (n * Real.pi / (2 * P)) ^ 2) := by
  have hN0 : 0 < N := by omega
  have hS : 0 ≤ ∑ j : Fin (N + 1), ∑ n : Fin (P + 1),
      quarterTrapezoidWeight N j * quarterSinWeight P n *
        ∑ k, (B.interactionTrig C k).eval (j * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun n _ ↦
      mul_nonneg (mul_nonneg (quarterTrapezoidWeight_pos hN0 _).le (quarterSinWeight_pos hP _).le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((B.measurable_interaction C).norm.pow_const 2).aestronglyMeasurable,
    B.lintegral_sq_interaction_eq_nodes C hs hC hN hP hLP,
    ENNReal.toReal_ofReal (by positivity)]

end DecayingCoefficients

/-! ### Families of fields -/

/-- The interactions of a family of decaying fields of one positive scale `s`, from node
approximations `r'` of the interaction tables within `δ`: with the approximate node sum at most
`Q`, the sum of all interaction energies is at most `s³ · 4π (√Q + δ √(3 n² π / 2))²`. -/
theorem sum_integral_interaction_le {n : ℕ} (F : Fin n → DecayingCoefficients M L) {s : ℝ}
    (hs : 0 < s) (hF : ∀ j, (F j).scale = s) {N P : ℕ} (hN : 4 * M + 7 < 2 * N)
    (hLP : 4 * L + 1 ≤ P)
    (r' : Fin n → Fin n → Fin 3 → Fin (N + 1) → Fin (P + 1) → ℝ) {δ Q : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ i j k (a : Fin (N + 1)) (b : Fin (P + 1)),
      |((F j).interactionTrig (F i) k).eval ((a : ℕ) * Real.pi / (2 * N))
        ((b : ℕ) * Real.pi / (2 * P)) - r' i j k a b| ≤ δ)
    (hQ : ∑ i, ∑ j, ∑ a : Fin (N + 1), ∑ b : Fin (P + 1),
      quarterTrapezoidWeight N a * quarterSinWeight P b * ∑ k, r' i j k a b ^ 2 ≤ Q) :
    ∑ i, ∑ j, ∫ x, ‖fderiv ℝ (F j).cartesianVelocity x ((F i).cartesianVelocity x)‖ ^ 2 ≤
      s ^ 3 * (4 * Real.pi * (√Q + δ * √(3 * n ^ 2 * (Real.pi / 2))) ^ 2) := by
  have hP : 0 < P := by omega
  have hN0 : 0 < N := by omega
  set X := Fin n × Fin n × Fin (N + 1) × Fin (P + 1) × Fin 3
  set ω : X → ℝ := fun x ↦ quarterTrapezoidWeight N x.2.2.1 * quarterSinWeight P x.2.2.2.1
  set r : X → ℝ := fun x ↦ ((F x.2.1).interactionTrig (F x.1) x.2.2.2.2).eval
    ((x.2.2.1 : ℕ) * Real.pi / (2 * N)) ((x.2.2.2.1 : ℕ) * Real.pi / (2 * P))
  have hω : ∀ x ∈ (Finset.univ : Finset X), 0 ≤ ω x :=
    fun x _ ↦ mul_nonneg (quarterTrapezoidWeight_pos hN0 _).le (quarterSinWeight_pos hP _).le
  have key := Nonuniqueness.sqrt_sum_mul_sq_le Finset.univ ω r
    (fun x ↦ r' x.1 x.2.1 x.2.2.2.2 x.2.2.1 x.2.2.2.1) hω hδ0
    (fun x _ ↦ hδ x.1 x.2.1 x.2.2.2.2 x.2.2.1 x.2.2.2.1)
  have hsum : ∀ g : X → ℝ, ∑ x, ω x * g x = ∑ i, ∑ j, ∑ a : Fin (N + 1), ∑ b : Fin (P + 1),
      quarterTrapezoidWeight N a * quarterSinWeight P b * ∑ k, g (i, j, a, b, k) := by
    intro g
    simp only [X, Fintype.sum_prod_type, Finset.mul_sum, ω]
  have hW : ∑ x, ω x = 3 * n ^ 2 * (Real.pi / 2) := by
    have h := hsum (fun _ ↦ 1)
    simp only [mul_one] at h
    rw [h]
    have h1 : ∀ i j : Fin n, ∑ a : Fin (N + 1), ∑ b : Fin (P + 1),
        quarterTrapezoidWeight N a * quarterSinWeight P b * ∑ _k : Fin 3, (1 : ℝ) =
          3 * (Real.pi / 2) := by
      intro i j
      calc ∑ a : Fin (N + 1), ∑ b : Fin (P + 1),
            quarterTrapezoidWeight N a * quarterSinWeight P b * ∑ _k : Fin 3, (1 : ℝ) =
          3 * ((∑ a : Fin (N + 1), quarterTrapezoidWeight N a) *
            ∑ b : Fin (P + 1), quarterSinWeight P b) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
        _ = 3 * (Real.pi / 2) := by
            rw [sum_quarterTrapezoidWeight hN0, sum_quarterSinWeight hP, mul_one]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h1 i j]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum, hsum, hW] at key
  set S := ∑ i, ∑ j, ∑ a : Fin (N + 1), ∑ b : Fin (P + 1),
    quarterTrapezoidWeight N a * quarterSinWeight P b * ∑ k, r (i, j, a, b, k) ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (mul_nonneg (quarterTrapezoidWeight_pos hN0 _).le (quarterSinWeight_pos hP _).le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hQ0 : 0 ≤ Q := le_trans (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (mul_nonneg (quarterTrapezoidWeight_pos hN0 _).le (quarterSinWeight_pos hP _).le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hQ
  have h1 := key.trans (add_le_add_left (Real.sqrt_le_sqrt hQ) _)
  have hSle : S ≤ (√Q + δ * √(3 * n ^ 2 * (Real.pi / 2))) ^ 2 := by
    calc S = √S ^ 2 := (Real.sq_sqrt hS0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hint : ∀ i j, ∫ x, ‖fderiv ℝ (F j).cartesianVelocity x ((F i).cartesianVelocity x)‖ ^ 2 =
      s ^ 3 * (4 * Real.pi * ∑ a : Fin (N + 1), ∑ b : Fin (P + 1),
        quarterTrapezoidWeight N a * quarterSinWeight P b * ∑ k, r (i, j, a, b, k) ^ 2) := by
    intro i j
    rw [(F j).integral_sq_interaction_eq_nodes (F i) (by rw [hF j]; exact hs)
      (by rw [hF i, hF j]) hN hP hLP, hF j]
  simp only [hint, ← Finset.mul_sum]
  have hpi : 0 ≤ 4 * Real.pi := by positivity
  have := mul_le_mul_of_nonneg_left hSle hpi
  exact mul_le_mul_of_nonneg_left this (pow_nonneg hs.le 3)

end NavierStokes.Nonuniqueness.FiniteRank
