/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.Periodic
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The function classes of the cascade

The frame of one layer and the classes its levels live in. A `Frame` fixes the time domain
`(t0, T_*)`, the planting time `t_in`, the tube radius `ℓ`, the gauge `Π` paid per time derivative
and a weight `wt` in `(0, 1]`. A word of letters costs `wcost w = Π^(nt w) ℓ^(-na w)`.
`YBnd D ρ A n φ` asks that `φ` be smooth on the slab, `2π` periodic in the phase, and that every
derivative along a word of length at most `n` be bounded by `A ρ(t) wcost w` on the tube `|a| ≤ ℓ`.
`YMem` adds support in the tube and vanishing before `t_in`, and `Y0Mem` zero mean in the phase.
`TMem` is the matching class of time coefficients.

The rules section shows that the classes are closed under the operations of the cascade:
monotonicity in the amplitude, order and weight, sums, constant multiples, a derivative along a
letter at the cost of that letter (`YMem.ddl`), and products, which multiply the weights and the
amplitudes with a factor `2^n` (`YMem.mul`). Time coefficients lift to `YBnd` (`TMem.toYBnd`). The
frame and the classes are defined in `AffineCore.Design.Statement.CascadeClasses`.
-/

public section

noncomputable section
open Real Set MeasureTheory intervalIntegral
open scoped ContDiff Topology
open BoussinesqBlowup (R2 e)

namespace AffineCore.CascadeClasses

namespace Frame

/-- The time domain is open. -/
theorem isOpen_cdom (D : Frame) : IsOpen D.cdom := isOpen_Ioo

/-- The slab is open. -/
theorem isOpen_slab (D : Frame) : IsOpen D.slab := by
  have : D.slab = Prod.fst ⁻¹' Ioo D.t0 D.Tstar := by ext x; simp [slab]
  rw [this]; exact isOpen_Ioo.preimage continuous_fst

/-- The slab is a cylinder in the phase: it does not depend on `s`. -/
theorem sCyl_slab (D : Frame) : SCyl D.slab := fun x hx σ ↦ by simpa [slab, sAt] using hx

/-- `[t_in, T_*)` lies in the time domain. -/
theorem I_subset_cdom (D : Frame) : D.I ⊆ D.cdom := fun _t ht ↦ ⟨D.t0_lt_tin.trans_le ht.1, ht.2⟩

/-- A point with time in `[t_in, T_*)` lies in the slab. -/
theorem mem_slab_of_I (D : Frame) {x : P3} (hx : x.1 ∈ D.I) : x ∈ D.slab := D.I_subset_cdom hx

/-- The planting time lies in `[t_in, T_*)`. -/
theorem tin_mem_I (D : Frame) : D.tin ∈ D.I := ⟨le_rfl, D.tin_lt_Tstar⟩

/-- The gauge is positive. -/
theorem piL_pos (D : Frame) : 0 < D.piL := one_pos.trans_le D.one_le_piL
/-- `ℓ⁻¹` is positive. -/
theorem ellInv_pos (D : Frame) : 0 < D.ell⁻¹ := inv_pos.2 D.ell_pos

/-- The weight is nonnegative on `[t_in, T_*)`. -/
theorem wt_nonneg (D : Frame) {t : ℝ} (ht : t ∈ D.I) : 0 ≤ D.wt t := (D.wt_pos t ht).le

/-- The cost of a letter: `Π` for time, `1` for the phase, `ℓ⁻¹` for a slow letter. -/
@[expose] def lcost (D : Frame) : Ltr → ℝ
  | .t => D.piL
  | .s => 1
  | .a _ => D.ell⁻¹

/-- A time letter costs `Π`. -/
@[simp] theorem lcost_t (D : Frame) : D.lcost Ltr.t = D.piL := by rfl
/-- A phase letter costs `1`. -/
@[simp] theorem lcost_s (D : Frame) : D.lcost Ltr.s = 1 := by rfl
/-- A slow letter costs `ℓ⁻¹`. -/
@[simp] theorem lcost_a (D : Frame) (k : Fin 2) : D.lcost (Ltr.a k) = D.ell⁻¹ := by rfl

/-- Every letter has positive cost. -/
private theorem lcost_pos (D : Frame) (l : Ltr) : 0 < D.lcost l := by
  cases l <;> simp [D.piL_pos, D.ellInv_pos]

/-- Every letter has nonnegative cost. -/
theorem lcost_nonneg (D : Frame) (l : Ltr) : 0 ≤ D.lcost l := (D.lcost_pos l).le

/-- The empty word costs `1`. -/
@[simp] theorem wcost_nil (D : Frame) : D.wcost [] = 1 := by simp [wcost]

/-- The cost of `l :: w` is the cost of `l` times the cost of `w`. -/
theorem wcost_cons (D : Frame) (l : Ltr) (w : List Ltr) :
    D.wcost (l :: w) = D.lcost l * D.wcost w := by
  cases l <;> simp [wcost, pow_succ] <;> ring

/-- Costs multiply under concatenation. -/
theorem wcost_append (D : Frame) (w w' : List Ltr) : D.wcost (w ++ w') =
    D.wcost w * D.wcost w' := by
  simp only [wcost, nt_append, na_append, pow_add]; ring

/-- Every word has positive cost. -/
private theorem wcost_pos (D : Frame) (w : List Ltr) : 0 < D.wcost w :=
  mul_pos (pow_pos D.piL_pos _) (pow_pos D.ellInv_pos _)

/-- Every word has nonnegative cost. -/
theorem wcost_nonneg (D : Frame) (w : List Ltr) : 0 ≤ D.wcost w := (D.wcost_pos w).le

/-- Two words whose time and slow letters add up to those of `w` have costs multiplying to that of
`w`. -/
theorem wcost_eq_of_counts (D : Frame) {u v w : List Ltr} (ht : nt u + nt v = nt w)
    (ha : na u + na v = na w) :
    D.wcost u * D.wcost v = D.wcost w := by
  simp only [wcost, ← ht, ← ha, pow_add]; ring

/-- A weight: a function in `(0, 1]` on `[t_in, T_*)`. -/
@[expose] def Weight (D : Frame) (ρ : ℝ → ℝ) : Prop := ∀ t ∈ D.I, 0 < ρ t ∧ ρ t ≤ 1

/-- The frame weight is a weight. -/
theorem weight_wt (D : Frame) : D.Weight D.wt := fun t ht ↦ ⟨D.wt_pos t ht, D.wt_le_one t ht⟩

/-- The constant `1` is a weight. -/
theorem weight_one (D : Frame) : D.Weight (fun _ ↦ 1) := fun _ _ ↦ ⟨one_pos, le_rfl⟩

/-- A weight is nonnegative on `[t_in, T_*)`. -/
theorem Weight.nonneg {D : Frame} {ρ : ℝ → ℝ} (h : D.Weight ρ) {t : ℝ} (ht : t ∈ D.I) : 0 ≤ ρ t :=
  (h t ht).1.le

end Frame

section Rules

/-- The amplitude of a bounded class with a weight is nonnegative. -/
theorem YBnd.amp_nonneg {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ} (h : YBnd D ρ A n φ)
    (hρ : D.Weight ρ) : 0 ≤ A := by
  have hx : ((D.tin, (0 : ℝ), (0 : R2)) : P3).1 ∈ D.I := D.tin_mem_I
  have := h.bound [] (Nat.zero_le _) (D.tin, (0 : ℝ), (0 : R2)) hx (by simp [D.ell_pos.le])
  simp only [iter_nil, Frame.wcost_nil, mul_one] at this
  have hρ0 := (hρ D.tin D.tin_mem_I).1
  nlinarith [abs_nonneg (φ (D.tin, (0 : ℝ), (0 : R2)))]

/-- All derivatives of a level function vanish outside the tube. -/
private theorem YMem.iter_eq_zero_of_suppA {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (h : YMem D ρ A n φ) (w : List Ltr) :
    ∀ x : P3, D.ell < ‖x.2.2‖ → iter w φ x = 0 := by
  have hV : IsOpen {x : P3 | D.ell < ‖x.2.2‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_snd.comp continuous_snd))
  exact iter_eq_zero_of_eqOn_open hV (fun x hx ↦ h.suppA x hx) w

/-- All derivatives of a level function vanish up to the planting time. -/
theorem YMem.iter_eq_zero_of_early {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (h : YMem D ρ A n φ) (w : List Ltr) :
    ∀ x : P3, x.1 ≤ D.tin → iter w φ x = 0 := by
  refine CascadeClasses.iter_eq_zero_of_early D.isOpen_slab h.smooth h.vanish ?_ w
  intro y hy hyU w'
  have hy0 : y.1 ≤ D.t0 := by
    by_contra h'
    exact hyU ⟨lt_of_not_ge h', lt_of_le_of_lt hy D.tin_lt_Tstar⟩
  have hV : IsOpen {x : P3 | x.1 < D.tin} := isOpen_lt continuous_fst continuous_const
  exact iter_eq_zero_of_eqOn_open hV (fun x hx ↦ h.vanish x (le_of_lt hx)) w' y
    (lt_of_le_of_lt hy0 D.t0_lt_tin)

/-- For a level function the word bound holds at every slow position, not only on the tube. -/
theorem YMem.bound_all {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ} (h : YMem D ρ A n φ)
    (hρ : D.Weight ρ) (w : List Ltr) (hw : w.length ≤ n)
    (x : P3) (hx : x.1 ∈ D.I) : |iter w φ x| ≤ A * ρ x.1 * D.wcost w := by
  by_cases ha : ‖x.2.2‖ ≤ D.ell
  · exact h.bound w hw x hx ha
  · rw [h.iter_eq_zero_of_suppA w x (lt_of_not_ge ha), abs_zero]
    exact mul_nonneg (mul_nonneg (h.amp_nonneg hρ) (hρ.nonneg hx)) (D.wcost_nonneg w)

/-- `YBnd` is monotone: a larger amplitude and a smaller order keep the class. -/
theorem YBnd.mono {D : Frame} {ρ : ℝ → ℝ} {A A' : ℝ} {n n' : ℕ} {φ : P3 → ℝ} (h : YBnd D ρ A n φ)
    (hρ : ∀ t ∈ D.I, 0 ≤ ρ t) (hA : A ≤ A') (hn : n' ≤ n) :
    YBnd D ρ A' n' φ where
  smooth := h.smooth
  periodic := h.periodic
  bound w hw x hx ha := (h.bound w (hw.trans hn) x hx ha).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (hρ _ hx)) (D.wcost_nonneg w))

/-- `YMem` is monotone in the amplitude and the order. -/
theorem YMem.mono {D : Frame} {ρ : ℝ → ℝ} {A A' : ℝ} {n n' : ℕ} {φ : P3 → ℝ} (h : YMem D ρ A n φ)
    (hρ : ∀ t ∈ D.I, 0 ≤ ρ t) (hA : A ≤ A') (hn : n' ≤ n) :
    YMem D ρ A' n' φ :=
  ⟨h.toYBnd.mono hρ hA hn, h.suppA, h.vanish⟩

/-- `Y0Mem` is monotone in the amplitude and the order. -/
theorem Y0Mem.mono {D : Frame} {ρ : ℝ → ℝ} {A A' : ℝ} {n n' : ℕ} {φ : P3 → ℝ} (h : Y0Mem D ρ A n φ)
    (hρ : ∀ t ∈ D.I, 0 ≤ ρ t) (hA : A ≤ A') (hn : n' ≤ n) :
    Y0Mem D ρ A' n' φ :=
  ⟨h.toYMem.mono hρ hA hn, h.mean_zero⟩

/-- `YBnd` is monotone in the weight for a nonnegative amplitude. -/
private theorem YBnd.weight_mono {D : Frame} {ρ ρ' : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (h : YBnd D ρ A n φ) (hA : 0 ≤ A) (hρ : ∀ t ∈ D.I, ρ t ≤ ρ' t) :
    YBnd D ρ' A n φ where
  smooth := h.smooth
  periodic := h.periodic
  bound w hw x hx ha := (h.bound w hw x hx ha).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hρ _ hx) hA) (D.wcost_nonneg w))

/-- `YMem` is monotone in the weight for a nonnegative amplitude. -/
private theorem YMem.weight_mono {D : Frame} {ρ ρ' : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (h : YMem D ρ A n φ) (hA : 0 ≤ A) (hρ : ∀ t ∈ D.I, ρ t ≤ ρ' t) :
    YMem D ρ' A n φ :=
  ⟨h.toYBnd.weight_mono hA hρ, h.suppA, h.vanish⟩

/-- `YMem` depends on the weight only through its values on `[t_in, T_*)`. -/
private theorem YMem.weight_congr {D : Frame} {ρ ρ' : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (h : YMem D ρ A n φ) (hρ : ∀ t ∈ D.I, ρ t = ρ' t) : YMem D ρ' A n φ where
  smooth := h.smooth
  periodic := h.periodic
  bound w hw x hx ha := by rw [← hρ _ hx]; exact h.bound w hw x hx ha
  suppA := h.suppA
  vanish := h.vanish

/-- A weighted level function is in the class with weight `1`, since `wt ≤ 1`. -/
theorem YMem.toSharp {D : Frame} {A : ℝ} {n : ℕ} {φ : P3 → ℝ} (h : YMem D D.wt A n φ) :
    YMem D (fun _ ↦ 1) A n φ :=
  h.weight_mono (h.amp_nonneg D.weight_wt) (fun t ht ↦ D.wt_le_one t ht)

/-- A level function with weight `wt²` is in the class with weight `wt`. -/
private theorem YMem.of_wt_sq {D : Frame} {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (h : YMem D (fun t ↦ D.wt t * D.wt t) A n φ) (hA : 0 ≤ A) :
    YMem D D.wt A n φ :=
  h.weight_mono hA (fun t ht ↦ by nlinarith [D.wt_pos t ht, D.wt_le_one t ht])

/-- `YBnd` is closed under sums, with the amplitudes adding. -/
theorem YBnd.add {D : Frame} {ρ : ℝ → ℝ} {A B : ℝ} {n : ℕ} {φ ψ : P3 → ℝ} (hφ : YBnd D ρ A n φ)
    (hψ : YBnd D ρ B n ψ) :
    YBnd D ρ (A + B) n (fun x ↦ φ x + ψ x) where
  smooth := hφ.smooth.add hψ.smooth
  periodic := hφ.periodic.add hψ.periodic
  bound w hw x hx ha := by
    have hxU := D.mem_slab_of_I hx
    have := iter_add D.isOpen_slab hφ.smooth hψ.smooth w hxU
    rw [show (fun x ↦ φ x + ψ x) = φ + ψ from rfl, this, Pi.add_apply]
    calc |iter w φ x + iter w ψ x| ≤ |iter w φ x| + |iter w ψ x| := abs_add_le _ _
      _ ≤ A * ρ x.1 * D.wcost w + B * ρ x.1 * D.wcost w :=
        add_le_add (hφ.bound w hw x hx ha) (hψ.bound w hw x hx ha)
      _ = (A + B) * ρ x.1 * D.wcost w := by ring

/-- `YMem` is closed under sums. -/
theorem YMem.add {D : Frame} {ρ : ℝ → ℝ} {A B : ℝ} {n : ℕ} {φ ψ : P3 → ℝ} (hφ : YMem D ρ A n φ)
    (hψ : YMem D ρ B n ψ) :
    YMem D ρ (A + B) n (fun x ↦ φ x + ψ x) :=
  ⟨hφ.toYBnd.add hψ.toYBnd, fun x hx ↦ by simp [hφ.suppA x hx, hψ.suppA x hx],
    fun x hx ↦ by simp [hφ.vanish x hx, hψ.vanish x hx]⟩

/-- `Y0Mem` is closed under sums. -/
theorem Y0Mem.add {D : Frame} {ρ : ℝ → ℝ} {A B : ℝ} {n : ℕ} {φ ψ : P3 → ℝ} (hφ : Y0Mem D ρ A n φ)
    (hψ : Y0Mem D ρ B n ψ) :
    Y0Mem D ρ (A + B) n (fun x ↦ φ x + ψ x) :=
  ⟨hφ.toYMem.add hψ.toYMem, fun x hx ↦ by
    rw [smean_add (sliceCont_of_contDiffOn D.sCyl_slab hφ.smooth hx)
      (sliceCont_of_contDiffOn D.sCyl_slab hψ.smooth hx), hφ.mean_zero x hx, hψ.mean_zero x hx,
      add_zero]⟩

/-- `YBnd` is closed under constant multiples, the amplitude scaled by `|c|`. -/
theorem YBnd.const_mul {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (hφ : YBnd D ρ A n φ) (c : ℝ) :
    YBnd D ρ (|c| * A) n (fun x ↦ c * φ x) where
  smooth := contDiffOn_const.mul hφ.smooth
  periodic x := by simp [hφ.periodic x]
  bound w hw x hx ha := by
    have hxU := D.mem_slab_of_I hx
    have := iter_const_smul D.isOpen_slab hφ.smooth c w hxU
    simp only [smul_eq_mul] at this
    rw [this, abs_mul, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
        (by simpa [mul_assoc] using hφ.bound w hw x hx ha) (abs_nonneg c)

/-- `YMem` is closed under constant multiples. -/
theorem YMem.const_mul {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (hφ : YMem D ρ A n φ) (c : ℝ) :
    YMem D ρ (|c| * A) n (fun x ↦ c * φ x) :=
  ⟨hφ.toYBnd.const_mul c, fun x hx ↦ by simp [hφ.suppA x hx], fun x hx ↦ by simp [hφ.vanish x hx]⟩

/-- `Y0Mem` is closed under constant multiples. -/
theorem Y0Mem.const_mul {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (hφ : Y0Mem D ρ A n φ) (c : ℝ) :
    Y0Mem D ρ (|c| * A) n (fun x ↦ c * φ x) :=
  ⟨hφ.toYMem.const_mul c, fun x hx ↦ by
    have := smean_const_smul c φ x
    simp only [smul_eq_mul] at this
    rw [this, hφ.mean_zero x hx, mul_zero]⟩

/-- `YBnd` is closed under negation. -/
theorem YBnd.neg {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ} (hφ : YBnd D ρ A n φ) :
    YBnd D ρ A n (fun x ↦ -φ x) where
  smooth := hφ.smooth.neg
  periodic x := by simp [hφ.periodic x]
  bound w hw x hx ha := by
    rw [iter_neg, abs_neg]; exact hφ.bound w hw x hx ha

/-- `YMem` is closed under negation. -/
theorem YMem.neg {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ} (hφ : YMem D ρ A n φ) :
    YMem D ρ A n (fun x ↦ -φ x) :=
  ⟨hφ.toYBnd.neg, fun x hx ↦ by simp [hφ.suppA x hx], fun x hx ↦ by simp [hφ.vanish x hx]⟩

/-- `YMem` is closed under differences, with the amplitudes adding. -/
theorem YMem.sub {D : Frame} {ρ : ℝ → ℝ} {A B : ℝ} {n : ℕ} {φ ψ : P3 → ℝ} (hφ : YMem D ρ A n φ)
    (hψ : YMem D ρ B n ψ) :
    YMem D ρ (A + B) n (fun x ↦ φ x - ψ x) := by
  have := hφ.add hψ.neg
  simp only [← sub_eq_add_neg] at this
  exact this

/-- Zero is a level function of every nonnegative amplitude. -/
theorem YMem.zero {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} (hA : 0 ≤ A) (hρ : ∀ t ∈ D.I, 0 ≤ ρ t) :
    YMem D ρ A n (fun _ ↦ 0) where
  smooth := contDiffOn_const
  periodic _ := rfl
  bound w _ x hx _ := by
    rw [show (fun _ : P3 ↦ (0 : ℝ)) = 0 from rfl, iter_zero, Pi.zero_apply, abs_zero]
    exact mul_nonneg (mul_nonneg hA (hρ _ hx)) (D.wcost_nonneg w)
  suppA _ _ := rfl
  vanish _ _ := rfl

/-- `YMem` is closed under finite sums, with the amplitudes adding. -/
theorem YMem.sum {D : Frame} {ρ : ℝ → ℝ} {n : ℕ} {ι : Type} (s : Finset ι) (Af : ι → ℝ)
    (f : ι → P3 → ℝ)
    (hρ : ∀ t ∈ D.I, 0 ≤ ρ t) (hA : ∀ i ∈ s, 0 ≤ Af i)
    (h : ∀ i ∈ s, YMem D ρ (Af i) n (f i)) :
    YMem D ρ (∑ i ∈ s, Af i) n (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (YMem.zero (D := D) (ρ := ρ) (n := n) le_rfl hρ)
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    have := h1.add h2
    simpa [Finset.sum_insert hi] using this

/-- A derivative along a letter of a bounded function of order `n + 1` is bounded of order `n`, with
the amplitude multiplied by the cost of the letter. -/
theorem YBnd.ddl {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ} (h : YBnd D ρ A (n + 1) φ)
    (l : Ltr) : YBnd D ρ (D.lcost l * A) n (dd l.vec φ) where
  smooth := contDiffOn_dd D.isOpen_slab h.smooth l.vec
  periodic := h.periodic.dd l.vec
  bound w hw x hx ha := by
    rw [← iter_single, ← iter_append]
    have := h.bound (w ++ [l]) (by simp; omega) x hx ha
    rw [D.wcost_append] at this
    calc |iter (w ++ [l]) φ x| ≤ A * ρ x.1 * (D.wcost w * D.wcost [l]) := this
      _ = D.lcost l * A * ρ x.1 * D.wcost w := by
        rw [show [l] = l :: [] from rfl, D.wcost_cons]; simp; ring

/-- A derivative along a letter of a level function of order `n + 1` is a level function of order
`n` at the cost of the letter. -/
theorem YMem.ddl {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ} (h : YMem D ρ A (n + 1) φ)
    (l : Ltr) : YMem D ρ (D.lcost l * A) n (dd l.vec φ) where
  toYBnd := h.toYBnd.ddl l
  suppA x hx := by simpa using h.iter_eq_zero_of_suppA [l] x hx
  vanish x hx := by simpa using h.iter_eq_zero_of_early [l] x hx

/-- A time derivative costs `Π`. -/
theorem YMem.dd_t {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ} (h : YMem D ρ A (n + 1) φ) :
    YMem D ρ (D.piL * A) n (dd Ltr.t.vec φ) := by
  simpa using h.ddl Ltr.t

/-- A phase derivative is free. -/
theorem YMem.dd_s {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ} (h : YMem D ρ A (n + 1) φ) :
    YMem D ρ A n (dd Ltr.s.vec φ) := by
  simpa using h.ddl Ltr.s

/-- A slow derivative costs `ℓ⁻¹`. -/
theorem YMem.dd_a {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (h : YMem D ρ A (n + 1) φ) (k : Fin 2) :
    YMem D ρ (D.ell⁻¹ * A) n (dd (Ltr.a k).vec φ) := by
  simpa using h.ddl (Ltr.a k)

/-- A slow derivative of a zero-mean level function has zero mean, at the cost `ℓ⁻¹`. -/
theorem Y0Mem.dd_a {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (h : Y0Mem D ρ A (n + 1) φ) (k : Fin 2) :
    Y0Mem D ρ (D.ell⁻¹ * A) n (dd (Ltr.a k).vec φ) :=
  ⟨h.toYMem.dd_a k, fun x hx ↦ by
    rw [dd_smean_a D.isOpen_slab D.sCyl_slab h.smooth k hx |>.symm]
    exact (dd_congr D.isOpen_slab (fun y hy ↦ h.mean_zero y hy) (Ltr.a k).vec hx).trans
      (dd_const 0 _ x)⟩

/-- A slow direction `(0, 0, v)` is `v_0` times the first slow letter plus `v_1` times the
second. -/
theorem dirA_decomp (v : R2) : (((0 : ℝ), (0 : ℝ), v) : P3) = v 0 • (Ltr.a 0).vec +
    v 1 • (Ltr.a 1).vec := by
  ext i <;> simp only [Fin.isValue, Ltr.vec, e, Prod.smul_mk, smul_eq_mul, mul_zero,
      Prod.mk_add_mk, add_zero, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, mul_ite, mul_one]
  · fin_cases i <;> simp

/-- The derivative in a slow direction `v` is `v_0 ∂_{a_0} + v_1 ∂_{a_1}`. -/
theorem dd_dirA_eq (v : R2) (φ' : P3 → ℝ) (x : P3) :
    dd ((0 : ℝ), (0 : ℝ), v) φ' x = v 0 * dd (Ltr.a 0).vec φ' x + v 1 * dd (Ltr.a 1).vec φ' x := by
  rw [dirA_decomp, dd_dir_add, dd_dir_smul, dd_dir_smul]; rfl

/-- A derivative in a slow direction `v` costs `(|v_0| + |v_1|) ℓ⁻¹`. -/
theorem YMem.dd_dirA {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (h : YMem D ρ A (n + 1) φ) (v : R2) :
    YMem D ρ ((|v 0| + |v 1|) * D.ell⁻¹ * A) n (dd ((0 : ℝ), (0 : ℝ), v) φ) := by
  have h0 := (h.dd_a 0).const_mul (v 0)
  have h1 := (h.dd_a 1).const_mul (v 1)
  have := h0.add h1
  have heq : (fun x ↦ v 0 * dd (Ltr.a 0).vec φ x + v 1 * dd (Ltr.a 1).vec φ x)
      = dd ((0 : ℝ), (0 : ℝ), v) φ := funext (fun x ↦ (dd_dirA_eq v φ x).symm)
  rw [heq] at this
  convert this using 2
  ring

/-- Products of bounded functions: weights multiply and amplitudes multiply with a factor `2^n`,
from the Leibniz rule over the `2^n` splits of a word. -/
theorem YBnd.mul {D : Frame} {ρ ρ' : ℝ → ℝ} {A B : ℝ} {n : ℕ} {φ ψ : P3 → ℝ} (hφ : YBnd D ρ A n φ)
    (hψ : YBnd D ρ' B n ψ) (hρ : ∀ t ∈ D.I, 0 ≤ ρ t)
    (hρ' : ∀ t ∈ D.I, 0 ≤ ρ' t) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    YBnd D (fun t ↦ ρ t * ρ' t) (2 ^ n * A * B) n (fun x ↦ φ x * ψ x) where
  smooth := hφ.smooth.mul hψ.smooth
  periodic x := by simp [hφ.periodic x, hψ.periodic x]
  bound w hw x hx ha := by
    have hxU := D.mem_slab_of_I hx
    rw [iter_mul D.isOpen_slab hφ.smooth hψ.smooth w hxU]
    have hM : ∀ p ∈ splits w, ‖(ContinuousLinearMap.mul ℝ ℝ) (iter p.1 φ x) (iter p.2 ψ x)‖
        ≤ A * B * (ρ x.1 * ρ' x.1) * D.wcost w := by
      intro p hp
      obtain ⟨ht, -, hna, hlen⟩ := mem_splits_counts hp
      have h1 := hφ.bound p.1 (by omega) x hx ha
      have h2 := hψ.bound p.2 (by omega) x hx ha
      rw [ContinuousLinearMap.mul_apply', norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |iter p.1 φ x| * |iter p.2 ψ x| ≤
            (A * ρ x.1 * D.wcost p.1) * (B * ρ' x.1 * D.wcost p.2) :=
            mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
        _ = A * B * (ρ x.1 * ρ' x.1) * (D.wcost p.1 * D.wcost p.2) := by ring
        _ = A * B * (ρ x.1 * ρ' x.1) * D.wcost w := by rw [D.wcost_eq_of_counts ht hna]
    have := norm_pairSum_le (ContinuousLinearMap.mul ℝ ℝ) (splits w) φ ψ x _ hM
    rw [length_splits, Real.norm_eq_abs] at this
    refine this.trans ?_
    have hpow : ((2 ^ w.length : ℕ) : ℝ) ≤ 2 ^ n := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hw
    have hrest : 0 ≤ A * B * (ρ x.1 * ρ' x.1) * D.wcost w :=
      mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg (hρ _ hx) (hρ' _ hx)))
        (D.wcost_nonneg w)
    calc ((2 ^ w.length : ℕ) : ℝ) * (A * B * (ρ x.1 * ρ' x.1) * D.wcost w)
        ≤ 2 ^ n * (A * B * (ρ x.1 * ρ' x.1) * D.wcost w) := mul_le_mul_of_nonneg_right hpow hrest
      _ = 2 ^ n * A * B * (ρ x.1 * ρ' x.1) * D.wcost w := by ring

/-- A bounded function times a level function is a level function, with weights and amplitudes
multiplied and the factor `2^n`. -/
private theorem YBnd.mul_YMem {D : Frame} {ρ ρ' : ℝ → ℝ} {A B : ℝ} {n : ℕ} {φ ψ : P3 → ℝ}
    (hφ : YBnd D ρ A n φ) (hψ : YMem D ρ' B n ψ) (hρ : ∀ t ∈ D.I, 0 ≤ ρ t)
    (hρ' : ∀ t ∈ D.I, 0 ≤ ρ' t) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    YMem D (fun t ↦ ρ t * ρ' t) (2 ^ n * A * B) n (fun x ↦ φ x * ψ x) :=
  ⟨hφ.mul hψ.toYBnd hρ hρ' hA hB, fun x hx ↦ by simp [hψ.suppA x hx],
    fun x hx ↦ by simp [hψ.vanish x hx]⟩

/-- Products of level functions are level functions, with weights and amplitudes multiplied and the
factor `2^n`. -/
theorem YMem.mul {D : Frame} {ρ ρ' : ℝ → ℝ} {A B : ℝ} {n : ℕ} {φ ψ : P3 → ℝ} (hφ : YMem D ρ A n φ)
    (hψ : YMem D ρ' B n ψ) (hρ : ∀ t ∈ D.I, 0 ≤ ρ t)
    (hρ' : ∀ t ∈ D.I, 0 ≤ ρ' t) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    YMem D (fun t ↦ ρ t * ρ' t) (2 ^ n * A * B) n (fun x ↦ φ x * ψ x) :=
  hφ.toYBnd.mul_YMem hψ hρ hρ' hA hB

/-- Products of two `wt`-weighted level functions are `wt`-weighted, since `wt² ≤ wt`. -/
theorem YMem.mul_wt {D : Frame} {A B : ℝ} {n : ℕ} {φ ψ : P3 → ℝ} (hφ : YMem D D.wt A n φ)
    (hψ : YMem D D.wt B n ψ) :
    YMem D D.wt (2 ^ n * A * B) n (fun x ↦ φ x * ψ x) := by
  have hA := hφ.amp_nonneg D.weight_wt
  have hB := hψ.amp_nonneg D.weight_wt
  exact (hφ.mul hψ (fun t ht ↦ D.wt_nonneg ht) (fun t ht ↦ D.wt_nonneg ht) hA hB).of_wt_sq
    (by positivity)

/-- A bounded function with weight `1` times a `wt`-weighted level function is `wt`-weighted. -/
theorem YBnd.sharp_mul_wt {D : Frame} {A B : ℝ} {n : ℕ} {φ ψ : P3 → ℝ}
    (hφ : YBnd D (fun _ ↦ 1) A n φ) (hψ : YMem D D.wt B n ψ) (hA : 0 ≤ A) :
    YMem D D.wt (2 ^ n * A * B) n (fun x ↦ φ x * ψ x) := by
  have hB := hψ.amp_nonneg D.weight_wt
  have := hφ.mul_YMem hψ (fun _ _ ↦ zero_le_one) (fun t ht ↦ D.wt_nonneg ht) hA hB
  exact this.weight_congr (fun t _ ↦ one_mul _)

/-- A bounded function with weight `1` times a level function with weight `1` is a level function
with weight `1`. -/
theorem YBnd.sharp_mul_sharp {D : Frame} {A B : ℝ} {n : ℕ} {φ ψ : P3 → ℝ}
    (hφ : YBnd D (fun _ ↦ 1) A n φ) (hψ : YMem D (fun _ ↦ 1) B n ψ)
    (hA : 0 ≤ A) :
    YMem D (fun _ ↦ 1) (2 ^ n * A * B) n (fun x ↦ φ x * ψ x) := by
  have hB := hψ.amp_nonneg D.weight_one
  have := hφ.mul_YMem hψ (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) hA hB
  exact this.weight_congr (fun t _ ↦ one_mul _)

/-- A time coefficient lifted to `P3`: `x ↦ c (x.1)`. -/
@[expose] def tlift (c : ℝ → ℝ) : P3 → ℝ := fun x ↦ c x.1

/-- A lifted time coefficient does not depend on the phase. -/
theorem tlift_sIndep (c : ℝ → ℝ) : SIndep (tlift c) := fun _ _ ↦ rfl

/-- A time coefficient smooth on the time domain lifts to a function smooth on the slab. -/
theorem contDiffOn_tlift {D : Frame} {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c D.cdom) :
    ContDiffOn ℝ ∞ (tlift c) D.slab :=
  hc.comp contDiff_fst.contDiffOn (fun _x hx ↦ hx)

/-- The derivative of a lifted coefficient in direction `v` is `v.1 c'(t)`. -/
theorem dd_tlift {c : ℝ → ℝ} {x : P3} (hc : DifferentiableAt ℝ c x.1) (v : P3) :
    dd v (tlift c) x = v.1 * deriv c x.1 := by
  have h := hc.hasDerivAt.hasFDerivAt.comp x (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × R2))
  simp only [dd]
  rw [show tlift c = (c ∘ Prod.fst) from rfl, h.fderiv]
  simp [smul_eq_mul]

/-- Iterated derivatives of a function smooth on an open set are smooth there. -/
theorem contDiffOn_iteratedDeriv_of_isOpen {S : Set ℝ} (hS : IsOpen S) {c : ℝ → ℝ}
    (hc : ContDiffOn ℝ ∞ c S) : ∀ k : ℕ, ContDiffOn ℝ ∞ (iteratedDeriv k c) S := by
  intro k
  induction k generalizing c with
  | zero => simpa using hc
  | succ k ih =>
    rw [iteratedDeriv_succ']
    exact ih (hc.deriv_of_isOpen hS (le_of_eq (by simp)))

/-- Derivatives of a lifted coefficient along a word: the `|w|`-th derivative of `c` if the word has
only time letters, and zero otherwise. -/
theorem iter_tlift {D : Frame} {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c D.cdom) (w : List Ltr) :
    EqOn (iter w (tlift c))
      (if nt w = w.length then tlift (iteratedDeriv w.length c) else fun _ ↦ 0) D.slab := by
  induction w with
  | nil => intro x _; simp [tlift]
  | cons l w ih =>
    intro x hx
    rw [iter_cons, dd_congr D.isOpen_slab ih l.vec hx]
    by_cases hw : nt w = w.length
    · simp only [hw, ite_true]
      have hck : ContDiffOn ℝ ∞ (iteratedDeriv w.length c) D.cdom :=
        contDiffOn_iteratedDeriv_of_isOpen D.isOpen_cdom hc w.length
      have hdiff : DifferentiableAt ℝ (iteratedDeriv w.length c) x.1 :=
        (hck.contDiffAt (D.isOpen_cdom.mem_nhds hx)).differentiableAt (by simp)
      rw [dd_tlift hdiff]
      cases l with
      | t => simp [nt_cons, hw, tlift, iteratedDeriv_succ]
      | s => simp [nt_cons, hw]
      | a k => simp [nt_cons, hw]
    · have hle := nt_le_length w
      have hne : ¬ (nt (l :: w) = (l :: w).length) := by
        cases l <;> simp <;> omega
      rw [ite_eq_right hw, ite_eq_right hne, dd_const]

/-- A time coefficient in `TMem` lifts to a bounded function in `YBnd` with the same weight,
amplitude and order. -/
theorem TMem.toYBnd {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {c : ℝ → ℝ} (h : TMem D ρ A n c)
    (hρ : ∀ t ∈ D.I, 0 ≤ ρ t) (hA : 0 ≤ A) :
    YBnd D ρ A n (tlift c) where
  smooth := contDiffOn_tlift h.smooth
  periodic := (tlift_sIndep c).periodic
  bound w hw x hx _ := by
    rw [iter_tlift h.smooth w (D.mem_slab_of_I hx)]
    by_cases hw' : nt w = w.length
    · simp only [hw', ite_true, tlift]
      have := h.bound w.length hw x.1 hx
      refine this.trans (le_of_eq ?_)
      simp [Frame.wcost, ← hw']
      have : na w = 0 := by have := counts_sum w; omega
      simp [this]
    · simp only [hw', ite_false, abs_zero]
      exact mul_nonneg (mul_nonneg hA (hρ _ hx)) (D.wcost_nonneg w)

end Rules

end AffineCore.CascadeClasses
