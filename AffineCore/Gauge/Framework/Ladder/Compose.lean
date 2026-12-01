/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import PDE.Analysis.Calculus.FaaDiBrunoBounds

public import AffineCore.Gauge.Framework.Ladder.Basic
public import AffineCore.Gauge.Proofs.TimeRegularity.SinCosControl

/-!
# Composition with ladders

Ladder membership under composition `F ∘ f` (`LadderMem.comp`), by Faà di Bruno's formula over
ordered partitions in Mathlib's form (`iteratedDerivWithin_comp_eq_sum_orderedFinpartition`).
Products of ladder values over a partition are controlled by `prod_L_le_finset`
(`Π_i L(k_i) ≤ (2 amp)^(|s| - 1) L(Σ k_i)`), and the constants become `C.compWith K`, a sum over
ordered partitions of products of the constants with weights from the derivatives of `F`. When the
total amplitude is at most `1/2` the weights collapse and the constants are those of `C.bell`
(`comp_small`). Instances: `sin`, `exp`, `exp ∘ -`, `arcsin` and `tan`, `sec` on ranges bounded away
from the singularities, with `derivSup` the supremum of the derivatives of the outer function on the
range.
-/

public section

open Set
open scoped ContDiff

noncomputable section

namespace AffineCore

open LadderAux

namespace Ladder

/-- Products of ladder values over a finite set: `Π_i L(k_i) ≤ (2 amp)^(|s| - 1) L(Σ k_i)`. -/
private theorem prod_L_le_finset {Lam : Ladder} (h : Lam.WellFormed) {ι : Type*} (k : ι → ℕ) :
    ∀ s : Finset ι, s.Nonempty →
      ∏ i ∈ s, Lam.L (k i) ≤ (2 * Lam.ampSum) ^ (s.card - 1) * Lam.L (∑ i ∈ s, k i) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
  | insert i s hi ih =>
    intro _
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · have hcard : s.card - 1 + 1 = s.card := Nat.sub_add_cancel (Finset.card_pos.2 hs)
      have hA : 0 ≤ (2 * Lam.ampSum) ^ (s.card - 1) := pow_nonneg (by linarith [h.ampSum_nonneg]) _
      calc Lam.L (k i) * ∏ j ∈ s, Lam.L (k j)
          ≤ Lam.L (k i) * ((2 * Lam.ampSum) ^ (s.card - 1) * Lam.L (∑ j ∈ s, k j)) :=
            mul_le_mul_of_nonneg_left (ih hs) (h.L_nonneg _)
        _ = (2 * Lam.ampSum) ^ (s.card - 1) * (Lam.L (k i) * Lam.L (∑ j ∈ s, k j)) := by ring
        _ ≤ (2 * Lam.ampSum) ^ (s.card - 1) * (2 * Lam.ampSum * Lam.L (k i + ∑ j ∈ s, k j)) :=
            mul_le_mul_of_nonneg_left (L_mul_L_le_self h _ _) hA
        _ = (2 * Lam.ampSum) ^ (s.card - 1 + 1) * Lam.L (k i + ∑ j ∈ s, k j) := by
          rw [pow_succ]; ring
        _ = (2 * Lam.ampSum) ^ (s.card + 1 - 1) * Lam.L (k i + ∑ j ∈ s, k j) := by grind

end Ladder

namespace CSeq

/-- The composition constants: the sum over ordered partitions of `k` of `max 1 K(#parts)` times the
product of the constants of the part sizes. -/
@[expose] def compWith (C : CSeq) (K : ℕ → ℝ) : CSeq :=
  ⟨fun k ↦ ∑ c : OrderedFinpartition k, Max.max 1 (K c.length) * ∏ i, C (c.partSize i), fun k ↦ by
    have hprod : ∀ c : OrderedFinpartition k, 1 ≤ ∏ i, C (c.partSize i) := fun c ↦
      calc (1 : ℝ) = ∏ _i : Fin c.length, (1 : ℝ) := by simp
        _ ≤ ∏ i, C (c.partSize i) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ C.one_le _
    have hterm : ∀ c ∈ (Finset.univ : Finset (OrderedFinpartition k)),
        0 ≤ Max.max 1 (K c.length) * ∏ i, C (c.partSize i) := fun c _ ↦
      mul_nonneg (zero_le_one.trans (le_max_left _ _)) (zero_le_one.trans (hprod c))
    refine le_trans ?_ (Finset.single_le_sum hterm (Finset.mem_univ (OrderedFinpartition.atomic k)))
    calc (1 : ℝ) = 1 * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul (le_max_left _ _) (hprod _) zero_le_one
          (zero_le_one.trans (le_max_left _ _))⟩

/-- Values of `compWith`. -/
@[simp] theorem compWith_apply (C : CSeq) (K : ℕ → ℝ) (k : ℕ) :
    C.compWith K k = ∑ c : OrderedFinpartition k, Max.max 1 (K c.length) * ∏ i,
      C (c.partSize i) := by rfl

/-- The Bell-type constants: `compWith` with all weights `1`. -/
@[expose] def bell (C : CSeq) : CSeq := C.compWith fun _ ↦ 1

/-- Values of `bell`: the sum over ordered partitions of the products of the constants. -/
private theorem bell_apply (C : CSeq) (k : ℕ) : C.bell k = ∑ c : OrderedFinpartition k, ∏ i,
    C (c.partSize i) := by
  simp [bell]

/-- If the weights are at most `K'`, `compWith` is at most `max 1 K'` times `bell`. -/
private theorem compWith_le_bell (C : CSeq) {K : ℕ → ℝ} {K' : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hK : ∀ r, 1 ≤ r → r ≤ k → K r ≤ K') : C.compWith K k ≤ Max.max 1 K' * C.bell k := by
  rw [compWith_apply, bell_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have h1 : 1 ≤ c.length := c.length_pos (by omega)
  have h2 : c.length ≤ k := c.length_le
  refine mul_le_mul_of_nonneg_right (max_le_max le_rfl (hK _ h1 h2)) ?_
  exact Finset.prod_nonneg fun i _ ↦ C.nonneg _

/-- `compWith` is monotone in the weights. -/
theorem compWith_mono (C : CSeq) {K K' : ℕ → ℝ} {k : ℕ}
    (hK : ∀ r, r ≤ k → K r ≤ K' r) : C.compWith K k ≤ C.compWith K' k := by
  rw [compWith_apply, compWith_apply]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  refine mul_le_mul_of_nonneg_right (max_le_max le_rfl (hK _ c.length_le)) ?_
  exact Finset.prod_nonneg fun i _ ↦ C.nonneg _

end CSeq

namespace LadderAux

/-- Every derivative of `exp` is `exp`. -/
private theorem iteratedDeriv_exp (r : ℕ) : iteratedDeriv r Real.exp = Real.exp := by
  induction r with
  | zero => simp
  | succ r ih => rw [iteratedDeriv_succ', Real.deriv_exp, ih]

/-- `|(1/y)^(r)(x)| ≤ r! / δ^(r+1)` for `|x| ≥ δ > 0`. -/
theorem abs_iteratedDeriv_inv_le {del x : ℝ} (hdel : 0 < del) (hx : del ≤ |x|) (r : ℕ) :
    |iteratedDeriv r (fun y : ℝ ↦ y⁻¹) x| ≤ (r.factorial : ℝ) / del ^ (r + 1) := by
  rw [iteratedDeriv_eq_iterate, show (fun y : ℝ ↦ y⁻¹) = Inv.inv from rfl, iter_deriv_inv,
      abs_mul, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
    show (-1 - (r : ℤ)) = -((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      abs_inv, abs_pow,
    div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact inv_anti₀ (pow_pos hdel _) (pow_le_pow_left₀ hdel.le hx _)

/-- The supremum of `|F^(r)|` over a set. -/
noncomputable def derivSup (F : ℝ → ℝ) (K : Set ℝ) (r : ℕ) : ℝ :=
  sSup ((fun x ↦ |iteratedDeriv r F x|) '' K)

/-- On a compact subset of an open set of smoothness, `|F^(r)|` is at most its supremum. -/
private theorem abs_iteratedDeriv_le_derivSup {F : ℝ → ℝ} {K U : Set ℝ} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hF : ContDiffOn ℝ ∞ F U) (r : ℕ) {x : ℝ} (hx : x ∈ K) :
    |iteratedDeriv r F x| ≤ derivSup F K r := by
  have hcontU : ContinuousOn (iteratedDeriv r F) U := by
    have h := hF.continuousOn_iteratedDerivWithin (ENat.natCast_le_of_coe_top_le_withTop le_rfl r)
        hU.uniqueDiffOn
    exact h.congr fun y hy ↦ (iteratedDerivWithin_of_isOpen hU hy).symm
  have hcont : ContinuousOn (fun y ↦ |iteratedDeriv r F y|) K :=
    (continuous_abs.comp_continuousOn hcontU).mono hKU
  have hbdd : BddAbove ((fun y ↦ |iteratedDeriv r F y|) '' K) :=
    (hK.image_of_continuousOn hcont).bddAbove
  exact le_csSup hbdd (mem_image_of_mem _ hx)

/-- The supremum is nonnegative when the set is nonempty. -/
theorem derivSup_nonneg_of_mem {F : ℝ → ℝ} {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hF : ContDiffOn ℝ ∞ F U) (r : ℕ) {x : ℝ} (hx : x ∈ K) : 0 ≤ derivSup F K r :=
  (abs_nonneg _).trans (abs_iteratedDeriv_le_derivSup hK hU hKU hF r hx)

/-- The set where `cos ≠ 0`. -/
def cosNeZero : Set ℝ := {x | Real.cos x ≠ 0}

/-- `{cos ≠ 0}` is open. -/
theorem isOpen_cosNeZero : IsOpen cosNeZero := isOpen_ne_fun Real.continuous_cos continuous_const

/-- `tan` is smooth where `cos ≠ 0`. -/
theorem contDiffOn_tan : ContDiffOn ℝ ∞ Real.tan cosNeZero := fun _ hx ↦
  (Real.contDiffAt_tan.2 hx).contDiffWithinAt

/-- `sec` is smooth where `cos ≠ 0`. -/
theorem contDiffOn_sec : ContDiffOn ℝ ∞ (fun x ↦ (Real.cos x)⁻¹) cosNeZero :=
  Real.contDiff_cos.contDiffOn.inv fun _ hx ↦ hx

/-- `[-rad, rad] ⊆ {cos ≠ 0}` for `rad < π/2`. -/
theorem Icc_subset_cosNeZero {rad : ℝ} (hrad : rad < Real.pi / 2) : Icc (-rad) rad ⊆ cosNeZero :=
  fun x hx ↦ (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne'

/-- `arcsin` is smooth on `(-1, 1)`. -/
theorem contDiffOn_arcsin : ContDiffOn ℝ ∞ Real.arcsin (Ioo (-1) 1) := fun _ hx ↦
  (Real.contDiffAt_arcsin hx.1.ne' hx.2.ne).contDiffWithinAt

/-- `[-rad, rad] ⊆ (-1, 1)` for `rad < 1`. -/
theorem Icc_subset_Ioo_neg_one_one {rad : ℝ} (hrad : rad < 1) : Icc (-rad) rad ⊆ Ioo (-1) 1 :=
  fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩

end LadderAux

namespace LadderMem

/-- Composition: if `f` is a member with ladder `Lam` of total amplitude at most `T`, `F` is smooth
on an open set containing the range with `|F^(r)(f)| ≤ m_r`, and `|F ∘ f| ≤ S_F`, then `F ∘ f` is a
member with the same ladder and constants `C.compWith (m_r (2 T)^(r-1))`. -/
theorem comp {C : CSeq} {n : ℕ} {a b : ℝ} {f : ℝ → ℝ} {S : ℝ} {Lam : Ladder}
    (hf : LadderMem C n a b f S Lam) {F : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) (hfU : ∀ t ∈ Icc a b, f t ∈ U) (m : ℕ → ℝ)
    (hm : ∀ r, 1 ≤ r → r ≤ n → ∀ t ∈ Icc a b, |iteratedDeriv r F (f t)| ≤ m r)
    {T : ℝ} (hT : Lam.ampSum ≤ T) {SF : ℝ} (hSF : ∀ t ∈ Icc a b, |F (f t)| ≤ SF) :
    LadderMem (C.compWith fun r ↦ m r * (2 * T) ^ (r - 1)) n a b (fun t ↦ F (f t)) SF Lam where
  lt := hf.lt
  smooth := hF.comp hf.smooth hfU
  wf := hf.wf
  size := fun t ht ↦ by rw [Real.norm_eq_abs]; exact hSF t ht
  deriv_le := by
    intro k hk hkn t ht
    have hs := hf.uniqueDiffOn
    have hcomp : iteratedDerivWithin k (fun t ↦ F (f t)) (Icc a b) t =
        ∑ c : OrderedFinpartition k, iteratedDerivWithin c.length F U (f t) *
          ∏ j, iteratedDerivWithin (c.partSize j) f (Icc a b) t :=
      iteratedDerivWithin_comp_eq_sum_orderedFinpartition (hF (f t) (hfU t ht)) (hf.smooth t ht)
        hU.uniqueDiffOn hs ht hfU (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
    rw [hcomp, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [CSeq.compWith_apply, Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have hlen : 0 < c.length := c.length_pos (by omega)
    have hlen_le : c.length ≤ n := c.length_le.trans hkn
    have hout : |iteratedDerivWithin c.length F U (f t)| ≤ m c.length := by
      rw [iteratedDerivWithin_of_isOpen hU (hfU t ht)]
      exact hm c.length hlen hlen_le t ht
    have hm0 : 0 ≤ m c.length := (abs_nonneg _).trans hout
    have hCprod : 0 ≤ ∏ j, C (c.partSize j) := Finset.prod_nonneg fun j _ ↦ C.nonneg _
    have hin : |∏ j, iteratedDerivWithin (c.partSize j) f (Icc a b) t| ≤
        (∏ j, C (c.partSize j)) * ((2 * Lam.ampSum) ^ (c.length - 1) * Lam.L k) := by
      rw [Finset.abs_prod]
      calc ∏ j, |iteratedDerivWithin (c.partSize j) f (Icc a b) t|
          ≤ ∏ j, (C (c.partSize j) * Lam.L (c.partSize j)) :=
            Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _)
              (fun j _ ↦ hf.deriv_abs_le (c.partSize_pos j) ((c.partSize_le j).trans hkn) ht)
        _ = (∏ j, C (c.partSize j)) * ∏ j, Lam.L (c.partSize j) := Finset.prod_mul_distrib
        _ ≤ (∏ j, C (c.partSize j)) * ((2 * Lam.ampSum) ^ (c.length - 1) * Lam.L k) := by
            apply mul_le_mul_of_nonneg_left _ hCprod
            have hne : (Finset.univ : Finset (Fin c.length)).Nonempty :=
              Finset.univ_nonempty_iff.2 ⟨⟨0, hlen⟩⟩
            have := Ladder.prod_L_le_finset hf.wf (fun j ↦ c.partSize j) Finset.univ hne
            rwa [Finset.card_univ, Fintype.card_fin,
                PDE.Analysis.sum_partSize] at this
    have hA0 : 0 ≤ 2 * Lam.ampSum := by linarith [hf.wf.ampSum_nonneg]
    have h2T : (2 * Lam.ampSum) ^ (c.length - 1) ≤ (2 * T) ^ (c.length - 1) :=
      pow_le_pow_left₀ hA0 (by linarith) _
    have hLk := hf.wf.L_nonneg k
    calc |iteratedDerivWithin c.length F U (f t) * ∏ j,
          iteratedDerivWithin (c.partSize j) f (Icc a b) t|
        = |iteratedDerivWithin c.length F U (f t)| * |∏ j,
          iteratedDerivWithin (c.partSize j) f (Icc a b) t| :=
          abs_mul _ _
      _ ≤ m c.length * ((∏ j, C (c.partSize j)) * ((2 * Lam.ampSum) ^ (c.length - 1) * Lam.L k)) :=
          mul_le_mul hout hin (abs_nonneg _) hm0
      _ = (m c.length * (2 * Lam.ampSum) ^ (c.length - 1)) * (∏ j, C (c.partSize j)) *
          Lam.L k := by ring
      _ ≤ (m c.length * (2 * T) ^ (c.length - 1)) * (∏ j, C (c.partSize j)) * Lam.L k := by
          gcongr
      _ ≤ Max.max 1 (m c.length * (2 * T) ^ (c.length - 1)) *
          (∏ j, C (c.partSize j)) * Lam.L k := by
          gcongr
          exact le_max_right _ _

/-- Composition when `2 T ≤ 1`: the constants are `bell` scaled by a bound `K'` on the derivatives
of `F`. -/
private theorem comp_small {C : CSeq} {n : ℕ} {a b : ℝ} {f : ℝ → ℝ} {S : ℝ} {Lam : Ladder}
    (hf : LadderMem C n a b f S Lam) {F : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) (hfU : ∀ t ∈ Icc a b, f t ∈ U) (m : ℕ → ℝ)
    (hm : ∀ r, 1 ≤ r → r ≤ n → ∀ t ∈ Icc a b, |iteratedDeriv r F (f t)| ≤ m r)
    {T : ℝ} (hT : Lam.ampSum ≤ T) (h2T : 2 * T ≤ 1) {K' : ℝ} (hK : ∀ r, 1 ≤ r → r ≤ n → m r ≤ K')
    (hK0 : 0 ≤ K') {SF : ℝ} (hSF : ∀ t ∈ Icc a b, |F (f t)| ≤ SF) :
    LadderMem (C.bell.scale fun _ ↦ K') n a b (fun t ↦ F (f t)) SF Lam := by
  have hT0 : 0 ≤ T := hf.wf.ampSum_nonneg.trans hT
  refine (hf.comp hU hF hfU m hm hT hSF).const_mono fun k hk hkn ↦ ?_
  rw [CSeq.scale_apply]
  refine CSeq.compWith_le_bell C hk fun r hr hrk ↦ ?_
  calc m r * (2 * T) ^ (r - 1) ≤ K' * 1 :=
        mul_le_mul (hK r hr (hrk.trans hkn)) (pow_le_one₀ (by linarith) h2T)
          (pow_nonneg (by linarith) _) hK0
    _ = K' := mul_one _

/-- `sin ∘ f` when `2 T ≤ 1`, with constants `bell`. -/
theorem sin_small {C : CSeq} {n : ℕ} {a b : ℝ} {f : ℝ → ℝ} {S : ℝ} {Lam : Ladder}
    (hf : LadderMem C n a b f S Lam) {T : ℝ} (hT : Lam.ampSum ≤ T) (h2T : 2 * T ≤ 1)
    {SF : ℝ} (hSF : ∀ t ∈ Icc a b, |Real.sin (f t)| ≤ SF) :
    LadderMem C.bell n a b (fun t ↦ Real.sin (f t)) SF Lam := by
  have := hf.comp_small isOpen_univ Real.contDiff_sin.contDiffOn (fun t _ ↦ mem_univ _) (fun _ ↦ 1)
    (fun r _ _ t _ ↦ Real.abs_iteratedDeriv_sin_le_one r (f t)) hT h2T (fun _ _ _ ↦ le_rfl)
      zero_le_one hSF
  exact this.const_mono fun k _ _ ↦ by simp

/-- `exp ∘ f` with constants `compWith (e^S (2 T)^(r-1))`. -/
theorem exp {C : CSeq} {n : ℕ} {a b : ℝ} {f : ℝ → ℝ} {S : ℝ} {Lam : Ladder}
    (hf : LadderMem C n a b f S Lam) {T : ℝ} (hT : Lam.ampSum ≤ T)
    {SF : ℝ} (hSF : ∀ t ∈ Icc a b, |Real.exp (f t)| ≤ SF) :
    LadderMem (C.compWith fun r ↦ Real.exp S * (2 * T) ^ (r - 1)) n a b
      (fun t ↦ Real.exp (f t)) SF Lam :=
  hf.comp isOpen_univ Real.contDiff_exp.contDiffOn (fun t _ ↦ mem_univ _) (fun _ ↦ Real.exp S)
    (fun r _ _ t ht ↦ by
      rw [iteratedDeriv_exp, Real.abs_exp]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hf.size_abs ht))) hT hSF

/-- `exp ∘ (-f)` with constants `compWith (e^S (2 T)^(r-1))`. -/
theorem exp_neg {C : CSeq} {n : ℕ} {a b : ℝ} {f : ℝ → ℝ} {S : ℝ} {Lam : Ladder}
    (hf : LadderMem C n a b f S Lam) {T : ℝ} (hT : Lam.ampSum ≤ T)
    {SF : ℝ} (hSF : ∀ t ∈ Icc a b, |Real.exp (-f t)| ≤ SF) :
    LadderMem (C.compWith fun r ↦ Real.exp S * (2 * T) ^ (r - 1)) n a b
      (fun t ↦ Real.exp (-f t)) SF Lam :=
  hf.comp (F := fun x ↦ Real.exp (-x)) isOpen_univ (Real.contDiff_exp.comp contDiff_neg).contDiffOn
    (fun t _ ↦ mem_univ _) (fun _ ↦ Real.exp S)
    (fun r _ _ t ht ↦ by
      rw [iteratedDeriv_comp_neg, iteratedDeriv_exp, smul_eq_mul, abs_mul, abs_pow,
          abs_neg, abs_one,
        one_pow, one_mul, Real.abs_exp]
      exact Real.exp_le_exp.2 ((neg_le_abs _).trans (hf.size_abs ht))) hT hSF

/-- `arcsin ∘ f` for `|f| ≤ rad < 1`. -/
theorem arcsin {C : CSeq} {n : ℕ} {a b : ℝ} {f : ℝ → ℝ} {S : ℝ} {Lam : Ladder}
    (hf : LadderMem C n a b f S Lam) {rad : ℝ} (hrad : rad < 1)
    (hfr : ∀ t ∈ Icc a b, |f t| ≤ rad) {T : ℝ} (hT : Lam.ampSum ≤ T)
    {SF : ℝ} (hSF : ∀ t ∈ Icc a b, |Real.arcsin (f t)| ≤ SF) :
    LadderMem (C.compWith fun r ↦ derivSup Real.arcsin (Icc (-rad) rad) r * (2 * T) ^ (r - 1)) n a b
      (fun t ↦ Real.arcsin (f t)) SF Lam :=
  hf.comp (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)) contDiffOn_arcsin
    (fun t ht ↦ Icc_subset_Ioo_neg_one_one hrad (abs_le.1 (hfr t ht)))
    (fun r ↦ derivSup Real.arcsin (Icc (-rad) rad) r)
    (fun r _ _ t ht ↦ abs_iteratedDeriv_le_derivSup isCompact_Icc isOpen_Ioo
      (Icc_subset_Ioo_neg_one_one hrad) contDiffOn_arcsin r (abs_le.1 (hfr t ht))) hT hSF

/-- `tan ∘ f` for `|f| ≤ rad < π/2`. -/
theorem tan {C : CSeq} {n : ℕ} {a b : ℝ} {f : ℝ → ℝ} {S : ℝ} {Lam : Ladder}
    (hf : LadderMem C n a b f S Lam) {rad : ℝ} (hrad : rad < Real.pi / 2)
    (hfr : ∀ t ∈ Icc a b, |f t| ≤ rad) {T : ℝ} (hT : Lam.ampSum ≤ T)
    {SF : ℝ} (hSF : ∀ t ∈ Icc a b, |Real.tan (f t)| ≤ SF) :
    LadderMem (C.compWith fun r ↦ derivSup Real.tan (Icc (-rad) rad) r * (2 * T) ^ (r - 1)) n a b
      (fun t ↦ Real.tan (f t)) SF Lam :=
  hf.comp isOpen_cosNeZero contDiffOn_tan
    (fun t ht ↦ Icc_subset_cosNeZero hrad (abs_le.1 (hfr t ht)))
    (fun r ↦ derivSup Real.tan (Icc (-rad) rad) r)
    (fun r _ _ t ht ↦ abs_iteratedDeriv_le_derivSup isCompact_Icc isOpen_cosNeZero
      (Icc_subset_cosNeZero hrad) contDiffOn_tan r (abs_le.1 (hfr t ht))) hT hSF

/-- `sec ∘ f` for `|f| ≤ rad < π/2`. -/
theorem sec {C : CSeq} {n : ℕ} {a b : ℝ} {f : ℝ → ℝ} {S : ℝ} {Lam : Ladder}
    (hf : LadderMem C n a b f S Lam) {rad : ℝ} (hrad : rad < Real.pi / 2)
    (hfr : ∀ t ∈ Icc a b, |f t| ≤ rad) {T : ℝ} (hT : Lam.ampSum ≤ T)
    {SF : ℝ} (hSF : ∀ t ∈ Icc a b, |(Real.cos (f t))⁻¹| ≤ SF) :
    LadderMem (C.compWith fun r ↦
      derivSup (fun x ↦ (Real.cos x)⁻¹) (Icc (-rad) rad) r * (2 * T) ^ (r - 1))
      n a b (fun t ↦ (Real.cos (f t))⁻¹) SF Lam :=
  hf.comp (F := fun x ↦ (Real.cos x)⁻¹) isOpen_cosNeZero contDiffOn_sec
    (fun t ht ↦ Icc_subset_cosNeZero hrad (abs_le.1 (hfr t ht)))
    (fun r ↦ derivSup (fun x ↦ (Real.cos x)⁻¹) (Icc (-rad) rad) r)
    (fun r _ _ t ht ↦ abs_iteratedDeriv_le_derivSup isCompact_Icc isOpen_cosNeZero
      (Icc_subset_cosNeZero hrad) contDiffOn_sec r (abs_le.1 (hfr t ht))) hT hSF

end LadderMem

end AffineCore

end
