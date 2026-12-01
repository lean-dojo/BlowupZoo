/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Framework.Ladder.ProductN
public import AffineCore.Gauge.Framework.Ladder.Compose

/-!
# Constants that agree up to an order

`AgreeUpTo C C' k`: two constant sequences agree at every index `i ≤ k`. The relation passes through
maxima, the composition constants `compWith` and `bell`, the convolution `convN` and `ofBounds`, so
constants built from sequences that agree up to `k` agree up to `k`.
-/

public section

noncomputable section

namespace AffineCore

namespace CSeq

/-- `C` and `C'` agree at every index up to `k`. -/
@[expose] def AgreeUpTo (C C' : CSeq) (k : ℕ) : Prop := ∀ i ≤ k, C i = C' i

namespace AgreeUpTo

/-- A sequence agrees with itself. -/
theorem refl (C : CSeq) (k : ℕ) : AgreeUpTo C C k := fun _ _ ↦ rfl

/-- Agreement up to `k` gives agreement up to any `k' ≤ k`. -/
theorem mono {C C' : CSeq} {k : ℕ} (h : AgreeUpTo C C' k) {k' : ℕ} (hk : k' ≤ k) :
    AgreeUpTo C C' k' :=
  fun i hi ↦ h i (hi.trans hk)

/-- Agreement up to `k` gives equality at `k`. -/
theorem apply_eq {C C' : CSeq} {k : ℕ} (h : AgreeUpTo C C' k) : C k = C' k := h k le_rfl

/-- Agreement passes to maxima. -/
theorem max {C C' D D' : CSeq} {k : ℕ} (hC : AgreeUpTo C C' k) (hD : AgreeUpTo D D' k) :
    AgreeUpTo (C.max D) (C'.max D') k :=
  fun i hi ↦ by rw [max_apply, max_apply, hC i hi, hD i hi]

/-- Agreement passes to `compWith`. -/
theorem compWith {C C' : CSeq} {k : ℕ} (hC : AgreeUpTo C C' k) (K : ℕ → ℝ) :
    AgreeUpTo (C.compWith K) (C'.compWith K) k := by
  intro i hi
  rw [compWith_apply, compWith_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact hC _ ((c.partSize_le j).trans hi)

/-- Agreement passes to `bell`. -/
theorem bell {C C' : CSeq} {k : ℕ} (hC : AgreeUpTo C C' k) :
    AgreeUpTo C.bell C'.bell k := hC.compWith _

/-- Agreement passes to `convN`. -/
theorem convN {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {Cs Cs' : ι → CSeq}
    (h : ∀ s, AgreeUpTo (Cs s) (Cs' s) k) : AgreeUpTo (convN Cs) (convN Cs') k := by
  intro i hi
  rw [convN_apply, convN_apply]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  refine h s _ (le_trans ?_ hi)
  calc Multiset.count s (p : Multiset ι) ≤
        Multiset.card (p : Multiset ι) := Multiset.count_le_card _ _
    _ = i := Sym.card_coe

/-- Agreement of bounds up to `k` gives agreement of `ofBounds`. -/
theorem ofBounds {k : ℕ} {c c' : ℕ → ℝ} (h : ∀ i ≤ k, c i = c' i) :
    AgreeUpTo (ofBounds c) (ofBounds c') k :=
  fun i hi ↦ by rw [ofBounds_apply, ofBounds_apply, h i hi]

end AgreeUpTo

end CSeq

end AffineCore

end
