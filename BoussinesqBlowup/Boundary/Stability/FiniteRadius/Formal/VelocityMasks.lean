module

public import BoussinesqBlowup.Boundary.Analysis.FarFieldCalculus
public import BoussinesqBlowup.Boundary.Interfaces.HolderFarFieldCertificates
import Upstream.PDEAtlas.Analysis.Approximation.RectanglePrefix
import Upstream.PDEAtlas.Analysis.Calculus.SeparatedSquares

/-!
# The two zero masks of separated velocity

## Motivation
Do the masked maxima cover the exact exterior in (8.68), including equality at a knot?

## The idea
Choose a containing rectangle beyond one of the two discarded prefixes. Use a derivative
entry directly; for a velocity height use the positive radial divisor of that same cell.

## Main results
* `FrozenProfile.velocityDeriv_le_of_retained_cells` (all): the small-square exterior.
* `FrozenProfile.velocity_le_radius_of_retained_cells` (all): the large-square exterior.

## Relations
The mask lemma `PDE.Analysis.exists_mem_retained_rectangle` supplies both cell selections.
The conclusions are the two box estimates used by `ProfileVelocityBounds.separatedPair`.

## What stays open
Every small endpoint needs a partner price or a direct increment comparison. A bound on the
squared diagonal of the discarded quotient rectangle suffices but is not necessary.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set

variable {m n : ℕ} {a : Fin (m + 2) → ℝ} {b : Fin (n + 2) → ℝ}

/-- The derivative maximum after masking a Cartesian prefix bounds the physical derivative
on the closed exterior of the exact small square, provided both excluded prefixes fit. -/
theorem FrozenProfile.velocityDeriv_le_of_retained_cells (P : FrozenProfile) (axis comp : Fin 2)
    (ha : Monotone a) (hb : Monotone b) (first : Fin (m + 1)) (second : Fin (n + 1))
    {cut cap : ℝ} (haCut : a first.castSucc ≤ cut) (hbCut : b second.castSucc ≤ cut)
    (price : Fin (m + 1) → Fin (n + 1) → ℝ)
    (cell : ∀ i j, first ≤ i ∨ second ≤ j → ∀ y : ℝ^2, y 0 ∈ Icc (a i.castSucc) (a i.succ) →
      y 1 ∈ Icc (b j.castSucc) (b j.succ) → |P.numericalVelocityDeriv axis comp y| ≤ price i j)
    (bound : ∀ i j, first ≤ i ∨ second ≤ j → price i j ≤ cap) {y : ℝ^2}
    (hx : y 0 ∈ Icc (a 0) (a (Fin.last (m + 1)))) (hy : y 1 ∈ Icc (b 0) (b (Fin.last (n + 1))))
    (hout : cut ≤ y 0 ∨ cut ≤ y 1) : |P.numericalVelocityDeriv axis comp y| ≤ cap := by
  obtain ⟨i, j, hret, hi, hj⟩ := PDE.Analysis.exists_mem_retained_rectangle ha hb first second
    haCut hbCut hx hy hout
  exact (cell i j hret y hi hj).trans (bound i j hret)

/-- On the movable small square, the two strict upper-knot searches and their retained
derivative heights give the consumer its bound. No comparison with the ideal half cut is used. -/
theorem FrozenProfile.velocityDeriv_le_of_small_mask (P : FrozenProfile) (axis comp : Fin 2)
    (ha : Monotone a) (hb : Monotone b) (first : Fin (m + 1)) (second : Fin (n + 1))
    {cut cap : ℝ} (ha0 : a 0 ≤ cut) (hb0 : b 0 ≤ cut)
    (left : ∀ i < first, ¬cut < a i.succ) (bottom : ∀ j < second, ¬cut < b j.succ)
    (cell : ∀ i j, first ≤ i ∨ second ≤ j → ∀ y : ℝ^2, y 0 ∈ Icc (a i.castSucc) (a i.succ) →
      y 1 ∈ Icc (b j.castSucc) (b j.succ) → |P.numericalVelocityDeriv axis comp y| ≤ cap)
    {y : ℝ^2} (hx : y 0 ∈ Icc (a 0) (a (Fin.last (m + 1))))
    (hy : y 1 ∈ Icc (b 0) (b (Fin.last (n + 1)))) (hout : cut ≤ y 0 ∨ cut ≤ y 1) :
    |P.numericalVelocityDeriv axis comp y| ≤ cap :=
  P.velocityDeriv_le_of_retained_cells axis comp ha hb first second
    (PDE.Analysis.lower_le_of_no_earlier_upper_gt a first ha0 left)
    (PDE.Analysis.lower_le_of_no_earlier_upper_gt b second hb0 bottom)
    (fun _ _ ↦ cap) cell (fun _ _ _ ↦ le_rfl) hx hy hout

/-- On the closed exterior of the skipped rectangle, compare the finite retained quotient
with the true radial quotient without dividing by the radius of a masked origin cell. -/
theorem FrozenProfile.velocity_le_radius_of_retained_cells (P : FrozenProfile) (comp : Fin 2)
    (ha : Monotone a) (hb : Monotone b) (first : Fin (m + 1)) (second : Fin (n + 1))
    {left bottom cap : ℝ} (haCut : a first.castSucc ≤ left) (hbCut : b second.castSucc ≤ bottom)
    (ha0 : 0 ≤ a 0) (hb0 : 0 ≤ b 0) (haPos : 0 < a first.castSucc) (hbPos : 0 < b second.castSucc)
    (price : Fin (m + 1) → Fin (n + 1) → ℝ)
    (cell : ∀ i j, first ≤ i ∨ second ≤ j → ∀ y : ℝ^2, y 0 ∈ Icc (a i.castSucc) (a i.succ) →
      y 1 ∈ Icc (b j.castSucc) (b j.succ) → |P.numericalVelocity y comp| ≤ price i j)
    (bound : ∀ i j, first ≤ i ∨ second ≤ j →
      price i j / √(a i.castSucc ^ 2 + b j.castSucc ^ 2) ≤ cap)
    {y : ℝ^2} (hx : y 0 ∈ Icc (a 0) (a (Fin.last (m + 1))))
    (hy : y 1 ∈ Icc (b 0) (b (Fin.last (n + 1)))) (hout : left ≤ y 0 ∨ bottom ≤ y 1) :
    |P.numericalVelocity y comp| ≤ cap * ‖y‖ := by
  obtain ⟨i, j, hret, hi, hj⟩ := PDE.Analysis.exists_mem_retained_rectangle ha hb first second
    haCut hbCut hx hy hout
  have hleft := ha0.trans (ha (Fin.zero_le i.castSucc))
  have hbottom := hb0.trans (hb (Fin.zero_le j.castSucc))
  have hpos : 0 < √(a i.castSucc ^ 2 + b j.castSucc ^ 2) := by
    apply Real.sqrt_pos.2
    rcases hret with h | h
    · have hp := haPos.trans_le (ha (Fin.castSucc_le_castSucc_iff.mpr h))
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg _)
    · have hp := hbPos.trans_le (hb (Fin.castSucc_le_castSucc_iff.mpr h))
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hp)
  have hv := cell i j hret y hi hj
  have hc := bound i j hret
  have hcap := (div_nonneg ((abs_nonneg _).trans hv) hpos.le).trans hc
  apply (hv.trans ((div_le_iff₀ hpos).1 hc)).trans
  apply mul_le_mul_of_nonneg_left _ hcap
  rw [norm_eq_sqrt_coord]
  exact Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ hleft hi.1 2)
    (pow_le_pow_left₀ hbottom hj.1 2))

/-- The two retained quotient tables cover every admissible partner when the joint squared
diagonal of the masked product fits. The two edges need not each fit the exact square. -/
theorem FrozenProfile.velocity_le_radius_of_retained_partner (P : FrozenProfile) (comp : Fin 2)
    (ha : Monotone a) (hb : Monotone b) (first : Fin (m + 1)) (second : Fin (n + 1))
    {s ρ cap : ℝ} (hρ : 0 ≤ ρ)
    (guard : max s (a first.castSucc) ^ 2 + max s (b second.castSucc) ^ 2 ≤ ρ ^ 2)
    (ha0 : 0 ≤ a 0) (hb0 : 0 ≤ b 0) (haPos : 0 < a first.castSucc) (hbPos : 0 < b second.castSucc)
    (price : Fin (m + 1) → Fin (n + 1) → ℝ)
    (cell : ∀ i j, first ≤ i ∨ second ≤ j → ∀ y : ℝ^2, y 0 ∈ Icc (a i.castSucc) (a i.succ) →
      y 1 ∈ Icc (b j.castSucc) (b j.succ) → |P.numericalVelocity y comp| ≤ price i j)
    (bound : ∀ i j, first ≤ i ∨ second ≤ j →
      price i j / √(a i.castSucc ^ 2 + b j.castSucc ^ 2) ≤ cap)
    {y : ℝ^2} (hx : y 0 ∈ Icc (a 0) (a (Fin.last (m + 1))))
    (hy : y 1 ∈ Icc (b 0) (b (Fin.last (n + 1))))
    (hyQ : y ∈ quadrant) {p : ℝ^2} (hp : p ∈ quadrant) (hs0 : p 0 < s) (hs1 : p 1 < s)
    (hd : ρ ≤ ‖p - y‖) :
    |P.numericalVelocity y comp| ≤ cap * ‖y‖ :=
  P.velocity_le_radius_of_retained_cells comp ha hb first second le_rfl le_rfl ha0 hb0
    haPos hbPos price cell bound hx hy
    (PDE.Analysis.partner_mem_rectangle_exterior hρ guard hp.1 hp.2 hs0 hs1 hyQ.1 hyQ.2 hd)

end Boussinesq.BoundaryBlowup
