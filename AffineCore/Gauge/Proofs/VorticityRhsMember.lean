/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Leaves.R06
import AffineCore.Gauge.Framework.Ladder.RowV34
import AffineCore.Gauge.Proofs.TiltSteer

/-!
# Proposition 4.11, row E4: the right side of the vorticity equation

From the ladder of `sin φ_p` (`V3_2`) and of the gradient amplitude `A_p` (row E7A), the right side
`VOm p = -A_p sin φ_p` of the vorticity equation is laddered on each phase with size
`(1 + ε) σ_p² S_φ` and the product weights (`VorticityRhsMemberStatement.proof`).
-/

public section

noncomputable section
open Set

namespace AffineCore

namespace VorticityRhsMemberStatement

open MasterRun Ladders TimeRegularity

/-- `∏_{s : Fin 2} ![a, b] s = a b`. -/
private theorem V3_4_prod_fin_two (a b : ℝ) : ∏ s : Fin 2, ![a, b] s = a * b := by norm_num

/-- On a subinterval of the stage, a ladder of `sin φ_p` gives the ladder of `VOm p` by the product
rule with the E7A ladder of `A_p`. -/
private theorem V3_4_part {run : MasterRun} {H : run.Facts} {C : CSeq} {n l p : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hp : 1 ≤ p) (hpl : p + 1 ≤ l)
    {a b : ℝ} (ha : run.tIn l ≤ a) (hb : b ≤ run.tB l) (hab : a < b)
    {SPhi : ℝ} {aPhi : ℕ → ℝ}
    (hsin : LadderMem C.bell n a b (fun t ↦ Real.sin (run.phi p t)) SPhi
      (Ladder.ofFn run.X aPhi l)) :
    LadderMem (CSeq.convN ![C, C.bell]) n a b (run.VOm p) ((1 + run.eps) * run.sig p ^ 2 * SPhi)
      (Ladder.ofFn run.X (fun j ↦ hatS SPhi (Ladder.ofFn run.X aPhi l) * run.ampE7A p j +
        hatS ((1 + run.eps) * run.sig p ^ 2) (Ladder.ofFn run.X (run.ampE7A p) l) * aPhi j) l) := by
  have hl : 1 ≤ l := by omega
  have hA := (memE7A hI hp hpl).restrict ha hb hab
  have hprod := LadderMem.prod_ofFn (Cs := ![C, C.bell])
    (fs := ![run.Aamp p, fun t ↦ Real.sin (run.phi p t)])
    (Ss := ![(1 + run.eps) * run.sig p ^ 2, SPhi])
    (Ts := ![hatS ((1 + run.eps) * run.sig p ^ 2) (Ladder.ofFn run.X (run.ampE7A p) l),
      hatS SPhi (Ladder.ofFn run.X aPhi l)])
    (as := ![run.ampE7A p, aPhi]) (n := n) (a := a) (b := b) (X := run.X) (l := l)
    (by intro s; fin_cases s <;>
         simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
           Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
         assumption) (fun j _ ↦ H.X_pos j)
    (by intro s; fin_cases s <;> simp)
  have hfun : (fun j ↦ ∑ s : Fin 2, (∏ s' ∈ Finset.univ.erase s,
      ![hatS ((1 + run.eps) * run.sig p ^ 2) (Ladder.ofFn run.X (run.ampE7A p) l),
        hatS SPhi (Ladder.ofFn run.X aPhi l)] s') * ![run.ampE7A p, aPhi] s j) =
      fun j ↦ hatS SPhi (Ladder.ofFn run.X aPhi l) * run.ampE7A p j +
        hatS ((1 + run.eps) * run.sig p ^ 2) (Ladder.ofFn run.X (run.ampE7A p) l) * aPhi j := by
    funext j; rw [AffineCore.TiltSteerStatement.V5_Sl_sum2_erase]; simp
  have h := hprod.neg.congr (g := run.VOm p) fun t _ ↦ by simp [MasterRun.VOm, Fin.prod_univ_two]
  rw [V3_4_prod_fin_two, hfun] at h
  exact h

/-- `V3_4_concl` from `V3_2_concl`, on both phases. -/
private theorem V3_4_core {run : MasterRun} {H : run.Facts} {C : CSeq} {n l p : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 2 ≤ l) (hp : 1 ≤ p) (hpl : p + 1 ≤ l)
    (hsin : run.V3_2_concl C n l p) : run.V3_4_concl C n l p :=
  ⟨V3_4_part hI hp hpl le_rfl (H.t1_lt_tB l (by omega)).le
      ((H.tIn_lt_tA l (by omega)).trans (H.tA_lt_t1 l (by omega))) hsin.1,
    V3_4_part hI hp hpl
      ((H.tIn_lt_tA l (by omega)).trans (H.tA_lt_t1 l (by omega))).le le_rfl
      (H.t1_lt_tB l (by omega)) hsin.2⟩

end VorticityRhsMemberStatement

/-- The leaf `V3_4` of Proposition 4.11 for every readout run. -/
theorem VorticityRhsMemberStatement.proof : VorticityRhsMemberStatement :=
  fun _ _ _ _ _ _ hI hl hp hpl hsin ↦
    AffineCore.VorticityRhsMemberStatement.V3_4_core hI hl hp hpl hsin

end AffineCore

end
