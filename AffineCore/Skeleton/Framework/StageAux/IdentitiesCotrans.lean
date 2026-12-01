/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Design.Statement.StageAnalysis
public import AffineCore.Skeleton.Statement.StageAnalysis.Identities
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Skeleton.Proofs.Planar.OwnedOmegaNatural
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Lemma 4.1 (i): the covector law along the skeleton

Part (i) of Lemma 4.1 (`CovectorTransport`) states the covector law `ζ' = -Dᵀ ζ` for every layer
of the skeleton readout on its window. Since `ζ = Minvᵀ p` and `Minv` is the inverse of the flow map
`M` with `M' = D M`, this follows from the loop part of Lemma S (`covectorTransport_of_facts`). The
first lemmas identify the transpose of an inverse with the cotransform.
-/

public section

noncomputable section

open Set Filter Topology
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace IdentitiesCotrans

open Mat2 StageAnalysis

/-- A matrix with a left inverse has nonzero determinant. -/
private theorem det_ne_zero_of_comp_eq_id {M Minv : Mat2}
    (h : Minv.comp M = ContinuousLinearMap.id ℝ R2) : det M ≠ 0 := by
  have h1 : det Minv * det M = 1 := by
    rw [← AffineCore.Planar.OwnedOmegaNaturalStatement.det_comp_planar, h, det_id]
  intro h0
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

/-- The transpose of a left inverse of `M` is the cotransform of `M`. -/
private theorem transpose_eq_cotrans {M Minv : Mat2}
    (h : Minv.comp M = ContinuousLinearMap.id ℝ R2) (hdet : det M ≠ 0) :
    transpose Minv = cotrans M := by
  have ht : (transpose M).comp (transpose Minv) = ContinuousLinearMap.id ℝ R2 := by
    apply ext_entry
    intro i k
    have hik := congrArg (fun X : Mat2 ↦ entry X k i) h
    simp only [entry_comp] at hik
    rw [entry_comp, entry_transpose, entry_transpose, entry_transpose, entry_transpose]
    have hid : entry (ContinuousLinearMap.id ℝ R2) i k =
        entry (ContinuousLinearMap.id ℝ R2) k i := by
      simp only [entry, ContinuousLinearMap.coe_id', id_eq, e_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    rw [hid, ← hik]
    ring
  calc transpose Minv
      = ((cotrans M).comp (transpose M)).comp (transpose Minv) := by
        rw [cotrans_comp_transpose M hdet, ContinuousLinearMap.id_comp]
    _ = (cotrans M).comp ((transpose M).comp (transpose Minv)) := by
        rw [ContinuousLinearMap.comp_assoc]
    _ = cotrans M := by rw [ht, ContinuousLinearMap.comp_id]

/-- On the window of layer `j`, with `M' = D M`, `Minv` the inverse of `M` and `ζ = Minvᵀ p`, the
covector satisfies `ζ' = -Dᵀ ζ`. -/
private theorem zeta_hasDerivWithinAt (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    {j : ℕ} {t : ℝ} (ht : t ∈ S.Iwin j)
    (hM : HasDerivWithinAt (S.M j) ((S.Dbelow P N1 k j t).comp (S.M j t)) (S.Iwin j) t)
    (hinv : ∀ τ ∈ S.Iwin j, (S.Minv j τ).comp (S.M j τ) = ContinuousLinearMap.id ℝ R2)
    (hz : ∀ τ ∈ S.Iwin j, S.zeta j τ = transpose (S.Minv j τ) (S.p j)) :
    HasDerivWithinAt (S.zeta j)
      (-(ContinuousLinearMap.adjoint (S.Dbelow P N1 k j t) (S.zeta j t))) (S.Iwin j) t := by
  have hdet : ∀ τ ∈ S.Iwin j, det (S.M j τ) ≠ 0 :=
    fun τ hτ ↦ det_ne_zero_of_comp_eq_id (hinv τ hτ)
  have hzc : ∀ τ ∈ S.Iwin j, S.zeta j τ = cotrans (S.M j τ) (S.p j) := fun τ hτ ↦ by
    rw [hz τ hτ, transpose_eq_cotrans (hinv τ hτ) (hdet τ hτ)]
  have hcore := hasDerivWithinAt_cotrans_apply hM (hdet t ht) (S.p j)
  have h2 : HasDerivWithinAt (S.zeta j)
      (-(transpose (S.Dbelow P N1 k j t) (cotrans (S.M j t) (S.p j)))) (S.Iwin j) t :=
    hcore.congr (fun τ hτ ↦ hzc τ hτ) (hzc t ht)
  rw [← hzc t ht] at h2
  exact h2

/-- The facts of Lemma S give Lemma 4.1 (i), the covector law `ζ' = -Dᵀ ζ` for every layer. -/
theorem covectorTransport_of_facts (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (hF : ReadoutFacts W P ε N1 k S) :
    CovectorTransport P N1 k S := by
  intro j hj t ht
  have hJ := (hF.loop.1 j hj).2.1
  exact zeta_hasDerivWithinAt P N1 k S ht (hJ t ht).1
    (fun τ hτ ↦ (ReadoutFacts.minv_inverse hF hj hτ).2) (fun τ hτ ↦ (hJ τ hτ).2.1)

end IdentitiesCotrans
end StageAux
end Skeleton
end AffineCore
