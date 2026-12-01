/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Design.Statement.Planar
public import AffineCore.Assembly.Statement.Fields
import AffineCore.Cascade.Proofs.Planar.BogovskiiKernel
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.Monotonicity.Lemmas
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Totals of the base and the layers

The assembled field `layerTotal Gb g = Gb + Σ_{m ≥ 1} g_m` of a base and a sequence of layers,
and the facts that pass through it. With the layers locally finite in time (`AsmLocFinite`), the
total agrees on each `[0, τ)` with the finite sum `layerBelow` of the base and the first `M` layers
(`asmTotal_eq_asmBelow`), so smoothness, parity, vanishing and substitution data pass to the total
(`asmTotal_substData`), and the substituted fields form a classical solution
(`asm_classical_of_substData`).

The residual forces telescope: the temperature and vorticity residuals of the total are those of the
base plus the forces each layer owns (`asmTotal_Rtheta`, `asmTotal_Romega`), and the velocity force,
built by the operator `Rc` from the vorticity residual, splits the same way (`asmTotal_substFu`).
The kernel lemmas give the integrability and linearity of `Rc` for continuous compactly supported
arguments.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace Laplacian
open scoped ContDiff

namespace AffineCore.Construction.Assembly.TotalsAux

open BoussinesqBlowup Planar
open AffineCore.Fields (layerTotal)

/-- The sum below the first layer is the base. -/
theorem asmBelow_one (Gb : ℝ → R2 → ℝ) (g : ℕ → ℝ → R2 → ℝ) : Fields.layerBelow Gb g 1 = Gb := by
  funext t x; simp [Fields.layerBelow]

/-- Each step of `layerBelow` adds one layer: below `m + 1` is below `m` plus `g_m`. -/
theorem asmBelow_succ (Gb : ℝ → R2 → ℝ) (g : ℕ → ℝ → R2 → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    Fields.layerBelow Gb g (m + 1) = fun t x ↦ Fields.layerBelow Gb g m t x + g m t x := by
  funext t x
  simp [Fields.layerBelow, Finset.sum_Ico_succ_top hm, add_assoc]

/-- Local finiteness on `[0, T)`: before each `τ < T` all layers from some index on vanish. -/
@[expose] def AsmLocFinite (T : ℝ) (g : ℕ → ℝ → R2 → ℝ) : Prop :=
  ∀ τ < T, ∃ M : ℕ, ∀ m, M ≤ m → ∀ t ∈ Ico 0 τ, ∀ x : R2, g m t x = 0

/-- If the layers from `M` on vanish at `(t, x)`, the layer sum is the finite sum over
`1 ≤ j < M`. -/
theorem asmSum_eq_sum {g : ℕ → ℝ → R2 → ℝ} {M : ℕ} {t : ℝ} {x : R2}
    (h : ∀ m, M ≤ m → g m t x = 0) :
    Fields.layerSum g t x = ∑ j ∈ Finset.Ico 1 M, g j t x := by
  unfold Fields.layerSum
  rw [tsum_eq_sum (s := Finset.Ico 1 M)]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    simp [hj.1]
  · intro j hj
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
    rcases hj with hj | hj
    · have : ¬ (1 ≤ j) := by omega
      simp [this]
    · simp [h j hj]

/-- For locally finite layers and `τ < T`, there is `M ≥ 1` with the total equal to `layerBelow M`
on `[0, τ) × R2`. -/
private theorem asmTotal_eq_asmBelow {T : ℝ} {g : ℕ → ℝ → R2 → ℝ} (hg : AsmLocFinite T g)
    (Gb : ℝ → R2 → ℝ) {τ : ℝ} (hτ : τ < T) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ t ∈ Ico 0 τ, ∀ x : R2,
      layerTotal Gb g t x = Fields.layerBelow Gb g M t x := by
  obtain ⟨M, hM⟩ := hg τ hτ
  refine ⟨M + 1, by omega, fun t ht x ↦ ?_⟩
  unfold layerTotal Fields.layerBelow
  rw [asmSum_eq_sum (M := M + 1)]
  intro m hm
  exact hM m (by omega) t ht x

/-- The partial sums `layerBelow` of smooth pieces are smooth. -/
theorem asmBelow_contDiffOn {S : Set (ℝ × R2)} {Gb : ℝ → R2 → ℝ} {g : ℕ → ℝ → R2 → ℝ}
    (hb : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Gb z.1 z.2) S)
    (hg : ∀ m, 1 ≤ m → ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g m z.1 z.2) S) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Fields.layerBelow Gb g n z.1 z.2) S := by
  unfold Fields.layerBelow
  apply hb.add
  apply ContDiffOn.sum
  intro m hm
  rw [Finset.mem_Ico] at hm
  exact hg m hm.1

/-- The total of a smooth base and smooth locally finite layers is smooth on `[0, T) × R2`. -/
theorem asmTotal_contDiffOn {T : ℝ} {Gb : ℝ → R2 → ℝ} {g : ℕ → ℝ → R2 → ℝ}
    (hfin : AsmLocFinite T g)
    (hb : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Gb z.1 z.2) (Ico 0 T ×ˢ univ))
    (hg : ∀ m, 1 ≤ m → ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g m z.1 z.2) (Ico 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ layerTotal Gb g z.1 z.2) (Ico 0 T ×ˢ univ) := by
  intro z hz
  obtain ⟨⟨hz0, hzT⟩, -⟩ := hz
  obtain ⟨τ, htτ, hτT⟩ := exists_between hzT
  obtain ⟨M, -, hM⟩ := asmTotal_eq_asmBelow hfin Gb hτT
  have hU : (Iio τ ×ˢ (univ : Set R2)) ∈ nhdsWithin z (Ico 0 T ×ˢ univ) := by
    apply mem_nhdsWithin_of_mem_nhds
    exact (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨htτ, mem_univ _⟩
  have heq : (fun z : ℝ × R2 ↦ layerTotal Gb g z.1 z.2) =ᶠ[nhdsWithin z (Ico 0 T ×ˢ univ)]
      (fun z : ℝ × R2 ↦ Fields.layerBelow Gb g M z.1 z.2) := by
    filter_upwards [hU, self_mem_nhdsWithin] with w hw hw'
    exact hM w.1 ⟨hw'.1.1, hw.1⟩ w.2
  have hzeq : layerTotal Gb g z.1 z.2 = Fields.layerBelow Gb g M z.1 z.2 := hM z.1 ⟨hz0, htτ⟩ z.2
  exact ((asmBelow_contDiffOn hb hg M) z ⟨⟨hz0, hzT⟩, mem_univ _⟩).congr_of_eventuallyEq heq hzeq

/-- The partial sums of odd pieces are odd. -/
theorem asmBelow_oddOn {S : Set ℝ} {Gb : ℝ → R2 → ℝ} {g : ℕ → ℝ → R2 → ℝ}
    (hb : OddOn S Gb) (hg : ∀ m, 1 ≤ m → OddOn S (g m)) (n : ℕ) :
      OddOn S (Fields.layerBelow Gb g n) := by
  intro t ht x
  simp only [Fields.layerBelow, hb t ht x, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_Ico] at hm
  exact hg m hm.1 t ht x

/-- The partial sums of even pieces are even. -/
theorem asmBelow_evenOn {S : Set ℝ} {Gb : ℝ → R2 → ℝ} {g : ℕ → ℝ → R2 → ℝ}
    (hb : EvenOn S Gb) (hg : ∀ m, 1 ≤ m → EvenOn S (g m)) (n : ℕ) :
      EvenOn S (Fields.layerBelow Gb g n) := by
  intro t ht x
  simp only [Fields.layerBelow, hb t ht x]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_Ico] at hm
  exact hg m hm.1 t ht x

/-- The total of odd locally finite pieces is odd. -/
theorem asmTotal_oddOn {T : ℝ} {Gb : ℝ → R2 → ℝ} {g : ℕ → ℝ → R2 → ℝ} (hfin : AsmLocFinite T g)
    (hb : OddOn (Ico 0 T) Gb) (hg : ∀ m, 1 ≤ m → OddOn (Ico 0 T) (g m)) :
    OddOn (Ico 0 T) (layerTotal Gb g) := by
  intro t ht x
  obtain ⟨τ, htτ, hτT⟩ := exists_between ht.2
  obtain ⟨M, -, hM⟩ := asmTotal_eq_asmBelow hfin Gb hτT
  rw [hM t ⟨ht.1, htτ⟩ x, hM t ⟨ht.1, htτ⟩ (-x)]
  exact asmBelow_oddOn hb hg M t ht x

/-- The total of even locally finite pieces is even. -/
theorem asmTotal_evenOn {T : ℝ} {Gb : ℝ → R2 → ℝ} {g : ℕ → ℝ → R2 → ℝ} (hfin : AsmLocFinite T g)
    (hb : EvenOn (Ico 0 T) Gb) (hg : ∀ m, 1 ≤ m → EvenOn (Ico 0 T) (g m)) :
    EvenOn (Ico 0 T) (layerTotal Gb g) := by
  intro t ht x
  obtain ⟨τ, htτ, hτT⟩ := exists_between ht.2
  obtain ⟨M, -, hM⟩ := asmTotal_eq_asmBelow hfin Gb hτT
  rw [hM t ⟨ht.1, htτ⟩ x, hM t ⟨ht.1, htτ⟩ (-x)]
  exact asmBelow_evenOn hb hg M t ht x

/-- The total vanishes where the base and every layer do. -/
private theorem asmTotal_eq_zero {Gb : ℝ → R2 → ℝ} {g : ℕ → ℝ → R2 → ℝ} {t : ℝ} {x : R2}
    (hb : Gb t x = 0) (hg : ∀ m, 1 ≤ m → g m t x = 0) : layerTotal Gb g t x = 0 := by
  unfold layerTotal Fields.layerSum
  rw [hb, zero_add]
  have : (fun j : ℕ ↦ if 1 ≤ j then g j t x else 0) = fun _ ↦ 0 := by grind
  rw [this, tsum_zero]

/-- Substitution data for the totals: smooth, odd temperatures and even stream functions, all
vanishing outside the ball of radius `R ≥ 1/2` and locally finite, give `SubstData` with radius
`R`. -/
theorem asmTotal_substData {T : ℝ} (hT : 0 < T) {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀)
    {Θb Ψb : ℝ → R2 → ℝ} {θ ψ : ℕ → ℝ → R2 → ℝ} {R : ℝ} (hR : (1 : ℝ) / 2 ≤ R)
    (hfinθ : AsmLocFinite T θ) (hfinψ : AsmLocFinite T ψ)
    (hbθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Θb z.1 z.2) (Ico 0 T ×ˢ univ))
    (hbψ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψb z.1 z.2) (Ico 0 T ×ˢ univ))
    (hθ : ∀ m, 1 ≤ m → ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ θ m z.1 z.2) (Ico 0 T ×ˢ univ))
    (hψ : ∀ m, 1 ≤ m → ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ψ m z.1 z.2) (Ico 0 T ×ˢ univ))
    (hbθo : OddOn (Ico 0 T) Θb) (hθo : ∀ m, 1 ≤ m → OddOn (Ico 0 T) (θ m))
    (hbψe : EvenOn (Ico 0 T) Ψb) (hψe : ∀ m, 1 ≤ m → EvenOn (Ico 0 T) (ψ m))
    (hbθs : ∀ t ∈ Ico 0 T, ∀ x : R2, R ≤ ‖x‖ → Θb t x = 0)
    (hbψs : ∀ t ∈ Ico 0 T, ∀ x : R2, R ≤ ‖x‖ → Ψb t x = 0)
    (hθs : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, ∀ x : R2, R ≤ ‖x‖ → θ m t x = 0)
    (hψs : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, ∀ x : R2, R ≤ ‖x‖ → ψ m t x = 0) :
    SubstData (Ico 0 T) φ₀ (layerTotal Θb θ) (layerTotal Ψb ψ) R := by
  refine ⟨Or.inr ⟨T, hT, rfl⟩, hφ, asmTotal_contDiffOn hfinθ hbθ hθ,
    asmTotal_contDiffOn hfinψ hbψ hψ, asmTotal_oddOn hfinθ hbθo hθo,
    asmTotal_evenOn hfinψ hbψe hψe, hR, fun t ht x hx ↦ ⟨?_, ?_⟩⟩
  · exact asmTotal_eq_zero (hbθs t ht x hx) (fun m hm ↦ hθs m hm t ht x hx)
  · exact asmTotal_eq_zero (hbψs t ht x hx) (fun m hm ↦ hψs m hm t ht x hx)

/-- Once the layers from `M0` on vanish on `[0, τ)`, the total equals `layerBelow M` there for every
`M ≥ M0`. -/
private theorem asmTotal_eq_asmBelow_from {g : ℕ → ℝ → R2 → ℝ} {M0 : ℕ} {τ : ℝ}
    (hM0 : ∀ m, M0 ≤ m → ∀ t ∈ Ico 0 τ, ∀ x : R2, g m t x = 0)
    (Gb : ℝ → R2 → ℝ) {M : ℕ} (hM : M0 ≤ M) :
    ∀ t ∈ Ico 0 τ, ∀ x : R2, layerTotal Gb g t x = Fields.layerBelow Gb g M t x := by
  intro t ht x
  unfold layerTotal Fields.layerBelow
  rw [asmSum_eq_sum (M := M)]
  intro m hm
  exact hM0 m (le_trans hM hm) t ht x

/-- The temperature residual of `layerBelow M` is the base residual plus the owned temperature
forces of layers `1..M-1`. -/
private theorem asmBelow_Rtheta (Θb Ψb : ℝ → R2 → ℝ) (θ ψ : ℕ → ℝ → R2 → ℝ) {M : ℕ} (hM : 1 ≤ M)
    (t : ℝ) (x : R2) :
    Rtheta (Fields.layerBelow Θb θ M) (Fields.layerBelow Ψb ψ M) t x =
      Rtheta Θb Ψb t x + ∑ m ∈ Finset.Ico 1 M,
        ownedTheta (Fields.layerBelow Θb θ m) (Fields.layerBelow Ψb ψ m) (θ m) (ψ m) t x := by
  induction M, hM using Nat.le_induction with
  | base => simp [asmBelow_one]
  | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn, ← add_assoc, ← ih, asmBelow_succ _ _ hn, asmBelow_succ _ _ hn]
      simp [ownedTheta]

/-- The vorticity residual of `layerBelow M` is the base residual plus the owned vorticity forces of
layers `1..M-1`. -/
private theorem asmBelow_Romega (Θb Ψb : ℝ → R2 → ℝ) (θ ψ : ℕ → ℝ → R2 → ℝ) {M : ℕ} (hM : 1 ≤ M)
    (t : ℝ) (x : R2) :
    Romega (Fields.layerBelow Θb θ M) (Fields.layerBelow Ψb ψ M) t x =
      Romega Θb Ψb t x + ∑ m ∈ Finset.Ico 1 M,
        ownedOmega (Fields.layerBelow Θb θ m) (Fields.layerBelow Ψb ψ m) (θ m) (ψ m) t x := by
  induction M, hM using Nat.le_induction with
  | base => simp [asmBelow_one]
  | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn, ← add_assoc, ← ih, asmBelow_succ _ _ hn, asmBelow_succ _ _ hn]
      simp [ownedOmega]

/-- Time derivatives agree for fields that agree on `[0, τ) × R2`. -/
private theorem asm_pdt_congr_slab {f g : ℝ → R2 → ℝ} {τ t : ℝ} (ht : t ∈ Ico 0 τ)
    (h : ∀ s ∈ Ico 0 τ, ∀ y : R2, f s y = g s y) (x : R2) :
    pdt f t x = pdt g t x := by
  unfold pdt
  have hmem : Ico (0 : ℝ) τ ∈ nhdsWithin t (Ici 0) := by
    rw [mem_nhdsWithin]
    refine ⟨Iio τ, isOpen_Iio, ht.2, ?_⟩
    rintro s ⟨hs1, hs2⟩
    exact ⟨hs2, hs1⟩
  apply Filter.EventuallyEq.derivWithin_eq
  · filter_upwards [hmem] with s hs
    exact h s hs x
  · exact h t ht x

/-- Temperature residuals agree for fields that agree on `[0, τ) × R2`. -/
private theorem asm_Rtheta_congr_slab {Θ Θ' Ψ Ψ' : ℝ → R2 → ℝ} {τ t : ℝ} (ht : t ∈ Ico 0 τ)
    (hΘ : ∀ s ∈ Ico 0 τ, ∀ y : R2, Θ s y = Θ' s y)
    (hΨ : ∀ s ∈ Ico 0 τ, ∀ y : R2, Ψ s y = Ψ' s y) (x : R2) :
    Rtheta Θ Ψ t x = Rtheta Θ' Ψ' t x := by
  unfold Rtheta
  have h1 : Θ t = Θ' t := funext (hΘ t ht)
  have h2 : Ψ t = Ψ' t := funext (hΨ t ht)
  rw [asm_pdt_congr_slab ht hΘ, h1, h2]

/-- Vorticity residuals agree for fields that agree on `[0, τ) × R2`. -/
theorem asm_Romega_congr_slab {Θ Θ' Ψ Ψ' : ℝ → R2 → ℝ} {τ t : ℝ} (ht : t ∈ Ico 0 τ)
    (hΘ : ∀ s ∈ Ico 0 τ, ∀ y : R2, Θ s y = Θ' s y)
    (hΨ : ∀ s ∈ Ico 0 τ, ∀ y : R2, Ψ s y = Ψ' s y) (x : R2) :
    Romega Θ Ψ t x = Romega Θ' Ψ' t x := by
  unfold Romega
  have h1 : Θ t = Θ' t := funext (hΘ t ht)
  have h2 : Ψ t = Ψ' t := funext (hΨ t ht)
  have h3 : ∀ s ∈ Ico 0 τ, ∀ y : R2,
      (fun σ z ↦ Δ (Ψ σ) z) s y = (fun σ z ↦ Δ (Ψ' σ) z) s y := by
    intro s hs y
    have : Ψ s = Ψ' s := funext (hΨ s hs)
    simp [this]
  rw [asm_pdt_congr_slab ht h3, h1, h2]

/-- A layer that vanishes on `[0, τ)` owns no temperature force there. -/
theorem asm_ownedTheta_eq_zero_slab {Θ Ψ θ ψ : ℝ → R2 → ℝ} {τ t : ℝ} (ht : t ∈ Ico 0 τ)
    (hθ : ∀ s ∈ Ico 0 τ, ∀ y : R2, θ s y = 0) (hψ : ∀ s ∈ Ico 0 τ, ∀ y : R2, ψ s y = 0)
    (x : R2) : ownedTheta Θ Ψ θ ψ t x = 0 := by
  unfold ownedTheta
  rw [asm_Rtheta_congr_slab (Θ' := Θ) (Ψ' := Ψ) ht, sub_self]
  · intro s hs y; simp [hθ s hs y]
  · intro s hs y; simp [hψ s hs y]

/-- A layer that vanishes on `[0, τ)` owns no vorticity force there. -/
theorem asm_ownedOmega_eq_zero_slab {Θ Ψ θ ψ : ℝ → R2 → ℝ} {τ t : ℝ} (ht : t ∈ Ico 0 τ)
    (hθ : ∀ s ∈ Ico 0 τ, ∀ y : R2, θ s y = 0) (hψ : ∀ s ∈ Ico 0 τ, ∀ y : R2, ψ s y = 0)
    (x : R2) : ownedOmega Θ Ψ θ ψ t x = 0 := by
  unfold ownedOmega
  rw [asm_Romega_congr_slab (Θ' := Θ) (Ψ' := Ψ) ht, sub_self]
  · intro s hs y; simp [hθ s hs y]
  · intro s hs y; simp [hψ s hs y]

/-- Telescoping of the temperature residual of the total: the base residual plus the layer sum of
the owned temperature forces. -/
theorem asmTotal_Rtheta {T : ℝ} {Θb Ψb : ℝ → R2 → ℝ} {θ ψ : ℕ → ℝ → R2 → ℝ}
    (hfinθ : AsmLocFinite T θ) (hfinψ : AsmLocFinite T ψ) {t : ℝ} (ht : t ∈ Ico 0 T) (x : R2) :
    Rtheta (layerTotal Θb θ) (layerTotal Ψb ψ) t x =
      Rtheta Θb Ψb t x +
        Fields.layerSum (fun m ↦ ownedTheta (Fields.layerBelow Θb θ m)
          (Fields.layerBelow Ψb ψ m) (θ m) (ψ m)) t x := by
  obtain ⟨τ, htτ, hτT⟩ := exists_between ht.2
  obtain ⟨Mθ, hMθ⟩ := hfinθ τ hτT
  obtain ⟨Mψ, hMψ⟩ := hfinψ τ hτT
  set M : ℕ := max Mθ Mψ + 1
  have hθM : ∀ m, M ≤ m → ∀ s ∈ Ico 0 τ, ∀ y : R2, θ m s y = 0 :=
    fun m hm ↦ hMθ m (by omega)
  have hψM : ∀ m, M ≤ m → ∀ s ∈ Ico 0 τ, ∀ y : R2, ψ m s y = 0 :=
    fun m hm ↦ hMψ m (by omega)
  have htτ' : t ∈ Ico 0 τ := ⟨ht.1, htτ⟩
  rw [asm_Rtheta_congr_slab htτ' (asmTotal_eq_asmBelow_from hθM Θb le_rfl)
    (asmTotal_eq_asmBelow_from hψM Ψb le_rfl) x, asmBelow_Rtheta _ _ _ _ (by omega)]
  congr 1
  rw [asmSum_eq_sum (M := M)]
  intro m hm
  exact asm_ownedTheta_eq_zero_slab htτ' (hθM m hm) (hψM m hm) x

/-- Telescoping of the vorticity residual of the total: the base residual plus the layer sum of the
owned vorticity forces. -/
theorem asmTotal_Romega {T : ℝ} {Θb Ψb : ℝ → R2 → ℝ} {θ ψ : ℕ → ℝ → R2 → ℝ}
    (hfinθ : AsmLocFinite T θ) (hfinψ : AsmLocFinite T ψ) {t : ℝ} (ht : t ∈ Ico 0 T) (x : R2) :
    Romega (layerTotal Θb θ) (layerTotal Ψb ψ) t x =
      Romega Θb Ψb t x +
        Fields.layerSum (fun m ↦ ownedOmega (Fields.layerBelow Θb θ m)
          (Fields.layerBelow Ψb ψ m) (θ m) (ψ m)) t x := by
  obtain ⟨τ, htτ, hτT⟩ := exists_between ht.2
  obtain ⟨Mθ, hMθ⟩ := hfinθ τ hτT
  obtain ⟨Mψ, hMψ⟩ := hfinψ τ hτT
  set M : ℕ := max Mθ Mψ + 1
  have hθM : ∀ m, M ≤ m → ∀ s ∈ Ico 0 τ, ∀ y : R2, θ m s y = 0 :=
    fun m hm ↦ hMθ m (by omega)
  have hψM : ∀ m, M ≤ m → ∀ s ∈ Ico 0 τ, ∀ y : R2, ψ m s y = 0 :=
    fun m hm ↦ hMψ m (by omega)
  have htτ' : t ∈ Ico 0 τ := ⟨ht.1, htτ⟩
  rw [asm_Romega_congr_slab htτ' (asmTotal_eq_asmBelow_from hθM Θb le_rfl)
    (asmTotal_eq_asmBelow_from hψM Ψb le_rfl) x, asmBelow_Romega _ _ _ _ (by omega)]
  congr 1
  rw [asmSum_eq_sum (M := M)]
  intro m hm
  exact asm_ownedOmega_eq_zero_slab htτ' (hθM m hm) (hψM m hm) x

/-- The owned temperature forces are locally finite. -/
theorem asmLocFinite_ownedTheta {T : ℝ} {Θb Ψb : ℝ → R2 → ℝ} {θ ψ : ℕ → ℝ → R2 → ℝ}
    (hfinθ : AsmLocFinite T θ) (hfinψ : AsmLocFinite T ψ) :
    AsmLocFinite T (fun m ↦ ownedTheta (Fields.layerBelow Θb θ m)
      (Fields.layerBelow Ψb ψ m) (θ m) (ψ m)) := by
  intro τ hτ
  obtain ⟨Mθ, hMθ⟩ := hfinθ τ hτ
  obtain ⟨Mψ, hMψ⟩ := hfinψ τ hτ
  refine ⟨max Mθ Mψ, fun m hm t ht x ↦ ?_⟩
  exact asm_ownedTheta_eq_zero_slab ht (hMθ m (by omega)) (hMψ m (by omega)) x

/-- The owned vorticity forces are locally finite. -/
theorem asmLocFinite_ownedOmega {T : ℝ} {Θb Ψb : ℝ → R2 → ℝ} {θ ψ : ℕ → ℝ → R2 → ℝ}
    (hfinθ : AsmLocFinite T θ) (hfinψ : AsmLocFinite T ψ) :
    AsmLocFinite T (fun m ↦ ownedOmega (Fields.layerBelow Θb θ m)
      (Fields.layerBelow Ψb ψ m) (θ m) (ψ m)) := by
  intro τ hτ
  obtain ⟨Mθ, hMθ⟩ := hfinθ τ hτ
  obtain ⟨Mψ, hMψ⟩ := hfinψ τ hτ
  refine ⟨max Mθ Mψ, fun m hm t ht x ↦ ?_⟩
  exact asm_ownedOmega_eq_zero_slab ht (hMθ m (by omega)) (hMψ m (by omega)) x

/-- The scalar kernel `kerScalar φ_0 x` is strongly measurable for continuous `φ_0`. -/
private theorem asm_kerScalar_stronglyMeasurable {φ₀ : R2 → ℝ} (hφ : Continuous φ₀) (x : R2) :
    StronglyMeasurable (fun z : R2 ↦ kerScalar φ₀ x z) := by
  unfold kerScalar
  apply StronglyMeasurable.integral_prod_right
  apply Continuous.stronglyMeasurable
  fun_prop

/-- The vector kernel `kerK φ_0 x` is almost everywhere strongly measurable. -/
private theorem asm_kerK_aestronglyMeasurable {φ₀ : R2 → ℝ} (hφ : Continuous φ₀) (x : R2) :
    AEStronglyMeasurable (fun z : R2 ↦ kerK φ₀ x z) volume := by
  unfold kerK
  exact ((asm_kerScalar_stronglyMeasurable hφ x).smul stronglyMeasurable_id).aestronglyMeasurable

/-- Kernel bound from Lemma 3.1(a): `‖kerK φ_0 x z‖ ≤ C (1 + (‖x‖ + 1/2) / ‖z‖)` for `z ≠ 0`. -/
private theorem asm_norm_kerK_le {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀) {C : ℝ}
    (hC : ∀ y, |φ₀ y| ≤ C) (x z : R2) (hz : z ≠ 0) :
    ‖kerK φ₀ x z‖ ≤ C * (1 + (‖x‖ + 1 / 2) / ‖z‖) := by
  have h := ((BogovskiiKernelStatement.proof φ₀ hφ z hz).2 [] x).2 C
    (by simpa [iteratedPartialDeriv_word_pd] using hC)
  simpa [kerK, norm_smul, iteratedPartialDeriv_word_pd] using h

/-- For continuous `E` supported in a ball, `z ↦ E (x - z) kerK φ_0 x z` is integrable. -/
theorem asm_integrable_bog {φ₀ : R2 → ℝ}
    (hφ : IsUnitBump φ₀) {E : R2 → ℝ}
    (hE : Continuous E) {R : ℝ} (hEs : ∀ y : R2, R < ‖y‖ → E y = 0) (x : R2) :
    Integrable (fun z : R2 ↦ E (x - z) • kerK φ₀ x z) := by
  -- Enlarge the radius to a positive one.
  obtain ⟨R, hR, hEs⟩ : ∃ R' : ℝ, 0 < R' ∧ ∀ y : R2, R' < ‖y‖ → E y = 0 :=
    ⟨max R 1, lt_max_of_lt_right one_pos, fun y hy ↦ hEs y ((le_max_left R 1).trans_lt hy)⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ y, |φ₀ y| ≤ C := by
    have hcs : HasCompactSupport φ₀ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) (1 / 2))
        (subset_trans (subset_trans subset_closure hφ.2.2.1) Metric.ball_subset_closedBall)
    obtain ⟨C, hC⟩ := (hφ.1.continuous.norm).bddAbove_range_of_hasCompactSupport hcs.norm
    exact ⟨C, fun y ↦ by simpa [Real.norm_eq_abs] using hC (Set.mem_range_self y)⟩
  obtain ⟨A, hA⟩ : ∃ A, ∀ y, |E y| ≤ A := by
    have hcs : HasCompactSupport E := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) R)
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra h
      exact hy (hEs y (lt_of_not_ge h))
    obtain ⟨A, hA⟩ := (hE.norm).bddAbove_range_of_hasCompactSupport hcs.norm
    exact ⟨A, fun y ↦ by simpa [Real.norm_eq_abs] using hA (Set.mem_range_self y)⟩
  set ρ : ℝ := ‖x‖ + R + 1
  have hvan : ∀ z : R2, z ∉ Metric.ball (0 : R2) ρ → E (x - z) • kerK φ₀ x z = 0 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
    have : R < ‖x - z‖ := by
      have := norm_sub_norm_le z x
      rw [norm_sub_rev] at this
      linarith
    simp [hEs _ this]
  have hmeas : AEStronglyMeasurable (fun z : R2 ↦ E (x - z) • kerK φ₀ x z) volume :=
    ((hE.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).smul
      (asm_kerK_aestronglyMeasurable hφ.1.continuous x)
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : R2) ρ), integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hd : 1 ≤ Module.finrank ℝ R2 := by simp
    have hα : (1 : ℝ) < Module.finrank ℝ R2 := by simp
    have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA 0)
    have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
    apply integrableOn_ball_of_norm_le_rpow hd hα (C := A * (C * (ρ + (‖x‖ + 1 / 2)))) _ hmeas
    apply ae_restrict_of_ae
    have hne : ({0} : Set R2)ᶜ ∈ ae (volume : Measure R2) :=
      compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [hne] with z hz
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    by_cases hzb : z ∈ Metric.ball (0 : R2) ρ
    · rw [Metric.mem_ball, dist_zero_right] at hzb
      rw [norm_smul, Real.norm_eq_abs, Real.rpow_neg_one]
      have hK := asm_norm_kerK_le hφ hC x z hz
      have hfrac : 1 + (‖x‖ + 1 / 2) / ‖z‖ ≤ (ρ + (‖x‖ + 1 / 2)) * ‖z‖⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hzpos, add_mul, one_mul, div_mul_cancel₀ _ hzpos.ne']
        linarith
      calc |E (x - z)| * ‖kerK φ₀ x z‖
          ≤ A * (C * (1 + (‖x‖ + 1 / 2) / ‖z‖)) :=
            mul_le_mul (hA _) hK (norm_nonneg _) hA0
        _ ≤ A * (C * ((ρ + (‖x‖ + 1 / 2)) * ‖z‖⁻¹)) := by gcongr
        _ = A * (C * (ρ + (‖x‖ + 1 / 2))) * ‖z‖⁻¹ := by ring
    · rw [hvan z hzb, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hzpos.le _)
  · exact integrableOn_zero.congr_fun (fun z hz ↦ (hvan z hz).symm)
      Metric.isOpen_ball.measurableSet.compl

/-- The Bogovskii-type operator `bogB` is additive on continuous compactly supported arguments. -/
theorem asm_bogB_add {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀)
    {E₁ E₂ : R2 → ℝ}
    (h₁ : Continuous E₁) (h₂ : Continuous E₂) {R : ℝ}
    (hs₁ : ∀ y : R2, R < ‖y‖ → E₁ y = 0) (hs₂ : ∀ y : R2, R < ‖y‖ → E₂ y = 0) (x : R2) :
    bogB φ₀ (fun y ↦ E₁ y + E₂ y) x = bogB φ₀ E₁ x + bogB φ₀ E₂ x := by
  unfold bogB
  rw [← integral_add (asm_integrable_bog hφ h₁ hs₁ x)
      (asm_integrable_bog hφ h₂ hs₂ x)]
  congr 1
  funext z
  rw [add_smul]

/-- The velocity force operator `Rc` is additive on continuous compactly supported arguments. -/
theorem asm_Rc_add {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀)
    {E₁ E₂ : R2 → ℝ}
    (h₁ : Continuous E₁) (h₂ : Continuous E₂) {R : ℝ}
    (hs₁ : ∀ y : R2, R < ‖y‖ → E₁ y = 0) (hs₂ : ∀ y : R2, R < ‖y‖ → E₂ y = 0) (x : R2) :
    Rc φ₀ (fun y ↦ E₁ y + E₂ y) x = Rc φ₀ E₁ x + Rc φ₀ E₂ x := by
  unfold Rc
  rw [asm_bogB_add hφ h₁ h₂ hs₁ hs₂ x]
  simp only [Mat2.perp, PiLp.add_apply, neg_add, add_smul]
  abel

/-- `Rc` commutes with finite sums of continuous compactly supported arguments. -/
theorem asm_Rc_sum {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀)
    {ι : Type*} (s : Finset ι)
    {E : ι → R2 → ℝ} (hE : ∀ i ∈ s, Continuous (E i)) {R : ℝ}
    (hs : ∀ i ∈ s, ∀ y : R2, R < ‖y‖ → E i y = 0) (x : R2) :
    Rc φ₀ (fun y ↦ ∑ i ∈ s, E i y) x = ∑ i ∈ s, Rc φ₀ (E i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      unfold Rc bogB
      simp [Mat2.perp]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hE' : ∀ i ∈ s, Continuous (E i) := fun i hi ↦ hE i (Finset.mem_insert_of_mem hi)
      have hs' : ∀ i ∈ s, ∀ y : R2, R < ‖y‖ → E i y = 0 :=
        fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
      rw [← ih hE' hs']
      simp only [Finset.sum_insert ha]
      apply asm_Rc_add hφ (hE a (Finset.mem_insert_self a s))
        (continuous_finsetSum s fun i hi ↦ hE' i hi) (hs a (Finset.mem_insert_self a s))
      intro y hy
      exact Finset.sum_eq_zero fun i hi ↦ hs' i hi y hy

/-- Time sections of a field smooth on `[0, T) × R2` are continuous. -/
theorem asm_continuous_section {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {Θ : ℝ → R2 → F}
    (h : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Θ z.1 z.2) (Ico 0 T ×ˢ univ)) {t : ℝ}
    (ht : t ∈ Ico 0 T) : Continuous (Θ t) := by
  have hc : ContinuousOn (fun z : ℝ × R2 ↦ Θ z.1 z.2) (Ico 0 T ×ˢ univ) := h.continuousOn
  have : Continuous (fun x : R2 ↦ (fun z : ℝ × R2 ↦ Θ z.1 z.2) (t, x)) := by
    apply hc.comp_continuous (by fun_prop)
    intro x
    exact ⟨ht, mem_univ _⟩
  simpa using this

/-- A continuous function vanishing outside a ball is in `L²`. -/
private theorem asm_memLp_two_of_vanish {g : R2 → ℝ} (hg : Continuous g) {R : ℝ}
    (hs : ∀ x : R2, R ≤ ‖x‖ → g x = 0) : MemLp g 2 (volume : Measure R2) := by
  apply hg.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) R)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hx (hs x (le_of_lt (lt_of_not_ge h)))

/-- A continuous vector field vanishing outside a ball is in `L²`. -/
private theorem asm_memLp_two_of_vanish_vec {g : R2 → R2} (hg : Continuous g) {R : ℝ}
    (hs : ∀ x : R2, R ≤ ‖x‖ → g x = 0) : MemLp g 2 (volume : Measure R2) := by
  apply hg.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) R)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hx (hs x (le_of_lt (lt_of_not_ge h)))

/-- Substitution data give a classical Boussinesq solution with buoyancy constant `1`, from
Proposition 3.3 (a), (c) and (d). -/
theorem asm_classical_of_substData (h33a : SubstVelocityStatement) (h33c : SubstPressureStatement)
    (h33d : SubstSolvesStatement)
    {T : ℝ} {φ₀ : R2 → ℝ} {Θ Ψ : ℝ → R2 → ℝ} {R : ℝ}
    (hD : SubstData (Ico 0 T) φ₀ Θ Ψ R) :
    ClassicalBoussinesq 1 T Θ (substP φ₀ Θ Ψ) (substU Ψ) (substFu φ₀ Θ Ψ) (Rtheta Θ Ψ) := by
  obtain ⟨hu_smooth, -, _, hu_supp, -, -⟩ := h33a _ _ _ _ _ hD
  obtain ⟨-, -, -, -, hp_smooth, -⟩ := h33c _ _ _ _ _ hD
  have hd := h33d _ _ _ _ _ hD
  obtain ⟨-, -, hΘ_smooth, -, -, -, -, hsupp⟩ := hD
  refine ⟨hΘ_smooth, ?_, hp_smooth, fun t ht x ↦ (hd t ht x).2.2.1, fun t ht ↦ ⟨?_, ?_⟩,
    fun t ht x ↦ (hd t ht x).1, fun t ht x i ↦ ?_⟩
  · rw [contDiffOn_euclidean]
    exact hu_smooth
  · have hcu : Continuous (substU Ψ t) :=
      asm_continuous_section (Θ := substU Ψ) (contDiffOn_euclidean.mpr hu_smooth) ht
    exact asm_memLp_two_of_vanish_vec hcu (fun x hx ↦ hu_supp t ht x hx)
  · exact asm_memLp_two_of_vanish (asm_continuous_section hΘ_smooth ht)
        (fun x hx ↦ (hsupp t ht x hx).1)
  · rw [one_mul]
    exact (hd t ht x).2.1 i

/-- `Rc` of a total of continuous compactly supported pieces is the sum of `Rc` of the pieces. -/
theorem asm_Rc_asmTotal {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀) {T : ℝ}
    {Eb : ℝ → R2 → ℝ} {EL : ℕ → ℝ → R2 → ℝ} (hfin : AsmLocFinite T EL) {R : ℝ}
    (hb : ∀ t ∈ Ico 0 T, Continuous (Eb t))
    (hbs : ∀ t ∈ Ico 0 T, ∀ y : R2, R < ‖y‖ → Eb t y = 0)
    (hL : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, Continuous (EL m t))
    (hLs : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, ∀ y : R2, R < ‖y‖ → EL m t y = 0)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : R2) (i : Fin 2) :
    (Rc φ₀ (layerTotal Eb EL t) x) i =
      (Rc φ₀ (Eb t) x) i + Fields.layerSum (fun m s y ↦ (Rc φ₀ (EL m s) y) i) t x := by
  obtain ⟨τ, htτ, hτT⟩ := exists_between ht.2
  obtain ⟨M, hM⟩ := hfin τ hτT
  have htτ' : t ∈ Ico 0 τ := ⟨ht.1, htτ⟩
  have hfun : layerTotal Eb EL t = fun y ↦ Eb t y + ∑ m ∈ Finset.Ico 1 M, EL m t y := by
    funext y
    exact asmTotal_eq_asmBelow_from hM Eb le_rfl t htτ' y
  rw [hfun, asm_Rc_add hφ (hb t ht) (continuous_finsetSum _ fun m hm ↦
      hL m (Finset.mem_Ico.mp hm).1 t ht) (hbs t ht)
      (fun y hy ↦ Finset.sum_eq_zero fun m hm ↦ hLs m (Finset.mem_Ico.mp hm).1 t ht y hy) x,
    asm_Rc_sum hφ (Finset.Ico 1 M) (fun m hm ↦ hL m (Finset.mem_Ico.mp hm).1 t ht)
      (fun m hm ↦ hLs m (Finset.mem_Ico.mp hm).1 t ht) x]
  rw [PiLp.add_apply]
  congr 1
  rw [asmSum_eq_sum (M := M)]
  · simp [Finset.sum_apply]
  · intro m hm
    have : EL m t = fun _ ↦ (0 : ℝ) := funext fun y ↦ hM m hm t htτ' y
    rw [this, Planar.Rc_zero]
    rfl

/-- Telescoping of the velocity force of the total: `Rc` of the base vorticity residual plus the
layer sum of `Rc` of the owned vorticity forces. -/
theorem asmTotal_substFu {φ₀ : R2 → ℝ}
    (hφ : IsUnitBump φ₀) {T : ℝ}
    {Θb Ψb : ℝ → R2 → ℝ} {θ ψ : ℕ → ℝ → R2 → ℝ}
    (hfinθ : AsmLocFinite T θ) (hfinψ : AsmLocFinite T ψ) {R : ℝ}
    (hb : ∀ t ∈ Ico 0 T, Continuous (Romega Θb Ψb t))
    (hbs : ∀ t ∈ Ico 0 T, ∀ y : R2, R < ‖y‖ → Romega Θb Ψb t y = 0)
    (hL : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T,
      Continuous (ownedOmega (Fields.layerBelow Θb θ m) (Fields.layerBelow Ψb ψ m) (θ m) (ψ m) t))
    (hLs : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T, ∀ y : R2, R < ‖y‖ →
      ownedOmega (Fields.layerBelow Θb θ m) (Fields.layerBelow Ψb ψ m) (θ m) (ψ m) t y = 0)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : R2) (i : Fin 2) :
    (substFu φ₀ (layerTotal Θb θ) (layerTotal Ψb ψ) t x) i =
      (Rc φ₀ (Romega Θb Ψb t) x) i +
        Fields.layerSum (fun m s y ↦
          (Rc φ₀ (ownedOmega (Fields.layerBelow Θb θ m) (Fields.layerBelow Ψb ψ m) (θ m) (ψ m) s) y)
            i) t x := by
  unfold substFu
  have hfun : Romega (layerTotal Θb θ) (layerTotal Ψb ψ) t =
      layerTotal (Romega Θb Ψb)
        (fun m ↦ ownedOmega (Fields.layerBelow Θb θ m)
          (Fields.layerBelow Ψb ψ m) (θ m) (ψ m)) t := by
    funext y
    exact asmTotal_Romega hfinθ hfinψ ht y
  rw [hfun]
  exact asm_Rc_asmTotal hφ (asmLocFinite_ownedOmega hfinθ hfinψ) hb hbs hL hLs ht x i

/-- A function supported in the open ball of radius `R₁ ≤ R` vanishes at `‖x‖ ≥ R`. -/
theorem asm_vanish_of_tsupport_ball {g : R2 → ℝ} {R₁ R : ℝ}
    (h : tsupport g ⊆ Metric.ball (0 : R2) R₁) (hR : R₁ ≤ R) (x : R2) (hx : R ≤ ‖x‖) : g x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have := h hmem
  rw [Metric.mem_ball, dist_zero_right] at this
  linarith

/-- A function supported in the closed ball of radius `R₁ < R` vanishes at `‖x‖ ≥ R`. -/
theorem asm_vanish_of_tsupport_closedBall {g : R2 → ℝ} {R₁ R : ℝ}
    (h : tsupport g ⊆ Metric.closedBall (0 : R2) R₁) (hR : R₁ < R) (x : R2) (hx : R ≤ ‖x‖) :
    g x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have := h hmem
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

/-- For an admissible design, `R_0 + 1 ≤ R_H`. -/
theorem asm_R0_add_one_le_RH {P : DesignParams} (hP : P.Admissible) : P.R0 + 1 ≤ P.RH := by
  by_contra h
  rw [not_le] at h
  have hR0 : 2 < P.R0 := hP.two_lt_R0
  set r : ℝ := max P.RH 1
  have hr1 : 1 ≤ r := le_max_right _ _
  have hrR : P.RH ≤ r := le_max_left _ _
  have hrlt : r < P.R0 + 1 := max_lt h (by linarith)
  set x : R2 := r • e 0 with hx
  have hnx : ‖x‖ = r := by
    rw [hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    simp [e]
  have hH : P.H x = ‖x‖ ^ 2 / 2 := hP.H_core x (by rw [hnx]; exact hrlt)
  have hHne : P.H x ≠ 0 := by nlinarith
  have hxs : x ∈ tsupport P.H := subset_tsupport _ hHne
  have := hP.H_support hxs
  rw [Metric.mem_ball, dist_zero_right, hnx] at this
  linarith

end AffineCore.Construction.Assembly.TotalsAux
