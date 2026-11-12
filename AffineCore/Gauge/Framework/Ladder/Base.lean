/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Ladders

The bookkeeping for derivative bounds with several rates. A ladder is a list of entries
`(amp, rate)` and its `k`-th value is `L k = Σ amp · rate^k`, so a bound `|f^(k)| ≤ C_k L k` allows
a function to oscillate at several rates at once, each with its own amplitude. Constant sequences
`CSeq` (values at least one) carry the constants `C_k`. `LadderMem C n a b f S Lam` says that `f` is
smooth on `[a, b]`, bounded by `S`, and has `‖f^(k)‖ ≤ C_k L k` for `1 ≤ k ≤ n`.

The ladder operations are scaling, single entries, `ofFn` (the entries `(a_j, X_j)` for `j ≤ l`,
whose ladder value is the ladder sum `Σ a_j X_j^k` of `AffineCore.Gauge.Statement.Ladders`), raising
the rates to a floor, the integration ladder `intFloor`, and sums. The product estimate `L_mul_L_le`
(`L_i L'_m ≤ amp' L_{i+m} + amp L'_{i+m}`) is what makes ladders closed under the Leibniz rule.
-/

public section

open Set
open scoped ContDiff

noncomputable section

namespace AffineCore

/-- A sequence of constants, each at least one. -/
structure CSeq where

  /-- The values. -/
  val : ℕ → ℝ
  /-- Every value is at least one. -/
  one_le : ∀ k, 1 ≤ val k

namespace CSeq

/-- A constant sequence is used as a function `ℕ → ℝ`. -/
instance : CoeFun CSeq (fun _ ↦ ℕ → ℝ) := ⟨CSeq.val⟩

/-- The values of a constant sequence are nonnegative. -/
theorem nonneg (C : CSeq) (k : ℕ) : 0 ≤ C k := zero_le_one.trans (C.one_le k)

/-- Constant sequences with the same values are equal. -/
@[ext] theorem ext {C C' : CSeq} (h : ∀ k, C k = C' k) : C = C' := by
  cases C; cases C'; congr; funext k; exact h k

/-- Two constant sequences are equal if and only if all their values agree. -/
add_decl_doc AffineCore.CSeq.ext_iff

/-- The constant sequence `1`. -/
def one : CSeq := ⟨fun _ ↦ 1, fun _ ↦ le_rfl⟩

/-- The constant sequence `1` has value `1`. -/
@[simp] theorem one_apply (k : ℕ) : one k = 1 := by rfl

/-- The pointwise maximum of two constant sequences. -/
@[expose] def max (C C' : CSeq) : CSeq :=
  ⟨fun k ↦ Max.max (C k) (C' k), fun k ↦ (C.one_le k).trans (le_max_left _ _)⟩

/-- Values of the maximum. -/
@[simp] theorem max_apply (C C' : CSeq) (k : ℕ) : C.max C' k = Max.max (C k) (C' k) := by rfl

/-- The shifted sequence `k ↦ C (k - 1)`. -/
def shift (C : CSeq) : CSeq := ⟨fun k ↦ C (k - 1), fun _ ↦ C.one_le _⟩

/-- Values of the shift. -/
@[simp] theorem shift_apply (C : CSeq) (k : ℕ) : C.shift k = C (k - 1) := by rfl

/-- Scaling by `max 1 κ_k`. -/
@[expose] def scale (kap : ℕ → ℝ) (C : CSeq) : CSeq :=
  ⟨fun k ↦ Max.max 1 (kap k) * C k, fun k ↦ by
    have h1 : (1 : ℝ) ≤ Max.max 1 (kap k) := le_max_left _ _
    have h2 := C.one_le k
    nlinarith⟩

/-- Values of the scaled sequence. -/
@[simp] theorem scale_apply (kap : ℕ → ℝ) (C : CSeq) (k : ℕ) :
    C.scale kap k = Max.max 1 (kap k) * C k := by rfl

/-- The constant sequence `max 1 M_k` from arbitrary bounds. -/
@[expose] def ofBounds (M : ℕ → ℝ) : CSeq := ⟨fun k ↦ Max.max 1 (M k), fun _ ↦ le_max_left _ _⟩

/-- Values of `ofBounds`. -/
@[simp] theorem ofBounds_apply (M : ℕ → ℝ) (k : ℕ) : ofBounds M k = Max.max 1 (M k) := by rfl

end CSeq

/-- An entry of a ladder: an amplitude and a rate. -/
structure Entry where

  /-- The amplitude. -/
  amp : ℝ

  /-- The rate. -/
  rate : ℝ

/-- A ladder: a finite list of entries. -/
abbrev Ladder := List Entry

namespace Ladder

/-- The `k`-th ladder value `Σ amp · rate^k`. -/
@[expose] def L (Lam : Ladder) (k : ℕ) : ℝ := (Lam.map fun e ↦ e.amp * e.rate ^ k).sum

/-- The total amplitude, the ladder value at `k = 0`. -/
@[expose] def ampSum (Lam : Ladder) : ℝ := Lam.L 0

/-- Well formed: nonnegative amplitudes and positive rates. -/
@[expose] def WellFormed (Lam : Ladder) : Prop := ∀ e ∈ Lam, 0 ≤ e.amp ∧ 0 < e.rate

/-- Scaling all amplitudes by `c`. -/
def scale (c : ℝ) (Lam : Ladder) : Ladder := Lam.map fun e ↦ ⟨c * e.amp, e.rate⟩

/-- The one-entry ladder `(a, g)`. -/
@[expose] def single (a g : ℝ) : Ladder := [⟨a, g⟩]

/-- The ladder with entries `(a_j, X_j)` for `j ≤ l`. -/
@[expose] def ofFn (X : ℕ → ℝ) (a : ℕ → ℝ) : ℕ → Ladder
  | 0 => [⟨a 0, X 0⟩]
  | l + 1 => ofFn X a l ++ [⟨a (l + 1), X (l + 1)⟩]

/-- Raising every rate to at least `R`. -/
def raiseFloor (R : ℝ) (Lam : Ladder) : Ladder := Lam.map fun e ↦ ⟨e.amp, Max.max e.rate R⟩

/-- The integration ladder: an entry `(S_V / R, R)` followed by the entries with rates floored at
`R` and amplitudes divided by their rates. -/
@[expose] def intFloor (SV R : ℝ) (Lam : Ladder) : Ladder :=
  ⟨SV / R, R⟩ :: Lam.map fun e ↦ ⟨e.amp / Max.max e.rate R, Max.max e.rate R⟩

/-- The concatenation of the ladders `Lams i` over a list of indices. -/
def lsum {ι : Type*} (Lams : ι → Ladder) : List ι → Ladder
  | [] => []
  | i :: is => Lams i ++ lsum Lams is

section simpset

/-- The empty ladder has value zero. -/
@[simp] theorem L_nil (k : ℕ) : L [] k = 0 := by rfl

/-- Value of `e :: Lam`. -/
@[simp] theorem L_cons (Lam : Ladder) (k : ℕ) (e : Entry) :
    L (e :: Lam) k = e.amp * e.rate ^ k + Lam.L k := by
  rfl

/-- Ladder values add under concatenation. -/
@[simp] theorem L_append (Lam Lam' : Ladder) (k : ℕ) : (Lam ++ Lam').L k = Lam.L k + Lam'.L k := by
  simp [L, List.sum_append]

/-- Value of a single entry: `a g^k`. -/
@[simp] theorem L_single (k : ℕ) (a g : ℝ) : (single a g).L k = a * g ^ k := by
  simp [single, L]

/-- Scaling scales the values. -/
@[simp] theorem L_scale (Lam : Ladder) (k : ℕ) (c : ℝ) : (Lam.scale c).L k = c * Lam.L k := by
  induction Lam with
  | nil => simp [scale, L]
  | cons e t ih =>
    simp only [scale, List.map_cons] at *
    rw [L_cons, L_cons, ih]
    ring

/-- Values of the raised ladder. -/
@[simp] theorem L_raiseFloor (Lam : Ladder) (k : ℕ) (R : ℝ) :
    (Lam.raiseFloor R).L k = (Lam.map fun e ↦ e.amp * (Max.max e.rate R) ^ k).sum := by
  simp [raiseFloor, L, Function.comp_def]

/-- Values of the integration ladder. -/
@[simp] theorem L_intFloor (Lam : Ladder) (k : ℕ) (SV R : ℝ) :
    (Lam.intFloor SV R).L k =
      SV / R * R ^ k + (Lam.map fun e ↦ e.amp / Max.max e.rate R * (Max.max e.rate R) ^ k).sum := by
  simp [intFloor, L, Function.comp_def]

/-- Values of `ofFn`: the ladder sum `Σ_{j ≤ l} a_j X_j^k`. -/
@[simp] theorem L_ofFn (k : ℕ) (X a : ℕ → ℝ) (l : ℕ) :
    (ofFn X a l).L k = ∑ j ∈ Finset.range (l + 1), a j * X j ^ k := by
  induction l with
  | zero => simp [ofFn, L]
  | succ l ih => rw [ofFn, L_append, ih, Finset.sum_range_succ _ (l + 1)]; simp [L]

/-- Values of a concatenation over indices. -/
@[simp] theorem L_lsum (k : ℕ) {ι : Type*} (Lams : ι → Ladder) (is : List ι) :
    (lsum Lams is).L k = (is.map fun i ↦ (Lams i).L k).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [lsum, ih]

/-- The empty ladder has total amplitude zero. -/
@[simp] theorem ampSum_nil : ampSum [] = 0 := by rfl

/-- Total amplitude of `e :: Lam`. -/
@[simp] private theorem ampSum_cons (Lam : Ladder) (e : Entry) : ampSum (e :: Lam) =
    e.amp + Lam.ampSum := by
  simp [ampSum]

/-- Total amplitudes add under concatenation. -/
@[simp] theorem ampSum_append (Lam Lam' : Ladder) : (Lam ++ Lam').ampSum =
    Lam.ampSum + Lam'.ampSum := by
  simp [ampSum]

/-- Total amplitude of a single entry. -/
@[simp] theorem ampSum_single (a g : ℝ) : (single a g).ampSum = a := by simp [ampSum]

/-- Scaling scales the total amplitude. -/
@[simp] theorem ampSum_scale (Lam : Ladder) (c : ℝ) : (Lam.scale c).ampSum = c * Lam.ampSum := by
  simp [ampSum]

/-- Total amplitude of `ofFn`: `Σ_{j ≤ l} a_j`. -/
@[simp] theorem ampSum_ofFn (X a : ℕ → ℝ) (l : ℕ) :
    (ofFn X a l).ampSum = ∑ j ∈ Finset.range (l + 1), a j := by simp [ampSum]

end simpset

section wf

/-- The empty ladder is well formed. -/
@[simp] theorem WF_nil : WellFormed [] := fun e he ↦ by simp at he

/-- Adding a well-formed entry keeps a ladder well formed. -/
private theorem WF_cons {Lam : Ladder} {e : Entry} (he : 0 ≤ e.amp ∧ 0 < e.rate)
    (h : Lam.WellFormed) :
    WellFormed (e :: Lam) := by
  intro e' he'
  rcases List.mem_cons.1 he' with rfl | h'
  · exact he
  · exact h e' h'

/-- The head of a well-formed ladder is well formed. -/
theorem WellFormed.head {Lam : Ladder} {e : Entry} (h : WellFormed (e :: Lam)) : 0 ≤ e.amp ∧
    0 < e.rate := h e (by simp)

/-- The tail of a well-formed ladder is well formed. -/
theorem WellFormed.tail {Lam : Ladder} {e : Entry} (h : WellFormed (e :: Lam)) : Lam.WellFormed :=
  fun e' he' ↦ h e' (by simp [he'])

/-- Concatenations of well-formed ladders are well formed. -/
theorem WellFormed.append {Lam Lam' : Ladder} (h : Lam.WellFormed) (h' : Lam'.WellFormed) :
    (Lam ++ Lam').WellFormed := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact h e he
  · exact h' e he

/-- A single entry with `a ≥ 0` and `g > 0` is well formed. -/
theorem WF_single {a g : ℝ} (ha : 0 ≤ a) (hg : 0 < g) : (single a g).WellFormed :=
  WF_cons ⟨ha, hg⟩ WF_nil

/-- Scaling by `c ≥ 0` keeps a ladder well formed. -/
theorem WellFormed.scale {Lam : Ladder} (h : Lam.WellFormed) {c : ℝ} (hc : 0 ≤ c) :
    (Lam.scale c).WellFormed := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  exact ⟨mul_nonneg hc (h e' he').1, (h e' he').2⟩

/-- The integration ladder of a well-formed ladder is well formed for `S_V ≥ 0` and `R > 0`. -/
theorem WellFormed.intFloor {Lam : Ladder} (h : Lam.WellFormed) {SV R : ℝ}
    (hSV : 0 ≤ SV) (hR : 0 < R) :
    (Lam.intFloor SV R).WellFormed := by
  refine WF_cons ⟨div_nonneg hSV hR.le, hR⟩ ?_
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  exact ⟨div_nonneg (h e' he').1 (le_max_of_le_right hR.le), lt_max_of_lt_right hR⟩

/-- `ofFn` with nonnegative amplitudes and positive rates is well formed. -/
theorem WF_ofFn {X a : ℕ → ℝ} {l : ℕ} (ha : ∀ j ≤ l, 0 ≤ a j) (hX : ∀ j ≤ l, 0 < X j) :
    (ofFn X a l).WellFormed := by
  induction l with
  | zero => exact WF_single (ha 0 le_rfl) (hX 0 le_rfl)
  | succ l ih =>
    rw [ofFn]
    exact (ih (fun j hj ↦ ha j (Nat.le_succ_of_le hj)) (fun j hj ↦
        hX j (Nat.le_succ_of_le hj))).append
      (WF_single (ha _ le_rfl) (hX _ le_rfl))

/-- Concatenations over indices of well-formed ladders are well formed. -/
theorem WellFormed.lsum {ι : Type*} {Lams : ι → Ladder} {is : List ι}
    (h : ∀ i ∈ is, (Lams i).WellFormed) :
    (lsum Lams is).WellFormed := by
  induction is with
  | nil => exact WF_nil
  | cons i is ih =>
    exact (h i (by simp)).append (ih fun i' hi' ↦ h i' (by simp [hi']))

/-- Well-formed ladders have nonnegative values. -/
theorem WellFormed.L_nonneg {Lam : Ladder} (h : Lam.WellFormed) (k : ℕ) : 0 ≤ Lam.L k := by
  induction Lam with
  | nil => simp
  | cons e t ih =>
    rw [L_cons]
    exact add_nonneg (mul_nonneg h.head.1 (pow_nonneg h.head.2.le k)) (ih h.tail)

/-- Well-formed ladders have nonnegative total amplitude. -/
theorem WellFormed.ampSum_nonneg {Lam : Ladder} (h : Lam.WellFormed) :
    0 ≤ Lam.ampSum := h.L_nonneg 0

/-- `x^i y^m ≤ x^(i+m) + y^(i+m)` for `x, y ≥ 0`. -/
private theorem pow_mul_pow_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (i m : ℕ) :
    x ^ i * y ^ m ≤ x ^ (i + m) + y ^ (i + m) := by
  rcases le_total x y with hxy | hxy
  · calc x ^ i * y ^ m ≤ y ^ i * y ^ m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy i) (pow_nonneg hy m)
      _ = y ^ (i + m) := by rw [pow_add]
      _ ≤ x ^ (i + m) + y ^ (i + m) := le_add_of_nonneg_left (pow_nonneg hx _)
  · calc x ^ i * y ^ m ≤ x ^ i * x ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy m) (pow_nonneg hx i)
      _ = x ^ (i + m) := by rw [pow_add]
      _ ≤ x ^ (i + m) + y ^ (i + m) := le_add_of_nonneg_right (pow_nonneg hy _)

/-- One entry times a ladder: `a g^i L'_m ≤ amp' a g^(i+m) + a L'_{i+m}`. -/
private theorem entry_mul_L_le {Lam' : Ladder} {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g)
    (h' : Lam'.WellFormed) (i m : ℕ) :
    a * g ^ i * Lam'.L m ≤ Lam'.ampSum * (a * g ^ (i + m)) + a * Lam'.L (i + m) := by
  induction Lam' with
  | nil => simp
  | cons e t ih =>
    have he := h'.head
    have ih' := ih h'.tail
    rw [L_cons, L_cons, ampSum_cons]
    have key := pow_mul_pow_le_add hg he.2.le i m
    have hae : 0 ≤ a * e.amp := mul_nonneg ha he.1
    have : a * g ^ i * (e.amp * e.rate ^ m) ≤ e.amp * (a * g ^ (i + m)) +
        a * (e.amp * e.rate ^ (i + m)) := by
      nlinarith
    nlinarith

/-- Product estimate: `L_i L'_m ≤ amp' L_{i+m} + amp L'_{i+m}` for well-formed ladders. -/
private theorem L_mul_L_le {Lam Lam' : Ladder} (h : Lam.WellFormed) (h' : Lam'.WellFormed)
    (i m : ℕ) :
    Lam.L i * Lam'.L m ≤ Lam'.ampSum * Lam.L (i + m) + Lam.ampSum * Lam'.L (i + m) := by
  induction Lam with
  | nil => simp
  | cons e t ih =>
    have he := h.head
    have ih' := ih h.tail
    rw [L_cons, L_cons, ampSum_cons]
    have h1 := entry_mul_L_le he.1 he.2.le h' i m
    nlinarith

/-- `L_i L_m ≤ 2 amp L_{i+m}`. -/
theorem L_mul_L_le_self {Lam : Ladder} (h : Lam.WellFormed) (i m : ℕ) :
    Lam.L i * Lam.L m ≤ 2 * Lam.ampSum * Lam.L (i + m) := by
  have := L_mul_L_le h h i m
  linarith

/-- `ofFn` values are monotone in the amplitudes. -/
theorem L_ofFn_mono {X a a' : ℕ → ℝ} {l : ℕ} (hX : ∀ j ≤ l, 0 ≤ X j)
    (ha : ∀ j ≤ l, a j ≤ a' j) (k : ℕ) :
    (ofFn X a l).L k ≤ (ofFn X a' l).L k := by
  rw [L_ofFn, L_ofFn]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj' : j ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  exact mul_le_mul_of_nonneg_right (ha j hj') (pow_nonneg (hX j hj') k)

/-- `ofFn` values are additive in the amplitudes. -/
theorem L_ofFn_add (X a a' : ℕ → ℝ) (l k : ℕ) :
    (ofFn X (fun j ↦ a j + a' j) l).L k = (ofFn X a l).L k + (ofFn X a' l).L k := by
  rw [L_ofFn, L_ofFn, L_ofFn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `ofFn` values are homogeneous in the amplitudes. -/
theorem L_ofFn_const_mul (X a : ℕ → ℝ) (c : ℝ) (l k : ℕ) :
    (ofFn X (fun j ↦ c * a j) l).L k = c * (ofFn X a l).L k := by
  rw [L_ofFn, L_ofFn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end wf

end Ladder

/-- The size bound `max S amp`. -/
@[expose] def hatS (S : ℝ) (Lam : Ladder) : ℝ := Max.max S Lam.ampSum

/-- `S ≤ hatS S Lam`. -/
theorem le_hatS_left (S : ℝ) (Lam : Ladder) : S ≤ hatS S Lam := le_max_left _ _

/-- The total amplitude is at most `hatS S Lam`. -/
theorem le_hatS_right (S : ℝ) (Lam : Ladder) : Lam.ampSum ≤ hatS S Lam := le_max_right _ _

/-- `hatS S Lam ≤ T` when both `S` and the total amplitude are. -/
theorem hatS_le {S T : ℝ} {Lam : Ladder} (hS : S ≤ T) (hA : Lam.ampSum ≤ T) : hatS S Lam ≤ T :=
  max_le hS hA

/-- Ladder membership: `f` smooth on `[a, b]`, bounded by `S`, with `‖f^(k)‖ ≤ C_k L k` for
`1 ≤ k ≤ n`. -/
structure LadderMem (C : CSeq) (n : ℕ) (a b : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (S : ℝ) (Lam : Ladder) : Prop where
  /-- The interval is nondegenerate. -/
  lt : a < b
  /-- `f` is smooth on `[a, b]`. -/
  smooth : ContDiffOn ℝ ∞ f (Icc a b)
  /-- The ladder is well formed. -/
  wf : Lam.WellFormed
  /-- `‖f‖ ≤ S` on `[a, b]`. -/
  size : ∀ t ∈ Icc a b, ‖f t‖ ≤ S
  /-- `‖f^(k)‖ ≤ C_k L k` for `1 ≤ k ≤ n` on `[a, b]`. -/
  deriv_le : ∀ k, 1 ≤ k → k ≤ n → ∀ t ∈ Icc a b,
    ‖iteratedDerivWithin k f (Icc a b) t‖ ≤ C k * Lam.L k

namespace LadderMem

/-- The size bound of a member is nonnegative. -/
theorem size_nonneg {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {S : ℝ} {Lam : Ladder} (h : LadderMem C n a b f S Lam) : 0 ≤ S :=
  (norm_nonneg _).trans (h.size a ⟨le_rfl, h.lt.le⟩)

/-- `hatS S Lam` of a member is nonnegative. -/
theorem hatS_nonneg {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {S : ℝ} {Lam : Ladder} (h : LadderMem C n a b f S Lam) :
    0 ≤ hatS S Lam :=
  h.size_nonneg.trans (le_hatS_left _ _)

/-- The interval of a member has unique derivatives. -/
theorem uniqueDiffOn {C : CSeq} {n : ℕ} {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {S : ℝ} {Lam : Ladder} (h : LadderMem C n a b f S Lam) :
    UniqueDiffOn ℝ (Icc a b) :=
  uniqueDiffOn_Icc h.lt

/-- For real functions, `|f| ≤ S`. -/
theorem size_abs {C : CSeq} {n : ℕ} {a b : ℝ} {S : ℝ} {Lam : Ladder} {f : ℝ → ℝ}
    (h : LadderMem C n a b f S Lam) {t : ℝ} (ht : t ∈ Icc a b) :
    |f t| ≤ S := by
  rw [← Real.norm_eq_abs]; exact h.size t ht

/-- For real functions, `|f^(k)| ≤ C_k L k`. -/
theorem deriv_abs_le {C : CSeq} {n : ℕ} {a b : ℝ} {S : ℝ} {Lam : Ladder} {f : ℝ → ℝ}
    (h : LadderMem C n a b f S Lam) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {t : ℝ} (ht : t ∈ Icc a b) : |iteratedDerivWithin k f (Icc a b) t| ≤ C k * Lam.L k := by
  rw [← Real.norm_eq_abs]; exact h.deriv_le k hk hkn t ht

end LadderMem

end AffineCore

end
