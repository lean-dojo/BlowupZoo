/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Pressure.SpatialInverse

/-!
# Order-by-order Leibniz bounds for Sobolev jets

The pressure and commutator estimates behind (3.49) and (3.52) to (3.54) in §3.6 need the Leibniz
rule with its binomial coefficients, level by level, rather than a single Sobolev bound. A jet is
measured by `levelNorm`, the sum of the `L²` norms of its words of one order, and a coefficient jet
by `boundLevel`. The product bound is
`levelNorm (A f) n ≤ ∑_{l ≤ n} (n choose l) boundLevel A l · levelNorm f (n - l)`. The commutator
bound involves only positive-order coefficient derivatives, and the resulting recurrence bounds the
derivative words of the pressure.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

section

namespace Euler.JetProductBounds

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.PressureSpatialRegularity
  Euler.SpatialSobolevInverse
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The sum of the L² norms of all derivative words of one order. -/
@[expose] def levelNorm {directions : Fin 4 → LiftTangent} {s : ℕ} {f : LiftL2 period}
    (J : SpatialJet period directions s f) (n : ℕ) : ℝ :=
  match n, J with
  | 0, _ => ‖f‖
  | _ + 1, .zero _ => 0
  | n + 1, .succ _ lower _ => ∑ i, levelNorm (lower i) n
termination_by s

/-- The sum of the uniform bounds of all coefficient derivatives of one order. -/
@[expose] def boundLevel {directions : Fin 4 → LiftTangent} {s : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period directions s A) (n : ℕ) : ℝ :=
  match n, K with
  | 0, _ => A.bound
  | _ + 1, .zero _ => 0
  | n + 1, .succ _ lower _ => ∑ i, boundLevel (lower i) n
termination_by s

variable {period} {directions : Fin 4 → LiftTangent}

/-- The level norm is nonnegative. -/
theorem levelNorm_nonneg {s n : ℕ} {f : LiftL2 period} (J : SpatialJet period directions s f) :
    0 ≤ levelNorm period J n := by
  induction J generalizing n with
  | zero => cases n <;> simp [levelNorm]
  | succ df lower hd ih =>
    cases n with
    | zero => rw [levelNorm]; exact norm_nonneg _
    | succ n =>
      rw [levelNorm]
      exact Finset.sum_nonneg fun i _ ↦ ih i

omit [Fact (0 < period)] in
/-- The coefficient level bound is nonnegative. -/
theorem boundLevel_nonneg {s n : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period directions s A) : 0 ≤ boundLevel period K n := by
  induction K generalizing n with
  | zero => cases n <;> simp [boundLevel]
  | succ dA lower hd ih =>
    cases n with
    | zero => rw [boundLevel]; exact NNReal.coe_nonneg _
    | succ n =>
      rw [boundLevel]
      exact Finset.sum_nonneg fun i _ ↦ ih i

/-- The recursive level norm is the finite sum over coordinate words. -/
theorem levelNorm_eq_words {s n : ℕ} {f : LiftL2 period} (J : SpatialJet period directions s f) :
    levelNorm period J n = ∑ w : Fin n → Fin 4, ‖J.word w‖ := by
  induction J generalizing n with
  | zero f => cases n <;> simp [levelNorm, SpatialJet.word]
  | succ df lower hd ih =>
    cases n with
    | zero => simp [levelNorm]
    | succ n =>
      rw [levelNorm, SpatialJet.sum_word_succ]
      exact Finset.sum_congr rfl fun i _ ↦ ih i

/-- A jet of order `s` has level norm zero at every level above `s`. -/
theorem levelNorm_eq_zero_of_lt {s n : ℕ} {f : LiftL2 period}
    (J : SpatialJet period directions s f) (h : s < n) : levelNorm period J n = 0 := by
  induction J generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [levelNorm]
  | succ df lower hd ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [levelNorm]
      exact Finset.sum_eq_zero fun i _ ↦ ih i (by omega)

/-- Truncating a jet keeps its level norms below the top order. -/
theorem levelNorm_truncate {s n : ℕ} {f : LiftL2 period}
    (J : SpatialJet period directions (s + 1) f) (hn : n ≤ s) :
    levelNorm period J.truncate n = levelNorm period J n := by
  induction s generalizing f n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst n
    simp only [levelNorm]
  | succ s ih =>
    cases n with
    | zero => simp only [levelNorm]
    | succ n =>
      cases J with
      | succ df lower hd =>
        simp only [SpatialJet.truncate, levelNorm]
        exact Finset.sum_congr rfl fun i _ ↦ ih (lower i) (by omega)

omit [Fact (0 < period)] in
/-- Truncating a coefficient jet keeps its level bounds below the top order. -/
theorem boundLevel_truncate {s n : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period directions (s + 1) A) (hn : n ≤ s) :
    boundLevel period K.truncate n = boundLevel period K n := by
  induction s generalizing A n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst n
    simp only [boundLevel]
  | succ s ih =>
    cases n with
    | zero => simp only [boundLevel]
    | succ n =>
      cases K with
      | succ dA lower hd =>
        simp only [CoefficientJet.truncate, boundLevel]
        exact Finset.sum_congr rfl fun i _ ↦ ih (lower i) (by omega)

/-- Triangle inequality for the level norm. -/
theorem levelNorm_add_le {s n : ℕ} {f g : LiftL2 period}
    (J : SpatialJet period directions s f) (K : SpatialJet period directions s g) :
    levelNorm period (J.add K) n ≤ levelNorm period J n + levelNorm period K n := by
  induction s generalizing f g n with
  | zero => cases J; cases K; cases n <;> simp [SpatialJet.add, levelNorm, norm_add_le]
  | succ s ih =>
    cases J with
    | succ df lower hd =>
      cases K with
      | succ dg lowerG hG =>
        cases n with
        | zero => simp only [levelNorm]; exact norm_add_le _ _
        | succ n =>
          rw [SpatialJet.add, levelNorm, levelNorm, levelNorm, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ ↦ ih (lower i) (lowerG i)

/-- Binomial convolution of nonnegative derivative-order bounds. -/
@[expose] def leibnizConvolution (A B : ℕ → ℝ) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range (n + 1)) (fun l ↦ (n.choose l : ℝ) * A l * B (n - l))

/-- Pascal recursion for the binomial convolution. -/
theorem leibnizConvolution_succ (A B : ℕ → ℝ) (n : ℕ) :
    leibnizConvolution A B (n + 1) =
      leibnizConvolution A (fun k ↦ B (k + 1)) n +
      leibnizConvolution (fun k ↦ A (k + 1)) B n := by
  simp only [leibnizConvolution, mul_assoc]
  rw [Finset.sum_choose_succ_mul (fun l r ↦ A l * B r) n]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have hln : l ≤ n := by simpa using Finset.mem_range.mp hl
  rw [show n + 1 - l = n - l + 1 by omega]

/-- The binomial convolution at order `n` depends only on the values at orders `≤ n`. -/
theorem leibnizConvolution_congr (A B C D : ℕ → ℝ) (n : ℕ)
    (hA : ∀ l ≤ n, A l = C l) (hB : ∀ l ≤ n, B l = D l) :
    leibnizConvolution A B n = leibnizConvolution C D n := by
  apply Finset.sum_congr rfl
  intro l hl
  have hl : l ≤ n := by simpa using Finset.mem_range.mp hl
  rw [hA l hl, hB (n - l) (by omega)]

/-- The binomial convolution is additive in its second argument. -/
theorem sum_leibnizConvolution_right (A : ℕ → ℝ) (B : Fin 4 → ℕ → ℝ) (n : ℕ) :
    (∑ i, leibnizConvolution A (B i) n) = leibnizConvolution A (fun l ↦ ∑ i, B i l) n := by
  simp only [leibnizConvolution]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum ..).symm

/-- The binomial convolution is additive in its first argument. -/
theorem sum_leibnizConvolution_left (A : Fin 4 → ℕ → ℝ) (B : ℕ → ℝ) (n : ℕ) :
    (∑ i, leibnizConvolution (A i) B n) = leibnizConvolution (fun l ↦ ∑ i, A i l) B n := by
  simp only [leibnizConvolution]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Sharp binomial Leibniz estimate for the product jet, at every finite derivative order. -/
theorem multiply_levelNorm_le {s n : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : CoefficientJet period directions s A) (J : SpatialJet period directions s f)
    (hn : n ≤ s) :
    levelNorm period (SpatialJet.multiply K J) n ≤
      leibnizConvolution (boundLevel period K) (levelNorm period J) n := by
  induction n generalizing s A f with
  | zero =>
    simpa [levelNorm, leibnizConvolution, boundLevel] using A.operator_norm f
  | succ n ih =>
    cases s with
    | zero => omega
    | succ s =>
      cases K with
      | succ dA lowerA hA =>
        cases J with
        | succ df lowerF hF =>
          let K := CoefficientJet.succ dA lowerA hA
          let J := SpatialJet.succ df lowerF hF
          have hterm : ∀ i,
              levelNorm period ((SpatialJet.multiply K.truncate (lowerF i)).add
                (SpatialJet.multiply (lowerA i) J.truncate)) n ≤
              leibnizConvolution (boundLevel period K) (levelNorm period (lowerF i)) n +
              leibnizConvolution (boundLevel period (lowerA i)) (levelNorm period J) n := by
            intro i
            have hleft := ih K.truncate (lowerF i) (by omega : n ≤ s)
            have hright := ih (lowerA i) J.truncate (by omega : n ≤ s)
            have heqL : leibnizConvolution (boundLevel period K.truncate)
                (levelNorm period (lowerF i)) n =
                leibnizConvolution (boundLevel period K) (levelNorm period (lowerF i)) n :=
              leibnizConvolution_congr _ _ _ _ n
                (fun l hl ↦ boundLevel_truncate K (by omega)) (fun _ _ ↦ rfl)
            have heqR : leibnizConvolution (boundLevel period (lowerA i))
                (levelNorm period J.truncate) n =
                leibnizConvolution (boundLevel period (lowerA i)) (levelNorm period J) n :=
              leibnizConvolution_congr _ _ _ _ n
                (fun _ _ ↦ rfl) (fun l hl ↦ levelNorm_truncate J (by omega))
            rw [heqL] at hleft
            rw [heqR] at hright
            exact (levelNorm_add_le _ _).trans (add_le_add hleft hright)
          rw [SpatialJet.multiply, levelNorm]
          calc
            _ ≤ ∑ i, (leibnizConvolution (boundLevel period K) (levelNorm period (lowerF i)) n +
                leibnizConvolution (boundLevel period (lowerA i)) (levelNorm period J) n) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
            _ = leibnizConvolution (boundLevel period K)
                  (fun l ↦ ∑ i, levelNorm period (lowerF i) l) n +
                leibnizConvolution (fun l ↦ ∑ i, boundLevel period (lowerA i) l)
                  (levelNorm period J) n := by
              rw [Finset.sum_add_distrib, sum_leibnizConvolution_right, sum_leibnizConvolution_left]
            _ = leibnizConvolution (boundLevel period K) (levelNorm period J) (n + 1) := by
              rw [leibnizConvolution_succ]
              congr 2 <;> funext l <;> simp only [K, J, levelNorm, boundLevel]

/-- Each word of a sum of jets is the sum of the words. -/
theorem word_add {s n : ℕ} {f g : LiftL2 period}
    (J : SpatialJet period directions s f) (K : SpatialJet period directions s g)
    (w : Fin n → Fin 4) : (J.add K).word w = J.word w + K.word w := by
  induction s generalizing f g n with
  | zero => cases J; cases K; cases n <;> simp [SpatialJet.add, SpatialJet.word]
  | succ s ih =>
    cases J with
    | succ df lower hd =>
      cases K with
      | succ dg lowerG hG =>
        cases n with
        | zero => simp
        | succ n =>
          simp only [SpatialJet.add, SpatialJet.word_succ]
          exact ih (lower _) (lowerG _) _

/-- Binomial derivative convolution with its undifferentiated-coefficient term removed. -/
@[expose] def commutatorConvolution (A B : ℕ → ℝ) (n : ℕ) : ℝ :=
  leibnizConvolution A B n - A 0 * B n

/-- Explicit form `∑_{l < n} (n choose l+1) A(l+1) B(n-l-1)` of the commutator convolution. -/
theorem commutatorConvolution_eq_sum (A B : ℕ → ℝ) (n : ℕ) :
    commutatorConvolution A B n =
      ∑ l ∈ Finset.range n, (n.choose (l + 1) : ℝ) * A (l + 1) * B (n - (l + 1)) := by
  rw [commutatorConvolution, leibnizConvolution, Finset.sum_range_succ']
  simp

/-- The commutator convolution at order `n` depends only on the values at orders `≤ n`. -/
theorem commutatorConvolution_congr (A B C D : ℕ → ℝ) (n : ℕ)
    (hA : ∀ l ≤ n, A l = C l) (hB : ∀ l ≤ n, B l = D l) :
    commutatorConvolution A B n = commutatorConvolution C D n := by
  rw [commutatorConvolution, commutatorConvolution, leibnizConvolution_congr A B C D n hA hB,
    hA 0 (Nat.zero_le n), hB n le_rfl]

/-- Pascal recursion for the commutator convolution. -/
theorem commutatorConvolution_succ (A B : ℕ → ℝ) (n : ℕ) :
    commutatorConvolution A B (n + 1) =
      commutatorConvolution A (fun k ↦ B (k + 1)) n +
      leibnizConvolution (fun k ↦ A (k + 1)) B n := by
  rw [commutatorConvolution, leibnizConvolution_succ, commutatorConvolution]
  ring

/-- The commutator convolution is additive in its second argument. -/
theorem sum_commutatorConvolution_right (A : ℕ → ℝ) (B : Fin 4 → ℕ → ℝ) (n : ℕ) :
    (∑ i, commutatorConvolution A (B i) n) =
      commutatorConvolution A (fun l ↦ ∑ i, B i l) n := by
  simp only [commutatorConvolution]
  rw [Finset.sum_sub_distrib, sum_leibnizConvolution_right, Finset.mul_sum]

/-- A sum over words of length `n + 1` splits by the last letter. -/
theorem sum_word_snoc (n : ℕ) (F : (Fin (n + 1) → Fin 4) → ℝ) :
    (∑ w, F w) = ∑ i, ∑ w : Fin n → Fin 4, F (Fin.snoc w i) := by
  calc
    _ = ∑ v : Fin 4 × (Fin n → Fin 4), F ((SpatialJet.wordSnocEquiv n).symm v) :=
      ((SpatialJet.wordSnocEquiv n).symm.sum_comp F).symm
    _ = _ := Fintype.sum_prod_type _

/-- A word of a product jet ending in direction `i` is the product rule applied to the
shorter word. -/
theorem multiply_word_snoc {s n : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (dA : Fin 4 → SmoothCoefficient period)
    (lowerA : ∀ i, CoefficientJet period directions s (dA i))
    (hA : ∀ i x, (dA i).coefficient x = Euler.TransportDerivatives.fieldDerivative period
      (directions i) A.coefficient x)
    (df : Fin 4 → LiftL2 period) (lowerF : ∀ i, SpatialJet period directions s (df i))
    (hF : ∀ i, HasDerivAt (fun t ↦ translation period (translationPath period (directions i) t) f)
      (df i) 0) (i : Fin 4) (w : Fin n → Fin 4) :
    (SpatialJet.multiply (CoefficientJet.succ dA lowerA hA) (SpatialJet.succ df lowerF hF)).word
        (Fin.snoc w i) =
      (SpatialJet.multiply (CoefficientJet.succ dA lowerA hA).truncate (lowerF i)).word w +
      (SpatialJet.multiply (lowerA i) (SpatialJet.succ df lowerF hF).truncate).word w := by
  rw [SpatialJet.multiply, SpatialJet.word_succ]
  simp only [Fin.init_snoc, word_add, Fin.snoc, Fin.val_last, cast_eq]
  generalize hval : (if h : n < n then w ((Fin.last n).castLT h) else i) = j
  have hj : j = i := hval.symm.trans (dite_eq_right (Nat.lt_irrefl n))
  clear hval
  subst j
  rfl

end Euler.JetProductBounds

end

end
