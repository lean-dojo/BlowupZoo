/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Original.Basic

public import BoussinesqBlowup.Original.Layer.Recipe
public import BoussinesqBlowup.Original.Layer.Velocity
public import BoussinesqBlowup.Original.Layer.Amplitude
import PDE.FDeriv.PartialDeriv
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
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Supports of the pieces

Defines the seed support `seedSupp` and the insertion force `LayerKin.insertionForce` of a layer.
Vanishing off a closed set passes through the operations that build the pieces: presentations and
their products (`pres_mul_eq_zero_off`, `pres_dot_eq_zero_off`), the velocities `uMpres` and
`uFrPres`, the evolution `solOp` (`solOp_eq_zero_off_seedSupp`) and the Duhamel pieces. Hence every
piece and every error it passes on is supported in `seedSupp` (`layer_tsupport_subset_seedSupp`).
The part ends with the core estimate of the quadratic bound, the velocity packets of one
presentation against the gradient of another (`cnorm_velocity_dot_grad_le`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

variable {κ : ℝ} {M : ℕ} {B : Background}

/-- The seed support at time `t`: the points whose label `Φ(t_in, t) x` at the start time lies in
the support of the seed profile `f(·/ℓ)`. It is the envelope of the layer carried by the linear
flow. -/
@[expose] def seedSupp (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (t : ℝ) : Set R2 :=
  {x | R.backLabel t B.tIn x ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y))}

/-- The insertion force of a layer: the carried seed mode times the time derivative of the ramp. -/
@[expose]
def LayerKin.insertionForce (K : LayerKin) (Pr : Profiles) (p : LayerParams) (Nprev : ℝ) : Pres2 :=
  Pres2.smulTime (rampDeriv Pr K.B Nprev) (K.solOp p.N K.B.tIn (seedMode Pr p))

/-- A function that vanishes off a closed set has vanishing derivative off that set. -/
theorem fderiv_eq_zero_of_eq_zero_off {K : Set R2} (hK : IsClosed K) {F : Type*}
    [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    {g : R2 → F} (hg : ∀ x ∉ K, g x = 0) : ∀ x ∉ K, fderiv ℝ g x = 0 := by
  intro x hx
  have h : g =ᶠ[nhds x] fun _ ↦ (0 : F) :=
    Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hx) fun y hy ↦ hg y hy
  rw [h.fderiv_eq]
  simp

/-- The amplitudes `parA k` of an envelope vanish off any closed set off which the envelope
vanishes. -/
theorem parA_eq_zero_off {K : Set R2} (hK : IsClosed K) {g : R2 → ℝ}
    (hg : ∀ x ∉ K, g x = 0) (N : ℝ)
    (φl : R2 → ℝ) : ∀ (k : ℕ), ∀ x ∉ K, parA N φl g k x = 0 := by
  intro k
  induction k with
  | zero => intro x hx; simp [parA, hg x hx]
  | succ k ih =>
      intro x hx
      have h1 : ∀ i, ∀ x ∉ K, pdC i (parA N φl g k) x = 0 := fun i x hx ↦ by
        change fderiv ℝ (parA N φl g k) x (e i) = 0
        rw [fderiv_eq_zero_of_eq_zero_off hK ih x hx]; simp
      have h2 : ∀ i j, ∀ x ∉ K, pdC i (pdC j (parA N φl g k)) x = 0 := fun i j x hx ↦ by
        change fderiv ℝ (pdC j (parA N φl g k)) x (e i) = 0
        rw [fderiv_eq_zero_of_eq_zero_off hK (h1 j) x hx]; simp
      simp [parA, parT, lapC, ih x hx, h1 0 x hx, h1 1 x hx, h2 0 0 x hx, h2 1 1 x hx]

/-- The local velocity `uMpacket` of a packet vanishes off any closed set off which the envelope
vanishes. -/
theorem uMpacket_eq_zero_off {K : Set R2} (hK : IsClosed K) {g : R2 → ℝ}
    (hg : ∀ x ∉ K, g x = 0) (N : ℝ)
    (φl : R2 → ℝ) (M : ℕ) (m : Fin 2) : ∀ x ∉ K, uMpacket M N φl g m x = (0, 0) := by
  intro x hx
  have hA : ∀ x ∉ K, parAK N φl g M x = 0 := fun x hx ↦ by
    unfold parAK
    exact Finset.sum_eq_zero fun k _ ↦ parA_eq_zero_off hK hg N φl k x hx
  have hW : ∀ i, uMenvC M N φl g i x = 0 := fun i ↦ by
    unfold uMenvC pdC
    rw [fderiv_eq_zero_of_eq_zero_off hK hA x hx, hA x hx]
    simp
  unfold uMpacket
  split_ifs <;> simp [hW 0, hW 1]

/-- `omToTrig` keeps vanishing off a set. -/
theorem omToTrig_eq_zero_off {P : Analysis.Pres} {t : ℝ} {K : Set R2}
    (h : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (P).g l sl t x = 0)) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (omToTrig P).g l sl t x = 0) := by
  intro l sl x hx
  fin_cases sl
  · change -P.g l 1 t x = 0
    rw [h l 1 x hx, neg_zero]
  · change P.g l 0 t x = 0
    exact h l 0 x hx

/-- `trigToOm` keeps vanishing off a set. -/
theorem trigToOm_eq_zero_off {Q : Analysis.Pres} {t : ℝ} {K : Set R2}
    (h : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Q).g l sl t x = 0)) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (trigToOm Q).g l sl t x = 0) := by
  intro l sl x hx
  fin_cases sl
  · change Q.g l 1 t x = 0
    exact h l 1 x hx
  · change -Q.g l 0 t x = 0
    rw [h l 0 x hx, neg_zero]

/-- `presGradCoeff i` keeps vanishing off a closed set. -/
theorem presGradCoeff_eq_zero_off {P : Analysis.Pres} {t : ℝ} {K : Set R2} (hK : IsClosed K)
    (h : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (P).g l sl t x = 0)) (i : Fin 2) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (presGradCoeff i P).g l sl t x = 0) := by
  intro l sl x hx
  change pd i (P.g l sl t) x = 0
  unfold pd
  rw [fderiv_eq_zero_of_eq_zero_off hK (h l sl) x hx]
  simp

/-- `presGrad X N i` keeps vanishing off a closed set. -/
theorem presGrad_eq_zero_off {X : ℝ → R2 → ℝ} {N t : ℝ} {K : Set R2} (hK : IsClosed K)
    {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (P).g l sl t x = 0)) (i : Fin 2) :
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (presGrad X N i P).g l sl t x = 0) := by
  have hd : ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, pd i (P.g l sl t) x = 0 := fun l sl x hx ↦ by
    unfold pd; rw [fderiv_eq_zero_of_eq_zero_off hK (h l sl) x hx]; simp
  intro l sl x hx
  fin_cases sl
  · change pd i (P.g l 0 t) x - P.g l 1 t x * (N * l * pd i (X t) x) = 0
    rw [hd l 0 x hx, h l 1 x hx]; ring
  · change pd i (P.g l 1 t) x + P.g l 0 t x * (N * l * pd i (X t) x) = 0
    rw [hd l 1 x hx, h l 0 x hx]; ring

/-- Multiplication by a function keeps vanishing off a set. -/
theorem pres_smulFun_eq_zero_off (a : ℝ → R2 → ℝ) {P : Analysis.Pres} {t : ℝ} {K : Set R2}
    (h : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (P).g l sl t x = 0)) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Analysis.Pres.smulFun a P).g l sl t x = 0) := by
  intro l sl x hx
  change a t x * P.g l sl t x = 0
  rw [h l sl x hx, mul_zero]

/-- `Ppos` keeps vanishing off a set. -/
theorem pres_Ppos_eq_zero_off {P : Analysis.Pres} {t : ℝ} {K : Set R2}
    (h : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (P).g l sl t x = 0)) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Analysis.Pres.Ppos P).g l sl t x = 0) := by
  intro l sl x hx
  change (if l = 0 then (0 : ℝ) else P.g l sl t x) = 0
  split_ifs
  · rfl
  · exact h l sl x hx

/-- Negation keeps vanishing off a set. -/
theorem pres_neg_eq_zero_off {P : Analysis.Pres} {t : ℝ} {K : Set R2}
    (h : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (P).g l sl t x = 0)) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Analysis.Pres.neg P).g l sl t x = 0) := by
  intro l sl x hx
  change -P.g l sl t x = 0
  rw [h l sl x hx, neg_zero]

/-- The truncated coefficients `coef` vanish where `g` does. -/
theorem pres_coef_eq_zero_off {P : Analysis.Pres} {t : ℝ} {K : Set R2}
    (h : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (P).g l sl t x = 0)) :
    ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, P.coef l sl t x = 0 := by
  intro l sl x hx
  unfold Analysis.Pres.coef
  split_ifs
  · exact h l sl x hx
  · rfl

/-- A sum of presentations vanishing off a set vanishes off it. -/
theorem pres_add_eq_zero_off {P Q : Analysis.Pres} {t : ℝ} {K : Set R2}
    (hP : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (P).g l sl t x = 0))
    (hQ : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Q).g l sl t x = 0)) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Analysis.Pres.add P Q).g l sl t x = 0) := by
  intro l sl x hx
  change P.coef l sl t x + Q.coef l sl t x = 0
  rw [pres_coef_eq_zero_off hP l sl x hx, pres_coef_eq_zero_off hQ l sl x hx, add_zero]

/-- The zero presentation vanishes everywhere. -/
theorem pres_zero_eq_zero_off (t : ℝ) (K : Set R2) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Analysis.Pres.zero).g l sl t x = 0) := fun _ _ _ _ ↦ rfl

/-- A finite sum of `Pres2` vanishing off a set vanishes off it. -/
theorem pres2_sum_eq_zero_off {F : ℕ → Pres2} {t : ℝ} {K : Set R2}
    (h : ∀ i, ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((F i).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((F i).om).g l sl t x = 0))) :
    ∀ n, ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Pres2.sum F n).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Pres2.sum F n).om).g l sl t x = 0))
  | 0 => ⟨pres_zero_eq_zero_off t K, pres_zero_eq_zero_off t K⟩
  | n + 1 => ⟨pres_add_eq_zero_off (pres2_sum_eq_zero_off h n).1 (h n).1,
      pres_add_eq_zero_off (pres2_sum_eq_zero_off h n).2 (h n).2⟩

/-- A product of presentations vanishes off a set off which the first factor vanishes. -/
theorem pres_mul_eq_zero_off {P Q : Analysis.Pres} {t : ℝ} {K : Set R2}
    (hP : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (P).g l sl t x = 0)) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Analysis.Pres.mul P Q).g l sl t x = 0) := by
  have hP0 : ∀ l' x, x ∉ K → P.g l' 0 t x = 0 := fun l' x hx ↦ hP l' 0 x hx
  have hP1 : ∀ l' x, x ∉ K → P.g l' 1 t x = 0 := fun l' x hx ↦ hP l' 1 x hx
  intro l sl x hx
  fin_cases sl <;> simp [Analysis.Pres.mul, hP0 _ x hx, hP1 _ x hx]

/-- A dot product of vector presentations vanishes off a set off which the first factor vanishes. -/
theorem pres_dot_eq_zero_off {U V : Fin 2 → Analysis.Pres} {t : ℝ} {K : Set R2}
    (hU : ∀ m, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (U m).g l sl t x = 0)) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Analysis.Pres.dot U V).g l sl t x = 0) :=
  pres_add_eq_zero_off (pres_mul_eq_zero_off (hU 0)) (pres_mul_eq_zero_off (hU 1))

/-- The local velocity `uMpres` keeps vanishing off a closed set. -/
theorem uMpres_eq_zero_off {X : ℝ → R2 → ℝ} {N t : ℝ} {K : Set R2} (hK : IsClosed K) (M : ℕ)
    {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (P).g l sl t x = 0)) (m : Fin 2) :
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (uMpres M X N P m).g l sl t x = 0) := by
  intro l sl x hx
  have hk : ∀ q : Fin 2, uMpacket M N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) m x = (0, 0) :=
    fun q ↦ uMpacket_eq_zero_off hK (h l q) N (fun y ↦ (l : ℝ) * X t y) M m x hx
  change (∑ q : Fin 2, requad q (uMpacket M N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) m x).1
      (uMpacket M N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) m x).2 sl) = 0
  rw [Fin.sum_univ_two, hk 0, hk 1]
  fin_cases sl <;> simp [requad]

/-- The frozen velocity `uFrPres` keeps vanishing off a set. -/
theorem uFrPres_eq_zero_off {ξ : ℝ → R2} {t : ℝ} {K : Set R2} {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (P).g l sl t x = 0)) (m : Fin 2) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (uFrPres ξ P m).g l sl t x = 0) := by
  intro l sl x hx
  change (∑ q : Fin 2, requad q
      (P.g l q t x * perp ((l : ℝ) • ξ t) m / ‖(l : ℝ) • ξ t‖ ^ 2) 0 sl) = 0
  rw [Fin.sum_univ_two, h l 0 x hx, h l 1 x hx]
  fin_cases sl <;> simp [requad]

/-- The curvature torque vanishes off a set off which the temperature of piece `j` vanishes. -/
private theorem pieces_support_auxTqC {R : RecipeKin κ M B} {N t : ℝ} {K : Set R2}
    {Z : ℕ → Pres2} {j : ℕ}
    (h : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Z j).th).g l sl t x = 0)) :
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46.FtOm_torqueCurv R N Z j).g l sl t x = 0) := by
  intro l sl x hx
  change (∑ q : Fin 2, requad q 0
      (-(κ * ((Z j).th.g l q t x * (N * l * (pd 0 (R.X t) x - pd 0 (R.X t) 0))))) sl) = 0
  rw [Fin.sum_univ_two, h l 0 x hx, h l 1 x hx]
  fin_cases sl <;> simp [requad]

/-- The envelope torque vanishes off a closed set off which the temperature of piece `j`
vanishes. -/
private theorem pieces_support_auxTqE {R : RecipeKin κ M B} {N t : ℝ} {K : Set R2}
    (hK : IsClosed K)
    {Z : ℕ → Pres2} {j : ℕ}
    (h : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Z j).th).g l sl t x = 0)) :
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46.FtOm_torqueEnv R N Z j).g l sl t x = 0) := by
  intro l sl x hx
  have hd : ∀ q : Fin 2, pd 0 ((Z j).th.g l q t) x = 0 := fun q ↦ by
    unfold pd; rw [fderiv_eq_zero_of_eq_zero_off hK (h l q) x hx]; simp
  change (∑ q : Fin 2, requad q (-(κ * pd 0 ((Z j).th.g l q t) x)) 0 sl) = 0
  rw [Fin.sum_univ_two, hd 0, hd 1]
  fin_cases sl <;> simp [requad]

/-- Evolution carries the seed support: if the data at time `s` vanish off `seedSupp s`, the evolved
coefficients at time `t` vanish off `seedSupp t`, given the cocycle law of the flow. -/
theorem solOp_eq_zero_off_seedSupp (Pr : Profiles) (p : LayerParams)
    (R : RecipeKin κ M B) (N s t : ℝ)
    (hcyc : ∀ x, R.Phi B.tIn s (R.Phi s t x) = R.Phi B.tIn t x) {P : Pres2}
    (hth : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s, (P.th).g l sl s x = 0))
    (hom : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s, (P.om).g l sl s x = 0)) :
    ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t, ((solOp R N s P).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t, ((solOp R N s P).om).g l sl t x = 0)) := by
  have key : ∀ x ∉ seedSupp Pr p R t, R.backLabel t s x ∉ seedSupp Pr p R s := by
    intro x hx hmem
    apply hx
    change R.Phi B.tIn t x ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y))
    rw [← hcyc x]
    exact hmem
  constructor
  · intro l q x hx
    simp only [solOp, solOpPair]
    rw [pres_coef_eq_zero_off hth l q _ (key x hx), pres_coef_eq_zero_off hom l q _ (key x hx)]
    simp
  · intro l q x hx
    simp only [solOp, solOpPair]
    rw [pres_coef_eq_zero_off hth l q _ (key x hx), pres_coef_eq_zero_off hom l q _ (key x hx)]
    simp

/-- A Duhamel piece of a source vanishing off `seedSupp s` at each time `s` vanishes off
`seedSupp t`. -/
private theorem pieces_support_auxDuh (Pr : Profiles) (p : LayerParams)
    (R : RecipeKin κ M B) (N : ℝ)
    (hcyc : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, ∀ x,
      R.Phi B.tIn s (R.Phi s t x) = R.Phi B.tIn t x)
    {H : Pres2} (h : ∀ s ∈ Icc B.tIn B.τ,
      ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s, ((H).th).g l sl s x = 0) ∧
        (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s, ((H).om).g l sl s x = 0)))
    {t : ℝ} (ht : t ∈ Icc B.tIn B.τ) :
    ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t, ((duhamel R N H).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t, ((duhamel R N H).om).g l sl t x = 0)) := by
  have hsub : ∀ s ∈ uIcc B.tIn t, s ∈ Icc B.tIn B.τ := fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  constructor
  · intro l q x hx
    change (∫ s in B.tIn..t, (solOp R N s H).th.g l q t x) = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro s hs
    exact (solOp_eq_zero_off_seedSupp Pr p R N s t (hcyc s (hsub s hs) t ht)
        (h s (hsub s hs)).1 (h s (hsub s hs)).2).1 l q x hx
  · intro l q x hx
    change (∫ s in B.tIn..t, (solOp R N s H).om.g l q t x) = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro s hs
    exact (solOp_eq_zero_off_seedSupp Pr p R N s t (hcyc s (hsub s hs) t ht)
        (h s (hsub s hs)).1 (h s (hsub s hs)).2).2 l q x hx

/-- Multiplication by a function of time keeps vanishing off a set. -/
theorem pres2_smulTime_eq_zero_off (w : ℝ → ℝ) {P : Pres2} {t : ℝ} {K : Set R2}
    (h : ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((P).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((P).om).g l sl t x = 0))) :
    ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Pres2.smulTime w P).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Pres2.smulTime w P).om).g l sl t x = 0)) :=
  ⟨pres_smulFun_eq_zero_off (fun t _ ↦ w t) h.1, pres_smulFun_eq_zero_off (fun t _ ↦ w t) h.2⟩

/-- Negation of a `Pres2` keeps vanishing off a set. -/
theorem pres2_neg_eq_zero_off {P : Pres2} {t : ℝ} {K : Set R2}
    (h : ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((P).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((P).om).g l sl t x = 0))) :
    ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Pres2.neg P).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Pres2.neg P).om).g l sl t x = 0)) :=
  ⟨pres_neg_eq_zero_off h.1, pres_neg_eq_zero_off h.2⟩

/-- When `Φ(t_in, t_in)` is the identity, the seed mode vanishes off `seedSupp t_in`. -/
theorem seedMode_eq_zero_off_seedSupp (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B)
    (hinit : R.Phi B.tIn B.tIn = ContinuousLinearMap.id ℝ R2) (t : ℝ) :
    ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R B.tIn, ((seedMode Pr p).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R B.tIn,
        ((seedMode Pr p).om).g l sl t x = 0)) := by
  have hK : ∀ x ∉ seedSupp Pr p R B.tIn, x ∉ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) := by
    intro x hx hmem
    apply hx
    change R.Phi B.tIn B.tIn x ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y))
    rw [hinit]
    exact hmem
  constructor
  · intro l sl x hx
    change (if l = 1 ∧ sl = 0 then -(p.thetaSeed * Pr.f (p.ell⁻¹ • x)) else 0) = 0
    split_ifs
    · rw [image_eq_zero_of_notMem_tsupport (hK x hx)]
      simp
    · rfl
  · exact pres_zero_eq_zero_off t _

/-- The forcing pieces vanish off a closed set when the inputs do and both quadratic terms pass
through a map that keeps vanishing off that set. -/
theorem forcing_eq_zero_off_of_map (R : RecipeKin κ M B) (N : ℝ) {t : ℝ} {K : Set R2}
    (hK : IsClosed K)
    (F : Analysis.Pres → Analysis.Pres)
    (hF : ∀ P : Analysis.Pres, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, P.g l sl t x = 0) →
      ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (F P).g l sl t x = 0)
    {Z : ℕ → Pres2}
    (hZ : ∀ i, ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Z i).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Z i).om).g l sl t x = 0))) (j : ℕ) :
    ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (((⟨Analysis.Pres.add (Analysis.Pres.add
        (Analysis.Pres.add (F (Def46.FtTh_quad R N Z j)) (Def46.FtTh_taylor R N Z j))
        (Def46.FtTh_frozen R N Z j)) (Def46.FtTh_transport R N Z j),
      trigToOm
      (Analysis.Pres.add (Analysis.Pres.add
        (Analysis.Pres.add (Analysis.Pres.add (F (Def46.FtOm_quad R N Z j))
          (Def46.FtOm_taylor R N Z j))
          (Def46.FtOm_transport R N Z j)) (Def46.FtOm_torqueCurv R N Z j))
      (Def46.FtOm_torqueEnv R N Z j))⟩ : Pres2)).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
        (((⟨Analysis.Pres.add (Analysis.Pres.add
          (Analysis.Pres.add (F (Def46.FtTh_quad R N Z j)) (Def46.FtTh_taylor R N Z j))
          (Def46.FtTh_frozen R N Z j)) (Def46.FtTh_transport R N Z j),
      trigToOm
      (Analysis.Pres.add (Analysis.Pres.add
        (Analysis.Pres.add (Analysis.Pres.add (F (Def46.FtOm_quad R N Z j))
          (Def46.FtOm_taylor R N Z j))
          (Def46.FtOm_transport R N Z j)) (Def46.FtOm_torqueCurv R N Z j))
      (Def46.FtOm_torqueEnv R N Z j))⟩ : Pres2)).om).g l sl t x = 0)) := by
  have hS : ∀ n, ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Def46.sumTo Z n).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Def46.sumTo Z n).om).g l sl t x = 0)) :=
    fun n ↦ pres2_sum_eq_zero_off (F := fun i ↦ Z (i + 1)) (fun i ↦ hZ (i + 1)) n
  have hUMj : ∀ m, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (uMpres M R.X N (Z j).om m).g l sl t x = 0) :=
    fun m ↦ uMpres_eq_zero_off hK M (hZ j).2 m
  have hUMs : ∀ m, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (uMpres M R.X N (Def46.sumTo Z (j - 1)).om m).g l sl t x = 0) :=
    fun m ↦ uMpres_eq_zero_off hK M (hS (j - 1)).2 m
  have hT1' : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46.FtTh_quad R N Z j).g l sl t x = 0) :=
    pres_Ppos_eq_zero_off (pres_add_eq_zero_off (pres_dot_eq_zero_off hUMj)
      (pres_dot_eq_zero_off hUMs))
  have hT1 := hF _ hT1'
  have hT2 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46.FtTh_taylor R N Z j).g l sl t x = 0) :=
    pres_add_eq_zero_off (pres_smulFun_eq_zero_off _ (hUMj 0)) (pres_smulFun_eq_zero_off _ (hUMj 1))
  have hT3 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46.FtTh_frozen R N Z j).g l sl t x = 0) :=
    pres_add_eq_zero_off (pres_smulFun_eq_zero_off _
      (pres_add_eq_zero_off (hUMj 0)
        (pres_neg_eq_zero_off (uFrPres_eq_zero_off (hZ j).2 0))))
      (pres_smulFun_eq_zero_off _
        (pres_add_eq_zero_off (hUMj 1)
          (pres_neg_eq_zero_off (uFrPres_eq_zero_off (hZ j).2 1))))
  have hT4 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46.FtTh_transport R N Z j).g l sl t x = 0) :=
    pres_add_eq_zero_off (pres_smulFun_eq_zero_off _ (presGradCoeff_eq_zero_off hK (hZ j).1 0))
      (pres_smulFun_eq_zero_off _ (presGradCoeff_eq_zero_off hK (hZ j).1 1))
  have hTh :=
    pres_add_eq_zero_off (pres_add_eq_zero_off (pres_add_eq_zero_off hT1 hT2) hT3) hT4
  have hO1' : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46.FtOm_quad R N Z j).g l sl t x = 0) :=
    pres_Ppos_eq_zero_off (pres_add_eq_zero_off (pres_dot_eq_zero_off hUMj)
      (pres_dot_eq_zero_off hUMs))
  have hO1 := hF _ hO1'
  have hO2 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46.FtOm_taylor R N Z j).g l sl t x = 0) :=
    pres_add_eq_zero_off (pres_smulFun_eq_zero_off _ (hUMj 0)) (pres_smulFun_eq_zero_off _ (hUMj 1))
  have hO3 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46.FtOm_transport R N Z j).g l sl t x = 0) :=
    pres_add_eq_zero_off (pres_smulFun_eq_zero_off _
      (presGradCoeff_eq_zero_off hK (omToTrig_eq_zero_off (hZ j).2) 0))
      (pres_smulFun_eq_zero_off _ (presGradCoeff_eq_zero_off hK (omToTrig_eq_zero_off (hZ j).2) 1))
  have hO4 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46.FtOm_torqueCurv R N Z j).g l sl t x = 0) :=
    pieces_support_auxTqC (hZ j).1
  have hO5 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46.FtOm_torqueEnv R N Z j).g l sl t x = 0) :=
    pieces_support_auxTqE hK (hZ j).1
  have hOm :=
    pres_add_eq_zero_off (pres_add_eq_zero_off
      (pres_add_eq_zero_off (pres_add_eq_zero_off hO1 hO2) hO3) hO4) hO5
  exact ⟨hTh, trigToOm_eq_zero_off hOm⟩

/-- The error `Def46.Ft` passed on by piece `j` vanishes off a closed set off which all pieces
vanish. -/
theorem Ft_eq_zero_off (R : RecipeKin κ M B) (N : ℝ) {t : ℝ} {K : Set R2} (hK : IsClosed K)
    {Z : ℕ → Pres2}
    (hZ : ∀ i, ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Z i).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Z i).om).g l sl t x = 0))) (j : ℕ) :
      ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Def46.Ft R N Z j).th).g l sl t x = 0) ∧
        (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Def46.Ft R N Z j).om).g l sl t x = 0)) :=
  forcing_eq_zero_off_of_map R N hK id (fun _ hP ↦ hP) hZ j

/-- Supports of Lemma 4.7. At every time of the stage, the coefficients of every piece `j ≥ 1` and
of every error it passes on are supported in the seed support `seedSupp t`, the seed envelope
carried by the linear flow. -/
theorem layer_tsupport_subset_seedSupp (Pr : Profiles) (p : LayerParams)
    (R : RecipeKin κ M B) (K : S4Const)
    (Nprev : ℝ) (hH : S4Hyp R p K) :
    ∀ t ∈ Icc B.tIn B.τ,
      (∀ j, 1 ≤ j → ∀ (l : ℕ) (q : Fin 2),
        tsupport ((piece Pr p R Nprev j).th.g l q t) ⊆ seedSupp Pr p R t ∧
        tsupport ((piece Pr p R Nprev j).om.g l q t) ⊆ seedSupp Pr p R t ∧
        tsupport ((Ftilde Pr p R Nprev j).th.g l q t) ⊆ seedSupp Pr p R t ∧
        tsupport ((Ftilde Pr p R Nprev j).om.g l q t) ⊆ seedSupp Pr p R t) ∧
      seedSupp Pr p R t ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
  have hwf := hH.wf
  have hDc := continuousOn_D _ hwf
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hcyc : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, ∀ x,
      R.Phi B.tIn s (R.Phi s t x) = R.Phi B.tIn t x := by
    intro s hs t ht x
    have h := linPropagator_cocycle (fun t ↦ B.D t) B.tIn B.τ hDc R.Phi R.flow t ht s hs B.tIn htIn
    exact DFunLike.congr_fun h x
  have hclosed : ∀ t, IsClosed (seedSupp Pr p R t) := fun t ↦
    (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous
  have hFam : ∀ (j i : ℕ), ∀ s ∈ Icc B.tIn B.τ,
      ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s,
        ((pieceFam Pr p R Nprev j i).th).g l sl s x = 0) ∧
        (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s,
          ((pieceFam Pr p R Nprev j i).om).g l sl s x = 0)) := by
    intro j
    induction j with
    | zero =>
        intro i s _
        exact ⟨pres_zero_eq_zero_off s _, pres_zero_eq_zero_off s _⟩
    | succ j ih =>
        intro i s hs
        simp only [pieceFam]
        split_ifs with h1 h2 h3
        · exact ih i s hs
        · exact pres2_smulTime_eq_zero_off (ramp Pr B Nprev)
            (solOp_eq_zero_off_seedSupp Pr p R p.N B.tIn s (hcyc B.tIn htIn s hs)
              (seedMode_eq_zero_off_seedSupp Pr p R (R.flow.init B.tIn htIn) B.tIn).1
              (seedMode_eq_zero_off_seedSupp Pr p R (R.flow.init B.tIn htIn) B.tIn).2)
        · exact pieces_support_auxDuh Pr p R p.N hcyc
            (fun s' hs' ↦ pres2_neg_eq_zero_off
              (Ft_eq_zero_off R p.N (hclosed s') (fun i ↦ ih i s' hs') j)) hs
        · exact ⟨pres_zero_eq_zero_off s _, pres_zero_eq_zero_off s _⟩
  intro t ht
  have toTs : ∀ {g : R2 → ℝ}, (∀ x ∉ seedSupp Pr p R t, g x = 0) → tsupport g ⊆ seedSupp Pr p R t :=
    fun hg ↦ closure_minimal (fun x hx ↦ by_contra fun hx' ↦ hx (hg x hx')) (hclosed t)
  refine ⟨fun j _ l q ↦ ?_, ?_⟩
  · have hP :
        ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
          ((piece Pr p R Nprev j).th).g l sl t x = 0) ∧
        (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
          ((piece Pr p R Nprev j).om).g l sl t x = 0)) := hFam j j t ht
    have hF :
        ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
          ((Ftilde Pr p R Nprev j).th).g l sl t x = 0) ∧
        (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
          ((Ftilde Pr p R Nprev j).om).g l sl t x = 0)) :=
      Ft_eq_zero_off R p.N (hclosed t) (fun i ↦ hFam j i t ht) j
    exact ⟨toTs (hP.1 l q), toTs (hP.2 l q), toTs (hF.1 l q), toTs (hF.2 l q)⟩
  · exact R.layerKin.seed_tsupport_subset_ball Pr p hwf.tIn_lt hDc hH.deform ht

/-- `∇^⊥X · ∇X = 0`: the part of the velocity along the rotated phase gradient does not transport
the phase. -/
theorem perpGrad_dot_grad_eq_zero (X : R2 → ℝ) (x : R2) :
    perpGrad X x 0 * pd 0 X x + perpGrad X x 1 * pd 1 X x = 0 := by
  obtain ⟨h0, h1⟩ := perpGrad_apply X x
  rw [h0, h1]; ring

/-- Multiplying by `c` with `|c| ≤ 1` does not increase the `C^j` norm. -/
theorem cnorm_const_mul_le_of_abs_le_one {j : ℕ} (f : R2 → ℝ) {c : ℝ} (hc : |c| ≤ 1) :
    Analysis.cnorm j (fun x ↦ c * f x) ≤ Analysis.cnorm j f := by
  unfold Analysis.cnorm
  refine iSup₂_le fun w hw ↦ iSup_le fun x ↦ ?_
  rw [Analysis.iterPartial_const_mul]
  refine le_trans ?_ (le_iSup₂_of_le w hw
      (le_iSup (fun y ↦ (‖iteratedPartialDeriv w f y‖₊ : ℝ≥0∞)) x))
  have : ‖c * iteratedPartialDeriv w f x‖₊ ≤ ‖iteratedPartialDeriv w f x‖₊ := by
    rw [nnNorm_mul]
    calc ‖c‖₊ * ‖iteratedPartialDeriv w f x‖₊ ≤ 1 * ‖iteratedPartialDeriv w f x‖₊ := by
          apply mul_le_mul_of_nonneg_right _ bot_le
          have h1 : (‖c‖₊ : ℝ) ≤ 1 := by simpa [Real.norm_eq_abs] using hc
          exact_mod_cast h1
      _ = _ := one_mul _
  exact_mod_cast this

/-- Under `PhaseHyp`, the local velocity `uMpacket` of a packet is the pair `(vS, vC)` of its sine
and cosine coefficients. -/
theorem uMpacket_eq_vS_vC (X : R2 → ℝ) (Mt : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseHyp X Mt γ CX ℓ') (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ)
    (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (m : Fin 2) (x : R2) :
    uMpacket Mt N (fun y ↦ (l : ℝ) * X y) g m x = (vS N l X g Mt x m, vC N l X g Mt x m) := by
  obtain ⟨hre, him, -, -, -, -⟩ :=
    contDiff_parAK_re_im X Mt γ CX ℓ' h N hN l hl g hg hsupp Mt
  have hφ : (fun y ↦ (l : ℝ) * X y) = phiL l X := rfl
  rw [hφ]
  set A := parAK N (phiL l X) g Mt with hA
  have hAd : Differentiable ℝ A :=
    (contDiff_of_re_im hre him).differentiable (by simp)
  have hW : ∀ i : Fin 2,
      (uMenvC Mt N (phiL l X) g i x).re =
          pd i (fun y ↦ (A y).re) x - N * ((l : ℝ) * pd i X x) * (A x).im ∧
      (uMenvC Mt N (phiL l X) g i x).im =
          pd i (fun y ↦ (A y).im) x + N * ((l : ℝ) * pd i X x) * (A x).re := by
    intro i
    have hpdφ : pd i (phiL l X) x = (l : ℝ) * pd i X x := by
      change ∂[i] (fun y ↦ (l : ℝ) * X y) x = _
      rw [Analysis.partialDeriv_const_mul]
      rfl
    have hr : pd i (fun y ↦ (A y).re) x = (pdC i A x).re := by
      rw [pd_re_eq_re_pdC hAd i]
    have hi : pd i (fun y ↦ (A y).im) x = (pdC i A x).im := by
      have : (fun y ↦ (A y).im) = Complex.imCLM ∘ A := rfl
      unfold pd pdC
      rw [this, fderiv_comp x Complex.imCLM.differentiableAt (hAd x), Complex.imCLM.fderiv]
      rfl
    unfold uMenvC
    rw [← hA, hpdφ, hr, hi]
    constructor
    · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    · simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
  obtain ⟨pc0, pc1⟩ := perpGrad_apply X x
  obtain ⟨rc0, rc1⟩ := perpGrad_apply (fun y ↦ (A y).re) x
  obtain ⟨ic0, ic1⟩ := perpGrad_apply (fun y ↦ (A y).im) x
  have hvS0 : vS N l X g Mt x 0 = pd 1 (fun y ↦ (A y).im) x +
      N * ((l : ℝ) * pd 1 X x) * (A x).re := by
    change (vParS N l X g Mt x + vPerpS N l X g Mt x) 0 = _
    unfold vParS vPerpS
    rw [← hA]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, pc0, ic0]; ring
  have hvS1 : vS N l X g Mt x 1 = -pd 0 (fun y ↦ (A y).im) x -
      N * ((l : ℝ) * pd 0 X x) * (A x).re := by
    change (vParS N l X g Mt x + vPerpS N l X g Mt x) 1 = _
    unfold vParS vPerpS
    rw [← hA]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, pc1, ic1]; ring
  have hvC0 : vC N l X g Mt x 0 = -pd 1 (fun y ↦ (A y).re) x +
      N * ((l : ℝ) * pd 1 X x) * (A x).im := by
    change (vParC N l X g Mt x + vPerpC N l X g Mt x) 0 = _
    unfold vParC vPerpC
    rw [← hA]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pc0, rc0]; ring
  have hvC1 : vC N l X g Mt x 1 = pd 0 (fun y ↦ (A y).re) x -
      N * ((l : ℝ) * pd 0 X x) * (A x).im := by
    change (vParC N l X g Mt x + vPerpC N l X g Mt x) 1 = _
    unfold vParC vPerpC
    rw [← hA]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pc1, rc1]; ring
  have hm : m = 0 ∨ m = 1 := by fin_cases m <;> simp
  unfold uMpacket
  rcases hm with rfl | rfl
  · rw [ite_eq_left rfl]
    exact Prod.ext (by dsimp only; linarith [hvS0, (hW 1).2])
        (by dsimp only; linarith [hvC0, (hW 1).1])
  · rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
    exact Prod.ext (by dsimp only; linarith [hvS1, (hW 0).2])
        (by dsimp only; linarith [hvC1, (hW 0).1])

/-- A bound `cnorm j g ≤ r` with `r ≥ 0` gives `cn j g ≤ r`. -/
theorem cn_le_of_cnorm_le {j : ℕ} {g : R2 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : Analysis.cnorm j g ≤ ENNReal.ofReal r) : Analysis.cn j g ≤ r := by
  unfold Analysis.cn; exact ENNReal.toReal_le_of_le_ofReal hr h

/-- A function supported in a ball has compact support. -/
theorem hasCompactSupport_of_tsupport_subset_ball {f : R2 → ℝ} {ℓ' : ℝ}
    (h : tsupport f ⊆ Metric.ball (0 : R2) ℓ') : HasCompactSupport f :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ℓ') (isClosed_tsupport _)
    (h.trans Metric.ball_subset_closedBall)

/-- For `h` supported in the ball of radius `ℓ'` with `cn i h ≤ G λ ^ i`, the derivatives of `∂_k h`
on the ball of radius `2ℓ'` are at most `G λ λ ^ |v|`. -/
private theorem exists_cnorm_quad_pres_le_aux_gradT {h : R2 → ℝ} {ℓ' G lam : ℝ} (m : ℕ)
    (hh : ContDiff ℝ ∞ h)
    (hhs : tsupport h ⊆ Metric.ball (0 : R2) ℓ')
    (hhb : ∀ i ≤ m + 1, Analysis.cn i h ≤ G * lam ^ i) (k : Fin 2) :
    ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (pd k h) y| ≤ (G * lam) * lam ^ v.length := by
  intro v hv y _
  have hc := hasCompactSupport_of_tsupport_subset_ball hhs
  have htop : Analysis.cnorm (v.length + 1) h ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hh.of_le (by exact_mod_cast le_top)) hc).ne
  have h1 : iteratedPartialDeriv v (pd k h) y = iteratedPartialDeriv (v ++ [k]) h y := by
    rw [Analysis.iterPartial_append]; rfl
  rw [h1]
  calc |iteratedPartialDeriv (v ++ [k]) h y| ≤ Analysis.cn (v.length + 1) h :=
        Analysis.abs_iterPartial_le_cn htop _ (by simp) y
    _ ≤ G * lam ^ (v.length + 1) := hhb _ (by omega)
    _ = (G * lam) * lam ^ v.length := by ring

/-- Bounds for `h N l₂ ∂_k X`, the derivative of the phase factor of the second packet times its
coefficient. -/
private theorem exists_cnorm_quad_pres_le_aux_phaseT (X : R2 → ℝ) (γ CX ℓ' : ℝ)
    (hγ : 1 ≤ γ) (hCX : 0 < CX)
    (hXs : ContDiff ℝ (⊤ : ℕ∞) X)
    (hXb : ∀ v : List (Fin 2), 1 ≤ v.length → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v X y| ≤ 2 * γ + CX)
    {h : R2 → ℝ} {G lam : ℝ} (m : ℕ) (N : ℝ) (l₂ : ℕ) (hN : 0 ≤ N)
    (hh : ContDiff ℝ ∞ h) (hhs : tsupport h ⊆ Metric.ball (0 : R2) ℓ') (hG : 0 ≤ G) (hlam : 1 ≤ lam)
    (hhb : ∀ i ≤ m + 1, Analysis.cn i h ≤ G * lam ^ i) (k : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ h x * (N * l₂ * pd k X x)) ∧
    HasCompactSupport (fun x ↦ h x * (N * l₂ * pd k X x)) ∧
    ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ h x * (N * l₂ * pd k X x)) y| ≤
        (N * l₂ * (2 * γ + CX) * G * ((m : ℝ) + 1)) * (2 * lam) ^ v.length := by
  have hK : 0 ≤ N * l₂ * (2 * γ + CX) := by positivity
  have hT : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ N * l₂ * pd k X x) :=
    contDiff_const.mul (contDiff_top_iteratedPartialDeriv hXs [k])
  have hTb : ∀ v : List (Fin 2), v.length ≤ m + 1 → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ N * l₂ * pd k X x) y| ≤
          (N * l₂ * (2 * γ + CX)) * (1 : ℝ) ^ v.length := by
    intro v _ y hy
    rw [one_pow, mul_one, show (fun x ↦ N * ↑l₂ * pd k X x) = fun x ↦
        (N * l₂) * iteratedPartialDeriv [k] X x
      from rfl, Analysis.iterPartial_const_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ N * l₂),
      ← Analysis.iterPartial_append]
    exact mul_le_mul_of_nonneg_left (hXb (v ++ [k]) (by simp) y hy) (by positivity)
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ h x * (N * l₂ * pd k X x)) := hh.mul hT
  have hc : HasCompactSupport (fun x ↦ h x * (N * l₂ * pd k X x)) :=
    (hasCompactSupport_of_tsupport_subset_ball hhs).mul_right
  refine ⟨hsm, hc, fun v hv y _ ↦ ?_⟩
  have hj := cnorm_mul_le_of_deriv_bound v.length h (fun x ↦ N * l₂ * pd k X x) ℓ'
      (N * l₂ * (2 * γ + CX)) 1
    hh hhs hT hK le_rfl (fun u hu z hz ↦ hTb u (by omega) z hz)
  have hsum : ∑ i ∈ Finset.range (v.length + 1), Analysis.cn i h * (1 : ℝ) ^ (v.length - i) ≤
      ((m : ℝ) + 1) * (G * lam ^ v.length) := by
    have heach : ∀ i ∈ Finset.range (v.length + 1), Analysis.cn i h * (1 : ℝ) ^ (v.length - i) ≤
        G * lam ^ v.length := by
      intro i hi
      have hi' : i ≤ v.length := by have := Finset.mem_range.mp hi; omega
      rw [one_pow, mul_one]
      exact (hhb i (by omega)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam hi') hG)
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : ((v.length + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hv
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hr0 : 0 ≤ 2 ^ v.length * (N * ↑l₂ * (2 * γ + CX)) *
      ∑ i ∈ Finset.range (v.length + 1), Analysis.cn i h * (1 : ℝ) ^ (v.length - i) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Analysis.cn_nonneg _ _) (by positivity))
  have hcn := cn_le_of_cnorm_le hr0 hj
  have htop : Analysis.cnorm v.length (fun x ↦ h x * (N * l₂ * pd k X x)) ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hsm.of_le (by exact_mod_cast le_top)) hc).ne
  calc |iteratedPartialDeriv v (fun x ↦ h x * (N * ↑l₂ * pd k X x)) y|
      ≤ Analysis.cn v.length (fun x ↦ h x * (N * ↑l₂ * pd k X x)) :=
        Analysis.abs_iterPartial_le_cn htop v le_rfl y
    _ ≤ 2 ^ v.length * (N * ↑l₂ * (2 * γ + CX)) * (((m : ℝ) + 1) * (G * lam ^ v.length)) :=
        hcn.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = (N * l₂ * (2 * γ + CX) * G * ((m : ℝ) + 1)) * (2 * lam) ^ v.length := by rw [mul_pow]; ring

/-- Core estimate of the quadratic bound: the velocity packets of the first presentation against the
gradient of the second, with the cancellation `∇^⊥X · ∇X = 0` removing the leading term, are at most
a constant times `G₁ G₂ λ ^ (m + 1)/N` in `C^m`. -/
theorem cnorm_velocity_dot_grad_le (X : R2 → ℝ) (γ CX ℓ' : ℝ) (hγ : 1 ≤ γ) (hCX : 0 < CX)
    (hXs : ContDiff ℝ (⊤ : ℕ∞) X)
    (hXb : ∀ v : List (Fin 2), 1 ≤ v.length → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v X y| ≤ 2 * γ + CX) (m : ℕ) (N : ℝ) (l₂ : ℕ)
      (lam G₂ Bw Bp σ : ℝ) (hN : 0 ≤ N)
    (hlam : 1 ≤ lam) (hG₂ : 0 ≤ G₂) (hBw : 0 ≤ Bw) (hBp : 0 ≤ Bp) (hσ : |σ| ≤ 1)
    (h h' : R2 → ℝ) (hh : ContDiff ℝ ∞ h) (hh' : ContDiff ℝ ∞ h')
    (hhs : tsupport h ⊆ Metric.ball (0 : R2) ℓ') (hh's : tsupport h' ⊆ Metric.ball (0 : R2) ℓ')
    (hhb : ∀ i ≤ m + 1, Analysis.cn i h ≤ G₂ * lam ^ i)
    (hh'b : ∀ i ≤ m + 1, Analysis.cn i h' ≤ G₂ * lam ^ i)
    (w wp : R2 → R2) (hw : ContDiff ℝ ∞ w) (hwp : ContDiff ℝ ∞ wp)
    (hws : ∀ k : Fin 2, tsupport (fun x ↦ w x k) ⊆ Metric.ball (0 : R2) ℓ')
    (hwps : ∀ k : Fin 2, tsupport (fun x ↦ wp x k) ⊆ Metric.ball (0 : R2) ℓ')
    (hwb : ∀ i ≤ m, ∀ k : Fin 2, Analysis.cn i (fun x ↦ w x k) ≤ Bw * lam ^ i)
    (hwpb : ∀ i ≤ m, ∀ k : Fin 2, Analysis.cn i (fun x ↦ wp x k) ≤ Bp * lam ^ i)
    (hpar : ∀ x, w x 0 * pd 0 X x + w x 1 * pd 1 X x = wp x 0 * pd 0 X x + wp x 1 * pd 1 X x) :
    ContDiff ℝ ∞ (fun x ↦ ∑ k : Fin 2, w x k * (pd k h x + σ * (h' x * (N * l₂ * pd k X x)))) ∧
    Analysis.cnorm m (fun x ↦ ∑ k : Fin 2, w x k * (pd k h x + σ * (h' x * (N * l₂ * pd k X x)))) ≤
      ENNReal.ofReal (2 * (2 ^ m * (((m : ℝ) + 1) * (G₂ * Bw * lam ^ (m + 1)))) +
        2 * (4 ^ m * (((m : ℝ) + 1) ^ 2 * (N * l₂ * (2 * γ + CX) * G₂ * Bp * lam ^ m)))) := by
  have hcomp : ∀ (F : R2 → R2), ContDiff ℝ ∞ F → ∀ k : Fin 2, ContDiff ℝ ∞ (fun x ↦ F x k) :=
    fun F hF k ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).contDiff.comp hF
  have hpdh : ∀ k, ContDiff ℝ ∞ (pd k h) := fun k ↦ contDiff_top_iteratedPartialDeriv hh [k]
  have hpdX : ∀ k, ContDiff ℝ ∞ (pd k X) := fun k ↦ contDiff_top_iteratedPartialDeriv hXs [k]
  set T : Fin 2 → R2 → ℝ := fun k x ↦ h' x * (N * l₂ * pd k X x) with hTdef
  obtain ⟨hT0s, _, hT0b⟩ :=
    exists_cnorm_quad_pres_le_aux_phaseT X γ CX ℓ' hγ hCX hXs hXb m N l₂ hN hh' hh's hG₂
    hlam hh'b 0
  obtain ⟨hT1s, _, hT1b⟩ :=
    exists_cnorm_quad_pres_le_aux_phaseT X γ CX ℓ' hγ hCX hXs hXb m N l₂ hN hh' hh's hG₂
    hlam hh'b 1
  set A : Fin 2 → R2 → ℝ := fun k x ↦ w x k * pd k h x with hAdef
  set Bf : Fin 2 → R2 → ℝ := fun k x ↦ wp x k * T k x with hBdef
  have hAs : ∀ k, ContDiff ℝ ∞ (A k) := fun k ↦ (hcomp w hw k).mul (hpdh k)
  have hBs : ∀ k, ContDiff ℝ ∞ (Bf k) := fun k ↦
    (hcomp wp hwp k).mul (hh'.mul (contDiff_const.mul (hpdX k)))
  have hfun : (fun x ↦ ∑ k : Fin 2, w x k * (pd k h x + σ * (h' x * (N * l₂ * pd k X x)))) =
      fun x ↦ A 0 x + A 1 x + (σ * Bf 0 x + σ * Bf 1 x) := by
    funext x
    rw [Fin.sum_univ_two]
    have hp := hpar x
    simp only [hAdef, hBdef, hTdef]
    have : w x 0 * (σ * (h' x * (N * ↑l₂ * pd 0 X x))) +
        w x 1 * (σ * (h' x * (N * ↑l₂ * pd 1 X x))) =
        σ * (h' x * (N * l₂)) * (w x 0 * pd 0 X x + w x 1 * pd 1 X x) := by ring
    rw [mul_add, mul_add, add_add_add_comm, this, hp]; ring
  have hAb : ∀ k, Analysis.cnorm m (A k) ≤
      ENNReal.ofReal (2 ^ m * (((m : ℝ) + 1) * (G₂ * Bw * lam ^ (m + 1)))) := by
    intro k
    have hTb := exists_cnorm_quad_pres_le_aux_gradT m hh hhs hhb k
    have h1 := cnorm_mul_le_of_deriv_bound m (fun x ↦ w x k) (pd k h) ℓ' (G₂ * lam) lam
        (hcomp w hw k) (hws k)
      (hpdh k) (by positivity) hlam hTb
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have heach : ∀ i ∈ Finset.range (m + 1), Analysis.cn i (fun x ↦ w x k) * lam ^ (m - i) ≤
        Bw * lam ^ m := by
      intro i hi
      have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
      calc Analysis.cn i (fun x ↦ w x k) * lam ^ (m - i) ≤ Bw * lam ^ i * lam ^ (m - i) :=
            mul_le_mul_of_nonneg_right (hwb i hi' k) (by positivity)
        _ = Bw * lam ^ m := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi']
    have hsum := Finset.sum_le_sum heach
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    calc 2 ^ m * (G₂ * lam) * ∑ i ∈ Finset.range (m + 1),
          Analysis.cn i (fun x ↦ w x k) * lam ^ (m - i)
        ≤ 2 ^ m * (G₂ * lam) * ((m + 1 : ℕ) * (Bw * lam ^ m)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 ^ m * (((m : ℝ) + 1) * (G₂ * Bw * lam ^ (m + 1))) := by push_cast; ring
  have hBb : ∀ k, Analysis.cnorm m (Bf k) ≤
      ENNReal.ofReal
        (4 ^ m * (((m : ℝ) + 1) ^ 2 * (N * l₂ * (2 * γ + CX) * G₂ * Bp * lam ^ m))) := by
    intro k
    have hKT : 0 ≤ N * ↑l₂ * (2 * γ + CX) * G₂ * ((m : ℝ) + 1) := by positivity
    have hTs : ContDiff ℝ (⊤ : ℕ∞) (T k) := by fin_cases k <;> assumption
    have hTb : ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv v (T k) y| ≤ (N * l₂ * (2 * γ + CX) * G₂ * ((m : ℝ) + 1)) *
            (2 * lam) ^ v.length := by
      fin_cases k
      · exact hT0b
      · exact hT1b
    have h1 := cnorm_mul_le_of_deriv_bound m (fun x ↦ wp x k) (T k) ℓ' _ (2 * lam)
        (hcomp wp hwp k) (hwps k)
      hTs hKT (by linarith) hTb
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have heach : ∀ i ∈ Finset.range (m + 1), Analysis.cn i (fun x ↦ wp x k) * (2 * lam) ^ (m - i) ≤
        Bp * (2 ^ m * lam ^ m) := by
      intro i hi
      have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
      calc Analysis.cn i (fun x ↦ wp x k) * (2 * lam) ^ (m - i) ≤
            Bp * lam ^ i * (2 * lam) ^ (m - i) :=
            mul_le_mul_of_nonneg_right (hwpb i hi' k) (by positivity)
        _ = Bp * (2 ^ (m - i) * lam ^ m) := by
            rw [mul_pow, mul_assoc, mul_left_comm (lam ^ i), ← pow_add, Nat.add_sub_cancel' hi']
        _ ≤ Bp * (2 ^ m * lam ^ m) := by
            gcongr
            · norm_num
            · exact Nat.sub_le m i
    have hsum := Finset.sum_le_sum heach
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    calc 2 ^ m * (N * ↑l₂ * (2 * γ + CX) * G₂ * ((m : ℝ) + 1)) *
          ∑ i ∈ Finset.range (m + 1), Analysis.cn i (fun x ↦ wp x k) * (2 * lam) ^ (m - i)
        ≤ 2 ^ m * (N * ↑l₂ * (2 * γ + CX) * G₂ * ((m : ℝ) + 1)) *
          ((m + 1 : ℕ) * (Bp * (2 ^ m * lam ^ m))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 4 ^ m * (((m : ℝ) + 1) ^ 2 * (N * l₂ * (2 * γ + CX) * G₂ * Bp * lam ^ m)) := by
          rw [show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]; push_cast; ring
  set a : ℝ := 2 ^ m * (((m : ℝ) + 1) * (G₂ * Bw * lam ^ (m + 1)))
  set b : ℝ := 4 ^ m * (((m : ℝ) + 1) ^ 2 * (N * l₂ * (2 * γ + CX) * G₂ * Bp * lam ^ m))
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hσB : ∀ k, Analysis.cnorm m (fun x ↦ σ * Bf k x) ≤ ENNReal.ofReal b := fun k ↦
    (cnorm_const_mul_le_of_abs_le_one (Bf k) hσ).trans (hBb k)
  have hsm : ContDiff ℝ ∞ (fun x ↦ A 0 x + A 1 x + (σ * Bf 0 x + σ * Bf 1 x)) :=
    ((hAs 0).add (hAs 1)).add ((contDiff_const.mul (hBs 0)).add (contDiff_const.mul (hBs 1)))
  rw [hfun]
  refine ⟨hsm, ?_⟩
  have hm : ∀ {F : R2 → ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ m F :=
    fun hF ↦ hF.of_le (by exact_mod_cast le_top)
  calc Analysis.cnorm m (fun x ↦ A 0 x + A 1 x + (σ * Bf 0 x + σ * Bf 1 x))
      ≤ Analysis.cnorm m (fun x ↦ A 0 x + A 1 x) + Analysis.cnorm m (fun x ↦
        σ * Bf 0 x + σ * Bf 1 x) :=
        Analysis.cnorm_add_le (hm ((hAs 0).add (hAs 1)))
          (hm ((contDiff_const.mul (hBs 0)).add (contDiff_const.mul (hBs 1))))
    _ ≤ (Analysis.cnorm m (A 0) + Analysis.cnorm m (A 1)) +
          (Analysis.cnorm m (fun x ↦ σ * Bf 0 x) + Analysis.cnorm m (fun x ↦ σ * Bf 1 x)) :=
        add_le_add (Analysis.cnorm_add_le (hm (hAs 0)) (hm (hAs 1)))
          (Analysis.cnorm_add_le (hm (contDiff_const.mul (hBs 0)))
            (hm (contDiff_const.mul (hBs 1))))
    _ ≤ (ENNReal.ofReal a + ENNReal.ofReal a) + (ENNReal.ofReal b + ENNReal.ofReal b) :=
        add_le_add (add_le_add (hAb 0) (hAb 1)) (add_le_add (hσB 0) (hσB 1))
    _ = ENNReal.ofReal (2 * a + 2 * b) := by
        rw [← ENNReal.ofReal_add ha0 ha0, ← ENNReal.ofReal_add hb0 hb0,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end Layer
end BoussinesqBlowup
