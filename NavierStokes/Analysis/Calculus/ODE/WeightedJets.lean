/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Smooth.Families.PathFamily
import PDE.Analysis.Evolution.Hilbert.Propagator.Envelope

/-!
# Weighted estimates for parameter derivatives of linear ODE solutions

The pulse and phase equations of Section 7.2 are linear ODEs `x' = A (p) x + f (p)` on a slot
`[a, b]`, whose coefficients depend smoothly on slow parameters `p`. The parameter derivatives of
the solution are bounded level by level. A parameter derivative is written as a word `l` of
directions, `jet f l`, applied as successive directional Fréchet derivatives. For unit directions it
is bounded by the full `iteratedFDeriv` of order `length l` (`norm_jet_le_iteratedFDeriv`).
Differentiating the Volterra equation along `l` gives the same ODE for `jet u l`, with a source
`jetSource` made of `jet f l` and the Leibniz cross terms `crossJet`, in which the solution appears
only with lower order. The system is therefore triangular. Each level is estimated by the energy
inequality `⟪x, A x⟫ ≤ (rate + μ) ‖x‖²` relative to a positive envelope `W` with `W' = rate W`. No
operator norm of an inverse enters. Induction on the length of the word then gives polynomial bounds
in the scales for all parameter jets.

## Main definitions

* `jet`: successive directional Fréchet derivatives along a word of directions.
* `crossJet`, `jetSource`: the Leibniz cross terms and the source of the differentiated equation.

## Main results

* `norm_jet_le_iteratedFDeriv`: unit-direction jets are bounded by the full derivative.
* `jet_solution_eq_solution`: every parameter jet solves the differentiated equation.
* `norm_solution_le_envelope`, `norm_jet_solution_le`: the energy estimate and the weighted jet
  bounds.
* `norm_iteratedFDeriv_odeFamily_le_polynomial`: polynomial bounds for the path-valued solution
  family.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 7.2, Steps 1 and 2: the norm inequality behind (7.19) and the induction
  on parameter derivatives through equation (7.20).
-/

public section

namespace NavierStokes.WeightedODEJets

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff InnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One parameter derivative in a fixed direction. -/
noncomputable def directional (f : P → E) (v : P) : P → E :=
  fun p ↦ fderiv ℝ f p v

/-- Successive directional Fréchet derivatives. Directions are applied
from the head of the word to its tail; the empty word means order zero. -/
noncomputable def jet (f : P → E) (l : List P) : P → E :=
  l.foldl (fun g v ↦ directional g v) f

/-- The empty word gives the function itself. -/
@[simp] theorem jet_nil (f : P → E) : jet f [] = f := by rfl

/-- A word is applied from its head: the first direction is differentiated first. -/
@[simp] private theorem jet_cons (f : P → E) (v : P) (l : List P) :
    jet f (v :: l) = jet (directional f v) l := rfl

/-- Restricting all directions to the unit ball converts the estimates to
uniform bounds for all mixed parameter derivatives of a given order. -/
def UnitWord (l : List P) : Prop := ∀ v ∈ l, ‖v‖ ≤ 1

omit [NormedSpace ℝ P] in
/-- The empty word is a unit word. -/
@[simp] private theorem unitWord_nil : UnitWord ([] : List P) := by simp [UnitWord]

omit [NormedSpace ℝ P] in
/-- A word is a unit word when its head has norm at most one and its tail is a unit word. -/
@[simp] private theorem unitWord_cons (v : P) (l : List P) :
    UnitWord (v :: l) ↔ ‖v‖ ≤ 1 ∧ UnitWord l := by simp [UnitWord]

/-- Directional derivatives of smooth functions on an open set are smooth. -/
private theorem contDiffOn_directional {U : Set P} (hU : IsOpen U) {f : P → E}
    (hf : ContDiffOn ℝ ∞ f U) (v : P) :
    ContDiffOn ℝ ∞ (directional f v) U :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf).2.clm_apply contDiffOn_const

/-- Directional derivatives depend only on the values on an open set. -/
private theorem directional_congr {U : Set P} (hU : IsOpen U) {f g : P → E}
    (heq : EqOn f g U) (v : P) : EqOn (directional f v) (directional g v) U := by
  intro p hp
  apply congrArg (fun L : P →L[ℝ] E ↦ L v)
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hU.mem_nhds hp] with q hq
  exact heq hq

/-- Word jets depend only on the values on an open set. -/
private theorem jet_congr {U : Set P} (hU : IsOpen U) {f g : P → E}
    (heq : EqOn f g U) (l : List P) : EqOn (jet f l) (jet g l) U := by
  induction l generalizing f g with
  | nil => exact heq
  | cons v _ ih => exact ih (directional_congr hU heq v)

/-- Directional derivatives are additive on an open set. -/
private theorem directional_add {U : Set P} (hU : IsOpen U) {f g : P → E}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (v : P) :
    EqOn (directional (fun p ↦ f p + g p) v)
      (fun p ↦ directional f v p + directional g v p) U := by
  intro p hp
  have hdf := (hf p hp).contDiffAt (hU.mem_nhds hp)
  have hdg := (hg p hp).contDiffAt (hU.mem_nhds hp)
  exact congrArg (fun L : P →L[ℝ] E ↦ L v)
    (fderiv_fun_add (hdf.differentiableAt (by simp)) (hdg.differentiableAt (by simp)))

/-- Word jets are additive on an open set. -/
private theorem jet_add {U : Set P} (hU : IsOpen U) {f g : P → E}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (l : List P) :
    EqOn (jet (fun p ↦ f p + g p) l) (fun p ↦ jet f l p + jet g l p) U := by
  induction l generalizing f g with
  | nil => intro p _; rfl
  | cons v l ih =>
    exact (jet_congr hU (directional_add hU hf hg v) l).trans
      (ih (contDiffOn_directional hU hf v) (contDiffOn_directional hU hg v))

/-- Directional derivatives commute with a fixed bounded linear map. -/
private theorem directional_clm {U : Set P} (hU : IsOpen U) {f : P → E}
    (hf : ContDiffOn ℝ ∞ f U) (L : E →L[ℝ] F) (v : P) :
    EqOn (directional (fun p ↦ L (f p)) v) (fun p ↦ L (directional f v p)) U := by
  intro p hp
  have hdf := ((hf p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  exact congrArg (fun M : P →L[ℝ] F ↦ M v) (L.hasFDerivAt.comp p hdf.hasFDerivAt).fderiv

/-- Word jets commute with a fixed bounded linear map. -/
private theorem jet_clm {U : Set P} (hU : IsOpen U) {f : P → E}
    (hf : ContDiffOn ℝ ∞ f U) (L : E →L[ℝ] F) (l : List P) :
    EqOn (jet (fun p ↦ L (f p)) l) (fun p ↦ L (jet f l p)) U := by
  induction l generalizing f with
  | nil => intro p _; rfl
  | cons v l ih =>
    exact (jet_congr hU (directional_clm hU hf L v) l).trans
      (ih (contDiffOn_directional hU hf v))

/-- The word formulation is exactly Mathlib's iterated Fréchet derivative,
with the reversal dictated by its convention for the order of arguments. -/
private theorem jet_ofFn_reverse {U : Set P} (hU : IsOpen U) {f : P → E}
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) (v : Fin n → P) {p : P} (hp : p ∈ U) :
    jet f (List.ofFn v).reverse p = iteratedFDeriv ℝ n f p v := by
  induction n generalizing f with
  | zero => simp [jet]
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_concat, jet_cons]
    rw [ih (contDiffOn_directional hU hf (v (Fin.last n))) (fun i ↦ v i.castSucc)]
    rw [iteratedFDeriv_succ_apply_right]
    have hdf := (contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf |>.2
    have hh := iteratedFDerivWithin_clm_apply_const_apply hU.uniqueDiffOn hdf
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) hp
      (u := v (Fin.last n)) (m := Fin.init v)
    simp only [iteratedFDerivWithin_of_isOpen n hU hp] at hh
    exact hh

/-- A bound for the ordinary multilinear derivative controls every word of
unit directions, including the empty word. -/
private theorem norm_jet_le_iteratedFDeriv {U : Set P} (hU : IsOpen U) {f : P → E}
    (hf : ContDiffOn ℝ ∞ f U) (l : List P) {p : P} (hp : p ∈ U) (hl : UnitWord l) :
    ‖jet f l p‖ ≤ ‖iteratedFDeriv ℝ l.length f p‖ := by
  have hv : ‖l.reverse.get‖ ≤ 1 := by
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr fun i ↦
      hl _ (List.mem_reverse.mp (l.reverse.get_mem i))
  have hnorm := (iteratedFDeriv ℝ l.reverse.length f p).unit_le_opNorm hv
  rw [← jet_ofFn_reverse hU hf l.reverse.length l.reverse.get hp] at hnorm
  have hh : ‖jet f l p‖ ≤ ‖iteratedFDeriv ℝ l.reverse.length f p‖ := by
    simpa only [List.ofFn_get, List.reverse_reverse] using hnorm
  rwa [List.length_reverse] at hh

/-- Unit-direction bounds control the full multilinear norm, also at order zero. -/
theorem multilinear_norm_le_of_unit {n : ℕ} (T : P [×n]→L[ℝ] E)
    {B : ℝ} (hB : 0 ≤ B)
    (hT : ∀ v : Fin n → P, (∀ i, ‖v i‖ ≤ 1) → ‖T v‖ ≤ B) : ‖T‖ ≤ B := by
  apply T.opNorm_le_bound hB
  intro v
  let w : Fin n → P := fun i ↦ ‖v i‖⁻¹ • v i
  have hw (i : Fin n) : ‖w i‖ ≤ 1 := by
    by_cases hz : v i = 0
    · simp [w, hz]
    · simp [w, norm_smul,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hv : (fun i ↦ ‖v i‖ • w i) = v := by
    funext i
    by_cases hz : v i = 0
    · simp [w, hz]
    · simp [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hp : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg (fun i _ ↦ norm_nonneg _)
  calc
    ‖T v‖ = ‖(∏ i, ‖v i‖) • T w‖ := by rw [← T.map_smul_univ, hv]
    _ = (∏ i, ‖v i‖) * ‖T w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
    _ ≤ (∏ i, ‖v i‖) * B := mul_le_mul_of_nonneg_left (hT w hw) hp
    _ = B * ∏ i, ‖v i‖ := mul_comm _ _

section Products

open ParametricODE

variable {a b : ℝ}

/-- The full Leibniz expansion, retaining ordered differentiation and therefore
automatically retaining every mixed-term multiplicity. -/
noncomputable def productJet (A : P → Coefficient a b E) (u : P → Curve a b E)
    (l : List P) : P → Curve a b E :=
  (List.rec
    (motive := fun _ : List P ↦
      (P → Coefficient a b E) → (P → Curve a b E) → P → Curve a b E)
    (fun B z p ↦ applyCoefficient (B p) (z p))
    (fun v _ rec B z p ↦ rec (directional B v) z p + rec B (directional z v) p) l) A u

/-- The proper Leibniz terms: at least one derivative hits the coefficient,
so every solution derivative in this expression has strictly lower order. -/
noncomputable def crossJet (A : P → Coefficient a b E) (u : P → Curve a b E)
    (l : List P) : P → Curve a b E :=
  (List.rec
    (motive := fun _ : List P ↦
      (P → Coefficient a b E) → (P → Curve a b E) → P → Curve a b E)
    (fun _ _ _ ↦ 0)
    (fun v tail rec B z p ↦ productJet (directional B v) z tail p +
      rec B (directional z v) p) l) A u

/-- The Leibniz expansion splits into the top term `A (jet u l)` and the cross terms. -/
private theorem productJet_split (A : P → Coefficient a b E) (u : P → Curve a b E)
    (l : List P) (p : P) :
    productJet A u l p = applyCoefficient (A p) (jet u l p) + crossJet A u l p := by
  induction l generalizing A u with
  | nil => simp [productJet, crossJet]
  | cons v l ih =>
    change productJet (directional A v) u l p + productJet A (directional u v) l p =
      applyCoefficient (A p) (jet (directional u v) l p) +
        (productJet (directional A v) u l p + crossJet A (directional u v) l p)
    rw [ih A (directional u v)]
    abel

/-- The pointwise action `p ↦ A p (u p)` of smooth families is smooth. -/
private theorem contDiffOn_applyCoefficient {U : Set P} {A : P → Coefficient a b E}
    {u : P → Curve a b E} (hA : ContDiffOn ℝ ∞ A U) (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (fun p ↦ applyCoefficient (A p) (u p)) U := by
  have hcoeff : ContDiff ℝ ∞ (coefficientAction (E := E) (a := a) (b := b)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := Coefficient a b E) (F := Curve a b E →L[ℝ] Curve a b E)
      (coefficientAction (E := E))
  exact (hcoeff.comp_contDiffOn hA).clm_apply hu

/-- One directional derivative of `A u` follows the Leibniz rule. -/
private theorem directional_product {U : Set P} (hU : IsOpen U)
    {A : P → Coefficient a b E} {u : P → Curve a b E}
    (hA : ContDiffOn ℝ ∞ A U) (hu : ContDiffOn ℝ ∞ u U) (v : P) :
    EqOn (directional (fun p ↦ applyCoefficient (A p) (u p)) v)
      (fun p ↦ applyCoefficient (directional A v p) (u p) +
        applyCoefficient (A p) (directional u v p)) U := by
  intro p hp
  have hdA := ((hA p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hdu := ((hu p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have h := congrArg (fun M : P →L[ℝ] Curve a b E ↦ M v)
    ((coefficientAction (E := E) (a := a) (b := b)).fderiv_of_bilinear hdA hdu)
  exact h.trans (add_comm _ _)

/-- The word jet of `A u` is its full Leibniz expansion `productJet`. -/
private theorem jet_product {U : Set P} (hU : IsOpen U)
    {A : P → Coefficient a b E} {u : P → Curve a b E}
    (hA : ContDiffOn ℝ ∞ A U) (hu : ContDiffOn ℝ ∞ u U) (l : List P) :
    EqOn (jet (fun p ↦ applyCoefficient (A p) (u p)) l) (productJet A u l) U := by
  induction l generalizing A u with
  | nil => intro p _; rfl
  | cons v l ih =>
    have hdA := contDiffOn_directional hU hA v
    have hdu := contDiffOn_directional hU hu v
    have hleft : ContDiffOn ℝ ∞ (fun p ↦ applyCoefficient (directional A v p) (u p)) U :=
      contDiffOn_applyCoefficient hdA hu
    have hright : ContDiffOn ℝ ∞ (fun p ↦ applyCoefficient (A p) (directional u v p)) U :=
      contDiffOn_applyCoefficient hA hdu
    intro p hp
    calc
      jet (fun p ↦ applyCoefficient (A p) (u p)) (v :: l) p =
          jet (fun p ↦ applyCoefficient (directional A v p) (u p) +
            applyCoefficient (A p) (directional u v p)) l p :=
        jet_congr hU (directional_product hU hA hu v) l hp
      _ = jet (fun p ↦ applyCoefficient (directional A v p) (u p)) l p +
          jet (fun p ↦ applyCoefficient (A p) (directional u v p)) l p :=
        jet_add hU hleft hright l hp
      _ = productJet A u (v :: l) p := by
        rw [ih hdA hu hp, ih hA hdu hp]
        rfl

/-- Every term in the full Leibniz expansion has the product estimate. There
are `2^length` ordered choices of which factor receives each derivative. -/
private theorem norm_productJet_le
    (A : P → Coefficient a b E) (u : P → Curve a b E) (l : List P)
    (p : P) (t : Icc a b) {M B : ℝ} (hM : 0 ≤ M)
    (hA : ∀ k : List P, k.length ≤ l.length → UnitWord k → ‖jet A k p t‖ ≤ M)
    (hu : ∀ k : List P, k.length ≤ l.length → UnitWord k → ‖jet u k p t‖ ≤ B)
    (hl : UnitWord l) :
    ‖productJet A u l p t‖ ≤ (2 : ℝ) ^ l.length * M * B := by
  induction l generalizing A u with
  | nil =>
    change ‖A p t (u p t)‖ ≤ 2 ^ 0 * M * B
    simpa only [pow_zero, one_mul] using
      ((A p t).le_opNorm (u p t)).trans
        (mul_le_mul (hA [] le_rfl unitWord_nil) (hu [] le_rfl unitWord_nil)
          (norm_nonneg _) hM)
  | cons v l ih =>
    obtain ⟨hv, hl⟩ := unitWord_cons v l |>.mp hl
    have hDA (k : List P) (hk : k.length ≤ l.length) (hku : UnitWord k) :
        ‖jet (directional A v) k p t‖ ≤ M :=
      hA (v :: k) (by simpa using hk) ((unitWord_cons v k).mpr ⟨hv, hku⟩)
    have hDu (k : List P) (hk : k.length ≤ l.length) (hku : UnitWord k) :
        ‖jet (directional u v) k p t‖ ≤ B :=
      hu (v :: k) (by simpa using hk) ((unitWord_cons v k).mpr ⟨hv, hku⟩)
    have hA0 (k : List P) (hk : k.length ≤ l.length) (hku : UnitWord k) :
        ‖jet A k p t‖ ≤ M := hA k (by simp only [List.length_cons]; omega) hku
    have hu0 (k : List P) (hk : k.length ≤ l.length) (hku : UnitWord k) :
        ‖jet u k p t‖ ≤ B := hu k (by simp only [List.length_cons]; omega) hku
    change ‖productJet (directional A v) u l p t + productJet A (directional u v) l p t‖ ≤ _
    calc
      _ ≤ ‖productJet (directional A v) u l p t‖ +
          ‖productJet A (directional u v) l p t‖ := norm_add_le _ _
      _ ≤ 2 ^ l.length * M * B + 2 ^ l.length * M * B :=
        add_le_add (ih _ _ hDA hu0 hl) (ih _ _ hA0 hDu hl)
      _ = _ := by simp only [List.length_cons, pow_succ]; ring

/-- The proper Leibniz expansion only requires solution jets of strictly lower
order. This is the triangular property used by the weighted induction. -/
private theorem norm_crossJet_le
    (A : P → Coefficient a b E) (u : P → Curve a b E) (l : List P)
    (p : P) (t : Icc a b) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hA : ∀ k : List P, k.length ≤ l.length → UnitWord k → ‖jet A k p t‖ ≤ M)
    (hu : ∀ k : List P, k.length < l.length → UnitWord k → ‖jet u k p t‖ ≤ B)
    (hl : UnitWord l) :
    ‖crossJet A u l p t‖ ≤ (2 : ℝ) ^ l.length * M * B := by
  induction l generalizing A u with
  | nil => simpa [crossJet] using mul_nonneg hM hB
  | cons v l ih =>
    obtain ⟨hv, hl⟩ := unitWord_cons v l |>.mp hl
    have hDA (k : List P) (hk : k.length ≤ l.length) (hku : UnitWord k) :
        ‖jet (directional A v) k p t‖ ≤ M :=
      hA (v :: k) (by simpa using hk) ((unitWord_cons v k).mpr ⟨hv, hku⟩)
    have hDu (k : List P) (hk : k.length < l.length) (hku : UnitWord k) :
        ‖jet (directional u v) k p t‖ ≤ B :=
      hu (v :: k) (by simpa using hk) ((unitWord_cons v k).mpr ⟨hv, hku⟩)
    have hA0 (k : List P) (hk : k.length ≤ l.length) (hku : UnitWord k) :
        ‖jet A k p t‖ ≤ M := hA k (by simp only [List.length_cons]; omega) hku
    have hu0 (k : List P) (hk : k.length ≤ l.length) (hku : UnitWord k) :
        ‖jet u k p t‖ ≤ B := hu k (by simp only [List.length_cons]; omega) hku
    change ‖productJet (directional A v) u l p t + crossJet A (directional u v) l p t‖ ≤ _
    calc
      _ ≤ ‖productJet (directional A v) u l p t‖ +
          ‖crossJet A (directional u v) l p t‖ := norm_add_le _ _
      _ ≤ 2 ^ l.length * M * B + 2 ^ l.length * M * B :=
        add_le_add (norm_productJet_le _ _ _ _ _ hM hDA hu0 hl) (ih _ _ hA0 hDu hl)
      _ = _ := by simp only [List.length_cons, pow_succ]; ring

/-- The inhomogeneity of the differentiated equation. -/
noncomputable def jetSource (A : P → Coefficient a b E) (f u : P → Curve a b E)
    (l : List P) (p : P) : Curve a b E := jet f l p + crossJet A u l p

variable [CompleteSpace E]

/-- Every parameter jet of the constructed solution is itself the
constructed solution of the corresponding triangular variational equation.
No existence or smoothness of solution jets is assumed. -/
private theorem jet_solution_eq_solution (hab : a ≤ b) {U : Set P} (hU : IsOpen U)
    (A : P → Coefficient a b E) (x₀ : P → E) (f : P → Curve a b E)
    (hA : ContDiffOn ℝ ∞ A U) (hx₀ : ContDiffOn ℝ ∞ x₀ U)
    (hf : ContDiffOn ℝ ∞ f U) (l : List P) {p : P} (hp : p ∈ U) :
    jet (fun q ↦ solution hab (A q) (x₀ q) (f q)) l p =
      solution hab (A p) (jet x₀ l p)
        (jetSource A f (fun q ↦ solution hab (A q) (x₀ q) (f q)) l p) := by
  let u : P → Curve a b E := fun q ↦ solution hab (A q) (x₀ q) (f q)
  have hu : ContDiffOn ℝ ∞ u U := contDiffOn_solution_family hab A x₀ f hA hx₀ hf
  have hAu : ContDiffOn ℝ ∞ (fun q ↦ applyCoefficient (A q) (u q)) U :=
    contDiffOn_applyCoefficient hA hu
  have hright : EqOn u
      (fun q ↦ constantCurve (x₀ q) + integrator hab (applyCoefficient (A q) (u q) + f q)) U :=
    fun q _ ↦ solution_integralEquation hab (A q) (x₀ q) (f q)
  have hC : ContDiffOn ℝ ∞ (fun q ↦ (constantCurve (a := a) (b := b)) (x₀ q)) U :=
    (constantCurve (E := E)).contDiff.comp_contDiffOn hx₀
  have hI : ContDiffOn ℝ ∞
      (fun q ↦ integrator hab (applyCoefficient (A q) (u q) + f q)) U :=
    (integrator (E := E) hab).contDiff.comp_contDiffOn (hAu.add hf)
  have hj : jet u l p = constantCurve (jet x₀ l p) +
      integrator hab (applyCoefficient (A p) (jet u l p) + jetSource A f u l p) := by
    calc
      jet u l p = jet
          (fun q ↦ constantCurve (x₀ q) +
            integrator hab (applyCoefficient (A q) (u q) + f q)) l p :=
        jet_congr hU hright l hp
      _ = jet (fun q ↦ constantCurve (x₀ q)) l p +
          jet (fun q ↦ integrator hab (applyCoefficient (A q) (u q) + f q)) l p :=
        jet_add hU hC hI l hp
      _ = constantCurve (jet x₀ l p) +
          integrator hab (jet (fun q ↦ applyCoefficient (A q) (u q) + f q) l p) := by
        rw [jet_clm hU hx₀ (constantCurve (E := E)) l hp,
          jet_clm hU (hAu.add hf) (integrator (E := E) hab) l hp]
      _ = constantCurve (jet x₀ l p) +
          integrator hab (applyCoefficient (A p) (jet u l p) + jetSource A f u l p) := by
        rw [jet_add hU hAu hf l hp]
        dsimp only
        rw [jet_product hU hA hu l hp, productJet_split]
        congr 2
        unfold jetSource
        abel
  change jet u l p = (equationOperator hab (A p)).inverse
    (constantCurve (jet x₀ l p) + integrator hab (jetSource A f u l p))
  symm
  apply (equationOperator_isInvertible hab (A p)).inverse_apply_eq.mpr
  change constantCurve (jet x₀ l p) + integrator hab (jetSource A f u l p) =
    jet u l p - integrator hab (applyCoefficient (A p) (jet u l p))
  rw [(integrator hab).map_add] at hj
  exact (eq_sub_iff_add_eq.mpr (by simpa only [add_assoc, add_comm, add_left_comm] using hj.symm))

end Products

section Weighted

open ParametricODE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {a b : ℝ}

/-- The constructed solution retains a positive reference envelope. A uniform
bound for the error exponential gives a factor linear in the slot length.
The estimate follows from the proved energy inequality for the ODE. -/
private theorem norm_solution_le_envelope (hab : a ≤ b)
    (A : Coefficient a b H) (x₀ : H) (f : Curve a b H)
    (rate W : ℝ → ℝ) {μ C X F₀ : ℝ} (hμ : 0 ≤ μ)
    (hW : ∀ t, 0 < W t) (hdW : ∀ t, HasDerivAt W (rate t * W t) t)
    (henergy : ∀ t : Icc a b, ∀ x : H, ⟪x, A t x⟫_ℝ ≤ (rate t + μ) * ‖x‖ ^ 2)
    (hC : Real.exp (μ * (b - a)) ≤ C)
    (hx₀ : ‖x₀‖ ≤ X * W a) (hf : ∀ t : Icc a b, ‖f t‖ ≤ F₀ * W t)
    (t : Icc a b) :
    ‖solution hab A x₀ f t‖ ≤ C * (X + (b - a) * F₀) * W t := by
  -- Both amplitudes are nonnegative: they bound norms against the positive weight at `a`.
  have hX : 0 ≤ X := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hx₀) (hW a)
  have hF : 0 ≤ F₀ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf ⟨a, le_rfl, hab⟩)) (hW a)
  let u : Curve a b H := solution hab A x₀ f
  have hode (s : ℝ) (hs : s ∈ Ico a b) :
      HasDerivWithinAt (extend hab u)
        (extend hab A s (extend hab u s) + extend hab f s) (Ici s) s := by
    have hscc := Ico_subset_Icc_self hs
    have hh := (solution_hasDerivWithinAt hab A x₀ f ⟨s, hscc⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)
    simpa only [u, ParametricODE.extend, projIcc_of_mem hab hscc] using hh
  have he (s : ℝ) (hs : s ∈ Ico a b) (x : H) :
      ⟪x, extend hab A s x⟫_ℝ ≤ (rate s + μ) * ‖x‖ ^ 2 := by
    simpa only [ParametricODE.extend, projIcc_of_mem hab (Ico_subset_Icc_self hs)]
      using henergy ⟨s, Ico_subset_Icc_self hs⟩ x
  have hcW : Continuous W := continuous_iff_continuousAt.mpr fun s ↦ (hdW s).continuousAt
  have hbase := PDE.Analysis.Evolution.norm_le_envelope_mul_integral (extend hab A) rate W hμ
    (fun s _ ↦ hW s) hcW.continuousOn (fun s _ ↦ (hdW s).hasDerivWithinAt)
    (continuous_extend hab u).continuousOn (continuous_extend hab f).continuousOn hode he
  have hua : extend hab u a = x₀ := by
    simpa only [ParametricODE.extend, projIcc_of_mem hab (show a ∈ Icc a b from ⟨le_rfl, hab⟩)]
      using solution_initial hab A x₀ f
  have hstart : ‖extend hab u a‖ / W a ≤ X := by
    rw [hua]
    exact (div_le_iff₀ (hW a)).mpr hx₀
  have hcq : Continuous (fun s ↦ ‖extend hab f s‖ / W s) :=
    (continuous_extend hab f).norm.div hcW (fun s ↦ ne_of_gt (hW s))
  have hint : (∫ s in a..(t : ℝ), ‖extend hab f s‖ / W s) ≤ (b - a) * F₀ := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) t.property.1
      (hcq.intervalIntegrable a t) (continuous_const.intervalIntegrable a t)
      (show ∀ s ∈ Icc a (t : ℝ), ‖extend hab f s‖ / W s ≤ F₀ from by
        intro s hs
        have hscc : s ∈ Icc a b := ⟨hs.1, hs.2.trans t.property.2⟩
        apply (div_le_iff₀ (hW s)).mpr
        simpa only [ParametricODE.extend, projIcc_of_mem hab hscc] using hf ⟨s, hscc⟩)
    calc
      _ ≤ ((t : ℝ) - a) * F₀ := by
        simpa only [intervalIntegral.integral_const, smul_eq_mul] using hm
      _ ≤ (b - a) * F₀ := mul_le_mul_of_nonneg_right (sub_le_sub_right t.property.2 a) hF
  have hExp : Real.exp (μ * ((t : ℝ) - a)) ≤ C :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 a) hμ)).trans hC
  have hnonneg : 0 ≤ X + (b - a) * F₀ := add_nonneg hX (mul_nonneg (sub_nonneg.mpr hab) hF)
  calc
    ‖solution hab A x₀ f t‖ ≤ Real.exp (μ * ((t : ℝ) - a)) * W t *
        (‖extend hab u a‖ / W a + ∫ s in a..(t : ℝ), ‖extend hab f s‖ / W s) := by
      simpa only [extend_coe, u] using hbase t t.property
    _ ≤ Real.exp (μ * ((t : ℝ) - a)) * W t * (X + (b - a) * F₀) :=
      mul_le_mul_of_nonneg_left (add_le_add hstart hint)
        (mul_nonneg (Real.exp_pos _).le (hW t).le)
    _ ≤ C * W t * (X + (b - a) * F₀) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hExp (hW t).le) hnonneg
    _ = C * (X + (b - a) * F₀) * W t := by ring

/-- A finite-order weighted estimate for every mixed parameter jet.
Only input jets are bounded in the hypotheses. The factor multiplying each
successive derivative is polynomial in the slot length and coefficient bound. -/
private theorem norm_jet_solution_le (hab : a ≤ b) {U : Set P} (hU : IsOpen U)
    (A : P → Coefficient a b H) (x₀ : P → H) (f : P → Curve a b H)
    (hA : ContDiffOn ℝ ∞ A U) (hx₀ : ContDiffOn ℝ ∞ x₀ U)
    (hf : ContDiffOn ℝ ∞ f U) {p : P} (hp : p ∈ U)
    (rate W : ℝ → ℝ) {μ C M X F₀ : ℝ} (hμ : 0 ≤ μ)
    (hW : ∀ t, 0 < W t) (hdW : ∀ t, HasDerivAt W (rate t * W t) t)
    (henergy : ∀ t : Icc a b, ∀ x : H, ⟪x, A p t x⟫_ℝ ≤ (rate t + μ) * ‖x‖ ^ 2)
    (hC : Real.exp (μ * (b - a)) ≤ C) (hM : 0 ≤ M) (hX : 0 ≤ X) (hF : 0 ≤ F₀)
    (N : ℕ)
    (hAj : ∀ l : List P, l.length ≤ N → UnitWord l → ∀ t : Icc a b, ‖jet A l p t‖ ≤ M)
    (hxj : ∀ l : List P, l.length ≤ N → UnitWord l → ‖jet x₀ l p‖ ≤ X * W a)
    (hfj : ∀ l : List P, l.length ≤ N → UnitWord l → ∀ t : Icc a b,
      ‖jet f l p t‖ ≤ F₀ * W t)
    (l : List P) (hlN : l.length ≤ N) (hl : UnitWord l) (t : Icc a b) :
    ‖jet (fun q ↦ solution hab (A q) (x₀ q) (f q)) l p t‖ ≤
      C * (X + (b - a) * F₀) * (1 + C * (b - a) * ((2 : ℝ) ^ N * M)) ^ l.length * W t := by
  let u : P → Curve a b H := fun q ↦ solution hab (A q) (x₀ q) (f q)
  let L := b - a
  let B₀ := C * (X + L * F₀)
  let K := (2 : ℝ) ^ N * M
  let Q := 1 + C * L * K
  have hL : 0 ≤ L := sub_nonneg.mpr hab
  have hC0 : 0 ≤ C := (Real.exp_pos _).le.trans hC
  have hB : 0 ≤ B₀ := mul_nonneg hC0 (add_nonneg hX (mul_nonneg hL hF))
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg (by norm_num) _) hM
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (mul_nonneg (mul_nonneg hC0 hL) hK)
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  have hbound : ∀ n : ℕ, n ≤ N → ∀ k : List P, k.length = n → UnitWord k →
      ∀ s : Icc a b, ‖jet u k p s‖ ≤ B₀ * Q ^ n * W s := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn k hk hku s
      cases n with
      | zero =>
        have hk0 : k = [] := List.length_eq_zero_iff.mp hk
        subst k
        have hh := norm_solution_le_envelope hab (A p) (x₀ p) (f p) rate W hμ hW hdW
          henergy hC (hxj [] (by simp) unitWord_nil)
          (hfj [] (by simp) unitWord_nil) s
        simpa only [jet_nil, pow_zero, mul_one, B₀, L, u] using hh
      | succ n =>
        have hlower (r : List P) (hr : r.length < k.length) (hru : UnitWord r)
            (z : Icc a b) : ‖jet u r p z‖ ≤ B₀ * Q ^ n * W z := by
          have hrn : r.length ≤ n := by omega
          have hhi := ih r.length (by omega) (hrn.trans (Nat.le_of_succ_le hn)) r rfl hru z
          exact hhi.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hrn) hB) (hW z).le)
        have hforce (z : Icc a b) :
            ‖jetSource A f u k p z‖ ≤ (F₀ + K * B₀ * Q ^ n) * W z := by
          have hjA (r : List P) (hr : r.length ≤ k.length) (hru : UnitWord r) :
              ‖jet A r p z‖ ≤ M := hAj r (by omega) hru z
          have hcross := norm_crossJet_le A u k p z hM
            (mul_nonneg (mul_nonneg hB (pow_nonneg hQ0 _)) (hW z).le)
            hjA (fun r hr hru ↦ hlower r hr hru z) hku
          have hpow : (2 : ℝ) ^ k.length ≤ (2 : ℝ) ^ N :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          calc
            ‖jetSource A f u k p z‖ ≤ ‖jet f k p z‖ + ‖crossJet A u k p z‖ := norm_add_le _ _
            _ ≤ F₀ * W z + (2 : ℝ) ^ k.length * M * (B₀ * Q ^ n * W z) :=
              add_le_add (hfj k (by omega) hku z) hcross
            _ ≤ F₀ * W z + (2 : ℝ) ^ N * M * (B₀ * Q ^ n * W z) := by
              exact add_le_add_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hpow hM)
                (mul_nonneg (mul_nonneg hB (pow_nonneg hQ0 _)) (hW z).le)) _
            _ = (F₀ + K * B₀ * Q ^ n) * W z := by dsimp [K]; ring
        have hh := norm_solution_le_envelope hab (A p) (jet x₀ k p) (jetSource A f u k p)
          rate W hμ hW hdW henergy hC (hxj k (by omega) hku) hforce s
        have hBpow : B₀ ≤ B₀ * Q ^ n := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hQ) hB
        have hamp : C * (X + L * (F₀ + K * B₀ * Q ^ n)) ≤ B₀ * Q ^ (n + 1) := by
          calc
            _ = B₀ + (C * L * K) * (B₀ * Q ^ n) := by dsimp [B₀]; ring
            _ ≤ B₀ * Q ^ n + (C * L * K) * (B₀ * Q ^ n) := add_le_add_left hBpow _
            _ = B₀ * Q ^ (n + 1) := by rw [pow_succ]; dsimp [Q]; ring
        calc
          ‖jet u k p s‖ = ‖solution hab (A p) (jet x₀ k p) (jetSource A f u k p) s‖ := by
            rw [jet_solution_eq_solution hab hU A x₀ f hA hx₀ hf k hp]
          _ ≤ C * (X + L * (F₀ + K * B₀ * Q ^ n)) * W s := hh
          _ ≤ B₀ * Q ^ (n + 1) * W s := mul_le_mul_of_nonneg_right hamp (hW s).le
  exact hbound l.length hlN l rfl hl t

/-- Explicit polynomial bookkeeping. The nonnegative factor `w` appears only
once and is therefore preserved by every fixed differentiation order. -/
private theorem amplitude_le_polynomial {S K w L : ℝ} (hS : 1 ≤ S) (hK : 1 ≤ K)
    (hw : 0 ≤ w) (hL : 0 ≤ L) (hLS : L ≤ K * S) (m N n : ℕ) :
    K * (w * K * S ^ m + L * (w * K * S ^ m)) *
        (1 + K * L * ((2 : ℝ) ^ N * (K * S ^ m))) ^ n ≤
      w * ((2 : ℝ) ^ (N + 1) * K ^ 3) ^ (n + 1) * S ^ ((m + 1) * (n + 1)) := by
  let T := S ^ (m + 1)
  let D := (2 : ℝ) ^ (N + 1) * K ^ 3
  let B := K * (w * K * S ^ m + L * (w * K * S ^ m))
  let Q := 1 + K * L * ((2 : ℝ) ^ N * (K * S ^ m))
  have hT : 1 ≤ T := one_le_pow₀ hS
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hKS : 1 ≤ K * S := one_le_mul_of_one_le_of_one_le hK hS
  have htwopow : (2 : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 ≤ N + 1 by omega)
  have hbase : B ≤ w * D * T := by
    calc
      B = (w * K ^ 2 * S ^ m) * (1 + L) := by dsimp [B]; ring
      _ ≤ (w * K ^ 2 * S ^ m) * (2 * K * S) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = w * (2 * K ^ 3) * T := by dsimp [T]; rw [pow_succ]; ring
      _ ≤ w * D * T := by dsimp [D]; gcongr
  have hprod : 1 ≤ (2 : ℝ) ^ N * K ^ 3 * T :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        (one_le_pow₀ hK)) hT
  have hstep : Q ≤ D * T := by
    calc
      Q ≤ 1 + K * (K * S) * ((2 : ℝ) ^ N * (K * S ^ m)) := by dsimp [Q]; gcongr
      _ = 1 + (2 : ℝ) ^ N * K ^ 3 * T := by dsimp [T]; rw [pow_succ]; ring
      _ ≤ 2 * ((2 : ℝ) ^ N * K ^ 3 * T) := by linarith
      _ = D * T := by dsimp [D]; rw [pow_succ]; ring
  calc
    B * Q ^ n ≤ (w * D * T) * (D * T) ^ n :=
      mul_le_mul hbase (pow_le_pow_left₀ hQ0 hstep n) (pow_nonneg hQ0 _) (by positivity)
    _ = w * D ^ (n + 1) * T ^ (n + 1) := by ring
    _ = w * D ^ (n + 1) * S ^ ((m + 1) * (n + 1)) := by dsimp [T]; rw [pow_mul]

end Weighted

section Joint

open ParametricODE SmoothPathFamily CompactSmoothFamily

universe u

variable {Q G : Type u} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {a b : ℝ}

/-- Directional path jets evaluate to the corresponding jets of the
jointly supplied coefficient or source at each time. -/
private theorem jet_pathFamily_apply (U : Set Q) (V : Set ℝ)
    (hU : IsOpen U) (hV : IsOpen V) (hI : Icc a b ⊆ V)
    (F : Q × ℝ → G) (hF : ContDiffOn ℝ ∞ F (U ×ˢ V))
    {p : Q} (hp : p ∈ U) (l : List Q) (t : Icc a b) :
    jet (family (Icc a b) F) l p t = jet (fun q ↦ F (q, t)) l p := by
  have hpath := contDiffOn_family_of_joint (Icc a b) U V hU hV hI F hF
  have heq : EqOn (fun q ↦ family (Icc a b) F q t) (fun q ↦ F (q, t)) U := by
    intro q hq
    exact family_apply (Icc a b) F q
      (slice_continuous (hF.continuousOn.mono (Set.prod_mono Subset.rfl hI)) hq) t
  exact (jet_clm hU hpath (ContinuousMap.evalCLM ℝ t) l hp).symm.trans (jet_congr hU heq l hp)

/-- For a unit word, the jet of a path family at time `t` is bounded by the full iterated derivative
of the time slice. -/
private theorem norm_jet_pathFamily_le (U : Set Q) (V : Set ℝ)
    (hU : IsOpen U) (hV : IsOpen V) (hI : Icc a b ⊆ V)
    (F : Q × ℝ → G) (hF : ContDiffOn ℝ ∞ F (U ×ˢ V))
    {p : Q} (hp : p ∈ U) (l : List Q) (hl : UnitWord l) (t : Icc a b) :
    ‖jet (family (Icc a b) F) l p t‖ ≤
      ‖iteratedFDeriv ℝ l.length (fun q ↦ F (q, t)) p‖ := by
  rw [jet_pathFamily_apply U V hU hV hI F hF hp l t]
  apply norm_jet_le_iteratedFDeriv hU _ l hp hl
  exact hF.comp (contDiffOn_id.prodMk contDiffOn_const) (fun q hq ↦ ⟨hq, hI t.property⟩)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Jointly smooth physical inputs with polynomial bounds on their
Fréchet jets give polynomially bounded jets of the ODE solution. The
bound is for the full multilinear norm at each time, retaining the envelope. -/
theorem norm_iteratedFDeriv_odeFamily_le_polynomial (hab : a ≤ b)
    (U : Set Q) (V : Set ℝ) (hU : IsOpen U) (hV : IsOpen V) (hI : Icc a b ⊆ V)
    (A : Q × ℝ → H →L[ℝ] H) (x₀ : Q → H) (f : Q × ℝ → H)
    (hA : ContDiffOn ℝ ∞ A (U ×ˢ V)) (hx₀ : ContDiffOn ℝ ∞ x₀ U)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) {p : Q} (hp : p ∈ U)
    (rate W : ℝ → ℝ) {μ S K w : ℝ} (hμ : 0 ≤ μ)
    (hW : ∀ t, 0 < W t) (hdW : ∀ t, HasDerivAt W (rate t * W t) t)
    (henergy : ∀ t : Icc a b, ∀ x : H, ⟪x, A (p, t) x⟫_ℝ ≤ (rate t + μ) * ‖x‖ ^ 2)
    (hC : Real.exp (μ * (b - a)) ≤ K) (hS : 1 ≤ S) (hK : 1 ≤ K) (hw : 0 ≤ w)
    (hslot : b - a ≤ K * S) (m N : ℕ)
    (hAj : ∀ j : ℕ, j ≤ N → ∀ t : Icc a b,
      ‖iteratedFDeriv ℝ j (fun q ↦ A (q, t)) p‖ ≤ K * S ^ m)
    (hxj : ∀ j : ℕ, j ≤ N → ‖iteratedFDeriv ℝ j x₀ p‖ ≤ w * K * S ^ m * W a)
    (hfj : ∀ j : ℕ, j ≤ N → ∀ t : Icc a b,
      ‖iteratedFDeriv ℝ j (fun q ↦ f (q, t)) p‖ ≤ w * K * S ^ m * W t)
    (n : ℕ) (hn : n ≤ N) (t : Icc a b) :
    ‖iteratedFDeriv ℝ n (fun q ↦ odeFamily hab A x₀ f q t) p‖ ≤
      w * ((2 : ℝ) ^ (N + 1) * K ^ 3) ^ (n + 1) * S ^ ((m + 1) * (n + 1)) * W t := by
  let u : Q → Curve a b H := odeFamily hab A x₀ f
  have hAc := contDiffOn_family_of_joint (Icc a b) U V hU hV hI A hA
  have hfc := contDiffOn_family_of_joint (Icc a b) U V hU hV hI f hf
  have hu : ContDiffOn ℝ ∞ u U := contDiffOn_odeFamily_of_joint hab U V hU hV hI A x₀ f hA hx₀ hf
  have hslice : ContDiffOn ℝ ∞ (fun q ↦ u q t) U :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := Curve a b H) (F := H)
      (ContinuousMap.evalCLM ℝ t)).comp_contDiffOn hu
  have he : ∀ z : Icc a b, ∀ x : H,
      ⟪x, family (Icc a b) A p z x⟫_ℝ ≤ (rate z + μ) * ‖x‖ ^ 2 := by
    intro z x
    rw [family_apply (Icc a b) A p
      (slice_continuous (hA.continuousOn.mono (Set.prod_mono Subset.rfl hI)) hp)]
    exact henergy z x
  have hAw (l : List Q) (hlN : l.length ≤ N) (hl : UnitWord l) (z : Icc a b) :
      ‖jet (family (Icc a b) A) l p z‖ ≤ K * S ^ m :=
    (norm_jet_pathFamily_le U V hU hV hI A hA hp l hl z).trans (hAj l.length hlN z)
  have hxw (l : List Q) (hlN : l.length ≤ N) (hl : UnitWord l) :
      ‖jet x₀ l p‖ ≤ w * K * S ^ m * W a :=
    (norm_jet_le_iteratedFDeriv hU hx₀ l hp hl).trans (hxj l.length hlN)
  have hfw (l : List Q) (hlN : l.length ≤ N) (hl : UnitWord l) (z : Icc a b) :
      ‖jet (family (Icc a b) f) l p z‖ ≤ w * K * S ^ m * W z :=
    (norm_jet_pathFamily_le U V hU hV hI f hf hp l hl z).trans (hfj l.length hlN z)
  have hWt : 0 ≤ W t := (hW t).le
  apply multilinear_norm_le_of_unit _ (by positivity)
  intro v hv
  let l := (List.ofFn v).reverse
  have hl : UnitWord l := by
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hz)
    exact hv i
  have hlen : l.length = n := by simp only [l, List.length_reverse, List.length_ofFn]
  have hbound := (norm_jet_solution_le hab hU (family (Icc a b) A) x₀ (family (Icc a b) f)
    hAc hx₀ hfc hp rate W hμ hW hdW he hC (by positivity) (by positivity) (by positivity) N
    hAw hxw hfw l (hlen.trans_le hn) hl t).trans <| mul_le_mul_of_nonneg_right
      (amplitude_le_polynomial hS hK hw (sub_nonneg.mpr hab) hslot m N l.length) hWt
  have heval : jet (fun q ↦ u q t) l p = jet u l p t :=
    jet_clm hU hu (ContinuousMap.evalCLM ℝ t) l hp
  have hderiv : jet (fun q ↦ u q t) l p = iteratedFDeriv ℝ n (fun q ↦ u q t) p v :=
    jet_ofFn_reverse hU hslice n v hp
  rw [← hderiv, heval]
  simp only [hlen] at hbound
  exact hbound

end Joint

end

end NavierStokes.WeightedODEJets
