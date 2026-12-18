/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Axis.Coefficients.Evaluation.Basic
public import NavierStokes.Profiles.Axis.Coefficients.Resolvent
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The nonlinear axis fixed point

The contraction in the proof of Proposition B.2. The `Controlled` structure records a map with
explicit bounds and Lipschitz constant on a norm ball, and is closed under sums, bounded linear
and bilinear maps, and pairing. The radially integrated nonlinear remainders `R₁`, `R₂`, which
the proof obtains by substituting (B.12) into (B.15), are built from these operations, so their
Lipschitz bounds are derived rather than assumed.

For large `Λ` the remainder carries the factor `1/(2Λ)`, and Banach's fixed point theorem gives
a coefficient pair `O(1/Λ)` close to the reference pair.

## Main definitions

* `Controlled`: a map with explicit bound and Lipschitz constant on a ball.
* `NaturalOperators`, `AxisData`: the operators and fixed coefficients of the problem.
* `naturalRemainder`: the radially integrated nonlinear remainders.
* `referencePair`: the pair about which the iteration is performed.

## Main results

* `exists_controlled_profiles`: for large `Λ` there is a fixed point `O(1/Λ)` close to the
  reference pair.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition B.2: the map `(Φ, u) ↦ (Φ₀ + (1 + T)⁻¹ J₂R₁/(2Λ), u₀ + J₁R₂/(2Λ))` and
  its fixed point at distance at most `C/Λ` from the center.
-/

public section

noncomputable section

namespace NavierStokes.AxisContraction

open Set Metric
open scoped NNReal ContDiff

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A function with explicit bounds on a fixed norm ball. -/
structure Controlled (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
    (R : ℝ) where
  /-- The underlying map. -/
  eval : E → F
  /-- A bound for the norm of `eval` on the ball of radius `R`. -/
  bound : ℝ
  /-- A Lipschitz constant of `eval` on the ball of radius `R`. -/
  lip : ℝ
  /-- The common norm bound is nonnegative. -/
  bound_nonneg : 0 ≤ bound
  /-- The common Lipschitz constant is nonnegative. -/
  lip_nonneg : 0 ≤ lip
  /-- The map is bounded by the prescribed constant on the closed norm ball. -/
  norm_le : ∀ x, ‖x‖ ≤ R → ‖eval x‖ ≤ bound
  /-- The map satisfies the prescribed Lipschitz estimate on the closed norm ball. -/
  sub_le : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
    ‖eval x - eval y‖ ≤ lip * ‖x - y‖

namespace Controlled

variable {R : ℝ}

/-- A constant map with a given bound and zero Lipschitz constant. -/
noncomputable def constBound (a : F) (B : ℝ) (hB : 0 ≤ B) (ha : ‖a‖ ≤ B) :
    Controlled E F R where
  eval := fun _ ↦ a
  bound := B
  lip := 0
  bound_nonneg := hB
  lip_nonneg := le_rfl
  norm_le := fun _ _ ↦ ha
  sub_le := by intro x y hx hy; simp

/-- A constant map, with bound `‖a‖` and zero Lipschitz constant. -/
noncomputable def const (a : F) : Controlled E F R :=
  constBound a ‖a‖ (norm_nonneg a) le_rfl

/-- The identity on the ball, with bound `R` and Lipschitz constant `1`. -/
protected noncomputable def id (hR : 0 ≤ R) : Controlled E E R where
  eval x := x
  bound := R
  lip := 1
  bound_nonneg := hR
  lip_nonneg := zero_le_one
  norm_le _ hx := hx
  sub_le _ _ _ _ := (one_mul _).ge

/-- The sum of two controlled maps; bounds and Lipschitz constants add. -/
noncomputable def add (f g : Controlled E F R) : Controlled E F R where
  eval := fun x ↦ f.eval x + g.eval x
  bound := f.bound + g.bound
  lip := f.lip + g.lip
  bound_nonneg := add_nonneg f.bound_nonneg g.bound_nonneg
  lip_nonneg := add_nonneg f.lip_nonneg g.lip_nonneg
  norm_le := by
    intro x hx
    exact (norm_add_le _ _).trans (add_le_add (f.norm_le x hx) (g.norm_le x hx))
  sub_le := by
    intro x y hx hy
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (f.sub_le x y hx hy) (g.sub_le x y hx hy))

/-- The negation of a controlled map. -/
noncomputable def neg (f : Controlled E F R) : Controlled E F R where
  eval := fun x ↦ -f.eval x
  bound := f.bound
  lip := f.lip
  bound_nonneg := f.bound_nonneg
  lip_nonneg := f.lip_nonneg
  norm_le := by intro x hx; simpa using f.norm_le x hx
  sub_le := by
    intro x y hx hy
    simpa only [neg_sub_neg, norm_sub_rev] using f.sub_le x y hx hy

/-- The difference of two controlled maps. -/
noncomputable def sub (f g : Controlled E F R) : Controlled E F R := add f (neg g)

/-- Scaling by a scalar of absolute value at most one keeps the same upper
bounds, making the final bounds uniform in the parameter inverse. -/
noncomputable def unitSmul (c : ℝ) (hc : |c| ≤ 1) (f : Controlled E F R) :
    Controlled E F R where
  eval := fun x ↦ c • f.eval x
  bound := f.bound
  lip := f.lip
  bound_nonneg := f.bound_nonneg
  lip_nonneg := f.lip_nonneg
  norm_le x hx := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (f.norm_le x hx)
  sub_le x y hx hy := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (f.sub_le x y hx hy)

/-- Composition with a bounded linear map; bounds scale by its operator norm. -/
noncomputable def linear (L : F →L[ℝ] G) (f : Controlled E F R) : Controlled E G R where
  eval := fun x ↦ L (f.eval x)
  bound := ‖L‖ * f.bound
  lip := ‖L‖ * f.lip
  bound_nonneg := mul_nonneg (norm_nonneg _) f.bound_nonneg
  lip_nonneg := mul_nonneg (norm_nonneg _) f.lip_nonneg
  norm_le := by
    intro x hx
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (f.norm_le x hx) (norm_nonneg _))
  sub_le := by
    intro x y hx hy
    rw [← L.map_sub]
    exact (L.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (f.sub_le x y hx hy) (norm_nonneg _)).trans_eq
        (mul_assoc _ _ _).symm)

/-- A bounded bilinear map applied to two controlled maps. -/
noncomputable def bilinear (B : F →L[ℝ] G →L[ℝ] H)
    (f : Controlled E F R) (g : Controlled E G R) : Controlled E H R where
  eval := fun x ↦ B (f.eval x) (g.eval x)
  bound := ‖B‖ * f.bound * g.bound
  lip := ‖B‖ * (f.lip * g.bound + f.bound * g.lip)
  bound_nonneg := mul_nonneg (mul_nonneg (norm_nonneg B) f.bound_nonneg) g.bound_nonneg
  lip_nonneg := mul_nonneg (norm_nonneg B)
    (add_nonneg (mul_nonneg f.lip_nonneg g.bound_nonneg)
      (mul_nonneg f.bound_nonneg g.lip_nonneg))
  norm_le := by
    intro x hx
    calc
      ‖B (f.eval x) (g.eval x)‖ ≤ ‖B‖ * ‖f.eval x‖ * ‖g.eval x‖ :=
        B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * f.bound * g.bound :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (f.norm_le x hx) (norm_nonneg B))
          (g.norm_le x hx) (norm_nonneg _)
          (mul_nonneg (norm_nonneg B) f.bound_nonneg)
  sub_le := by
    intro x y hx hy
    have hid : B (f.eval x) (g.eval x) - B (f.eval y) (g.eval y) =
        B (f.eval x - f.eval y) (g.eval x) +
          B (f.eval y) (g.eval x - g.eval y) := by norm_num
    rw [hid]
    calc
      ‖B (f.eval x - f.eval y) (g.eval x) +
          B (f.eval y) (g.eval x - g.eval y)‖ ≤
          ‖B (f.eval x - f.eval y) (g.eval x)‖ +
            ‖B (f.eval y) (g.eval x - g.eval y)‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖f.eval x - f.eval y‖ * ‖g.eval x‖ +
          ‖B‖ * ‖f.eval y‖ * ‖g.eval x - g.eval y‖ :=
        add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
      _ ≤ ‖B‖ * (f.lip * ‖x - y‖) * g.bound +
          ‖B‖ * f.bound * (g.lip * ‖x - y‖) :=
        add_le_add
          (mul_le_mul
            (mul_le_mul_of_nonneg_left (f.sub_le x y hx hy) (norm_nonneg B))
            (g.norm_le x hx) (norm_nonneg _)
            (mul_nonneg (norm_nonneg B) (mul_nonneg f.lip_nonneg (norm_nonneg _))))
          (mul_le_mul
            (mul_le_mul_of_nonneg_left (f.norm_le y hy) (norm_nonneg B))
            (g.sub_le x y hx hy) (norm_nonneg _)
            (mul_nonneg (norm_nonneg B) f.bound_nonneg))
      _ = (‖B‖ * (f.lip * g.bound + f.bound * g.lip)) * ‖x - y‖ := by ring

/-- The pair of two controlled maps, valued in the product. -/
noncomputable def pair (f : Controlled E F R) (g : Controlled E G R) : Controlled E (F × G) R where
  eval := fun x ↦ (f.eval x, g.eval x)
  bound := f.bound + g.bound
  lip := f.lip + g.lip
  bound_nonneg := add_nonneg f.bound_nonneg g.bound_nonneg
  lip_nonneg := add_nonneg f.lip_nonneg g.lip_nonneg
  norm_le := by
    intro x hx
    apply (norm_prod_le_iff).mpr
    exact ⟨(f.norm_le x hx).trans (le_add_of_nonneg_right g.bound_nonneg),
      (g.norm_le x hx).trans (le_add_of_nonneg_left f.bound_nonneg)⟩
  sub_le := by
    intro x y hx hy
    apply (norm_prod_le_iff).mpr
    constructor
    · exact (f.sub_le x y hx hy).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right g.lip_nonneg) (norm_nonneg _))
    · exact (g.sub_le x y hx hy).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left f.lip_nonneg) (norm_nonneg _))

end Controlled

/-- The complete-subset fixed point step used after constructing, rather
than assuming, the remainder's local estimates. -/
private theorem exists_fixedPoint_of_controlled [CompleteSpace E]
    (x₀ : E) (f : Controlled E E (‖x₀‖ + 1))
    (s : ℝ) (hs : 0 ≤ s) (hbound : s * f.bound ≤ 1)
    (hlip : s * f.lip ≤ 1 / 2) :
    ∃ x : E, ‖x - x₀‖ ≤ 1 ∧ x₀ + s • f.eval x = x ∧ ‖x - x₀‖ ≤ s * f.bound := by
  let F : E → E := fun x ↦ x₀ + s • f.eval x
  have hnorm {x : E} (hx : x ∈ closedBall x₀ 1) : ‖x‖ ≤ ‖x₀‖ + 1 := by
    have hxn : ‖x - x₀‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hx
    calc
      ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖x₀‖ := add_le_add_left hxn _
      _ = ‖x₀‖ + 1 := add_comm _ _
  have herr {x : E} (hx : x ∈ closedBall x₀ 1) :
      ‖F x - x₀‖ ≤ s * f.bound := by
    have heq : F x - x₀ = s • f.eval x := by dsimp [F]; abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (f.norm_le x (hnorm hx)) hs
  have hmaps : MapsTo F (closedBall x₀ 1) (closedBall x₀ 1) := by
    intro x hx
    simpa only [mem_closedBall, dist_eq_norm] using (herr hx).trans hbound
  have hdiff {x y : E} (hx : x ∈ closedBall x₀ 1) (hy : y ∈ closedBall x₀ 1) :
      ‖F x - F y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    have heq : F x - F y = s • (f.eval x - f.eval y) := by
      dsimp [F]
      rw [smul_sub]
      abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    calc
      s * ‖f.eval x - f.eval y‖ ≤ s * (f.lip * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (f.sub_le x y (hnorm hx) (hnorm hy)) hs
      _ = (s * f.lip) * ‖x - y‖ := (mul_assoc _ _ _).symm
      _ ≤ (1 / 2) * ‖x - y‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
  have hc : ContractingWith (1 / 2 : ℝ≥0)
      (hmaps.restrict F (closedBall x₀ 1) (closedBall x₀ 1)) := by
    refine ⟨one_half_lt_one, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (F x.val) (F y.val) ≤ (↑(1 / 2 : ℝ≥0) : ℝ) * dist x.val y.val
    simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      hdiff x.property y.property
  obtain ⟨x, hx, hfix, _, _⟩ :=
    ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hc
      (x := x₀) (by simp) (edist_ne_top _ _)
  exact ⟨x, by simpa only [mem_closedBall, dist_eq_norm] using hx, hfix,
    by simpa only [hfix.eq] using herr hx⟩

/-- Bounded coefficient operators. `coefficientOperators` instantiates them with the operators of
`AxisOperators`. The derivative operators occur only after their regular radial inverses. -/
structure NaturalOperators (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- Multiplication of coefficient functions. -/
  product : V →L[ℝ] V →L[ℝ] V
  /-- The radial average. -/
  average : V →L[ℝ] V
  /-- The radial primitive `I`. -/
  primitive : V →L[ℝ] V
  /-- The parameter derivative `∂η I` of the radial primitive. -/
  parameterPrimitive : V →L[ℝ] V
  /-- Multiplication by the radial variable `Y`. -/
  mulY : V →L[ℝ] V
  /-- The regular radial inverse `J₁`. -/
  j1 : V →L[ℝ] V
  /-- The regular radial inverse `J₂`. -/
  j2 : V →L[ℝ] V
  /-- The bilinear inverse `J₁ ((∂η f) g)`. -/
  param1 : V →L[ℝ] V →L[ℝ] V
  /-- The bilinear inverse `J₂ ((∂η f) g)`. -/
  param2 : V →L[ℝ] V →L[ℝ] V
  /-- The bilinear inverse `J₁ (f D_Y g)`. -/
  dot1 : V →L[ℝ] V →L[ℝ] V
  /-- The bilinear inverse `J₂ (f D_Y g)`. -/
  dot2 : V →L[ℝ] V →L[ℝ] V
  /-- The bilinear inverse `J₁ ((∂η f) D_Y g)`. -/
  mixed1 : V →L[ℝ] V →L[ℝ] V
  /-- The bilinear inverse `J₂ ((∂η f) D_Y g)`. -/
  mixed2 : V →L[ℝ] V →L[ℝ] V

/-- Fixed analytic coefficient data. In the paper all entries have
radial degree zero. The normalized gradient is ξ₀/Λ, independent of Λ. -/
structure AxisData (V : Type*) where
  /-- The amplitude exponent `A = 1/2 + h`. -/
  A : ℝ
  /-- The drift coefficient `D = 1/2 - h`. -/
  D : ℝ
  /-- The similarity parameter `h`. -/
  h : ℝ
  /-- The constant coefficient function `1`. -/
  one : V
  /-- The parameter coordinate `η` as a coefficient function. -/
  eta : V
  /-- The edge factor `d = 1 - η²`. -/
  d : V
  /-- The reciprocal `1 / L` of `L = 1 - 2hη²`. -/
  inverseL : V
  /-- The axial axis datum `U∗`. -/
  uStar : V
  /-- The parameter derivative `U∗'` of the axial datum. -/
  uStarEta : V
  /-- The coefficient `W∗` of (B.1). -/
  wStar : V
  /-- The transport coefficient `H∗` of (B.1). -/
  hStar : V
  /-- The normalized phase gradient `ξ₀ / Λ`. -/
  normalizedGradient : V
  /-- The angular source `Z∗` of (B.1). -/
  zStar : V

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The linear coefficient `W∗ + h - 2hηU∗` of the angular equation. -/
@[expose] def angularLinearCoefficient (O : NaturalOperators V) (d : AxisData V) : V :=
  d.wStar + d.h • d.one - (2 * d.h) • O.product d.eta d.uStar

/-- The quadratic coefficient `d ξ₀/Λ` of the angular equation. -/
@[expose] def angularQuadraticCoefficient (O : NaturalOperators V) (d : AxisData V) : V :=
  O.product d.d d.normalizedGradient

/-- The coefficient `2Dη` of the regular radial average. -/
@[expose] def averageCoefficient (d : AxisData V) : V := (2 * d.D) • d.eta

/-- The coefficient `2hη` of the slow parameter term. -/
@[expose] def angularSlowCoefficient (d : AxisData V) : V := (2 * d.h) • d.eta

/-- The linear coefficient `A - 4AηU∗ + dU∗'` of the axial equation. -/
@[expose] def axialLinearCoefficient (O : NaturalOperators V) (d : AxisData V) : V :=
  d.A • d.one - (4 * d.A) • O.product d.eta d.uStar + O.product d.d d.uStarEta

/-- The quadratic coefficient `2Aη` of the axial equation. -/
@[expose] def axialQuadraticCoefficient (d : AxisData V) : V := (2 * d.A) • d.eta

/-- The exact expanded, radially integrated nonlinear remainders.
The first component also includes the bounded angular resolvent.
Here t is Λ⁻¹ and a is φ*/C. -/
@[expose] def naturalRemainder (O : NaturalOperators V) (d : AxisData V)
    (S : V →L[ℝ] V) (t : ℝ) (a : V) (x : V × V) : V × V :=
  let φ := x.1
  let u := x.2
  let bu := O.average u
  let lin1 := O.j2 (O.product (angularLinearCoefficient O d) φ) +
    O.dot2 d.wStar φ + O.param2 φ d.hStar
  let quad1 := O.j2 (O.product (O.product (angularQuadraticCoefficient O d) u) φ)
  let slow1 := O.j2 (O.product
      (O.product (averageCoefficient d) bu + O.product (angularSlowCoefficient d) u) φ) +
    O.param2 bu (O.product d.d φ) +
    O.dot2 (O.product (averageCoefficient d) bu) φ +
    O.product d.d (O.mixed2 bu φ) -
    O.param2 φ (O.product d.d u)
  let lin2 := O.j1 (O.product (axialLinearCoefficient O d) u) +
    O.dot1 d.wStar u + O.param1 u d.hStar
  let slow2 := O.j1 (O.product (axialQuadraticCoefficient d) (O.product u u)) +
    O.dot1 (O.product (averageCoefficient d) bu) u +
    O.product d.d (O.mixed1 bu u) -
    O.param1 u (O.product d.d u)
  let source := O.product (O.product a a) (O.product φ φ)
  let pressure := O.j1
    (-O.product ((4 * d.A) • d.eta) (O.primitive source) +
      O.product d.d (O.parameterPrimitive source) -
      O.product ((2 : ℝ) • d.eta) (O.mulY source))
  (S (O.product d.inverseL (lin1 + quad1 - t • slow1)),
    O.product d.inverseL (lin2 - t • slow2 + pressure))

/-- The reference pair about which the nonlinear iteration is performed. -/
@[expose] def referencePair (O : NaturalOperators V) (d : AxisData V) (S : V →L[ℝ] V) : V × V :=
  (S d.one, -(1 / 2 : ℝ) • O.j1 (O.product d.inverseL d.zStar))

/-- Explicit propagation of local bounds through every term in the
integrated remainders. Its numerical fields do not depend on t or a,
only on the uniform upper bound M for the norm of a. -/
def controlledRemainder (O : NaturalOperators V) (d : AxisData V)
    (S : V →L[ℝ] V) (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (t : ℝ) (ht : |t| ≤ 1) (a : V) (ha : ‖a‖ ≤ M) :
    Controlled (V × V) (V × V) R :=
  let c : V → Controlled (V × V) V R := Controlled.const
  let mul := Controlled.bilinear O.product
  let add := Controlled.add
  let sub := Controlled.sub
  let φ := Controlled.linear (ContinuousLinearMap.fst ℝ V V) (Controlled.id hR)
  let u := Controlled.linear (ContinuousLinearMap.snd ℝ V V) (Controlled.id hR)
  let bu := Controlled.linear O.average u
  let j1 := Controlled.linear O.j1
  let j2 := Controlled.linear O.j2
  let p1 := Controlled.bilinear O.param1
  let p2 := Controlled.bilinear O.param2
  let q1 := Controlled.bilinear O.dot1
  let q2 := Controlled.bilinear O.dot2
  let m1 := Controlled.bilinear O.mixed1
  let m2 := Controlled.bilinear O.mixed2
  let lin1 := add
    (add (j2 (mul (c (angularLinearCoefficient O d)) φ)) (q2 (c d.wStar) φ))
    (p2 φ (c d.hStar))
  let quad1 := j2 (mul (mul (c (angularQuadraticCoefficient O d)) u) φ)
  let slow1 := sub
    (add
      (add
        (add
          (j2 (mul (add (mul (c (averageCoefficient d)) bu)
            (mul (c (angularSlowCoefficient d)) u)) φ))
          (p2 bu (mul (c d.d) φ)))
        (q2 (mul (c (averageCoefficient d)) bu) φ))
      (mul (c d.d) (m2 bu φ)))
    (p2 φ (mul (c d.d) u))
  let lin2 := add
    (add (j1 (mul (c (axialLinearCoefficient O d)) u)) (q1 (c d.wStar) u))
    (p1 u (c d.hStar))
  let slow2 := sub
    (add
      (add (j1 (mul (c (axialQuadraticCoefficient d)) (mul u u)))
        (q1 (mul (c (averageCoefficient d)) bu) u))
      (mul (c d.d) (m1 bu u)))
    (p1 u (mul (c d.d) u))
  let ac : Controlled (V × V) V R := Controlled.constBound a M hM ha
  let source := mul (mul ac ac) (mul φ φ)
  let pressure := j1 (sub
    (add
      (Controlled.neg (mul (c ((4 * d.A) • d.eta)) (Controlled.linear O.primitive source)))
      (mul (c d.d) (Controlled.linear O.parameterPrimitive source)))
    (mul (c ((2 : ℝ) • d.eta)) (Controlled.linear O.mulY source)))
  Controlled.pair
    (Controlled.linear S (mul (c d.inverseL)
      (sub (add lin1 quad1) (Controlled.unitSmul t ht slow1))))
    (mul (c d.inverseL) (add (sub lin2 (Controlled.unitSmul t ht slow2)) pressure))

/-- The controlled remainder evaluates to the natural remainder. -/
@[simp] private theorem controlledRemainder_eval (O : NaturalOperators V) (d : AxisData V)
    (S : V →L[ℝ] V) (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (t : ℝ) (ht : |t| ≤ 1) (a : V) (ha : ‖a‖ ≤ M) (x : V × V) :
    (controlledRemainder O d S R M hR hM t ht a ha).eval x =
      naturalRemainder O d S t a x := by
  simp only [controlledRemainder, naturalRemainder, Controlled.const, Controlled.constBound,
    Controlled.id, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Controlled.linear,
    Controlled.bilinear,
    Controlled.add, Controlled.sub, Controlled.neg, Controlled.unitSmul, Controlled.pair,
    sub_eq_add_neg]

/-- An explicit expression in the fixed operator norms, coefficient norms,
ball radius, and upper bound for the pressure amplitude. -/
def remainderBound (O : NaturalOperators V) (d : AxisData V)
    (S : V →L[ℝ] V) (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) : ℝ :=
  (controlledRemainder O d S R M hR hM 0 (by simp) 0 (by simpa using hM)).bound

/-- The Lipschitz constant of the controlled remainder on the ball of radius `R`. -/
def remainderLip (O : NaturalOperators V) (d : AxisData V)
    (S : V →L[ℝ] V) (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) : ℝ :=
  (controlledRemainder O d S R M hR hM 0 (by simp) 0 (by simpa using hM)).lip

/-- The remainder bound is nonnegative. -/
theorem remainderBound_nonneg (O : NaturalOperators V) (d : AxisData V)
    (S : V →L[ℝ] V) (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) :
    0 ≤ remainderBound O d S R M hR hM :=
  (controlledRemainder O d S R M hR hM 0 (by simp) 0 (by simpa using hM)).bound_nonneg

/-- The remainder Lipschitz constant is nonnegative. -/
private theorem remainderLip_nonneg (O : NaturalOperators V) (d : AxisData V)
    (S : V →L[ℝ] V) (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) :
    0 ≤ remainderLip O d S R M hR hM :=
  (controlledRemainder O d S R M hR hM 0 (by simp) 0 (by simpa using hM)).lip_nonneg

/-- A finite threshold depending only on fixed operator/coefficient data,
the reference pair, and the uniform norm bound M. In particular it does
not depend on the normalized amplitude a. -/
def contractionThreshold (O : NaturalOperators V) (d : AxisData V)
    (S : V →L[ℝ] V) (x₀ : V × V) (M : ℝ) (hM : 0 ≤ M) : ℝ :=
  1 + remainderBound O d S (‖x₀‖ + 1) M (by positivity) hM +
    remainderLip O d S (‖x₀‖ + 1) M (by positivity) hM

/-- Above the contraction threshold, the map `x ↦ x₀ + (2Λ)⁻¹ R(x)` has a fixed point in the unit
ball around `x₀`, within `O(Λ⁻¹)` of `x₀`. The bounds on the remainder `R` come from
`controlledRemainder`. -/
private theorem exists_natural_fixedPoint [CompleteSpace V]
    (O : NaturalOperators V) (d : AxisData V) (S : V →L[ℝ] V)
    (x₀ : V × V) (M : ℝ) (hM : 0 ≤ M)
    (Λ : ℝ) (hΛ : contractionThreshold O d S x₀ M hM ≤ Λ)
    (a : V) (ha : ‖a‖ ≤ M) :
    ∃ x : V × V, ‖x - x₀‖ ≤ 1 ∧
      x₀ + (1 / (2 * Λ)) • naturalRemainder O d S (1 / Λ) a x = x ∧
      ‖x - x₀‖ ≤ remainderBound O d S (‖x₀‖ + 1) M (by positivity) hM / (2 * Λ) := by
  let R := ‖x₀‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let B := remainderBound O d S R M hR hM
  let L := remainderLip O d S R M hR hM
  have hB : 0 ≤ B := remainderBound_nonneg O d S R M hR hM
  have hL : 0 ≤ L := remainderLip_nonneg O d S R M hR hM
  have htotal : 1 + B + L ≤ Λ := hΛ
  have hΛ1 : 1 ≤ Λ := by linarith
  have hΛpos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  have hden : 0 < 2 * Λ := by positivity
  have ht : |1 / Λ| ≤ 1 := by
    rw [abs_of_pos (one_div_pos.mpr hΛpos)]
    exact (div_le_one hΛpos).mpr hΛ1
  have hs : 0 ≤ 1 / (2 * Λ) := by positivity
  let f := controlledRemainder O d S R M hR hM (1 / Λ) ht a ha
  have hb : (1 / (2 * Λ)) * f.bound ≤ 1 := by
    change (1 / (2 * Λ)) * B ≤ 1
    rw [show (1 / (2 * Λ)) * B = B / (2 * Λ) by ring]
    apply (div_le_iff₀ hden).mpr
    linarith
  have hl : (1 / (2 * Λ)) * f.lip ≤ 1 / 2 := by
    change (1 / (2 * Λ)) * L ≤ 1 / 2
    rw [show (1 / (2 * Λ)) * L = L / (2 * Λ) by ring]
    apply (div_le_iff₀ hden).mpr
    linarith
  obtain ⟨x, hx, hfixed, herr⟩ :=
    exists_fixedPoint_of_controlled x₀ f (1 / (2 * Λ)) hs hb hl
  refine ⟨x, hx, ?_, ?_⟩
  · simpa only [f, controlledRemainder_eval] using hfixed
  · change ‖x - x₀‖ ≤ B / (2 * Λ)
    change ‖x - x₀‖ ≤ (1 / (2 * Λ)) * B at herr
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using herr

/-- Undoing the angular resolvent turns the fixed point into the
two integrated natural equations. The only extra hypothesis is the
resolvent identity, independently proved in AxisResolvent. -/
private theorem fixedPoint_integrated_equations (O : NaturalOperators V) (d : AxisData V)
    (S Q : V →L[ℝ] V) (hS : ∀ y : V, S y + Q (S y) = y)
    (t s : ℝ) (a : V) (x : V × V)
    (hfixed : referencePair O d S + s • naturalRemainder O d S t a x = x) :
    x.1 + Q x.1 =
        d.one + s • (naturalRemainder O d (ContinuousLinearMap.id ℝ V) t a x).1 ∧
      x.2 = -(1 / 2 : ℝ) • O.j1 (O.product d.inverseL d.zStar) +
        s • (naturalRemainder O d (ContinuousLinearMap.id ℝ V) t a x).2 := by
  have hφ := congrArg Prod.fst hfixed
  have hu := congrArg Prod.snd hfixed
  change S d.one + s • S (naturalRemainder O d (ContinuousLinearMap.id ℝ V) t a x).1 = x.1 at hφ
  change -(1 / 2 : ℝ) • O.j1 (O.product d.inverseL d.zStar) +
    s • (naturalRemainder O d (ContinuousLinearMap.id ℝ V) t a x).2 = x.2 at hu
  constructor
  · have hlin : S (d.one +
        s • (naturalRemainder O d (ContinuousLinearMap.id ℝ V) t a x).1) = x.1 := by cas
    have h := hS (d.one +
      s • (naturalRemainder O d (ContinuousLinearMap.id ℝ V) t a x).1)
    rwa [hlin] at h
  · exact hu.symm

/-- The coefficient fixed-point error controls mixed derivatives
of the evaluated functions, uniformly on every smaller radial interval. -/
theorem evaluated_mixed_error (I : AxisCoefficientSpace.Window)
    {ε R : ℝ} (hε : 0 < ε) (hR : 1 ≤ R) (hR20 : R < 20)
    (A B : AxisCoefficientSpace.AxisSpace I ε) (K : ℝ) (hK : ‖A - B‖ ≤ K)
    (k m : ℕ) {Y η : ℝ} (hY : |Y| ≤ R) (hη : η ∈ Ioo I.left I.right) :
    ‖iteratedDeriv m
        (fun z ↦ iteratedDeriv k (fun y ↦ AxisEvaluation.profile I ε A (y, z)) Y) η -
      iteratedDeriv m
        (fun z ↦ iteratedDeriv k (fun y ↦ AxisEvaluation.profile I ε B (y, z)) Y) η‖ ≤
        AxisEvaluation.jetBound ε R k m * K := by
  have hY20 : Y ∈ Ioo (-20 : ℝ) 20 := abs_lt.mp (hY.trans_lt hR20)
  rw [AxisEvaluation.mixed_derivative_profile I hε A k m hY20 hη,
    AxisEvaluation.mixed_derivative_profile I hε B k m hY20 hη]
  change ‖AxisEvaluation.mixedSeries I ε A k m (Y, η) -
    AxisEvaluation.mixedSeries I ε B k m (Y, η)‖ ≤ _
  exact (AxisEvaluation.mixedSeries_sub_bound I hε hR hR20 A B k m hY).trans
    (mul_le_mul_of_nonneg_left hK (AxisEvaluation.jetBound_nonneg hε hR k m))

/-- Concrete instantiation by the coefficient product, radial
averages/inverses, and derivative composites constructed in AxisOperators. -/
@[expose] def coefficientOperators (I : AxisCoefficientSpace.Window) {ε : ℝ} (hε : 0 < ε) :
    NaturalOperators (AxisCoefficientSpace.AxisSpace I ε) where
  product := AxisOperators.product I hε
  average := AxisOperators.average I hε
  primitive := AxisOperators.primitive I hε
  parameterPrimitive := AxisOperators.parameterPrimitive I hε
  mulY := AxisOperators.mulY I hε
  j1 := AxisOperators.regularInverse I hε 1 (by norm_num)
  j2 := AxisOperators.regularInverse I hε 2 (by norm_num)
  param1 := AxisOperators.inverseParamProduct I hε 1 (by norm_num)
  param2 := AxisOperators.inverseParamProduct I hε 2 (by norm_num)
  dot1 := AxisOperators.inverseDotProduct I hε 1 (by norm_num)
  dot2 := AxisOperators.inverseDotProduct I hε 2 (by norm_num)
  mixed1 := AxisOperators.inverseMixed I hε 1 (by norm_num)
  mixed2 := AxisOperators.inverseMixed I hε 2 (by norm_num)

/-- For any axis data `d` and any angular resolvent `χ`, every `Λ` above some
threshold `Λ₀` and every forcing `a` with `‖a‖ ≤ M` admit a coefficient pair
`x` within `1` of the reference pair that solves the integrated natural
system, with error `O(1/Λ)` and smooth profiles on the strip. The data `d`
are arbitrary: nothing here ties them to a particular blow-up profile. -/
theorem exists_controlled_profiles
    (I : AxisCoefficientSpace.Window) {ε : ℝ} (hε : 0 < ε)
    (χ : AxisCoefficientSpace.AxisSpace I ε)
    (d : AxisData (AxisCoefficientSpace.AxisSpace I ε))
    (M : ℝ) (hM : 0 ≤ M) :
    let O := coefficientOperators I hε
    let S := AxisResolvent.naturalResolvent I hε χ
    let Q := AxisResolvent.naturalOperator I hε χ
    let x₀ := referencePair O d S
    ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ →
      ∀ a : AxisCoefficientSpace.AxisSpace I ε, ‖a‖ ≤ M →
      ∃ x : AxisCoefficientSpace.AxisSpace I ε × AxisCoefficientSpace.AxisSpace I ε,
        ‖x - x₀‖ ≤ 1 ∧
        ‖x - x₀‖ ≤ remainderBound O d S (‖x₀‖ + 1) M (by positivity) hM / (2 * Λ) ∧
        x.1 + Q x.1 = d.one + (1 / (2 * Λ)) •
          (naturalRemainder O d (ContinuousLinearMap.id ℝ _) (1 / Λ) a x).1 ∧
        x.2 = -(1 / 2 : ℝ) • O.j1 (O.product d.inverseL d.zStar) +
          (1 / (2 * Λ)) • (naturalRemainder O d (ContinuousLinearMap.id ℝ _) (1 / Λ) a x).2 ∧
        ContDiffOn ℝ ∞ (AxisEvaluation.profile I ε x.1) (AxisEvaluation.strip I 20) ∧
        ContDiffOn ℝ ∞ (AxisEvaluation.profile I ε x.2) (AxisEvaluation.strip I 20) := by
  intro O S Q x₀
  refine ⟨contractionThreshold O d S x₀ M hM, ?_, fun Λ hΛ a ha ↦ ?_⟩
  · have hb := remainderBound_nonneg O d S (‖x₀‖ + 1) M (by positivity) hM
    have hl := remainderLip_nonneg O d S (‖x₀‖ + 1) M (by positivity) hM
    unfold contractionThreshold
    linarith
  obtain ⟨x, hball, hfixed, herr⟩ := exists_natural_fixedPoint O d S x₀ M hM Λ hΛ a ha
  have heq := fixedPoint_integrated_equations (coefficientOperators I hε) d
    (AxisResolvent.naturalResolvent I hε χ) (AxisResolvent.naturalOperator I hε χ)
    (AxisResolvent.naturalResolvent_equation I hε χ) (1 / Λ) (1 / (2 * Λ)) a x hfixed
  exact ⟨x, hball, herr, heq.1, heq.2,
    AxisEvaluation.profile_smooth I hε x.1, AxisEvaluation.profile_smooth I hε x.2⟩

end NavierStokes.AxisContraction
