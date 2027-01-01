/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Stack
import BoussinesqWholePlane.Proof.Limit

/-!
# Summable increments and the limit on the material plane

Let `s : Start` and let `s.run i` be the `i`-th stage of the construction, living on a
parameter space `P_i` with physical embedding `ι_i : ℝ² → P_i`, and let `s.expiry` be the
supremum `S_*` of the starting times `s.stamp i = τ_i` of the shear cycles of the stages. This
module compares consecutive stages and passes
to the limit `i → ∞` for each of the seven scalar entries (`Piece`) of the material displacement,
velocity, acceleration and temperature.

The first half proves the summable estimate: for every `U < s.expiry` and every list `l` of
directions in the plane, the corresponding physical derivatives on `[0,U]` of the increment
between stages `i` and `i+1` have multiplier (`Mult`) and energy (`Energy`) bounds `2⁻ⁱ` at some
positive radius, for all large `i` (`Start.decay`). The second half restricts each stage to the
physical plane `p = ι_i y`, records for every `y` the path of `L²` classes and the path of
bounded continuous functions of all translates (`Converge.Record`, `Converge.Depicts`), and
shows that these records and all their derivatives in `y` converge, so that the limit is smooth
in `y` and still records the translates of a scalar field (`Converge.profile`).

## Main definitions

* `Start.layer`: the family of stages `s.run (n+1+k)` with the fixed early times `s.stamp (n+1)`.
* `Start.fee`: the summable majorant `2⁻ⁿ`.
* `Piece`, `State.component`, `State.delta`: the seven scalars of a stage and their increments.
* `Start.gap`, `Start.Decay`: derivatives of the increments on `[0,U]` and their `2⁻ⁱ` bounds.
* `Converge.jet`, `Converge.Geometric`, `Converge.SmoothSeq`: iterated directional derivatives
  and smooth sequences on the plane with geometrically summable increments of every order.
* `Converge.Record`, `Converge.View`, `Converge.Depicts`: the two representatives of all
  translates of a scalar field.
* `Converge.scalar`, `Converge.series`, `Converge.data`, `Converge.profile`: the stages on the
  physical plane, their records, the limit record and the limit scalar.

## Main results

* `Start.control`: the simultaneous phase control `Master` holds for every `Start.layer k`.
* `Start.decay`: the summable estimate described above.
* `Converge.SmoothSeq.limit`: a `SmoothSeq` has a smooth pointwise limit and its derivatives
  converge pointwise to the derivative of the limit.
* `Converge.series_smooth`: the records of the stages form a `SmoothSeq`.
* `Converge.represents`, `Converge.reg`, `Converge.point`, `Converge.slope`: the limit record
  depicts the smooth scalar `profile`, which is the limit in `C([0,T])` at each point of the
  stages and of their first directional derivatives.

This formalizes the companion subsections "Summable estimates for every fixed spatial order" and
"Taking the limit on the actual material plane" (pages 64 and 65).
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Scales Phase
variable {s : Start} {a : State s} {U : ℝ}

namespace Start
variable (s)

/-- The starting time `s.stamp (n+1) = τ_{n+1}` of the shear cycle of stage `s.run (n+1)` is
positive. -/
lemma stamp_pos (n : ℕ) : 0 < s.stamp (n+1) :=
  (s.run n).c.start.trans_lt (s.rising (Nat.lt_succ_self n))

/-- Look back a fixed number of insertions from each stage: the family over `s.horizon` whose
`n`-th member is the stage `s.run (n+1+k)`, at depth `k+1` above the reference index
`(s.run n).i`, with the early time `s.stamp (n+1)`, which is at most the starting time
`s.stamp (n+1+k)` of the shear cycle of that stage and at least `s.stamp 1 > 0`. -/
def layer (k : ℕ) : Phase.Family s s.horizon where
  a n := s.run (n+1+k)
  depth := k+1
  index n := by
    change (s.run (n+1+k)).i = (s.run n).i + (k+1)
    rw [s.indices,s.indices]
    omega
  early n := s.stamp (n+1)
  pos := ⟨s.stamp 1,s.stamp_pos 0,fun i => s.rising.monotone (Nat.succ_le_succ (Nat.zero_le i))⟩
  before n := s.rising.monotone (Nat.le_add_right _ _)

/-- The rate `p₀ = (101/100)·(6/5)` charged for one physical derivative: `rateBound` of the family
`s.layer 0`, an index-19 rate along `s.horizon` bounding the norms of the embeddings `ι`. -/
def baseRate := (s.layer 0).rateBound

/-- Every stage `s.run (i+1)` of the family `s.layer 0` has lifetime `T ≤ 1/8`. -/
lemma brief : (s.layer 0).Brief := fun i => (s.run i).slot.short

/-- For every `k` the family `s.layer k` admits the simultaneous phase control
`Master (s.layer k) s.baseRate`, with the same rate `s.baseRate` per physical derivative on the
early intervals for all `k`. Induction on `k`: `Family.base` for `k = 0`, then `Master.next`. -/
theorem control (k : ℕ) : Nonempty ((s.layer k).Master s.baseRate) := by
  induction k with
  | zero => exact ⟨Phase.Family.base s.brief⟩
  | succ k ih =>
    obtain ⟨w⟩ := ih
    exact ⟨w.next⟩

/-- For every list `l` of directions there is a depth `k` with
`-(6/5)·(6/5)^(k+1) + |l|·s.baseRate < 0`: the wavelength gain of the family `s.layer k`
outweighs the cost of `|l|` physical derivatives. This is the choice of `k` in the companion's
proof of the summable estimates. -/
lemma deep (l : List Plane) : ∃ k : ℕ,
    -(6/5)*(s.layer k).ratioAt 19 + l.length*s.baseRate < 0 := by
  obtain ⟨k,u⟩ := pow_unbounded_of_one_lt ((l.length:ℝ)*s.baseRate) (ratio_gt 19)
  have i := pow_pos (zero_lt_one.trans (ratio_gt 19)) k
  have t := le_mul_of_one_le_right (show 0≤(ratio 19)^k by exact i.le) (ratio_gt 19).le
  change ∃ k : ℕ, -(6/5)*(ratio 19)^(k+1) + l.length*s.baseRate < 0
  refine ⟨k,?_⟩
  rw [pow_succ]
  linarith

/-- The summable majorant `fee n = 2⁻ⁿ` used for the increments between consecutive stages. -/
def fee (n : ℕ) := (1/2:ℝ)^n
/-- `fee n = 2⁻ⁿ` is positive. -/
lemma fee_pos (n : ℕ) : 0<fee n := by unfold fee;positivity
/-- The sequence `fee n = 2⁻ⁿ` is summable. This is Mathlib's `summable_geometric_two`, stated
for the local name `fee`. -/
lemma fee_sum : Summable fee :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- A sequence of strictly negative rate is eventually below the majorant: if `f` has rate at
most `q < 0` at index 19 along `s.horizon` (`Cost s.horizon q f`), then for every fixed `k`,
`f i ≤ 2^(-(i+1+k))` for all large `i`. -/
lemma beats {f : ℕ → ℝ} {q : ℝ} (k : ℕ) (h : Cost s.horizon q f) (p : q<0) :
    ∀ᶠ i in atTop, f i ≤ fee (i+1+k) := by
  have d : Dimension s.horizon (fun i => i+1+k) := by
    refine ⟨1,1+k,Eventually.of_forall fun i => ?_⟩
    change i+1+k ≤ 1*(s.run i).i+(1+k)
    rw [s.indices]
    omega
  have j : Cost s.horizon 0 (fun i => (fee (i+1+k))⁻¹) :=
    (Growth.geometric s.horizon 2 (by decide : 0<19) d).transfer
      (Eventually.of_forall fun i => by simp [fee])
  exact h.compare j (by linarith) (Eventually.of_forall fun _ => fee_pos _)

end Start

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Scales Phase
variable {s : Start} {a : State s} {U : ℝ}

namespace Phase

/-- Removing a normalization on a prefix. Let `B` be a time prefix of the deck `D`, and suppose
the normalized family `(δ i)⁻¹ • f i` satisfies `Before B q true`, i.e. after restriction to the
prefix every list `l` of physical derivatives has energy-mode order `|l|·q`. If `δ` has rate at
most `e` (`Cost m e δ`) and never vanishes, then the derivatives along `l` of the restriction of
`f` itself have energy-mode order `e + |l|·q` on the prefix deck. -/
lemma Before.unscale {m : Horizon ℕ} {D : Deck m} {B : Prefix D}
    {f : D.Fn} {q e : ℝ} {δ : ℕ → ℝ}
    (h : Before B q true (fun i => (δ i)⁻¹ • f i)) (t : Cost m e δ)
    (v : ∀ i, δ i ≠ 0) (l : List Plane) :
    Order B.deck true (e+l.length*q) (derive B.deck l (B.trim f)) := by
  apply ((h l).smul t).congr
  filter_upwards [(h []).reg] with i j
  let g := B.trim (fun i => (δ i)⁻¹ • f i)
  have r : Reg (g i) := j
  have k : δ i • g i = B.trim f i := smul_inv_smul₀ (v i) (B.trim f i)
  change δ i • chain (B.deck.ι i) l (g i) = chain (B.deck.ι i) l (B.trim f i)
  rw [←chain_scale r,k]

/-- From a negative order to the bound `2⁻ʲ`. Let `D` be a deck over `s.horizon` and `f` a family
of smooth fields whose physical derivatives along `l` have energy-mode order `q < 0`
(`Order D true q (derive D l f)`). If `U ≤ D.T i` for all large `i`, then for all large `i` there
is a radius `r` such that the derivative along `l` of the restriction of `f i` to `[0,U]` has
`Mult` and `Energy` bounds with radius `r` and constant `fee (i+1+k) = 2^(-(i+1+k))`. -/
lemma Order.smaller {D : Deck s.horizon} {q : ℝ} {f : D.Fn} {l : List Plane}
    (h : Order D true q (Phase.derive D l f)) (g : ∀ i, Reg (f i)) (p : q<0) (k : ℕ)
    (t : ∀ᶠ i in atTop, U≤D.T i) :
    ∀ᶠ i in atTop, ∃ e : U≤D.T i, ∃ r : ℝ,
      Mult (D.ι i) r (Start.fee (i+1+k)) (chain (D.ι i) l (Fiber.cut e (f i))) ∧
      Energy (D.ι i) r (Start.fee (i+1+k)) (chain (D.ι i) l (Fiber.cut e (f i))) := by
  obtain ⟨r,v,_,a,d⟩ := h
  change ∀ᶠ i in atTop, _ at d
  filter_upwards [d,s.beats k a p,t] with i y b e
  refine ⟨e,?_⟩
  rw [chain_cut (g i)]
  exact ⟨r i,(y.mult.mono b).cut e,((y.en rfl).mono b).cut e⟩

end Phase

/-- Scalar components of the Lagrangian displacement, velocity,
acceleration and advected scalar. -/
inductive Piece
| d₁ | d₂ | v₁ | v₂ | a₁ | a₂ | temp
deriving DecidableEq

namespace Piece
variable {P : Type} {T : ℝ}
/-- The scalar field selected by a `Piece` from a temperature `θ : Field P T` and a body
`X : Body P T`: `d₁, d₂` are the two components of the displacement `X.1`, `v₁, v₂` those of the
velocity slot `X.2.1`, `a₁, a₂` those of the acceleration slot `X.2.2`, and `temp` is `θ`. -/
def read (h : Piece) (θ : Field P T) (X : Body P T) :=
  match h with
  | d₁ => X.1.1
  | d₂ => X.1.2
  | v₁ => X.2.1.1
  | v₂ => X.2.1.2
  | a₁ => X.2.2.1
  | a₂ => X.2.2.2
  | temp => θ
end Piece

namespace State
variable (a)
/-- The scalar entry `h` of the stage `a`: the field `h.read a.θ a.X` on `a.P × [0, a.T]`. -/
def component (h : Piece) := h.read a.θ a.X
/-- The increment of the entry `h` made by the insertion `a.add`, on the enlarged parameter
space `a.P × ℝ` and on `[0, a.endTime]`: the entry `h` of the next stage `a.add.child` minus the
entry of `a` restricted to `[0, a.endTime]` and lifted to be constant in the new variable. -/
def delta (h : Piece) : Field (a.P × ℝ) a.endTime :=
  (show Field (a.P × ℝ) a.endTime from a.add.child.component h) - up (cut a.valid (a.component h))

/-- Each of the seven scalar entries of a stage `a` has the `Energy` bound of radius
`previous a.i = H₁₈(i)⁻¹` and constant `scale 13 a.i = H₁₃(i)`, `i = a.i`, with respect to
`a.ι`; these are the bounds stored in `a.station.flow`. -/
lemma component_energy (h : Piece) : Energy a.ι (previous a.i) (Scales.scale 13 a.i)
    (a.component h) := by
  have x := a.station.flow
  cases h
  · exact x.energy.a.x
  · exact x.energy.a.y
  · exact x.energy.b.x
  · exact x.energy.b.y
  · exact x.energy.c.x
  · exact x.energy.c.y
  exact x.heat

/-- Each scalar entry `a.component h` of a stage is `C^∞` as a map `a.P → C([0, a.T], ℝ)`. -/
lemma component_reg (h : Piece) : Reg (a.component h) := (a.component_energy h).smooth
/-- Each increment `a.delta h` is `C^∞` as a map `a.P × ℝ → C([0, a.endTime], ℝ)`. -/
lemma delta_reg (h : Piece) : Reg (a.delta h) :=
  (a.add.child.component_reg h).sub ((a.component_reg h).cut _).up

end State

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Scales Phase
variable {s : Start} {a : State s} {U : ℝ}

namespace Phase.Family
variable {m : Horizon ℕ} {b : Family s m} {q : ℝ}
/-- The increments of the entry `h` along a family `b`: the family `i ↦ (b.a i).delta h`, viewed
on the deck of the child family `b.child` cut at its full times. -/
def change (b : Family s m) (h : Piece) : b.child.top.deck.Fn :=
  fun i => (b.a i).delta h

/-- Under the phase control `w : Master b q`, the increments of each entry `h` divided by the
wavelength, `(b.a i).wave⁻¹ • (b.a i).delta h`, belong in energy mode to the class
`w.next.cls b.child.top` of the child family on its full time intervals. The six entries of the
body come from `Master.move` and the temperature from `Master.heat`. -/
lemma Master.change (w : Master b q) (h : Piece) :
    InSpace (w.next.cls b.child.top) true
      (fun i => (b.a i).wave⁻¹ • b.change h i) := by
  cases h
  · exact w.move.a.x
  · exact w.move.a.y
  · exact w.move.b.x
  · exact w.move.b.y
  · exact w.move.c.x
  · exact w.move.c.y
  exact w.heat

/-- Early derivatives of the increments. Under `w : Master b q`, on the early prefix
`[0, b.early i]` of the child family and for every list `l` of directions, the physical
derivatives along `l` of the increments `(b.a i).delta h` have energy-mode order
`-(6/5)·λ₁₉^depth + |l|·q`, where `λ₁₉^depth = b.ratioAt 19`: each derivative costs the rate `q`,
and restoring the wavelength `(b.a i).wave` gains the first term (`Before.unscale`). -/
lemma Master.early (w : Master b q) (h : Piece) (l : List Plane) :
    let B := b.child.top.early
    Order B.deck true (-(6/5)*b.ratioAt 19 + l.length*q)
      (derive B.deck l (B.trim (b.change h))) :=
  (w.next.calm b.child.top (w.change h)).unscale b.wave
    (fun i => (b.a i).wave_pos.ne') l

end Phase.Family

namespace Start
variable (s)
/-- If `U < s.expiry` then `U ≤ (s.run i).endTime` for every stage `i`. -/
lemma endAt (t : U<s.expiry) (i : ℕ) : U ≤ (s.run i).endTime :=
  (t.trans (s.after i)).le

/-- If `U < s.expiry` then `U ≤ (s.run i).T`, the lifetime of stage `i`, for every `i`. -/
lemma within (t : U<s.expiry) (i : ℕ) : U ≤ (s.run i).T := (t.trans (s.spare i)).le

/-- For `U < s.expiry`, the physical derivative along the list `l`, taken with the embedding
`(s.run i).extension` of the plane in the enlarged parameter space `(s.run i).P × ℝ`, of the
increment `(s.run i).delta h` restricted to `[0,U]`. -/
def gap (t : U<s.expiry) (h : Piece) (l : List Plane) (i : ℕ) :=
  chain (s.run i).extension l (cut (s.endAt t i) ((s.run i).delta h))

/-- `s.Decay t h l i` says that the derivative `s.gap t h l i` of the increment from stage `i` to
stage `i+1` has, for some radius `r`, both a `Mult` and an `Energy` bound with radius `r` and
constant `fee i = 2⁻ⁱ`, with respect to the embedding `(s.run i).extension`. -/
def Decay (t : U<s.expiry) (h : Piece) (l : List Plane) (i : ℕ) :=
  ∃ r, Mult (s.run i).extension r (fee i) (s.gap t h l i) ∧
    Energy (s.run i).extension r (fee i) (s.gap t h l i)

/-- Reindexing an eventual statement: if `P (i+1+k)` holds for all large `i`, then `P i` holds
for all large `i`. -/
lemma after_shift {P : ℕ → Prop} {k : ℕ} (h : ∀ᶠ i in atTop, P (i+1+k)) :
    ∀ᶠ i in atTop, P i := by
  obtain ⟨n,v⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (n+1+k)] with i e
  simpa only [show i-(1+k)+1+k=i by omega] using v (i-(1+k)) (by omega)

/-- Summable estimates for every fixed spatial order. For every `U < s.expiry`, every entry `h`
and every list `l` of directions in the plane, `s.Decay t h l i` holds for all large `i`: on
`[0,U]` the physical derivatives along `l` of the increment from stage `i` to stage `i+1` have
multiplier and energy bounds `2⁻ⁱ` at some positive radius. The proof takes the depth `k` from
`Start.deep`, the control `Start.control k` and `Master.early`, and reindexes. This is the input
of `Converge.series_smooth`. -/
theorem decay (t : U<s.expiry) (h : Piece) (l : List Plane) :
    ∀ᶠ i in atTop, s.Decay t h l i := by
  obtain ⟨k,p⟩ := s.deep l
  obtain ⟨w⟩ := s.control k
  have e : ∀ᶠ i in atTop, U ≤ (s.layer k).child.top.early.deck.T i :=
    (s.covered t).mono fun i z => z.le.trans (s.rising.monotone (Nat.le_succ i))
  have u := (w.early h l).smaller (fun i =>
    ((s.run (i+1+k)).delta_reg h).cut _) p k e
  apply after_shift (k:=k)
  filter_upwards [u] with i y
  obtain ⟨_,v,a,b⟩ := y
  exact ⟨v,a,b⟩

end Start

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Converge
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : Plane → E} {u : ℕ → Plane → E}

/-- Iterated directional derivatives of a map `f : Plane → E` into a real normed space:
`jet [] f = f` and `jet (v :: l) f = column v (jet l f)`, so the last direction of the list is
applied first. -/
def jet (l : List Plane) (f : Plane → E) : Plane → E :=
  match l with
  | [] => f
  | v :: rest => column v (jet rest f)

/-- If `f : Plane → E` is `C^∞`, so is every iterated directional derivative `jet l f`. -/
lemma jet_smooth (a : ContDiff ℝ ∞ f) (l : List Plane) :
    ContDiff ℝ ∞ (jet l f) := by
  induction l with
  | nil => exact a
  | cons _ _ ih => exact column_smooth ih _

/-- Iterated directional derivatives commute with a continuous linear map `L : E → F`: for `f` of
class `C^∞`, `jet l (L ∘ f) = L ∘ jet l f`. -/
lemma jet_map (a : ContDiff ℝ ∞ f) (L : Hom E F) (l : List Plane) :
    jet l (⇑L ∘ f) = ⇑L ∘ jet l f := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [jet,ih,column_map (jet_smooth a _)];rfl

/-- Appending a direction at the end of the list differentiates first in that direction:
`jet (l ++ [v]) f = jet l (column v f)`. -/
lemma jet_snoc (l : List Plane) (v : Plane) (f : Plane → E) :
    jet (l++[v]) f = jet l (column v f) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.cons_append,jet,ih];rfl

/-- For `f` of class `C^∞`, the iterated derivative along `l` of the Fréchet derivative of `f`,
evaluated at the direction `v`, is the iterated derivative of `f` along `l ++ [v]`:
`jet l (fderiv ℝ f) x v = jet (l ++ [v]) f x`. -/
lemma jet_eval (a : ContDiff ℝ ∞ f) (l : List Plane) (v x : Plane) :
    jet l (fderiv ℝ f) x v = jet (l++[v]) f x := by
  have h := a.fderiv_right (m:=∞) (by simp)
  exact (congrFun (jet_map h (ContinuousLinearMap.apply ℝ E v) l).symm x).trans
    (congrFun (jet_snoc l v f).symm x)

/-- A continuous linear map `L` on the plane `ℝ × ℝ` (with the sup norm) has operator norm at
most `‖L ex‖ + ‖L ey‖`, where `ex = (1,0)` and `ey = (0,1)`. -/
lemma norm_linear (L : Hom Plane E) : ‖L‖ ≤ ‖L ex‖ + ‖L ey‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro x
  have e : x.1 • ex + x.2 • ey = x := by simp [ex,ey]
  calc
    ‖L x‖ = ‖x.1 • L ex + x.2 • L ey‖ := by rw [←map_smul,←map_smul,←map_add,e]
    _ ≤ ‖x.1 • L ex‖ + ‖x.2 • L ey‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul,norm_smul,add_mul,mul_comm ‖L ex‖,mul_comm ‖L ey‖]
      exact add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le x) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (norm_snd_le x) (norm_nonneg _))

/-- `Geometric u` says that the increments of the sequence `u i : Plane → E` are uniformly
dominated by a geometric sequence: for some constant `C`, for all large `i` and all `x`,
`‖u (i+1) x - u i x‖ ≤ C·2⁻ⁱ`. -/
def Geometric (u : ℕ → Plane → E) :=
  ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x, ‖u (i+1) x - u i x‖ ≤ C*Start.fee i

/-- A sequence of `C^∞` maps `u i : Plane → E` all of whose iterated directional derivatives have
geometrically dominated increments, uniformly on the plane. -/
structure SmoothSeq (u : ℕ → Plane → E) : Prop where
  /-- Every `u i` is of class `C^∞`. -/
  smooth : ∀ i, ContDiff ℝ ∞ (u i)
  /-- For every list `l` of directions the sequence `jet l (u i)` satisfies `Geometric`. -/
  decay : ∀ l, Geometric (fun i => jet l (u i))

/-- If `u` is a `SmoothSeq`, so is the sequence of Fréchet derivatives `fderiv ℝ (u i)`, with
values in the continuous linear maps `Plane → E`: the operator norm is bounded by the two
coordinate columns (`norm_linear`, `jet_eval`). -/
lemma SmoothSeq.next (h : SmoothSeq u) : SmoothSeq (fun i => fderiv ℝ (u i)) where
  smooth i := (h.smooth i).fderiv_right (by simp)
  decay l := by
    obtain ⟨A,a⟩ := h.decay (l++[ex])
    obtain ⟨B,b⟩ := h.decay (l++[ey])
    refine ⟨A+B,?_⟩
    filter_upwards [a,b] with i t k
    intro x
    apply (norm_linear _).trans
    simp only [sub_apply,jet_eval (h.smooth _),add_mul]
    exact add_le_add (t x) (k x)

end Converge

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Converge
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : Plane → E} {u : ℕ → Plane → E}

open BoussinesqWholePlane.Limit

omit [NormedSpace ℝ E] in
/-- A sequence `u i : Plane → E` with geometrically dominated increments (`Geometric u`) is
uniformly Cauchy on every set `S` of the plane. -/
lemma Geometric.cauchy (h : Geometric u) (S : Set Plane) : UniformCauchySeqOn u atTop S := by
  obtain ⟨C,v⟩ := h
  obtain ⟨N,p⟩ := eventually_atTop.mp v
  have a (n : ℕ) : 0 ≤ C*Start.fee n := by
    have w := (norm_nonneg _).trans (p N le_rfl 0)
    exact mul_nonneg (nonneg_of_mul_nonneg_left w (Start.fee_pos N)) (Start.fee_pos _).le
  have d (m n : ℕ) (k : N ≤ m) (q : m ≤ n) (x : Plane) :
      dist (u n x) (u m x) + 2*(C*Start.fee n) ≤ 2*(C*Start.fee m) := by
    induction n,q using Nat.le_induction with
    | base => rw [dist_self,zero_add]
    | succ n y ih =>
      have b := p n (k.trans y) x
      rw [←dist_eq_norm] at b
      have j : Start.fee (n+1) = Start.fee n*(1/2) := pow_succ _ _
      rw [j]
      linarith only [ih,b,dist_triangle (u (n+1) x) (u n x) (u m x)]
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε pos
  have t : Tendsto (fun n => 4*(C*Start.fee n)) atTop (𝓝 0) := by
    simpa only [mul_zero,Start.fee] using (half_zero C).const_mul 4
  obtain ⟨k,y,b⟩ := ((eventually_ge_atTop N).and (t.eventually (gt_mem_nhds pos))).exists
  refine ⟨k,fun m w n e x _ => ?_⟩
  have j := dist_triangle (u m x) (u k x) (u n x)
  rw [dist_comm (u k x) (u n x)] at j
  change 4*(C*Start.fee k) < ε at b
  linarith only [d k m y w x,d k n y e x,a n,a m,b,j]

/-- For a `SmoothSeq` `u`, the iterated Fréchet derivatives of every order `k` are uniformly
Cauchy on compact subsets of the plane (`Limit.jets univ u k`). -/
lemma SmoothSeq.jets (h : SmoothSeq u) (k : ℕ) :
    Limit.jets univ u k := by
  induction k generalizing E with
  | zero => exact fun S _ _ => (h.decay []).cauchy S
  | succ _ ih => exact ih h.next

variable [CompleteSpace E]

/-- Smooth limit of a `SmoothSeq`. If `E` is complete and `u` is a `SmoothSeq`, then the pointwise
limit `Limit.lim u` is `C^∞` on the plane, `u i x → Limit.lim u x` for every `x`, and
`fderiv ℝ (u i) x → fderiv ℝ (Limit.lim u) x` for every `x`. Obtained from `Limit.smooth_limit`
on the whole plane. -/
theorem SmoothSeq.limit (h : SmoothSeq u) :
    ContDiff ℝ ∞ (Limit.lim u) ∧
    (∀ x, Tendsto (fun i => u i x) atTop (𝓝 (Limit.lim u x))) ∧
    ∀ x, Tendsto (fun i => fderiv ℝ (u i) x) atTop (𝓝 (fderiv ℝ (Limit.lim u) x)) := by
  obtain ⟨a,b,c⟩ := smooth_limit isOpen_univ (fun i => (h.smooth i).contDiffOn) h.jets
  exact ⟨contDiffOn_univ.mp a,fun _ => b.tendsto_at (mem_univ _),
    fun _ => c.tendsto_at (mem_univ _)⟩

end Converge

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T r A : ℝ} {ι : Hom Plane P} {f : Field P T}
namespace Converge

/-- The Banach space `C([0,T]; L²(ℝ²)) × C([0,T]; C_b(ℝ²))` with the product (max) norm: a
time path of `L²` classes together with a time path of bounded continuous functions on the
plane. -/
abbrev Record (T : ℝ) := Path T H × Path T Coeff
/-- A map from the plane to `Record T`: for each point `y` a pair of time paths, meant to record
the translate by `y` of a scalar field as an `L²` class and as a bounded continuous function. -/
abbrev View (T : ℝ) := Plane → Record T
/-- A scalar field on the physical plane and the time interval `[0,T]`: a map
`ℝ² → C([0,T], ℝ)`, with value `a y t`. -/
abbrev Scalar (T : ℝ) := Field Plane T

/-- The identity of the plane, as the embedding of physical translations when the parameter
space is the plane itself. -/
def idP : Hom Plane Plane := ContinuousLinearMap.id ℝ _
/-- The first projection of `Record T`, onto the path of `L²` classes. -/
def toH : Hom (Record T) (Path T H) := ContinuousLinearMap.fst ℝ _ _
/-- The second projection of `Record T`, onto the path of bounded continuous functions. -/
def toC : Hom (Record T) (Path T Coeff) := ContinuousLinearMap.snd ℝ _ _
/-- Evaluation of the bounded continuous component at a point `x` of the plane: the continuous
linear map `Record T → C([0,T], ℝ)` sending `(u, w)` to `t ↦ w t x`. -/
def evaluateAt (x : Plane) : Hom (Record T) (Line T) := (look x).comp toC

variable {v w : View T} {a b : Scalar T}

/-- `Depicts v a` says that the view `v` records all translates of the scalar field `a` in both
of its entries: for every point `p` and time `t`, the `L²` class `(v p).1 t` is represented almost
everywhere by `x ↦ a (p+x) t`, and the bounded continuous function `(v p).2 t` equals it at
every `x`. -/
structure Depicts (v : View T) (a : Scalar T) : Prop where
  /-- For every `t` and `p` the `L²` class `(v p).1 t` agrees almost everywhere with
  `x ↦ a (p+x) t` (`Graph` for the identity embedding). -/
  square : Graph idP (⇑toH ∘ v) a
  /-- For every `p`, `t` and `x`, `(v p).2 t x = a (p+x) t` (`Layer` for the identity
  embedding). -/
  bounded : Layer idP (⇑toC ∘ v) a

namespace Depicts
/-- If `v` depicts `a`, evaluating the bounded component of `v p` at `x` gives the translated
value: `evaluateAt x (v p) = a (p+x)` in `C([0,T], ℝ)`. -/
lemma entry (h : Depicts v a) (p x : Plane) : evaluateAt x (v p) = a (p+x) :=
  ContinuousMap.ext fun t => h.bounded p t x

/-- The scalar field is recovered from a view depicting it by evaluation at the origin:
`evaluateAt 0 ∘ v = a`. -/
lemma recover (h : Depicts v a) : ⇑(evaluateAt 0) ∘ v = a := by
  funext p
  exact (h.entry p 0).trans (congrArg a (add_zero p))

/-- Two views depicting the same scalar field are equal. -/
lemma unique (h : Depicts v a) (k : Depicts w a) : v=w := by
  funext p
  refine Prod.ext (congrFun (h.square.unique k.square) p) ?_
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro x
  exact (h.bounded p t x).trans (k.bounded p t x).symm

/-- If `v` depicts `a` and `w` depicts `b`, then `v - w` depicts `a - b`. -/
lemma sub (h : Depicts v a) (k : Depicts w b) : Depicts (v-w) (a-b) := by
  refine ⟨h.square.sub k.square,?_⟩
  intro p t x
  exact congrArg₂ (· - ·) (h.bounded p t x) (k.bounded p t x)

/-- A scalar field depicted by a `C^∞` view is itself `C^∞` as a map `ℝ² → C([0,T], ℝ)`. -/
lemma smooth (h : Depicts v a) (e : ContDiff ℝ ∞ v) : Reg a :=
  h.recover ▸ (evaluateAt 0).contDiff.comp e

/-- Directional derivatives pass through the depiction: if the `C^∞` view `v` depicts `a`, then
`column x v` depicts `column x a` for every direction `x`. -/
lemma col (h : Depicts v a) (e : ContDiff ℝ ∞ v) (x : Plane) :
    Depicts (column x v) (column x a) := by
  constructor
  · have y := h.square.col (toH.contDiff.comp e) (h.smooth e) x
    rwa [column_map e] at y
  intro p t y
  have d : ⇑(evaluateAt y) ∘ v = fun p => a (p+y) := funext fun p => h.entry _ _
  have j := column_map e (evaluateAt y) x
  rw [d] at j
  have q : column x (fun p => a (p+y)) p = column x a (p+y) := by
    unfold column
    change fderiv ℝ (a ∘ fun z : Plane => id z+y) p x = _
    rw [(((h.smooth e).differentiable (by simp) (p+y)).hasFDerivAt.comp p
      ((hasFDerivAt_id p).add_const y)).fderiv]
    rfl
  exact congrArg (fun r : Line T => r t) ((congrFun j p).symm.trans q)

/-- If the `C^∞` view `v` depicts `a`, then for every list `l` of directions the iterated
derivative `jet l v` depicts `jet l a`. -/
lemma chain (h : Depicts v a) (e : ContDiff ℝ ∞ v) (l : List Plane) :
    Depicts (jet l v) (jet l a) := by
  induction l with
  | nil => exact h
  | cons x l ih => exact ih.col (jet_smooth e l) x

end Depicts
end Converge

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T r A : ℝ} {ι : Hom Plane P} {f : Field P T}
namespace Converge

/-- Restriction of a field on the parameter space `P` to the physical plane through the origin:
`physical ι f y = f (ι y)`. -/
def physical (ι : Hom Plane P) (f : Field P T) : Scalar T := f ∘ ι

/-- Chain rule on the physical plane: for a `C^∞` field `f` on `P`, the iterated derivative along
`l` of the restriction `physical ι f` is the restriction of the physical derivative
`Phase.chain ι l f` taken in the parameter space. -/
lemma jet_physical (u : Reg f) (ι : Hom Plane P) (l : List Plane) :
    jet l (physical ι f) = physical ι (Phase.chain ι l f) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [jet,ih]
    funext p
    have h := (Phase.chain_reg u ι l).differentiable (by simp)
    unfold column physical
    rw [((h (ι p)).hasFDerivAt.comp p ι.hasFDerivAt).fderiv]
    rfl

/-- If `f` represents the `L²`-valued family `u` (`Graph ι u f`) and `w` is its layer of bounded
continuous profiles (`Layer ι w f`), then the view `y ↦ (u (ι y), w (ι y))` depicts the
restriction `physical ι f`. -/
lemma depicts {u : P → Path T H} {w : P → Path T Coeff}
    (h : Graph ι u f) (k : Layer ι w f) :
    Depicts (fun p => (u (ι p),w (ι p))) (physical ι f) := by
  constructor
  · intro t p
    apply (h t (ι p)).trans
    filter_upwards with x
    change f (ι p+ι x) t = f (ι (p+x)) t
    rw [map_add]
  intro p t x
  exact (k (ι p) t x).trans (congrArg (fun q => f q t) (map_add ι p x).symm)

/-- A field with an `Energy` bound has a `C^∞` view depicting its restriction to the physical
plane: if `Energy ι r A f`, there is `u : View T` of class `C^∞` with
`Depicts u (physical ι f)`. -/
lemma energy_view (h : Energy ι r A f) :
    ∃ u : View T, ContDiff ℝ ∞ u ∧ Depicts u (physical ι f) := by
  obtain ⟨v,a,b⟩ := h.rep
  obtain ⟨w,c,d⟩ := (h.embed (half_pos h.rad) (half_lt_self h.rad) le_rfl).bound
  exact ⟨_,(a.smooth.comp ι.contDiff).prodMk (c.smooth.comp ι.contDiff),depicts b d⟩

/-- Norm of a view. If `v` depicts `physical ι f` and `f` has both the `Energy` and the `Mult`
bound with radius `r` and constant `A`, then `‖v p‖ ≤ A` in `Record T` for every `p`, i.e. both
the `L²` path and the bounded continuous path are bounded by `A` uniformly in time. -/
lemma view_norm {v : View T} (h : Depicts v (physical ι f))
    (a : Energy ι r A f) (b : Mult ι r A f) (p : Plane) : ‖v p‖ ≤ A := by
  obtain ⟨u,i,j⟩ := a.rep
  obtain ⟨w,k,l⟩ := b.bound
  rw [h.unique (depicts j l)]
  exact max_le (i.value _) (k.value _)

/-- The scalar field read off from a view at the origin: `values v y = evaluateAt 0 (v y)`,
i.e. `values v y t = (v y).2 t 0`. -/
def values (v : View T) : Scalar T := ⇑(evaluateAt 0) ∘ v

/-- Pointwise limits of depictions. If each view `u n` depicts some scalar field `b n` and
`u n x → v x` in `Record T` for every `x`, then the limit view `v` depicts `values v`. The `L²`
entry is identified through an almost everywhere convergent subsequence (`ae_limit`). -/
lemma Depicts.limit {u : ℕ → View T} {v : View T} {b : ℕ → Scalar T}
    (h : ∀ n, Depicts (u n) (b n)) (a : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (v x))) :
    Depicts v (values v) := by
  have e (x : Plane) (t : Time T) :
      Tendsto (fun i => b i x t) atTop (𝓝 (values v x t)) := by
    apply ((timeEval t).continuous.tendsto _ |>.comp
      (((evaluateAt 0).continuous.tendsto _).comp (a x))).congr'
    exact Eventually.of_forall fun n => congrArg (fun z : Line T => z t)
      (congrFun (h n).recover x)
  constructor
  · intro t p
    exact ae_limit (v:=fun n => (u n p).1 t)
      (((timeEval t).continuous.tendsto _).comp (a p).fst_nhds)
      (g:=fun n x => b n (p+x) t) (fun x => e (p+x) t)
      (fun n => (h n).square t p)
  intro p t x
  have w := (((timeEval t).continuous.tendsto _).comp
    (((evaluateAt x).continuous.tendsto _).comp (a p)))
  exact tendsto_nhds_unique w ((e (p+x) t).congr'
    (Eventually.of_forall fun i => (h i).bounded p t x |>.symm))

end Converge

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Phase
namespace Converge
variable {s : Start} {T : ℝ}

/-- The entry `h` of stage `i` on the physical plane and on `[0,T]`, for `T < s.expiry`:
`scalar t h i y = (s.run i).component h ((s.run i).ι y)` restricted to times in `[0,T]`. -/
def scalar (t : T<s.expiry) (h : Piece) (i : ℕ) : Scalar T :=
  physical (s.run i).ι (cut (s.within t i) ((s.run i).component h))

/-- For `T < s.expiry`, each `scalar t h i` is depicted by some `C^∞` view, by the `Energy` bound
of the entries (`State.component_energy`, `energy_view`). -/
lemma scalar_view (t : T<s.expiry) (h : Piece) (i : ℕ) :
    ∃ v, ContDiff ℝ ∞ v ∧ Depicts v (scalar t h i) :=
  energy_view (((s.run i).component_energy h).cut (s.within t i))

/-- A chosen `C^∞` view depicting `scalar t h i` (it is unique by `Depicts.unique`): the record
of stage `i` in the fixed Banach space `Record T`. -/
def series (t : T<s.expiry) (h : Piece) (i : ℕ) := (scalar_view t h i).choose
/-- The view `series t h i` is `C^∞`. -/
lemma smooth (t : T<s.expiry) (h : Piece) (i : ℕ) :
    ContDiff ℝ ∞ (series t h i) := (scalar_view t h i).choose_spec.1
/-- The view `series t h i` depicts the scalar `scalar t h i`. -/
lemma displays (t : T<s.expiry) (h : Piece) (i : ℕ) :
    Depicts (series t h i) (scalar t h i) := (scalar_view t h i).choose_spec.2

/-- For `C^∞` scalar fields `a`, `b` on the plane, `jet l (a - b) = jet l a - jet l b`. -/
lemma sub_jet {a b : Scalar T} (i : Reg a) (j : Reg b) (l : List Plane) :
    jet l (a-b) = jet l a - jet l b := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [jet,ih,col_sub _ (jet_smooth i _) (jet_smooth j _)]; rfl

/-- The difference of the iterated derivatives along `l` of the stages `i+1` and `i` on the
physical plane is the restriction, through the embedding `(s.run i).extension`, of the
derivative `s.gap t h l i` of the increment in the enlarged parameter space. -/
lemma gap (t : T<s.expiry) (h : Piece) (i : ℕ) (l : List Plane) :
    jet l (scalar t h (i+1)) - jet l (scalar t h i) =
      physical (s.run i).extension (s.gap t h l i) := by
  have y (n : ℕ) := (displays t h n).smooth (smooth t h n)
  rw [← sub_jet (y _) (y _),Start.gap,←jet_physical ((s.run i).delta_reg h |>.cut _)]
  rfl

/-- For `T < s.expiry` and every entry `h`, the records `series t h i` form a `SmoothSeq` in
`Record T`: each is `C^∞`, and for every list `l` of directions, for all large `i` and all `x`,
`‖jet l (series t h (i+1)) x - jet l (series t h i) x‖ ≤ 2⁻ⁱ`. This transfers the summable
estimate `Start.decay` to the fixed space through `gap` and `view_norm`. -/
theorem series_smooth (t : T<s.expiry) (h : Piece) : SmoothSeq (series t h) := by
  refine ⟨smooth t h,fun l => ⟨1,?_⟩⟩
  filter_upwards [s.decay t h l] with i d
  obtain ⟨_,a,b⟩ := d
  intro x
  rw [one_mul]
  have j (n : ℕ) := (displays t h n).chain (smooth t h n) l
  have u := (j (i+1)).sub (j i)
  rw [gap] at u
  exact view_norm u b a x

/-- The limit record: the pointwise limit `Limit.lim (series t h)` of the views of the stages,
for `T < s.expiry` and the entry `h`. -/
def data (t : T<s.expiry) (h : Piece) : View T := Limit.lim (series t h)
/-- The limiting scalar field of the entry `h` on the physical plane and on `[0,T]`,
`T < s.expiry`: the value at the origin of the bounded continuous entry of `data t h`. -/
def profile (t : T<s.expiry) (h : Piece) : Scalar T := values (data t h)

/-- The limit record `data t h` is `C^∞` as a map from the plane to `Record T`. -/
lemma data_smooth (t : T<s.expiry) (h : Piece) :
    ContDiff ℝ ∞ (data t h) := (series_smooth t h).limit.1
/-- For every `x`, `series t h i x → data t h x` in `Record T` as `i → ∞`. -/
lemma data_limit (t : T<s.expiry) (h : Piece) (x : Plane) :
    Tendsto (fun i => series t h i x) atTop (𝓝 (data t h x)) :=
  (series_smooth t h).limit.2.1 x
/-- For every `x`, the Fréchet derivatives `fderiv ℝ (series t h i) x` converge to
`fderiv ℝ (data t h) x` in operator norm as `i → ∞`. -/
lemma data_deriv (t : T<s.expiry) (h : Piece) (x : Plane) :
    Tendsto (fun i => (fderiv ℝ (series t h i) x : Hom Plane (Record T)))
      atTop (𝓝 (fderiv ℝ (data t h) x : Hom Plane (Record T))) :=
  (series_smooth t h).limit.2.2 x

/-- The limit record depicts the limit scalar: for `T < s.expiry`, both entries of `data t h`
record all translates of `profile t h`. -/
theorem represents (t : T<s.expiry) (h : Piece) : Depicts (data t h) (profile t h) :=
  Depicts.limit (displays t h) (data_limit t h)

/-- The limit scalar `profile t h` is `C^∞` as a map `ℝ² → C([0,T], ℝ)`. -/
lemma reg (t : T<s.expiry) (h : Piece) : Reg (profile t h) :=
  (represents t h).smooth (data_smooth t h)

/-- For `T < s.expiry` and every point `p` of the plane, `scalar t h i p → profile t h p` in
`C([0,T], ℝ)` as `i → ∞` (`Point`). -/
lemma point (t : T<s.expiry) (h : Piece) : Point (scalar t h) (profile t h) := by
  intro p
  apply (((evaluateAt 0).continuous.tendsto _).comp (data_limit t h p)).congr'
  exact Eventually.of_forall fun n => congrFun (displays t h n).recover p

/-- Evaluation of a linear map on the plane at a fixed direction.
Keeping the range abstract lets the normed-space instance supply normability. -/
def applyDirection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Plane) : Hom (Hom Plane E) E :=
  ContinuousLinearMap.apply ℝ E v

/-- For `T < s.expiry`, every direction `x` and every point `p`, the directional derivatives
`column x (scalar t h i) p` converge to `column x (profile t h) p` in `C([0,T], ℝ)` as
`i → ∞`. -/
lemma slope (t : T<s.expiry) (h : Piece) (x : Plane) :
    Point (fun n => column x (scalar t h n)) (column x (profile t h)) := by
  intro p
  have y := (applyDirection (Record T) x).continuous.tendsto _
    |>.comp (data_deriv t h p)
  rw [←congrFun (((represents t h).col (data_smooth t h) x).recover) p]
  apply (((evaluateAt 0).continuous.tendsto _).comp y).congr'
  exact Eventually.of_forall fun n =>
    congrFun (((displays t h n).col (smooth t h n) x).recover) p

end Converge

end
end BoussinesqWholePlane.Fiber
