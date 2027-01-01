/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Returns
import BoussinesqHalfPlane.Proof.AnchoredDeck

/-!
# Summable increments from classes of fields

Each stage adds two angles to the label space, the angle of the new wave and the angle of its mirror
image. `Phase.Window` describes classes of fields obtained from a first deck by repeated addition of
two angles, where each member of a new class is approximated, to every order, by the lift of an old
member plus packets that are negligible on an early time interval. `Window.calm` shows that on this
interval every spatial derivative costs only the frequency rate of the first deck, however many
angles were added.

`Start.Windows` states that at every depth such a class contains the seven increments of a stage
(displacement, velocity, acceleration, temperature) divided by the wavelength. It is a hypothesis in
this module; it follows from `Start.propagate` and `Start.singleStep`, proved later. Under it,
`Start.decay` bounds each fixed spatial derivative of the increment from stage `i` to stage `i+1` by
`2⁻ⁱ` for all large `i`, uniformly and in energy, on every interval `[0,U]` with `U` below the limit
time. `Start.close_rounds` reduces `Windows` to the iterates after finitely many Newton rounds, and
`Start.baseWindow` gives the class at depth zero.
-/

namespace BoussinesqWholePlane.Fiber.Phase

noncomputable section

open Scales Filter

variable {m : Horizon ℕ} {D : Deck m} {B : Prefix D} {C : Space D} {a b : ℝ}
    {η : Bool} {φ ψ : ℕ → Hom Plane ℝ}

/-- The family `f` is negligible on the prefix `B` in the mode `η`: its restriction to the shorter
time intervals `[0, B.U i]` has order `p` for every real `p`, however negative. The mode `η = true`
asks for energy and multiplier bounds, `η = false` for multiplier bounds only. -/
def Negligible (B : Prefix D) (η : Bool) (f : D.Fn) : Prop :=
  ∀ p, Order B.deck η p (B.trim f)

/-- The sum of two families that are negligible on the prefix `B` in the mode `η` is negligible on
`B` in the mode `η`. -/
lemma Negligible.add {f g : D.Fn} (u : Negligible B η f) (v : Negligible B η g) :
    Negligible B η (f+g) := fun p => (u p).add (v p)

/-- A local family for the cover `S` is negligible on the prefix `B`, in either mode, if the time
weight of `S` is negligible there (`Quiet B S`). -/
lemma Negligible.packet {S : Cover D} {f : D.Fn} (h : Local S f) (q : Quiet B S) :
    Negligible B η f := fun _ => h.quiet q _ _

/-- The deck `D` with two more angles: first the angle with covectors `φ i`, then the angle with
covectors `ψ i`. The label space at the index `i` is `(P i × ℝ) × ℝ`. -/
def double (D : Deck m) (φ ψ : ℕ → Hom Plane ℝ) := (D.push φ).push ψ

/-- The prefix `B` of the deck `D`, with the same terminal times, regarded as a prefix of the deck
`double D φ ψ` with two more angles. -/
def high (B : Prefix D) (φ ψ : ℕ → Hom Plane ℝ) : Prefix (double D φ ψ) :=
  (B.push φ).push ψ

/-- The lift of a family `f` on `D` to the deck with two more angles: at each index it is `((p, x),
y) ↦ f i p`, constant in both new angles. -/
def twice (D : Deck m) (φ ψ : ℕ → Hom Plane ℝ) (f : D.Fn) :
    (double D φ ψ).Fn := fun i => up (up (f i))

/-- The family `y` on the deck with two more angles is the lift `twice D φ ψ f` of a member `f` of
the old class `C`, in the version `η`, plus a family that is negligible on the prefix `high B φ ψ`
in the mode `η`. -/
def PacketSum (B : Prefix D) (C : Space D) (φ ψ : ℕ → Hom Plane ℝ)
    (η : Bool) (y : (double D φ ψ).Fn) :=
  ∃ f, InSpace C η f ∧ Negligible (high B φ ψ) η (y - twice D φ ψ f)

/-- Adding two angles does not change the derivative rate on a prefix. Suppose that the class `C` is
calm on `B` with rate `a`, that the translations of the deck with two more angles have some finite
rate `b`, and that every member of a class `C'` on that deck is approximated to every order by
families satisfying `PacketSum B C φ ψ η`. Then `C'` is calm on `high B φ ψ` with the same rate `a`.

The approximation error is requested at order `|l| a - |l| b`, so that differentiating it along the
list `l` at the cost `b` per derivative still leaves the order `|l| a`. -/
lemma Calm.pair (i : Calm B C a) (j : Frequency (double D φ ψ) b)
    {C' : Space (double D φ ψ)}
    (approx : ∀ ⦃η y⦄, InSpace C' η y →
      Approx (double D φ ψ) η (PacketSum B C φ ψ η) y) :
    Calm (high B φ ψ) C' a := by
  intro η y hy l
  let p := l.length*a-l.length*b
  obtain ⟨z,⟨g,hg,h⟩,t⟩ := approx hy p
  let v := twice D φ ψ g
  let W := high B φ ψ
  have w : Order W.deck η p (W.trim y-W.trim v) := by
    have u := (t.cut W.ht W.le).add (h p)
    change Order W.deck η p ((W.trim y-W.trim z)+(W.trim z-W.trim v)) at u
    rwa [sub_add_sub_cancel] at u
  have l₁ := w.derive (b:=b) j l
  have l₂ := ((i hg).up hg.order φ).up (hg.order.up φ) ψ l
  have hp : p+l.length*b=l.length*a := sub_add_cancel _ _
  rw [hp] at l₁
  refine (l₁.add l₂).congr ?_
  have ey := hy.order.cut W.ht W.le
  have ev := ((hg.order.up φ).up ψ).cut W.ht W.le
  filter_upwards [ey.reg,ev.reg] with x e o
  exact (congrArg (· + chain (W.deck.ι x) l (W.trim v x))
    (chain_sub e o (W.deck.ι x) l)).trans (sub_add_cancel _ _)

/-- Classes of fields reached from a first deck by finitely many additions of two angles, with the
rate `a` of the first deck recorded. The predicate `Window m a B C`, for a prefix `B` of a deck and
a class `C` on that deck, is generated by two rules.

The rule `base`: if the translations of the deck `D` have rate at most `a`, then the class of all
families of order zero on `D` is a window for every prefix `B`. The rule `step`: if `C` is a window
for `B`, if the deck with two more angles has some finite frequency rate `b`, and if every member of
a class `C'` on it is approximated to every order by the lift of a member of `C` plus a family
negligible on `B` (`PacketSum`), then `C'` is a window for the prefix `high B φ ψ`. The rate `b` may
differ from step to step and does not enter `a`. -/
inductive Window (m : Horizon ℕ) (a : ℝ) :
    ∀ {D : Deck m}, Prefix D → Space D → Prop
  | base {D : Deck m} (B : Prefix D) (j : Frequency D a) : Window m a B (whole D)
  | step {D : Deck m} {B : Prefix D} {C : Space D} {φ ψ : ℕ → Hom Plane ℝ}
      {b : ℝ} {C' : Space (double D φ ψ)}
      (prev : Window m a B C) (freq : Frequency (double D φ ψ) b)
      (split : ∀ ⦃η y⦄, InSpace C' η y →
        Approx (double D φ ψ) η (PacketSum B C φ ψ η) y) :
      Window m a (high B φ ψ) C'

/-- If `Window m a B C` holds, then on the prefix `B` every member of the class `C` satisfies the
derivative estimate with rate `a`: a list of `n` spatial derivatives of its restriction to `B` has
order `n a`. The rate is that of the first deck, for any number of added angles. The proof is by
induction, with `Calm.whole` at the base and `Calm.pair` at each step. -/
theorem Window.calm (h : Window m a B C) : Calm B C a := by
  induction h with
  | base t j => exact Calm.whole t j
  | step _ j w ih => exact ih.pair j w

end

end BoussinesqWholePlane.Fiber.Phase

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

open Scales Phase

variable {s : Start} {a : State s} {U : ℝ}

namespace Start

variable (s)

/-- The starting time of the shear cycle of stage `n+1` is positive. -/
lemma stamp_pos (n : ℕ) : 0 < s.stamp (n+1) :=
  (s.run n).c.start.trans_lt (s.rising (Nat.lt_succ_self n))

/-- A sequence `f` of negative rate `q` at index 19 is eventually below a geometric sequence: for
every fixed `k`, `f i ≤ 2^(-(i+1+k))` for all sufficiently large `i`. -/
lemma beats {f : ℕ → ℝ} {q : ℝ} (k : ℕ) (h : Cost s.horizon q f) (p : q<0) :
    ∀ᶠ i in atTop, f i ≤ Start.fee (i+1+k) := by
  have d : Dimension s.horizon (fun i => i+1+k) := by
    refine ⟨2,1+k,Eventually.of_forall fun i => ?_⟩
    change i+1+k ≤ 2*(s.run i).i+(1+k)
    rw [s.indices]
    omega
  have j : Cost s.horizon 0 (fun i => (Start.fee (i+1+k))⁻¹) :=
    (Growth.geometric s.horizon 2 (by decide : 0<19) d).transfer
      (Eventually.of_forall fun i => by simp [Start.fee])
  exact h.compare j (by linarith) (Eventually.of_forall fun _ => Start.fee_pos _)

end Start

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

open Scales Phase CompactRepair.Paired

variable {s : CompactRepair.Paired.Start} {U : ℝ}

namespace Phase

/-- Let `D` be a deck over the horizon of the start `s` and `f` a family of smooth fields whose
physical derivatives along the list `l` have energy-mode order `q < 0`. If `U ≤ D.T i` for all large
`i`, then for all large `i` there is a radius `r` for which the derivative along `l` of the
restriction of `f i` to `[0,U]` has multiplier and energy bounds of radius `r` and constant
`2^(-(i+1+k))`. Here `k` is any fixed natural number. -/
lemma Order.smaller_paired {D : Deck s.horizon} {q : ℝ} {f : D.Fn} {l : List Plane}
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

end

end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

open Scales Phase

variable {s : Start} {a : State s} {U : ℝ}

namespace State

variable (a)

/-- The entry `h` of the stage as a scalar field on its label space, on the full existence interval:
one of the two components of the displacement, of the velocity or of the acceleration, or the
temperature. -/
def component (h : Piece) := h.read a.θ a.X

/-- The increment of the entry `h` from the stage `a` to its child, on the time interval up to the
end of the shear cycle of `a`: the entry of the child minus the entry of `a`, restricted to this
interval and lifted so that it does not depend on the two new angles. -/
def delta (h : Piece) : Field ((a.P × ℝ) × ℝ) a.endTime :=
  (show Field ((a.P × ℝ) × ℝ) a.endTime from a.add.child.component h) - up
    (up (Fiber.cut a.valid (a.component h)))

/-- Every entry `h` of a stage of index `i` has an energy bound with radius `previous i` and
constant `scale 13 i`, with respect to the physical translations of the stage. -/
lemma component_energy (h : Piece) : Energy a.ι (previous a.i) (Scales.scale 13 a.i)
    (a.component h) := by
  have x := a.mat
  cases h
  · exact x.energy.a.x
  · exact x.energy.a.y
  · exact x.energy.b.x
  · exact x.energy.b.y
  · exact x.energy.c.x
  · exact x.energy.c.y
  exact x.heat

/-- Every entry of a stage is a smooth function of the label. -/
lemma component_reg (h : Piece) : Reg (a.component h) := (a.component_energy h).smooth

/-- The increment of every entry from a stage to its child is a smooth function of the label. -/
lemma delta_reg (h : Piece) : Reg (a.delta h) :=
  (a.add.child.component_reg h).sub ((a.component_reg h).cut _).up.up

end State

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

open Scales Phase

variable {s : Start} {a : State s} {U : ℝ}

namespace Start

variable (s)

/-- If `U` is less than the limit time `s.expiry`, then `U` is at most the end time of the shear
cycle of every stage `i`. -/
lemma endAt (t : U<s.expiry) (i : ℕ) : U ≤ (s.run i).endTime :=
  (t.trans (s.after i)).le

/-- If `U` is less than the limit time `s.expiry`, then `U` is at most the existence time `T` of
every stage `i`. -/
lemma within (t : U<s.expiry) (i : ℕ) : U ≤ (s.run i).T := (t.trans (s.spare i)).le

/-- For `U < s.expiry`, the iterated physical derivative along the list `l` of the increment from
stage `i` to stage `i+1` of the entry `h`, restricted to the time interval `[0,U]`. The derivatives
are taken along the physical translations of stage `i+1`. -/
def gap (t : U<s.expiry) (h : Piece) (l : List Plane) (i : ℕ) :=
  chain (s.run i).extension l (Fiber.cut (s.endAt t i) ((s.run i).delta h))

/-- The bound `2⁻ⁱ` for one derivative of one increment: for some radius `r`, the field `s.gap t h l
i` has both a multiplier bound and an energy bound of radius `r` and constant `2⁻ⁱ`, on `[0,U]` with
`U < s.expiry`. -/
def Decay (t : U<s.expiry) (h : Piece) (l : List Plane) (i : ℕ) :=
  ∃ r, Mult (s.run i).extension r (Start.fee i) (s.gap t h l i) ∧
    Energy (s.run i).extension r (Start.fee i) (s.gap t h l i)

/-- The stage with number `i+1+k` of the sequence. For fixed `k` it is the stage used at the index
`i` of the decks `stages k` and `atDepth k`; its shear cycle ends after the starting time of the
cycle of stage `i+1`. -/
def old (k i : ℕ) := s.run (i+1+k)

/-- The deck of depth `k` after the insertion: at the index `i` it consists of the label space,
translations and periods of the child of the stage `old k i = run (i+1+k)`, on the time interval up
to the end of the shear cycle of `old k i`. The mesh exponent is two more than that of `old k i`,
because an insertion adds two angles. The index along the horizon is that of stage `i`. -/
def stages (k : ℕ) : Deck s.horizon where
  P i := (s.old k i).add.child.P
  T i := (s.old k i).endTime
  ht i := (s.old k i).pos
  ι i := (s.old k i).extension
  Γ i := (s.old k i).add.child.Γ
  d i := (s.old k i).d+2
  dim := by
    refine ⟨2,2*(1+k)+2,Eventually.of_forall fun i => ?_⟩
    change (s.run (i+1+k)).d + 2 ≤ 2*(s.run i).i + (2*(1+k)+2)
    have v : (s.run (i+1+k)).d ≤ 2*(s.run (i+1+k)).i :=
      (s.run (i+1+k)).slot.depth_le
    rw [s.indices] at v
    rw [s.indices i]
    omega
  mesh i := (s.old k i).add.child.mat.mesh
  origin i := (s.old k i).add.child.origin

/-- This deck is anchored: the projection to the physical plane at the index `i` is the one carried
by the stage whose label space is used there, and the anchor property is part of the history of that
stage. -/
instance (k : ℕ) : (s.stages k).Anchored where
  proj i := (s.old k i).add.child.π
  isAnchor i := (s.old k i).add.child.hist.anchor

/-- The early time intervals on the deck `stages k`: at the index `i` the interval ends at the
starting time of the shear cycle of stage `i+1`, for every depth `k`. -/
def early (k : ℕ) : Prefix (s.stages k) where
  U i := s.stamp (i+1)
  ht := s.stamp_pos
  le i := (s.before (i+1) (i+1+k)).le

/-- The family of increments at depth `k`: at the index `i` it is the change of the entry `h` from
the stage `old k i` to its child. -/
def increment (k : ℕ) (h : Piece) : (s.stages k).Fn :=
  fun i => (s.old k i).delta h

/-- The increments at depth `k` divided by the wavelength of the inserted wave: at the index `i` it
is `μ⁻¹` times the increment of the entry `h` at the stage `old k i`, with `μ` the wavelength of
that stage. -/
def normalized (k : ℕ) (h : Piece) : (s.stages k).Fn :=
  fun i => (s.old k i).wave⁻¹ • s.increment k h i

/-- At every depth the normalized increments belong to a class with controlled derivatives on the
early time intervals: there is one rate `q` such that for every `k` there is a class `C` on the deck
`stages k` with `Window s.horizon q (s.early k) C` which contains, in its energy version, the
normalized increments of all seven entries. The rate `q` does not depend on the depth `k`.

This is a hypothesis of `Start.decay` and of the later convergence results. It holds for every
start: `Start.singleStep` proves the hypothesis under which `Start.propagate` yields it. -/
def Windows : Prop :=
  ∃ q, ∀ k, ∃ C : Space (s.stages k), Phase.Window s.horizon q (s.early k) C ∧
    ∀ h, InSpace C true (s.normalized k h)

/-- The number `level q c` at the index of the stage `old k i` has rate at most `c λ^(k+1)` at index
`q` along the index of stage `i`, where `λ = ratio q = (101+q)/100`. -/
lemma oldLevel (k q : ℕ) (c : ℝ) :
    Growth s.horizon q (c*(ratio q)^(k+1)) (fun i => level q c (s.old k i).i) := by
  apply (Growth.grow _ _ _).transfer
  filter_upwards with i
  change level q c (s.run (i+1+k)).i =
    level q (c*(ratio q)^(k+1)) (s.run i).i
  rw [show (s.run (i+1+k)).i = (s.run i).i + (k+1) by rw [s.indices,s.indices]; omega]
  unfold level yard
  rw [pow_add,mul_comm ((ratio q)^(s.run i).i),mul_assoc]

/-- The wavelength of the stage `old k i` has rate at most `-(6/5) (6/5)^(k+1)` at index 19 along
the index of stage `i`; the factor `6/5` in the power is the ratio at index 19. -/
lemma waveCost (k : ℕ) : Cost s.horizon (-(6/5)*(ratio 19)^(k+1))
    (fun i => (s.old k i).wave) := s.oldLevel k 19 (-(6/5))

/-- For every real `q` and every list `l` there is a depth `k` with `-(6/5) (6/5)^(k+1) + |l| q <
0`: at sufficient depth the small wavelength pays for `|l|` derivatives of rate `q`. -/
lemma deep (q : ℝ) (l : List Plane) : ∃ k : ℕ, -(6/5)*(ratio 19)^(k+1) + l.length*q < 0 := by
  obtain ⟨k,u⟩ := pow_unbounded_of_one_lt ((l.length:ℝ)*q) (ratio_gt 19)
  have i := pow_pos (zero_lt_one.trans (ratio_gt 19)) k
  have t := le_mul_of_one_le_right (show 0≤(ratio 19)^k by exact i.le) (ratio_gt 19).le
  refine ⟨k,?_⟩
  rw [pow_succ]
  linarith

/-- Summable estimates for every fixed spatial order, under the hypothesis `s.Windows`. For every `U
< s.expiry`, every entry `h` and every list `l` of directions in the plane, `s.Decay t h l i` holds
for all sufficiently large `i`: on `[0,U]` the physical derivative along `l` of the increment from
stage `i` to stage `i+1` has multiplier and energy bounds `2⁻ⁱ` at some radius.

The proof chooses the depth `k` by `Start.deep`, applies `Window.calm` to the normalized increments,
restores the factor given by the wavelength and shifts the index by `k+1`. -/
theorem decay (w : s.Windows) (t : U<s.expiry) (h : Piece) (l : List Plane) :
    ∀ᶠ i in atTop, s.Decay t h l i := by
  obtain ⟨q,c⟩ := w
  obtain ⟨k,p⟩ := deep q l
  obtain ⟨C,b,m⟩ := c k
  have y := (b.calm (m h)).unscale (f:=s.increment k h) (s.waveCost k)
    (fun i => (level_pos _ _ _).ne') l
  have e : ∀ᶠ i in atTop, U ≤ (s.early k).deck.T i :=
    (s.covered t).mono fun i z => z.le.trans (s.rising.monotone (Nat.le_succ i))
  have u := y.smaller_paired (fun i => ((s.run (i+1+k)).delta_reg h).cut _) p k e
  apply Start.after_shift (k:=k)
  filter_upwards [u] with i y
  obtain ⟨_,v,a,b⟩ := y
  exact ⟨v,a,b⟩

end Start

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Scales Phase Filter

variable {s : Start}

namespace State

variable (a : State s)

/-- The accumulated correction after `j` Newton rounds of the insertion over the stage `a`: a
displacement field on the label space with two more angles, together with its first two time
derivatives. -/
def partialZ (j : ℕ) : Body ((a.P × ℝ) × ℝ) a.endTime :=
  (a.add.result.arrival.choose_spec.correction.choose.rounds j).z

/-- The increment of the entry `h` when the exact Newton correction is replaced by the correction
after `j` rounds: the entry of the trial solution plus `partialZ j`, minus the lift of the entry of
the stage `a`. -/
def finiteDelta (j : ℕ) (h : Piece) :=
  h.read a.add.heat (a.add.data.path + a.partialZ j) -
    up (up (Fiber.cut a.valid (a.component h)))

/-- The increment minus its version after `j` rounds is the entry `h` of the remaining correction `Z
- partialZ j`, with temperature zero; the temperature entry of the difference vanishes. -/
lemma truncation (j : ℕ) (h : Piece) :
    a.delta h - a.finiteDelta j h = h.read 0 (a.add.Z - a.partialZ j) := by
  unfold delta finiteDelta
  rw [sub_sub_sub_cancel_right]
  change h.read a.add.heat (a.add.data.path + a.add.Z) -
      h.read a.add.heat (a.add.data.path + a.partialZ j) = _
  cases h <;> simp only [Piece.read,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    add_sub_add_left_eq_sub,sub_self]

/-- The part of the Newton correction left after `j` rounds, `Z - partialZ j`, is invariant under
the periods of the child and has the energy bound `ε^j` at the radius `previous (i+1)`, where `i` is
the index of the stage and `ε = tolerance i = H₁₉(i)^(-1/10)`. -/
theorem tailEstimate (j : ℕ) :
    Cyclic a.add.child.Γ (a.add.Z - a.partialZ j) ∧
    BodyEnergy a.extension (previous (a.i+1)) (tolerance a.i ^ j)
      (a.add.Z - a.partialZ j) := by
  let d := a.add.result.arrival.choose_spec.correction.choose
  have out := a.add.result.arrival.choose_spec.correction.choose_spec
  have z : Cyclic a.add.child.Γ (a.partialZ j) := by
    have t := (d.rounds j).trial.repeatX.sub d.engine.trial.repeatX
    change Cyclic _ (a.add.data.path + a.partialZ j - a.add.data.path) at t
    rwa [add_sub_cancel_left] at t
  refine ⟨out.cyclic.sub z,?_⟩
  have v := d.engine.base.one
  have h := a.reserves.repeatedTests
  have l := h.radius.trans ((half_le_self (exitRadius_pos
    (half_pos a.radius_pos) v).le).trans (exitRadius_lt (half_pos a.radius_pos) v).le)
  apply ((out.tail j).shrink (previous_pos _) l).mono
  have g := h.energy
  unfold added4 at g
  have t := (zero_le_one.trans (scale_ge 15 a.i))
  have u := (le_add_of_nonneg_left (by unfold fourCost; positivity)).trans g
  exact mul_le_of_le_one_left (pow_nonneg (level_pos _ _ _).le _) u

/-- For every entry `h`, the increment minus its version after `j` Newton rounds is invariant under
the periods of the child and has an energy bound with radius `previous (i+1)` and constant
`(tolerance i)^j`, where `i` is the index of the stage. -/
lemma finite_bound (j : ℕ) (h : Piece) :
    Repeats a.add.child.Γ (a.delta h - a.finiteDelta j h) ∧
    Energy a.extension (previous (a.i+1)) (tolerance a.i^j)
      (a.delta h - a.finiteDelta j h) := by
  rw [a.truncation]
  obtain ⟨p,e⟩ := a.tailEstimate j
  cases h
  · exact ⟨p.a.x,e.a.x⟩
  · exact ⟨p.a.y,e.a.y⟩
  · exact ⟨p.b.x,e.b.x⟩
  · exact ⟨p.b.y,e.b.y⟩
  · exact ⟨p.c.x,e.c.x⟩
  · exact ⟨p.c.y,e.c.y⟩
  exact ⟨Repeats.zero,(Energy.zero (previous_pos _)).mono (pow_nonneg (level_pos _ _ _).le _)⟩

end State

namespace Start

variable (s : Start)

/-- The normalized finite increments at depth `k`: at the index `i`, `μ⁻¹` times the change of the
entry `h` from the stage `old k i` to the iterate after `j` Newton rounds, with `μ` the wavelength
of that stage. -/
def finite (k j : ℕ) (h : Piece) : (s.stages k).Fn :=
  fun i => (s.old k i).wave⁻¹ • (s.old k i).finiteDelta j h

/-- Finitely many Newton rounds suffice for each order. For every depth `k`, entry `h` and real `p`
there is a number `j` of rounds such that the normalized increment minus the normalized finite
increment after `j` rounds has order `p` in the energy mode on the deck `stages k`. The number `j`
may depend on `k`, `h` and `p`. -/
theorem roundTail (k : ℕ) (h : Piece) (p : ℝ) :
    ∃ j, Order (s.stages k) true p (s.normalized k h - s.finite k j h) := by
  have e : Broad s.horizon (fun i => previous ((s.old k i).i+1)) := by
    refine ⟨Eventually.of_forall fun _ => previous_pos _,_,(s.oldLevel k 18 (ratio 18)).transfer ?_⟩
    filter_upwards with i
    rw [previous,level_succ,neg_one_mul,level_neg,inv_inv]
  have w : Cost s.horizon ((6/5)*(ratio 19)^(k+1)) (fun i => (s.old k i).wave⁻¹) := by
    apply (s.oldLevel k 19 (6/5)).transfer
    filter_upwards with i
    rw [State.wave,wavelength,level_neg,inv_inv]
  have z := s.oldLevel k 19 (-1/10)
  let c := (-1/10:ℝ)*(ratio 19)^(k+1)
  have neg : c < 0 := mul_neg_of_neg_of_pos (by norm_num)
    (pow_pos (zero_lt_one.trans (ratio_gt _)) _)
  obtain ⟨j,a⟩ := exists_nat_gt (((6/5)*(ratio 19)^(k+1)-p)/(-c))
  rw [div_lt_iff₀ (neg_pos.mpr neg)] at a
  have r : (6/5)*(ratio 19)^(k+1)+j*c ≤ p := by linarith
  refine ⟨j,Order.energy e ((w.abs.times (z.pow j)).weaken r) ?_⟩
  filter_upwards with i
  let b := s.old k i
  change Repeats b.add.child.Γ (b.wave⁻¹ • b.delta h - b.wave⁻¹ • b.finiteDelta j h) ∧
    Energy b.extension _ _ (b.wave⁻¹ • b.delta h - b.wave⁻¹ • b.finiteDelta j h)
  rw [←smul_sub]
  have m := b.finite_bound j h
  exact ⟨m.1.scale _,m.2.scale _⟩

/-- The analogue of `Start.Windows` for finite Newton iterates: there is one rate `q` such that for
every depth `k` there is a class `C` with `Window s.horizon q (s.early k) C` which contains, in its
energy version, the normalized finite increments of all entries after any number `j` of rounds. -/
def FiniteWindows : Prop :=
  ∃ q, ∀ k, ∃ C : Space (s.stages k), Phase.Window s.horizon q (s.early k) C ∧
    ∀ j h, InSpace C true (s.finite k j h)

/-- `FiniteWindows` implies `Windows`: a class which contains the normalized increments after every
finite number of Newton rounds contains the exact normalized increments, because classes are closed
under approximation to every order and `roundTail` provides the approximations. -/
theorem close_rounds (w : s.FiniteWindows) : s.Windows := by
  obtain ⟨q,b⟩ := w
  refine ⟨q,fun k => ?_⟩
  obtain ⟨C,c,f⟩ := b k
  refine ⟨C,c,fun h => InSpace.close ?_⟩
  intro p
  obtain ⟨j,r⟩ := s.roundTail k h p
  exact ⟨_,f j h,r⟩

end Start

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start

noncomputable section

open Phase Scales Filter

variable (s : Start) (k : ℕ) {T : ℕ → ℝ} (ht : ∀ i, 0 < T i)

/-- The deck of depth `k` before the insertion: at the index `i` it consists of the label space,
translations and periods of the stage `old k i = run (i+1+k)`, with a prescribed positive time
length `T i`. The time lengths are the same for all depths, and no relation to the existence times
of the stages is required. By construction the data at depth `k+1` are those at depth `k` with two
angles added. -/
def atDepth : Deck s.horizon where
  P i := (s.old k i).P
  T := T
  ht := ht
  ι i := (s.old k i).ι
  Γ i := (s.old k i).Γ
  d i := (s.old k i).d
  dim := by
    refine ⟨2,2*(1+k),Eventually.of_forall fun i => ?_⟩
    change (s.run (i+1+k)).d ≤ 2*(s.run i).i + 2*(1+k)
    have b : (s.run (i+1+k)).d ≤ 2*(s.run (i+1+k)).i :=
      (s.run (i+1+k)).slot.depth_le
    rw [s.indices] at b
    rw [s.indices i]
    omega
  mesh i := (s.old k i).mat.mesh
  origin i := (s.old k i).origin

/-- This deck is anchored: the projection to the physical plane at the index `i` is the one carried
by the stage whose label space is used there, and the anchor property is part of the history of that
stage. -/
instance : (s.atDepth k ht).Anchored where
  proj i := (s.old k i).π
  isAnchor i := (s.old k i).hist.anchor

/-- The covector of the first new angle, as a linear form on the plane: at the index `i` it is `y ↦
(n · y)/μ`, with `n` the carrier direction and `μ` the wavelength of the stage `old k i`. -/
def leftRay (i : ℕ) := (s.old k i).wave⁻¹ • carrier (s.old k i).dir

/-- The covector of the second new angle, as a linear form on the plane: at the index `i` it is `y ↦
(n' · y)/μ`, where `n' = (n₁, -n₂)` is the carrier direction of the stage `old k i` reflected in the
wall and `μ` its wavelength. -/
def rightRay (i : ℕ) := (s.old k i).wave⁻¹ • carrier (Mirror.map .R (s.old k i).dir)

/-- The number `(101/100) (6/5)^(k+1)`, the frequency rate of the deck of depth `k`. -/
def scaleRate (k : ℕ) := (101/100)*(ratio 19)^(k+1)

/-- The norms of the physical translations of the deck `atDepth k` have rate at most `scaleRate k`
at index 19. -/
lemma freq : Frequency (s.atDepth k ht) (scaleRate k) :=
  (s.oldLevel k 19 (101/100)).via
    (Eventually.of_forall fun i => ⟨norm_nonneg _,(s.old k i).embed⟩)

/-- The prefix of the deck `atDepth k` whose intervals end at the starting times of the shear cycles
of the stages `i+1`; it requires that these times are at most the lengths `T i`. -/
def startCut (e : ∀ i, s.stamp (i+1) ≤ T i) : Prefix (s.atDepth k ht) :=
  ⟨_,s.stamp_pos,e⟩

variable (e : ∀ i, s.stamp (i+1) ≤ T i)

/-- The first class of the induction on the depth: on the deck of depth zero, the class of all
families of order zero is a `Window` with rate `scaleRate 0` for the prefix `startCut`. It is
assumed that the starting time of the cycle of stage `i+1` is at most `T i` for every `i`. -/
theorem baseWindow : Phase.Window s.horizon (scaleRate 0) (s.startCut 0 ht e) (whole _) :=
  .base _ (s.freq 0 ht)

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired.Start
