/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.AnchoredPath

/-!
# Phase classes through the Newton iteration

The approximation properties of the coefficients on the phase variables persist through every step
of the Newton iteration with the mixed end condition, and through its limit. The first part defines
the projected Jacobi inverse along a deck (`MixedProjects`, `MixedInvertible`, `MixedPreserves`) and
shows in `MixedImproves.regular` that an approximate inverse with a small remainder gives
preservation of a class. A `Coupling` consists of leading tensors, a wavelength, a relative size and
a class of families on an arbitrary deck. `Coupling.Near` says that the actual coefficients are the
leading ones plus the relative size times multipliers in the class. `Coupling.Valid` contains, as a
hypothesis, that the projected inverse preserves the class for all such coefficients; the module on
principal repairs supplies it. Under this hypothesis `Valid.round` treats one Newton step,
`Process.Controlled.round` every finite number of steps, and `Process.Controlled.limit` and
`Process.Controlled.endpoint` the exact correction and the coefficients of the exact solution.
-/

namespace BoussinesqWholePlane.Fiber

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

end

end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

end

end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

namespace Phase

open Scales

variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m} [D.Anchored] {η : Bool} {f g h : D.Fn}

variable {S S' : Cover D} {φ : ℕ → Hom Plane ℝ}
  {y z : (D.push φ).Fn}

variable {C : Space D}

variable {x t : D.F2} {F G L M : D.F4} {i j : D.J1} {X Y Z V : D.J2} {J K : D.J4}

/-- Eventually along the horizon the vector triple `X n` solves the projected Jacobi problem with
the mixed end condition for the cutoff `cutoff (D.π n)`, with coefficient triple `J n`, matrix `M n`
and force `x n`, and has some finite energy bound. No uniformity in `n` is asserted. -/
def MixedProjects (D : Deck m) [D.Anchored] (J : D.J4) (M : D.F4) (x : D.F2) (X : D.J2) :=
  ∀ᶠ n in m.along, CompactRepair.Resolves (D.ι n) (CompactRepair.cutoff (D.π n)) (D.ht n) (J n)
    (M n) (x n) (X n) ∧
    FiniteBody (D.ι n) (X n)

/-- If `X` and `Y` solve the projected problem `MixedProjects` with the same coefficients for the
forces `x` and `t`, then `X - Y` solves it for `x - t`. -/
lemma MixedProjects.sub (l : MixedProjects D J M x X) (k : MixedProjects D J M t Y) :
    MixedProjects D J M (x-t) (X-Y) :=
  (Eventually.and l k).mono fun _ q => ⟨q.1.1.sub q.2.1,q.1.2.sub q.2.2⟩

/-- If `X` solves the projected problem `MixedProjects` for the force `x`, then `n ↦ u n • X n`
solves it for `n ↦ u n • x n`, for any real sequence `u`. -/
lemma MixedProjects.scale (l : MixedProjects D J M x X) (u : ℕ → ℝ) :
    MixedProjects D J M (fun n => u n • x n) (fun n => u n • X n) :=
  Eventually.mono l fun _ q => ⟨q.1.scale _,q.2.scale _⟩

/-- If `X` and `Y` solve the projected problem `MixedProjects` with the same coefficients for the
forces `x` and `t`, then `X + Y` solves it for `x + t`. -/
lemma MixedProjects.add (l : MixedProjects D J M x X) (k : MixedProjects D J M t Y) :
    MixedProjects D J M (x+t) (X+Y) := by
  have h := l.sub (k.scale (fun _ => -1))
  simpa only [neg_smul,one_smul,← Pi.neg_def,sub_neg_eq_add] using h

/-- The hypotheses of the projected Jacobi inverse with the mixed end condition along the deck:
there are admissible radii `r` and constants `K` of rate at most zero such that eventually `J n` and
`M n` are periodic and `CompactRepair.Stable` holds with the cutoff `cutoff (D.π n)` for some
smallness parameters `B` and `ξ`. This gives energy bounds for the inverse, but not that it
preserves a class of families; for that see `MixedPreserves`. -/
def MixedInvertible (D : Deck m) [D.Anchored] (J : D.J4) (M : D.F4) : Prop :=
  ∃ r K, Broad m r ∧ Cost m 0 K ∧ ∀ᶠ n in m.along,
    CyclicMat (D.Γ n) (J n) ∧ PeriodicMat (D.Γ n) (M n) ∧
      ∃ B ξ, CompactRepair.Stable (D.ι n) (CompactRepair.cutoff (D.π n)) (r n) (K n) B ξ (J n) (M n)

namespace MixedInvertible

/-- For invertible coefficients `(J, M)` and a force `x` of order `a` in the energy mode, the data
can be put on common radii: there are admissible radii `r`, constants `K` of rate at most zero and
sizes `u` of rate at most `a` such that eventually `J n`, `M n` and `x n` are periodic, `x n` has
energy bound `u n` at radius `r n`, and `CompactRepair.Stable` holds at radius `r n` with constant
`K n` for some `B` and `ξ`. -/
lemma apply_to (i : MixedInvertible D J M) (l : O2 D true a x) :
    ∃ r K u, Broad m r ∧ Cost m 0 K ∧ Cost m a u ∧ ∀ᶠ n in m.along,
      CyclicMat (D.Γ n) (J n) ∧ PeriodicMat (D.Γ n) (M n) ∧ Periods (D.Γ n) (x n) ∧
      VectorBound (D.ι n) (r n) (u n) (x n) ∧
      ∃ B ξ, CompactRepair.Stable (D.ι n) (CompactRepair.cutoff (D.π n)) (r n) (K n) B ξ (J n)
        (M n) := by
  obtain ⟨r,K,h,j,v⟩ := i
  obtain ⟨s,w,b,q,y⟩ := l.both
  refine ⟨_,K,w,h.inf b,j,q,?_⟩
  filter_upwards [v,l.per,y,(h.inf b).pos] with n t p g z
  obtain ⟨d,e,B,ξ,k⟩ := t
  exact ⟨d,e,p,g.shrink z (min_le_right _ _),B,ξ,k.shrink z (min_le_left _ _)⟩

/-- If `(J, M)` satisfies `MixedInvertible` and the force `x` has some order `a` in the energy mode,
then there is a family `X` that solves the projected problem for `x` in the sense of
`MixedProjects`. -/
lemma solve (i : MixedInvertible D J M) (l : O2 D true a x) :
    ∃ X, MixedProjects D J M x X := by
  obtain ⟨r,K,u,_,_,_,v⟩ := i.apply_to l
  refine select (m:=m) (α:=fun n => Body (D.P n) (D.T n)) (p:=fun n Y =>
    CompactRepair.Resolves (D.ι n) (CompactRepair.cutoff (D.π n)) (D.ht n) (J n) (M n) (x n) Y ∧
      FiniteBody (D.ι n) Y) ?_
  filter_upwards [v] with n t
  obtain ⟨_,_,_,k,_,_,h⟩ := t
  obtain ⟨X,y,b⟩ := CompactRepair.Stable.invert h k
  exact ⟨X,y,_,_,b⟩

/-- If `(J, M)` satisfies `MixedInvertible`, the force `x` has order `a` in the energy mode and `X`
is any solution in the sense of `MixedProjects`, then all three slots of `X` have order `a` in the
energy mode. -/
lemma bound (i : MixedInvertible D J M) (l : O2 D true a x)
    (k : MixedProjects D J M x X) : OB D true a X := by
  obtain ⟨r,K,u,h,j,v,p⟩ := i.apply_to l
  have t : Cost m 0 (fun n => factor (K n)) := by unfold factor;gpoly
  refine OB.energy h (t.mul_left v) ?_
  filter_upwards [p,k] with n c e
  obtain ⟨d,f,g,q,_,_,w⟩ := c
  exact ⟨CompactRepair.Stable.cyclic w (D.anchor n) q e.1 e.2 d f g,
    CompactRepair.Stable.bound w q e.1 e.2⟩

end MixedInvertible

/-- The projected Jacobi inverse with the mixed end condition and coefficients `(J, M)` preserves
the class `C`: the bounds of `MixedInvertible` hold, and every solution whose force is in `C` lies
in `C` together with its first two time derivatives, both in the energy mode. -/
structure MixedPreserves (C : Space D) (J : D.J4) (M : D.F4) : Prop where
  /-- The bounds of the projected inverse with the mixed end condition hold for `(J, M)`. -/
  invert : MixedInvertible D J M
  /-- If the force `x` is in `C` in the energy mode and `X` solves the projected problem for `x`,
  then all three slots of `X` are in `C` in the energy mode. -/
  carry : ∀ {x X}, Part C true x → MixedProjects D J M x X → Curve C true X

/-- For the class of all families of order zero, `MixedInvertible D J M` alone implies
`MixedPreserves`. -/
lemma MixedPreserves.whole (i : MixedInvertible D J M) : MixedPreserves (Phase.whole D) J M :=
  ⟨i,fun h k => i.bound (a:=0) h k⟩

/-- If the inverse preserves `C` and the force `x` is in `C` in the energy mode, then there is a
solution `X` of the projected problem for `x` all of whose three slots are in `C` in the energy
mode. -/
lemma MixedPreserves.solve (i : MixedPreserves C J M) (l : Part C true x) :
    ∃ X, MixedProjects D J M x X ∧ Curve C true X := by
  obtain ⟨X,y⟩ := i.invert.solve l.order
  exact ⟨X,y,i.carry l y⟩

end Phase

end

end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

namespace Phase

open Scales

variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m} [D.Anchored] {η : Bool} {f g h : D.Fn}

variable {S S' : Cover D} {φ : ℕ → Hom Plane ℝ}
  {y z : (D.push φ).Fn}

variable {C : Space D}

variable {x t : D.F2} {F G L M : D.F4} {i j : D.J1} {X Y Z V : D.J2} {J K : D.J4}

/-- An approximate right inverse on a dense subclass, with a remainder that is the scalar sequence
`u` times a member of the class. For every force `x` in `C` in the energy mode and every real order
`a` there are families `v`, `t`, `Y` such that `x - v` has order `a` in the energy mode, `t` and the
three slots of `Y` are in `C` in the energy mode, and `Y` solves the projected problem
`MixedProjects` with coefficients `(J, M)` and force `n ↦ v n - u n • t n`. -/
def MixedImproves (C : Space D) (J : D.J4) (M : D.F4) (u : ℕ → ℝ) : Prop :=
  ∀ ⦃x⦄, Part C true x → ∀ a : ℝ, ∃ v t Y,
    O2 D true a (x-v) ∧ Part C true t ∧ Curve C true Y ∧
      MixedProjects D J M (v-(fun n => u n • t n)) Y

namespace MixedImproves

variable (p : MixedImproves C J M u) (q : MixedInvertible D J M) (small : Cost m a u)

include p q small

/-- Iteration of the approximate inverse. Assume `MixedImproves C J M u`, `MixedInvertible D J M`
and that `u` has rate at most `a < 0`. Then for every natural number `k` and every force `x` in `C`
in the energy mode there are `t` and `Y` such that `x - t` has order `k * a` in the energy mode, `Y`
is in `C`, and `Y` solves the projected problem exactly for the force `t`. -/
lemma iterate (h : a<0) (k : ℕ) :
    ∀ ⦃x⦄, Part C true x → ∃ t Y, O2 D true (k*a) (x-t) ∧
      Curve C true Y ∧ MixedProjects D J M t Y := by
  induction k with
  | zero =>
    intro x l
    obtain ⟨X,k⟩ := q.solve l.order
    exact ⟨x-x,X-X,by simpa only [sub_self,sub_zero,Nat.cast_zero,zero_mul] using l.order,
      by rw [sub_self];exact Curve.zero ..,k.sub k⟩
  | succ k ih =>
    intro x l
    obtain ⟨v,t,Y,d,e,r,s⟩ := p l (((k:ℝ)+1)*a)
    obtain ⟨w,Z,f,g,j⟩ := ih e
    have y := s.add (j.scale u)
    refine ⟨_,_,?_,r.add (g.scale (small.weaken h.le)),y⟩
    have z := (f.smul small).weaken (by linarith : a+k*a ≤ ((k:ℝ)+1)*a)
    rw [Nat.cast_succ]
    apply (d.add z).congr
    apply Eventually.of_forall
    intro n
    simp only [Pi.add_apply,Pi.sub_apply,smul_sub]
    abel

/-- An approximate right inverse with a small factor gives preservation of the class: `MixedImproves
C J M u`, `MixedInvertible D J M` and a rate `a < 0` for `u` imply `MixedPreserves C J M`. The proof
takes `k` in `iterate` so large that `k * a` is below a requested order, bounds the difference of
the exact solutions by `MixedInvertible.bound`, and uses that `C` is closed under approximation to
every order. -/
theorem regular (h : a<0) : MixedPreserves C J M := by
  refine ⟨q,?_⟩
  intro x X l r
  apply Curve.closed
  intro b
  obtain ⟨k,y⟩ := exists_nat_gt ((-b)/(-a))
  have z : (k:ℝ)*a ≤ b := by
    rw [div_lt_iff₀ (neg_pos.mpr h)] at y
    linarith
  obtain ⟨v,Y,d,e,s⟩ := p.iterate q small h k l
  exact ⟨Y,e,q.bound (d.weaken z) (r.sub s)⟩

end MixedImproves

end Phase

end

end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

end

end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

end

end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

namespace Phase

open Scales

variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m} {η : Bool} {f g h : D.Fn}

variable {S S' : Cover D} {φ : ℕ → Hom Plane ℝ}
  {y z : (D.push φ).Fn}

variable {C : Space D}

variable {x t : D.F2} {F G L M : D.F4} {i j : D.J1} {X Y Z V : D.J2} {J K : D.J4}

variable {n : ℕ → Plane} {I : ∀ k, Hom Plane (D.P k)}

/-- If `f` is local for the cover `S`, then eventually `f k` vanishes outside `S.set k`. -/
lemma Local.support (p : Local S f) : ∀ᶠ k in m.along, Inside (S.set k) (f k) :=
  Gauge.ev p (fun _ _ _ l => l.fast.support)

variable {ξ : (D.push φ).F2} {b : (D.push φ).J1}

end Phase

end

end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

end

end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

open Endpoint

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}

variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}

variable {E : Vec P T} {e M N : ℝ}

variable {S : Set P} {ρ ν : Clock T}

variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}

variable {n : Plane} {δ : ℝ}

variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}

namespace Normalize

variable {μ d σ' : ℝ} {b' : Signal P T}

section

omit [NormedAddCommGroup P] [NormedSpace ℝ P]

end

end Normalize

end

end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

open Endpoint

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}

variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}

variable {E : Vec P T} {e M N : ℝ}

variable {S : Set P} {ρ ν : Clock T}

variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}

variable {n : Plane} {δ : ℝ}

variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}

end

end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

end

end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

namespace Phase

open Scales

variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m} [D.Anchored]

/-- The leading data for the coefficients of the insertions on a deck `D`: a class of families, a
leading deformation triple, a leading force matrix, and two scalar sequences. The deck already
contains the new angles and may contain any number of pairs. No relation between the fields is part
of the structure; the hypotheses are collected in `Coupling.Valid`. -/
structure Coupling (D : Deck m) [D.Anchored] where
  /-- The class of families in which corrections and coefficient perturbations are measured. -/
  next : Space D
  /-- The leading part of the deformation gradient and of its first two time derivatives. -/
  leading : D.J4
  /-- The leading part of the force coefficient matrix. -/
  stress : D.F4
  /-- The wavelength of the new packets at each index. -/
  δ : ℕ → ℝ
  /-- The relative size of the remainder in the coefficients at each index. -/
  μ : ℕ → ℝ

namespace Coupling

variable (p : Coupling D)

/-- The deck on which the coupling lives, which is `D` itself. In contrast to the whole-plane
library no angle is added here. -/
abbrev deck (_ : Coupling D) := D

/-- The embedding of the physical plane scaled by the wavelength: `p.δ k • D.ι k`. -/
def normal (k : ℕ) := p.δ k • D.ι k

/-- The coefficients `(J, F)` are the leading ones plus the relative size times multipliers in the
class: there are a family `L` of matrix triples and a family `G` of matrix fields, all entries of
which belong to `p.next` in the multiplier mode, such that eventually `J k = p.leading k + p.μ k • L
k` and `F k = p.stress k + p.μ k • G k`. -/
def Near (p : Coupling D) (J : p.deck.J4) (F : p.deck.F4) :=
  ∃ L G, Flow p.next L ∧ Coef p.next G ∧ ∀ᶠ k in m.along,
    J k = p.leading k + p.μ k • L k ∧ F k = p.stress k + p.μ k • G k

/-- The hypotheses on a coupling under which the Newton iteration preserves its class: the leading
coefficients are multipliers in the class, the relative sizes and the scaled embeddings have rate at
most zero, the wavelength and the relative size are eventually nonzero, and the projected Jacobi
inverse with the mixed end condition preserves the class for all coefficients of the form `Near`.
The last item is the main analytic hypothesis; for the constructed stages it is deduced from
`Coupling.Repairable.preserves`. -/
structure Valid : Prop where
  /-- All entries of the leading triple are in the class in the multiplier mode. -/
  leading : Flow p.next p.leading
  /-- All entries of the leading force matrix are in the class in the multiplier mode. -/
  stress : Coef p.next p.stress
  /-- The relative sizes `p.μ` have rate at most zero. -/
  cost : Cost m 0 p.μ
  /-- The operator norms of the scaled embeddings `p.δ k • D.ι k` have rate at most zero. -/
  normal : Cost m 0 (fun k => ‖p.normal k‖)
  /-- Eventually both `p.δ k` and `p.μ k` are nonzero. -/
  point : ∀ᶠ k in m.along, p.δ k ≠ 0 ∧ p.μ k ≠ 0
  /-- For all coefficients `(J, G)` of the form `Near` that satisfy `MixedInvertible`, the projected
  Jacobi inverse with the mixed end condition preserves the class. This is a hypothesis, not a
  consequence of the other fields. -/
  preserves : ∀ {J G}, p.Near J G → MixedInvertible D J G → MixedPreserves p.next J G

variable {p} {J : p.deck.J4} {F : p.deck.F4}

/-- If the coupling is valid and `(J, F)` satisfies `p.Near`, then all entries of `J` and `F` belong
to `p.next` in the multiplier mode. -/
lemma Near.regular (l : p.Near J F) (h : p.Valid) : Flow p.next J ∧ Coef p.next F := by
  obtain ⟨L,G,t,v,b⟩ := l
  have r := h.leading.add (t.scale h.cost)
  have j := h.stress.add (v.scale h.cost)
  have e : ∀ᶠ k in m.along, (p.leading k+p.μ k • L k) = J k := b.mono fun _ y => y.1.symm
  have q : ∀ᶠ k in m.along, (p.stress k+p.μ k • G k) = F k := b.mono fun _ y => y.2.symm
  exact ⟨⟨⟨r.a.x.congr (e.mono fun _ v => congrArg (fun i => i.1.1) v),
      r.a.y.congr (e.mono fun _ v => congrArg (fun i => i.1.2) v)⟩,
    ⟨r.b.x.congr (e.mono fun _ v => congrArg (fun i => i.2.1.1) v),
      r.b.y.congr (e.mono fun _ v => congrArg (fun i => i.2.1.2) v)⟩,
    ⟨r.c.x.congr (e.mono fun _ v => congrArg (fun i => i.2.2.1) v),
      r.c.y.congr (e.mono fun _ v => congrArg (fun i => i.2.2.2) v)⟩⟩,
    ⟨j.x.congr (q.mono fun _ v => congrArg Prod.fst v),
      j.y.congr (q.mono fun _ v => congrArg Prod.snd v)⟩⟩

variable {p : Coupling D} {θ : p.deck.Fn} {X U V W Y Z : p.deck.J2} {E : p.deck.F2}
  {J L : p.deck.J4} {F G : p.deck.F4}

/-- The normalization factor `(δ_k μ_k)⁻¹` of the Newton quantities at index `k`: corrections,
fluxes and momentum errors are multiplied by it before they are compared with the class `p.next`. -/
def amp (p : Coupling D) (k : ℕ) := (p.δ k * p.μ k)⁻¹

/-- The family of vector triples `X` normalized by `p.amp`: `k ↦ (δ_k μ_k)⁻¹ • X k`. -/
def big (p : Coupling D) (X : p.deck.J2) : p.deck.J2 := fun k => p.amp k • X k

/-- The family of vector fields `E` normalized by `p.amp`: `k ↦ (δ_k μ_k)⁻¹ • E k`. -/
def bigV (p : Coupling D) (E : p.deck.F2) : p.deck.F2 := fun k => p.amp k • E k

/-- The frame triples `(1 + D X, D X', D X'')` of a family of displacement triples, with derivatives
along the embeddings of the deck. -/
def framesOf (p : Coupling D) (X : p.deck.J2) : p.deck.J4 :=
  fun k => frames (p.deck.ι k) (X k)

/-- The force coefficients `D (X'' - (0, θ))` of a family of trials with temperature `θ` and
displacement triple `X`, with derivatives along the embeddings of the deck. -/
def netOf (p : Coupling D) (θ : p.deck.Fn) (X : p.deck.J2) : p.deck.F4 :=
  fun k => Fiber.D (p.deck.ι k) (net (θ k) (X k))

/-- The derivative triples `(D X, D X', D X'')` of a family of vector triples, with derivatives
along the embeddings of the deck. -/
def derivative (p : Coupling D) (X : p.deck.J2) : p.deck.J4 :=
  fun k => jetD (p.deck.ι k) (X k)

namespace Valid

variable (h : p.Valid)

include h

/-- For a valid coupling, eventually `μ_k * (δ_k * amp_k) = 1`. -/
lemma scale_law : ∀ᶠ k in m.along, p.μ k * (p.δ k * p.amp k) = 1 := by
  filter_upwards [h.point] with k t
  obtain ⟨x,y⟩ := t
  unfold amp
  field_simp

/-- For a valid coupling, if the normalized family `p.big X` is in `p.next` in the energy mode and
eventually every `X k` is smooth, then all entries of the derivative triples `p.derivative X` are in
`p.next` in the multiplier mode. -/
lemma derivative (l : Curve p.next true (p.big X)) (w : ∀ᶠ k in m.along, Nice (X k)) :
    Flow p.next (p.derivative X) := by
  apply ((l.forget.diff h.normal).scale h.cost).congr
  filter_upwards [h.scale_law,w] with k e n
  exact (Normalize.coefficient (p.deck.ι k) n e).symm

/-- The form `Near` is stable under corrections in the class. Let `p` be valid, let the coefficients
of the trial `(θ, X)` satisfy `p.Near`, let the normalized correction `p.big Z` be in `p.next` in
the energy mode, and let eventually `X k`, `Z k` and `θ k` be smooth. Then the coefficients of the
trial `(θ, X + Z)` satisfy `p.Near`. -/
lemma more (l : p.Near (p.framesOf X) (p.netOf θ X)) (v : Curve p.next true (p.big Z))
    (w : ∀ᶠ k in m.along, Nice (X k) ∧ Reg (θ k) ∧ Nice (Z k)) :
    p.Near (p.framesOf (X+Z)) (p.netOf θ (X+Z)) := by
  obtain ⟨L,G,f,g,t⟩ := l
  have u := v.forget.diff h.normal
  refine ⟨_,_,f.add u,g.add u.c,?_⟩
  filter_upwards [t,h.scale_law,w] with k d e i
  exact ⟨Normalize.frame_increment d.1 i.1 i.2.2 e,
    Normalize.net_increment d.2 i.1 i.2.1 i.2.2 e⟩

end Valid

end Coupling

end Phase

end

end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

namespace Phase

open Scales

variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m} [D.Anchored]

namespace Coupling

variable {p : Coupling D} {θ : p.deck.Fn} {X U V W Y Z : p.deck.J2} {E : p.deck.F2}
  {J L : p.deck.J4} {F G : p.deck.F4}

/-- One Newton step with the mixed end condition along the family: eventually the step
`CompactRepair.Hop`, with the cutoff of the deck, takes the trial `X k` with temperature `θ k`, flux
`U k` and momentum error `E k` to the increment `Z k` and the new defects `U' k`, `E' k`. -/
def HopAlong (p : Coupling D) (θ : p.deck.Fn) (X U : p.deck.J2) (E : p.deck.F2)
    (Z U' : p.deck.J2) (E' : p.deck.F2) :=
  ∀ᶠ k in m.along, CompactRepair.Hop (p.deck.ι k) (CompactRepair.cutoff (p.deck.π k))
      (D.ht k) (θ k) (X k) (U k) (E k) (Z k) (U' k) (E' k)

variable {U' : p.deck.J2} {E' : p.deck.F2}

/-- The intermediate objects of a family of Newton steps can be chosen as families. If `p.HopAlong θ
X U E Z U' E'` holds, there are families `W` and `V` such that `V` solves the projected problem
`MixedProjects` with the coefficients of the trial `(θ, X)` and the force `rhs`, and eventually `W =
U + V`, `Z = F W` with its time derivatives, where `F` is the frame of `X`, `U' = newFlux U W Z` and
`E' = newError Z`. -/
lemma HopAlong.choose (l : p.HopAlong θ X U E Z U' E') :
    ∃ W V : p.deck.J2, MixedProjects p.deck (p.framesOf X) (p.netOf θ X)
      (fun k => rhs (p.deck.ι k) (θ k) (X k) (U k) (E k)) V ∧
      ∀ᶠ k in m.along, W k=U k+V k ∧ Z k=actOn (p.framesOf X k) (W k) ∧
        U' k=newFlux (p.deck.ι k) (U k) (W k) (Z k) ∧ E' k=newError (p.deck.ι k) (Z k) := by
  let test (k : ℕ) (w : Duo (Body (p.deck.P k) (p.deck.T k))) :=
    (CompactRepair.Resolves (p.deck.ι k) (CompactRepair.cutoff (p.deck.π k))
      (D.ht k) (p.framesOf X k) (p.netOf θ X k)
      (rhs (p.deck.ι k) (θ k) (X k) (U k) (E k)) w.2 ∧ FiniteBody (p.deck.ι k) w.2) ∧
    (w.1=U k+w.2 ∧ Z k=actOn (p.framesOf X k) w.1 ∧
      U' k=newFlux (p.deck.ι k) (U k) w.1 (Z k) ∧ E' k=newError (p.deck.ι k) (Z k))
  have h : ∀ᶠ k in m.along, ∃ w, test k w := by
    filter_upwards [l] with k q
    obtain ⟨w,⟨v,t,i,j⟩,y⟩ := q
    exact ⟨(w,v),⟨i,j⟩,t,y⟩
  obtain ⟨w,t⟩ := select (p:=test) h
  exact ⟨fun k => (w k).1,fun k => (w k).2,t.mono fun _ e => e.1,t.mono fun _ e => e.2⟩

/-- One Newton step preserves the class. Let `p` be valid, let the coefficients of the trial `(θ,
X)` satisfy `p.Near` and `MixedInvertible`, let `p.HopAlong θ X U E Z U' E'` hold, let the
normalized defects `p.big U` and `p.bigV E` be in `p.next` in the energy mode, and let eventually `U
k` and `Z k` be smooth. Then the normalized increment `p.big Z`, the normalized new flux `p.big U'`
and the normalized new momentum error `p.bigV E'` are in `p.next` in the energy mode. -/
lemma Valid.round (h : p.Valid) (n : p.Near (p.framesOf X) (p.netOf θ X))
    (k : MixedInvertible p.deck (p.framesOf X) (p.netOf θ X))
    (s : p.HopAlong θ X U E Z U' E')
    (l : Curve p.next true (p.big U)) (j : Part p.next true (p.bigV E))
    (g : ∀ᶠ k in m.along, Nice (U k) ∧ Nice (Z k)) :
    Curve p.next true (p.big Z) ∧ Curve p.next true (p.big U') ∧ Part p.next true (p.bigV E') := by
  obtain ⟨W,V,q,t⟩ := s.choose
  obtain ⟨a,b⟩ := n.regular h
  have y := (h.preserves n k).carry
    (j.neg.sub (a.linear b l) |>.congr (t:=p.bigV
      (fun k => rhs (p.deck.ι k) (θ k) (X k) (U k) (E k)))
      (Eventually.of_forall fun _ => (Normalize.source ..).symm)) (q.scale p.amp)
  have w : Curve p.next true (p.big W) := by
    apply (l.add y).congr
    filter_upwards [t] with i e
    exact (smul_add (p.amp i) (U i) (V i)).symm.trans (congrArg (p.amp i • ·) e.1.symm)
  have z : Curve p.next true (p.big Z) := by
    apply (a.act w).congr
    filter_upwards [t] with i e
    exact (act_scale (p.framesOf X i) (W i) (p.amp i)).trans
      (congrArg (p.amp i • ·) e.2.1.symm)
  have r := h.derivative l (g.mono fun _ e => e.1)
  have d := h.derivative z (g.mono fun _ e => e.2)
  refine ⟨z,((w.jetBy r.trace).sub (z.mixed d)).congr ?_,(d.a.turn.times z.c).congr ?_⟩
  · filter_upwards [t] with i e
    exact (Normalize.flux (p.deck.ι i) (U i) (W i) (Z i) (p.amp i)).symm.trans
      (congrArg (p.amp i • ·) e.2.2.1.symm)
  filter_upwards [t] with i e
  exact (Normalize.momentum (p.deck.ι i) (Z i) (p.amp i)).symm.trans
    (congrArg (p.amp i • ·) e.2.2.2.symm)

end Coupling

end Phase

end

end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

namespace Phase

open Scales

variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m} [D.Anchored]

namespace Coupling

variable {p : Coupling D} {θ : p.deck.Fn} {X U V W Y Z : p.deck.J2} {E : p.deck.F2}
  {J L : p.deck.J4} {F G : p.deck.F4}

/-- A family of Newton iterations with the mixed end condition on the deck of the coupling, one for
each index `k`: initial trials with their defects, together with the parameters of
`CompactRepair.Run`, all of which may depend on `k`. Rate conditions on the parameters are not part
of this structure; they are collected in `Process.Controlled`. -/
structure Process (p : Coupling D) where
  /-- The temperature fields of the trials, the same at every Newton step. -/
  θ : p.deck.Fn
  /-- The initial trial displacement triples `(X, X', X'')`. -/
  X : p.deck.J2
  /-- The area-defect fluxes of the initial trials. -/
  U : p.deck.J2
  /-- The momentum errors of the initial trials. -/
  E : p.deck.F2
  /-- The radii at which the initial bounds hold. -/
  r : ℕ → ℝ
  /-- The constants of the base bounds on time and coefficients. -/
  K : ℕ → ℝ
  /-- Bounds on the norms of the embeddings of the plane. -/
  M : ℕ → ℝ
  /-- The energy sizes of the initial defects. -/
  e : ℕ → ℝ
  /-- The prescribed contraction rates of the iterations. -/
  ε : ℕ → ℝ
  /-- For every `k` the data satisfy the hypotheses `CompactRepair.Run` of the Newton iteration with
  the cutoff `cutoff (D.π k)`, periods `D.Γ k`, mesh exponent `D.d k` and cutoff parameter
  `CompactRepair.allowance (K k)`. -/
  dense : ∀ k, CompactRepair.Run (p.deck.ι k) (CompactRepair.cutoff (p.deck.π k)) (p.deck.Γ k)
    (D.ht k)
    (r k) (K k) (M k) (e k) (ε k) (CompactRepair.allowance (K k)) (p.deck.d k) (θ k) (X k) (U k)
      (E k)

namespace Process

variable (d : Process p)

/-- The radius `limitRadius (d.r k) (d.K k)` at which the limit of the `k`-th Newton iteration and
its distance to the partial corrections are bounded in energy. -/
abbrev finalRadius (k : ℕ) := limitRadius (d.r k) (d.K k)

/-- The family of cumulative corrections after `j` Newton steps. It vanishes for `j = 0`. -/
def z (j : ℕ) : p.deck.J2 := fun k => ((d.dense k).rounds j).z

/-- The family of area-defect fluxes after `j` Newton steps, that is, of the trials `d.X k + d.z j
k`. -/
def flux (j : ℕ) : p.deck.J2 := fun k => ((d.dense k).rounds j).u

/-- The family of momentum errors after `j` Newton steps, that is, of the trials `d.X k + d.z j
k`. -/
def error (j : ℕ) : p.deck.F2 := fun k => ((d.dense k).rounds j).err

/-- The hypotheses under which the family of Newton iterations `d` stays in the class of the
coupling `p`: validity of `p`, the form `Near` and class membership of the normalized defects for
the initial trials, and rate conditions on the radii, the constants and the contraction rates. -/
structure Controlled : Prop where
  /-- The coupling `p` is valid. -/
  good : p.Valid
  /-- The coefficients of the initial trials are the leading ones plus `μ` times multipliers in the
  class. -/
  init : p.Near (p.framesOf d.X) (p.netOf d.θ d.X)
  /-- The normalized initial fluxes are in the class in the energy mode. -/
  flux : Curve p.next true (p.big d.U)
  /-- The normalized initial momentum errors are in the class in the energy mode. -/
  error : Part p.next true (p.bigV d.E)
  /-- The radii `d.finalRadius` of the terminal estimates are broad: they are eventually positive
  and their reciprocals have finite rate at index 18. -/
  radii : Broad m d.finalRadius
  /-- The constants `d.K` have rate at most zero. -/
  cost : Cost m 0 d.K
  /-- The normalized terminal energy bounds `|amp_k| * 2 (zCost (K_k) e_k)` have some finite rate
  `b`. -/
  bounded : ∃ b, Cost m b (fun k => |p.amp k| * (2*(zCost (d.K k)*d.e k)))
  /-- The contraction rates `d.ε` have a strictly negative rate. -/
  contracts : ∃ a, a<0 ∧ Cost m a d.ε

/-- For every `k`, the initial trial `d.X k` is a smooth triple and the temperature `d.θ k` is a
smooth field. -/
lemma reg (k : ℕ) : Nice (d.X k) ∧ Reg (d.θ k) :=
  ⟨(d.dense k).engine.energy.choose_spec.nice,(d.dense k).engine.heat.choose_spec.smooth⟩

/-- For all `j` and `k`, the cumulative correction `d.z j k` is a smooth vector triple. -/
lemma reg_z (j k : ℕ) : Nice (d.z j k) :=
  ((d.dense k).rounds j).gain.energy.nice

/-- For all `j` and `k`, the cumulative correction `d.z j k` is invariant under translation by the
periods of the deck. -/
lemma cyclic_z (j k : ℕ) : Cyclic (p.deck.Γ k) (d.z j k) := by
  have t := ((d.dense k).rounds j).trial.repeatX.sub (d.dense k).engine.trial.repeatX
  change Cyclic _ (d.X k + d.z j k - d.X k) at t
  rwa [show d.X k + d.z j k - d.X k = d.z j k by abel] at t

/-- If the radii `d.finalRadius` are broad and the constants `d.K` have rate at most zero, then for
every `j` the coefficients of the trial `d.X + d.z j` with temperature `d.θ` satisfy
`MixedInvertible`. -/
lemma stable (j : ℕ) (w : Broad m d.finalRadius) (l : Cost m 0 d.K) :
    MixedInvertible p.deck (p.framesOf (d.X+d.z j)) (p.netOf d.θ (d.X+d.z j)) := by
  refine ⟨_,_,w,l,Eventually.of_forall fun k => ?_⟩
  let a := d.dense k
  let b := a.rounds j
  have i := a.access j b
  exact ⟨b.trial.repeatX.frames _,(b.trial.repeatX.net b.trial.repeatT).D _,
    _,_,i.shrink (limitRadius_pos a.engine.base.rad a.engine.base.one) (a.engine.at_limit j)⟩

/-- For every `j`, the state after `j + 1` Newton steps is obtained from the state after `j` steps
by one Newton step along the family: the trial is `d.X + d.z j`, the increment is `d.z (j+1) - d.z
j`, and the defects go from `(d.flux j, d.error j)` to `(d.flux (j+1), d.error (j+1))`. -/
lemma hop (j : ℕ) : p.HopAlong d.θ (d.X+d.z j) (d.flux j) (d.error j)
    (d.z (j+1)-d.z j) (d.flux (j+1)) (d.error (j+1)) :=
  Eventually.of_forall fun k => (d.dense k).rounds_hop j

/-- For all `j` and `k`, the flux `d.flux j k` and the increment `d.z (j+1) k - d.z j k` are smooth
vector triples. -/
lemma safe (j k : ℕ) : Nice (d.flux j k) ∧ Nice ((d.z (j+1)-d.z j) k) :=
  ⟨((d.dense k).rounds j).errors.flux.nice,((d.dense k).rounds_step j).nice⟩

/-- Normalization by `p.amp` commutes with subtraction: `p.big (X - Y) = p.big X - p.big Y`. -/
lemma big_sub (p : Coupling D) (X Y : p.deck.J2) : p.big (X-Y) = p.big X - p.big Y :=
  funext fun _ => smul_sub _ _ _

variable {d}

/-- Every finite step of a controlled family of Newton iterations stays in the class: for each `j`,
the normalized cumulative corrections `p.big (d.z j)`, fluxes `p.big (d.flux j)` and momentum errors
`p.bigV (d.error j)` are in `p.next` in the energy mode. The proof is by induction on `j` from
`Valid.more` and `Valid.round`. -/
lemma Controlled.round (h : d.Controlled) (j : ℕ) :
    Curve p.next true (p.big (d.z j)) ∧ Curve p.next true (p.big (d.flux j)) ∧
      Part p.next true (p.bigV (d.error j)) := by
  induction j with
  | zero =>
    have y : p.big (d.z 0) = 0 := funext fun k => smul_zero (p.amp k)
    exact ⟨y.symm ▸ Curve.zero _ _,h.flux,h.error⟩
  | succ j ih =>
    have q := h.good.more h.init ih.1 (Eventually.of_forall fun k =>
      ⟨(d.reg k).1,(d.reg k).2,d.reg_z j k⟩)
    obtain ⟨a,b,c⟩ := h.good.round q (d.stable j h.radii h.cost) (d.hop j)
      ih.2.1 ih.2.2 (Eventually.of_forall (d.safe j))
    rw [big_sub] at a
    have t := a.add ih.1
    rw [sub_add_cancel] at t
    exact ⟨t,b,c⟩

end Process

end Coupling

end Phase

end

end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber

noncomputable section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap

open scoped ContDiff RealInnerProductSpace

namespace Phase

open Scales

variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m} [D.Anchored]

namespace Coupling

variable {p : Coupling D} {θ : p.deck.Fn} {X U V W Y Z : p.deck.J2} {E : p.deck.F2}
  {J L : p.deck.J4} {F G : p.deck.F4}

namespace Process

variable {d : Process p}

/-- The family `Z` is a limit of the Newton iterations of `d`: for every `k`, `Z k` satisfies
`CompactRepair.Run.Output`, so `d.X k + Z k` is an exact solution with temperature `d.θ k`, and `Z k
- d.z j k` has energy bound `2 (zCost (K_k) e_k) ε_k^j` at radius `d.finalRadius k` for every
`j`. -/
def Produces (d : Process p) (Z : p.deck.J2) := ∀ k, (d.dense k).Output (Z k)

/-- If `d` is controlled and `Z` is a limit of its iterations, then for every real `a` there is a
number of steps `j` such that `p.big Z - p.big (d.z j)` has order `a` in the energy mode. The
prefactor has a finite rate and the contraction rates have a strictly negative rate, so a large `j`
suffices. -/
lemma Controlled.tail (h : d.Controlled) (q : d.Produces Z) (a : ℝ) :
    ∃ j : ℕ, OB p.deck true a (p.big Z-p.big (d.z j)) := by
  obtain ⟨b,w⟩ := h.bounded
  obtain ⟨c,y,z⟩ := h.contracts
  obtain ⟨j,l⟩ := exists_nat_gt ((b-a)/(-c))
  rw [div_lt_iff₀ (neg_pos.mpr y)] at l
  have v := (w.times (z.pow j)).weaken (by linarith : b+(j:ℝ)*c ≤ a)
  refine ⟨j,?_⟩
  rw [← big_sub]
  apply OB.energy h.radii v
  apply Eventually.of_forall
  intro k
  have e := (q k).tail j
  have t := (q k).cyclic.sub (d.cyclic_z j k)
  refine ⟨t.scale _,?_⟩
  rw [mul_assoc]
  exact e.scale _

/-- The exact normalized correction stays in the class: if `d` is controlled and `Z` is a limit of
the Newton iterations, then `p.big Z` is in `p.next` in the energy mode. This follows from
`Controlled.round`, `Controlled.tail` and closure of the class under approximation to every
order. -/
theorem Controlled.limit (h : d.Controlled) (q : d.Produces Z) :
    Curve p.next true (p.big Z) := by
  apply Curve.closed
  intro a
  obtain ⟨j,k⟩ := h.tail q a
  exact ⟨_,(h.round j).1,k⟩

/-- If `d` is controlled and `Z` is a limit of the Newton iterations, then the coefficients of the
exact solutions `d.X + Z` with temperature `d.θ` satisfy `p.Near`: they are the leading ones plus
`μ` times multipliers in the class. -/
theorem Controlled.endpoint (h : d.Controlled) (q : d.Produces Z) :
    p.Near (p.framesOf (d.X+Z)) (p.netOf d.θ (d.X+Z)) :=
  h.good.more h.init (h.limit q) (Eventually.of_forall fun k =>
    ⟨(d.reg k).1,(d.reg k).2,(q k).energy.nice⟩)

end Process

end Coupling

end Phase

end

end BoussinesqWholePlane.Fiber
