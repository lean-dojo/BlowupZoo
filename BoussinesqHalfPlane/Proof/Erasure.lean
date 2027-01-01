/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Proof.Insertion

/-!
# Masks that ignore inactive angles

Each insertion adds two angles, one for the wave and one for its image across the wall. `Slots` is a
family of projections `erase k` of the label space, of norm at most one, which preserve the periods
and do not change the physical point. On the label spaces of the construction `erase k` sets the
second angle to zero in each of the last `k` insertions (in all of them if there are fewer than
`k`). The set `Slots.disk r k` is the preimage under `erase k` of the `r`-neighbourhood of the
periods; it increases with `k`. `Slots.mask` gives a cutoff supported there and invariant under
`erase k`. `Canvas.select` chooses the largest `k` up to a given bound for which the coefficient
conditions `Zone` hold on `disk r k`, and returns the localized wave with this cutoff. Its slope
profile is the explicit one of `Bump.fixedProfile`.
-/

namespace BoussinesqWholePlane.Fiber.CompactRepair.Paired

noncomputable section

open Endpoint Set Filter Topology ContinuousLinearMap

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Hom Plane P} {π : Hom P Plane} {Γ : Set P}
  {r T : ℝ} {ht : 0<T} {i : ℕ}

/-- Projections of the label space `P` that forget inactive angles without moving the physical
point. Here `ι` is the embedding of the physical plane, `Γ` the set of periods and `π` the
projection to the physical plane. In the construction (`Slots.base`, `Slots.extend`) the map `erase
k` sets to zero, in each of the last `k` insertions, the second new angle, whose covector is the
reflection of the carrier across the wall. -/
structure Slots (ι : Hom Plane P) (Γ : Set P) (π : Hom P Plane) where
  /-- The continuous linear map `erase k` of the label space, for each number `k`. -/
  erase : ℕ → Hom P P
  /-- For `k = 0` nothing is erased: `erase 0` is the identity. -/
  zero : erase 0 = ContinuousLinearMap.id ℝ P
  /-- Each `erase k` has operator norm at most `1`. -/
  norm : ∀ k, ‖erase k‖ ≤ 1
  /-- Erasing does not change the physical point: `π (erase k p) = π p`. -/
  phys : ∀ k p, π (erase k p) = π p
  /-- Each `erase k` maps periods to periods. -/
  period : ∀ k p, p ∈ Γ → erase k p ∈ Γ
  /-- For `k ≤ l`, erasing `k` and then `l` is the same as erasing `l`: `erase l ∘ erase k = erase
  l`. In particular each `erase k` is a projection. -/
  nested : ∀ {k l}, k ≤ l → ∀ p, erase l (erase k p) = erase l p
  /-- The image `ι e₁` of the horizontal unit vector `e₁ = (1, 0)` has the same norm before and
  after applying `erase k`. -/
  keep : ∀ k, ‖erase k (ι ex)‖ = ‖ι ex‖

namespace Slots

/-- The family for the physical plane itself, where there are no angles: every `erase k` is the
identity. -/
def base : Slots Rest.base {0} Rest.base where
  erase _ := ContinuousLinearMap.id ℝ _
  zero := rfl
  norm _ := norm_id_le
  phys _ _ := rfl
  period _ _ i := i
  nested _ _ := rfl
  keep _ := rfl

variable (a : Slots ι Γ π)

/-- The map `((p, x), y) ↦ ((erase k p, x), 0)` on the label space with two new angles: it sets the
second new angle to zero and applies the old map `erase k` to the old label. -/
def more (k : ℕ) : Hom ((P × ℝ) × ℝ) ((P × ℝ) × ℝ) :=
  (((a.erase k).prodMap (ContinuousLinearMap.id ℝ ℝ)).comp (fst ℝ (P × ℝ) ℝ)).prod 0

/-- On the label space with two new angles, `a.more k` applies the old `erase k`, keeps the first
new angle and sets the second to zero. -/
lemma more_val (k : ℕ) (p : (P × ℝ) × ℝ) :
    a.more k p = ((a.erase k p.1.1,p.1.2),0) := rfl

/-- The family on the label space with two new angles, for the embedding `pairDeck ι n δ`. The map
with index `0` is the identity, and the map with index `k + 1` sets the second new angle to zero and
applies the old `erase k`. The norm in the field `keep` is preserved because the covectors `n` and
`R n` have the same horizontal component, so that both new angles of the image of `e₁` are equal. -/
def extend (n : Plane) (δ : ℝ) :
    Slots (Mirror.pairDeck ι n δ) (nextPeriods (nextPeriods Γ))
      (liftAnchor (liftAnchor π)) where
  erase
    | 0 => ContinuousLinearMap.id ℝ _
    | k+1 => a.more k
  zero := rfl
  norm := by
    rintro (_|k)
    · exact norm_id_le
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    have h := (a.erase k).le_of_opNorm_le (a.norm k) p.1.1
    rw [one_mul] at h
    change ‖a.more k p‖ ≤ _
    simp only [one_mul,more_val,Prod.norm_def,norm_zero]
    exact max_le_max (max_le_max h le_rfl) (norm_nonneg _)
  phys := by
    rintro (_|k) p
    · rfl
    exact a.phys k _
  period := by
    rintro (_|k) p h
    · exact h
    exact ⟨⟨a.period k _ h.1.1,h.1.2⟩,0,Int.cast_zero⟩
  nested := by
    rintro (_|k) (_|l) h p
    · rfl
    · rfl
    · omega
    change a.more l (a.more k p) = a.more l p
    simp only [more_val,a.nested (Nat.le_of_succ_le_succ h)]
  keep := by
    rintro (_|k)
    · rfl
    have j : carrier (Mirror.map .R n) ex = carrier n ex := by
      rw [carrier_x,carrier_x,Mirror.coord]
      simp [Mirror.sx]
    change ‖a.more k ((ι ex,δ⁻¹ • carrier n ex),δ⁻¹ • carrier (Mirror.map .R n) ex)‖ =
      ‖((ι ex,δ⁻¹ • carrier n ex),δ⁻¹ • carrier (Mirror.map .R n) ex)‖
    simp only [more_val,Prod.norm_def,norm_zero,a.keep,j]
    rw [max_eq_left ((norm_nonneg _).trans (le_max_left _ _)),max_eq_left (le_max_right _ _)]

/-- The set of labels `p` for which `erase k p` lies within distance `r` of some period in `Γ`. -/
def disk (r : ℝ) (k : ℕ) := a.erase k ⁻¹' patchSet Γ r

/-- When nothing is erased, `disk r 0` is the closed `r`-neighbourhood `patchSet Γ r` of the
periods. -/
lemma first (r : ℝ) : a.disk r 0 = patchSet Γ r := by rw [disk,a.zero]; rfl

/-- If `π` satisfies `Anchor ι Γ π`, every label `p` in `disk r k` has physical point of norm `‖π p‖
≤ r`, for every `k`. -/
lemma location (o : Anchor ι Γ π) (k : ℕ) (p : P) (h : p ∈ a.disk r k) : ‖π p‖ ≤ r := by
  obtain ⟨z,u,v⟩ := h
  have j := π.le_of_opNorm_le o.norm (a.erase k p-z)
  rw [map_sub,o.zero _ u,sub_zero,a.phys,one_mul] at j
  exact j.trans v

/-- The sets increase with both parameters: if `k ≤ l` and `r' ≤ r`, then `disk r' k ⊆ disk r l`. -/
lemma sub {r' : ℝ} {k l : ℕ} (h : k ≤ l) (e : r' ≤ r) :
    a.disk r' k ⊆ a.disk r l := by
  rintro p ⟨z,u,v⟩
  refine ⟨a.erase l z,a.period l z u,?_⟩
  have j := (a.erase l).le_of_opNorm_le (a.norm l) (a.erase k p - z)
  rw [map_sub,a.nested h,one_mul] at j
  exact (j.trans v).trans e

/-- If `k ≤ l + 1` and `r' ≤ r`, then the set `disk r' k` of the extended family lies in the
cylinder over the old set `disk r l`, with no restriction on the two new angles. -/
lemma below {r' : ℝ} {k l : ℕ} (n : Plane) (δ : ℝ) (h : k ≤ l+1) (e : r' ≤ r) :
    (a.extend n δ).disk r' k ⊆ tube (tube (a.disk r l)) := by
  intro p hp
  obtain ⟨z,u,v⟩ := (a.extend n δ).sub h e hp
  have j : ‖(a.more l p - z).1.1‖ ≤ r :=
    (le_max_left _ _).trans ((le_max_left _ _).trans v)
  exact ⟨⟨⟨z.1.1,u.1.1,j⟩,mem_univ _⟩,mem_univ _⟩

/-- Cutoffs that ignore erased angles. Given a `Canvas ι Γ i`, `T > 0` and `0 < r ≤ 1/4`, for every
`k` there is a field `f` on `P × [0,T]` which is a `Mask` for `disk r k` (zero outside, values in
`[0,1]`, equal to `1` at the origin), is independent of time and `Γ`-periodic, has Gevrey size at
most `Bump.cost^(i+2)` at radius `r/16`, and satisfies `f (erase k p) = f p` for all `p`. -/
lemma mask (c : Canvas ι Γ i) (k : ℕ) (ht : 0<T) (p : 0<r) (b : r ≤ 1/4) :
    ∃ f : Field P T, Fiber.Mask (a.disk r k) f ∧ Step ht f 0 ∧ Repeats Γ f ∧
      Bound (r/16) (Bump.cost^(i+2)) f ∧ ∀ x, f (a.erase k x) = f x := by
  obtain ⟨f,m,s,y,w⟩ := c.mask ht r p b
  refine ⟨f ∘ a.erase k,⟨fun x h => m.support _ h,fun x => m.nn _,fun x => m.le _,?_⟩,
    fun x => s _,?_,w.restrict _ w.rad (mul_le_of_le_one_right w.rad.le (a.norm k)),?_⟩
  · simpa only [Function.comp_apply,map_zero] using m.one
  · intro z u x
    simp only [Function.comp_apply,map_add,y _ (a.period k z u)]
  intro x
  exact congrArg f (a.nested (le_refl k) x)

end Slots

/-- If a property `F` of natural numbers holds at `0`, then among the numbers `k ≤ m` with `F k`
there is a largest one. -/
lemma maximumZone (F : ℕ → Prop) (m : ℕ) (h : F 0) :
    ∃ k, k ≤ m ∧ F k ∧ ∀ j ≤ m, F j → j ≤ k := by
  classical
  exact ⟨Nat.findGreatest F m,Nat.findGreatest_le m,Nat.findGreatest_spec (Nat.zero_le m) h,
    fun _ b c => Nat.le_findGreatest b c⟩

end

end BoussinesqWholePlane.Fiber.CompactRepair.Paired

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

variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {c j' : Cycle} {i' : ℕ} {p : P}

open CompactRepair CompactRepair.Paired

variable {R C' b' σ' e' : ℝ}

/-- Construction of the localized wave with the largest admissible number of erased angles. The
hypotheses are a `Canvas`, a family `deck` of `Slots`, an `Anchor`, a `Material` solution `(θ, X)`,
a beam `d` in resonance with it in the direction `n ≠ 0` with `‖n‖ ≤ R` and `|(n · n)⁻¹| ≤ R`, the
beam bounds `Control`, the numerical conditions `Suit`, an amplitude `0 < e ≤ e'`, a central time
weight of size at most `A`, and a central pressure coefficient at most `σ'`.

Then for every `m₀` there are `j₀ ≤ m₀` and a cutoff `f`, invariant under `erase j₀`, such that `f`
and the explicit profile `prim (pulse b')` with its primitive form a `Sprout` supported in `disk b'
j₀`, at radius `b'/16`. Moreover `j₀` is maximal: every `j' ≤ m₀` for which the conditions `Zone`
with tolerance `σ'` hold on `disk b' j'` satisfies `j' ≤ j₀`. Under these hypotheses the conditions
hold for `j' = 0`, so the choice is possible. -/
lemma Canvas.select {L' : ℝ} (a : Canvas ι Γ i')
    {π : Hom P Plane} (deck : Slots ι Γ π) (anc : Anchor ι Γ π) (m₀ : ℕ)
    (m : Material ι Γ ht i' s R θ X)
    (w : Resonance d (frames ι X) (grad ι θ) n)
    (k : d.Control s (arc R) C')
    (j : ‖n‖ ≤ R) (o : |(pair n n)⁻¹| ≤ R) (l' : n≠0)
    (y : Suit T l R A N s b' e' L' σ' i')
    (z : 0<e) (i : e≤e') (v : ‖(gauges (d.first z) 0).w‖ ≤ A)
    (u' : ∀ t, d.torque (frames ι X) n e 0 t ≤ σ') :
    ∃ j₀ ≤ m₀, ∃ f,
      let u := prim (Bump.pulse (P:=P) (T:=T) b')
      Sprout d ι Γ θ X n z f u (prim u) (deck.disk b' j₀) (b'/16) A N i' σ' L' ∧
      (∀ p, f (deck.erase j₀ p) = f p) ∧
      ∀ j' ≤ m₀, Zone d (frames ι X) (grad ι θ) n e σ' (deck.disk b' j') → j' ≤ j₀ := by
  have p := y.width
  have b := y.short
  have h := show 0<b'/16 by positivity
  let F (j₀ : ℕ) := Zone d (frames ι X) (grad ι θ) n e σ' (deck.disk b' j₀)
  have base : F 0 := by
    rw [show F 0 = Zone d (frames ι X) (grad ι θ) n e σ' (deck.disk b' 0) from rfl,
      deck.first]
    exact (y.small.lower z.le i m.pos p).zone w m.sheet m.stored j k patchSet_center z v
  obtain ⟨j₀,hj,r',best⟩ := maximumZone F m₀ base
  change Zone d (frames ι X) (grad ι θ) n e σ' (deck.disk b' j₀) at r'
  obtain ⟨f,hf,sf,rf,cf,ff⟩ := deck.mask a j₀ ht p b
  obtain ⟨pro,slo,ax⟩ := Bump.fixedProfile ht a.zero p b y.slope y.one y.cost2 h le_rfl
  have tile : Tile ι (deck.disk b' j₀) 4 :=
    (Tile.box π anc.right (fun q j => (deck.location anc j₀ q j).trans (b.trans
      (by norm_num : (1:ℝ)/4 ≤ 1))) zero_le_one).mono (by norm_num)
  have closed : IsClosed (deck.disk b' j₀) := (a.closed _).preimage (deck.erase j₀).continuous
  refine ⟨j₀,hj,f,⟨(m.shrink h y.rad).mono y.arch,?_,hf,tile.mono y.tile,
    r',y.zero,slo,ax,u'⟩,ff,best⟩
  exact ⟨w,j.trans y.arch,o.trans y.arch,l',⟨_,_,k.shrink h y.rad⟩,closed,r'.nearby,
    v,hf.support,cf.mono y.cost1,sf,rf,pro⟩

end

end BoussinesqWholePlane.Fiber
