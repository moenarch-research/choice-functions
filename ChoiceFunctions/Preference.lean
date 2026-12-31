/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Order.WellFoundedSet
public import Mathlib.Topology.Compactness.Compact

/-!
# Preference relations and best elements

A preference relation is any relation `R` on a type of alternatives. `R x y` is read as "`x` is at
least as good as `y`". Its strict part `Strict R x y` says that `x` is better than `y`.

From a set `S` of alternatives one can choose the *greatest* elements, which are at least as good as
all others, or the *maximal* ones, for which nothing in `S` is better. Both notions agree if any two
alternatives can be compared.

## Main results

* `maximal_nonempty_iff_acyclic`: every nonempty finite set has a maximal element if and only if
  the strict preference has no cycles.
* `greatest_nonempty_iff_acyclic`: the same for greatest elements, if `R` is total. Here too it is
  the strict preference that has no cycles. Indifference may well go round in a circle.
* `maximal_nonempty_of_isCompact`: an acyclic preference has maximal elements on compact sets if the
  sets of worse alternatives are open.
* `IsWeakOrder.greatest_nonempty_of_isCompact`: a weak order has greatest elements on compact sets
  if the sets of alternatives that are at least as good as a given one are closed.

## References

* A. Sen, *Collective Choice and Social Welfare*, Holden-Day, 1970
* T. C. Bergstrom, *Maximal elements of acyclic relations on compact sets*, Journal of Economic
  Theory 10 (1975)
* M. Walker, *On the existence of maximal elements*, Journal of Economic Theory 16 (1977)
-/

@[expose] public section

namespace ChoiceFunctions

open Relation

variable {X : Type*} {R : X → X → Prop} {S T : Set X} {x y z : X}

/-- The strict part of a preference relation: `x` is at least as good as `y`, but not conversely. -/
def Strict (R : X → X → Prop) (x y : X) : Prop := R x y ∧ ¬ R y x

/-- Indifference: each of `x` and `y` is at least as good as the other one. -/
def Indiff (R : X → X → Prop) (x y : X) : Prop := R x y ∧ R y x

/-- A relation without cycles: no element is related to itself by finitely many steps. -/
def Acyclic (P : X → X → Prop) : Prop := ∀ x, ¬ TransGen P x x

/-- A weak order: a relation that is total and transitive. This is the usual notion of a rational
preference. Different alternatives may be indifferent. -/
structure IsWeakOrder (R : X → X → Prop) : Prop where
  /-- Any two alternatives can be compared. In particular `R` is reflexive. -/
  total : ∀ x y, R x y ∨ R y x
  /-- Preference is transitive. -/
  trans : ∀ x y z, R x y → R y z → R x z

/-- A preference is quasi-transitive if its strict part is transitive. Indifference need not be. -/
def QuasiTransitive (R : X → X → Prop) : Prop :=
  ∀ x y z, Strict R x y → Strict R y z → Strict R x z

/-- The greatest elements of `S`: those that are at least as good as every element of `S`. -/
def greatest (R : X → X → Prop) (S : Set X) : Set X := {x | x ∈ S ∧ ∀ y ∈ S, R x y}

/-- The maximal elements of `S`: those for which no element of `S` is better. -/
def maximal (R : X → X → Prop) (S : Set X) : Set X := {x | x ∈ S ∧ ∀ y ∈ S, ¬ Strict R y x}

instance [DecidableRel R] : DecidableRel (Strict R) :=
  fun x y => inferInstanceAs (Decidable (R x y ∧ ¬ R y x))

/-- Nothing is better than itself. -/
theorem Strict.irrefl (x : X) : ¬ Strict R x x := fun h => h.2 h.1

/-- Of two alternatives at most one is better than the other. -/
theorem Strict.asymm (h : Strict R x y) : ¬ Strict R y x := fun h' => h.2 h'.1

namespace IsWeakOrder

variable (h : IsWeakOrder R)
include h

/-- A weak order is reflexive. -/
theorem refl (x : X) : R x x := (h.total x x).elim id id

/-- In a weak order, `x` is not at least as good as `y` iff `y` is better. -/
theorem not_iff : ¬ R x y ↔ Strict R y x :=
  ⟨fun h' => ⟨(h.total x y).resolve_left h', h'⟩, fun h' => h'.2⟩

/-- If `x` is better than `y`, and `y` is at least as good as `z`, then `x` is better than `z`. -/
theorem strict_of_strict_of_le (h₁ : Strict R x y) (h₂ : R y z) : Strict R x z :=
  ⟨h.trans _ _ _ h₁.1 h₂, fun h₃ => h₁.2 (h.trans _ _ _ h₂ h₃)⟩

/-- If `x` is at least as good as `y`, and `y` is better than `z`, then `x` is better than `z`. -/
theorem strict_of_le_of_strict (h₁ : R x y) (h₂ : Strict R y z) : Strict R x z :=
  ⟨h.trans _ _ _ h₁ h₂.1, fun h₃ => h₂.2 (h.trans _ _ _ h₃ h₁)⟩

/-- The strict part of a weak order is transitive. -/
theorem quasiTransitive : QuasiTransitive R :=
  fun _ _ _ h₁ h₂ => h.strict_of_strict_of_le h₁ h₂.1

/-- Indifference for a weak order is an equivalence relation. -/
theorem indiff_equivalence : Equivalence (Indiff R) where
  refl x := ⟨h.refl x, h.refl x⟩
  symm h := ⟨h.2, h.1⟩
  trans h₁ h₂ := ⟨h.trans _ _ _ h₁.1 h₂.1, h.trans _ _ _ h₂.2 h₁.2⟩

end IsWeakOrder

/-- A quasi-transitive preference has no strict cycles. -/
theorem QuasiTransitive.acyclic (h : QuasiTransitive R) : Acyclic (Strict R) := by
  intro x hx
  have : ∀ {a b}, TransGen (Strict R) a b → Strict R a b := by
    intro a b hab
    induction hab with
    | single h => exact h
    | tail _ h₂ ih => exact h _ _ _ ih h₂
  exact Strict.irrefl x (this hx)

/-- Greatest elements of a set belong to it. -/
theorem greatest_subset : greatest R S ⊆ S := fun _ h => h.1

/-- Maximal elements of a set belong to it. -/
theorem maximal_subset : maximal R S ⊆ S := fun _ h => h.1

/-- Greatest elements are maximal. -/
theorem greatest_subset_maximal : greatest R S ⊆ maximal R S :=
  fun _ h => ⟨h.1, fun y hy h' => h'.2 (h.2 y hy)⟩

/-- If all alternatives can be compared, then greatest and maximal elements are the same. -/
theorem greatest_eq_maximal (hR : ∀ x y, R x y ∨ R y x) : greatest R S = maximal R S :=
  greatest_subset_maximal.antisymm fun x h => ⟨h.1, fun y hy => by
    by_contra hxy
    exact h.2 y hy ⟨(hR x y).resolve_left hxy, hxy⟩⟩

/-- Two greatest elements of the same set are indifferent. -/
theorem indiff_of_mem_greatest (hx : x ∈ greatest R S) (hy : y ∈ greatest R S) : Indiff R x y :=
  ⟨hx.2 y hy.1, hy.2 x hx.1⟩

/-! ### Finite sets -/

/-- If the strict preference is acyclic, then every nonempty finite set has a maximal element. -/
theorem Acyclic.maximal_nonempty (h : Acyclic (Strict R)) (hS : S.Finite) (hne : S.Nonempty) :
    (maximal R S).Nonempty := by
  have : IsStrictOrder X (TransGen (Strict R)) := { irrefl := h, trans := fun _ _ _ => .trans }
  obtain ⟨⟨x, hx⟩, -, hmin⟩ :=
    (hS.wellFoundedOn (r := TransGen (Strict R))).has_min Set.univ ⟨⟨_, hne.some_mem⟩, trivial⟩
  exact ⟨x, hx, fun y hy hyx => hmin ⟨y, hy⟩ trivial (.single hyx)⟩

/-- Every nonempty finite set has a maximal element if and only if the strict preference has no
cycles. -/
theorem maximal_nonempty_iff_acyclic :
    (∀ S : Set X, S.Finite → S.Nonempty → (maximal R S).Nonempty) ↔ Acyclic (Strict R) := by
  refine ⟨fun h x hx => ?_, fun h S => h.maximal_nonempty⟩
  -- The alternatives on a path from `a` to `b` form a finite set in which only `a` can be maximal.
  have key : ∀ {a b}, TransGen (Strict R) a b → ∃ S : Set X, S.Finite ∧ a ∈ S ∧ b ∈ S ∧
      (∃ z ∈ S, Strict R z b) ∧ ∀ y ∈ S, y = a ∨ ∃ z ∈ S, Strict R z y := by
    intro a b hab
    induction hab with
    | single h =>
      rename_i b
      refine ⟨{a, b}, by simp, by simp, by simp, ⟨a, by simp, h⟩, ?_⟩
      rintro y (rfl | rfl)
      exacts [.inl rfl, .inr ⟨a, by simp, h⟩]
    | tail _ h ih =>
      rename_i b c _
      obtain ⟨S, hS, ha, hb, -, hall⟩ := ih
      refine ⟨insert c S, hS.insert c, .inr ha, .inl rfl, ⟨b, .inr hb, h⟩, ?_⟩
      rintro y (rfl | hy)
      · exact .inr ⟨b, .inr hb, h⟩
      · exact (hall y hy).imp_right fun ⟨z, hz, hzy⟩ => ⟨z, .inr hz, hzy⟩
  obtain ⟨S, hS, hxS, -, hx', hall⟩ := key hx
  obtain ⟨m, hm, hmax⟩ := h S hS ⟨x, hxS⟩
  obtain ⟨z, hz, hzm⟩ : ∃ z ∈ S, Strict R z m := (hall m hm).elim (fun h => h ▸ hx') id
  exact hmax z hz hzm

/-- If all alternatives can be compared, then every nonempty finite set has a greatest element if
and only if the strict preference has no cycles. -/
theorem greatest_nonempty_iff_acyclic (hR : ∀ x y, R x y ∨ R y x) :
    (∀ S : Set X, S.Finite → S.Nonempty → (greatest R S).Nonempty) ↔ Acyclic (Strict R) := by
  simp only [greatest_eq_maximal hR, maximal_nonempty_iff_acyclic]

/-- A quasi-transitive preference has a maximal element above every element of a finite set, if that
element is not maximal itself. -/
theorem QuasiTransitive.exists_maximal_strict (h : QuasiTransitive R) (hS : S.Finite)
    (hx : x ∈ S) (hx' : x ∉ maximal R S) : ∃ m ∈ maximal R S, Strict R m x := by
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ S, Strict R y x := by
    by_contra! h'
    exact hx' ⟨hx, h'⟩
  obtain ⟨m, hm, hmax⟩ := h.acyclic.maximal_nonempty (S := {y | y ∈ S ∧ Strict R y x})
    (hS.subset fun _ h => h.1) ⟨y, hy, hyx⟩
  exact ⟨m, ⟨hm.1, fun z hz hzm => hmax z ⟨hz, h _ _ _ hzm hm.2⟩ hzm⟩, hm.2⟩

/-- Every nonempty finite set has a greatest element for a weak order. -/
theorem IsWeakOrder.greatest_nonempty (h : IsWeakOrder R) (hS : S.Finite) (hne : S.Nonempty) :
    (greatest R S).Nonempty :=
  (greatest_nonempty_iff_acyclic h.total).2 h.quasiTransitive.acyclic S hS hne

/-! ### Compact sets -/

section Compact

variable [TopologicalSpace X]

/-- An acyclic strict preference has maximal elements on every nonempty compact set, if for each `y`
the set of alternatives that are worse than `y` is open. This is due to Bergstrom and Walker. -/
theorem maximal_nonempty_of_isCompact (h : Acyclic (Strict R))
    (hopen : ∀ y, IsOpen {x | Strict R y x}) (hS : IsCompact S) (hne : S.Nonempty) :
    (maximal R S).Nonempty := by
  by_contra hempty
  -- Then the sets of worse alternatives cover `S`, and finitely many are enough.
  have hcov : S ⊆ ⋃ y : S, {x | Strict R y x} := fun x hx => by
    by_contra h'
    refine hempty ⟨x, hx, fun y hy hyx => h' ?_⟩
    exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, hyx⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover _ (fun y : S => hopen y) hcov
  -- A maximal one of the finitely many alternatives is worse than another one of them.
  have hfin : ((fun y : S => (y : X)) '' (t : Set S)).Finite := t.finite_toSet.image _
  have hne' : ((fun y : S => (y : X)) '' (t : Set S)).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, -⟩ := Set.mem_iUnion₂.1 (ht hx)
    exact ⟨y, y, hy, rfl⟩
  obtain ⟨_, ⟨m, -, rfl⟩, hmax⟩ := h.maximal_nonempty hfin hne'
  obtain ⟨y, hy, hym⟩ := Set.mem_iUnion₂.1 (ht m.2)
  exact hmax y ⟨y, hy, rfl⟩ hym

/-- A weak order has greatest elements on every nonempty compact set, if for each `y` the set of
alternatives that are at least as good as `y` is closed. -/
theorem IsWeakOrder.greatest_nonempty_of_isCompact (h : IsWeakOrder R)
    (hclosed : ∀ y, IsClosed {x | R x y}) (hS : IsCompact S) (hne : S.Nonempty) :
    (greatest R S).Nonempty := by
  rw [greatest_eq_maximal h.total]
  refine maximal_nonempty_of_isCompact h.quasiTransitive.acyclic (fun y => ?_) hS hne
  have : {x | Strict R y x} = {x | R x y}ᶜ := Set.ext fun x => h.not_iff.symm
  rw [this]
  exact (hclosed y).isOpen_compl

/-- Under the same condition the set of greatest elements of a compact set is compact. -/
theorem isCompact_greatest (hclosed : ∀ y, IsClosed {x | R x y}) (hS : IsCompact S) :
    IsCompact (greatest R S) := by
  have : greatest R S = S ∩ ⋂ y ∈ S, {x | R x y} := by
    ext x; simp [greatest]
  rw [this]
  exact hS.inter_right (isClosed_biInter fun y _ => hclosed y)

end Compact

end ChoiceFunctions
