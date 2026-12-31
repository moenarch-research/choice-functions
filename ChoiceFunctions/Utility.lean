/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ChoiceFunctions.Preference
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Utility functions

A real function `u` *represents* a preference if `R x y` holds exactly if `u y ≤ u x`. Only weak
orders can be represented. Every weak order on a countable set can be, already with rational values.
In general the condition is that there is a countable set of alternatives that is dense for the
preference (Debreu). The lexicographic order of the plane violates it.

Density is meant in Debreu's sense: if `x` is better than `y`, then some `d` in the countable set
lies between them, where `d` may be indifferent to `x` or to `y`. So jumps, with nothing strictly
between `x` and `y`, are allowed, but the countable set then contains an element indifferent to `x`
or to `y`. If `d` had to lie strictly between them, then the condition would not be necessary: it
would fail for the integers, which have a utility function.

## Main results

* `IsWeakOrder.exists_rat_utility`: utilities on countable sets.
* `exists_utility_iff`: a weak order has a utility function if and only if a countable set of
  alternatives is order dense.
* `not_represents_lexicographic`: the lexicographic preference on `ℝ × ℝ` has no utility function.
* `Represents.iff_exists_strictMonoOn`: utilities are unique up to strictly increasing
  transformations.
* `exists_near_optimal`: a supremum that is not attained can still be approached.

## References

* G. Debreu, *Representation of a preference ordering by a numerical function*, in: Decision
  Processes, Wiley, 1954
* G. Debreu, *Theory of Value*, Wiley, 1959
-/

@[expose] public section

namespace ChoiceFunctions

variable {X : Type*} {R : X → X → Prop} {S : Set X}

/-- The function `u` represents the preference `R`: `x` is at least as good as `y` exactly if its
utility is at least as large. -/
def Represents {K : Type*} [LE K] (u : X → K) (R : X → X → Prop) : Prop :=
  ∀ x y, R x y ↔ u y ≤ u x

namespace Represents

variable {K : Type*} [LinearOrder K] {u : X → K}

/-- If `u` represents `R`, then `x` is better than `y` iff its utility is larger. -/
theorem strict_iff (h : Represents u R) (x y : X) : Strict R x y ↔ u y < u x := by
  rw [Strict, h, h, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- Only weak orders have a utility function. -/
theorem isWeakOrder (h : Represents u R) : IsWeakOrder R where
  total x y := by rw [h, h]; exact le_total _ _
  trans x y z := by rw [h, h, h]; exact fun h₁ h₂ => h₂.trans h₁

/-- The greatest elements are those that maximise the utility. -/
theorem mem_greatest_iff (h : Represents u R) {x : X} :
    x ∈ greatest R S ↔ x ∈ S ∧ IsMaxOn u S x := by
  rw [greatest, Set.mem_ofPred_eq, isMaxOn_iff]
  simp only [h x]

/-- Two functions represent the same preference if and only if one is a strictly increasing
transformation of the other. -/
theorem iff_exists_strictMonoOn {u v : X → ℝ} (h : Represents u R) :
    Represents v R ↔ ∃ φ : ℝ → ℝ, StrictMonoOn φ (Set.range u) ∧ v = φ ∘ u := by
  constructor
  · intro hv
    have hlt : ∀ x y, u x < u y → v x < v y := fun x y hxy =>
      (hv.strict_iff y x).1 ((h.strict_iff y x).2 hxy)
    have heq : ∀ x y, u x = u y → v x = v y := fun x y hxy =>
      ((hv y x).1 ((h y x).2 hxy.le)).antisymm ((hv x y).1 ((h x y).2 hxy.ge))
    refine ⟨Function.extend u v 0, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      have hf : v.FactorsThrough u := fun x y => heq x y
      rw [hf.extend_apply, hf.extend_apply]
      exact hlt x y hxy
    · have hf : v.FactorsThrough u := fun x y => heq x y
      ext x; exact (hf.extend_apply 0 x).symm
  · rintro ⟨φ, hφ, rfl⟩ x y
    rw [h, Function.comp_apply, Function.comp_apply, hφ.le_iff_le ⟨y, rfl⟩ ⟨x, rfl⟩]

end Represents

/-- Every weak order on a countable set has a utility function with rational values. -/
theorem IsWeakOrder.exists_rat_utility [Countable X] (h : IsWeakOrder R) :
    ∃ u : X → ℚ, Represents u R := by
  classical
  let _ : Preorder X :=
    { le := fun x y => R y x
      le_refl := h.refl
      le_trans := fun x y z hxy hyz => h.trans _ _ _ hyz hxy }
  have : @Std.Total X (· ≤ ·) := ⟨fun x y => h.total y x⟩
  have : Countable (Antisymmetrization X (· ≤ ·)) := Quotient.countable
  obtain ⟨f⟩ := Order.embedding_from_countable_to_dense (α := Antisymmetrization X (· ≤ ·)) (β := ℚ)
  refine ⟨fun x => f (toAntisymmetrization (· ≤ ·) x), fun x y => ?_⟩
  rw [f.le_iff_le]
  exact Iff.rfl

/-- A countable set of alternatives that is dense for the preference: between any `x` and a worse
`y` there is a member `d` with `R x d` and `R d y`. It may be indifferent to `x` or to `y`, or be
one of them. This is the condition of Debreu. -/
def OrderSeparable (R : X → X → Prop) : Prop :=
  ∃ D : Set X, D.Countable ∧ ∀ x y, Strict R x y → ∃ d ∈ D, R x d ∧ R d y

/-- If a weak order has a countable order dense set, then it has a utility function. -/
theorem IsWeakOrder.exists_utility (h : IsWeakOrder R) (hsep : OrderSeparable R) :
    ∃ u : X → ℝ, Represents u R := by
  classical
  obtain ⟨D, hD, hdense⟩ := hsep
  have := hD.toEncodable
  obtain ⟨w, hw, _, hsum, -⟩ := posSumOfEncodable (one_pos (α := ℝ)) D
  -- Add up the weights of all members of `D` that are not better than `x`, and once more the
  -- weights of those that are worse.
  let g : X → D → ℝ := fun x d => (if R x d then w d else 0) + (if Strict R x d then w d else 0)
  have hg0 : ∀ x d, 0 ≤ g x d := fun x d => by
    have := (hw d).le
    simp only [g]; split_ifs <;> simp [this]
  have hg2 : ∀ x d, g x d ≤ w d + w d := fun x d => by
    have := (hw d).le
    simp only [g]; split_ifs <;> simp [this]
  have hs : ∀ x, Summable (g x) := fun x =>
    .of_nonneg_of_le (hg0 x) (hg2 x) (hsum.summable.add hsum.summable)
  have hmono : ∀ x y, R x y → ∀ d, g y d ≤ g x d := by
    intro x y hxy d
    have h1 : R y d → R x d := h.trans _ _ _ hxy
    have h2 : Strict R y d → Strict R x d := h.strict_of_le_of_strict hxy
    have := (hw d).le
    refine add_le_add ?_ ?_
    · split_ifs <;> first | rfl | assumption | exact absurd (h1 ‹_›) ‹_›
    · split_ifs <;> first | rfl | assumption | exact absurd (h2 ‹_›) ‹_›
  refine ⟨fun x => ∑' d, g x d, fun x y => ⟨fun hxy => ?_, fun hle => ?_⟩⟩
  · exact (hs y).tsum_le_tsum (hmono x y hxy) (hs x)
  · by_contra hxy
    have hyx := h.not_iff.1 hxy
    obtain ⟨d, hd, h1, h2⟩ := hdense y x hyx
    refine hle.not_gt (Summable.tsum_lt_tsum (i := (⟨d, hd⟩ : D))
      (hmono y x hyx.1) ?_ (hs x) (hs y))
    have hw' := hw ⟨d, hd⟩
    simp only [g]
    by_cases h3 : R x d
    · -- Then `d` is indifferent to `x`, so it is worse than `y`.
      have h4 : Strict R y d := h.strict_of_strict_of_le hyx h3
      have h5 : ¬ Strict R x d := fun h5 => h5.2 h2
      simp [h1, h3, h4, h5, hw']
    · have h5 : ¬ Strict R x d := fun h5 => h3 h5.1
      simp only [h1, h3, h5, ite_true, ite_false, add_zero]
      split_ifs <;> linarith

/-- If a preference has a utility function, then a countable set is order dense. -/
theorem Represents.orderSeparable {u : X → ℝ} (h : Represents u R) : OrderSeparable R := by
  classical
  -- One alternative with a utility between `p` and `q`, if there is one.
  have h1 : ∀ pq : ℚ × ℚ, ∃ S : Set X, S.Countable ∧
      ((∃ z, (pq.1 : ℝ) < u z ∧ u z < pq.2) → ∃ z ∈ S, (pq.1 : ℝ) < u z ∧ u z < pq.2) := by
    intro pq
    by_cases hz : ∃ z, (pq.1 : ℝ) < u z ∧ u z < pq.2
    · obtain ⟨z, hz⟩ := hz
      exact ⟨{z}, Set.countable_singleton z, fun _ => ⟨z, rfl, hz⟩⟩
    · exact ⟨∅, Set.countable_empty, fun h => absurd h hz⟩
  -- One alternative with the least utility above `p`, if there is one.
  have h2 : ∀ p : ℚ, ∃ S : Set X, S.Countable ∧
      ((∃ z, (p : ℝ) < u z ∧ ∀ b, (p : ℝ) < u b → u z ≤ u b) →
        ∃ z ∈ S, (p : ℝ) < u z ∧ ∀ b, (p : ℝ) < u b → u z ≤ u b) := by
    intro p
    by_cases hz : ∃ z, (p : ℝ) < u z ∧ ∀ b, (p : ℝ) < u b → u z ≤ u b
    · obtain ⟨z, hz⟩ := hz
      exact ⟨{z}, Set.countable_singleton z, fun _ => ⟨z, rfl, hz⟩⟩
    · exact ⟨∅, Set.countable_empty, fun h => absurd h hz⟩
  choose S₁ hS₁ hS₁' using h1
  choose S₂ hS₂ hS₂' using h2
  refine ⟨(⋃ pq, S₁ pq) ∪ ⋃ p, S₂ p,
    (Set.countable_iUnion hS₁).union (Set.countable_iUnion hS₂), fun x y hxy => ?_⟩
  have hlt := (h.strict_iff x y).1 hxy
  by_cases hz : ∃ z, u y < u z ∧ u z < u x
  · obtain ⟨z, hyz, hzx⟩ := hz
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hyz
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hzx
    obtain ⟨d, hd, hpd, hdq⟩ := hS₁' (p, q) ⟨z, hp2, hq1⟩
    exact ⟨d, .inl (Set.mem_iUnion.2 ⟨_, hd⟩), (h x d).2 (hdq.trans hq2).le,
      (h d y).2 (hp1.trans hpd).le⟩
  · push Not at hz
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hlt
    obtain ⟨d, hd, hpd, hmin⟩ := hS₂' p ⟨x, hp2, fun b hb => hz b (hp1.trans hb)⟩
    exact ⟨d, .inr (Set.mem_iUnion.2 ⟨_, hd⟩), (h x d).2 (hmin x hp2),
      (h d y).2 (hp1.trans hpd).le⟩

/-- Debreu's theorem: a preference has a real utility function if and only if it is a weak order
with a countable order dense set. The function need not be continuous. Debreu's theorem on
continuous utility functions is a different one and is not proved here. -/
theorem exists_utility_iff :
    (∃ u : X → ℝ, Represents u R) ↔ IsWeakOrder R ∧ OrderSeparable R :=
  ⟨fun ⟨_, h⟩ => ⟨h.isWeakOrder, h.orderSeparable⟩, fun h => h.1.exists_utility h.2⟩

/-! ### The lexicographic preference -/

/-- The lexicographic preference on the plane: more of the first good is better, and the second good
matters only for equal amounts of the first. -/
def lexicographic (x y : ℝ × ℝ) : Prop := y.1 < x.1 ∨ y.1 = x.1 ∧ y.2 ≤ x.2

/-- The lexicographic preference is a weak order. -/
theorem isWeakOrder_lexicographic : IsWeakOrder lexicographic where
  total x y := by
    rcases lt_trichotomy x.1 y.1 with h | h | h
    · exact .inr (.inl h)
    · exact (le_total y.2 x.2).imp (fun h' => .inr ⟨h.symm, h'⟩) fun h' => .inr ⟨h, h'⟩
    · exact .inl (.inl h)
  trans x y z := by
    rintro (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
    · exact .inl (k.trans h)
    · exact .inl (k.trans_lt h)
    · exact .inl (k.trans_eq h)
    · exact .inr ⟨k.trans h, k'.trans h'⟩

/-- The lexicographic preference is a weak order without a real utility function. -/
theorem not_represents_lexicographic (u : ℝ × ℝ → ℝ) : ¬ Represents u lexicographic := by
  intro h
  -- For each `a` choose a rational number between the utilities of `(a, 0)` and `(a, 1)`.
  have h1 : ∀ a : ℝ, u (a, 0) < u (a, 1) := fun a =>
    (h.strict_iff (a, 1) (a, 0)).1 ⟨.inr ⟨rfl, zero_le_one⟩, by simp [lexicographic]⟩
  choose q hq1 hq2 using fun a => exists_rat_btwn (h1 a)
  have hmono : StrictMono q := fun a b hab => by
    have h2 : u (a, 1) ≤ u (b, 0) := (h (b, 0) (a, 1)).1 (.inl hab)
    exact_mod_cast (hq2 a).trans_le (h2.trans (hq1 b).le)
  exact not_countable (α := ℝ) hmono.injective.countable

/-! ### Suprema that are not attained -/

/-- An upper semicontinuous utility attains its maximum on every nonempty compact set. -/
theorem Represents.greatest_nonempty_of_isCompact [TopologicalSpace X] {u : X → ℝ}
    (h : Represents u R) (hu : UpperSemicontinuous u) (hS : IsCompact S) (hne : S.Nonempty) :
    (greatest R S).Nonempty := by
  refine h.isWeakOrder.greatest_nonempty_of_isCompact (fun y => ?_) hS hne
  simp only [h _ y]
  exact upperSemicontinuous_iff_isClosed_preimage.1 hu (u y)

/-- If the utilities on `S` are bounded, then there are elements of `S` that are optimal up to any
given positive tolerance, even if there is no optimal one. -/
theorem exists_near_optimal {u : X → ℝ} (hne : S.Nonempty) (hb : BddAbove (u '' S)) {ε : ℝ}
    (hε : 0 < ε) : ∃ x ∈ S, ∀ y ∈ S, u y < u x + ε := by
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ :=
    exists_lt_of_lt_csSup (hne.image u) (sub_lt_self (sSup (u '' S)) hε)
  exact ⟨x, hx, fun y hy => by linarith [le_csSup hb (Set.mem_image_of_mem u hy)]⟩

end ChoiceFunctions
