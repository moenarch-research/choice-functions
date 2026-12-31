/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ChoiceFunctions.Arrow
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

/-!
# Majority voting

For two alternatives, simple majority voting is characterised by May's theorem. A ballot is `1` for
the first alternative, `-1` for the second one and `0` for an abstention, and a voting rule takes
the ballots to one of these three values, where `0` is a tie.

For more alternatives one can compare each pair by majority. The result is a total relation that
satisfies the Pareto principle and independence, but it can have cycles (Condorcet). So it is no
social welfare function in the sense of Arrow.

## Main results

* `may`: a voting rule is anonymous, neutral and positively responsive if and only if it is simple
  majority voting.
* `exists_condorcet_cycle`: with three alternatives and three voters the majority can be cyclic.
* `CondorcetWinner.unique`: there is at most one Condorcet winner.

## References

* K. O. May, *A set of independent necessary and sufficient conditions for simple majority
  decision*, Econometrica 20 (1952)
* A. Sen, *Collective Choice and Social Welfare*, Holden-Day, 1970
-/

@[expose] public section

namespace ChoiceFunctions

open Finset

/-! ### May's theorem -/

section May

variable {ι : Type*} (f : (ι → SignType) → SignType)

/-- All voters count the same: exchanging the ballots does not change the result. -/
def Anonymous : Prop := ∀ (σ : Equiv.Perm ι) v, f (v ∘ σ) = f v

/-- Both alternatives are treated the same: if all ballots are reversed, then so is the result. -/
def Neutral : Prop := ∀ v, f (-v) = -f v

/-- Positive responsiveness: if the result is a tie or in favour of the first alternative, and one
voter changes the ballot in favour of the first alternative, then the first alternative wins. This
includes the change from a vote for the second alternative to an abstention. -/
def PositivelyResponsive [DecidableEq ι] : Prop :=
  ∀ v i s, v i < s → 0 ≤ f v → f (Function.update v i s) = 1

/-- Simple majority voting: the sign of the number of votes for the first alternative minus the
number of votes for the second one. -/
def simpleMajority [Fintype ι] (v : ι → SignType) : SignType := SignType.sign (∑ i, (v i : ℤ))

variable {f}

/-- Two lists of ballots in which every ballot occurs equally often differ by a permutation of the
voters. -/
theorem exists_perm_of_card_fiber [Fintype ι] {α : Type*} [DecidableEq α] {v w : ι → α}
    (h : ∀ a, #{i | v i = a} = #{i | w i = a}) : ∃ σ : Equiv.Perm ι, w ∘ σ = v := by
  have e : ∀ a, {i // v i = a} ≃ {i // w i = a} := fun a =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h a])
  refine ⟨(Equiv.sigmaFiberEquiv v).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv w)), ?_⟩
  ext i
  exact (e (v i) ⟨i, rfl⟩).2

section Fintype

variable [Fintype ι]

/-- The sum of the ballots is the number of votes for the first alternative minus the number of
votes for the second one. -/
theorem sum_eq_card_sub_card (v : ι → SignType) :
    ∑ i, (v i : ℤ) = (#{i | v i = 1} : ℤ) - #{i | v i = -1} := by
  rw [card_filter, card_filter]
  rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  generalize v i = s
  revert s
  decide

/-- An anonymous and neutral rule gives a tie if both alternatives have the same number of votes. -/
theorem eq_zero_of_sum_eq_zero (ha : Anonymous f) (hn : Neutral f) {v : ι → SignType}
    (h : ∑ i, (v i : ℤ) = 0) : f v = 0 := by
  rw [sum_eq_card_sub_card, sub_eq_zero, Nat.cast_inj] at h
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm ι, v ∘ σ = -v := by
    refine exists_perm_of_card_fiber fun a => ?_
    simp only [Pi.neg_apply, neg_eq_iff_eq_neg]
    rcases a.trichotomy with rfl | rfl | rfl
    · rw [neg_neg, h]
    · rw [neg_zero]
    · exact h.symm
  have h1 := ha σ v
  rw [hσ, hn] at h1
  exact SignType.neg_eq_self_iff.1 h1

variable [DecidableEq ι]

/-- A rule with May's conditions takes the first alternative if it has more votes. -/
theorem eq_one_of_sum_pos (ha : Anonymous f) (hn : Neutral f) (hr : PositivelyResponsive f)
    (n : ℕ) (v : ι → SignType) (h : ∑ i, (v i : ℤ) = n + 1) : f v = 1 := by
  -- Take one vote away from the first alternative. It is enough that it does not lose then.
  have key : ∀ v : ι → SignType, 0 < ∑ i, (v i : ℤ) →
      (∀ w : ι → SignType, ∑ i, (w i : ℤ) = ∑ i, (v i : ℤ) - 1 → 0 ≤ f w) → f v = 1 := by
    intro v h hw
    obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < (v i : ℤ) := by
      by_contra! h'
      exact absurd (sum_nonpos h') (not_le.2 h)
    have hi1 : v i = 1 := by
      revert hi; generalize v i = s; revert s; decide
    have hsum : ∑ j, (Function.update v i 0 j : ℤ) = ∑ j, (v j : ℤ) - 1 := by
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => (v j : ℤ)) (mem_univ i),
        Function.update_self, hi1]
      have : ∑ j ∈ univ.erase i, (Function.update v i 0 j : ℤ) = ∑ j ∈ univ.erase i, (v j : ℤ) :=
        sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
      rw [this]; simp
    have h1 := hr (Function.update v i 0) i 1 (by rw [Function.update_self]; decide) (hw _ hsum)
    rwa [Function.update_idem, show Function.update v i 1 = v by
      rw [← hi1, Function.update_eq_self]] at h1
  induction n generalizing v with
  | zero =>
    exact key v (by rw [h]; simp) fun w hw =>
      (eq_zero_of_sum_eq_zero ha hn (by rw [hw, h]; simp)).ge
  | succ n ih =>
    refine key v (by rw [h]; positivity) fun w hw => ?_
    rw [ih w (by rw [hw, h]; push_cast; ring)]
    decide

omit [DecidableEq ι] in
/-- Simple majority voting counts all voters the same. -/
theorem anonymous_simpleMajority : Anonymous (simpleMajority (ι := ι)) := fun σ v => by
  simp only [simpleMajority, Function.comp_apply]
  rw [Equiv.sum_comp σ fun i => (v i : ℤ)]

omit [DecidableEq ι] in
/-- Simple majority voting treats both alternatives the same. -/
theorem neutral_simpleMajority : Neutral (simpleMajority (ι := ι)) := fun v => by
  simp only [simpleMajority, Pi.neg_apply, SignType.coe_neg, sum_neg_distrib, Left.sign_neg]

/-- In simple majority voting a single vote breaks a tie. -/
theorem positivelyResponsive_simpleMajority : PositivelyResponsive (simpleMajority (ι := ι)) := by
  intro v i s hs h
  rw [simpleMajority, sign_nonneg_iff] at h
  rw [simpleMajority, sign_eq_one_iff]
  refine h.trans_lt (sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, ?_⟩)
  · rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      revert hs; generalize v j = r; revert r s; decide
    · rw [Function.update_of_ne hj]
  · rw [Function.update_self]
    revert hs; generalize v i = r; revert r s; decide

/-- May's theorem: simple majority voting is the only rule for two alternatives that is anonymous,
neutral and positively responsive. -/
theorem may : Anonymous f ∧ Neutral f ∧ PositivelyResponsive f ↔ f = simpleMajority := by
  constructor
  · rintro ⟨ha, hn, hr⟩
    have hpos : ∀ v : ι → SignType, 0 < ∑ i, (v i : ℤ) → f v = 1 := fun v h =>
      eq_one_of_sum_pos ha hn hr (∑ i, (v i : ℤ) - 1).toNat v (by lia)
    ext v
    rcases lt_trichotomy (∑ i, (v i : ℤ)) 0 with h | h | h
    · have h1 := hpos (-v) (by simpa [SignType.coe_neg] using h)
      rw [hn, neg_eq_iff_eq_neg] at h1
      rw [h1, simpleMajority, sign_neg h]
    · rw [eq_zero_of_sum_eq_zero ha hn h, simpleMajority, h, sign_zero]
    · rw [hpos v h, simpleMajority, sign_pos h]
  · rintro rfl
    exact ⟨anonymous_simpleMajority, neutral_simpleMajority, positivelyResponsive_simpleMajority⟩

end Fintype

end May

/-! ### Pairwise majority -/

section Pairwise

variable {ι X : Type*} [Fintype ι]

open scoped Classical in
/-- The majority relation: at least as many voters prefer `x` to `y` as prefer `y` to `x`. Voters
who are indifferent do not count. -/
def majority (p : ι → WeakOrder X) (x y : X) : Prop :=
  #{i | (p i).Prefers y x} ≤ #{i | (p i).Prefers x y}

/-- A (strict) Condorcet winner beats every other alternative by a majority. Ties are not enough. -/
def CondorcetWinner (p : ι → WeakOrder X) (x : X) : Prop := ∀ y, y ≠ x → Strict (majority p) x y

variable {p q : ι → WeakOrder X} {x y : X}

/-- The majority relation compares any two alternatives. -/
theorem majority_total (p : ι → WeakOrder X) (x y : X) : majority p x y ∨ majority p y x :=
  le_total _ _

open scoped Classical in
/-- A strict majority means that more voters prefer `x` to `y` than `y` to `x`. -/
theorem strict_majority_iff :
    Strict (majority p) x y ↔ #{i | (p i).Prefers y x} < #{i | (p i).Prefers x y} :=
  ⟨fun h => not_le.1 h.2, fun h => ⟨h.le, not_le.2 h⟩⟩

open scoped Classical in
/-- For each pair the majority relation is the simple majority rule of May's theorem. -/
theorem majority_iff_simpleMajority : majority p x y ↔
    0 ≤ simpleMajority fun i =>
      if (p i).Prefers x y then 1 else if (p i).Prefers y x then -1 else 0 := by
  rw [simpleMajority, sign_nonneg_iff, sum_eq_card_sub_card, sub_nonneg, Nat.cast_le, majority]
  have h1 : ∀ i, (if (p i).Prefers x y then (1 : SignType) else
      if (p i).Prefers y x then -1 else 0) = 1 ↔ (p i).Prefers x y := fun i => by
    split_ifs <;> simp_all
  have h2 : ∀ i, (if (p i).Prefers x y then (1 : SignType) else
      if (p i).Prefers y x then -1 else 0) = -1 ↔ (p i).Prefers y x := fun i => by
    by_cases h : (p i).Prefers x y
    · simp [h, h.not_prefers]
    · simp [h]
  simp only [h1, h2]

/-- The majority relation satisfies the Pareto principle. -/
theorem majority_pareto [Nonempty ι] (h : ∀ i, (p i).Prefers x y) : Strict (majority p) x y := by
  classical
  rw [strict_majority_iff]
  have h1 : ∀ i, ¬ (p i).Prefers y x := fun i => (h i).not_prefers
  simp [h, h1, Fintype.card_pos]

/-- The majority relation is independent of irrelevant alternatives. -/
theorem majority_iia (h : ∀ i, ((p i).rel x y ↔ (q i).rel x y) ∧ ((p i).rel y x ↔ (q i).rel y x)) :
    majority p x y ↔ majority q x y := by
  classical
  have h1 : ∀ i, (p i).Prefers x y ↔ (q i).Prefers x y := fun i =>
    and_congr (h i).1 (not_congr (h i).2)
  have h2 : ∀ i, (p i).Prefers y x ↔ (q i).Prefers y x := fun i =>
    and_congr (h i).2 (not_congr (h i).1)
  simp only [majority, h1, h2]

/-- There is at most one Condorcet winner. -/
theorem CondorcetWinner.unique (hx : CondorcetWinner p x) (hy : CondorcetWinner p y) : x = y := by
  by_contra h
  exact (hx y (Ne.symm h)).asymm (hy x h)

/-- A Condorcet winner is the only greatest element of the majority relation. -/
theorem CondorcetWinner.greatest_eq (hx : CondorcetWinner p x) :
    greatest (majority p) Set.univ = {x} := by
  ext y
  constructor
  · rintro ⟨-, h⟩
    by_contra hyx
    exact (hx y hyx).2 (h x trivial)
  · rintro rfl
    refine ⟨trivial, fun z _ => ?_⟩
    by_cases h : z = y
    · subst h; exact (majority_total p z z).elim id id
    · exact (hx z h).1

/-- The paradox of Condorcet. For any three different alternatives there are preferences of three
voters for which a majority prefers `a` to `b`, a majority prefers `b` to `c`, and a majority
prefers `c` to `a`. -/
theorem exists_condorcet_cycle {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ p : Fin 3 → WeakOrder X, Strict (majority p) a b ∧ Strict (majority p) b c ∧
      Strict (majority p) c a := by
  classical
  -- The three voters rank `a b c`, `b c a` and `c a b`.
  let r : ℕ → ℕ → ℕ → WeakOrder X := fun ka kb kc =>
    .ofUtility fun z => if z = a then ka else if z = b then kb else if z = c then kc else 0
  refine ⟨![r 3 2 1, r 1 3 2, r 2 1 3], ?_, ?_, ?_⟩ <;>
    rw [strict_majority_iff, card_filter, card_filter, Fin.sum_univ_three, Fin.sum_univ_three] <;>
    simp [r, WeakOrder.ofUtility_prefers, hab.symm, hbc.symm, hac.symm]

/-- So pairwise majority voting is not a social welfare function: for three voters and at least
three alternatives there is a profile for which the majority relation is not a weak order. -/
theorem exists_not_isWeakOrder_majority (hX : 3 ≤ ENat.card X) :
    ∃ p : Fin 3 → WeakOrder X, ¬ IsWeakOrder (majority p) := by
  obtain ⟨a, b, c, hba, hca, hcb⟩ : ∃ x y z : X, y ≠ x ∧ z ≠ x ∧ z ≠ y := by
    rcases isEmpty_or_nonempty X with h | ⟨⟨x⟩⟩
    · rw [(ENat.card_eq_zero_iff_empty X).2 h] at hX
      norm_num at hX
    obtain ⟨y, hyx, -⟩ := ENat.exists_ne_ne_of_three_le hX x x
    obtain ⟨z, hzx, hzy⟩ := ENat.exists_ne_ne_of_three_le hX x y
    exact ⟨x, y, z, hyx, hzx, hzy⟩
  obtain ⟨p, h1, h2, h3⟩ := exists_condorcet_cycle hba.symm hcb.symm hca.symm
  exact ⟨p, fun h => (h.quasiTransitive _ _ _ h1 h2).asymm h3⟩

end Pairwise

end ChoiceFunctions
