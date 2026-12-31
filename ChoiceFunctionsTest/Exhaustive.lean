/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ChoiceFunctions

/-! All 189 choice functions on three alternatives.

What is counted are the functions that choose a nonempty subset from each of the seven nonempty
sets of alternatives. There is no freedom for a set with one member, there are three possible
choices from each of the three pairs, and seven from the set of all three: `3 * 3 * 3 * 7 = 189`.

`exists_eq_table` shows that the table below lists all of them. The conditions of
`ChoiceFunctions.Choice` are then decided for each one, and the totals are compared with those of a
separate program. `#guard` evaluates compiled code, so the totals are not checked by the kernel. The
examples after them are. -/

namespace ChoiceFunctionsTest.Exhaustive

open ChoiceFunctions ChoiceFunction Finset

/-- The three possible choices from the pair of `x` and `y`. -/
def pick (a x y : Fin 3) : Finset (Fin 3) := if a = 0 then {x, y} else if a = 1 then {x} else {y}

/-- The seven possible choices from all three alternatives. -/
def pick₃ (t : Fin 7) : Finset (Fin 3) := univ.filter fun x => (t.val + 1).testBit x

/-- The choice function with the given choices from `{0, 1}`, `{0, 2}`, `{1, 2}` and
`{0, 1, 2}`. -/
def table (a b c : Fin 3) (t : Fin 7) : ChoiceFunction (Fin 3) where
  toFun S := if S = {0, 1} then pick a 0 1 else if S = {0, 2} then pick b 0 2 else
    if S = {1, 2} then pick c 1 2 else if S = univ then pick₃ t else S
  subset' S := by
    split_ifs with h h h h
    · subst h; revert a; decide
    · subst h; revert b; decide
    · subst h; revert c; decide
    · rw [h]; exact subset_univ _
    · exact Subset.rfl
  nonempty' S hS := by
    split_ifs with h h h h
    · revert a; decide
    · revert b; decide
    · revert c; decide
    · revert t; decide
    · exact hS

/-- Every choice function on three alternatives is in the table. -/
theorem exists_eq_table (C : ChoiceFunction (Fin 3)) : ∃ a b c t, C = table a b c t := by
  have h1 : ∀ s : Finset (Fin 3), s ⊆ {0, 1} → s.Nonempty → ∃ a, s = pick a 0 1 := by decide
  have h2 : ∀ s : Finset (Fin 3), s ⊆ {0, 2} → s.Nonempty → ∃ a, s = pick a 0 2 := by decide
  have h3 : ∀ s : Finset (Fin 3), s ⊆ {1, 2} → s.Nonempty → ∃ a, s = pick a 1 2 := by decide
  have h4 : ∀ s : Finset (Fin 3), s.Nonempty → ∃ t, s = pick₃ t := by decide
  have h5 : ∀ s : Finset (Fin 3), s ≠ {0, 1} → s ≠ {0, 2} → s ≠ {1, 2} → s ≠ univ →
      s = ∅ ∨ ∃ x, s = {x} := by decide
  obtain ⟨a, ha⟩ := h1 _ (C.subset' _) (C.nonempty' {0, 1} (by decide))
  obtain ⟨b, hb⟩ := h2 _ (C.subset' _) (C.nonempty' {0, 2} (by decide))
  obtain ⟨c, hc⟩ := h3 _ (C.subset' _) (C.nonempty' {1, 2} (by decide))
  obtain ⟨t, ht⟩ := h4 _ (C.nonempty' univ (by decide))
  refine ⟨a, b, c, t, ChoiceFunction.ext (funext fun S => ?_)⟩
  simp only [table]
  split_ifs with h h h h
  · rw [h]; exact ha
  · rw [h]; exact hb
  · rw [h]; exact hc
  · rw [h]; exact ht
  · rcases h5 S ‹_› ‹_› ‹_› ‹_› with rfl | ⟨x, rfl⟩
    exacts [C.apply_empty, C.apply_singleton x]

section Decidable

variable (C : ChoiceFunction (Fin 3))

instance : Decidable C.Alpha := by unfold Alpha; infer_instance
instance : Decidable C.Beta := by unfold Beta; infer_instance
instance : Decidable C.Gamma := by unfold Gamma; infer_instance
instance : Decidable C.Delta := by unfold Delta; infer_instance
instance : Decidable C.Warp := by unfold Warp; infer_instance
instance : Decidable C.ArrowAxiom := by unfold ArrowAxiom; infer_instance
instance : Decidable C.Aizerman := by unfold Aizerman; infer_instance
instance : Decidable C.PathIndependent := by unfold PathIndependent; infer_instance

end Decidable

/-- The number of choice functions with a property. -/
def count (P : ChoiceFunction (Fin 3) → Bool) : ℕ :=
  ((univ : Finset (Fin 3 × Fin 3 × Fin 3 × Fin 7)).filter fun i =>
    P (table i.1 i.2.1 i.2.2.1 i.2.2.2)).card

#guard count (fun _ => true) = 189
#guard count (fun C => C.Alpha) = 49
#guard count (fun C => C.Beta) = 99
#guard count (fun C => C.Gamma) = 93
#guard count (fun C => C.Delta) = 144
#guard count (fun C => C.Aizerman) = 117

-- Rationalised by some preference, by a quasi-transitive one, and by a weak order.
#guard count (fun C => C.Alpha ∧ C.Gamma) = 25
#guard count (fun C => C.Alpha ∧ C.Gamma ∧ C.Delta) = 19
#guard count (fun C => C.Alpha ∧ C.Beta) = 13

-- Next to `α` and `γ` the property `δ` can be replaced by the Aizerman property.
#guard count (fun C => C.Alpha ∧ C.Gamma ∧ C.Aizerman) = 19
#guard count (fun C => C.Alpha ∧ C.Gamma ∧ C.Delta ∧ C.Aizerman) = 19

-- There are 13 weak orders on three alternatives, and the equivalent conditions agree.
#guard count (fun C => C.Warp) = 13
#guard count (fun C => C.ArrowAxiom) = 13
#guard count (fun C => C.Warp ∧ C.ArrowAxiom ∧ C.Alpha ∧ C.Beta) = 13

-- Path independence, also without a preference behind it.
#guard count (fun C => C.PathIndependent) = 22
#guard count (fun C => C.Alpha ∧ C.Aizerman) = 22
#guard count (fun C => C.PathIndependent ∧ ¬ C.Gamma) = 3

/-! Examples that separate the conditions. -/

/-- `α` without `γ`: the third alternative is chosen from both pairs, but not from the triple. This
one is also path independent, so path independence does not give a preference. -/
example : (table 0 0 0 2).Alpha ∧ ¬ (table 0 0 0 2).Gamma ∧ (table 0 0 0 2).PathIndependent := by
  decide +kernel

/-- `γ` without `α`. -/
example : (table 1 1 1 6).Gamma ∧ ¬ (table 1 1 1 6).Alpha := by decide +kernel

/-- `β` without `α`. -/
example : (table 2 1 1 0).Beta ∧ ¬ (table 2 1 1 0).Alpha := by decide +kernel

/-- `α` and `γ` without `δ`: rationalised only by a preference that is not quasi-transitive. -/
example : (table 1 0 1 0).Alpha ∧ (table 1 0 1 0).Gamma ∧ ¬ (table 1 0 1 0).Delta := by
  decide +kernel

/-- `α`, `γ` and `δ` without `β`: quasi-transitive, but no weak order. -/
example : (table 0 1 0 2).Alpha ∧ (table 0 1 0 2).Gamma ∧ (table 0 1 0 2).Delta ∧
    ¬ (table 0 1 0 2).Beta := by decide +kernel

/-- The choices of a weak order with a tie at the top. -/
example : (table 0 1 1 2).Warp ∧ (table 0 1 1 2).PathIndependent := by decide +kernel

/-! ### The base relation and all 512 relations -/

instance (C : ChoiceFunction (Fin 3)) (R : Fin 3 → Fin 3 → Prop) [DecidableRel R] :
    Decidable (C.Rationalizes R) :=
  decidable_of_iff (∀ S, C S = S.filter fun x => ∀ y ∈ S, R x y) <| by
    refine forall_congr' fun S => ?_
    rw [← Finset.coe_inj, Finset.coe_filter]
    rfl

instance (C : ChoiceFunction (Fin 3)) : DecidableRel C.base :=
  fun x y => inferInstanceAs (Decidable (x ∈ C {x, y}))

/-- The relation whose nine truth values are the binary digits of `n`. -/
def relation (n : ℕ) (x y : Fin 3) : Prop := n.testBit (3 * x + y) = true

instance (n : ℕ) : DecidableRel (relation n) := fun _ _ => inferInstanceAs (Decidable (_ = true))

-- If any of the 512 relations rationalises the choices, then the base relation does, and no other
-- one does. This holds for all 189 choice functions.
#guard count (fun C => decide (C.Rationalizes C.base)) = 25
#guard count (fun C => ((List.range 512).filter fun n => C.Rationalizes (relation n)).length =
  if C.Rationalizes C.base then 1 else 0) = 189

/-! ### Preferences -/

instance (R : Fin 3 → Fin 3 → Prop) [DecidableRel R] : DecidableRel (Indiff R) :=
  fun x y => inferInstanceAs (Decidable (R x y ∧ R y x))

instance (R : Fin 3 → Fin 3 → Prop) [DecidableRel R] : Decidable (IsWeakOrder R) :=
  decidable_of_iff ((∀ x y, R x y ∨ R y x) ∧ ∀ x y z, R x y → R y z → R x z)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.total, h.trans⟩⟩

/-- 13 of the 512 relations are weak orders. In six of them no two different alternatives are
indifferent, in six there is one pair of them, and in one all three are indifferent. -/
example :
    let ties := ((List.range 512).filter fun n => IsWeakOrder (relation n)).map fun n =>
      #{q : Fin 3 × Fin 3 | q.1 < q.2 ∧ Indiff (relation n) q.1 q.2}
    (ties.length, ties.count 0, ties.count 1, ties.count 3) = (13, 6, 6, 1) := by
  decide +kernel

/-- For a total relation exactly one of three cases holds for `x` and `y`: one of them is better,
the other one is, or they are indifferent. -/
example : ∀ n ∈ List.range 512, (∀ x y, relation n x y ∨ relation n y x) → ∀ x y,
    [decide (Strict (relation n) x y), decide (Strict (relation n) y x),
      decide (Indiff (relation n) x y)].count true = 1 := by
  decide +kernel

/-! ### Condorcet winners for three voters -/

/-- The six orders without ties, as utilities. -/
def ranking : Fin 6 → Fin 3 → ℕ :=
  ![![2, 1, 0], ![2, 0, 1], ![1, 2, 0], ![0, 2, 1], ![1, 0, 2], ![0, 1, 2]]

/-- The profile of three voters with these orders. -/
def profile (v : Fin 3 → Fin 6) (i : Fin 3) : WeakOrder (Fin 3) := .ofUtility (ranking (v i))

instance (v : Fin 3 → Fin 6) (x : Fin 3) : Decidable (CondorcetWinner (profile v) x) :=
  decidable_of_iff (∀ y, y ≠ x → #{i | ranking (v i) x < ranking (v i) y} <
      #{i | ranking (v i) y < ranking (v i) x}) <| by
    refine forall_congr' fun y => imp_congr_right fun _ => ?_
    rw [strict_majority_iff]
    simp only [profile, WeakOrder.ofUtility_prefers]

/-- An alternative that two of three voters have on the first place is the winner. -/
example : ∀ v : Fin 3 → Fin 6, ∀ x, 2 ≤ #{i | ranking (v i) x = 2} →
    CondorcetWinner (profile v) x := by decide +kernel

/-- **The paradox of voting in numbers.** Of the 216 profiles 204 have exactly one winner, and the
other 12 have none. This is the known probability 1/18 of the paradox for three voters. -/
example : (univ.filter fun v : Fin 3 → Fin 6 =>
      #{x | CondorcetWinner (profile v) x} = 1).card = 204 ∧
    (univ.filter fun v : Fin 3 → Fin 6 =>
      #{x | CondorcetWinner (profile v) x} = 0).card = 12 := by decide +kernel

end ChoiceFunctionsTest.Exhaustive
