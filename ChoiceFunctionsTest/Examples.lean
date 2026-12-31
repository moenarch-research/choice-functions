/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ChoiceFunctions

/-! Worked examples. -/

namespace ChoiceFunctionsTest

open ChoiceFunctions Set

/-! ### Best elements -/

/-- More is better. -/
abbrev more (x y : ℝ) : Prop := y ≤ x

theorem represents_id : Represents (fun x : ℝ => x) more := fun _ _ => Iff.rfl

/-- On the half-open interval the supremum of the utility is not attained. -/
example : greatest more (Ico 0 1) = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨⟨h0, h1⟩, h⟩
  have := h ((x + 1) / 2) ⟨by linarith, by linarith⟩
  change (x + 1) / 2 ≤ x at this
  linarith

/-- But there are elements that are optimal up to one hundredth. -/
example : ∃ x ∈ Ico (0 : ℝ) 1, ∀ y ∈ Ico (0 : ℝ) 1, y < x + 1 / 100 :=
  exists_near_optimal (u := fun x : ℝ => x) ⟨0, by simp⟩ ⟨1, by
    rintro _ ⟨x, hx, rfl⟩; exact hx.2.le⟩ (by norm_num)

/-- On the closed interval there is a best element, by compactness and in fact. -/
example : (greatest more (Icc 0 1)).Nonempty :=
  represents_id.greatest_nonempty_of_isCompact continuous_id.upperSemicontinuous isCompact_Icc
    ⟨0, by simp⟩

example : greatest more (Icc 0 1) = {1} := by
  ext x
  simp only [greatest, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h1.2 (h2 1 (by simp))
  · rintro rfl; exact ⟨by simp, fun y hy => hy.2⟩

/-- A bliss point: closer to `1` is better, and `1` is the best element of `[0, 3]`. -/
example : (1 : ℝ) ∈ greatest (fun x y : ℝ => -|y - 1| ≤ -|x - 1|) (Icc 0 3) := by
  refine ⟨by constructor <;> norm_num, fun y _ => ?_⟩
  change -|y - 1| ≤ -|(1 : ℝ) - 1|
  simp

/-- A preference without a best but with maximal elements: divisibility on `{2, 3, 4}`, where `x` is
at least as good as `y` if `y` divides `x`. -/
example : greatest (fun x y : ℕ => y ∣ x) {2, 3, 4} = ∅ ∧
    maximal (fun x y : ℕ => y ∣ x) {2, 3, 4} = {3, 4} := by
  constructor <;> ext x <;>
    simp only [greatest, maximal, Strict, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
      forall_eq_or_imp, forall_eq, mem_empty_iff_false, iff_false]
  · rintro ⟨rfl | rfl | rfl, h⟩ <;> revert h <;> decide
  · constructor
    · rintro ⟨rfl | rfl | rfl, h⟩ <;> revert h <;> decide
    · rintro (rfl | rfl) <;> decide

/-! ### Utility -/

/-- The usual order of the rational numbers has a utility function with rational values. -/
example : ∃ u : ℚ → ℚ, Represents u fun x y : ℚ => y ≤ x :=
  IsWeakOrder.exists_rat_utility ⟨fun x y => le_total y x, fun _ _ _ h h' => h'.trans h⟩

/-- The lexicographic preference on the plane has none, because it has no countable dense set. -/
example : ¬ OrderSeparable lexicographic := fun h =>
  let ⟨u, hu⟩ := exists_utility_iff.2 ⟨isWeakOrder_lexicographic, h⟩
  not_represents_lexicographic u hu

/-- The integers have jumps, and nothing lies strictly between `1` and `0`. They are order separable
nevertheless, because the element between two others may be one of them. -/
example : OrderSeparable (fun x y : ℤ => y ≤ x) ∧ ¬ ∃ d : ℤ, d < 1 ∧ 0 < d :=
  ⟨⟨univ, countable_univ, fun x _ h => ⟨x, trivial, le_rfl, h.1⟩⟩, by rintro ⟨d, h, h'⟩; lia⟩

/-- Adding `3` is a strictly increasing transformation, so it keeps the preference. -/
example : Represents (fun x : ℝ => x + 3) more :=
  represents_id.iff_exists_strictMonoOn.2 ⟨(· + 3), fun _ _ _ _ h => by simpa using h, rfl⟩

/-! ### Choice -/

open ChoiceFunction

/-- The pleasure that three dishes give: the first one is the best, the others are equally good. -/
abbrev taste (x : Fin 3) : ℕ := if x = 0 then 1 else 0

theorem isWeakOrder_taste : IsWeakOrder fun x y => taste y ≤ taste x :=
  Represents.isWeakOrder (u := taste) fun _ _ => Iff.rfl

/-- The choices of a guest with this taste. -/
def dishes : ChoiceFunction (Fin 3) :=
  ofPreference (fun x y => taste y ≤ taste x) isWeakOrder_taste.total
    isWeakOrder_taste.quasiTransitive.acyclic

example : dishes {0, 1, 2} = {0} ∧ dishes {1, 2} = {1, 2} := by decide

/-- Ties are broken in favour of the smaller number. -/
example : dishes.breakTies {1, 2} = {1} ∧ dishes.breakTies {0, 1, 2} = {0} := by decide

/-- After breaking the ties a linear order rationalises the choices. -/
example : ∃ R, IsLinearOrder (Fin 3) R ∧ dishes.breakTies.Rationalizes R := by
  refine resolute_breakTies.alpha_iff.1 ?_
  refine (exists_isWeakOrder_iff_alpha_beta.1 (exists_isWeakOrder_iff_warp.2 ?_)).1
  exact (exists_isWeakOrder_iff_warp.1 ⟨_, isWeakOrder_taste,
    rationalizes_ofPreference _ _ _⟩).breakTies

/-- A diner who takes the second largest of the offered portions when there are three. -/
def modest : ChoiceFunction (Fin 3) where
  toFun S := if S = {0, 1, 2} then {1} else if h : S.Nonempty then {S.max' h} else ∅
  subset' := by decide
  nonempty' := by decide

/-- The third portion changes the choice between the first two of them, so no preference explains
these choices. -/
example : modest {1, 2} = {2} ∧ modest {0, 1, 2} = {1} ∧ ¬ ∃ R, modest.Rationalizes R := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  have := (rationalizable_iff.1 h).1 {0, 1, 2} {1, 2} 1 (by decide) (by decide) (by decide)
  revert this
  decide

/-! ### Voting -/

/-- The Condorcet cycle for three voters and the alternatives `0`, `1` and `2`. -/
example : ∃ p : Fin 3 → WeakOrder (Fin 3), Strict (majority p) 0 1 ∧ Strict (majority p) 1 2 ∧
    Strict (majority p) 2 0 :=
  exists_condorcet_cycle (by decide) (by decide) (by decide)

/-- In the cycle there is no best element, although every voter has one. -/
example : ∃ p : Fin 3 → WeakOrder (Fin 3), greatest (majority p) univ = ∅ := by
  obtain ⟨p, h1, h2, h3⟩ := exists_condorcet_cycle (X := Fin 3) (a := 0) (b := 1) (c := 2)
    (by decide) (by decide) (by decide)
  refine ⟨p, Set.eq_empty_of_forall_notMem fun x hx => ?_⟩
  fin_cases x
  · exact h3.2 (hx.2 2 trivial)
  · exact h1.2 (hx.2 0 trivial)
  · exact h2.2 (hx.2 1 trivial)

/-- Two votes against one, with one abstention. -/
example : simpleMajority ![1, -1, 0, 1] = 1 ∧ simpleMajority ![1, -1, 0, 0] = 0 := by decide

/-- With infinitely many voters Arrow's theorem fails. -/
example : ∃ F : SocialWelfareFunction ℕ (Fin 3), F.Pareto ∧ F.IIA ∧ ∀ i, ¬ F.IsDictator i :=
  SocialWelfareFunction.exists_nondictatorial ℕ (Fin 3)

end ChoiceFunctionsTest
