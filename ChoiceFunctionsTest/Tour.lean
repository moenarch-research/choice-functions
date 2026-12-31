/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ChoiceFunctions

/-!
# The middle wine

A guest looks at a wine list with a cheap wine and a better one, and takes the cheap one. Then the
waiter adds a third wine, which is very expensive. Now the guest takes the better one. The expensive
wine was not chosen, and still it changed the choice between the other two.

Does this guest have a preference among the wines? And if every guest at a table has one, does the
table have one too? The first question is about **choice functions**, the second about **voting**.
Both have exact answers.

A choice function says for every menu what is acceptable. It takes something from each menu that is
not empty, and it may take several things if they are equally good. This is our guest:
-/

namespace ChoiceFunctionsTest.Tour

open ChoiceFunctions

abbrev cheap : Fin 3 := 0
abbrev better : Fin 3 := 1
abbrev expensive : Fin 3 := 2

/-- With all three wines on the list: the middle one. Otherwise: the cheapest. -/
def guest : ChoiceFunction (Fin 3) where
  toFun S := if S = {cheap, better, expensive} then {better}
    else if h : S.Nonempty then {S.min' h} else ∅
  subset' := by decide
  nonempty' := by decide

example : guest {cheap, better} = {cheap} := by decide

example : guest {cheap, better, expensive} = {better} := by decide

/-!
# When is there a preference behind the choices?

A preference is a relation "at least as good as". We ask of it what we ask of a ranking with ties:
any two things can be compared, and if `x` is at least as good as `y`, and `y` as `z`, then `x` is
at least as good as `z`. This is a **weak order**. It *rationalizes* the choices if the guest always
takes the best things on the menu.

Nobody can see a preference. But one can look at the choices and test them:

> If `x` was once chosen when `y` was available, then `x` is chosen whenever `y` is chosen and `x`
> is available.

This is the **weak axiom of revealed preference**, `Warp`. It speaks only about choices, and it is
exactly the right test:
-/

example {X : Type} [DecidableEq X] {C : ChoiceFunction X} :
    (∃ R, IsWeakOrder R ∧ C.Rationalizes R) ↔ C.Warp :=
  C.exists_isWeakOrder_iff_warp

/-!
Our guest fails it. The better wine was chosen from the long list, where the cheap one was
available. From the short list the cheap one is chosen, and the better one is not.
-/

example : ¬ ∃ R, IsWeakOrder R ∧ guest.Rationalizes R := fun h =>
  absurd (guest.exists_isWeakOrder_iff_warp.mp h
    {cheap, better, expensive} {cheap, better} better cheap
    (by decide) (by decide) (by decide) (by decide)) (by decide)

/-!
The theorem needs choices from *all* finite menus. If only some menus have been observed, then
choices can pass the test although no weak order explains them.

# Two options: count the votes

Now several people choose together. If there are only two options, each person votes for the first
(`1`), for the second (`-1`), or abstains (`0`), and the option with more votes wins:
-/

example : simpleMajority ![1, 1, -1] = 1 := by decide

example : simpleMajority ![1, 0, -1] = 0 := by decide

/-!
Why should one count in this way? May's theorem from 1952 gives a reason. Suppose that

* all voters count the same;
* both options are treated the same;
* if there is a tie or the first option is ahead, and one voter moves towards the first option, then
  the first option wins.

Then the rule *is* simple majority. For a finite number of voters there is no other.
-/

example {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → SignType) → SignType} :
    Anonymous f ∧ Neutral f ∧ PositivelyResponsive f ↔ f = simpleMajority :=
  may

/-!
# Three options: round in a circle

Three friends want to eat out together. Their rankings are

| | first | second | third |
| --- | --- | --- | --- |
| Ana | pizza | sushi | curry |
| Ben | sushi | curry | pizza |
| Cleo | curry | pizza | sushi |

They compare two restaurants at a time. Pizza beats sushi with the votes of Ana and Cleo. Sushi
beats curry with those of Ana and Ben. So pizza should beat curry. But Ben and Cleo prefer curry to
pizza.

```figure
p (0,0) "pizza"
s (2,0) "sushi"
c (1,1) "curry"
p -> s
s -> c
c -> p
caption: An arrow leads from the winner to the loser. Whatever the friends choose, two of them would
have preferred the same other restaurant.
```
-/

abbrev pizza : Fin 3 := 0
abbrev sushi : Fin 3 := 1
abbrev curry : Fin 3 := 2

/-- Points for pizza, sushi and curry. More points are better, and only the order matters. -/
def points : Fin 3 → Fin 3 → ℕ := ![![3, 2, 1], ![1, 3, 2], ![2, 1, 3]]

/-- The rankings of Ana, Ben and Cleo. -/
def friends (i : Fin 3) : WeakOrder (Fin 3) := .ofUtility (points i)

/-- `Strict (majority friends) x y` says that `x` beats `y` by a majority. -/
theorem beats {x y : Fin 3}
    (h : (Finset.univ.filter fun i => points i x < points i y).card <
      (Finset.univ.filter fun i => points i y < points i x).card) :
    Strict (majority friends) x y := by
  classical
  rw [strict_majority_iff]
  simpa only [friends, WeakOrder.ofUtility_prefers,
    Finset.filter_congr_decidable] using h

example : Strict (majority friends) pizza sushi := beats (by decide)

example : Strict (majority friends) sushi curry := beats (by decide)

example : Strict (majority friends) curry pizza := beats (by decide)

/-!
Each friend has a sensible ranking, and the group has none. This is the **paradox of Condorcet**.

# No rule escapes

Majority voting on pairs fails, so perhaps a cleverer rule works. Let us say what it should do. For
every combination of rankings of the voters it should produce a ranking of the group, where ties are
allowed. And it should satisfy two conditions:

* `Pareto`: if everybody prefers `x` to `y`, then so does the group;
* `IIA`, *independence of irrelevant alternatives*: whether the group prefers pizza to sushi depends
  only on how each voter compares pizza with sushi, not on what they think of curry.

Arrow proved around 1950 what follows if there are at least three
alternatives and finitely many voters. There is a **dictator**: a voter whose strict preferences are
always those of the group, whatever the others think.
-/

example {ι X : Type} [Finite ι] (F : SocialWelfareFunction ι X)
    (hP : F.Pareto) (hI : F.IIA) (hX : 3 ≤ ENat.card X) : ∃ i, F.IsDictator i :=
  SocialWelfareFunction.arrow hP hI hX

/-!
So every rule without a dictator gives up something. Voting on pairs keeps both conditions, but its
result is not always a ranking, as the friends have seen. Giving points for each place produces a
ranking, but then the points for curry can decide between pizza and sushi.

# With infinitely many voters

In the proof one looks at the groups of voters that can enforce their will. If two groups can do it,
then so can the voters who belong to both. And if the voters are split into two groups, one of the
two can do it. With finitely many voters one can go on splitting until a single person is left. With
infinitely many this may never end, and Arrow's conclusion is false:
-/

example : ∃ F : SocialWelfareFunction ℕ (Fin 3), F.Pareto ∧ F.IIA ∧
    ∀ i, ¬ F.IsDictator i :=
  SocialWelfareFunction.exists_nondictatorial ℕ (Fin 3)

/-!
The library has more on single preferences: when best elements exist, and when a preference can be
expressed by a number for each alternative (`exists_utility_iff`).
-/

end ChoiceFunctionsTest.Tour
