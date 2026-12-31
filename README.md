# choice-functions

[![CI](https://github.com/moenarch-research/choice-functions/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/choice-functions/actions/workflows/ci.yml)

Rational choice, revealed preference and the aggregation of preferences, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/choice-functions/)** · [all definitions and theorems](https://moenarch-research.github.io/choice-functions/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`ChoiceFunctions.Preference`](ChoiceFunctions/Preference.lean) | maximal and greatest elements; maximal ones exist in all nonempty finite sets exactly if the strict preference has no cycles, and so do greatest ones if the preference is total; existence in compact sets |
| [`ChoiceFunctions.Utility`](ChoiceFunctions/Utility.lean) | utility functions on countable sets, Debreu’s condition of a countable order dense set, uniqueness up to increasing transformations, the lexicographic preference, suprema that are not attained |
| [`ChoiceFunctions.Choice`](ChoiceFunctions/Choice.lean) | choice functions on all finite sets; Sen’s properties `α`, `β`, `γ` and `δ`; the weak axiom of revealed preference; rationalisation by any preference, by a quasi-transitive one, by a weak order and by a linear order; path independence; breaking ties |
| [`ChoiceFunctions.Arrow`](ChoiceFunctions/Arrow.lean) | Arrow’s impossibility theorem through the ultrafilter of decisive sets, and its failure for infinitely many voters |
| [`ChoiceFunctions.Majority`](ChoiceFunctions/Majority.lean) | May’s theorem, the majority relation, Condorcet winners and the Condorcet cycle |

For example:

```lean
theorem maximal_nonempty_iff_acyclic :
    (∀ S : Set X, S.Finite → S.Nonempty → (maximal R S).Nonempty) ↔ Acyclic (Strict R)

theorem ChoiceFunction.rationalizable_isWeakOrder_tfae :
    List.TFAE [∃ R, IsWeakOrder R ∧ C.Rationalizes R, C.Warp, C.ArrowAxiom,
      C.Alpha ∧ C.Beta]

theorem SocialWelfareFunction.arrow [Finite ι] (hP : F.Pareto) (hI : F.IIA)
    (hX : 3 ≤ ENat.card X) : ∃ i, F.IsDictator i

theorem may : Anonymous f ∧ Neutral f ∧ PositivelyResponsive f ↔ f = simpleMajority
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "ChoiceFunctions"
git = "https://github.com/moenarch-research/choice-functions"
rev = "v0.1.0"
```

Then `import ChoiceFunctions`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

A preference is a relation `R`, where `R x y` says that `x` is at least as good as `y`. A weak order is a total and transitive relation, so indifference between different alternatives is allowed.

A choice function is defined on all finite sets of alternatives, chooses a subset, and chooses something from every nonempty set. The theorems on revealed preference depend on this large domain. They do not hold in this form for choice functions that are defined only on some sets, such as budget sets. A test contains a counterexample with three pairs.

In Arrow’s theorem the voters are finite in number, each voter has a weak order, and every combination of weak orders is allowed. May’s theorem is about two alternatives and allows abstention. Its third condition, positive responsiveness, is about a change of one ballot, as in May’s paper.

Order density is meant in Debreu’s sense: the element between a better and a worse alternative may be indifferent to one of them. The utility functions that it gives need not be continuous.

Not covered: choice from budget sets and demand theory, the strong axiom of revealed preference, continuous utility functions, expected utility, strategic voting and the Gibbard–Satterthwaite theorem.

## Related work

* [cslib-community/cslib-frontier](https://github.com/cslib-community/cslib-frontier) has Arrow’s theorem for strict and for weak orders, the rules given by ultrafilters for infinitely many voters, May’s theorem, the Condorcet cycle and the Gibbard–Satterthwaite theorem.
* [samyooole/economic-primitives](https://github.com/samyooole/economic-primitives) proves that choices satisfy the weak axiom iff a preference rationalises them.
* [matheconlib/matheconlib](https://github.com/matheconlib/matheconlib) studies choice functions for matching markets, among them path independence and its equivalence to substitutability with consistency.
* [danlyng/Econlib](https://github.com/danlyng/Econlib) has May’s theorem for set-valued rules and several notions of strategy-proofness. [DominikPeters/SocialChoiceLean](https://github.com/DominikPeters/SocialChoiceLean) is about voting rules.
* [asouther4/lean-social-choice](https://github.com/asouther4/lean-social-choice), for Lean 3, has Arrow’s theorem and Sen’s theorem on the existence of a choice function.

This library puts single choice, utility and voting next to each other. For choice functions it has Sen’s conditions `α`, `β`, `γ` and `δ` and their relation to preferences of different strength.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The tests go through all 189 choice functions on three alternatives, which choose a nonempty subset from each nonempty set of alternatives, and compare the number of those with each property with the numbers from a separate Python program, which is not part of this repository. These numbers are checked with `#guard`, which runs compiled code and is not checked by the kernel. That the list of the 189 is complete is proved, and the examples that separate the properties are checked by the kernel.

## References

* K. J. Arrow, *Rational choice functions and orderings*, Economica 26 (1959)
* A. K. Sen, *Choice functions and revealed preference*, Review of Economic Studies 38 (1971)
* A. Sen, *Social choice theory: a re-examination*, Econometrica 45 (1977)
* C. R. Plott, *Path independence, rationality, and social choice*, Econometrica 41 (1973)
* M. A. Aizerman and A. V. Malishevski, *General theory of best variants choice: some aspects*, IEEE Transactions on Automatic Control 26 (1981)
* H. Moulin, *Choice functions over a finite set: a summary*, Social Choice and Welfare 2 (1985)
* T. C. Bergstrom, *Maximal elements of acyclic relations on compact sets*, Journal of Economic Theory 10 (1975)
* M. Walker, *On the existence of maximal elements*, Journal of Economic Theory 16 (1977)
* G. Debreu, *Representation of a preference ordering by a numerical function*, in: Decision Processes, Wiley, 1954
* G. Debreu, *Theory of Value*, Wiley, 1959
* A. Sen, *Collective Choice and Social Welfare*, Holden-Day, 1970
* K. J. Arrow, *Social Choice and Individual Values*, 2nd edition, Wiley, 1963
* P. C. Fishburn, *Arrow’s impossibility theorem: concise proof and infinite voters*, Journal of Economic Theory 2 (1970)
* A. P. Kirman and D. Sondermann, *Arrow’s theorem, many agents, and invisible dictators*, Journal of Economic Theory 5 (1972)
* K. O. May, *A set of independent necessary and sufficient conditions for simple majority decision*, Econometrica 20 (1952)

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
