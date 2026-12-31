/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ChoiceFunctions.Preference
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.TFAE

/-!
# Choice functions and revealed preference

A choice function takes every finite set `S` of alternatives to a subset `C S`, the alternatives
that are acceptable in `S`. If `S` is not empty, then something in it is acceptable.

**The domain consists of all finite sets.** The theorems below depend on this. For a function that
is defined only on some sets, such as the budget sets of a consumer, the weak axiom does not imply
that a weak order rationalises the choices. Three pairs with a cycle are a counterexample.

A preference *rationalises* the choice function if `C S` always consists of the greatest elements of
`S`. This file characterises the choice functions that are rationalised by some preference, by a
quasi-transitive one, by a weak order and by a linear order, in terms of conditions on the choices
alone.

## Main results

* `ChoiceFunction.rationalizable_iff`: some preference rationalises `C` if and only if `C` has the
  properties `α` and `γ` of Sen.
* `ChoiceFunction.rationalizable_quasiTransitive_iff`: for quasi-transitive preferences the property
  `δ` is added.
* `ChoiceFunction.rationalizable_isWeakOrder_tfae`: the Arrow–Sen theorem. Rationalisability by a
  weak order, the weak axiom of revealed preference, Arrow's axiom, and `α` with `β` are equivalent.
* `ChoiceFunction.pathIndependent_iff`: path independence is `α` together with the Aizerman
  property (Aizerman and Malishevski).
* `ChoiceFunction.Warp.breakTies`: ties can be broken by a linear order without violating the weak
  axiom.

## References

* K. J. Arrow, *Rational choice functions and orderings*, Economica 26 (1959)
* A. K. Sen, *Choice functions and revealed preference*, Review of Economic Studies 38 (1971)
* A. Sen, *Social choice theory: a re-examination*, Econometrica 45 (1977)
* C. R. Plott, *Path independence, rationality, and social choice*, Econometrica 41 (1973)
* M. A. Aizerman and A. V. Malishevski, *General theory of best variants choice: some aspects*, IEEE
  Transactions on Automatic Control 26 (1981)
* H. Moulin, *Choice functions over a finite set: a summary*, Social Choice and Welfare 2 (1985)
-/

@[expose] public section

namespace ChoiceFunctions

open Finset

/-- A choice function on the finite sets of alternatives from `X`. -/
@[ext]
structure ChoiceFunction (X : Type*) where
  /-- The acceptable alternatives of a finite set. -/
  toFun : Finset X → Finset X
  /-- Only available alternatives are chosen. -/
  subset' : ∀ S, toFun S ⊆ S
  /-- From a nonempty set something is chosen. -/
  nonempty' : ∀ S, S.Nonempty → (toFun S).Nonempty

namespace ChoiceFunction

variable {X : Type*}

instance : CoeFun (ChoiceFunction X) fun _ => Finset X → Finset X := ⟨toFun⟩

variable (C : ChoiceFunction X) {R : X → X → Prop} {S T : Finset X} {x y z : X}

/-- The preference `R` rationalises `C`: the chosen alternatives are the greatest ones. -/
def Rationalizes (R : X → X → Prop) : Prop := ∀ S : Finset X, (C S : Set X) = greatest R S

/-- Sen's property `α` (Chernoff's condition): what is chosen from a set is also chosen from every
smaller set that contains it. -/
def Alpha : Prop := ∀ S T x, T ⊆ S → x ∈ T → x ∈ C S → x ∈ C T

/-- Sen's property `β`: if `x` and `y` are both chosen from a set, then a larger set contains both
or none of them among its chosen elements. -/
def Beta : Prop := ∀ S T x y, T ⊆ S → x ∈ C T → y ∈ C T → (x ∈ C S ↔ y ∈ C S)

/-- Sen's property `γ`: what is chosen from two sets is chosen from their union. Sen states it for
the union of any class of sets. For finite sets the two forms are equivalent, by induction. -/
def Gamma [DecidableEq X] : Prop := ∀ S T x, x ∈ C S → x ∈ C T → x ∈ C (S ∪ T)

/-- Sen's property `δ`: if two different alternatives are chosen from a set, then neither of them is
the only choice from a larger set. -/
def Delta : Prop := ∀ S T x y, T ⊆ S → x ∈ C T → y ∈ C T → x ≠ y → C S ≠ {x}

/-- The weak axiom of revealed preference, for choices with ties: if `x` is once chosen when `y` is
available, then `x` is chosen whenever `y` is chosen and `x` is available. -/
def Warp : Prop := ∀ S T x y, x ∈ C S → y ∈ S → y ∈ C T → x ∈ T → x ∈ C T

/-- Arrow's axiom: if some alternatives chosen from `S` remain available in the smaller set `T`,
then exactly these are chosen from `T`. -/
def ArrowAxiom [DecidableEq X] : Prop := ∀ S T, T ⊆ S → (C S ∩ T).Nonempty → C T = C S ∩ T

/-- The Aizerman property, as it is called by Moulin: removing alternatives that are not chosen adds
no new choices. -/
def Aizerman : Prop := ∀ S T, C S ⊆ T → T ⊆ S → C T ⊆ C S

/-- Plott's path independence: one can first choose from two parts and then among the results. -/
def PathIndependent [DecidableEq X] : Prop := ∀ S T, C (S ∪ T) = C (C S ∪ C T)

/-- A choice function without ties: from every nonempty set exactly one alternative is chosen. -/
def Resolute : Prop := ∀ S, S.Nonempty → ∃ x, C S = {x}

/-- The base relation: `x` is chosen from the pair of `x` and `y`. -/
def base [DecidableEq X] (x y : X) : Prop := x ∈ C {x, y}

variable {C}

/-- Only available alternatives are chosen. -/
theorem mem_of_mem (h : x ∈ C S) : x ∈ S := C.subset' S h

/-- From the empty set nothing is chosen. -/
@[simp]
theorem apply_empty : C ∅ = ∅ := subset_empty.1 (C.subset' ∅)

/-- A single alternative is chosen. -/
@[simp]
theorem apply_singleton (x : X) : C {x} = {x} :=
  (subset_singleton_iff.1 (C.subset' {x})).resolve_left
    (C.nonempty' _ (singleton_nonempty x)).ne_empty

/-- If `R` rationalises `C`, then `x` is chosen iff it is available and at least as good as
everything that is available. -/
theorem Rationalizes.mem_iff (h : C.Rationalizes R) : x ∈ C S ↔ x ∈ S ∧ ∀ y ∈ S, R x y := by
  have := Set.ext_iff.1 (h S) x
  simpa [greatest] using this

/-- A preference that rationalises a choice function is reflexive. -/
theorem Rationalizes.refl (h : C.Rationalizes R) (x : X) : R x x := by
  have : x ∈ C {x} := by simp
  exact (h.mem_iff.1 this).2 x (mem_singleton_self x)

section Base

variable [DecidableEq X]

/-- Only the base relation can rationalise a choice function. -/
theorem Rationalizes.eq_base (h : C.Rationalizes R) : R = C.base := by
  ext x y
  rw [base, h.mem_iff]
  simp [h.refl]

/-- A preference that rationalises a choice function compares any two alternatives. -/
theorem Rationalizes.total (h : C.Rationalizes R) (x y : X) : R x y ∨ R y x := by
  obtain ⟨z, hz⟩ := C.nonempty' {x, y} (insert_nonempty _ _)
  have hz' := h.mem_iff.1 hz
  rcases mem_insert.1 hz'.1 with rfl | h1
  · exact .inl (hz'.2 y (by simp))
  · rw [mem_singleton] at h1; subst h1
    exact .inr (hz'.2 x (by simp))

omit [DecidableEq X] in
/-- Choices that some preference rationalises have property `α`. -/
theorem Rationalizes.alpha (h : C.Rationalizes R) : C.Alpha := fun _ _ _ hTS hx hxS =>
  h.mem_iff.2 ⟨hx, fun y hy => (h.mem_iff.1 hxS).2 y (hTS hy)⟩

/-- Choices that some preference rationalises have property `γ`. -/
theorem Rationalizes.gamma (h : C.Rationalizes R) : C.Gamma := fun _ _ _ hS hT => by
  rw [h.mem_iff] at hS hT ⊢
  refine ⟨mem_union_left _ hS.1, fun y hy => ?_⟩
  exact (mem_union.1 hy).elim (hS.2 y) (hT.2 y)

/-- With `α` and `γ` the choices from pairs determine all choices. -/
theorem rationalizes_base (hα : C.Alpha) (hγ : C.Gamma) : C.Rationalizes C.base := by
  have key : ∀ (x : X) (T : Finset X), (∀ y ∈ T, C.base x y) → x ∈ C (insert x T) := by
    intro x T
    induction T using Finset.induction_on with
    | empty => intro; simp
    | insert y T _ ih =>
      intro h
      have h1 := hγ _ _ _ (h y (mem_insert_self y T)) (ih fun z hz => h z (mem_insert_of_mem hz))
      have h2 : ({x, y} : Finset X) ∪ insert x T = insert x (insert y T) := by
        ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
      rwa [h2] at h1
  intro S
  ext x
  constructor
  · intro hx
    refine ⟨mem_of_mem hx, fun y hy => hα S _ _ ?_ (mem_insert_self _ _) hx⟩
    exact insert_subset (mem_of_mem hx) (singleton_subset_iff.2 hy)
  · rintro ⟨hx, h⟩
    have := key x S h
    rwa [insert_eq_self.2 hx] at this

/-- A choice function is rationalised by some preference if and only if it has the properties `α`
and `γ`. -/
theorem rationalizable_iff : (∃ R, C.Rationalizes R) ↔ C.Alpha ∧ C.Gamma :=
  ⟨fun ⟨_, h⟩ => ⟨h.alpha, h.gamma⟩, fun h => ⟨_, rationalizes_base h.1 h.2⟩⟩

/-- A preference that rationalises a choice function has no strict cycles. -/
theorem Rationalizes.acyclic (h : C.Rationalizes R) : Acyclic (Strict R) := by
  refine (greatest_nonempty_iff_acyclic h.total).1 fun S hS hne => ?_
  lift S to Finset X using hS
  rw [← h S]
  exact C.nonempty' S hne

/-- A choice function is rationalised by a quasi-transitive preference if and only if it has the
properties `α`, `γ` and `δ`. -/
theorem rationalizable_quasiTransitive_iff :
    (∃ R, QuasiTransitive R ∧ C.Rationalizes R) ↔ C.Alpha ∧ C.Gamma ∧ C.Delta := by
  constructor
  · rintro ⟨R, hq, h⟩
    refine ⟨h.alpha, h.gamma, fun S T x y hTS hx hy hxy hS => ?_⟩
    -- If `y` is not chosen from `S`, then something chosen from `S` is better than `y`.
    have hy' : y ∉ maximal R S := by
      rw [← greatest_eq_maximal h.total, ← h S, hS]
      simpa using hxy.symm
    obtain ⟨m, hm, hmy⟩ := hq.exists_maximal_strict S.finite_toSet (hTS (mem_of_mem hy)) hy'
    rw [← greatest_eq_maximal h.total, ← h S, hS] at hm
    obtain rfl : m = x := by simpa using hm
    exact hmy.2 ((h.mem_iff.1 hy).2 m (mem_of_mem hx))
  · rintro ⟨hα, hγ, hδ⟩
    have h := rationalizes_base hα hγ
    refine ⟨C.base, fun x y z hxy hyz => ?_, h⟩
    -- From the triple only `x` is chosen.
    have hx : C {x, y, z} = {x} := by
      refine eq_singleton_iff_nonempty_unique_mem.2
        ⟨C.nonempty' _ (insert_nonempty _ _), fun w hw => ?_⟩
      have hw' := h.mem_iff.1 hw
      rcases mem_insert.1 hw'.1 with rfl | h1
      · rfl
      rcases mem_insert.1 h1 with rfl | h1
      · exact absurd (hw'.2 x (by simp)) hxy.2
      · rw [mem_singleton] at h1; subst h1
        exact absurd (hw'.2 y (by simp)) hyz.2
    have hxC : x ∈ C {x, y, z} := by rw [hx]; exact mem_singleton_self x
    have hxz : C.base x z := (h.mem_iff.1 hxC).2 z (by simp)
    refine ⟨hxz, fun hzx => ?_⟩
    have hne : x ≠ z := by rintro rfl; exact hxy.asymm hyz
    refine hδ {x, y, z} {x, z} x z ?_ hxz ?_ hne hx
    · intro w; simp only [mem_insert, mem_singleton]; tauto
    · rw [pair_comm]; exact hzx

/-- The theorem of Arrow and Sen: for a choice function on all finite sets, the following are
equivalent.

1. A weak order rationalises it.
2. It satisfies the weak axiom of revealed preference.
3. It satisfies Arrow's axiom.
4. It has the properties `α` and `β`. -/
theorem rationalizable_isWeakOrder_tfae :
    List.TFAE [∃ R, IsWeakOrder R ∧ C.Rationalizes R, C.Warp, C.ArrowAxiom,
      C.Alpha ∧ C.Beta] := by
  tfae_have 1 → 4 := by
    rintro ⟨R, hR, h⟩
    refine ⟨h.alpha, fun S T x y hTS hx hy => ?_⟩
    have key : ∀ {x y}, x ∈ C T → y ∈ C T → x ∈ C S → y ∈ C S := fun hx hy hxS => by
      rw [h.mem_iff] at hx hy hxS ⊢
      exact ⟨hTS hy.1, fun z hz => hR.trans _ _ _ (hy.2 _ hx.1) (hxS.2 z hz)⟩
    exact ⟨key hx hy, key hy hx⟩
  tfae_have 4 → 2 := by
    rintro ⟨hα, hβ⟩ S T x y hxS hyS hyT hxT
    have hx : x ∈ C {x, y} := hα S _ x
      (insert_subset (mem_of_mem hxS) (singleton_subset_iff.2 hyS)) (by simp) hxS
    have hTsub : {x, y} ⊆ T := insert_subset hxT (singleton_subset_iff.2 (mem_of_mem hyT))
    have hy : y ∈ C {x, y} := hα T _ y hTsub (by simp) hyT
    exact (hβ T _ x y hTsub hx hy).2 hyT
  tfae_have 2 → 3 := by
    rintro h S T hTS ⟨z, hz⟩
    rw [mem_inter] at hz
    ext x
    rw [mem_inter]
    constructor
    · intro hx
      exact ⟨h T S x z hx hz.2 hz.1 (hTS (mem_of_mem hx)), mem_of_mem hx⟩
    · rintro ⟨hx, hxT⟩
      obtain ⟨w, hw⟩ := C.nonempty' T ⟨x, hxT⟩
      exact h S T x w hx (hTS (mem_of_mem hw)) hw hxT
  tfae_have 3 → 1 := by
    intro h
    -- If `x` is chosen from the pair of `x` and `w`, and `w` from `S`, then `x` is chosen from `S`.
    have key : ∀ {S : Finset X} {x w}, w ∈ C S → x ∈ S → C.base x w → x ∈ C S := by
      intro S x w hw hx hxw
      have h1 := h S {x, w} (insert_subset hx (singleton_subset_iff.2 (mem_of_mem hw)))
        ⟨w, by simp [hw]⟩
      rw [base, h1] at hxw
      exact (mem_inter.1 hxw).1
    have hα : ∀ {S : Finset X} {x y}, x ∈ C S → y ∈ S → C.base x y := by
      intro S x y hx hy
      have h1 := h S {x, y} (insert_subset (mem_of_mem hx) (singleton_subset_iff.2 hy))
        ⟨x, by simp [hx]⟩
      rw [base, h1]; simp [hx]
    have hrat : C.Rationalizes C.base := by
      intro S; ext x
      refine ⟨fun hx => ⟨mem_of_mem hx, fun y => hα hx⟩, fun ⟨hx, h2⟩ => ?_⟩
      obtain ⟨w, hw⟩ := C.nonempty' S ⟨x, hx⟩
      exact key hw hx (h2 w (mem_of_mem hw))
    refine ⟨C.base, ⟨hrat.total, fun x y z hxy hyz => ?_⟩, hrat⟩
    suffices hx : x ∈ C {x, y, z} from hα hx (by simp)
    have hy : y ∈ C {x, y, z} → x ∈ C {x, y, z} := fun hy => key hy (by simp) hxy
    obtain ⟨w, hw⟩ := C.nonempty' {x, y, z} (insert_nonempty _ _)
    rcases mem_insert.1 (mem_of_mem hw) with rfl | h1
    · exact hw
    rcases mem_insert.1 h1 with rfl | h1
    · exact hy hw
    · rw [mem_singleton] at h1; subst h1
      exact hy (key hw (by simp) hyz)
  tfae_finish

/-- A weak order rationalises `C` if and only if `C` satisfies the weak axiom of revealed
preference. -/
theorem exists_isWeakOrder_iff_warp : (∃ R, IsWeakOrder R ∧ C.Rationalizes R) ↔ C.Warp :=
  rationalizable_isWeakOrder_tfae.out 1 2

/-- A weak order rationalises `C` if and only if `C` has the properties `α` and `β`. -/
theorem exists_isWeakOrder_iff_alpha_beta :
    (∃ R, IsWeakOrder R ∧ C.Rationalizes R) ↔ C.Alpha ∧ C.Beta :=
  rationalizable_isWeakOrder_tfae.out 1 4

/-- Path independence is `α` together with the Aizerman property. -/
theorem pathIndependent_iff : C.PathIndependent ↔ C.Alpha ∧ C.Aizerman := by
  constructor
  · intro h
    have hidem : ∀ S, C (C S) = C S := fun S => by
      have := h S S
      rw [union_self, union_self] at this
      exact this.symm
    refine ⟨fun S T x hTS hxT hx => ?_, fun S T hST hTS => ?_⟩
    · have h1 := h (S \ T) T
      rw [sdiff_union_of_subset hTS] at h1
      rw [h1] at hx
      refine (mem_union.1 (mem_of_mem hx)).resolve_left fun h2 => ?_
      exact (mem_sdiff.1 (mem_of_mem h2)).2 hxT
    · have h1 := h T (C S)
      have h2 := h T S
      rw [union_eq_left.2 hST, hidem] at h1
      rw [union_eq_right.2 hTS] at h2
      exact (h1.trans h2.symm).subset
  · rintro ⟨hα, hA⟩ S T
    have h1 : C (S ∪ T) ⊆ C S ∪ C T := fun x hx => mem_union.2 <|
      (mem_union.1 (mem_of_mem hx)).imp (fun h => hα _ _ _ subset_union_left h hx)
        fun h => hα _ _ _ subset_union_right h hx
    have h2 : C S ∪ C T ⊆ S ∪ T := union_subset_union (C.subset' S) (C.subset' T)
    exact Subset.antisymm (fun x hx => hα _ _ _ h2 (h1 hx) hx) (hA _ _ h1 h2)

/-- The weak axiom implies path independence. -/
theorem Warp.pathIndependent (h : C.Warp) : C.PathIndependent := by
  have h1 : C.ArrowAxiom := ((rationalizable_isWeakOrder_tfae (C := C)).out 2 3).1 h
  have h2 : C.Alpha ∧ C.Beta := ((rationalizable_isWeakOrder_tfae (C := C)).out 2 4).1 h
  refine pathIndependent_iff.2 ⟨h2.1, fun S T hST hTS => ?_⟩
  rcases (C S).eq_empty_or_nonempty with h0 | h0
  · have : S = ∅ := by
      by_contra h3; exact (C.nonempty' S (ne_empty_iff_nonempty.1 h3)).ne_empty h0
    subst this
    rw [subset_empty.1 hTS]
  · rw [h1 S T hTS (by rwa [inter_eq_left.2 hST])]
    exact inter_subset_left

/-! ### Ties -/

/-- For a choice function without ties, the property `α` alone is equivalent to rationalisability by
a linear order. -/
theorem Resolute.alpha_iff (hr : C.Resolute) :
    C.Alpha ↔ ∃ R, IsLinearOrder X R ∧ C.Rationalizes R := by
  constructor
  · intro hα
    have hanti : ∀ x y, C.base x y → C.base y x → x = y := by
      intro x y hxy hyx
      obtain ⟨z, hz⟩ := hr {x, y} (insert_nonempty _ _)
      rw [base, hz, mem_singleton] at hxy
      rw [base, pair_comm, hz, mem_singleton] at hyx
      rw [hxy, hyx]
    have hwarp : C.Warp := by
      intro S T x y hxS hyS hyT hxT
      have h1 : C.base x y := hα S _ x
        (insert_subset (mem_of_mem hxS) (singleton_subset_iff.2 hyS)) (by simp) hxS
      have h2 : C.base y x := hα T _ y
        (insert_subset (mem_of_mem hyT) (singleton_subset_iff.2 hxT)) (by simp) hyT
      rwa [hanti x y h1 h2]
    obtain ⟨R, hR, h⟩ := exists_isWeakOrder_iff_warp.2 hwarp
    refine ⟨R, ?_, h⟩
    exact { refl := hR.refl, trans := hR.trans, total := hR.total
            antisymm := by rw [h.eq_base]; exact hanti }
  · rintro ⟨R, -, h⟩
    exact h.alpha

end Base

/-- Break all ties in favour of the least element for a given linear order. -/
def breakTies [LinearOrder X] (C : ChoiceFunction X) : ChoiceFunction X where
  toFun S := if h : (C S).Nonempty then {(C S).min' h} else ∅
  subset' S := by
    split_ifs with h
    · exact singleton_subset_iff.2 (C.subset' S (min'_mem _ h))
    · exact empty_subset S
  nonempty' S hS := by
    rw [dite_eq_left_of_eq_true (eq_true (C.nonempty' S hS))]
    exact singleton_nonempty _

section BreakTies

variable [LinearOrder X]

/-- After breaking the ties, the least of the chosen alternatives is left. -/
theorem mem_breakTies : x ∈ C.breakTies S ↔ x ∈ C S ∧ ∀ y ∈ C S, x ≤ y := by
  change x ∈ (if h : (C S).Nonempty then {(C S).min' h} else ∅ : Finset X) ↔ _
  split_ifs with h
  · rw [mem_singleton]
    constructor
    · rintro rfl; exact ⟨min'_mem _ h, fun y hy => min'_le _ y hy⟩
    · rintro ⟨h1, h2⟩; exact le_antisymm (h2 _ (min'_mem _ h)) (min'_le _ x h1)
  · rw [not_nonempty_iff_eq_empty] at h
    simp [h]

/-- Breaking ties selects from the original choices. -/
theorem breakTies_subset : C.breakTies S ⊆ C S := fun _ h => (mem_breakTies.1 h).1

/-- After breaking the ties there are no ties. -/
theorem resolute_breakTies : C.breakTies.Resolute := fun S hS => by
  refine ⟨(C S).min' (C.nonempty' S hS), ?_⟩
  change (if h : (C S).Nonempty then {(C S).min' h} else ∅ : Finset X) = _
  rw [dite_eq_left_of_eq_true (eq_true (C.nonempty' S hS))]

/-- If the choices satisfy the weak axiom, then they still do so after breaking ties by a linear
order. So by `Resolute.alpha_iff` a linear order rationalises the result. -/
theorem Warp.breakTies (h : C.Warp) : C.breakTies.Warp := by
  intro S T x y hxS hyS hyT hxT
  rw [mem_breakTies] at hxS hyT ⊢
  have hx : x ∈ C T := h S T x y hxS.1 hyS hyT.1 hxT
  have hy : y ∈ C S := h T S y x hyT.1 hxT hxS.1 hyS
  have hxy : x = y := le_antisymm (hxS.2 y hy) (hyT.2 x hx)
  subst hxy
  exact ⟨hx, hyT.2⟩

end BreakTies

/-! ### Choices from a preference -/

/-- The choice function that takes the greatest elements for a decidable total preference without
strict cycles. -/
def ofPreference (R : X → X → Prop) [DecidableRel R] (hR : ∀ x y, R x y ∨ R y x)
    (h : Acyclic (Strict R)) : ChoiceFunction X where
  toFun S := S.filter fun x => ∀ y ∈ S, R x y
  subset' S := filter_subset _ S
  nonempty' S hS := by
    obtain ⟨x, hx, h'⟩ := (greatest_nonempty_iff_acyclic hR).2 h S S.finite_toSet hS
    exact ⟨x, mem_filter.2 ⟨hx, h'⟩⟩

/-- The choice function of a preference is rationalised by it. -/
theorem rationalizes_ofPreference (R : X → X → Prop) [DecidableRel R] (hR : ∀ x y, R x y ∨ R y x)
    (h : Acyclic (Strict R)) : (ofPreference R hR h).Rationalizes R := by
  intro S
  ext x
  simp [ofPreference, greatest]

end ChoiceFunction

end ChoiceFunctions
