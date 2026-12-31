/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ChoiceFunctions.Preference
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.NormNum

/-!
# Arrow's impossibility theorem

Every voter has a weak order of the alternatives. A *social welfare function* takes every such
profile to one weak order for the society. All profiles are admitted, and the result has to be a
weak order: both conditions are part of the type `SocialWelfareFunction`.

Arrow's theorem says that with at least three alternatives and finitely many voters, unanimity and
the independence of irrelevant alternatives force a dictator.

The proof follows Kirman and Sondermann. A coalition is *decisive* if the society prefers `x` to `y`
whenever all its members do. The decisive coalitions form an ultrafilter. On a finite set every
ultrafilter is principal, which gives the dictator. For infinitely many voters there are other
ultrafilters, and each of them defines a social welfare function without dictator (Fishburn).

## Main results

* `decisiveUltrafilter`: the decisive coalitions form an ultrafilter, for any set of voters.
* `arrow`: Arrow's theorem.
* `exists_nondictatorial`: with infinitely many voters the theorem fails.

## References

* K. J. Arrow, *Social Choice and Individual Values*, 2nd edition, Wiley, 1963
* P. C. Fishburn, *Arrow's impossibility theorem: concise proof and infinite voters*, Journal of
  Economic Theory 2 (1970)
* A. P. Kirman and D. Sondermann, *Arrow's theorem, many agents, and invisible dictators*, Journal
  of Economic Theory 5 (1972)
-/

@[expose] public section

namespace ChoiceFunctions

/-- A weak order of the alternatives, bundled with its relation. -/
@[ext]
structure WeakOrder (X : Type*) where
  /-- The relation "at least as good as". -/
  rel : X → X → Prop
  /-- The relation is total and transitive. -/
  isWeakOrder : IsWeakOrder rel

namespace WeakOrder

variable {X : Type*}

/-- The strict preference. -/
def Prefers (r : WeakOrder X) (x y : X) : Prop := Strict r.rel x y

/-- The weak order given by a function to a linear order. Larger values are better. -/
def ofUtility {K : Type*} [LinearOrder K] (u : X → K) : WeakOrder X where
  rel x y := u y ≤ u x
  isWeakOrder := ⟨fun x y => le_total (u y) (u x), fun _ _ _ h₁ h₂ => h₂.trans h₁⟩

/-- In the order of a utility function, `x` is at least as good as `y` if its utility is at least as
large. -/
theorem ofUtility_rel {K : Type*} [LinearOrder K] {u : X → K} {x y : X} :
    (ofUtility u).rel x y ↔ u y ≤ u x := Iff.rfl

/-- In the order of a utility function, `x` is preferred to `y` if its utility is larger. -/
theorem ofUtility_prefers {K : Type*} [LinearOrder K] {u : X → K} {x y : X} :
    (ofUtility u).Prefers x y ↔ u y < u x :=
  ⟨fun h => not_le.1 h.2, fun h => ⟨h.le, not_le.2 h⟩⟩

/-- If `x` is not at least as good as `y`, then `y` is preferred to `x`, and conversely. -/
theorem not_rel {r : WeakOrder X} {x y : X} : ¬ r.rel x y ↔ r.Prefers y x := r.isWeakOrder.not_iff

/-- If `x` is not preferred to `y`, then `y` is at least as good as `x`, and conversely. -/
theorem not_prefers {r : WeakOrder X} {x y : X} : ¬ r.Prefers x y ↔ r.rel y x := by
  rw [← not_rel, not_not]

/-- Strict preference is transitive. -/
theorem Prefers.trans {r : WeakOrder X} {x y z : X} (h : r.Prefers x y) (h' : r.Prefers y z) :
    r.Prefers x z := r.isWeakOrder.quasiTransitive _ _ _ h h'

/-- Strict preference is asymmetric. -/
theorem Prefers.not_prefers {r : WeakOrder X} {x y : X} (h : r.Prefers x y) : ¬ r.Prefers y x :=
  Strict.asymm h

end WeakOrder

/-- A social welfare function: every profile of weak orders is taken to a weak order. The voters are
the elements of `ι`. -/
abbrev SocialWelfareFunction (ι X : Type*) : Type _ := (ι → WeakOrder X) → WeakOrder X

namespace SocialWelfareFunction

variable {ι X : Type*} (F : SocialWelfareFunction ι X)

/-- The (weak) Pareto principle, or unanimity: if every voter prefers `x` to `y`, then so does the
society. -/
def Pareto : Prop := ∀ (p : ι → WeakOrder X) (x y : X),
  (∀ i, (p i).Prefers x y) → (F p).Prefers x y

/-- Independence of irrelevant alternatives: the social preference between `x` and `y` depends only
on the individual preferences between `x` and `y`. -/
def IIA : Prop := ∀ (p q : ι → WeakOrder X) (x y : X),
  (∀ i, ((p i).rel x y ↔ (q i).rel x y) ∧ ((p i).rel y x ↔ (q i).rel y x)) →
    ((F p).rel x y ↔ (F q).rel x y)

/-- The voter `i` is a dictator: whenever `i` prefers `x` to `y`, so does the society. This is about
strict preference. If `i` is indifferent, then the society may still prefer one of the two. -/
def IsDictator (i : ι) : Prop := ∀ (p : ι → WeakOrder X) (x y : X),
  (p i).Prefers x y → (F p).Prefers x y

/-- The coalition `S` is decisive: whenever all its members prefer `x` to `y`, so does the
society. -/
def Decisive (S : Set ι) : Prop := ∀ (p : ι → WeakOrder X) (x y : X),
  (∀ i ∈ S, (p i).Prefers x y) → (F p).Prefers x y

variable {F}

/-- A dictator is a voter who is decisive alone. -/
theorem isDictator_iff {i : ι} : F.IsDictator i ↔ F.Decisive {i} := by
  simp [IsDictator, Decisive]

/-- A coalition that contains a decisive one is decisive. -/
theorem Decisive.mono {S T : Set ι} (h : F.Decisive S) (hST : S ⊆ T) : F.Decisive T :=
  fun p x y hp => h p x y fun i hi => hp i (hST hi)

/-- The Pareto principle says that all voters together are decisive. -/
theorem pareto_iff : F.Pareto ↔ F.Decisive Set.univ := by simp [Pareto, Decisive]

/-- Independence for the strict preference. -/
theorem IIA.prefers_iff (hI : F.IIA) {p q : ι → WeakOrder X} {x y : X}
    (h : ∀ i, ((p i).rel x y ↔ (q i).rel x y) ∧ ((p i).rel y x ↔ (q i).rel y x)) :
    (F p).Prefers x y ↔ (F q).Prefers x y := by
  rw [← WeakOrder.not_rel, ← WeakOrder.not_rel, hI p q y x fun i => (h i).symm]

/-- Two weak orders agree on two alternatives if both prefer the first one strictly. -/
private theorem agree {r s : WeakOrder X} {x y : X} (h : r.Prefers x y) (h' : s.Prefers x y) :
    (r.rel x y ↔ s.rel x y) ∧ (r.rel y x ↔ s.rel y x) :=
  ⟨iff_of_true h.1 h'.1, iff_of_false h.2 h'.2⟩

/-- A preference on three alternatives, given by three numbers. Everything else is ranked with the
third one. -/
private noncomputable def three [DecidableEq X] (a b : X) (ka kb kc : ℕ) : WeakOrder X :=
  .ofUtility fun z => if z = a then ka else if z = b then kb else kc

private theorem exists_three (hX : 3 ≤ ENat.card X) : ∃ x y z : X, y ≠ x ∧ z ≠ x ∧ z ≠ y := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨x⟩⟩
  · rw [(ENat.card_eq_zero_iff_empty X).2 h] at hX
    norm_num at hX
  obtain ⟨y, hyx, -⟩ := ENat.exists_ne_ne_of_three_le hX x x
  obtain ⟨z, hzx, hzy⟩ := ENat.exists_ne_ne_of_three_le hX x y
  exact ⟨x, y, z, hyx, hzx, hzy⟩

/-- The coalition `S` prevails for `x` against `y`: in some profile all its members prefer `x` to
`y`, all others prefer `y` to `x`, and the society prefers `x` to `y`. -/
private def Prevails (F : SocialWelfareFunction ι X) (S : Set ι) (x y : X) : Prop :=
  ∃ p : ι → WeakOrder X, (∀ i ∈ S, (p i).Prefers x y) ∧ (∀ i ∉ S, (p i).Prefers y x) ∧
    (F p).Prefers x y

section Contagion

variable (hP : F.Pareto) (hI : F.IIA)
include hP hI

/-- If `S` prevails for `x` against `y`, then `S` enforces `x` against every third alternative. -/
private theorem Prevails.right {S : Set ι} {x y z : X} (h : Prevails F S x y) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) {p : ι → WeakOrder X} (hp : ∀ i ∈ S, (p i).Prefers x z) :
    (F p).Prefers x z := by
  classical
  obtain ⟨r, hr, hr', hF⟩ := h
  -- The members of `S` put `y` between `x` and `z`, the others put `y` on top.
  let q : ι → WeakOrder X := fun i =>
    if i ∈ S then three x y 2 1 0
    else three x y (if (p i).rel x z then 1 else 0) 2 (if (p i).rel z x then 1 else 0)
  have hq : ∀ i ∈ S, (q i).Prefers x y ∧ (q i).Prefers x z ∧ (q i).Prefers y z := fun i hi => by
    simp [q, hi, three, WeakOrder.ofUtility_prefers, hxy.symm, hxz.symm, hyz.symm]
  have hq' : ∀ i ∉ S, (q i).Prefers y x ∧ (q i).Prefers y z := fun i hi => by
    simp only [q, hi, ite_false, three, WeakOrder.ofUtility_prefers, hxy.symm, hxz.symm, hyz.symm,
      ite_true]
    constructor <;> split_ifs <;> simp
  have h1 : (F q).Prefers x y := by
    refine (hI.prefers_iff fun i => ?_).1 hF
    by_cases hi : i ∈ S
    · exact agree (hr i hi) (hq i hi).1
    · exact (agree (hr' i hi) (hq' i hi).1).symm
  have h2 : (F q).Prefers y z := hP q y z fun i => by
    by_cases hi : i ∈ S
    exacts [(hq i hi).2.2, (hq' i hi).2]
  refine (hI.prefers_iff fun i => ?_).1 (h1.trans h2)
  by_cases hi : i ∈ S
  · exact agree (hq i hi).2.1 (hp i hi)
  · have := (p i).isWeakOrder.total x z
    simp only [q, hi, ite_false, three, WeakOrder.ofUtility_rel, hxz.symm, hyz.symm, ite_true]
    by_cases h1 : (p i).rel x z <;> by_cases h2 : (p i).rel z x <;> simp_all

/-- If `S` prevails for `x` against `y`, then `S` enforces every third alternative against `y`. -/
private theorem Prevails.left {S : Set ι} {x y z : X} (h : Prevails F S x y) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) {p : ι → WeakOrder X} (hp : ∀ i ∈ S, (p i).Prefers z y) :
    (F p).Prefers z y := by
  classical
  obtain ⟨r, hr, hr', hF⟩ := h
  -- The members of `S` put `x` between `z` and `y`, the others put `x` at the bottom.
  let q : ι → WeakOrder X := fun i =>
    if i ∈ S then three x y 1 0 2
    else three x y 0 (if (p i).rel y z then 2 else 1) (if (p i).rel z y then 2 else 1)
  have hq : ∀ i ∈ S, (q i).Prefers x y ∧ (q i).Prefers z x ∧ (q i).Prefers z y := fun i hi => by
    simp [q, hi, three, WeakOrder.ofUtility_prefers, hxy.symm, hxz.symm, hyz.symm]
  have hq' : ∀ i ∉ S, (q i).Prefers y x ∧ (q i).Prefers z x := fun i hi => by
    simp only [q, hi, ite_false, three, WeakOrder.ofUtility_prefers, hxy.symm, hxz.symm, hyz.symm,
      ite_true]
    constructor <;> split_ifs <;> simp
  have h1 : (F q).Prefers x y := by
    refine (hI.prefers_iff fun i => ?_).1 hF
    by_cases hi : i ∈ S
    · exact agree (hr i hi) (hq i hi).1
    · exact (agree (hr' i hi) (hq' i hi).1).symm
  have h2 : (F q).Prefers z x := hP q z x fun i => by
    by_cases hi : i ∈ S
    exacts [(hq i hi).2.1, (hq' i hi).2]
  refine (hI.prefers_iff fun i => ?_).1 (h2.trans h1)
  by_cases hi : i ∈ S
  · exact agree (hq i hi).2.2 (hp i hi)
  · have := (p i).isWeakOrder.total y z
    simp only [q, hi, ite_false, three, WeakOrder.ofUtility_rel, hxy.symm, hxz.symm, hyz.symm,
      ite_true]
    by_cases h1 : (p i).rel y z <;> by_cases h2 : (p i).rel z y <;> simp_all

omit hP hI in
/-- What a coalition enforces it also prevails for. -/
private theorem prevails_of_enforces {S : Set ι} {x y : X} (hxy : x ≠ y)
    (h : ∀ p : ι → WeakOrder X, (∀ i ∈ S, (p i).Prefers x y) → (F p).Prefers x y) :
    Prevails F S x y := by
  classical
  let q : ι → WeakOrder X := fun i => if i ∈ S then three x y 1 0 0 else three x y 0 1 0
  have hq : ∀ i ∈ S, (q i).Prefers x y := fun i hi => by
    simp [q, hi, three, WeakOrder.ofUtility_prefers, hxy.symm]
  exact ⟨q, hq, fun i hi => by simp [q, hi, three, WeakOrder.ofUtility_prefers, hxy.symm], h q hq⟩

variable (hX : 3 ≤ ENat.card X)
include hX

/-- The contagion lemma: a coalition that prevails once, for one pair of alternatives, is
decisive. -/
private theorem Prevails.decisive {S : Set ι} {x y : X} (h : Prevails F S x y) (hxy : x ≠ y) :
    F.Decisive S := by
  have hright : ∀ {x y z}, Prevails F S x y → x ≠ y → x ≠ z → y ≠ z → Prevails F S x z :=
    fun h h1 h2 h3 => prevails_of_enforces h2 fun p => h.right hP hI h1 h2 h3
  have hleft : ∀ {x y z}, Prevails F S x y → x ≠ y → x ≠ z → y ≠ z → Prevails F S z y :=
    fun h h1 h2 h3 => prevails_of_enforces h3.symm fun p => h.left hP hI h1 h2 h3
  -- The coalition prevails for every pair.
  have hall : ∀ a b, a ≠ b → Prevails F S a b := by
    intro a b hab
    -- First prevail for some alternative against `b`, or against a third one.
    by_cases hxb : x = b
    · subst hxb
      by_cases hya : y = a
      · -- The pair is turned around with a third alternative.
        subst hya
        obtain ⟨c, hcx, hcy⟩ := ENat.exists_ne_ne_of_three_le hX x y
        have h1 := hright h hxy hcx.symm hcy.symm
        have h2 := hleft h1 hcx.symm hxy hcy
        exact hright h2 hcy.symm hxy.symm hcx
      · have h1 := hleft h hxy (Ne.symm hab) hya
        exact hright h1 (Ne.symm hya) hab hxy.symm
    · by_cases hyb : y = b
      · subst hyb
        by_cases hxa : x = a
        · exact hxa ▸ h
        · exact hleft h hxy hxa hab.symm
      · have h1 := hright h hxy hxb hyb
        by_cases hxa : x = a
        · exact hxa ▸ h1
        · exact hleft h1 hxb hxa hab.symm
  intro p a b hp
  by_cases hab : a = b
  · subst hab
    -- Then `S` has no members, but it prevails for a pair and against it.
    have hempty : ∀ i, i ∉ S := fun i hi => Strict.irrefl a (hp i hi)
    obtain ⟨q, -, hq, hF⟩ := h
    exact absurd (hP q y x fun i => hq i (hempty i)) hF.not_prefers
  · obtain ⟨c, hca, hcb⟩ := ENat.exists_ne_ne_of_three_le hX a b
    exact (hall a c hca.symm).right hP hI hca.symm hab hcb hp

omit hP hI in
/-- The empty coalition is not decisive. -/
theorem not_decisive_empty : ¬ F.Decisive (∅ : Set ι) := by
  intro h
  obtain ⟨x, y, -⟩ := exists_three hX
  have p : ι → WeakOrder X := fun _ => .ofUtility fun _ => 0
  exact (h p x y (by simp)).not_prefers (h p y x (by simp))

/-- The intersection of two decisive coalitions is decisive. -/
theorem Decisive.inter {S T : Set ι} (hS : F.Decisive S) (hT : F.Decisive T) :
    F.Decisive (S ∩ T) := by
  classical
  obtain ⟨x, y, z, hyx, hzx, hzy⟩ := exists_three hX
  -- Only the members of both coalitions prefer `x` to `z`.
  let q : ι → WeakOrder X := fun i =>
    if i ∈ S then if i ∈ T then three x y 2 1 0 else three x y 1 0 2
    else if i ∈ T then three x y 0 2 1 else three x y 0 1 2
  have h1 : (F q).Prefers x y := hS q x y fun i hi => by
    by_cases hi' : i ∈ T <;> simp [q, hi, hi', three, WeakOrder.ofUtility_prefers, hyx]
  have h2 : (F q).Prefers y z := hT q y z fun i hi => by
    by_cases hi' : i ∈ S <;> simp [q, hi, hi', three, WeakOrder.ofUtility_prefers, hyx, hzx, hzy]
  refine Prevails.decisive hP hI hX ⟨q, fun i hi => ?_, fun i hi => ?_, h1.trans h2⟩ hzx.symm
  · simp [q, hi.1, hi.2, three, WeakOrder.ofUtility_prefers, hzx, hzy]
  · by_cases h3 : i ∈ S <;> by_cases h4 : i ∈ T
    · exact absurd ⟨h3, h4⟩ hi
    all_goals simp [q, h3, h4, three, WeakOrder.ofUtility_prefers, hzx, hzy]

/-- Of a coalition and its complement at least one is decisive. -/
theorem decisive_or_compl (S : Set ι) : F.Decisive S ∨ F.Decisive Sᶜ := by
  classical
  obtain ⟨x, y, z, hyx, hzx, hzy⟩ := exists_three hX
  -- The members of `S` rank `x`, `z`, `y`, the others `z`, `y`, `x`.
  let q : ι → WeakOrder X := fun i => if i ∈ S then three x y 2 0 1 else three x y 0 1 2
  by_cases h : (F q).Prefers x y
  · refine .inl (Prevails.decisive hP hI hX ⟨q, fun i hi => ?_, fun i hi => ?_, h⟩ hyx.symm)
    · simp [q, hi, three, WeakOrder.ofUtility_prefers, hyx]
    · simp [q, hi, three, WeakOrder.ofUtility_prefers, hyx]
  · have h1 : (F q).Prefers z y := hP q z y fun i => by
      by_cases hi : i ∈ S <;> simp [q, hi, three, WeakOrder.ofUtility_prefers, hyx, hzx, hzy]
    have h2 : (F q).Prefers z x :=
      (F q).isWeakOrder.strict_of_strict_of_le h1 (WeakOrder.not_prefers.1 h)
    refine .inr (Prevails.decisive hP hI hX ⟨q, fun i hi => ?_, fun i hi => ?_, h2⟩ hzx)
    · simp [q, show i ∉ S from hi, three, WeakOrder.ofUtility_prefers, hzx, hzy]
    · simp [q, show i ∈ S from not_not.1 hi, three, WeakOrder.ofUtility_prefers, hzx, hzy]

end Contagion

/-- The theorem of Kirman and Sondermann: with at least three alternatives, the decisive coalitions
of a social welfare function with the Pareto principle and independence form an ultrafilter. The set
of voters may be infinite. -/
def decisiveUltrafilter (hP : F.Pareto) (hI : F.IIA) (hX : 3 ≤ ENat.card X) : Ultrafilter ι :=
  .ofComplNotMemIff
    { sets := {S | F.Decisive S}
      univ_sets := pareto_iff.1 hP
      sets_of_superset := Decisive.mono
      inter_sets := Decisive.inter hP hI hX }
    fun S => ⟨(decisive_or_compl hP hI hX S).resolve_right, fun h h' =>
      not_decisive_empty hX (Set.inter_compl_self S ▸ Decisive.inter hP hI hX h h')⟩

/-- The members of `decisiveUltrafilter` are the decisive coalitions. -/
theorem mem_decisiveUltrafilter (hP : F.Pareto) (hI : F.IIA) (hX : 3 ≤ ENat.card X) {S : Set ι} :
    S ∈ decisiveUltrafilter hP hI hX ↔ F.Decisive S := Iff.rfl

/-- Arrow's impossibility theorem. If there are at least three alternatives and finitely many
voters, then every social welfare function with the Pareto principle and independence of irrelevant
alternatives has a dictator. -/
theorem arrow [Finite ι] (hP : F.Pareto) (hI : F.IIA) (hX : 3 ≤ ENat.card X) :
    ∃ i, F.IsDictator i := by
  obtain ⟨i, hi⟩ := (decisiveUltrafilter hP hI hX).eq_pure_of_finite
  refine ⟨i, isDictator_iff.2 ((mem_decisiveUltrafilter hP hI hX).1 ?_)⟩
  rw [hi]
  exact Ultrafilter.mem_pure.2 rfl

/-- With at least two alternatives there is at most one dictator. -/
theorem IsDictator.unique [Nontrivial X] {i j : ι} (hi : F.IsDictator i) (hj : F.IsDictator j) :
    i = j := by
  classical
  by_contra hij
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let q : ι → WeakOrder X := fun k => if k = i then three x y 1 0 0 else three x y 0 1 0
  have h1 : (F q).Prefers x y := hi q x y (by
    simp [q, three, WeakOrder.ofUtility_prefers, hxy.symm])
  have h2 : (F q).Prefers y x := hj q y x (by
    simp [q, three, WeakOrder.ofUtility_prefers, hxy.symm, Ne.symm hij])
  exact h1.not_prefers h2

/-! ### Infinitely many voters -/

/-- The social welfare function of an ultrafilter on the set of voters: `x` is at least as good as
`y` for the society if this holds for almost all voters. -/
def ofUltrafilter (U : Ultrafilter ι) : SocialWelfareFunction ι X := fun p =>
  { rel := fun x y => ∀ᶠ i in U, (p i).rel x y
    isWeakOrder.total := fun x y => by
        rw [← Ultrafilter.eventually_or]
        exact .of_forall fun i => (p i).isWeakOrder.total x y
    isWeakOrder.trans := fun x y z h₁ h₂ => (h₁.and h₂).mono fun i h =>
        (p i).isWeakOrder.trans x y z h.1 h.2 }

/-- The society prefers `x` to `y` if almost all voters do. -/
theorem ofUltrafilter_prefers {U : Ultrafilter ι} {p : ι → WeakOrder X} {x y : X} :
    (ofUltrafilter U p).Prefers x y ↔ ∀ᶠ i in U, (p i).Prefers x y := by
  simp only [← WeakOrder.not_rel, Ultrafilter.eventually_not]
  exact Iff.rfl

/-- The social welfare function of an ultrafilter satisfies the Pareto principle. -/
theorem pareto_ofUltrafilter (U : Ultrafilter ι) : (ofUltrafilter (X := X) U).Pareto :=
  fun _ _ _ h => ofUltrafilter_prefers.2 (.of_forall h)

/-- The social welfare function of an ultrafilter is independent of irrelevant alternatives. -/
theorem iia_ofUltrafilter (U : Ultrafilter ι) : (ofUltrafilter (X := X) U).IIA :=
  fun _ _ _ _ h => Filter.eventually_congr (.of_forall fun i => (h i).1)

/-- With at least two alternatives, the voter `i` is a dictator only for the principal ultrafilter
at `i`. -/
theorem isDictator_ofUltrafilter_iff [Nontrivial X] {U : Ultrafilter ι} {i : ι} :
    (ofUltrafilter (X := X) U).IsDictator i ↔ U = pure i := by
  classical
  constructor
  · intro h
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    let q : ι → WeakOrder X := fun k => if k = i then three x y 1 0 0 else three x y 0 1 0
    have h1 := ofUltrafilter_prefers.1 (h q x y (by
      simp [q, three, WeakOrder.ofUtility_prefers, hxy.symm]))
    have h2 : ∀ᶠ k in U, k = i := h1.mono fun k hk => by
      by_contra hki
      simp [q, hki, three, WeakOrder.ofUtility_prefers, hxy.symm] at hk
    refine Ultrafilter.eq_of_le ?_
    rw [Ultrafilter.coe_pure, Filter.le_pure_iff]
    exact h2
  · rintro rfl p x y h
    exact ofUltrafilter_prefers.2 h

/-- With infinitely many voters there is a social welfare function with the Pareto principle and
independence of irrelevant alternatives, but without a dictator. So `Finite ι` is needed in
`arrow`. -/
theorem exists_nondictatorial (ι X : Type*) [Infinite ι] [Nontrivial X] :
    ∃ F : SocialWelfareFunction ι X, F.Pareto ∧ F.IIA ∧ ∀ i, ¬ F.IsDictator i := by
  refine ⟨ofUltrafilter (Filter.hyperfilter ι), pareto_ofUltrafilter _, iia_ofUltrafilter _,
    fun i h => ?_⟩
  rw [isDictator_ofUltrafilter_iff] at h
  have h1 : ({i} : Set ι) ∈ Filter.hyperfilter ι := by rw [h]; exact Ultrafilter.mem_pure.2 rfl
  exact Filter.notMem_hyperfilter_of_finite (Set.finite_singleton i) h1

end SocialWelfareFunction

end ChoiceFunctions
