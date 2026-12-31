/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ChoiceFunctions

/-! Every definition has instances and counterexamples, and examples show what the hypotheses of the
main theorems are for. -/

namespace ChoiceFunctionsTest.Sanity

open ChoiceFunctions Set

/-! ### Preferences -/

/-- The strict preference of rock, paper and scissors is a cycle. -/
def beats (x y : Fin 3) : Prop := y ≠ x + 1

instance : DecidableRel beats := fun _ _ => inferInstanceAs (Decidable (_ ≠ _))

example : ¬ Acyclic (Strict beats) := fun h =>
  h 0 (.tail (.tail (.single (b := 2) (by decide)) (c := 1) (by decide)) (by decide))

example : maximal beats univ = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨-, h⟩
  exact h (x + 1) trivial (by revert x; decide)

/-- Indifference that is not transitive: only a difference of two is noticed. The preference is
quasi-transitive, but no weak order. -/
def notice (x y : Fin 3) : Prop := (y : ℕ) < x + 2

instance : DecidableRel notice := fun _ _ => inferInstanceAs (Decidable (_ < _))

example : QuasiTransitive notice ∧ ¬ IsWeakOrder notice :=
  ⟨by unfold QuasiTransitive; decide, fun h => absurd (h.trans 0 1 2 (by decide) (by decide))
    (by decide)⟩

/-- `0` and `1` are indifferent, and so are `1` and `2`, but `2` is better than `0`. Everything is
indifferent to itself. For a weak order this cannot happen: there indifference means equal
utility. -/
example : Indiff notice 0 1 ∧ Indiff notice 1 2 ∧ ¬ Indiff notice 0 2 ∧ Strict notice 2 0 ∧
    ∀ x, Indiff notice x x := by unfold Indiff; decide

example (x y : ℝ) : Indiff (fun x y : ℝ => x ^ 2 ≤ y ^ 2) x y ↔ x = y ∨ x = -y := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- Acyclic does not imply quasi-transitive: `0` is better than `1` and `1` is better than `2`, but
`0` and `2` are equally good. -/
def acyc (x y : Fin 3) : Prop := (x, y) ≠ (1, 0) ∧ (x, y) ≠ (2, 1)

instance : DecidableRel acyc := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

example : Acyclic (Strict acyc) ∧ ¬ QuasiTransitive acyc := by
  constructor
  · have h1 : ∀ x y, Strict acyc x y → x < y := by decide
    have key : ∀ x y, Relation.TransGen (Strict acyc) x y → x < y := fun x y h => by
      induction h with
      | single h => exact h1 _ _ h
      | tail _ h ih => exact ih.trans (h1 _ _ h)
    exact fun x h => lt_irrefl x (key x x h)
  · unfold QuasiTransitive; decide

/-- The set has to be compact: on all real numbers there is no best element. -/
example : greatest (fun x y : ℝ => y ≤ x) univ = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  exact fun h => (lt_add_one x).not_ge (h.2 (x + 1) trivial)

/-- The upper sets have to be closed: here the utility jumps down at the right end of the compact
interval, and there is no best element. -/
example : greatest (fun x y : ℝ => (if y = 1 then 0 else y) ≤ if x = 1 then 0 else x) (Icc 0 1) =
    ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨⟨h0, h1⟩, h⟩
  have h2 := h ((x + 1) / 2) ⟨by linarith, by linarith⟩
  have h3 := h (1 / 2) ⟨by norm_num, by norm_num⟩
  by_cases hx : x = 1
  · norm_num [hx] at h3
  · have h4 : (x + 1) / 2 ≠ 1 := fun h5 => hx (by linarith)
    have h5 : x < 1 := lt_of_le_of_ne h1 hx
    simp only [h4, hx, ite_false] at h2
    linarith

/-- The set has to be finite in `IsWeakOrder.greatest_nonempty`. -/
example : IsWeakOrder (fun x y : ℕ => y ≤ x) ∧ greatest (fun x y : ℕ => y ≤ x) univ = ∅ := by
  refine ⟨⟨fun x y => le_total y x, fun _ _ _ h h' => h'.trans h⟩, ?_⟩
  ext x
  simp only [mem_empty_iff_false, iff_false]
  exact fun h => (Nat.lt_succ_self x).not_ge (h.2 (x + 1) trivial)

/-! ### The domain of a choice function -/

/-- Choices from the three pairs only, which go round in a circle. -/
def pairs : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}

/-- `0` is chosen against `1`, `1` against `2`, and `2` against `0`. -/
def circle (S : Finset (Fin 3)) : Finset (Fin 3) :=
  if S = {0, 1} then {0} else if S = {1, 2} then {1} else {2}

/-- If only some sets are in the domain, then the weak axiom does not give a weak order. -/
example : (∀ S ∈ pairs, circle S ⊆ S ∧ (circle S).Nonempty) ∧
    (∀ S ∈ pairs, ∀ T ∈ pairs, ∀ x y, x ∈ circle S → y ∈ S → y ∈ circle T → x ∈ T →
      x ∈ circle T) ∧
    ¬ ∃ R, IsWeakOrder R ∧ ∀ S ∈ pairs, (circle S : Set (Fin 3)) = greatest R S := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨R, hR, h⟩
  have key : ∀ S ∈ pairs, ∀ x ∈ circle S, ∀ y ∈ S, R x y := fun S hS x hx y hy => by
    have h1 : x ∈ greatest R (S : Set (Fin 3)) := h S hS ▸ hx
    exact h1.2 y hy
  have h01 := key {0, 1} (by decide) 0 (by decide) 1 (by decide)
  have h12 := key {1, 2} (by decide) 1 (by decide) 2 (by decide)
  have h0 : (0 : Fin 3) ∈ greatest R (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    refine ⟨by simp, fun y hy => ?_⟩
    have hy' : y = 0 ∨ y = 2 := by simpa using hy
    rcases hy' with rfl | rfl
    exacts [hR.refl 0, hR.trans _ _ _ h01 h12]
  rw [← h _ (by decide)] at h0
  exact absurd (Finset.mem_coe.1 h0) (by decide)

/-! ### The base relation -/

/-- In the circle `0` is chosen against `1`, `1` against `2`, and `2` against `0`. From all three
everything is chosen. -/
def circular : ChoiceFunction (Fin 3) where
  toFun S := if S ∈ pairs then circle S else S
  subset' := by decide
  nonempty' := by decide

/-- The base relation contains the choices from pairs. Here it is a cycle, and it does not
rationalise the choice from all three alternatives. -/
example : (∀ x y, circular.base x y ↔ x = y ∨ y = x + 1) ∧
    ¬ circular.Rationalizes circular.base := by
  have h1 : ∀ x y, circular.base x y ↔ x = y ∨ y = x + 1 := by
    unfold ChoiceFunction.base; decide
  refine ⟨h1, fun h => ?_⟩
  have h2 : (0 : Fin 3) ∈ circular Finset.univ := by decide
  exact absurd ((h1 0 2).1 ((h.mem_iff.1 h2).2 2 (Finset.mem_univ _))) (by decide)

/-! ### Arrow's theorem -/

/-- For three alternatives the theorem says something: a dictatorship satisfies its hypotheses. -/
example : ∃ F : SocialWelfareFunction (Fin 2) (Fin 3), F.Pareto ∧ F.IIA ∧ F.IsDictator 0 :=
  ⟨fun p => p 0, fun _ _ _ h => h 0, fun _ _ _ _ h => (h 0).1, fun _ _ _ h => h⟩

/-- The voters in `S` prefer `0` to `1`, all others prefer `1` to `0`. -/
noncomputable def split {ι : Type*} (S : Set ι) (i : ι) : WeakOrder (Fin 3) :=
  open scoped Classical in .ofUtility (if i ∈ S then ![1, 0, 0] else ![0, 1, 0] : Fin 3 → ℕ)

theorem split_of_mem {ι : Type*} {S : Set ι} {i : ι} (h : i ∈ S) : (split S i).Prefers 0 1 := by
  simp [split, WeakOrder.ofUtility_prefers, h]

theorem split_of_notMem {ι : Type*} {S : Set ι} {i : ι} (h : i ∉ S) : (split S i).Prefers 1 0 := by
  simp [split, WeakOrder.ofUtility_prefers, h]

/-- In a dictatorship the decisive coalitions are the ones that contain the dictator. -/
theorem decisive_dictatorship {ι : Type*} (i : ι) (S : Set ι) :
    SocialWelfareFunction.Decisive (fun p : ι → WeakOrder (Fin 3) => p i) S ↔ i ∈ S := by
  refine ⟨fun h => ?_, fun h p x y hp => hp i h⟩
  by_contra hi
  exact (h (split S) 0 1 fun _ => split_of_mem).not_prefers (split_of_notMem hi)

/-- So the ultrafilter of a dictatorship is the principal one. -/
example (i : Fin 2) : SocialWelfareFunction.decisiveUltrafilter
    (F := fun p : Fin 2 → WeakOrder (Fin 3) => p i) (fun _ _ _ h => h i) (fun _ _ _ _ h => (h i).1)
    (by simp) = pure i := by
  ext S
  exact (decisive_dictatorship i S).trans Ultrafilter.mem_pure.symm

/-- The two constructions are inverse to each other in this direction: the decisive coalitions of
the social welfare function of `U` are the members of `U`, for any set of voters. -/
example {ι : Type*} (U : Ultrafilter ι) :
    SocialWelfareFunction.decisiveUltrafilter (X := Fin 3)
      (SocialWelfareFunction.pareto_ofUltrafilter U) (SocialWelfareFunction.iia_ofUltrafilter U)
      (by simp) = U := by
  ext S
  rw [SocialWelfareFunction.mem_decisiveUltrafilter]
  refine ⟨fun h => ?_, fun h p x y hp => ?_⟩
  · by_contra hS
    have h1 := SocialWelfareFunction.ofUltrafilter_prefers.1 (h (split S) 0 1 fun _ => split_of_mem)
    exact hS (Filter.mem_of_superset h1 fun i hi => by
      by_contra hi'
      exact hi.not_prefers (split_of_notMem hi'))
  · exact SocialWelfareFunction.ofUltrafilter_prefers.2 (Filter.mem_of_superset h hp)

/-- For a principal ultrafilter the society has the preference of one voter. -/
example (p : ℕ → WeakOrder (Fin 3)) :
    SocialWelfareFunction.ofUltrafilter (pure 5 : Ultrafilter ℕ) p = p 5 := by
  ext x y
  exact Ultrafilter.mem_pure

/-- For an ultrafilter that is not principal finitely many voters do not count: the first hundred
prefer `0` to `1`, all others prefer `1`, and so does the society. -/
example : (SocialWelfareFunction.ofUltrafilter (Filter.hyperfilter ℕ) (split (Iio 100))).Prefers
    1 0 := by
  refine SocialWelfareFunction.ofUltrafilter_prefers.2 ?_
  refine Filter.mem_of_superset (Filter.compl_mem_hyperfilter_of_finite (finite_Iio 100)) ?_
  exact fun i hi => split_of_notMem hi

/-- Two alternatives are not enough: the majority of three voters has no dictator. -/
def majorityOfThree : SocialWelfareFunction (Fin 3) (Fin 2) := fun p =>
  { rel := majority p
    isWeakOrder.total := majority_total p
    isWeakOrder.trans := fun x y z h h' => by
      have hrefl : ∀ x, majority p x x := fun x => (majority_total p x x).elim id id
      have h2 : ∀ x y z : Fin 2, x = y ∨ y = z ∨ x = z := by decide
      rcases h2 x y z with rfl | rfl | rfl
      exacts [h', h, hrefl _] }

/-- Voter `i` prefers `0`, all others prefer `1`. -/
def against (i : Fin 3) : Fin 3 → WeakOrder (Fin 2) := fun j =>
  .ofUtility fun x => if (x = 0) = (j = i) then 1 else 0

theorem majorityOfThree_spec : majorityOfThree.Pareto ∧ majorityOfThree.IIA ∧
    ∀ i, ¬ majorityOfThree.IsDictator i := by
  refine ⟨fun p x y h => majority_pareto h, fun p q x y h => majority_iia h, fun i hi => ?_⟩
  have h1 : (majorityOfThree (against i)).Prefers 0 1 := hi _ _ _ <| by
    simp [against, WeakOrder.ofUtility_prefers]
  refine h1.not_prefers (strict_majority_iff.2 ?_)
  have h2 : ∀ j, (against i j).Prefers 0 1 ↔ j = i := fun j => by
    by_cases h : j = i <;> simp [against, WeakOrder.ofUtility_prefers, h]
  have h3 : ∀ j, (against i j).Prefers 1 0 ↔ j ≠ i := fun j => by
    by_cases h : j = i <;> simp [against, WeakOrder.ofUtility_prefers, h]
  simp only [h2, h3]
  have h4 : ∀ i : Fin 3, (Finset.univ.filter fun j => j = i).card <
    (Finset.univ.filter fun j => j ≠ i).card := by decide
  convert h4 i

/-- For three voters two are decisive, and one is not. -/
example : majorityOfThree.Decisive {0, 1} ∧ ¬ majorityOfThree.Decisive {0} := by
  classical
  constructor
  · intro p x y h
    have h0 := h 0 (by simp)
    have h1 := h 1 (by simp)
    refine strict_majority_iff.2 ?_
    have h2 : (Finset.univ.filter fun i => (p i).Prefers y x) ⊆ {2} := fun i hi => by
      rw [Finset.mem_filter] at hi
      fin_cases i
      exacts [(h0.not_prefers hi.2).elim, (h1.not_prefers hi.2).elim, by simp]
    have h3 : ({0, 1} : Finset (Fin 3)) ⊆ Finset.univ.filter fun i => (p i).Prefers x y :=
      fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · simp [h0]
        · rw [Finset.mem_singleton.1 hi]; simp [h1]
    have h4 := Finset.card_le_card h2
    have h5 := Finset.card_le_card h3
    have h6 : ({0, 1} : Finset (Fin 3)).card = 2 := rfl
    rw [Finset.card_singleton] at h4
    have h7 : (Finset.univ.filter fun i => (p i).Prefers y x).card <
      (Finset.univ.filter fun i => (p i).Prefers x y).card := by omega
    convert h7
  · exact fun h => majorityOfThree_spec.2.2 0 (SocialWelfareFunction.isDictator_iff.2 h)

/-- Without the Pareto principle the society may ignore all voters. -/
example : ∃ F : SocialWelfareFunction (Fin 2) (Fin 3), F.IIA ∧ ¬ F.Pareto ∧
    ∀ i, ¬ F.IsDictator i := by
  let r : WeakOrder (Fin 3) := .ofUtility fun _ => (0 : ℕ)
  let s : WeakOrder (Fin 3) := .ofUtility fun x => (x : ℕ)
  have hr : ∀ x y, ¬ r.Prefers x y := fun x y => by simp [r, WeakOrder.ofUtility_prefers]
  have hs : s.Prefers 1 0 := by simp [s, WeakOrder.ofUtility_prefers]
  exact ⟨fun _ => r, fun _ _ _ _ _ => Iff.rfl, fun h => hr _ _ (h (fun _ => s) 1 0 fun _ => hs),
    fun i h => hr _ _ (h (fun _ => s) 1 0 hs)⟩

open scoped Classical in
/-- The rule of Borda: a voter gives an alternative one point for each alternative that is worse. -/
noncomputable def borda : SocialWelfareFunction (Fin 2) (Fin 3) := fun p =>
  .ofUtility fun x => ∑ i, (Finset.univ.filter fun z => (p i).Prefers x z).card

theorem borda_pareto : borda.Pareto := fun p x y h => by
  classical
  refine WeakOrder.ofUtility_prefers.2 (Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun i _ => ?_)
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, fun he => ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact (h i).trans hz
  · have : y ∈ Finset.univ.filter fun z => (p i).Prefers x z := by simp [h i]
    rw [← he] at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.not_prefers this

/-- Voter `i` has the order `0`, `1`, `2`, and the other one has `1`, `2`, `0`. -/
def contrary (i : Fin 2) : Fin 2 → WeakOrder (Fin 3) := fun j =>
  .ofUtility (if j = i then ![2, 1, 0] else ![0, 2, 1] : Fin 3 → ℕ)

/-- It satisfies the Pareto principle and has no dictator, so by Arrow's theorem it is not
independent of irrelevant alternatives. -/
example : borda.Pareto ∧ (∀ i, ¬ borda.IsDictator i) ∧ ¬ borda.IIA := by
  have h : ∀ i, ¬ borda.IsDictator i := fun i hi => by
    have h1 := hi (contrary i) 0 1 (by simp [contrary, WeakOrder.ofUtility_prefers])
    refine h1.not_prefers (WeakOrder.ofUtility_prefers.2 ?_)
    simp only [contrary, WeakOrder.ofUtility_prefers]
    have h2 : ∀ i : Fin 2,
      ∑ j, (Finset.univ.filter fun z : Fin 3 => (if j = i then ![2, 1, 0] else ![0, 2, 1] :
        Fin 3 → ℕ) z < (if j = i then ![2, 1, 0] else ![0, 2, 1] : Fin 3 → ℕ) 0).card <
      ∑ j, (Finset.univ.filter fun z : Fin 3 => (if j = i then ![2, 1, 0] else ![0, 2, 1] :
        Fin 3 → ℕ) z < (if j = i then ![2, 1, 0] else ![0, 2, 1] : Fin 3 → ℕ) 1).card := by decide
    convert h2 i
  exact ⟨borda_pareto, h, fun hI =>
    let ⟨i, hi⟩ := SocialWelfareFunction.arrow borda_pareto hI (by simp)
    h i hi⟩

/-! ### Condorcet winners -/

/-- Of five voters two have the order `0`, `1`, `2`, two have `2`, `1`, `0`, and one has `1`, `0`,
`2`. -/
def five : Fin 5 → WeakOrder (Fin 3) := fun i => .ofUtility (utilities i)
where
  /-- The utilities of the voters. -/
  utilities : Fin 5 → Fin 3 → ℕ :=
    ![![2, 1, 0], ![2, 1, 0], ![0, 1, 2], ![0, 1, 2], ![1, 2, 0]]

/-- The compromise `1` beats both others by three votes to two, although only one voter has it on
the first place. The others are no winners. -/
example : CondorcetWinner five 1 ∧ ¬ CondorcetWinner five 0 ∧ ¬ CondorcetWinner five 2 := by
  have key : ∀ x y, Strict (majority five) x y ↔
      (Finset.univ.filter fun i => five.utilities i x < five.utilities i y).card <
        (Finset.univ.filter fun i => five.utilities i y < five.utilities i x).card := fun x y => by
    rw [strict_majority_iff]
    simp only [five, WeakOrder.ofUtility_prefers]
  simp only [CondorcetWinner, key]
  decide

/-- Two voters with opposite preferences: a tie is not enough for a winner. If there is only one
alternative, it wins without a contest. -/
example : (∀ x, ¬ CondorcetWinner (contrary 0) x) ∧
    CondorcetWinner (fun _ : Fin 2 => WeakOrder.ofUtility fun _ : Unit => (0 : ℕ)) () := by
  refine ⟨fun x h => ?_, fun y hy => (hy rfl).elim⟩
  have key : ∀ x y, Strict (majority (contrary 0)) x y →
      (Finset.univ.filter fun i : Fin 2 => (if i = 0 then ![2, 1, 0] else ![0, 2, 1] :
        Fin 3 → ℕ) x < (if i = 0 then ![2, 1, 0] else ![0, 2, 1] : Fin 3 → ℕ) y).card <
      (Finset.univ.filter fun i : Fin 2 => (if i = 0 then ![2, 1, 0] else ![0, 2, 1] :
        Fin 3 → ℕ) y < (if i = 0 then ![2, 1, 0] else ![0, 2, 1] : Fin 3 → ℕ) x).card :=
    fun x y h => by
      have h1 := strict_majority_iff.1 h
      simp only [contrary, WeakOrder.ofUtility_prefers] at h1
      convert h1
  have h1 : ∀ x : Fin 3, ∃ y, y ≠ x ∧ ¬ (Finset.univ.filter fun i : Fin 2 =>
      (if i = 0 then ![2, 1, 0] else ![0, 2, 1] : Fin 3 → ℕ) x <
        (if i = 0 then ![2, 1, 0] else ![0, 2, 1] : Fin 3 → ℕ) y).card <
      (Finset.univ.filter fun i : Fin 2 => (if i = 0 then ![2, 1, 0] else ![0, 2, 1] :
        Fin 3 → ℕ) y < (if i = 0 then ![2, 1, 0] else ![0, 2, 1] : Fin 3 → ℕ) x).card := by decide
  obtain ⟨y, hy, h2⟩ := h1 x
  exact h2 (key x y (h y hy))

/-! ### May's theorem -/

/-- Majority voting of three voters satisfies all three conditions. -/
example : Anonymous (simpleMajority (ι := Fin 3)) ∧ Neutral (simpleMajority (ι := Fin 3)) ∧
    PositivelyResponsive (simpleMajority (ι := Fin 3)) := may.2 rfl

/-- The result is always a tie: only the responsiveness fails. -/
example : Anonymous (fun _ : Fin 2 → SignType => 0) ∧ Neutral (fun _ : Fin 2 → SignType => 0) ∧
    ¬ PositivelyResponsive (fun _ : Fin 2 → SignType => 0) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun h => absurd (h 0 0 1 (by decide) (by decide)) (by decide)⟩

/-- The first alternative always wins: only the neutrality fails. -/
example : Anonymous (fun _ : Fin 2 → SignType => 1) ∧ ¬ Neutral (fun _ : Fin 2 → SignType => 1) ∧
    PositivelyResponsive (fun _ : Fin 2 → SignType => 1) :=
  ⟨fun _ _ => rfl, fun h => absurd (h 0) (by decide), fun _ _ _ _ _ => rfl⟩

/-- A dictator who abstains does not force a tie: the society can still prefer `0`. -/
example : ∃ F : SocialWelfareFunction (Fin 2) (Fin 2), F.IsDictator 0 ∧
    ∃ p, ¬ (p 0).Prefers 0 1 ∧ ¬ (p 0).Prefers 1 0 ∧ (F p).Prefers 0 1 := by
  classical
  let s : WeakOrder (Fin 2) := .ofUtility ![1, 0]
  let e : WeakOrder (Fin 2) := .ofUtility fun _ => (0 : ℕ)
  have he : ∀ x y, ¬ e.Prefers x y := fun x y => by simp [e, WeakOrder.ofUtility_prefers]
  have hs : s.Prefers 0 1 := by simp [s, WeakOrder.ofUtility_prefers]
  refine ⟨fun p => if p 0 = e then s else p 0, fun p x y h => ?_, fun _ => e, he _ _, he _ _, ?_⟩
  · have hne : p 0 ≠ e := fun h' => he x y (h' ▸ h)
    simpa [hne] using h
  · simpa using hs

/-- An alternative wins if it has at least one vote and the other one has none. Otherwise there is a
tie. Only the responsiveness fails, because a single vote does not always break a tie. -/
def unanimity (v : Fin 3 → SignType) : SignType :=
  if (∀ i, 0 ≤ v i) ∧ v ≠ 0 then 1 else if (∀ i, v i ≤ 0) ∧ v ≠ 0 then -1 else 0

example : Anonymous unanimity ∧ Neutral unanimity ∧ ¬ PositivelyResponsive unanimity := by
  refine ⟨?_, ?_, fun h => absurd (h ![1, -1, -1] 1 1 (by decide) (by decide)) (by decide)⟩
  · intro σ v
    have h0 : v ∘ σ = 0 ↔ v = 0 := by
      simp only [funext_iff, Function.comp_apply, Pi.zero_apply]
      exact (σ.surjective.forall (p := fun i => v i = 0)).symm
    have h1 := (σ.surjective.forall (p := fun i => 0 ≤ v i)).symm
    have h2 := (σ.surjective.forall (p := fun i => v i ≤ 0)).symm
    simp only [unanimity, Function.comp_apply, h1, h2, ne_eq, h0]
  · unfold Neutral; decide +kernel

/-- The second voter decides only if the first one abstains. -/
def hierarchy (v : Fin 2 → SignType) : SignType := if v 0 = 0 then v 1 else v 0

/-- For this rule only the anonymity fails. -/
example : ¬ Anonymous hierarchy ∧ Neutral hierarchy ∧ PositivelyResponsive hierarchy := by
  refine ⟨fun h => absurd (h (Equiv.swap 0 1) ![1, -1]) (by decide), ?_, ?_⟩
  · unfold Neutral; decide
  · unfold PositivelyResponsive; decide

end ChoiceFunctionsTest.Sanity
