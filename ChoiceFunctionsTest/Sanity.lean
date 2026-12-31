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

/-! ### Arrow's theorem -/

/-- For three alternatives the theorem says something: a dictatorship satisfies its hypotheses. -/
example : ∃ F : SocialWelfareFunction (Fin 2) (Fin 3), F.Pareto ∧ F.IIA ∧ F.IsDictator 0 :=
  ⟨fun p => p 0, fun _ _ _ h => h 0, fun _ _ _ _ h => (h 0).1, fun _ _ _ h => h⟩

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

example : majorityOfThree.Pareto ∧ majorityOfThree.IIA ∧ ∀ i, ¬ majorityOfThree.IsDictator i := by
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
