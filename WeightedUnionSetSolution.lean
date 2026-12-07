/-
Copyright (c) 2026 Vlad George Iftode. All rights reserved.
Released under the CC BY-NC 4.0 license as described in the file LICENSE.
Authors: SLIME, directed by Vlad George Iftode
-/
module

public import Mathlib
public import MathlibExt.Combinatorics.WeightedUnionSetConjecture

/-!
# The weighted union-set conjecture is false

The definitions of `WeightedUnionSetChallenge.lean`, repeated word for word, and the proof of
`WeightedUnionSet.weighted_union_set_false`. The proof is
`MathlibExt.Combinatorics.WeightedUnionSet.weightedUnionSetConjecture_refuted`
(`MathlibExt/Combinatorics/WeightedUnionSetConjecture.lean`, which states the same definitions in
its own namespace); the statements agree by unfolding the three definitions.
-/

@[expose] public section

open Finset

namespace WeightedUnionSet

/-- A weight on subsets of `V` is admissible if it is nonnegative, vanishes on `∅`, satisfies
`w (A ∪ B) ≥ min (w A) (w B)`, and is not identically zero. -/
def Admissible {V : Type*} [DecidableEq V] (w : Finset V → ℝ) : Prop :=
  (∀ A, 0 ≤ w A) ∧ w ∅ = 0 ∧ (∀ A B, min (w A) (w B) ≤ w (A ∪ B)) ∧ ∃ A, w A ≠ 0

/-- The fraction `p_x(w)` of the total weight of `w` that lies on sets containing `x`. -/
noncomputable def freq {V : Type} [Fintype V] [DecidableEq V] (w : Finset V → ℝ) (x : V) : ℝ :=
  (∑ A ∈ univ.filter (fun A : Finset V => x ∈ A), w A) / ∑ A, w A

/-- The **weighted union-set conjecture** (Gowers, Polymath11): there is an absolute constant
`c > 0` such that for every finite set `V` and every admissible weight `w` on the subsets of `V`,
some element `x` carries at least a `c` fraction of the total weight. -/
def WeightedUnionSetConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (w : Finset V → ℝ),
    Admissible w → ∃ x : V, c ≤ freq w x

/-- The weighted union-set conjecture is false: no absolute constant `c > 0` works
(Wang, arXiv:2609.25101). -/
theorem weighted_union_set_false : ¬ WeightedUnionSetConjecture :=
  MathlibExt.Combinatorics.WeightedUnionSet.weightedUnionSetConjecture_refuted

end WeightedUnionSet
