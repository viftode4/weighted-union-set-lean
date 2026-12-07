# The weighted union-set conjecture is false, in Lean 4

Maintainer: **Vlad George Iftode** (<https://github.com/viftode4>). The proof was written by SLIME,
directed by the maintainer, and checked by Lean. Licence: CC BY-NC 4.0 (see `LICENSE` and `NOTICE.md`).

**Theorem ([Wang, arXiv:2609.25101](https://arxiv.org/abs/2609.25101)).** A weight
`w : Finset V → ℝ` on the subsets of a finite set `V` is *admissible* if `w ≥ 0`, `w ∅ = 0`,
`min (w A) (w B) ≤ w (A ∪ B)` for all `A B`, and `w ≠ 0`. There is no absolute constant `c > 0`
such that every admissible `w` has an element `x` with `(∑ A ∋ x, w A) / (∑ A, w A) ≥ c`. (Gowers
asked in the Polymath11 discussion whether such a `c` exists. For indicator weights this is
Frankl's union-closed sets conjecture with a constant fraction in place of `1/2`, which stays open;
the theorem does not touch it.)

The audited statement is [`WeightedUnionSetChallenge.lean`](WeightedUnionSetChallenge.lean)
(`WeightedUnionSet.weighted_union_set_false`, importing only Mathlib).
[`WeightedUnionSetSolution.lean`](WeightedUnionSetSolution.lean) proves it from
`MathlibExt/Combinatorics/WeightedUnionSetConjecture.lean`, a module of about 1250 lines.

## How the proof goes

1. A chain `F₁ ⊆ ⋯ ⊆ F_k` of union-closed families not containing `∅` gives the admissible weight
   `w A = ∑ {j | A ∈ F_j} 1 / |F_j|` (`mixW`) of total mass `k`.
2. If every element `x` has a label `b x` such that `x` lies in no member of `F_j` for `j < b x` and
   in at most a `1 / r` fraction of the members of `F_j` for `j > b x`, then every element carries
   mass at most `1 + k / r`; with `k = r > 2 / ε` the fraction is below `ε`.
3. Such chains are built by induction on `k` (`stage_exists`): the step clones the old families and
   adds a new largest family (`extend_exists`) in which the cloned points have frequency at most
   `1 / r`. The new family lives on `r` blocks, each with `(n + 1) t` auxiliary points and `t`
   clones of every old point; counting its members through a cloned point is exact arithmetic
   (`ext_arith`).

`#print axioms WeightedUnionSet.weighted_union_set_false` lists `propext`, `Classical.choice` and
`Quot.sound` only. Lean v4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Related work

A separate Lean 4 formalization of the same preprint exists in [google-deepmind/formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2609.25101) (imported 2026-12-05). This repository's proof was written independently and copies nothing from it.
