# Quasilinear Emulation of Turing Machines by S-machines, in Lean

An unofficial Lean 4 formalization of

> Bogdan Chornomaz and Francis Wagner, *Quasilinear Emulation of Turing Machines by S-machines*, [arXiv:2304.07603](https://arxiv.org/abs/2304.07603), published in the Journal of Combinatorial Algebra.

It is not affiliated with or endorsed by the authors. Main result of the paper: Theorem 1.1: for every ε > 0, a non-deterministic Turing machine with time complexity T(n) is emulated by an S-machine with time at most T(n)^(1+ε) and space at most T(n).

## Status

Started 9 December 2026. As of that date we found no formalization of this paper,
in Lean or any other proof assistant (GitHub code and repository search, web search, the Hexagon preprint server).

Done (`SMachineEmulation/SMachine/`): S-machines as in Section 2 of arXiv:2509.17841 (hardware, admissible words,
rules with domains and locked sectors, computations, reduced computations, recognizing machines, language, time and
space, "S recognizes L", the growth preorders), the groups M(S), M_Ω(S), G(S), G_Ω(S) as presented groups, and the
general lemmas of Section 2 of arXiv:2509.17841: inverse and reduced computations; locked sectors (Lemma 2.2);
Lemma 2.1 (every recognizing machine is equivalent to one whose rules multiply each sector by at most one letter on
each side, with the same language and the time function multiplied by a constant); Lemma 2.3 (a)–(d) for rules acting
on the left and on the right; Lemmas 2.4 and 2.5; admissible words are reduced as written; cyclic permutations of
faulty bases, for admissible words and for reduced computations. Also: bases of non-cyclic machines, finiteness for the
time function, and Lemma 8.2 of arXiv:2509.17841 (accepted configurations are trivial in G(S)).
Section 2.3 of arXiv:2509.17841 (`Primitive*.lean`): the primitive machines LR(Y), RL(Y), LR_k(Y), RL_k(Y) as
S-machines, Lemmas 2.6 and 2.8 with their analogues for the other machines and the existence remarks after them, and
Lemma 2.7 for all four machines and both bases. The second claim of Lemma 2.7 (the state letters keep their index) is
false as printed; Lean proves the corrected statement and a counterexample (`notes/DEFINITIONS.md`, item 27).
`notes/DEFINITIONS.md` lists every definition with its source, the differences between the three papers' conventions,
and the hypotheses read or added. Not yet: the groups of the normalized machine of Lemma 2.1, and the theorem of this
paper itself.

Second track, the paper itself (started 10 December 2026; `notes/CW23.md`): the multi-tape non-deterministic Turing
machines of Section 13.1 with time and space (`SMachineEmulation/TM/`); the S-machines of Definition 3.1 and the
recognizing machines and complexity of Definitions 9.1–9.2 (`SGraph/SMachine.lean`, `SGraph/Complexity.lean`); the
statement of Theorem 1.1 as a definition `Theorem_1_1 : Prop`, with no proof, and the variant `Theorem_1_1_lin` that
the proof in Section 15 gives (`TM/Theorem11.lean`); Section 3 (S-graphs, fragments, Theorem 3.4), Section 4
(relations, Lemma 4.1) and Section 5 (operations, objects, Proposition 5.3, the copy operation with Lemmas 5.5 and
5.6, counters, `Counter0` with Lemma 5.9), Section 6 (S*-graphs, operations and objects of higher degree, Example
6.6) and Section 7 up to Lemma 7.22 (computations of S*-graphs, values, `IO`, immutable tapes, by recursion on the
degree) with proofs (`SGraph/`, `Relation/`). Section 8 (expansions, Lemmas 8.3, 8.5, 8.9, and Theorem 8.10 with
generic reductions and the induction over the degree) is done; Theorem 8.10 (b), (e), (g) need exact alphabets on
renamed external tapes, with a counterexample (`notes/CW23.md`), and Example 8.8 is built over nine tapes. Section 9
has Definitions 9.1–9.3 and Lemma 9.4. Four other claims are false as printed and are proved in
corrected form with counterexamples: the uniqueness in Theorem 3.4(a)(ii), Theorem 3.4(b)(i) and (c) (they hold for
S-graphs whose guarded indices have trivial right transformation, which includes every `G(S)`), and the formula for the
rst-closure in Section 4. The S-machines of this paper and of arXiv:2509.17841 are different models; no conversion
between them is formalized.

## Plan

1. S-machines as in the paper (hardware: sectors, state letters, tape letters; rules with parts and locks; computations,
   language, time and space), and the basic lemmas used throughout (the paper's Sections 2–3). This layer is meant to be
   shared: `burnside-dehn-lean` and `dehn-embedding-lean` import it.
2. S-graphs and the construction (the paper's later sections).
3. Theorem 1.1, stated for the multi-tape non-deterministic Turing machines of Section 13.1, with time and space in
   the paper's sense. Neither Mathlib's nor cslib's machines are this model, so they are defined here (done as a
   statement; the proof is not formalized).

Used by: `dehn-embedding-lean` (hypothesis (3) of Theorem 1.2 there, via Section 14 of that paper).

Only results proved in the paper (or in the published work it cites) are formalized here. Statements are meant to say at
least what the paper proves; any narrowing is listed here.

## Build

Lean 4.37.0-rc1 and Mathlib commit `31ce06e` (see `lean-toolchain` and `lakefile.toml`): `lake build`.

## Licence

Apache License 2.0, see `LICENSE`.
