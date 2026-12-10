# Quasilinear Emulation of Turing Machines by S-machines, in Lean

An unofficial Lean 4 formalization of

> Bogdan Chornomaz and Francis Wagner, *Quasilinear Emulation of Turing Machines by S-machines*, [arXiv:2304.07603](https://arxiv.org/abs/2304.07603), published in the Journal of Combinatorial Algebra.

It is not affiliated with or endorsed by the authors. Main result of the paper: Theorem 1.1: for every ε > 0, a non-deterministic Turing machine with time complexity T(n) is emulated by an S-machine with time at most T(n)^(1+ε) and space at most T(n).

## Status

Started 9 December 2026. Nothing is formalized yet. As of that date we found no formalization of this paper,
in Lean or any other proof assistant (GitHub code and repository search, web search, the Hexagon preprint server).

## Plan

1. S-machines as in the paper (hardware: sectors, state letters, tape letters; rules with parts and locks; computations,
   language, time and space), and the basic lemmas used throughout (the paper's Sections 2–3). This layer is meant to be
   shared: `burnside-dehn-lean` and `dehn-embedding-lean` import it.
2. S-graphs and the construction (the paper's later sections).
3. Theorem 1.1, stated for the multi-tape non-deterministic Turing machines of a Lean library (to be chosen: the
   machines of Mathlib or of cslib), with time and space in the paper's sense.

Used by: `dehn-embedding-lean` (hypothesis (3) of Theorem 1.2 there, via Section 14 of that paper).

Only results proved in the paper (or in the published work it cites) are formalized here. Statements are meant to say at
least what the paper proves; any narrowing is listed here.

## Build

Lean 4.37.0-rc1 and Mathlib commit `31ce06e` (see `lean-toolchain` and `lakefile.toml`): `lake build`.

## Licence

Apache License 2.0, see `LICENSE`.
