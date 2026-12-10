/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.Hardware
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# S-machines in the sense of CW23, Definition 3.1

Chornomaz–Wagner, *Quasilinear emulation of Turing machines by S-machines* (arXiv:2304.07603,
cited as CW23), Definition 3.1, defines S-machines as rewriting systems on the words
`q₁ w₁ q₂ ⋯ w_N q_{N+1}` (one state letter in each part, a reduced tape word in each sector). Its
rules are lists of subword replacements `[U₁ → V₁, …, U_M → V_M]`. This differs from the
S-machines of arXiv:2509.17841 formalized in `SMachineEmulation/SMachine/` (rules there have one
letter in every part and a domain; here a rule may leave parts unmentioned and may test the exact
content of a tape); see `notes/CW23.md`.

## Conventions

* Indices are `0`-based. The parts are `Q j`, `j : Fin (N + 1)` (the paper's `Q_{j+1}`), and tape
  `i : Fin N` (the paper's `Y_{i+1}`) lies between the parts `i.castSucc` and `i.succ`. The paper's
  empty alphabets `Y₀`, `Y_{N+1}` have no counterpart: there are no tape words there.
* The parts `Q j` are separate types, so they are pairwise disjoint and disjoint from the tape
  letters, as the paper asks. The tape alphabets `Y i` are subsets of one type `α` of letters and
  may overlap.
* An admissible word is stored by its state letters and its tape words (`AWord`).
* An S-rule `[U₁ → V₁, …, U_M → V_M]` is stored by what it does at each position (`SRule`): for
  each part, whether a subword `U_t` mentions it and with which letters (`st`); for each tape,
  whether it lies inside a subword `U_t` and with which words (`TapeAct.inner`), or else which
  words the subrules ending just before it and starting just after it put at its two ends
  (`TapeAct.bound`). Under condition (S2) of Definition 3.1 this data determines the list of
  subrules and is determined by it; see `SRule`.
-/

namespace SMachineEmulation.CW

open FreeGroup

universe u v

/-- A *hardware* `H = (Y, Q)` (CW23, Definition 3.1): tape alphabets `Y i ⊆ α` for the `N` tapes
(not necessarily disjoint) and finite sets of state letters `Q j` for the `N + 1` parts (pairwise
disjoint, as separate types). Tape `i` lies between the parts `i.castSucc` and `i.succ`. -/
structure Hardware (α : Type u) : Type (max u (v + 1)) where
  /-- the number of tapes; there are `N + 1` parts -/
  N : ℕ
  /-- the tape alphabets -/
  Y : Fin N → Set α
  /-- the state letters of each part -/
  Q : Fin (N + 1) → Type v
  finite_Y : ∀ i, (Y i).Finite
  finite_Q : ∀ j, Finite (Q j)

variable {α : Type u}

/-- An *admissible word* `q₁ w₁ q₂ ⋯ w_N q_{N+1}` over `H` (CW23, Definition 3.1): a state letter in
each part and a reduced word over `Y i` on each tape. Its *state* is `q`. -/
@[ext]
structure AWord (H : Hardware.{u, v} α) where
  /-- the state letters -/
  q : ∀ j, H.Q j
  /-- the tape words -/
  w : Fin H.N → FreeGroup α
  mem : ∀ i, w i ∈ wordsOver (H.Y i)

namespace AWord

variable {H : Hardware.{u, v} α}

/-- `|W|`, the length of the admissible word `W` as a word: its `N + 1` state letters and its tape
letters. -/
def len [DecidableEq α] (W : AWord H) : ℕ := (H.N + 1) + ∑ i, (W.w i).norm

end AWord

/-- What an S-rule does on one tape:
* `inner u v`: the tape lies inside a subword `U_t` of the rule, which reads the tape word `u` and
  writes `v`;
* `bound l r`: the tape does not lie inside a subword; the subrule whose subword ends at the part
  on its left puts `l` at its left end, and the subrule whose subword starts at the part on its
  right puts `r` at its right end (`1` if there is no such subrule). -/
inductive TapeAct (α : Type u)
  | inner (u v : FreeGroup α)
  | bound (l r : FreeGroup α)
  deriving DecidableEq

namespace TapeAct

/-- all words of the tape action are words over `S` -/
def Mem : TapeAct α → Set α → Prop
  | inner u v, S => u ∈ wordsOver S ∧ v ∈ wordsOver S
  | bound l r, S => l ∈ wordsOver S ∧ r ∈ wordsOver S

/-- the new tape word -/
def apply : TapeAct α → FreeGroup α → FreeGroup α
  | inner _ v, _ => v
  | bound l r, w => l * w * r

/-- the tape action of the inverse rule -/
def inv : TapeAct α → TapeAct α
  | inner u v => inner v u
  | bound l r => bound l⁻¹ r⁻¹

@[simp] theorem inv_inv (a : TapeAct α) : a.inv.inv = a := by
  cases a <;> simp [inv]

theorem Mem.inv {a : TapeAct α} {S : Set α} (h : a.Mem S) : a.inv.Mem S := by
  cases a with
  | inner u v => exact ⟨h.2, h.1⟩
  | bound l r => exact ⟨inv_mem h.1, inv_mem h.2⟩

theorem Mem.apply {a : TapeAct α} {S : Set α} (h : a.Mem S) {w : FreeGroup α}
    (hw : w ∈ wordsOver S) : a.apply w ∈ wordsOver S := by
  cases a with
  | inner u v => exact h.2
  | bound l r => exact mul_mem (mul_mem h.1 hw) h.2

theorem inv_eq_inner {a : TapeAct α} {u v : FreeGroup α} : a.inv = inner u v ↔ a = inner v u := by
  cases a <;> simp [inv, and_comm]

theorem inv_eq_bound {a : TapeAct α} {l r : FreeGroup α} :
    a.inv = bound l r ↔ a = bound l⁻¹ r⁻¹ := by
  cases a with
  | inner => simp [inv]
  | bound l' r' =>
    simp only [inv, bound.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · rintro ⟨rfl, rfl⟩; simp

end TapeAct

/-- An *S-rule* `τ = [U₁ → V₁, …, U_M → V_M]` over `H` (CW23, Definition 3.1), stored by positions:
* `st j = some (q, p)` if part `j` is mentioned by a subrule, which reads `q` and writes `p` there;
  `st j = none` if no `U_t` contains a letter of part `j`;
* `tape i` is `inner u v` if tape `i` lies inside a subword `U_t` (both neighbouring parts belong to
  the same subrule), with `U_t` reading `u` and `V_t` writing `v` there; otherwise it is `bound l r`,
  where `l` is the word `y_t` of the subrule ending at part `i` (written `V_t = x_t U_t' y_t`) and
  `r` the word `x_{t'}` of the subrule starting at part `i + 1`.

A list of subrules satisfying (S1)–(S3) gives such data, and conversely the subwords `U_t` are
recovered as the maximal runs of mentioned parts joined by `inner` tapes; the side conditions below
say exactly that an `inner` tape joins two mentioned parts and that `l` (`r`) can only be nontrivial
next to a mentioned part. -/
@[ext]
structure SRule (H : Hardware.{u, v} α) where
  /-- the letters read and written in each part, if the part is mentioned -/
  st : ∀ j, Option (H.Q j × H.Q j)
  /-- what the rule does on each tape -/
  tape : Fin H.N → TapeAct α
  mem : ∀ i, (tape i).Mem (H.Y i)
  inner_left : ∀ i u v, tape i = .inner u v → (st i.castSucc).isSome
  inner_right : ∀ i u v, tape i = .inner u v → (st i.succ).isSome
  bound_left : ∀ i l r, tape i = .bound l r → l ≠ 1 → (st i.castSucc).isSome
  bound_right : ∀ i l r, tape i = .bound l r → r ≠ 1 → (st i.succ).isSome

namespace SRule

variable {H : Hardware.{u, v} α}

/-- `τ` is *applicable* to `W` (CW23, Definition 3.1): every `U_t` is a subword of `W`, i.e. the
mentioned parts carry the letters read by `τ` and the tapes inside the subwords carry the words
read by `τ`. -/
def Applicable (τ : SRule H) (W : AWord H) : Prop :=
  (∀ j q p, τ.st j = some (q, p) → W.q j = q) ∧ ∀ i u v, τ.tape i = .inner u v → W.w i = u

/-- `W · τ` (CW23, Definition 3.1): every `U_t` replaced by `V_t`, then freely reduced. A mentioned
part gets the letter written by `τ`; a tape inside a subword gets the word written by `τ`; any other
tape word `w` becomes `l w r`. (Defined for every `W`; it is the paper's `W · τ` when `τ` is
applicable.) -/
def apply (τ : SRule H) (W : AWord H) : AWord H where
  q j := (τ.st j).elim (W.q j) Prod.snd
  w i := (τ.tape i).apply (W.w i)
  mem i := (τ.mem i).apply (W.mem i)

@[simp] theorem apply_q (τ : SRule H) (W : AWord H) (j) :
    (τ.apply W).q j = (τ.st j).elim (W.q j) Prod.snd := rfl

@[simp] theorem apply_w (τ : SRule H) (W : AWord H) (i) :
    (τ.apply W).w i = (τ.tape i).apply (W.w i) := rfl

/-- The *inverse* rule `τ⁻¹ = [U₁' → x₁⁻¹ U₁ y₁⁻¹, …]` (CW23, Definition 3.1): read and written
letters and words swapped, and the words put at the ends of the other tapes inverted. -/
def inv (τ : SRule H) : SRule H where
  st j := (τ.st j).map Prod.swap
  tape i := (τ.tape i).inv
  mem i := (τ.mem i).inv
  inner_left i u v h := by
    rw [TapeAct.inv_eq_inner] at h
    simpa using τ.inner_left i v u h
  inner_right i u v h := by
    rw [TapeAct.inv_eq_inner] at h
    simpa using τ.inner_right i v u h
  bound_left i l r h hl := by
    rw [TapeAct.inv_eq_bound] at h
    simpa using τ.bound_left i _ _ h (by simpa using hl)
  bound_right i l r h hr := by
    rw [TapeAct.inv_eq_bound] at h
    simpa using τ.bound_right i _ _ h (by simpa using hr)

@[simp] theorem inv_st (τ : SRule H) (j) : τ.inv.st j = (τ.st j).map Prod.swap := rfl

@[simp] theorem inv_tape (τ : SRule H) (i) : τ.inv.tape i = (τ.tape i).inv := rfl

/-- Inversion is an involution on S-rules (CW23, Definition 3.1). -/
@[simp] theorem inv_inv (τ : SRule H) : τ.inv.inv = τ := by
  ext1
  · funext j
    simp only [inv_st, Option.map_map]
    cases τ.st j <;> simp
  · funext i
    simp

/-- If `τ` is applicable to `W`, then `τ⁻¹` is applicable to `W · τ` and `(W · τ) · τ⁻¹ = W`
(CW23, Definition 3.1). -/
theorem Applicable.inv {τ : SRule H} {W : AWord H} (h : τ.Applicable W) :
    τ.inv.Applicable (τ.apply W) ∧ τ.inv.apply (τ.apply W) = W := by
  refine ⟨⟨fun j q p hj => ?_, fun i u v hi => ?_⟩, ?_⟩
  · simp only [inv_st, Option.map_eq_some_iff, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq] at hj
    obtain ⟨a, b, hab, rfl, rfl⟩ := hj
    simp [hab]
  · simp only [inv_tape, TapeAct.inv_eq_inner] at hi
    simp [hi, TapeAct.apply]
  · ext1
    · funext j
      simp only [apply_q, inv_st]
      rcases hj : τ.st j with _ | ⟨q, p⟩
      · simp
      · simp [h.1 j q p hj]
    · funext i
      simp only [apply_w, inv_tape]
      rcases hi : τ.tape i with ⟨u, v⟩ | ⟨l, r⟩
      · simp [TapeAct.inv, TapeAct.apply, h.2 i u v hi]
      · simp [TapeAct.inv, TapeAct.apply, mul_assoc]

/-- `τ` is applicable to `W` iff `τ⁻¹` is applicable to `W · τ`, in the form: if `τ⁻¹` is applicable
to `W'`, then `τ` is applicable to `W' · τ⁻¹` and `(W' · τ⁻¹) · τ = W'`. -/
theorem Applicable.of_inv {τ : SRule H} {W' : AWord H} (h : τ.inv.Applicable W') :
    τ.Applicable (τ.inv.apply W') ∧ τ.apply (τ.inv.apply W') = W' := by
  simpa using h.inv

end SRule

/-- An *S-machine* over `H` (CW23, Definition 3.1): a finite symmetric set of S-rules. -/
structure SMachine (H : Hardware.{u, v} α) where
  /-- the S-rules -/
  rules : Set (SRule H)
  finite_rules : rules.Finite
  inv_mem : ∀ τ ∈ rules, τ.inv ∈ rules

namespace SMachine

variable {H : Hardware.{u, v} α} (S : SMachine H)

/-- A *computation* `(w₀, τ₁, w₁, …, τ_n, w_n)` of `S` (CW23, Definition 3.1): `τ_i ∈ S` is applicable
to `w_{i-1}` and `w_i = w_{i-1} · τ_i`. Its *history* is `τ`, its *length* (time) is `n`. -/
structure Computation (n : ℕ) where
  /-- the words `w₀, …, w_n` -/
  w : Fin (n + 1) → AWord H
  /-- the history `τ₁, …, τ_n` -/
  τ : Fin n → SRule H
  mem : ∀ i, τ i ∈ S.rules
  app : ∀ i, (τ i).Applicable (w i.castSucc)
  step : ∀ i, w i.succ = (τ i).apply (w i.castSucc)

namespace Computation

variable {S} {n : ℕ}

/-- the starting word -/
def first (ε : S.Computation n) : AWord H := ε.w 0

/-- the finishing word -/
def last (ε : S.Computation n) : AWord H := ε.w (Fin.last n)

/-- The words of a computation are determined by its starting word and its history. -/
theorem w_eq_of {ε ε' : S.Computation n} (h0 : ε.w 0 = ε'.w 0) (hτ : ε.τ = ε'.τ) :
    ε.w = ε'.w := by
  funext i
  induction i using Fin.induction with
  | zero => exact h0
  | succ i ih => rw [ε.step, ε'.step, hτ, ih]

/-- For a starting word `w₀` and a sequence of S-rules there is at most one computation supported
by it and starting with `w₀` (CW23, Definition 3.1). -/
theorem ext_of {ε ε' : S.Computation n} (h0 : ε.w 0 = ε'.w 0) (hτ : ε.τ = ε'.τ) : ε = ε' := by
  have hw := w_eq_of h0 hτ
  cases ε; cases ε'
  simp only at hw hτ
  subst hw hτ
  rfl

/-- `tm(ε)`, the time of `ε`: its length (CW23, Definition 9.2). -/
def tm (_ε : S.Computation n) : ℕ := n

variable [DecidableEq α]

/-- `sp(ε)`, the space of `ε`: the maximal length `|w_i|` of its words (CW23, Definition 9.2). -/
def sp (ε : S.Computation n) : ℕ := Finset.univ.sup fun i => (ε.w i).len

/-- `ar(ε)`, the area of `ε`: the sum of the lengths `|w_i|` of its words (CW23, Definition 9.2). -/
def ar (ε : S.Computation n) : ℕ := ∑ i, (ε.w i).len

theorem len_le_sp (ε : S.Computation n) (i : Fin (n + 1)) : (ε.w i).len ≤ ε.sp :=
  Finset.le_sup (f := fun i => (ε.w i).len) (Finset.mem_univ i)

/-- The area of a computation is at most `(tm + 1) · sp`. -/
theorem ar_le (ε : S.Computation n) : ε.ar ≤ (ε.tm + 1) * ε.sp := by
  calc ε.ar = ∑ i, (ε.w i).len := rfl
    _ ≤ ∑ _i : Fin (n + 1), ε.sp := Finset.sum_le_sum fun i _ => ε.len_le_sp i
    _ = (ε.tm + 1) * ε.sp := by simp [tm]

end Computation

end SMachine

end SMachineEmulation.CW
