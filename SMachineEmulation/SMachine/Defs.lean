/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.Rule
import Mathlib.Basic.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat

/-!
# S-machines, computations, languages and time

Following 2509.17841, Section 2.1:

* `SMachine`: a hardware with a finite set of positive rules `Θ⁺`, indexed by a type `R`; the
  software is `Θ = Θ⁺ ⊔ Θ⁻`, and a rule of `Θ` is a *signed* index `(θ, true)` for `θ`,
  `(θ, false)` for `θ⁻¹` (`SMachine.rl`), as letters of the free group `F(Θ⁺)` are in Mathlib.
* `SMachine.Comp W h W'`: there is a computation `W = W₀ → ⋯ → W_t = W'` with history `h`;
  reduced computations; the words `W_i` of a computation (`SMachine.run`).
* `RecSMachine`: start and end state letters and input sectors; start, end, input and accept
  configurations; acceptance; the language; the time `TM_S(W)` of an accepted configuration and the
  time function `TM_S(n)`; the space of a computation and the space function (2304.07603,
  Definition 9.2, which 2509.17841 does not define); `RecSMachine.Recognizes`.
* The preorders on growth functions: `GrowthLE` (2304.07603, Definition 9.1) and `GrowthLE₁`
  (2509.17841, Section 1.1, and `≼₁` of 2304.07603).

Differences between the papers and choices made are listed in `notes/DEFINITIONS.md`.
-/

namespace SMachineEmulation

universe u v w

variable {Q : Type u} {Y : Type v} {R : Type w}

/-- An *S-machine* (2509.17841, Section 2.1): a hardware `(Y, Q)` and a finite symmetric set of
S-rules `Θ = Θ⁺ ⊔ Θ⁻`. The positive rules are `rule θ` for `θ : R`; the negative ones are their
inverses. (`R` labels the positive rules; `SMachine.RulesDistinct` says that the labelled rules
form a set as in the paper.) -/
structure SMachine (Q : Type u) (Y : Type v) (R : Type w) extends Hardware Q Y where
  finite_R : Finite R
  /-- the positive rules `Θ⁺` -/
  rule : R → Rule toHardware

namespace SMachine

variable (S : SMachine Q Y R)

/-- The rules of `Θ = Θ⁺ ⊔ Θ⁻`, indexed by signed labels: `(θ, true)` is the positive rule `θ`,
`(θ, false)` its inverse. -/
def rl : R × Bool → Rule S.toHardware
  | (r, true) => S.rule r
  | (r, false) => (S.rule r)⁻¹

@[simp] theorem rl_true (r : R) : S.rl (r, true) = S.rule r := rfl

@[simp] theorem rl_false (r : R) : S.rl (r, false) = (S.rule r)⁻¹ := rfl

theorem rl_not (θ : R × Bool) : S.rl (θ.1, !θ.2) = (S.rl θ)⁻¹ := by
  obtain ⟨r, _ | _⟩ := θ <;> simp

/-- The labelled positive rules form a set as in the paper: no two labels give the same rule, and
no positive rule is the inverse of a positive rule (so `Θ⁺ ∩ Θ⁻ = ∅`). -/
def RulesDistinct : Prop :=
  Function.Injective S.rule ∧ ∀ r r', S.rule r ≠ (S.rule r')⁻¹

/-- `W · h`: the result of applying the rules of the history `h` one after the other (whether
or not they are applicable). -/
def run (W : Word Q Y) (h : List (R × Bool)) : Word Q Y :=
  h.foldl (fun V θ => (S.rl θ).apply V) W

@[simp] theorem run_nil (W : Word Q Y) : S.run W [] = W := rfl

@[simp] theorem run_cons (W : Word Q Y) (θ : R × Bool) (h : List (R × Bool)) :
    S.run W (θ :: h) = S.run ((S.rl θ).apply W) h := rfl

theorem run_append (W : Word Q Y) (h h' : List (R × Bool)) :
    S.run W (h ++ h') = S.run (S.run W h) h' := by
  simp [run, List.foldl_append]

/-- A *computation* of `S` (2509.17841, Section 2.1): `S.Comp W h W'` says that there is a
computation `C : W = W₀ → ⋯ → W_t = W'` with history `h = θ₁ ⋯ θ_t`, i.e. the `W_i` are admissible
words, `W_{i-1}` is θ_i-admissible and `W_{i-1} · θ_i ≡ W_i`. Its length is `h.length` and its
words are `S.run W (h.take i)`, `0 ≤ i ≤ t` (`Comp.run_take`). -/
inductive Comp : Word Q Y → List (R × Bool) → Word Q Y → Prop
  | nil {W : Word Q Y} (hW : S.Admissible W) : Comp W [] W
  | cons {θ : R × Bool} {W W' : Word Q Y} {h : List (R × Bool)} (hθ : (S.rl θ).Admits W)
      (hc : Comp ((S.rl θ).apply W) h W') : Comp W (θ :: h) W'

/-- A *reduced computation*: its history is a reduced word in `F(Θ⁺)`. -/
def ReducedComp (W : Word Q Y) (h : List (R × Bool)) (W' : Word Q Y) : Prop :=
  S.Comp W h W' ∧ FreeGroup.IsReduced h

end SMachine

/-- A *recognizing S-machine* (2509.17841, Section 2.1): an S-machine with a start and an end
state letter in every part, and input sectors. Sector `i` is the `Q_{i-1}Q_i`-sector; the input
sectors are sectors of the standard base, so `0` (the `Q_N Q_0`-sector of a cyclic machine) is not
one. -/
structure RecSMachine (Q : Type u) (Y : Type v) (R : Type w) extends SMachine Q Y R where
  /-- the start state letter of each part -/
  start : Fin (N + 1) → Q
  /-- the end state letter of each part -/
  stop : Fin (N + 1) → Q
  part_start : ∀ i, part (start i) = i
  part_stop : ∀ i, part (stop i) = i
  /-- the input sectors -/
  input : Set (Fin (N + 1))
  zero_notMem_input : (0 : Fin (N + 1)) ∉ input

namespace RecSMachine

variable (S : RecSMachine Q Y R)

/-- A *start configuration*: a configuration all of whose state letters are start letters. -/
def IsStartConfig (W : Word Q Y) : Prop :=
  S.IsConfig W ∧ ∀ j, (W.l j).1 = S.start (S.part (W.l j).1)

/-- An *end configuration*: a configuration all of whose state letters are end letters. -/
def IsEndConfig (W : Word Q Y) : Prop :=
  S.IsConfig W ∧ ∀ j, (W.l j).1 = S.stop (S.part (W.l j).1)

/-- An *input configuration*: a start configuration whose non-input sectors are empty. (In a
configuration the `j`-th tape word is in the sector of the letter after it.) -/
def IsInputConfig (W : Word Q Y) : Prop :=
  S.IsStartConfig W ∧ ∀ j : Fin W.s, S.part (W.l j.succ).1 ∉ S.input → W.w j = 1

/-- The *accept configuration*: the end configuration all of whose sectors are empty. -/
def accConfig : Word Q Y := S.config S.stop fun _ => 1

/-- `W` is *accepted*: there is a computation from `W` to the accept configuration. -/
def Accepts (W : Word Q Y) : Prop := ∃ h, S.Comp W h S.accConfig

/-- The *language* of `S`: the inputs of the accepted input configurations. -/
def language : Set (FreeGroup Y) :=
  {u | ∃ W, S.IsInputConfig W ∧ S.Accepts W ∧ W.eraseStates = u}

/-- `TM_S(W)`: the minimal length of a computation accepting `W` (`0` if `W` is not accepted). -/
noncomputable def time (W : Word Q Y) : ℕ :=
  sInf {t | ∃ h, S.Comp W h S.accConfig ∧ h.length = t}

variable [DecidableEq Y]

/-- The *time function* `TM_S(n) = max {TM_S(W) : W an accepted input configuration, |W|_a ≤ n}`
(the maximum of the empty set is `0`; the set is finite, `RecSMachine.time_le_TM`). -/
noncomputable def TM (n : ℕ) : ℕ :=
  sSup (S.time '' {W | S.IsInputConfig W ∧ S.Accepts W ∧ W.aLen ≤ n})

/-- The *space* of the computation from `W` with history `h` (2304.07603, Section 9): the maximal
length `|W_i|` of its words. -/
def space (W : Word Q Y) (h : List (R × Bool)) : ℕ :=
  (Finset.range (h.length + 1)).sup fun i => (S.run W (h.take i)).len

/-- `sp_S(W)`: the minimal space of a computation accepting `W`. -/
noncomputable def spaceOf (W : Word Q Y) : ℕ :=
  sInf {m | ∃ h, S.Comp W h S.accConfig ∧ S.space W h = m}

/-- The *space function* `SP_S(n)` (2304.07603, Definition 9.2). -/
noncomputable def SP (n : ℕ) : ℕ :=
  sSup (S.spaceOf '' {W | S.IsInputConfig W ∧ S.Accepts W ∧ W.aLen ≤ n})

/-- `TMSP_S ≤ (f, g)` (2304.07603, Definition 9.2): every accepted input configuration with
`|W|_a ≤ n` has an accepting computation of time at most `f n` and space at most `g n`. -/
def TMSPle (f g : ℕ → ℝ) : Prop :=
  ∀ n W, S.IsInputConfig W → S.Accepts W → W.aLen ≤ n →
    ∃ h, S.Comp W h S.accConfig ∧ (h.length : ℝ) ≤ f n ∧ (S.space W h : ℝ) ≤ g n

/-- `S` *recognizes* `L ⊆ F(X)` (2509.17841, Theorem 1.2(3) and Section 13), where the input
alphabet is identified with `X` through `e`: `e` is a bijection from `X` onto the letters of the
input sectors, and the language of `S` is the copy of `L`. -/
def Recognizes {X : Type*} (e : X → Y) (L : Set (FreeGroup X)) : Prop :=
  Function.Injective e ∧ Set.range e = {a | S.sec a ∈ S.input} ∧
    S.language = FreeGroup.map e '' L

end RecSMachine

/-- The preorder `f ≼ g` on growth functions of 2304.07603, Definition 9.1: `f n ≤ C g(C n) + C`
for some `C ∈ ℕ`. -/
def GrowthLE (f g : ℕ → ℝ) : Prop := ∃ C : ℕ, ∀ n : ℕ, f n ≤ C * g (C * n) + C

/-- The preorder `f ≼ g` of 2509.17841, Section 1.1 (`≼₁` of 2304.07603, Definition 9.1):
`f n ≤ C g(C n) + C n + C` for some `C ∈ ℕ`. This is the relation in "`TM_S ≼ f₁`" of
2509.17841, Theorem 1.2. -/
def GrowthLE₁ (f g : ℕ → ℝ) : Prop := ∃ C : ℕ, ∀ n : ℕ, f n ≤ C * g (C * n) + C * n + C

end SMachineEmulation
