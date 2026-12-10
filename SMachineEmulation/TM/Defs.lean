/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Multi-tape non-deterministic Turing machines (CW23, Definition 13.1)

The Turing machines of Chornomaz–Wagner, *Quasilinear emulation of Turing machines by S-machines*
(arXiv:2304.07603, cited as CW23), Section 13.1, following Sapir–Birget–Rips: a machine has `k`
tapes, each with its own head and its own set of head states. A configuration of tape `i` is a word
`u q v` (`u`, `v` words over `Y_i`, `q ∈ Q_i`), written between the end markers `α` and `ω`; the head
sits between the last letter of `u` and the first letter of `v`. A transition
`[a₁ q₁ b₁ → a₁' q₁' b₁', …, a_k q_k b_k → a_k' q_k' b_k']` reads, on each tape, the state `q_i`, the
letter `a_i` left of the head (or nothing, or the marker `α`, which means that `u_i` is empty) and the
letter `b_i` right of the head (or nothing, or `ω`), and replaces them. Tapes are words, so a
transition may insert or erase cells.

Mathlib's `Turing.TM0`–`TM2` are deterministic machines with fixed tapes or stacks, and the machines
of cslib have a single global state; neither is this model, so it is defined here.

## Choices

* Tapes are `Fin k` with `0 < k`; tape `0` is the paper's tape `1`, which holds the input. The input
  alphabet `A` is a type with an injection `inA : A → Y 0` (the paper's `A ⊆ Y₁`).
* The paper does not spell out how `a_i'`, `b_i'` replace `a_i`, `b_i`; for the result to be a
  configuration again the end markers can be neither erased nor created, so a transition must have
  `a_i = α ↔ a_i' = α` and `b_i = ω ↔ b_i' = ω` (fields `alpha_iff`, `omega_iff`). See
  `notes/CW23.md`.
* Applying a transition is a relation (`Transition.Step`); it is deterministic (`Step.unique`).
-/

namespace SMachineEmulation

universe u

/-- The left part `a` of a transition on one tape: nothing, a tape letter, or the marker `α`. -/
inductive LSym (Γ : Type u)
  | empty
  | letter (a : Γ)
  | alpha
  deriving DecidableEq

/-- The right part `b` of a transition on one tape: nothing, a tape letter, or the marker `ω`. -/
inductive RSym (Γ : Type u)
  | empty
  | letter (b : Γ)
  | omega
  deriving DecidableEq

variable {Γ : Type u}

namespace LSym

/-- the tape letters written by `a` (the markers are not tape letters) -/
def toList : LSym Γ → List Γ
  | letter a => [a]
  | _ => []

/-- `a.Fits u p`: the tape word `u` left of the head is `p` followed by `a` (for `a = α`: `u` is
empty), so `a` can be read there and `p` is what is left after removing it. -/
def Fits (a : LSym Γ) (u p : List Γ) : Prop := u = p ++ a.toList ∧ (a = alpha → p = [])

theorem Fits.unique {a : LSym Γ} {u p p' : List Γ} (h : a.Fits u p) (h' : a.Fits u p') : p = p' :=
  List.append_cancel_right (h.1.symm.trans h'.1)

end LSym

namespace RSym

/-- the tape letters written by `b` -/
def toList : RSym Γ → List Γ
  | letter b => [b]
  | _ => []

/-- `b.Fits v s`: the tape word `v` right of the head is `b` followed by `s` (for `b = ω`: `v` is
empty). -/
def Fits (b : RSym Γ) (v s : List Γ) : Prop := v = b.toList ++ s ∧ (b = omega → s = [])

theorem Fits.unique {b : RSym Γ} {v s s' : List Γ} (h : b.Fits v s) (h' : b.Fits v s') : s = s' :=
  List.append_cancel_left (h.1.symm.trans h'.1)

end RSym

/-- A *transition* (command) `θ = [a₁ q₁ b₁ → a₁' q₁' b₁', …, a_k q_k b_k → a_k' q_k' b_k']` (CW23,
Definition 13.1), on tapes indexed by `ι`, with tape alphabets `Y i` and head states `Q i`. The end
markers are kept: `a_i = α ↔ a_i' = α` and `b_i = ω ↔ b_i' = ω`. -/
@[ext]
structure Transition {ι : Type*} (Y Q : ι → Type u) where
  a : ∀ i, LSym (Y i)
  q : ∀ i, Q i
  b : ∀ i, RSym (Y i)
  a' : ∀ i, LSym (Y i)
  q' : ∀ i, Q i
  b' : ∀ i, RSym (Y i)
  alpha_iff : ∀ i, a i = .alpha ↔ a' i = .alpha
  omega_iff : ∀ i, b i = .omega ↔ b' i = .omega

/-- A *multi-tape Turing machine* `M = ⟨A, Y, Q, Θ, s₁, s₀⟩` with `k` tapes and `k` heads (CW23,
Definition 13.1): the input alphabet `A ⊆ Y₁` (here an injection into the alphabet of tape `0`), the
tape alphabets `Y i`, the head states `Q i`, the transitions `Θ`, the start states `s₁ = start` and
the accept states `s₀ = accept`. It is non-deterministic: several transitions may apply to a
configuration. -/
structure TuringMachine : Type (u + 1) where
  /-- the number of tapes (and heads) -/
  k : ℕ
  k_pos : 0 < k
  /-- the input alphabet -/
  A : Type u
  /-- the tape alphabets -/
  Y : Fin k → Type u
  /-- the states of the heads -/
  Q : Fin k → Type u
  /-- `A ⊆ Y₁` -/
  inA : A → Y ⟨0, k_pos⟩
  inA_injective : Function.Injective inA
  finite_A : Finite A
  finite_Y : ∀ i, Finite (Y i)
  finite_Q : ∀ i, Finite (Q i)
  /-- the transitions -/
  Θ : Set (Transition Y Q)
  finite_Θ : Θ.Finite
  /-- the start states `s₁` -/
  start : ∀ i, Q i
  /-- the accept states `s₀` -/
  accept : ∀ i, Q i

namespace TuringMachine

variable (M : TuringMachine.{u})

/-- the input tape (the paper's tape `1`) -/
abbrev inTape : Fin M.k := ⟨0, M.k_pos⟩

/-- A *configuration* `C = α U₁ ω α U₂ ω ⋯ α U_k ω` with `U_i = u_i q_i v_i` (CW23, Definition 13.1). -/
@[ext]
structure Config where
  /-- the word left of the head of each tape -/
  u : ∀ i, List (M.Y i)
  /-- the state of each head -/
  q : ∀ i, M.Q i
  /-- the word right of the head of each tape -/
  v : ∀ i, List (M.Y i)

variable {M}

/-- The *size* `|C| = Σ_i (|u_i| + |v_i|)` of a configuration (CW23, Definition 13.1). -/
def Config.size (C : M.Config) : ℕ := ∑ i, ((C.u i).length + (C.v i).length)

end TuringMachine

namespace Transition

variable {ι : Type*} {Y Q : ι → Type u}

/-- The *inverse transition* `θ⁻¹ = [a₁' q₁' b₁' → a₁ q₁ b₁, …]` (CW23, Definition 13.1). -/
def inv (θ : Transition Y Q) : Transition Y Q where
  a := θ.a'
  q := θ.q'
  b := θ.b'
  a' := θ.a
  q' := θ.q
  b' := θ.b
  alpha_iff i := (θ.alpha_iff i).symm
  omega_iff i := (θ.omega_iff i).symm

@[simp] theorem inv_inv (θ : Transition Y Q) : θ.inv.inv = θ := rfl

end Transition

namespace TuringMachine

variable {M : TuringMachine.{u}}

/-- A configuration `C` is *θ-applicable* (CW23, Definition 13.1): on each tape the head is in state
`q_i`, `u_i` ends with `a_i` (is empty if `a_i = α`) and `v_i` starts with `b_i` (is empty if
`b_i = ω`). -/
def Applicable (θ : Transition M.Y M.Q) (C : M.Config) : Prop :=
  ∀ i, C.q i = θ.q i ∧ (∃ p, (θ.a i).Fits (C.u i) p) ∧ ∃ s, (θ.b i).Fits (C.v i) s

/-- `C' = C · θ` (CW23, Definition 13.1): `C` is θ-applicable and `C'` is obtained by replacing, on
each tape, `a_i`, `q_i`, `b_i` by `a_i'`, `q_i'`, `b_i'`. -/
def Step (θ : Transition M.Y M.Q) (C C' : M.Config) : Prop :=
  ∀ i, C.q i = θ.q i ∧ C'.q i = θ.q' i ∧
    (∃ p, (θ.a i).Fits (C.u i) p ∧ (θ.a' i).Fits (C'.u i) p) ∧
    (∃ s, (θ.b i).Fits (C.v i) s ∧ (θ.b' i).Fits (C'.v i) s)

theorem Step.applicable {θ : Transition M.Y M.Q} {C C' : M.Config} (h : Step θ C C') :
    Applicable θ C := fun i =>
  ⟨(h i).1, let ⟨p, hp, _⟩ := (h i).2.2.1; ⟨p, hp⟩, let ⟨s, hs, _⟩ := (h i).2.2.2; ⟨s, hs⟩⟩

/-- A θ-applicable configuration has a result `C · θ`. -/
theorem Applicable.exists_step {θ : Transition M.Y M.Q} {C : M.Config} (h : Applicable θ C) :
    ∃ C', Step θ C C' := by
  have hq := fun i => (h i).1
  choose p hp using fun i => (h i).2.1
  choose s hs using fun i => (h i).2.2
  refine ⟨⟨fun i => p i ++ (θ.a' i).toList, θ.q', fun i => (θ.b' i).toList ++ s i⟩,
    fun i => ⟨hq i, rfl, ⟨p i, hp i, rfl, fun ha => ?_⟩, ⟨s i, hs i, rfl, fun hb => ?_⟩⟩⟩
  · exact (hp i).2 ((θ.alpha_iff i).2 ha)
  · exact (hs i).2 ((θ.omega_iff i).2 hb)

/-- The result of a transition is unique. -/
theorem Step.unique {θ : Transition M.Y M.Q} {C C₁ C₂ : M.Config} (h₁ : Step θ C C₁)
    (h₂ : Step θ C C₂) : C₁ = C₂ := by
  ext1
  · funext i
    obtain ⟨-, -, ⟨p, hp, hp'⟩, -⟩ := h₁ i
    obtain ⟨-, -, ⟨r, hr, hr'⟩, -⟩ := h₂ i
    rw [hp'.1, hr'.1, hp.unique hr]
  · funext i
    rw [(h₁ i).2.1, (h₂ i).2.1]
  · funext i
    obtain ⟨-, -, -, ⟨p, hp, hp'⟩⟩ := h₁ i
    obtain ⟨-, -, -, ⟨r, hr, hr'⟩⟩ := h₂ i
    rw [hp'.1, hr'.1, hp.unique hr]

/-- `C` is θ-applicable iff `C · θ` is θ⁻¹-applicable, and `(C · θ) · θ⁻¹ = C` (CW23,
Definition 13.1): `C' = C · θ` iff `C = C' · θ⁻¹`. -/
theorem step_inv_iff {θ : Transition M.Y M.Q} {C C' : M.Config} :
    Step θ.inv C' C ↔ Step θ C C' := by
  constructor
  · intro h i
    obtain ⟨h1, h2, ⟨p, hp, hp'⟩, ⟨s, hs, hs'⟩⟩ := h i
    exact ⟨h2, h1, ⟨p, hp', hp⟩, ⟨s, hs', hs⟩⟩
  · intro h i
    obtain ⟨h1, h2, ⟨p, hp, hp'⟩, ⟨s, hs, hs'⟩⟩ := h i
    exact ⟨h2, h1, ⟨p, hp', hp⟩, ⟨s, hs', hs⟩⟩

variable (M)

/-- `M` is *symmetric*: `θ ∈ Θ ↔ θ⁻¹ ∈ Θ` (CW23, Definition 13.1). -/
def IsSymmetric : Prop := ∀ θ, θ ∈ M.Θ ↔ θ.inv ∈ M.Θ

/-- A *computation* `C₀ → C₁ → ⋯ → C_n` of `M` (CW23, Definition 13.1): `C_i = C_{i-1} · θ_i` with
`θ_i ∈ Θ`. -/
structure Computation (n : ℕ) where
  /-- the configurations -/
  C : Fin (n + 1) → M.Config
  /-- the transitions applied -/
  θ : Fin n → Transition M.Y M.Q
  mem : ∀ i, θ i ∈ M.Θ
  step : ∀ i, Step (θ i) (C i.castSucc) (C i.succ)

variable {M}

/-- `tm(C) = n`, the time of a computation (CW23, Definition 13.1). -/
def Computation.tm {n : ℕ} (_c : M.Computation n) : ℕ := n

/-- `sp(C) = max |C_i|`, the space of a computation (CW23, Definition 13.1). -/
def Computation.sp {n : ℕ} (c : M.Computation n) : ℕ := Finset.univ.sup fun i => (c.C i).size

variable (M)

/-- `C` is the *input configuration* `I(w)` of `w ∈ A*` (CW23, Definition 13.1): all heads in their
start states, all `v_i` empty, `u_j` empty for `j ≠ 1`, and `u₁ = w`. -/
def IsInputConfig (w : List M.A) (C : M.Config) : Prop :=
  C.q = M.start ∧ (∀ i, C.v i = []) ∧ (∀ i, i ≠ M.inTape → C.u i = []) ∧
    C.u M.inTape = w.map M.inA

/-- The input configuration is determined by the input word (CW23, Definition 13.1). -/
theorem IsInputConfig.unique {M : TuringMachine.{u}} {w : List M.A} {C C' : M.Config}
    (h : M.IsInputConfig w C) (h' : M.IsInputConfig w C') : C = C' := by
  ext1
  · funext i
    by_cases hi : i = M.inTape
    · subst hi; rw [h.2.2.2, h'.2.2.2]
    · rw [h.2.2.1 i hi, h'.2.2.1 i hi]
  · rw [h.1, h'.1]
  · funext i; rw [h.2.1, h'.2.1]

/-- `I(w)` exists. -/
theorem exists_isInputConfig (w : List M.A) : ∃ C, M.IsInputConfig w C :=
  ⟨⟨Function.update (fun _ => []) M.inTape (w.map M.inA), M.start, fun _ => []⟩,
    rfl, fun _ => rfl, fun i hi => by simp [hi], by simp⟩

/-- An *accept configuration*: all heads are in their accept states `s₀` (CW23, Definition 13.1). -/
def IsAcceptConfig (C : M.Config) : Prop := C.q = M.accept

/-- An *accepting computation* of `w`: a computation from `I(w)` to an accept configuration. -/
def IsAccepting (w : List M.A) {n : ℕ} (c : M.Computation n) : Prop :=
  M.IsInputConfig w (c.C 0) ∧ M.IsAcceptConfig (c.C (Fin.last n))

/-- The *language* `L_M` of `M`: the words over `A` with an accepting computation (CW23,
Definition 13.1). -/
def language : Set (List M.A) := {w | ∃ n, ∃ c : M.Computation n, M.IsAccepting w c}

/-- `tm_M(w)`: the minimal time of an accepting computation of `w` (CW23, Definition 13.1). -/
noncomputable def tm (w : List M.A) : ℕ := sInf {n | ∃ c : M.Computation n, M.IsAccepting w c}

/-- `sp_M(w)`: the minimal space of an accepting computation of `w` (CW23, Definition 13.1). -/
noncomputable def sp (w : List M.A) : ℕ :=
  sInf {m | ∃ n, ∃ c : M.Computation n, M.IsAccepting w c ∧ c.sp = m}

/-- The *time function* `TM_M(n) = max {tm_M(w) | w ∈ L_M, |w| ≤ n}` (CW23, Definition 13.1; the
maximum of the empty set is `0`, as for S-machines). The set is finite (`finite_language_le`). -/
noncomputable def TM (n : ℕ) : ℕ := sSup (M.tm '' {w | w ∈ M.language ∧ w.length ≤ n})

/-- The *space function* `SP_M(n) = max {sp_M(w) | w ∈ L_M, |w| ≤ n}` (CW23, Definition 13.1). -/
noncomputable def SP (n : ℕ) : ℕ := sSup (M.sp '' {w | w ∈ M.language ∧ w.length ≤ n})

theorem finite_language_le (n : ℕ) : {w | w ∈ M.language ∧ w.length ≤ n}.Finite := by
  have := M.finite_A
  exact (List.finite_length_le M.A n).subset fun w hw => hw.2

theorem tm_le_TM {w : List M.A} (hw : w ∈ M.language) {n : ℕ} (hn : w.length ≤ n) :
    M.tm w ≤ M.TM n :=
  le_csSup ((M.finite_language_le n).image _).bddAbove ⟨w, ⟨hw, hn⟩, rfl⟩

/-- `TM_M` is nondecreasing. -/
theorem TM_mono : Monotone M.TM := by
  intro m n hmn
  rcases (M.tm '' {w | w ∈ M.language ∧ w.length ≤ m}).eq_empty_or_nonempty with h | h
  · show sSup _ ≤ sSup _
    rw [h, csSup_empty]
    exact bot_le
  · exact csSup_le_csSup ((M.finite_language_le n).image _).bddAbove h
      (Set.image_mono fun w hw => ⟨hw.1, hw.2.trans hmn⟩)

end TuringMachine

end SMachineEmulation
