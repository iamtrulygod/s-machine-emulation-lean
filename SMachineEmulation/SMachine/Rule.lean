/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.Hardware
import Mathlib.Tactic.Group

/-!
# S-rules

An S-rule on a hardware, the words it accepts (θ-admissible words), the result of applying it, and
its inverse, following 2509.17841, Section 2.1. A rule `θ` is written there as

`θ = [q₀ → q₀' α₁, q₁ → ω₁ q₁' α₂, …, q_N → ω_N q_N']`:

in part `i` it reads the letter `q_i = src i` and writes `q_i' = tgt i`; `α_i` is put at the left
end and `ω_i` at the right end of the `Q_{i-1}Q_i`-sector. Its domain `Y(θ) = dom` restricts the tape
letters it accepts; `Y_i(θ) = dom ∩ Y_i`, and `θ` locks sector `i` if `Y_i(θ) = ∅`.

The paper applies `θ` to a word by replacing each `q_i^{±1}` with `(ω_i q_i' α_{i+1})^{±1}`, then
freely reducing and trimming. On the pieces of a word this is `Rule.apply`: each state letter is
replaced by its target, and the tape word between two state letters is multiplied on the left by
what the replacement of the left letter puts after it (`Rule.after`) and on the right by what the
replacement of the right letter puts before it (`Rule.before`). Free reduction happens inside the
free group; the trimming discards what lands before the first and after the last state letter.
-/

namespace SMachineEmulation

open FreeGroup

universe u v

variable {Q : Type u} {Y : Type v}

/-- An *S-rule* on the hardware `H` (2509.17841, Section 2.1): the letters `Q(θ) = {src i}` and
`Q'(θ) = {tgt i}` (one in each part), the domain `Y(θ) = dom`, and words
`α_{i,θ}, ω_{i,θ} ∈ F(Y_i(θ))`, where `Y_i(θ) = dom ∩ Y_i`. -/
@[ext]
structure Rule (H : Hardware Q Y) where
  /-- `q_i`, the letter of `Q(θ)` in part `i` -/
  src : Fin (H.N + 1) → Q
  /-- `q_i'`, the letter of `Q'(θ)` in part `i` -/
  tgt : Fin (H.N + 1) → Q
  part_src : ∀ i, H.part (src i) = i
  part_tgt : ∀ i, H.part (tgt i) = i
  /-- the domain `Y(θ)` -/
  dom : Set Y
  /-- `α_{i,θ}`, put at the left end of sector `i` -/
  α : Fin (H.N + 1) → FreeGroup Y
  /-- `ω_{i,θ}`, put at the right end of sector `i` -/
  ω : Fin (H.N + 1) → FreeGroup Y
  α_mem : ∀ i, α i ∈ wordsOver (dom ∩ H.Ys i)
  ω_mem : ∀ i, ω i ∈ wordsOver (dom ∩ H.Ys i)

namespace Rule

variable {H : Hardware Q Y} (θ : Rule H)

/-- `θ` locks sector `i` (the `Q_{i-1}Q_i`-sector): `Y_i(θ) = ∅`. -/
def Locks (i : Fin (H.N + 1)) : Prop := θ.dom ∩ H.Ys i = ∅

theorem Locks.α_eq_one {θ : Rule H} {i : Fin (H.N + 1)} (h : θ.Locks i) : θ.α i = 1 :=
  eq_one_of_mem_wordsOver_empty h (θ.α_mem i)

theorem Locks.ω_eq_one {θ : Rule H} {i : Fin (H.N + 1)} (h : θ.Locks i) : θ.ω i = 1 :=
  eq_one_of_mem_wordsOver_empty h (θ.ω_mem i)

/-- In a non-cyclic hardware `ω_{0,θ}` and `α_{N+1,θ} = α_{0,θ}` are empty, as the paper sets
them "for completeness". -/
theorem locks_zero (h : H.cyclic = false) : θ.Locks 0 := by
  simp [Locks, H.Ys_zero_eq_empty h]

theorem α_mem_dom (i : Fin (H.N + 1)) : θ.α i ∈ wordsOver θ.dom :=
  wordsOver_mono Set.inter_subset_left (θ.α_mem i)

theorem ω_mem_dom (i : Fin (H.N + 1)) : θ.ω i ∈ wordsOver θ.dom :=
  wordsOver_mono Set.inter_subset_left (θ.ω_mem i)

theorem α_mem_Ys (i : Fin (H.N + 1)) : θ.α i ∈ wordsOver (H.Ys i) :=
  wordsOver_mono Set.inter_subset_right (θ.α_mem i)

theorem ω_mem_Ys (i : Fin (H.N + 1)) : θ.ω i ∈ wordsOver (H.Ys i) :=
  wordsOver_mono Set.inter_subset_right (θ.ω_mem i)

/-- The *inverse rule* `θ⁻¹` (2509.17841, Section 2.1): `Q(θ⁻¹) = Q'(θ)`, `Q'(θ⁻¹) = Q(θ)`,
`Y(θ⁻¹) = Y(θ)`, `α_{i,θ⁻¹} = α_{i,θ}⁻¹`, `ω_{i,θ⁻¹} = ω_{i,θ}⁻¹`. -/
instance : Inv (Rule H) where
  inv θ :=
    { src := θ.tgt
      tgt := θ.src
      part_src := θ.part_tgt
      part_tgt := θ.part_src
      dom := θ.dom
      α := fun i => (θ.α i)⁻¹
      ω := fun i => (θ.ω i)⁻¹
      α_mem := fun i => inv_mem (θ.α_mem i)
      ω_mem := fun i => inv_mem (θ.ω_mem i) }

@[simp] theorem inv_src : θ⁻¹.src = θ.tgt := rfl
@[simp] theorem inv_tgt : θ⁻¹.tgt = θ.src := rfl
@[simp] theorem inv_dom : θ⁻¹.dom = θ.dom := rfl
@[simp] theorem inv_α (i : Fin (H.N + 1)) : θ⁻¹.α i = (θ.α i)⁻¹ := rfl
@[simp] theorem inv_ω (i : Fin (H.N + 1)) : θ⁻¹.ω i = (θ.ω i)⁻¹ := rfl

instance : InvolutiveInv (Rule H) where
  inv_inv θ := by ext <;> simp

theorem locks_inv_iff {i : Fin (H.N + 1)} : θ⁻¹.Locks i ↔ θ.Locks i := Iff.rfl

/-- `W` is *θ-admissible* (2509.17841, Section 2.1): an admissible word all of whose letters are
letters of `Q(θ)^{±1}` or `Y(θ)^{±1}`. -/
def Admits (W : Word Q Y) : Prop :=
  H.Admissible W ∧ (∀ j, (W.l j).1 = θ.src (H.part (W.l j).1)) ∧ ∀ j, W.w j ∈ wordsOver θ.dom

/-- what replacing the signed state letter `l` puts on its right:
`q ↦ ω_i q' α_{i+1}` puts `α_{i+1}`, and `q⁻¹ ↦ α_{i+1}⁻¹ q'⁻¹ ω_i⁻¹` puts `ω_i⁻¹` (`i` the part
of `q`) -/
def after : Q × Bool → FreeGroup Y
  | (q, true) => θ.α (H.part q + 1)
  | (q, false) => (θ.ω (H.part q))⁻¹

/-- what replacing the signed state letter `l` puts on its left: `ω_i` for `q`, `α_{i+1}⁻¹` for
`q⁻¹` -/
def before : Q × Bool → FreeGroup Y
  | (q, true) => θ.ω (H.part q)
  | (q, false) => (θ.α (H.part q + 1))⁻¹

/-- the signed state letter that replaces `l`: `q ∈ Q_i` becomes `q_i' = tgt i`, with the same
sign -/
def move (l : Q × Bool) : Q × Bool := (θ.tgt (H.part l.1), l.2)

/-- The result `W · θ` of applying `θ` to `W` (2509.17841, Section 2.1), computed on the pieces of
`W`: the `j`-th state letter `l j` becomes `move (l j)` and the tape word between `l j` and
`l (j + 1)` becomes `after (l j) * w j * before (l (j + 1))`. The paper applies `θ` only to
θ-admissible words. -/
def apply (W : Word Q Y) : Word Q Y :=
  ⟨W.s, fun j => θ.move (W.l j),
    fun j => θ.after (W.l j.castSucc) * W.w j * θ.before (W.l j.succ)⟩

@[simp] theorem apply_s (W : Word Q Y) : (θ.apply W).s = W.s := rfl

theorem apply_l (W : Word Q Y) (j : Fin (W.s + 1)) : (θ.apply W).l j = θ.move (W.l j) := rfl

theorem apply_w (W : Word Q Y) (j : Fin W.s) :
    (θ.apply W).w j = θ.after (W.l j.castSucc) * W.w j * θ.before (W.l j.succ) := rfl

theorem part_move (l : Q × Bool) : H.part (θ.move l).1 = H.part l.1 := θ.part_tgt _

/-- Applying a rule does not change the base (2509.17841, Section 1.2). -/
theorem base_apply (W : Word Q Y) : H.base (θ.apply W) = H.base W := by
  simp only [Hardware.base, apply_s, apply_l, part_move]
  rfl

theorem after_mem_dom (l : Q × Bool) : θ.after l ∈ wordsOver θ.dom := by
  obtain ⟨q, _ | _⟩ := l
  · exact inv_mem (θ.ω_mem_dom _)
  · exact θ.α_mem_dom _

theorem before_mem_dom (l : Q × Bool) : θ.before l ∈ wordsOver θ.dom := by
  obtain ⟨q, _ | _⟩ := l
  · exact inv_mem (θ.α_mem_dom _)
  · exact θ.ω_mem_dom _

@[simp] theorem inv_move (l : Q × Bool) : θ⁻¹.move (θ.move l) = (θ.src (H.part l.1), l.2) := by
  simp [move, part_tgt]

theorem inv_after_move (l : Q × Bool) : θ⁻¹.after (θ.move l) = (θ.after l)⁻¹ := by
  obtain ⟨q, _ | _⟩ := l <;> simp [after, move, part_tgt]

theorem inv_before_move (l : Q × Bool) : θ⁻¹.before (θ.move l) = (θ.before l)⁻¹ := by
  obtain ⟨q, _ | _⟩ := l <;> simp [before, move, part_tgt]

/-- A tape word of a θ-admissible word is changed into a tape word of the right kind: the result
of applying `θ` to a sector is a sector. -/
theorem isSector_apply {l l' : Q × Bool} {w : FreeGroup Y} (h : H.IsSector l w l') :
    H.IsSector (θ.move l) (θ.after l * w * θ.before l') (θ.move l') := by
  cases h with
  | @pos q q' w hp hr hw' =>
    simp only [move, after, before]
    refine Hardware.IsSector.pos (by rw [part_tgt, part_tgt, hp]) (by rwa [part_tgt]) ?_
    rw [part_tgt]
    refine mul_mem (mul_mem ?_ hw') (θ.ω_mem_Ys _)
    rw [hp]; exact θ.α_mem_Ys _
  | @neg q q' w hp hr hw' =>
    simp only [move, after, before]
    refine Hardware.IsSector.neg (by rw [part_tgt, part_tgt, hp]) (by rwa [part_tgt]) ?_
    rw [part_tgt]
    refine mul_mem (mul_mem (inv_mem (θ.ω_mem_Ys _)) hw') (inv_mem ?_)
    rw [hp]; exact θ.α_mem_Ys _
  | @right q w hw1 hr hw' =>
    simp only [move, after, before]
    refine Hardware.IsSector.right ?_ (by rwa [part_tgt]) ?_
    · intro h1
      apply hw1
      have : w = (θ.α (H.part q + 1))⁻¹ * (θ.α (H.part q + 1) * w * (θ.α (H.part q + 1))⁻¹) *
          θ.α (H.part q + 1) := by group
      rw [this, h1]; group
    · rw [part_tgt]
      exact mul_mem (mul_mem (θ.α_mem_Ys _) hw') (inv_mem (θ.α_mem_Ys _))
  | @left q w hw1 hl hw' =>
    simp only [move, after, before]
    refine Hardware.IsSector.left ?_ (by rwa [part_tgt]) ?_
    · intro h1
      apply hw1
      have : w = θ.ω (H.part q) * ((θ.ω (H.part q))⁻¹ * w * θ.ω (H.part q)) *
          (θ.ω (H.part q))⁻¹ := by group
      rw [this, h1]; group
    · rw [part_tgt]
      exact mul_mem (mul_mem (inv_mem (θ.ω_mem_Ys _)) hw') (θ.ω_mem_Ys _)

variable {θ}

/-- If `W` is θ-admissible, then `W · θ` is θ⁻¹-admissible (2509.17841, Section 2.1). -/
theorem Admits.apply {W : Word Q Y} (h : θ.Admits W) : θ⁻¹.Admits (θ.apply W) := by
  refine ⟨fun j => θ.isSector_apply (h.1 j), fun j => ?_, fun j => ?_⟩
  · change (θ.move (W.l j)).1 = θ.tgt (H.part (θ.move (W.l j)).1)
    rw [part_move]; rfl
  · exact mul_mem (mul_mem (θ.after_mem_dom _) (h.2.2 j)) (θ.before_mem_dom _)

/-- If `W` is θ-admissible, then `(W · θ) · θ⁻¹ ≡ W` (2509.17841, Section 2.1). -/
theorem Admits.inv_apply_apply {W : Word Q Y} (h : θ.Admits W) :
    θ⁻¹.apply (θ.apply W) = W := by
  have hl : ∀ j, θ⁻¹.move (θ.move (W.l j)) = W.l j := fun j => by
    rw [inv_move, ← h.2.1 j]
  obtain ⟨s, l, w⟩ := W
  simp only [Rule.apply, Word.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext hl, funext fun j => ?_⟩
  rw [inv_after_move, inv_before_move]
  group

theorem Admits.admissible {W : Word Q Y} (h : θ.Admits W) : H.Admissible W := h.1

theorem Admits.admissible_apply {W : Word Q Y} (h : θ.Admits W) : H.Admissible (θ.apply W) :=
  h.apply.1

end Rule

end SMachineEmulation
