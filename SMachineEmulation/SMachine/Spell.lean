/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.Hardware
import Mathlib.Tactic.Group

/-!
# Admissible words are reduced as written

In 2509.17841 (Section 2.1) an admissible word is a *reduced* word over `(Y ∪ Q)^{±1}`. Here a word
is stored by its pieces (`Word`), and `Word.toFreeGroup` is the element of `F(Q ∪ Y)` it spells.
This file writes the word out letter by letter (`Word.spell`: the state letters, and between them
the reduced tape words) and proves that for an admissible word this list is reduced, so it is the
reduced form of `Word.toFreeGroup W` (`Hardware.toWord_toFreeGroup`) and
`‖W.toFreeGroup‖ = |W|_q + |W|_a` (`Hardware.norm_toFreeGroup`).

The only cancellation that could occur is between two consecutive state letters `q^ε q'^{ε'}`
around an empty tape word; the sector conditions exclude it: sectors of type (1) have
`ε = ε'`, and sectors of types (2) and (3), `q w q⁻¹` and `q⁻¹ w q`, have `w ≠ 1`.
-/

namespace SMachineEmulation

open FreeGroup

universe u v

variable {Q : Type u} {Y : Type v}

namespace Word

/-- a signed state letter as a letter of `(Q ∪ Y)^{±1}` -/
def stLetter (l : Q × Bool) : (Q ⊕ Y) × Bool := (Sum.inl l.1, l.2)

/-- a tape word, written out as its reduced word over `(Q ∪ Y)^{±1}` -/
def tapeLetters [DecidableEq Y] (w : FreeGroup Y) : List ((Q ⊕ Y) × Bool) :=
  w.toWord.map fun p => (Sum.inr p.1, p.2)

variable [DecidableEq Y]

/-- The word `q₀^{ε₀} w₁ q₁^{ε₁} ⋯ w_s q_s^{ε_s}` written out letter by letter, each tape word in
its reduced form. -/
def spell (W : Word Q Y) : List ((Q ⊕ Y) × Bool) :=
  stLetter (W.l 0) :: (List.ofFn fun j : Fin W.s =>
    tapeLetters (W.w j) ++ [stLetter (W.l j.succ)]).flatten

/-- the word without its first state letter and first tape word -/
def tail (s : ℕ) (l : Fin (s + 2) → Q × Bool) (w : Fin (s + 1) → FreeGroup Y) : Word Q Y :=
  ⟨s, fun j => l j.succ, fun j => w j.succ⟩

theorem spell_zero (l : Fin 1 → Q × Bool) (w : Fin 0 → FreeGroup Y) :
    spell ⟨0, l, w⟩ = [stLetter (l 0)] := by
  simp [spell]

theorem spell_succ (s : ℕ) (l : Fin (s + 2) → Q × Bool) (w : Fin (s + 1) → FreeGroup Y) :
    spell ⟨s + 1, l, w⟩ = stLetter (l 0) :: (tapeLetters (w 0) ++ spell (tail s l w)) := by
  simp only [spell, tail, List.ofFn_succ, List.flatten_cons, Fin.succ_zero_eq_one,
    List.append_assoc, List.singleton_append]
  rfl

theorem mk_tapeLetters (w : FreeGroup Y) :
    FreeGroup.mk (tapeLetters (Q := Q) w) = FreeGroup.map Sum.inr w := by
  conv_rhs => rw [← FreeGroup.mk_toWord (x := w)]
  rw [FreeGroup.map.mk]; rfl

theorem mk_spell_aux : ∀ (s : ℕ) (l : Fin (s + 1) → Q × Bool) (w : Fin s → FreeGroup Y),
    FreeGroup.mk (spell ⟨s, l, w⟩) = toFreeGroup ⟨s, l, w⟩
  | 0, l, w => by
    simp [spell_zero, toFreeGroup, stLetter]
  | s + 1, l, w => by
    rw [spell_succ, ← List.singleton_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, tail,
      mk_spell_aux s, mk_tapeLetters]
    simp only [toFreeGroup, List.ofFn_succ, List.prod_cons, stLetter]
    rw [Fin.succ_zero_eq_one]
    group

/-- The letters of `spell W` multiply to `W.toFreeGroup`. -/
theorem mk_spell (W : Word Q Y) : FreeGroup.mk W.spell = W.toFreeGroup :=
  mk_spell_aux W.s W.l W.w

theorem length_spell_aux : ∀ (s : ℕ) (l : Fin (s + 1) → Q × Bool) (w : Fin s → FreeGroup Y),
    (spell ⟨s, l, w⟩).length = s + 1 + ∑ j, (w j).norm
  | 0, l, w => by simp [spell_zero]
  | s + 1, l, w => by
    rw [spell_succ, List.length_cons, List.length_append, tail, length_spell_aux s,
      Fin.sum_univ_succ]
    simp only [tapeLetters, List.length_map, FreeGroup.norm]
    omega

theorem length_spell (W : Word Q Y) : W.spell.length = W.len := by
  rw [show W = ⟨W.s, W.l, W.w⟩ from rfl, length_spell_aux]
  simp only [len, qLen, aLen]

end Word

namespace Hardware

variable (H : Hardware Q Y) [DecidableEq Y]

theorem isReduced_tapeLetters (w : FreeGroup Y) :
    FreeGroup.IsReduced (Word.tapeLetters (Q := Q) w) := by
  have := FreeGroup.isReduced_toWord (x := w)
  unfold FreeGroup.IsReduced at *
  unfold Word.tapeLetters
  rw [List.isChain_map]
  exact this.imp fun a b hab e => hab (Sum.inr_injective e)

omit [DecidableEq Y] in
/-- Two state letters around an empty tape word do not cancel. -/
theorem IsSector.not_cancel {l l' : Q × Bool} (h : H.IsSector l 1 l') (e : l.1 = l'.1) :
    l.2 = l'.2 := by
  cases h with
  | pos => rfl
  | neg => rfl
  | right hw1 => exact absurd rfl hw1
  | left hw1 => exact absurd rfl hw1

theorem isReduced_spell_aux : ∀ (s : ℕ) (l : Fin (s + 1) → Q × Bool) (w : Fin s → FreeGroup Y),
    H.Admissible ⟨s, l, w⟩ → FreeGroup.IsReduced (Word.spell ⟨s, l, w⟩)
  | 0, l, w, _ => by rw [Word.spell_zero]; exact FreeGroup.IsReduced.singleton
  | s + 1, l, w, hW => by
    have hT : H.Admissible (Word.tail s l w) := fun j => by
      have := hW j.succ
      show H.IsSector (l j.castSucc.succ) (w j.succ) (l j.succ.succ)
      rw [Fin.succ_castSucc]
      exact this
    have ih : FreeGroup.IsReduced (Word.tail s l w).spell := isReduced_spell_aux s _ _ hT
    rw [Word.spell_succ]
    have hsec : H.IsSector (l 0) (w 0) (l (Fin.succ 0)) := by
      have := hW 0
      rwa [Fin.castSucc_zero] at this
    have hhead : (Word.tail s l w).spell.head? = some (Word.stLetter (l (Fin.succ 0))) := rfl
    rcases hw : Word.tapeLetters (Q := Q) (w 0) with _ | ⟨y, ys⟩
    · -- the tape word is empty: two state letters meet
      have hw1 : w 0 = 1 := by
        have : (w 0).toWord = [] := by
          have := congrArg List.length hw
          simpa [Word.tapeLetters] using this
        exact FreeGroup.toWord_eq_nil_iff.1 this
      rw [hw1] at hsec
      rw [List.nil_append]
      obtain ⟨zs, hz⟩ := List.head?_eq_some_iff.1 hhead
      rw [hz] at ih ⊢
      rw [FreeGroup.isReduced_cons_cons]
      exact ⟨fun e => IsSector.not_cancel H hsec (Sum.inl_injective e), ih⟩
    · have hy := isReduced_tapeLetters (Q := Q) (w 0)
      rw [hw] at hy
      have hmem : y ∈ Word.tapeLetters (Q := Q) (w 0) := by rw [hw]; exact List.mem_cons_self
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hmem
      rw [List.cons_append, FreeGroup.isReduced_cons_cons]
      refine ⟨fun e => absurd e (by simp [Word.stLetter]), ?_⟩
      unfold FreeGroup.IsReduced at *
      rw [← List.cons_append]
      refine List.IsChain.append hy ih ?_
      intro a ha b hb
      rw [hhead, Option.mem_some_iff] at hb
      subst hb
      have : a ∈ Word.tapeLetters (Q := Q) (w 0) := by
        rw [hw]; exact List.mem_of_getLast? ha
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 this
      intro e
      exact absurd e (by simp [Word.stLetter])

/-- The written-out word of an admissible word is reduced. -/
theorem isReduced_spell {W : Word Q Y} (hW : H.Admissible W) : FreeGroup.IsReduced W.spell :=
  H.isReduced_spell_aux W.s W.l W.w hW

/-- An admissible word is reduced as written: the reduced word of `W.toFreeGroup` is `W.spell`. -/
theorem toWord_toFreeGroup [DecidableEq Q] {W : Word Q Y} (hW : H.Admissible W) :
    W.toFreeGroup.toWord = W.spell := by
  rw [← Word.mk_spell, FreeGroup.toWord_mk, (H.isReduced_spell hW).reduce_eq]

/-- The length of an admissible word, as an element of `F(Q ∪ Y)`, is `|W|_q + |W|_a`. -/
theorem norm_toFreeGroup [DecidableEq Q] {W : Word Q Y} (hW : H.Admissible W) :
    W.toFreeGroup.norm = W.len := by
  rw [FreeGroup.norm, H.toWord_toFreeGroup hW, Word.length_spell]

end Hardware

end SMachineEmulation
