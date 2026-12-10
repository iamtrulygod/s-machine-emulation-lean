/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.Defs

/-!
# Elementary properties of S-machines

The statements of 2509.17841, Sections 1.2, 2.1 and 2.2 (and 2010.05381, Sections 3.1–3.2) that
follow directly from the definitions:

* a computation is determined by its first word and its history (2304.07603, Definition 3.1);
* the inverse of a computation, and the concatenation of computations;
* deleting a pair of mutually inverse consecutive rules, hence every computation can be made
  reduced without changing its first and last words (2509.17841, Section 2.1);
* the base does not change along a computation (2509.17841, Section 1.2);
* how a rule changes the tape words of a configuration: `w_i ↦ α_{i,θ} w_i ω_{i,θ}`;
* Lemma 2.2 of 2509.17841 (Lemma 3.2 of 2010.05381): a rule that locks the `Q_iQ_{i+1}`-sector
  admits no word whose base has a subword `Q_iQ_i⁻¹` or `Q_{i+1}⁻¹Q_{i+1}`.
-/

namespace SMachineEmulation

open FreeGroup

universe u v w

variable {Q : Type u} {Y : Type v} {R : Type w}

/-! ### Rules on configurations -/

namespace Rule

variable {H : Hardware Q Y} (θ : Rule H)

/-- Applying a rule to a configuration `q₀ w₁ q₁ ⋯ w_N q_N` whose state letters are those of
`Q(θ)` gives `q₀' (α₁ w₁ ω₁) q₁' ⋯ (α_N w_N ω_N) q_N'`: the tape word of the `Q_{i-1}Q_i`-sector is
multiplied by `α_{i,θ}` on the left and by `ω_{i,θ}` on the right. -/
theorem apply_config (w : Fin H.N → FreeGroup Y) :
    θ.apply (H.config θ.src w) =
      H.config θ.tgt fun j => θ.α j.succ * w j * θ.ω j.succ := by
  simp only [apply, Hardware.config, move, after, before, part_src, Fin.coeSucc_eq_succ]

theorem admits_config_iff (w : Fin H.N → FreeGroup Y) (hw : H.Admissible (H.config θ.src w)) :
    θ.Admits (H.config θ.src w) ↔ ∀ j, w j ∈ wordsOver θ.dom := by
  refine ⟨fun h => h.2.2, fun h => ⟨hw, fun j => ?_, h⟩⟩
  exact (congrArg θ.src (θ.part_src j)).symm

end Rule

namespace Hardware

variable (H : Hardware Q Y)

theorem isConfig_config_iff (q : Fin (H.N + 1) → Q) (w : Fin H.N → FreeGroup Y) :
    H.IsConfig (H.config q w) ↔ (∀ i, H.part (q i) = i) ∧ ∀ j, w j ∈ wordsOver (H.Ys j.succ) := by
  constructor
  · rintro ⟨hadm, hbase⟩
    have hq : ∀ i, H.part (q i) = i := by
      intro i
      have := congrFun (List.ofFn_inj.1 hbase) i
      simp only [Prod.mk.injEq] at this
      exact this.1
    refine ⟨hq, fun j => ?_⟩
    have := (hadm j).mem
    simpa [sectorOf, config, hq] using this
  · rintro ⟨hq, hw⟩
    refine ⟨fun j => ?_, ?_⟩
    · simp only [config]
      refine IsSector.pos ?_ ?_ ?_
      · rw [hq, hq]; exact Fin.coeSucc_eq_succ.symm
      · right; rw [hq]; exact Fin.castSucc_ne_last j
      · rw [hq]; exact hw j
    · simp [base_config, stdBase, hq]

/-- Every configuration is `config q w` for its state letters `q` and tape words `w`. -/
theorem IsConfig.exists_eq_config {W : Word Q Y} (h : H.IsConfig W) :
    ∃ q w, W = H.config q w := by
  obtain ⟨s, l, w⟩ := W
  have hs : s = H.N := by
    have := congrArg List.length h.2
    simpa [base_length, stdBase] using this
  subst hs
  refine ⟨fun i => (l i).1, w, ?_⟩
  have hsign : ∀ i, (l i).2 = true := by
    intro i
    have := congrFun (List.ofFn_inj.1 h.2) i
    simp only [Prod.mk.injEq] at this
    exact this.2
  simp only [config, Word.mk.injEq, heq_eq_eq, and_true, true_and]
  funext i
  exact Prod.ext rfl (hsign i)

end Hardware

/-! ### Computations -/

namespace SMachine

variable {S : SMachine Q Y R} {W W' W'' : Word Q Y} {h h' : List (R × Bool)}

theorem Comp.admissible_left (c : S.Comp W h W') : S.Admissible W := by
  cases c with
  | nil hW => exact hW
  | cons hθ _ => exact hθ.1

theorem Comp.admissible_right (c : S.Comp W h W') : S.Admissible W' := by
  induction c with
  | nil hW => exact hW
  | cons _ _ ih => exact ih

/-- A computation is determined by its first word and its history (2304.07603, Definition 3.1). -/
theorem Comp.eq_run (c : S.Comp W h W') : W' = S.run W h := by
  induction c with
  | nil _ => rfl
  | cons _ _ ih => exact ih

theorem comp_nil_iff : S.Comp W [] W' ↔ S.Admissible W ∧ W' = W := by
  constructor
  · intro c; exact ⟨c.admissible_left, c.eq_run⟩
  · rintro ⟨hW, rfl⟩; exact .nil hW

theorem comp_cons_iff {θ : R × Bool} :
    S.Comp W (θ :: h) W' ↔ (S.rl θ).Admits W ∧ S.Comp ((S.rl θ).apply W) h W' := by
  constructor
  · intro c; cases c with
    | cons hθ hc => exact ⟨hθ, hc⟩
  · rintro ⟨hθ, hc⟩; exact .cons hθ hc

/-- The concatenation of two computations. -/
theorem Comp.append (c : S.Comp W h W') (c' : S.Comp W' h' W'') : S.Comp W (h ++ h') W'' := by
  induction c with
  | nil _ => exact c'
  | cons hθ _ ih => exact .cons hθ (ih c')

/-- A computation splits at any point of its history. -/
theorem comp_append_iff :
    S.Comp W (h ++ h') W'' ↔ S.Comp W h (S.run W h) ∧ S.Comp (S.run W h) h' W'' := by
  constructor
  · intro c
    induction h generalizing W with
    | nil => exact ⟨.nil c.admissible_left, c⟩
    | cons θ h ih =>
      rw [List.cons_append, comp_cons_iff] at c
      obtain ⟨c1, c2⟩ := ih c.2
      exact ⟨.cons c.1 c1, c2⟩
  · rintro ⟨c1, c2⟩; exact c1.append c2

/-- The words of a computation: for `i ≤ t`, the computation from `W` with history `h` passes
through `W_i = S.run W (h.take i)`, and splits there. -/
theorem Comp.run_take (c : S.Comp W h W') (i : ℕ) :
    S.Comp W (h.take i) (S.run W (h.take i)) ∧ S.Comp (S.run W (h.take i)) (h.drop i) W' := by
  rw [← comp_append_iff, List.take_append_drop]; exact c

/-- The computation with one rule. -/
theorem comp_singleton_iff {θ : R × Bool} :
    S.Comp W [θ] W' ↔ (S.rl θ).Admits W ∧ W' = (S.rl θ).apply W := by
  rw [comp_cons_iff, comp_nil_iff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.admissible_apply, h.2⟩⟩

theorem comp_flip {θ : R × Bool} (hθ : (S.rl θ).Admits W) :
    S.Comp ((S.rl θ).apply W) [(θ.1, !θ.2)] W := by
  rw [comp_singleton_iff, rl_not]
  exact ⟨hθ.apply, hθ.inv_apply_apply.symm⟩

/-- The inverse of a computation: if `W → ⋯ → W'` has history `θ₁ ⋯ θ_t`, then there is a
computation `W' → ⋯ → W` with history `θ_t⁻¹ ⋯ θ₁⁻¹` (2509.17841, Section 2.1). -/
theorem Comp.inv (c : S.Comp W h W') : S.Comp W' (FreeGroup.invRev h) W := by
  induction c with
  | nil hW => exact .nil hW
  | @cons θ W W' h hθ _ ih =>
    rw [FreeGroup.invRev_cons]
    exact ih.append (by simpa [FreeGroup.invRev] using comp_flip hθ)

/-- Deleting a pair of consecutive mutually inverse rules from the history of a computation gives
a computation with the same first and last words (2509.17841, Section 2.1). -/
theorem Comp.cancel {h₁ h₂ : List (R × Bool)} {θ : R × Bool}
    (c : S.Comp W (h₁ ++ θ :: (θ.1, !θ.2) :: h₂) W') : S.Comp W (h₁ ++ h₂) W' := by
  rw [comp_append_iff] at c ⊢
  refine ⟨c.1, ?_⟩
  obtain ⟨hθ, c2⟩ := comp_cons_iff.1 c.2
  obtain ⟨_, c3⟩ := comp_cons_iff.1 c2
  rwa [rl_not, hθ.inv_apply_apply] at c3

theorem Comp.of_red (c : S.Comp W h W') (hr : FreeGroup.Red h h') : S.Comp W h' W' := by
  induction hr with
  | refl => exact c
  | tail _ hs ih =>
    cases hs with
    | not => exact ih.cancel

variable [DecidableEq R] in
/-- Every computation can be made reduced without changing its first and last words, by deleting
pairs of consecutive mutually inverse rules (2509.17841, Section 2.1): the history becomes the
reduced form of the old one. -/
theorem Comp.reduce (c : S.Comp W h W') : S.ReducedComp W (FreeGroup.reduce h) W' :=
  ⟨c.of_red FreeGroup.reduce.red, FreeGroup.isReduced_iff_reduce_eq.2 FreeGroup.reduce.idem⟩

theorem Comp.exists_reducedComp (c : S.Comp W h W') :
    ∃ h', S.ReducedComp W h' W' ∧ h'.length ≤ h.length ∧ FreeGroup.mk h' = FreeGroup.mk h := by
  classical
  exact ⟨_, c.reduce, FreeGroup.reduce.red.sublist.length_le, FreeGroup.reduce.self⟩

/-- The base does not change along a computation (2509.17841, Section 1.2). -/
theorem Comp.base_eq (c : S.Comp W h W') : S.base W' = S.base W := by
  induction c with
  | nil _ => rfl
  | cons _ _ ih => rw [ih, Rule.base_apply]

theorem Comp.s_eq (c : S.Comp W h W') : W'.s = W.s := by
  have := congrArg List.length c.base_eq
  simpa [Hardware.base_length] using this

/-- A computation that starts with a configuration consists of configurations. -/
theorem Comp.isConfig (c : S.Comp W h W') (hW : S.IsConfig W) : S.IsConfig W' :=
  ⟨c.admissible_right, c.base_eq.trans hW.2⟩

end SMachine

/-! ### Locked sectors -/

namespace Rule

variable {H : Hardware Q Y} [DecidableEq Y] {θ : Rule H}

theorem eq_one_of_locks {i : Fin (H.N + 1)} (hl : θ.Locks i) {w : FreeGroup Y}
    (hw : w ∈ wordsOver θ.dom) (hw' : w ∈ wordsOver (H.Ys i)) : w = 1 :=
  eq_one_of_mem_wordsOver_empty hl (mem_wordsOver_inter.2 ⟨hw, hw'⟩)

/-- In a θ-admissible word, the tape word of every sector locked by `θ` is empty. -/
theorem Admits.w_eq_one_of_locks {W : Word Q Y} (h : θ.Admits W) (j : Fin W.s)
    (hl : θ.Locks (H.sectorOf (W.l j.castSucc) (W.l j.succ))) : W.w j = 1 :=
  eq_one_of_locks hl (h.2.2 j) (h.1 j).mem

/-- Lemma 2.2 of 2509.17841 (Lemma 3.2 of 2010.05381): if `θ` locks the `Q_iQ_{i+1}`-sector, then
the base of a θ-admissible word has no subword `Q_iQ_i⁻¹` (first part) or `Q_{i+1}⁻¹Q_{i+1}`
(second part); here `j` runs over the positions of two consecutive letters of the base. -/
theorem Admits.not_turn_of_locks {W : Word Q Y} (h : θ.Admits W) {i : Fin (H.N + 1)}
    (hl : θ.Locks (i + 1)) (j : Fin W.s) :
    ¬ ((H.part (W.l j.castSucc).1, (W.l j.castSucc).2) = (i, true) ∧
        (H.part (W.l j.succ).1, (W.l j.succ).2) = (i, false)) ∧
    ¬ ((H.part (W.l j.castSucc).1, (W.l j.castSucc).2) = (i + 1, false) ∧
        (H.part (W.l j.succ).1, (W.l j.succ).2) = (i + 1, true)) := by
  have hs := h.1 j
  have hd := h.2.2 j
  constructor
  · rintro ⟨h1, h2⟩
    simp only [Prod.mk.injEq] at h1 h2
    revert hs hd
    generalize W.l j.castSucc = l at h1
    generalize W.l j.succ = l' at h2
    obtain ⟨q, b⟩ := l; obtain ⟨q', b'⟩ := l'
    obtain ⟨rfl, rfl⟩ := h1; obtain ⟨-, rfl⟩ := h2
    intro hs hd
    cases hs with
    | right hw1 _ hw => exact hw1 (eq_one_of_locks hl hd hw)
  · rintro ⟨h1, h2⟩
    simp only [Prod.mk.injEq] at h1 h2
    revert hs hd
    generalize W.l j.castSucc = l at h1
    generalize W.l j.succ = l' at h2
    obtain ⟨q, b⟩ := l; obtain ⟨q', b'⟩ := l'
    obtain ⟨hq, rfl⟩ := h1; obtain ⟨-, rfl⟩ := h2
    intro hs hd
    cases hs with
    | left hw1 _ hw => exact hw1 (eq_one_of_locks hl hd (by rwa [hq] at hw))

end Rule

end SMachineEmulation
