/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.Primitive
import SMachineEmulation.SMachine.TwoSided

/-!
# Primitive machines in the standard base: Lemmas 2.6 and 2.8

Reduced computations of the primitive machines `prim Y lr m` (so of `LR(Y)`, `RL(Y)`, `LR_k(Y)`,
`RL_k(Y)`) in the standard base `QPR`, following 2509.17841, Section 2.3 (and 2010.05381, Lemma 4.13).
The statements for the general machine are proved first, on triples `(phase, QP-tape, PR-tape)`
(`runS`, `OkRun`); the statements in the form of the paper are at the end of the file.

* (1), (2) of Lemma 2.6: once `|W_i|_a` grows it keeps growing, so `|W_i|_a ≤ max(|W_0|_a, |W_t|_a)`
  (`lenS_lt_of_lt`, `lenS_le_max`).
* (5) of Lemma 2.6, by the projection argument: deleting the state letters and identifying `Y₁`, `Y₂`
  with `Y` gives an element of `F(Y)` that no rule changes (`prS_runS`), so if one sector of `W_0`
  is empty then `|W_i|_a ≥ |W_0|_a` (`lenS_le_of_empty`); no reducedness is needed.
* The phases of a reduced computation are monotone (`phase_up`, `phase_down`): between two
  connecting rules `ζ_j^{±1}` and `ζ_j^{∓1}` the locked sector would be empty at both ends of a
  computation of `τ`-rules, which is then empty by Lemma 2.3(a) (`no_backtrack`).
* (4) of Lemma 2.6: a reduced computation that starts and ends in the same phase and has the same
  tape word in one sector at both ends is empty (`eq_nil_of_phase_eq`).
* (3) of Lemma 2.6 and Lemma 2.8: a reduced computation from `good 0 u` (all of `u` in the sector
  that phase `0` empties) to `done m v` (all of `v` in the sector that phase `m` fills) has
  `u = v`, `|W_i|_a = ‖u‖`, length `(m + 1)‖u‖ + m`, and its history is `hist u 0`: in each phase
  the copy of `u` (phases moving right) or of `u` read from right to left (phases moving left),
  then the connecting rule (`hist_unique`); conversely this history gives such a computation
  (`hist_run`), which is the remark after Lemmas 2.6 and 2.8 of the paper.
-/

namespace SMachineEmulation

namespace Primitive

open FreeGroup

universe u

/-! ### Free group helpers -/

section FG

variable {α β : Type*} [DecidableEq α]

theorem toWord_map_of_injective [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (x : FreeGroup α) : (FreeGroup.map f x).toWord = x.toWord.map fun p => (f p.1, p.2) := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := x)]
  rw [FreeGroup.map.mk, FreeGroup.toWord_mk]
  apply FreeGroup.IsReduced.reduce_eq
  have h := FreeGroup.isReduced_toWord (x := x)
  unfold FreeGroup.IsReduced at h ⊢
  rw [List.isChain_map]
  exact h.imp fun a b hab e => hab (hf e)

theorem norm_map_of_injective [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (x : FreeGroup α) : (FreeGroup.map f x).norm = x.norm := by
  simp only [FreeGroup.norm, toWord_map_of_injective hf, List.length_map]

theorem norm_map_le [DecidableEq β] (f : α → β) (x : FreeGroup α) :
    (FreeGroup.map f x).norm ≤ x.norm := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := x)]
  rw [FreeGroup.map.mk]
  refine FreeGroup.norm_mk_le.trans ?_
  simp [FreeGroup.norm]

/-- Multiplying by a letter on the right changes the length by exactly one. -/
theorem norm_mul_mk_cases (a : FreeGroup α) (x : α × Bool) :
    (a * FreeGroup.mk [x]).norm = a.norm + 1 ∨ (a * FreeGroup.mk [x]).norm + 1 = a.norm := by
  simp only [FreeGroup.norm, toWord_mul_mk']
  split_ifs with h
  · right
    have hne : a.toWord ≠ [] := by intro e; rw [e] at h; simp at h
    have := List.length_pos_of_ne_nil hne
    rw [List.length_dropLast]; omega
  · left; simp

/-- Multiplying by a letter on the left changes the length by exactly one. -/
theorem norm_mk_mul_cases (a : FreeGroup α) (x : α × Bool) :
    (FreeGroup.mk [x] * a).norm = a.norm + 1 ∨ (FreeGroup.mk [x] * a).norm + 1 = a.norm := by
  simp only [FreeGroup.norm, toWord_mk_mul']
  split_ifs with h
  · right
    have hne : a.toWord ≠ [] := by intro e; rw [e] at h; simp at h
    have := List.length_pos_of_ne_nil hne
    rw [List.length_tail]; omega
  · left; simp

theorem toWord_mul_mk_of_norm {a : FreeGroup α} {x : α × Bool}
    (h : (a * FreeGroup.mk [x]).norm = a.norm + 1) :
    (a * FreeGroup.mk [x]).toWord = a.toWord ++ [x] := by
  simp only [FreeGroup.norm, toWord_mul_mk'] at h ⊢
  split_ifs at h ⊢ with h1
  · rw [List.length_dropLast] at h; omega
  · rfl

theorem toWord_mk_mul_of_norm {a : FreeGroup α} {x : α × Bool}
    (h : (FreeGroup.mk [x] * a).norm = a.norm + 1) :
    (FreeGroup.mk [x] * a).toWord = x :: a.toWord := by
  simp only [FreeGroup.norm, toWord_mk_mul'] at h ⊢
  split_ifs at h ⊢ with h1
  · rw [List.length_tail] at h; omega
  · rfl

theorem isReduced_map_fst {L : List (α × Bool)} (hL : FreeGroup.IsReduced L) {g : α → β}
    (hg : Function.Injective g) : FreeGroup.IsReduced (L.map fun p => (g p.1, p.2)) := by
  unfold FreeGroup.IsReduced at hL ⊢
  rw [List.isChain_map]
  exact hL.imp fun a b hab e => hab (hg e)

end FG

variable {Y : Type u} [Finite Y] [DecidableEq Y] {lr : Bool} {m : ℕ}

/-! ### Runs on triples -/

variable (lr) in
/-- Every rule of `h` applies to the triple reached before it. -/
def OkRun : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y) → List (Lbl Y m × Bool) → Prop
  | _, [] => True
  | s, θ :: h => Ok lr θ s.1 s.2.1 s.2.2 ∧ OkRun (step lr θ s) h

@[simp] theorem okRun_nil (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)) :
    OkRun lr s [] := trivial

@[simp] theorem okRun_cons {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    {θ : Lbl Y m × Bool} {h : List (Lbl Y m × Bool)} :
    OkRun lr s (θ :: h) ↔ Ok lr θ s.1 s.2.1 s.2.2 ∧ OkRun lr (step lr θ s) h := Iff.rfl

theorem okRun_append {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    {h h' : List (Lbl Y m × Bool)} :
    OkRun lr s (h ++ h') ↔ OkRun lr s h ∧ OkRun lr (runS lr s h) h' := by
  induction h generalizing s with
  | nil => simp
  | cons θ h ih => simp [ih, and_assoc]

theorem okRun_iff {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    {h : List (Lbl Y m × Bool)} :
    OkRun lr s h ↔ ∀ k (hk : k < h.length), Ok lr h[k] (runS lr s (h.take k)).1
      (runS lr s (h.take k)).2.1 (runS lr s (h.take k)).2.2 := by
  induction h generalizing s with
  | nil => simp
  | cons θ h ih =>
    rw [okRun_cons, ih]
    constructor
    · rintro ⟨h0, h1⟩ k hk
      cases k with
      | zero => exact h0
      | succ k => exact h1 k (by simpa using hk)
    · intro H
      exact ⟨H 0 (by simp), fun k hk => H (k + 1) (by simpa using hk)⟩

/-- Computations from `cfgS s`, in terms of triples. -/
theorem comp_iff {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    {h : List (Lbl Y m × Bool)} {W' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} :
    (prim Y lr m).Comp (cfgS s) h W' ↔
      (hw Y m).Admissible (cfgS s) ∧ W' = cfgS (runS lr s h) ∧ OkRun lr s h := by
  rw [comp_cfgS_iff, okRun_iff]

theorem cfgS_injective : Function.Injective
    (cfgS : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y) → Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)) := by
  rintro ⟨i, a, b⟩ ⟨i', a', b'⟩ h
  simp only [cfgS, cfg, Word.mk.injEq, heq_eq_eq, true_and] at h
  obtain ⟨hl, hw⟩ := h
  have hi := congrFun hl 0
  have ha := congrFun hw 0
  have hb := congrFun hw 1
  simp only [Prod.mk.injEq, and_true, true_and] at hi
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha hb
  rw [hi, ha, hb]

/-- `|W|_a` of the configuration of a triple. -/
def lenS (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)) : ℕ := s.2.1.norm + s.2.2.norm

theorem aLen_cfgS (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)) :
    (cfgS s).aLen = lenS s := aLen_cfg _ _ _

/-- The `τ`-rules as signed labels. -/
def tauL (q : (Fin (m + 1) × Y) × Bool) : Lbl Y m × Bool := (Sum.inl q.1, q.2)

theorem step_tauL_fst (q : (Fin (m + 1) × Y) × Bool)
    (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)) :
    (step lr (tauL q) s).1 = q.1.1 := rfl

theorem step_zeta (j : Fin m) (c : Bool) (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)) :
    step lr (Sum.inr j, c) s = (tgtPh ((Sum.inr j : Lbl Y m), c), s.2.1, s.2.2) := by
  simp only [step, ωL_zeta, αR_zeta, mul_one, one_mul]

/-! ### Lemma 2.6 (1), (2) -/

theorem not_ok_zeta_of_pos {j : Fin m} {c : Bool} {i : Fin (m + 1)} {a b : FreeGroup (Y ⊕ Y)}
    (ha : 0 < a.norm) (hb : 0 < b.norm) : ¬ Ok lr (Sum.inr j, c) i a b := by
  intro h
  have := h.locked
  unfold lockedTape at this
  split_ifs at this
  · rw [this, FreeGroup.norm_one] at ha; omega
  · rw [this, FreeGroup.norm_one] at hb; omega

/-- Lemma 2.6(1), one step: if the `a`-length grows at a step, it grows at the next step (if the
two rules are not mutually inverse). -/
theorem lenS_step_lt {θ θ' : Lbl Y m × Bool} {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    (h1 : Ok lr θ s.1 s.2.1 s.2.2)
    (h2 : Ok lr θ' (step lr θ s).1 (step lr θ s).2.1 (step lr θ s).2.2)
    (hred : θ.1 = θ'.1 → θ.2 = θ'.2) (hlt : lenS s < lenS (step lr θ s)) :
    lenS (step lr θ s) < lenS (step lr θ' (step lr θ s)) := by
  obtain ⟨i, a, b⟩ := s
  obtain ⟨⟨k, y⟩ | j, c⟩ := θ
  · simp only [lenS, step, ωL_tau, αR_tau] at hlt h2 ⊢
    set x : (Y ⊕ Y) × Bool := (Sum.inl y, !(c == movesLeft lr k)) with hx
    set z : (Y ⊕ Y) × Bool := (Sum.inr y, c == movesLeft lr k) with hz
    have ca := norm_mul_mk_cases a x
    have cb := norm_mk_mul_cases b z
    have na : (a * FreeGroup.mk [x]).norm = a.norm + 1 := by omega
    have nb : (FreeGroup.mk [z] * b).norm = b.norm + 1 := by omega
    have ta := toWord_mul_mk_of_norm na
    have tb := toWord_mk_mul_of_norm nb
    obtain ⟨⟨k', y'⟩ | j', c'⟩ := θ'
    · have hk : k = k' := h2
      subst hk
      simp only [ωL_tau, αR_tau]
      have hne : ¬ (y' = y ∧ c' = !c) := by
        rintro ⟨rfl, rfl⟩
        have := hred rfl
        cases c <;> simp at this
      have e1 : (a * FreeGroup.mk [x] * FreeGroup.mk [(Sum.inl y', !(c' == movesLeft lr k))]).norm =
          (a * FreeGroup.mk [x]).norm + 1 := by
        simp only [FreeGroup.norm, toWord_mul_mk', ta, List.getLast?_concat]
        rw [ite_eq_right]
        · simp
        · intro e
          simp only [Option.some.injEq, hx, flipLetter, Prod.mk.injEq, Sum.inl.injEq] at e
          apply hne
          refine ⟨e.1.symm, ?_⟩
          have e2 := e.2
          generalize movesLeft lr k = d at e2
          cases c <;> cases c' <;> cases d <;> simp at e2 ⊢
      have e2 : (FreeGroup.mk [(Sum.inr y', c' == movesLeft lr k)] * (FreeGroup.mk [z] * b)).norm =
          (FreeGroup.mk [z] * b).norm + 1 := by
        simp only [FreeGroup.norm, toWord_mk_mul', tb, List.head?_cons]
        rw [ite_eq_right]
        · simp
        · intro e
          simp only [Option.some.injEq, hz, flipLetter, Prod.mk.injEq, Sum.inr.injEq] at e
          apply hne
          refine ⟨e.1.symm, ?_⟩
          have e2 := e.2
          generalize movesLeft lr k = d at e2
          cases c <;> cases c' <;> cases d <;> simp at e2 ⊢
      omega
    · exfalso
      exact not_ok_zeta_of_pos (by omega) (by omega) h2
  · simp only [lenS, step, ωL_zeta, αR_zeta, mul_one, one_mul] at hlt
    omega

/-- Lemma 2.6(1) for every primitive machine, on triples. -/
theorem lenS_lt_of_lt {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    {h : List (Lbl Y m × Bool)} (hok : OkRun lr s h) (hred : FreeGroup.IsReduced h) (k : ℕ)
    (hk : k + 1 < h.length)
    (hlt : lenS (runS lr s (h.take k)) < lenS (runS lr s (h.take (k + 1)))) :
    lenS (runS lr s (h.take (k + 1))) < lenS (runS lr s (h.take (k + 2))) := by
  rw [okRun_iff] at hok
  rw [runS_take_succ s h k (by omega)] at hlt ⊢
  rw [runS_take_succ s h (k + 1) hk, runS_take_succ s h k (by omega)]
  refine lenS_step_lt (hok k (by omega)) ?_ (hred.getElem k hk) hlt
  have := hok (k + 1) hk
  rwa [runS_take_succ s h k (by omega)] at this

/-- Lemma 2.6(2) for every primitive machine, on triples. -/
theorem lenS_le_max {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    {h : List (Lbl Y m × Bool)} (hok : OkRun lr s h) (hred : FreeGroup.IsReduced h) :
    ∀ k ≤ h.length, lenS (runS lr s (h.take k)) ≤ max (lenS s) (lenS (runS lr s h)) := by
  have := le_max_of_increasing (fun k => lenS (runS lr s (h.take k))) h.length
    fun k hk hlt => lenS_lt_of_lt hok hred k hk hlt
  simpa using this

/-! ### Lemma 2.6 (5): the projection argument -/

/-- Identifying both copies `Y₁`, `Y₂` with `Y`. -/
def pr : FreeGroup (Y ⊕ Y) →* FreeGroup Y := FreeGroup.map (Sum.elim id id)

/-- The projection of a configuration: delete the state letters and identify `Y₁`, `Y₂` with `Y`. -/
def prS (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)) : FreeGroup Y :=
  pr s.2.1 * pr s.2.2

theorem pr_map_inl (u : FreeGroup Y) : pr (FreeGroup.map Sum.inl u) = u := by
  simp only [pr, FreeGroup.map.comp, Sum.elim_comp_inl, FreeGroup.map.id]

theorem pr_map_inr (u : FreeGroup Y) : pr (FreeGroup.map Sum.inr u) = u := by
  simp only [pr, FreeGroup.map.comp, Sum.elim_comp_inr, FreeGroup.map.id]

theorem pr_ωL_mul_pr_αR (θ : Lbl Y m × Bool) : pr (ωL lr θ) * pr (αR lr θ) = 1 := by
  obtain ⟨⟨k, y⟩ | j, c⟩ := θ
  · rw [ωL_tau, αR_tau]
    simp only [pr, FreeGroup.map.mk, List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr, id]
    rw [show FreeGroup.mk [(y, !(c == movesLeft lr k))] = (FreeGroup.mk [(y, c == movesLeft lr k)])⁻¹ by
      rw [FreeGroup.inv_mk]; simp [FreeGroup.invRev]]
    exact inv_mul_cancel _
  · rw [ωL_zeta, αR_zeta, _root_.map_one, one_mul]

theorem prS_step (θ : Lbl Y m × Bool) (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)) :
    prS (step lr θ s) = prS s := by
  simp only [prS, step, _root_.map_mul]
  rw [mul_assoc, ← mul_assoc (pr (ωL lr θ)), pr_ωL_mul_pr_αR, one_mul]

/-- No rule changes the projection (the projection argument of 2509.17841, Section 2.3). -/
theorem prS_runS (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y))
    (h : List (Lbl Y m × Bool)) : prS (runS lr s h) = prS s := by
  induction h generalizing s with
  | nil => rfl
  | cons θ h ih => rw [runS_cons, ih, prS_step]

theorem norm_prS_le (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)) :
    (prS s).norm ≤ lenS s :=
  (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add (norm_map_le _ _) (norm_map_le _ _))

theorem map_inl_pr_of_mem {a : FreeGroup (Y ⊕ Y)} (ha : a ∈ wordsOver ((hw Y m).Ys 1)) :
    FreeGroup.map Sum.inl (pr a) = a := by
  rw [mem_wordsOver_iff] at ha
  conv_rhs => rw [← FreeGroup.mk_toWord (x := a)]
  conv_lhs => rw [← FreeGroup.mk_toWord (x := a)]
  simp only [pr, FreeGroup.map.mk, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id a.toWord]
  apply List.map_congr_left
  rintro ⟨q, b⟩ hp
  have hq := ha _ hp
  cases q with
  | inl y => rfl
  | inr y => exact ((by decide : ¬ ((2 : Fin 3) = 1)) hq).elim

theorem map_inr_pr_of_mem {a : FreeGroup (Y ⊕ Y)} (ha : a ∈ wordsOver ((hw Y m).Ys 2)) :
    FreeGroup.map Sum.inr (pr a) = a := by
  rw [mem_wordsOver_iff] at ha
  conv_rhs => rw [← FreeGroup.mk_toWord (x := a)]
  conv_lhs => rw [← FreeGroup.mk_toWord (x := a)]
  simp only [pr, FreeGroup.map.mk, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id a.toWord]
  apply List.map_congr_left
  rintro ⟨q, b⟩ hp
  have hq := ha _ hp
  cases q with
  | inl y => exact ((by decide : ¬ ((1 : Fin 3) = 2)) hq).elim
  | inr y => rfl

theorem norm_pr_of_mem_one {a : FreeGroup (Y ⊕ Y)} (ha : a ∈ wordsOver ((hw Y m).Ys 1)) :
    (pr a).norm = a.norm := by
  conv_rhs => rw [← map_inl_pr_of_mem ha]
  rw [norm_map_of_injective Sum.inl_injective]

theorem norm_pr_of_mem_two {a : FreeGroup (Y ⊕ Y)} (ha : a ∈ wordsOver ((hw Y m).Ys 2)) :
    (pr a).norm = a.norm := by
  conv_rhs => rw [← map_inr_pr_of_mem ha]
  rw [norm_map_of_injective Sum.inr_injective]

/-- Lemma 2.6(5) for every primitive machine, on triples: if one sector of an admissible
configuration is empty, no computation from it makes its `a`-length smaller. -/
theorem lenS_le_of_empty {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    (hs : (hw Y m).Admissible (cfgS s)) (he : s.2.1 = 1 ∨ s.2.2 = 1) (h : List (Lbl Y m × Bool)) :
    lenS s ≤ lenS (runS lr s h) := by
  obtain ⟨ha, hb⟩ := (admissible_cfg_iff _ _ _).1 hs
  have e : lenS s = (prS s).norm := by
    rcases he with h1 | h2
    · simp only [lenS, prS, h1, _root_.map_one, one_mul, FreeGroup.norm_one, zero_add]
      exact (norm_pr_of_mem_two hb).symm
    · simp only [lenS, prS, h2, _root_.map_one, mul_one, FreeGroup.norm_one, add_zero]
      exact (norm_pr_of_mem_one ha).symm
  rw [e, ← prS_runS s h (lr := lr)]
  exact norm_prS_le _

/-! ### Computations with `τ`-rules only -/

/-- A computation with `τ`-rules only stays in one phase; its `QP`-tape is multiplied on the right
and its `PR`-tape on the left by the copies of the history (Lemma 2.3(a)). -/
theorem tau_seg {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    {H : List ((Fin (m + 1) × Y) × Bool)} (hok : OkRun lr s (H.map tauL))
    (hred : FreeGroup.IsReduced (H.map tauL)) :
    (∀ q ∈ H, q.1.1 = s.1) ∧ (runS lr s (H.map tauL)).1 = s.1 ∧
    ((s.2.1)⁻¹ * (runS lr s (H.map tauL)).2.1).toWord =
      H.map (fun q => ((Sum.inl q.1.2 : Y ⊕ Y), !(q.2 == movesLeft lr s.1))) ∧
    ((runS lr s (H.map tauL)).2.2 * (s.2.2)⁻¹).toWord =
      (H.map (fun q => ((Sum.inr q.1.2 : Y ⊕ Y), q.2 == movesLeft lr s.1))).reverse := by
  have hph : (∀ q ∈ H, q.1.1 = s.1) ∧ (runS lr s (H.map tauL)).1 = s.1 := by
    induction H generalizing s with
    | nil => simp
    | cons q H ih =>
      simp only [List.map_cons, okRun_cons] at hok
      have hq : s.1 = q.1.1 := hok.1
      have := ih hok.2 (hred.infix ⟨[tauL q], [], by simp⟩)
      rw [step_tauL_fst] at this
      refine ⟨fun q' hq' => ?_, ?_⟩
      · rcases List.mem_cons.1 hq' with rfl | h
        · exact hq.symm
        · rw [this.1 q' h, hq]
      · simp only [List.map_cons, runS_cons]; rw [this.2, hq]
  refine ⟨hph.1, hph.2, ?_, ?_⟩
  · set L := H.map (fun q => ((Sum.inl q.1.2 : Y ⊕ Y), !(q.2 == movesLeft lr s.1))) with hL
    set u : ℕ → FreeGroup (Y ⊕ Y) := fun k => (runS lr s ((H.map tauL).take k)).2.1 with hu
    have hlen : L.length = (H.map tauL).length := by simp [hL]
    have hstep : ∀ k (hk : k < L.length), u (k + 1) = u k * FreeGroup.mk [L[k]] := by
      intro k hk
      simp only [hu]
      rw [runS_take_succ s _ k (by rw [← hlen]; exact hk)]
      simp only [step, List.getElem_map, tauL, hL]
      rw [ωL_tau, hph.1 _ (List.getElem_mem _)]
    have hLred : FreeGroup.IsReduced L := by
      unfold FreeGroup.IsReduced at hred ⊢
      rw [hL, List.isChain_map]
      rw [List.isChain_map, List.IsChain.iff_mem] at hred
      refine hred.imp ?_
      rintro q q' ⟨hq, hq', hr⟩ e
      simp only [Prod.mk.injEq, Sum.inl.injEq] at e
      have e1 : q.1 = q'.1 := Prod.ext (by rw [hph.1 q hq, hph.1 q' hq']) e
      have := hr (by simp [tauL, e1])
      simp only [tauL] at this
      rw [this]
    have := toWord_inv_mul_of_steps_right u hstep hLred
    rw [hlen] at this
    simp only [hu, List.take_length, List.take_zero, runS_nil] at this
    exact this
  · set L := H.map (fun q => ((Sum.inr q.1.2 : Y ⊕ Y), q.2 == movesLeft lr s.1)) with hL
    set u : ℕ → FreeGroup (Y ⊕ Y) := fun k => (runS lr s ((H.map tauL).take k)).2.2 with hu
    have hlen : L.length = (H.map tauL).length := by simp [hL]
    have hstep : ∀ k (hk : k < L.length), u (k + 1) = FreeGroup.mk [L[k]] * u k := by
      intro k hk
      simp only [hu]
      rw [runS_take_succ s _ k (by rw [← hlen]; exact hk)]
      simp only [step, List.getElem_map, tauL, hL]
      rw [αR_tau, hph.1 _ (List.getElem_mem _)]
    have hLred : FreeGroup.IsReduced L := by
      unfold FreeGroup.IsReduced at hred ⊢
      rw [hL, List.isChain_map]
      rw [List.isChain_map, List.IsChain.iff_mem] at hred
      refine hred.imp ?_
      rintro q q' ⟨hq, hq', hr⟩ e
      simp only [Prod.mk.injEq, Sum.inr.injEq] at e
      have e1 : q.1 = q'.1 := Prod.ext (by rw [hph.1 q hq, hph.1 q' hq']) e
      have := hr (by simp [tauL, e1])
      simp only [tauL] at this
      rw [this]
    have := toWord_mul_inv_of_steps u hstep hLred
    rw [hlen] at this
    simp only [hu, List.take_length, List.take_zero, runS_nil] at this
    exact this

/-- Every list of signed labels either has only `τ`-rules, or has a first connecting rule. -/
theorem split_first_zeta (h : List (Lbl Y m × Bool)) :
    (∃ H : List ((Fin (m + 1) × Y) × Bool), h = H.map tauL) ∨
      ∃ (H : List ((Fin (m + 1) × Y) × Bool)) (j : Fin m) (c : Bool) (rest : List (Lbl Y m × Bool)),
        h = H.map tauL ++ (Sum.inr j, c) :: rest := by
  induction h with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons θ h ih =>
    obtain ⟨p | j, c⟩ := θ
    · rcases ih with ⟨H, rfl⟩ | ⟨H, j, c', rest, rfl⟩
      · exact Or.inl ⟨(p, c) :: H, rfl⟩
      · exact Or.inr ⟨(p, c) :: H, j, c', rest, rfl⟩
    · exact Or.inr ⟨[], j, c, h, rfl⟩

/-- In a reduced computation the subword `ζ_j^{±1} H ζ_j^{∓1}` with `H` made of `τ`-rules does not
occur: the sector locked by `ζ_j` would be empty at both ends of `H`, so `H` would be empty by
Lemma 2.3(a). -/
theorem no_backtrack {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)} {j : Fin m}
    {c : Bool} {H : List ((Fin (m + 1) × Y) × Bool)} {rest : List (Lbl Y m × Bool)}
    (hok : OkRun lr s ((Sum.inr j, c) :: (H.map tauL ++ (Sum.inr j, !c) :: rest)))
    (hred : FreeGroup.IsReduced ((Sum.inr j, c) :: (H.map tauL ++ (Sum.inr j, !c) :: rest))) :
    False := by
  rw [okRun_cons, okRun_append, okRun_cons] at hok
  obtain ⟨h0, hH, h1, -⟩ := hok
  have hHred : FreeGroup.IsReduced (H.map tauL) :=
    hred.infix ⟨[(Sum.inr j, c)], (Sum.inr j, !c) :: rest, by simp⟩
  have hs := tau_seg hH hHred
  have l0 := h0.locked
  have l1 := h1.locked
  rw [step_zeta] at hs l1
  simp only at hs
  have hnil : H = [] := by
    unfold lockedTape at l0 l1
    split_ifs at l0 l1 with hd
    · have := hs.2.2.1
      rw [l1, l0, inv_one, one_mul, FreeGroup.toWord_one] at this
      exact List.map_eq_nil_iff.1 this.symm
    · have := hs.2.2.2
      rw [l1, l0, inv_one, mul_one, FreeGroup.toWord_one] at this
      have := congrArg List.length this
      simp only [List.length_nil, List.length_reverse, List.length_map] at this
      exact List.length_eq_zero_iff.1 this.symm
  subst hnil
  rw [List.map_nil, List.nil_append, FreeGroup.isReduced_cons_cons] at hred
  have := hred.1 rfl
  cases c <;> simp at this

/-- Phases go up after `ζ_j`: a reduced computation whose history starts with `ζ_j` ends in a phase
`> j`. -/
theorem phase_up : ∀ (n : ℕ) {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)} {j : Fin m}
    {h : List (Lbl Y m × Bool)}, h.length ≤ n → OkRun lr s ((Sum.inr j, true) :: h) →
    FreeGroup.IsReduced ((Sum.inr j, true) :: h) →
    (j : ℕ) + 1 ≤ (runS lr s ((Sum.inr j, true) :: h)).1 := by
  intro n
  induction n with
  | zero =>
    intro s j h hn _ _
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)]
    simp [step_zeta, tgtPh]
  | succ n ih =>
    intro s j h hn hok hred
    rcases split_first_zeta h with ⟨H, rfl⟩ | ⟨H, j', c', rest, rfl⟩
    · rw [okRun_cons] at hok
      have hs := tau_seg hok.2 (hred.infix ⟨[(Sum.inr j, true)], [], by simp⟩)
      rw [runS_cons, hs.2.1, step_zeta]
      simp [tgtPh]
    · rw [okRun_cons, okRun_append, okRun_cons] at hok
      obtain ⟨h0, hH, h1, hrest⟩ := hok
      have hHred : FreeGroup.IsReduced (H.map tauL) :=
        hred.infix ⟨[(Sum.inr j, true)], (Sum.inr j', c') :: rest, by simp⟩
      have hs := tau_seg hH hHred
      have hph : (runS lr (step lr (Sum.inr j, true) s) (H.map tauL)).1 = j.succ := by
        rw [hs.2.1, step_zeta]; rfl
      cases c'
      · exfalso
        have hj : j' = j := by
          have := h1.srcPh
          rw [hph] at this
          exact (Fin.succ_injective _ this).symm
        subst hj
        exact no_backtrack (c := true) (by
          rw [okRun_cons, okRun_append, okRun_cons]; exact ⟨h0, hH, h1, hrest⟩) hred
      · have hj : (j' : ℕ) = j + 1 := by
          have := h1.srcPh
          rw [hph] at this
          have := congrArg Fin.val this
          simp only [srcPh, Fin.val_succ, Fin.coe_castSucc] at this
          exact this.symm
        have hlen : rest.length ≤ n := by simp at hn; omega
        have := ih hlen (s := runS lr (step lr (Sum.inr j, true) s) (H.map tauL)) (j := j')
          (by rw [okRun_cons]; exact ⟨h1, hrest⟩)
          (hred.infix ⟨(Sum.inr j, true) :: H.map tauL, [], by simp⟩)
        rw [runS_cons, runS_append]
        omega

/-- Phases go down after `ζ_j⁻¹`: a reduced computation whose history starts with `ζ_j⁻¹` ends in
a phase `≤ j`. -/
theorem phase_down : ∀ (n : ℕ) {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)} {j : Fin m}
    {h : List (Lbl Y m × Bool)}, h.length ≤ n → OkRun lr s ((Sum.inr j, false) :: h) →
    FreeGroup.IsReduced ((Sum.inr j, false) :: h) →
    ((runS lr s ((Sum.inr j, false) :: h)).1 : ℕ) ≤ j := by
  intro n
  induction n with
  | zero =>
    intro s j h hn _ _
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)]
    simp [step_zeta, tgtPh]
  | succ n ih =>
    intro s j h hn hok hred
    rcases split_first_zeta h with ⟨H, rfl⟩ | ⟨H, j', c', rest, rfl⟩
    · rw [okRun_cons] at hok
      have hs := tau_seg hok.2 (hred.infix ⟨[(Sum.inr j, false)], [], by simp⟩)
      rw [runS_cons, hs.2.1, step_zeta]
      simp [tgtPh]
    · rw [okRun_cons, okRun_append, okRun_cons] at hok
      obtain ⟨h0, hH, h1, hrest⟩ := hok
      have hHred : FreeGroup.IsReduced (H.map tauL) :=
        hred.infix ⟨[(Sum.inr j, false)], (Sum.inr j', c') :: rest, by simp⟩
      have hs := tau_seg hH hHred
      have hph : (runS lr (step lr (Sum.inr j, false) s) (H.map tauL)).1 = j.castSucc := by
        rw [hs.2.1, step_zeta]; rfl
      cases c'
      · have hj : (j' : ℕ) + 1 = j := by
          have := h1.srcPh
          rw [hph] at this
          have := congrArg Fin.val this
          simp only [srcPh, Fin.val_succ, Fin.coe_castSucc] at this
          exact this.symm
        have hlen : rest.length ≤ n := by simp at hn; omega
        have := ih hlen (s := runS lr (step lr (Sum.inr j, false) s) (H.map tauL)) (j := j')
          (by rw [okRun_cons]; exact ⟨h1, hrest⟩)
          (hred.infix ⟨(Sum.inr j, false) :: H.map tauL, [], by simp⟩)
        rw [runS_cons, runS_append]
        omega
      · exfalso
        have hj : j' = j := by
          have := h1.srcPh
          rw [hph] at this
          exact (Fin.castSucc_injective _ this).symm
        subst hj
        exact no_backtrack (c := false) (by
          rw [okRun_cons, okRun_append, okRun_cons]; exact ⟨h0, hH, h1, hrest⟩) hred

/-- A reduced computation that ends in the phase where it starts uses `τ`-rules only. -/
theorem tau_only_of_phase_eq {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    {h : List (Lbl Y m × Bool)} (hok : OkRun lr s h) (hred : FreeGroup.IsReduced h)
    (hph : (runS lr s h).1 = s.1) : ∃ H : List ((Fin (m + 1) × Y) × Bool), h = H.map tauL := by
  rcases split_first_zeta h with hH | ⟨H, j, c, rest, rfl⟩
  · exact hH
  · exfalso
    rw [okRun_append] at hok
    have hHred : FreeGroup.IsReduced (H.map tauL) :=
      hred.infix ⟨[], (Sum.inr j, c) :: rest, by simp⟩
    have hs := tau_seg hok.1 hHred
    have h1 := hok.2
    rw [okRun_cons] at h1
    have hsrc := h1.1.srcPh
    rw [hs.2.1] at hsrc
    rw [runS_append] at hph
    have hred' : FreeGroup.IsReduced ((Sum.inr j, c) :: rest) :=
      hred.infix ⟨H.map tauL, [], by simp⟩
    cases c
    · have := phase_down rest.length le_rfl hok.2 hred'
      rw [hph, hsrc] at this
      simp [srcPh] at this
    · have := phase_up rest.length le_rfl hok.2 hred'
      rw [hph, hsrc] at this
      simp [srcPh] at this

/-- Lemma 2.6(4) for every primitive machine, on triples: a reduced computation that starts and
ends in the same phase, with the same tape word in one of the two sectors at both ends, is
empty. -/
theorem eq_nil_of_phase_eq {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    {h : List (Lbl Y m × Bool)} (hok : OkRun lr s h) (hred : FreeGroup.IsReduced h)
    (hph : (runS lr s h).1 = s.1)
    (he : (runS lr s h).2.1 = s.2.1 ∨ (runS lr s h).2.2 = s.2.2) : h = [] := by
  obtain ⟨H, rfl⟩ := tau_only_of_phase_eq hok hred hph
  have hs := tau_seg hok hred
  suffices H = [] by rw [this]; rfl
  rcases he with e | e
  · have := hs.2.2.1
    rw [e, inv_mul_cancel, FreeGroup.toWord_one] at this
    exact List.map_eq_nil_iff.1 this.symm
  · have := hs.2.2.2
    rw [e, mul_inv_cancel, FreeGroup.toWord_one] at this
    have := congrArg List.length this
    simp only [List.length_nil, List.length_reverse, List.length_map] at this
    exact List.length_eq_zero_iff.1 this.symm

/-! ### Lemma 2.6 (3) and Lemma 2.8: the standard computations -/

variable (lr) in
/-- The configuration at the start of phase `i` of the standard computation for `u`: the copy of
`u` in the sector that phase `i` empties, the other sector empty. -/
def good (i : Fin (m + 1)) (u : FreeGroup Y) : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y) :=
  if movesLeft lr i then (i, FreeGroup.map Sum.inl u, 1) else (i, 1, FreeGroup.map Sum.inr u)

variable (lr) in
/-- The configuration at the end of phase `i` of the standard computation for `u`: the copy of
`u` in the sector that phase `i` fills, the other sector empty. -/
def done (i : Fin (m + 1)) (u : FreeGroup Y) : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y) :=
  if movesLeft lr i then (i, 1, FreeGroup.map Sum.inr u) else (i, FreeGroup.map Sum.inl u, 1)

variable (lr) in
/-- The `τ`-labels of phase `i` of the standard computation for `u`: `u` read from right to left
if the phase moves left, from left to right otherwise. -/
def segL (i : Fin (m + 1)) (u : FreeGroup Y) : List ((Fin (m + 1) × Y) × Bool) :=
  (if movesLeft lr i then u.toWord.reverse else u.toWord).map fun p => ((i, p.1), p.2)

variable (lr) in
/-- The history of phase `i` of the standard computation for `u`: the copy of `segL`. -/
def seg (i : Fin (m + 1)) (u : FreeGroup Y) : List (Lbl Y m × Bool) := (segL lr i u).map tauL

theorem length_seg (i : Fin (m + 1)) (u : FreeGroup Y) : (seg lr i u).length = u.norm := by
  unfold seg segL
  split_ifs <;> simp [FreeGroup.norm]

theorem isReduced_seg (i : Fin (m + 1)) (u : FreeGroup Y) : FreeGroup.IsReduced (seg lr i u) := by
  unfold seg segL
  rw [List.map_map]
  have hinj : Function.Injective fun y : Y => (Sum.inl (i, y) : Lbl Y m) :=
    fun a b e => (Prod.ext_iff.1 (Sum.inl_injective e)).2
  split_ifs
  · exact isReduced_map_fst (isReduced_reverse FreeGroup.isReduced_toWord) hinj
  · exact isReduced_map_fst FreeGroup.isReduced_toWord hinj

theorem run_left (i : Fin (m + 1)) (hi : movesLeft lr i = true) (L : List (Y × Bool))
    (a b : FreeGroup (Y ⊕ Y)) :
    OkRun lr (i, a, b) ((L.reverse.map fun p => ((i, p.1), p.2)).map tauL) ∧
    runS lr (i, a, b) ((L.reverse.map fun p => ((i, p.1), p.2)).map tauL) =
      (i, a * (FreeGroup.map Sum.inl (FreeGroup.mk L))⁻¹, FreeGroup.map Sum.inr (FreeGroup.mk L) * b) := by
  induction L with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons x L ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    rw [okRun_append, runS_append, ih.2]
    refine ⟨⟨ih.1, ?_, trivial⟩, ?_⟩
    · rfl
    · simp only [runS_cons, runS_nil, step, tauL, ωL_tau, αR_tau, hi]
      have e1 : ∀ (f : Y → Y ⊕ Y), FreeGroup.map f (FreeGroup.mk (x :: L)) =
          FreeGroup.mk [(f x.1, x.2)] * FreeGroup.map f (FreeGroup.mk L) := by
        intro f
        rw [← List.singleton_append, ← FreeGroup.mul_mk, _root_.map_mul, FreeGroup.map.mk]; rfl
      have e2 : FreeGroup.mk [((Sum.inl x.1 : Y ⊕ Y), !(x.2 == true))] =
          (FreeGroup.mk [(Sum.inl x.1, x.2)])⁻¹ := by
        rw [FreeGroup.inv_mk]; cases x.2 <;> rfl
      have e3 : (x.2 == true) = x.2 := by cases x.2 <;> rfl
      rw [e1, e1, e2, e3, mul_inv_rev, mul_assoc, mul_assoc]
      rfl

theorem run_right (i : Fin (m + 1)) (hi : movesLeft lr i = false) (L : List (Y × Bool))
    (a b : FreeGroup (Y ⊕ Y)) :
    OkRun lr (i, a, b) ((L.map fun p => ((i, p.1), p.2)).map tauL) ∧
    runS lr (i, a, b) ((L.map fun p => ((i, p.1), p.2)).map tauL) =
      (i, a * FreeGroup.map Sum.inl (FreeGroup.mk L), (FreeGroup.map Sum.inr (FreeGroup.mk L))⁻¹ * b) := by
  induction L generalizing a b with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons x L ih =>
    simp only [List.map_cons, okRun_cons, runS_cons]
    have hstep : step lr (tauL ((i, x.1), x.2)) (i, a, b) =
        (i, a * FreeGroup.mk [(Sum.inl x.1, x.2)], (FreeGroup.mk [(Sum.inr x.1, x.2)])⁻¹ * b) := by
      simp only [step, tauL, ωL_tau, αR_tau, hi]
      congr 2 <;> first | (cases x.2 <;> rfl) | (rw [FreeGroup.inv_mk]; cases x.2 <;> rfl)
    rw [hstep]
    refine ⟨⟨rfl, (ih _ _).1⟩, ?_⟩
    rw [(ih _ _).2]
    have e1 : ∀ (f : Y → Y ⊕ Y), FreeGroup.map f (FreeGroup.mk (x :: L)) =
        FreeGroup.mk [(f x.1, x.2)] * FreeGroup.map f (FreeGroup.mk L) := by
      intro f
      rw [← List.singleton_append, ← FreeGroup.mul_mk, _root_.map_mul, FreeGroup.map.mk]; rfl
    rw [e1, e1, mul_inv_rev, mul_assoc, mul_assoc]

/-- Phase `i` of the standard computation: from `good i u` with history `seg i u` to `done i u`. -/
theorem seg_run (i : Fin (m + 1)) (u : FreeGroup Y) :
    OkRun lr (good lr i u) (seg lr i u) ∧ runS lr (good lr i u) (seg lr i u) = done lr i u := by
  unfold good done seg segL
  cases hi : movesLeft lr i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨h1, h2⟩ := run_right i hi u.toWord 1 (FreeGroup.map Sum.inr u)
    rw [FreeGroup.mk_toWord] at h2
    refine ⟨h1, h2.trans ?_⟩
    simp
  · simp only [↓reduceIte]
    obtain ⟨h1, h2⟩ := run_left i hi u.toWord (FreeGroup.map Sum.inl u) 1
    rw [FreeGroup.mk_toWord] at h2
    refine ⟨h1, h2.trans ?_⟩
    simp

theorem movesLeft_succ_fin (j : Fin m) : movesLeft lr j.succ = !movesLeft lr j.castSucc := by
  simp

/-- After phase `j`, the connecting rule `ζ_j` applies and starts phase `j + 1`. -/
theorem ok_zeta_done (j : Fin m) (u : FreeGroup Y) :
    Ok lr (Sum.inr j, true) (done lr j.castSucc u).1 (done lr j.castSucc u).2.1
      (done lr j.castSucc u).2.2 ∧
    step lr (Sum.inr j, true) (done lr j.castSucc u) = good lr j.succ u := by
  have hc : movesLeft lr (j.castSucc : ℕ) = movesLeft lr (j : ℕ) := rfl
  have hs : movesLeft lr (j.succ : ℕ) = !movesLeft lr (j : ℕ) := by simp
  unfold done good
  rw [hc, hs]
  cases hd : movesLeft lr (j : ℕ)
  · refine ⟨⟨rfl, ?_⟩, ?_⟩
    · (unfold lockedTape; rw [hd]) <;> rfl
    · rw [step_zeta] <;> rfl
  · refine ⟨⟨rfl, ?_⟩, ?_⟩
    · (unfold lockedTape; rw [hd]) <;> rfl
    · rw [step_zeta] <;> rfl

variable (lr) in
/-- The history of the standard computation for `u` from phase `i` on: `seg i u`, `ζ_i`,
`seg (i + 1) u`, …, `ζ_{m-1}`, `seg m u`. -/
def hist (u : FreeGroup Y) (i : ℕ) : List (Lbl Y m × Bool) :=
  if h : i < m then seg lr ⟨i, by omega⟩ u ++ (Sum.inr ⟨i, h⟩, true) :: hist u (i + 1)
  else seg lr (Fin.last m) u
termination_by m - i

theorem hist_of_lt (u : FreeGroup Y) {i : ℕ} (h : i < m) :
    hist lr u i = seg lr ⟨i, by omega⟩ u ++ (Sum.inr ⟨i, h⟩, true) :: hist lr u (i + 1) := by
  rw [hist, dif_pos h]

theorem hist_of_ge (u : FreeGroup Y) {i : ℕ} (h : m ≤ i) : hist lr u i = seg lr (Fin.last m) u := by
  rw [hist, dif_neg (by omega)]

/-- The standard computation exists: from `good i u` with history `hist u i` to `done m u`. -/
theorem hist_run (u : FreeGroup Y) : ∀ n i (hi : i + n = m),
    OkRun lr (good lr (⟨i, by omega⟩ : Fin (m + 1)) u) (hist (m := m) lr u i) ∧
    runS lr (good lr (⟨i, by omega⟩ : Fin (m + 1)) u) (hist (m := m) lr u i) =
      done lr (Fin.last m) u := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have hm : i = m := by omega
    subst hm
    rw [hist_of_ge u le_rfl]
    exact seg_run (Fin.last i) u
  | succ n ih =>
    intro i hi
    rw [hist_of_lt u (by omega), okRun_append, runS_append]
    obtain ⟨h1, h2⟩ := seg_run (lr := lr) (⟨i, by omega⟩ : Fin (m + 1)) u
    have hz := ok_zeta_done (lr := lr) (⟨i, by omega⟩ : Fin m) u
    have e : (Fin.castSucc (⟨i, by omega⟩ : Fin m)) = (⟨i, by omega⟩ : Fin (m + 1)) := rfl
    rw [e] at hz
    obtain ⟨ih1, ih2⟩ := ih (i + 1) (by omega)
    have e' : (Fin.succ (⟨i, by omega⟩ : Fin m)) = (⟨i + 1, by omega⟩ : Fin (m + 1)) := rfl
    rw [e'] at hz
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · rw [h2, okRun_cons, hz.2]; exact ⟨hz.1, ih1⟩
    · rw [h2, runS_cons, hz.2, ih2]

theorem length_hist (u : FreeGroup Y) : ∀ n i, i + n = m →
    (hist (m := m) lr u i).length = (n + 1) * u.norm + n := by
  intro n
  induction n with
  | zero =>
    intro i hi
    rw [hist_of_ge u (by omega), length_seg]; ring
  | succ n ih =>
    intro i hi
    rw [hist_of_lt u (by omega), List.length_append, List.length_cons, length_seg,
      ih (i + 1) (by omega)]
    ring

/-- Within one phase, a reduced computation from `good i u` that empties the sector of phase `i`
is phase `i` of the standard computation. -/
theorem tau_seg_good {i : Fin (m + 1)} {u : FreeGroup Y} {H : List ((Fin (m + 1) × Y) × Bool)}
    (hok : OkRun lr (good lr i u) (H.map tauL)) (hred : FreeGroup.IsReduced (H.map tauL))
    (hsrc : lockedTape (lr := lr) i (runS lr (good lr i u) (H.map tauL)).2.1
      (runS lr (good lr i u) (H.map tauL)).2.2 = 1) :
    H.map tauL = seg lr i u := by
  have hs := tau_seg hok hred
  have hs' := tau_seg (seg_run (lr := lr) i u).1 (isReduced_seg i u)
  have hgood : (good lr i u).1 = i := by unfold good; split_ifs <;> rfl
  rw [hgood] at hs hs'
  rw [show (segL lr i u).map tauL = seg lr i u from rfl, (seg_run i u).2] at hs'
  have hall : ∀ q ∈ segL lr i u, q.1.1 = i := hs'.1
  suffices H = segL lr i u by rw [this]; rfl
  have recover : ∀ (K : List ((Fin (m + 1) × Y) × Bool)), (∀ q ∈ K, q.1.1 = i) →
      ∀ (g : (Y ⊕ Y) × Bool → (Fin (m + 1) × Y) × Bool) (f : (Fin (m + 1) × Y) × Bool → (Y ⊕ Y) × Bool),
      (∀ q, q.1.1 = i → g (f q) = q) → (K.map f).map g = K := by
    intro K hK g f hgf
    rw [List.map_map]
    conv_rhs => rw [← List.map_id K]
    exact List.map_congr_left fun q hq => hgf q (hK q hq)
  unfold lockedTape at hsrc
  unfold done at hs'
  unfold good at hs hs' hsrc
  cases hd : movesLeft lr i
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hsrc hs hs'
    have e1 := hs.2.2.2
    have e2 := hs'.2.2.2
    rw [hsrc, e2] at e1
    have e3 := (List.reverse_injective e1).symm
    let g : (Y ⊕ Y) × Bool → (Fin (m + 1) × Y) × Bool := fun r => ((i, Sum.elim id id r.1), r.2 == false)
    have hgf : ∀ q : (Fin (m + 1) × Y) × Bool, q.1.1 = i →
        g ((Sum.inr q.1.2 : Y ⊕ Y), q.2 == false) = q := by
      rintro ⟨⟨k, y⟩, c⟩ hk
      simp only at hk; subst hk
      simp only [g, Sum.elim_inr, id]
      cases c <;> rfl
    have := congrArg (List.map g) e3
    rwa [recover H hs.1 g _ hgf, recover _ hall g _ hgf] at this
  · simp only [hd, ↓reduceIte] at hsrc hs hs'
    have e1 := hs.2.2.1
    have e2 := hs'.2.2.1
    rw [hsrc, e2] at e1
    replace e1 := e1.symm
    let g : (Y ⊕ Y) × Bool → (Fin (m + 1) × Y) × Bool :=
      fun r => ((i, Sum.elim id id r.1), (!r.2) == true)
    have hgf : ∀ q : (Fin (m + 1) × Y) × Bool, q.1.1 = i →
        g ((Sum.inl q.1.2 : Y ⊕ Y), !(q.2 == true)) = q := by
      rintro ⟨⟨k, y⟩, c⟩ hk
      simp only at hk; subst hk
      simp only [g, Sum.elim_inl, id]
      cases c <;> rfl
    have := congrArg (List.map g) e1
    rwa [recover H hs.1 g _ hgf, recover _ hall g _ hgf] at this

theorem done_injective {i : Fin (m + 1)} {u v : FreeGroup Y} (h : done lr i u = done lr i v) :
    u = v := by
  unfold done at h
  split_ifs at h
  · exact FreeGroup.map_injective Sum.inr_injective (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2
  · exact FreeGroup.map_injective Sum.inl_injective (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1

/-- Uniqueness of the standard computation: a reduced computation from `good i u` to `done m v`
has `u = v` and history `hist u i`. -/
theorem hist_unique : ∀ n i (hi : i + n = m) {u v : FreeGroup Y} {h : List (Lbl Y m × Bool)},
    OkRun lr (good lr (⟨i, by omega⟩ : Fin (m + 1)) u) h → FreeGroup.IsReduced h →
    runS lr (good lr (⟨i, by omega⟩ : Fin (m + 1)) u) h = done lr (Fin.last m) v →
    h = hist lr u i ∧ u = v := by
  intro n
  induction n with
  | zero =>
    intro i hi u v h hok hred hend
    have hm : i = m := by omega
    subst hm
    have hph : (runS lr (good lr (⟨i, by omega⟩ : Fin (i + 1)) u) h).1 =
        (good lr (⟨i, by omega⟩ : Fin (i + 1)) u).1 := by
      rw [hend]; unfold done good; split_ifs <;> rfl
    obtain ⟨H, rfl⟩ := tau_only_of_phase_eq hok hred hph
    have hsrc : lockedTape (lr := lr) i
        (runS lr (good lr (⟨i, by omega⟩ : Fin (i + 1)) u) (H.map tauL)).2.1
        (runS lr (good lr (⟨i, by omega⟩ : Fin (i + 1)) u) (H.map tauL)).2.2 = 1 := by
      rw [hend]; unfold lockedTape done
      simp only [Fin.val_last]
      split_ifs <;> rfl
    have e := tau_seg_good hok hred hsrc
    rw [e, hist_of_ge u le_rfl]
    refine ⟨rfl, ?_⟩
    rw [e, (seg_run _ u).2] at hend
    exact done_injective hend
  | succ n ih =>
    intro i hi u v h hok hred hend
    have him : i < m := by omega
    rcases split_first_zeta h with ⟨H, rfl⟩ | ⟨H, j, c, rest, rfl⟩
    · exfalso
      have hs := tau_seg hok hred
      have := congrArg (fun s => (s.1 : ℕ)) hend
      simp only [hs.2.1] at this
      unfold good done at this
      split_ifs at this <;> simp at this <;> omega
    · rw [okRun_append, okRun_cons] at hok
      obtain ⟨hH, h1, hrest⟩ := hok
      have hHred : FreeGroup.IsReduced (H.map tauL) := hred.infix ⟨[], (Sum.inr j, c) :: rest, by simp⟩
      have hs := tau_seg hH hHred
      have hgood : (good lr (⟨i, by omega⟩ : Fin (m + 1)) u).1 = ⟨i, by omega⟩ := by
        unfold good; split_ifs <;> rfl
      have hsrc := h1.srcPh
      rw [hs.2.1, hgood] at hsrc
      have hred' : FreeGroup.IsReduced ((Sum.inr j, c) :: rest) := hred.infix ⟨H.map tauL, [], by simp⟩
      cases c
      · exfalso
        have := phase_down rest.length le_rfl (by rw [okRun_cons]; exact ⟨h1, hrest⟩) hred'
        rw [← runS_append, hend] at this
        unfold done at this
        have hj := congrArg Fin.val hsrc
        simp only [srcPh, Fin.val_succ] at hj
        split_ifs at this <;> simp at this <;> omega
      · have hj : j = ⟨i, him⟩ := by
          have := congrArg Fin.val hsrc
          simp only [srcPh, Fin.coe_castSucc] at this
          exact Fin.ext this.symm
        subst hj
        have hl := h1.locked
        have e := tau_seg_good hH hHred (by rw [hsrc]; exact hl)
        rw [e] at h1 hrest hend ⊢
        rw [(seg_run _ u).2] at h1 hrest
        have hz := ok_zeta_done (lr := lr) (⟨i, by omega⟩ : Fin m) u
        have e' : (Fin.succ (⟨i, by omega⟩ : Fin m)) = (⟨i + 1, by omega⟩ : Fin (m + 1)) := rfl
        have ec : (Fin.castSucc (⟨i, him⟩ : Fin m)) = (⟨i, by omega⟩ : Fin (m + 1)) := rfl
        rw [e', ec] at hz
        rw [runS_append, (seg_run _ u).2, runS_cons, hz.2] at hend
        rw [hz.2] at hrest
        obtain ⟨hr, huv⟩ := ih (i + 1) (by omega) hrest (hred'.infix ⟨[(Sum.inr ⟨i, him⟩, true)], [], by simp⟩) hend
        refine ⟨?_, huv⟩
        rw [hist_of_lt u (by omega), hr]

theorem lenS_good (i : Fin (m + 1)) (u : FreeGroup Y) : lenS (good lr i u) = u.norm := by
  unfold good lenS; split_ifs <;>
    simp [norm_map_of_injective Sum.inl_injective, norm_map_of_injective Sum.inr_injective]

theorem lenS_done (i : Fin (m + 1)) (u : FreeGroup Y) : lenS (done lr i u) = u.norm := by
  unfold done lenS; split_ifs <;>
    simp [norm_map_of_injective Sum.inl_injective, norm_map_of_injective Sum.inr_injective]

theorem prS_good (i : Fin (m + 1)) (u : FreeGroup Y) : prS (good lr i u) = u := by
  unfold good prS; split_ifs <;> simp [pr_map_inl, pr_map_inr]

/-- **Lemma 2.6(3) and Lemma 2.8 of 2509.17841**, for every primitive machine (`m + 1` phases):
a reduced computation in the standard base from the configuration with the copy of `u` in the
sector emptied by phase `0` (and the other sector empty) to the configuration in phase `m` with the
copy of `v` in the sector filled by phase `m` (and the other sector empty) has `u = v`,
`|W_i|_a = ‖u‖` for all `i`, length `(m + 1)‖u‖ + m`, and history `hist u 0`. -/
theorem standard_comp {u v : FreeGroup Y} {h : List (Lbl Y m × Bool)}
    (c : (prim Y lr m).ReducedComp (cfgS (good lr 0 u)) h (cfgS (done lr (Fin.last m) v))) :
    u = v ∧ h = hist lr u 0 ∧ h.length = (m + 1) * u.norm + m ∧
    ∀ k ≤ h.length, ((prim Y lr m).run (cfgS (good lr 0 u)) (h.take k)).aLen = u.norm := by
  obtain ⟨hadm, hW, hok⟩ := comp_iff.1 c.1
  have hend := (cfgS_injective hW).symm
  obtain ⟨hh, huv⟩ := hist_unique (lr := lr) (m := m) m 0 (by omega) hok c.2 hend
  refine ⟨huv, hh, ?_, ?_⟩
  · rw [hh, length_hist (lr := lr) (m := m) u m 0 (by omega)]
  · intro k hk
    rw [run_take_cfgS, aLen_cfgS]
    apply le_antisymm
    · have := lenS_le_max hok c.2 k hk
      rwa [hend, lenS_good, lenS_done, ← huv, max_self] at this
    · have := norm_prS_le (runS lr (good lr 0 u) (h.take k))
      rwa [prS_runS, prS_good] at this

/-- The remark after Lemmas 2.6 and 2.8 of 2509.17841: for every `u ∈ F(Y)` there is a reduced
computation of the form of Lemma 2.6(3) (resp. Lemma 2.8), with history `hist u 0`. -/
theorem exists_standard_comp (u : FreeGroup Y) :
    (prim Y lr m).ReducedComp (cfgS (good lr 0 u)) (hist lr u 0) (cfgS (done lr (Fin.last m) u)) := by
  obtain ⟨h1, h2⟩ := hist_run (lr := lr) (m := m) u m 0 (by omega)
  have e0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
  rw [e0] at h1 h2
  have hadm : (hw Y m).Admissible (cfgS (good lr 0 u)) := by
    rw [cfgS, admissible_cfg_iff]
    unfold good
    have hl : FreeGroup.map Sum.inl u ∈ wordsOver ((hw Y m).Ys 1) := by
      rw [mem_wordsOver_iff, toWord_map_of_injective Sum.inl_injective]
      intro p hp
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
      rfl
    have hr : FreeGroup.map Sum.inr u ∈ wordsOver ((hw Y m).Ys 2) := by
      rw [mem_wordsOver_iff, toWord_map_of_injective Sum.inr_injective]
      intro p hp
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
      rfl
    split_ifs
    · exact ⟨hl, one_mem _⟩
    · exact ⟨one_mem _, hr⟩
  have c : (prim Y lr m).Comp (cfgS (good lr 0 u)) (hist lr u 0) (cfgS (done lr (Fin.last m) u)) :=
    comp_iff.2 ⟨hadm, by rw [h2], h1⟩
  -- the history is reduced: reduce it and use uniqueness
  classical
  have cr := c.reduce
  obtain ⟨hh, -⟩ := hist_unique (lr := lr) (m := m) m 0 (by omega) (comp_iff.1 cr.1).2.2 cr.2
    (cfgS_injective (comp_iff.1 cr.1).2.1).symm
  refine ⟨c, ?_⟩
  have := cr.2
  rwa [hh] at this

end Primitive

end SMachineEmulation
