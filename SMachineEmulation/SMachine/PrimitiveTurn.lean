/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.PrimitiveStd
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases

/-!
# Primitive machines in the bases `QPP⁻¹Q⁻¹` and `R⁻¹P⁻¹PR`: Lemma 2.7

Reduced computations of the primitive machines `prim Y lr m` (so of `LR(Y)`, `RL(Y)`, `LR_k(Y)`,
`RL_k(Y)`) starting from `q_j p_j u p_j⁻¹ q_j⁻¹` (base `QPP⁻¹Q⁻¹`, word `wQ j 1 u 1`) or from
`r_j⁻¹ p_j⁻¹ u p_j r_j` (base `R⁻¹P⁻¹PR`, word `wR j 1 u 1`); 2509.17841, Lemma 2.7.

On such words a rule multiplies the outer sectors (`QP`, resp. `PR`, and their inverses) like the
same sector of the standard base, and conjugates the middle sector by the letter it would put into
the other sector. A connecting rule applies only if it locks the outer sector and the outer
sectors are empty: it cannot lock the middle sector, which is never empty.

* The `a`-lengths are nondecreasing (`lemma_2_7`, first part): this is the first claim of the
  paper and holds for all primitive machines and both bases.
* The second claim of the paper, that all state letters of `W_t` keep the index `j`, is false as
  printed: for `LR(Y)` with base `QPP⁻¹Q⁻¹` the connecting rule `ζ` (which locks the `QP`-sector)
  applies to `q₁ p₁ u p₁⁻¹ q₁⁻¹` and gives `q₂ p₂ u p₂⁻¹ q₂⁻¹` (`LR.lemma_2_7_index_false`,
  `zeta_turn_comp`); the same happens for `RL(Y)` with base `R⁻¹P⁻¹PR`, and for `LR_k(Y)`,
  `RL_k(Y)` (`k ≥ 2`) with both bases.
* What is true (`lemma_2_7`, second part): either all words of the computation have the phase `j`,
  or the history is a connecting rule that locks the outer sector followed by `τ`-rules, and the
  words after the first all have the adjacent phase. Hence the index claim holds whenever no
  connecting rule adjacent to phase `j` locks the outer sector (`lemma_2_7_index`); for instance
  for `LR(Y)` with base `R⁻¹P⁻¹PR` (`LR.lemma_2_7_R`) and for `RL(Y)` with base `QPP⁻¹Q⁻¹`
  (`RL.lemma_2_7_Q`).
-/

namespace SMachineEmulation

namespace Primitive

open FreeGroup

universe u

variable {Y : Type u} [Finite Y] [DecidableEq Y] {lr : Bool} {m : ℕ}

/-! ### The words -/

/-- The word `q_i a p_i b p_i⁻¹ c q_i⁻¹`, base `QPP⁻¹Q⁻¹`. -/
def wQ (i : Fin (m + 1)) (a b c : FreeGroup (Y ⊕ Y)) : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y) :=
  ⟨3, ![((0, i), true), ((1, i), true), ((1, i), false), ((0, i), false)], ![a, b, c]⟩

/-- The word `r_i⁻¹ a p_i⁻¹ b p_i c r_i`, base `R⁻¹P⁻¹PR`. -/
def wR (i : Fin (m + 1)) (a b c : FreeGroup (Y ⊕ Y)) : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y) :=
  ⟨3, ![((2, i), false), ((1, i), false), ((1, i), true), ((2, i), true)], ![a, b, c]⟩

theorem apply_wQ (θ : Lbl Y m × Bool) (i : Fin (m + 1)) (a b c : FreeGroup (Y ⊕ Y)) :
    ((prim Y lr m).rl θ).apply (wQ i a b c) =
      wQ (tgtPh θ) (a * ωL lr θ) (αR lr θ * b * (αR lr θ)⁻¹) ((ωL lr θ)⁻¹ * c) := by
  simp only [Rule.apply, wQ, Word.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · fin_cases j <;> simp [Rule.move, rl_tgt]
  · fin_cases j
    · show ((prim Y lr m).rl θ).α 1 * a * ((prim Y lr m).rl θ).ω 1 = a * ωL lr θ
      rw [rl_α_one, one_mul]; rfl
    · show ((prim Y lr m).rl θ).α 2 * b * (((prim Y lr m).rl θ).α 2)⁻¹ =
        αR lr θ * b * (αR lr θ)⁻¹
      rfl
    · show (((prim Y lr m).rl θ).ω 1)⁻¹ * c * (((prim Y lr m).rl θ).α 1)⁻¹ = (ωL lr θ)⁻¹ * c
      rw [rl_α_one, inv_one, mul_one]; rfl

theorem apply_wR (θ : Lbl Y m × Bool) (i : Fin (m + 1)) (a b c : FreeGroup (Y ⊕ Y)) :
    ((prim Y lr m).rl θ).apply (wR i a b c) =
      wR (tgtPh θ) (a * (αR lr θ)⁻¹) ((ωL lr θ)⁻¹ * b * ωL lr θ) (αR lr θ * c) := by
  simp only [Rule.apply, wR, Word.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · fin_cases j <;> simp [Rule.move, rl_tgt]
  · fin_cases j
    · show (((prim Y lr m).rl θ).ω 2)⁻¹ * a * (((prim Y lr m).rl θ).α 2)⁻¹ = a * (αR lr θ)⁻¹
      rw [rl_ω_two, inv_one, one_mul]; rfl
    · show (((prim Y lr m).rl θ).ω 1)⁻¹ * b * ((prim Y lr m).rl θ).ω 1 =
        (ωL lr θ)⁻¹ * b * ωL lr θ
      rfl
    · show ((prim Y lr m).rl θ).α 2 * c * ((prim Y lr m).rl θ).ω 2 = αR lr θ * c
      rw [rl_ω_two, mul_one]; rfl

theorem admissible_wQ {i : Fin (m + 1)} {a b c : FreeGroup (Y ⊕ Y)}
    (h : (hw Y m).Admissible (wQ i a b c)) :
    a ∈ wordsOver ((hw Y m).Ys 1) ∧ b ∈ wordsOver ((hw Y m).Ys 2) ∧ b ≠ 1 ∧
      c ∈ wordsOver ((hw Y m).Ys 1) := by
  have h0 : (hw Y m).IsSector ((0, i), true) a ((1, i), true) := h ⟨0, Nat.zero_lt_succ _⟩
  have h1 : (hw Y m).IsSector ((1, i), true) b ((1, i), false) := h ⟨1, Nat.one_lt_succ_succ _⟩
  have h2 : (hw Y m).IsSector ((1, i), false) c ((0, i), false) := h ⟨2, Nat.lt_succ_self 2⟩
  refine ⟨h0.mem, h1.mem, ?_, h2.mem⟩
  cases h1 with
  | right hw1 _ _ => exact hw1

theorem admissible_wR {i : Fin (m + 1)} {a b c : FreeGroup (Y ⊕ Y)}
    (h : (hw Y m).Admissible (wR i a b c)) :
    a ∈ wordsOver ((hw Y m).Ys 2) ∧ b ∈ wordsOver ((hw Y m).Ys 1) ∧ b ≠ 1 ∧
      c ∈ wordsOver ((hw Y m).Ys 2) := by
  have h0 : (hw Y m).IsSector ((2, i), false) a ((1, i), false) := h ⟨0, Nat.zero_lt_succ _⟩
  have h1 : (hw Y m).IsSector ((1, i), false) b ((1, i), true) := h ⟨1, Nat.one_lt_succ_succ _⟩
  have h2 : (hw Y m).IsSector ((1, i), true) c ((2, i), true) := h ⟨2, Nat.lt_succ_self 2⟩
  refine ⟨h0.mem, h1.mem, ?_, h2.mem⟩
  cases h1 with
  | left hw1 _ _ => exact hw1

theorem admissible_wQ_of {i : Fin (m + 1)} {a b c : FreeGroup (Y ⊕ Y)}
    (ha : a ∈ wordsOver ((hw Y m).Ys 1)) (hb : b ∈ wordsOver ((hw Y m).Ys 2)) (hb1 : b ≠ 1)
    (hc : c ∈ wordsOver ((hw Y m).Ys 1)) : (hw Y m).Admissible (wQ i a b c) := by
  rintro ⟨j, hj⟩
  change j < 3 at hj
  interval_cases j
  · exact Hardware.IsSector.pos (q := (0, i)) (q' := (1, i)) (by decide : (1 : Fin 3) = 0 + 1)
      (Or.inr (by decide : (0 : Fin 3) ≠ Fin.last 2)) ha
  · exact Hardware.IsSector.right (q := (1, i)) hb1
      (Or.inr (by decide : (1 : Fin 3) ≠ Fin.last 2)) hb
  · exact Hardware.IsSector.neg (q := (0, i)) (q' := (1, i)) (by decide : (1 : Fin 3) = 0 + 1)
      (Or.inr (by decide : (0 : Fin 3) ≠ Fin.last 2)) hc

theorem admissible_wR_of {i : Fin (m + 1)} {a b c : FreeGroup (Y ⊕ Y)}
    (ha : a ∈ wordsOver ((hw Y m).Ys 2)) (hb : b ∈ wordsOver ((hw Y m).Ys 1)) (hb1 : b ≠ 1)
    (hc : c ∈ wordsOver ((hw Y m).Ys 2)) : (hw Y m).Admissible (wR i a b c) := by
  rintro ⟨j, hj⟩
  change j < 3 at hj
  interval_cases j
  · exact Hardware.IsSector.neg (q := (1, i)) (q' := (2, i)) (by decide : (2 : Fin 3) = 1 + 1)
      (Or.inr (by decide : (1 : Fin 3) ≠ Fin.last 2)) ha
  · exact Hardware.IsSector.left (q := (1, i)) hb1
      (Or.inr (by decide : (1 : Fin 3) ≠ 0)) hb
  · exact Hardware.IsSector.pos (q := (1, i)) (q' := (2, i)) (by decide : (2 : Fin 3) = 1 + 1)
      (Or.inr (by decide : (1 : Fin 3) ≠ Fin.last 2)) hc

/-! ### Runs on triples `(phase, outer tape, middle tape)` -/

/-- Triples `(phase, outer tape, middle tape)`. -/
abbrev Tri (Y : Type u) (m : ℕ) := Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)

/-- The word of a triple: `q a p b p⁻¹ a⁻¹ q⁻¹` (`bq = true`) or `r⁻¹ a⁻¹ p⁻¹ b p a r`
(`bq = false`), with `a` the outer and `b` the middle tape. -/
def tw : Bool → Tri Y m → Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)
  | true, s => wQ s.1 s.2.1 s.2.2 (s.2.1)⁻¹
  | false, s => wR s.1 (s.2.1)⁻¹ s.2.2 s.2.1

variable (lr) in
/-- One step on triples. -/
def tstep : Bool → Lbl Y m × Bool → Tri Y m → Tri Y m
  | true, θ, s => (tgtPh θ, s.2.1 * ωL lr θ, αR lr θ * s.2.2 * (αR lr θ)⁻¹)
  | false, θ, s => (tgtPh θ, αR lr θ * s.2.1, (ωL lr θ)⁻¹ * s.2.2 * ωL lr θ)

variable (lr) in
/-- The triple reached after the rules of `h`. -/
def trun (bq : Bool) (s : Tri Y m) (h : List (Lbl Y m × Bool)) : Tri Y m :=
  h.foldl (fun s θ => tstep lr bq θ s) s

@[simp] theorem trun_nil (bq : Bool) (s : Tri Y m) : trun lr bq s [] = s := rfl

@[simp] theorem trun_cons (bq : Bool) (s : Tri Y m) (θ : Lbl Y m × Bool)
    (h : List (Lbl Y m × Bool)) : trun lr bq s (θ :: h) = trun lr bq (tstep lr bq θ s) h := rfl

theorem trun_append (bq : Bool) (s : Tri Y m) (h h' : List (Lbl Y m × Bool)) :
    trun lr bq s (h ++ h') = trun lr bq (trun lr bq s h) h' := by
  simp [trun, List.foldl_append]

theorem tstep_zeta (bq : Bool) (j : Fin m) (c : Bool) (s : Tri Y m) :
    tstep lr bq (Sum.inr j, c) s = (tgtPh ((Sum.inr j : Lbl Y m), c), s.2.1, s.2.2) := by
  cases bq <;> simp only [tstep, αR_zeta, ωL_zeta, inv_one, one_mul, mul_one]

theorem apply_tw (bq : Bool) (θ : Lbl Y m × Bool) (s : Tri Y m) :
    ((prim Y lr m).rl θ).apply (tw bq s) = tw bq (tstep lr bq θ s) := by
  cases bq
  · show ((prim Y lr m).rl θ).apply (wR s.1 (s.2.1)⁻¹ s.2.2 s.2.1) =
      wR (tgtPh θ) (αR lr θ * s.2.1)⁻¹ ((ωL lr θ)⁻¹ * s.2.2 * ωL lr θ) (αR lr θ * s.2.1)
    rw [apply_wR, mul_inv_rev]
  · show ((prim Y lr m).rl θ).apply (wQ s.1 s.2.1 s.2.2 (s.2.1)⁻¹) =
      wQ (tgtPh θ) (s.2.1 * ωL lr θ) (αR lr θ * s.2.2 * (αR lr θ)⁻¹) (s.2.1 * ωL lr θ)⁻¹
    rw [apply_wQ, mul_inv_rev]

theorem run_tw (bq : Bool) (s : Tri Y m) (h : List (Lbl Y m × Bool)) :
    (prim Y lr m).run (tw bq s) h = tw bq (trun lr bq s h) := by
  induction h generalizing s with
  | nil => rfl
  | cons θ h ih => rw [SMachine.run_cons, apply_tw, ih]; rfl

/-- All state letters of `tw bq s` have the index (phase) `s.1`. -/
theorem tw_phase (bq : Bool) (s : Tri Y m) (n : Fin ((tw bq s).s + 1)) :
    ((tw bq s).l n).1.2 = s.1 := by
  obtain ⟨n, hn⟩ := n
  cases bq <;> (change n < 4 at hn; interval_cases n <;> rfl)

theorem phase_of_eq {W : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} {bq : Bool} {s : Tri Y m}
    (e : W = tw bq s) (n : Fin (W.s + 1)) : (W.l n).1.2 = s.1 := by
  subst e; exact tw_phase bq s n

/-- `|W|_a = 2 ‖outer‖ + ‖middle‖`. -/
def tlen (s : Tri Y m) : ℕ := 2 * s.2.1.norm + s.2.2.norm

theorem aLen_tw (bq : Bool) (s : Tri Y m) : (tw bq s).aLen = tlen s := by
  unfold tlen
  cases bq
  · show (∑ j : Fin 3, (![(s.2.1)⁻¹, s.2.2, s.2.1] j).norm) = _
    rw [Fin.sum_univ_three]
    show (s.2.1)⁻¹.norm + s.2.2.norm + s.2.1.norm = _
    rw [FreeGroup.norm_inv_eq]; omega
  · show (∑ j : Fin 3, (![s.2.1, s.2.2, (s.2.1)⁻¹] j).norm) = _
    rw [Fin.sum_univ_three]
    show s.2.1.norm + s.2.2.norm + (s.2.1)⁻¹.norm = _
    rw [FreeGroup.norm_inv_eq]; omega

/-! ### When a rule applies -/

variable (lr) in
/-- When a signed rule applies to `tw bq s` (`admits_tw`): the phase is its source phase, and a
connecting rule must lock the outer sector, which must be empty. -/
def TOk (bq : Bool) : Lbl Y m × Bool → Tri Y m → Prop
  | (Sum.inl p, _), s => s.1 = p.1
  | (Sum.inr j, c), s => s.1 = srcPh ((Sum.inr j : Lbl Y m), c) ∧ movesLeft lr j = bq ∧ s.2.1 = 1

theorem admits_tw (bq : Bool) (θ : Lbl Y m × Bool) {s : Tri Y m}
    (hadm : (hw Y m).Admissible (tw bq s)) :
    ((prim Y lr m).rl θ).Admits (tw bq s) ↔ TOk lr bq θ s := by
  obtain ⟨i, o, b⟩ := s
  have hsrc : (∀ j, ((tw bq (i, o, b)).l j).1 =
      ((prim Y lr m).rl θ).src ((prim Y lr m).part ((tw bq (i, o, b)).l j).1)) ↔
      i = srcPh θ := by
    constructor
    · intro h
      have := h 0
      rw [rl_src] at this
      have := (Prod.ext_iff.1 this).2
      rwa [tw_phase] at this
    · intro h j
      rw [rl_src]
      exact Prod.ext rfl ((tw_phase bq (i, o, b) j).trans h)
  have hw3 : ∀ P : Set (Y ⊕ Y), (∀ j, (tw bq (i, o, b)).w j ∈ wordsOver P) ↔
      o ∈ wordsOver P ∧ b ∈ wordsOver P := by
    intro P
    cases bq
    · show (∀ j : Fin 3, (![o⁻¹, b, o] : Fin 3 → FreeGroup (Y ⊕ Y)) j ∈ wordsOver P) ↔ _
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, inv_mem_iff]
      tauto
    · show (∀ j : Fin 3, (![o, b, o⁻¹] : Fin 3 → FreeGroup (Y ⊕ Y)) j ∈ wordsOver P) ↔ _
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, inv_mem_iff]
      tauto
  have hmem : o ∈ wordsOver ((hw Y m).Ys (if bq then 1 else 2)) ∧
      b ∈ wordsOver ((hw Y m).Ys (if bq then 2 else 1)) ∧ b ≠ 1 := by
    cases bq
    · obtain ⟨-, h1, h2, h3⟩ := admissible_wR hadm
      exact ⟨h3, h1, h2⟩
    · obtain ⟨h0, h1, h2, -⟩ := admissible_wQ hadm
      exact ⟨h0, h1, h2⟩
  obtain ⟨ho, hb, hb1⟩ := hmem
  unfold Rule.Admits
  rw [hsrc, hw3]
  obtain ⟨⟨k, y⟩ | j, c⟩ := θ
  · rw [rl_dom_tau]
    simp only [mem_wordsOver_univ, and_true]
    exact ⟨fun h => h.2, fun h => ⟨hadm, h⟩⟩
  · rw [rl_dom_zeta]
    have key : (o ∈ wordsOver {x | (hw Y m).sec x ≠ srcSec lr j} ∧
        b ∈ wordsOver {x | (hw Y m).sec x ≠ srcSec lr j}) ↔ movesLeft lr j = bq ∧ o = 1 := by
      unfold srcSec
      cases hd : movesLeft lr j <;> cases bq
      · -- the outer sector `PR` is locked
        simp only [Bool.false_eq_true, ↓reduceIte] at ho hb ⊢
        constructor
        · rintro ⟨h, -⟩
          refine ⟨trivial, eq_one_of_mem_disjoint ?_ h ho⟩
          rw [Set.disjoint_left]; intro x hx hx'; exact hx hx'
        · rintro ⟨-, rfl⟩
          refine ⟨one_mem _, mem_wordsOver_of_subset ?_ hb⟩
          intro x hx; simp only [Hardware.Ys, Set.mem_ofPred_eq] at hx ⊢; rw [hx]
          exact (by decide : (1 : Fin 3) ≠ 2)
      · -- the middle sector `PP⁻¹` would be locked
        simp only [Bool.false_eq_true, ↓reduceIte] at ho hb ⊢
        constructor
        · rintro ⟨-, h⟩
          exact (hb1 (eq_one_of_mem_disjoint (by
            rw [Set.disjoint_left]; intro x hx hx'; exact hx hx') h hb)).elim
        · rintro ⟨h, -⟩; exact absurd h (by decide)
      · -- the middle sector `P⁻¹P` would be locked
        simp only [Bool.false_eq_true, ↓reduceIte] at ho hb ⊢
        constructor
        · rintro ⟨-, h⟩
          exact (hb1 (eq_one_of_mem_disjoint (by
            rw [Set.disjoint_left]; intro x hx hx'; exact hx hx') h hb)).elim
        · rintro ⟨h, -⟩; exact absurd h (by decide)
      · -- the outer sector `QP` is locked
        simp only [↓reduceIte] at ho hb ⊢
        constructor
        · rintro ⟨h, -⟩
          refine ⟨trivial, eq_one_of_mem_disjoint ?_ h ho⟩
          rw [Set.disjoint_left]; intro x hx hx'; exact hx hx'
        · rintro ⟨-, rfl⟩
          refine ⟨one_mem _, mem_wordsOver_of_subset ?_ hb⟩
          intro x hx; simp only [Hardware.Ys, Set.mem_ofPred_eq] at hx ⊢; rw [hx]
          exact (by decide : (2 : Fin 3) ≠ 1)
    rw [key]
    cases c
    · constructor
      · rintro ⟨_, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨hadm, h1, h2, h3⟩
    · constructor
      · rintro ⟨_, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨hadm, h1, h2, h3⟩

variable (lr) in
/-- Every rule of `h` applies to the triple reached before it. -/
def TOkRun (bq : Bool) : Tri Y m → List (Lbl Y m × Bool) → Prop
  | _, [] => True
  | s, θ :: h => TOk lr bq θ s ∧ TOkRun bq (tstep lr bq θ s) h

@[simp] theorem tokRun_nil (bq : Bool) (s : Tri Y m) : TOkRun lr bq s [] := trivial

@[simp] theorem tokRun_cons {bq : Bool} {s : Tri Y m} {θ : Lbl Y m × Bool}
    {h : List (Lbl Y m × Bool)} :
    TOkRun lr bq s (θ :: h) ↔ TOk lr bq θ s ∧ TOkRun lr bq (tstep lr bq θ s) h := Iff.rfl

theorem tokRun_append {bq : Bool} {s : Tri Y m} {h h' : List (Lbl Y m × Bool)} :
    TOkRun lr bq s (h ++ h') ↔ TOkRun lr bq s h ∧ TOkRun lr bq (trun lr bq s h) h' := by
  induction h generalizing s with
  | nil => simp
  | cons θ h ih => simp [ih, and_assoc]

theorem TOkRun.take {bq : Bool} {s : Tri Y m} {h : List (Lbl Y m × Bool)}
    (hok : TOkRun lr bq s h) (n : ℕ) : TOkRun lr bq s (h.take n) := by
  rw [← List.take_append_drop n h, tokRun_append] at hok
  exact hok.1

/-- Computations from `tw bq s`, in terms of triples. -/
theorem tcomp_iff {bq : Bool} {s : Tri Y m} {h : List (Lbl Y m × Bool)}
    {W' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} :
    (prim Y lr m).Comp (tw bq s) h W' ↔
      (hw Y m).Admissible (tw bq s) ∧ W' = tw bq (trun lr bq s h) ∧ TOkRun lr bq s h := by
  induction h generalizing s with
  | nil =>
    rw [SMachine.comp_nil_iff]
    simp only [trun_nil, tokRun_nil, and_true]
  | cons θ h ih =>
    rw [SMachine.comp_cons_iff]
    constructor
    · rintro ⟨hθ, hc⟩
      have hadm : (hw Y m).Admissible (tw bq s) := hθ.1
      rw [apply_tw] at hc
      obtain ⟨-, hW, hk⟩ := ih.1 hc
      exact ⟨hadm, hW, (admits_tw bq θ hadm).1 hθ, hk⟩
    · rintro ⟨hadm, hW, hok, hk⟩
      have hθ := (admits_tw bq θ hadm).2 hok
      refine ⟨hθ, ?_⟩
      rw [apply_tw]
      refine ih.2 ⟨?_, hW, hk⟩
      rw [← apply_tw]; exact hθ.admissible_apply

/-! ### Comparison with the standard base -/

/-- The triple of the standard base with the same phase and outer sector. -/
def std : Bool → Tri Y m → Tri Y m
  | true, s => (s.1, s.2.1, 1)
  | false, s => (s.1, 1, s.2.1)

/-- The outer sector of a standard triple: `QP` (`bq = true`) or `PR` (`bq = false`). -/
def outerOf : Bool → Tri Y m → FreeGroup (Y ⊕ Y)
  | true, t => t.2.1
  | false, t => t.2.2

theorem runS_trun (bq : Bool) (h : List (Lbl Y m × Bool)) : ∀ (s t : Tri Y m), t.1 = s.1 →
    outerOf bq t = s.2.1 →
    (runS lr t h).1 = (trun lr bq s h).1 ∧ outerOf bq (runS lr t h) = (trun lr bq s h).2.1 := by
  induction h with
  | nil => intro s t h1 h2; exact ⟨h1, h2⟩
  | cons θ h ih =>
    intro s t _ h2
    rw [runS_cons, trun_cons]
    apply ih
    · cases bq <;> rfl
    · cases bq
      · show αR lr θ * t.2.2 = αR lr θ * s.2.1
        rw [show t.2.2 = s.2.1 from h2]
      · show t.2.1 * ωL lr θ = s.2.1 * ωL lr θ
        rw [show t.2.1 = s.2.1 from h2]

theorem okRun_of_tokRun (bq : Bool) (h : List (Lbl Y m × Bool)) : ∀ (s t : Tri Y m), t.1 = s.1 →
    outerOf bq t = s.2.1 → TOkRun lr bq s h → OkRun lr t h := by
  induction h with
  | nil => intros; trivial
  | cons θ h ih =>
    intro s t h1 h2 hok
    rw [tokRun_cons] at hok
    rw [okRun_cons]
    refine ⟨?_, ih _ _ ?_ ?_ hok.2⟩
    · obtain ⟨⟨k, y⟩ | j, c⟩ := θ
      · show t.1 = k
        rw [h1]; exact hok.1
      · obtain ⟨hs, hmv, ho⟩ := hok.1
        have hl : lockedTape (lr := lr) j t.2.1 t.2.2 = 1 := by
          unfold lockedTape
          rw [hmv]
          cases bq
          · exact h2.trans ho
          · exact h2.trans ho
        cases c
        · exact ⟨h1.trans hs, hl⟩
        · exact ⟨h1.trans hs, hl⟩
    · cases bq <;> rfl
    · cases bq
      · show αR lr θ * t.2.2 = αR lr θ * s.2.1
        rw [show t.2.2 = s.2.1 from h2]
      · show t.2.1 * ωL lr θ = s.2.1 * ωL lr θ
        rw [show t.2.1 = s.2.1 from h2]

/-- Along `τ`-rules from an empty outer sector, the outer sector grows by one letter per rule
(Lemma 2.3(a)), and the phase does not change. -/
theorem outer_tau {bq : Bool} {s : Tri Y m} {H : List ((Fin (m + 1) × Y) × Bool)}
    (hok : TOkRun lr bq s (H.map tauL)) (hred : FreeGroup.IsReduced (H.map tauL))
    (h1 : s.2.1 = 1) :
    (trun lr bq s (H.map tauL)).2.1.norm = H.length ∧ (trun lr bq s (H.map tauL)).1 = s.1 := by
  have e1 : (std bq s).1 = s.1 := by cases bq <;> rfl
  have e2 : outerOf bq (std bq s) = s.2.1 := by cases bq <;> rfl
  have hokS := okRun_of_tokRun bq _ s (std bq s) e1 e2 hok
  have hs := tau_seg hokS hred
  obtain ⟨f1, f2⟩ := runS_trun (lr := lr) bq (H.map tauL) s (std bq s) e1 e2
  refine ⟨?_, ?_⟩
  · rw [← f2]
    cases bq
    · have := hs.2.2.2
      have ht : (std false s).2.2 = 1 := h1
      rw [ht, inv_one, mul_one] at this
      show (runS lr (std false s) (H.map tauL)).2.2.norm = _
      rw [FreeGroup.norm, this, List.length_reverse, List.length_map]
    · have := hs.2.2.1
      have ht : (std true s).2.1 = 1 := h1
      rw [ht, inv_one, one_mul] at this
      show (runS lr (std true s) (H.map tauL)).2.1.norm = _
      rw [FreeGroup.norm, this, List.length_map]
  · rw [← f1, hs.2.1, e1]

theorem trun_tau_phase {bq : Bool} {s : Tri Y m} {H : List ((Fin (m + 1) × Y) × Bool)}
    (hok : TOkRun lr bq s (H.map tauL)) : (trun lr bq s (H.map tauL)).1 = s.1 := by
  induction H generalizing s with
  | nil => rfl
  | cons q H ih =>
    rw [List.map_cons, tokRun_cons] at hok
    rw [List.map_cons, trun_cons, ih hok.2]
    have : s.1 = q.1.1 := hok.1
    rw [this]
    cases bq <;> rfl

/-! ### The structure of the computations -/

/-- A reduced computation from a word with empty outer sectors is either made of `τ`-rules, or is a
connecting rule locking the outer sector followed by `τ`-rules. -/
theorem turn_structure {bq : Bool} {s : Tri Y m} {h : List (Lbl Y m × Bool)}
    (hok : TOkRun lr bq s h) (hred : FreeGroup.IsReduced h) (h1 : s.2.1 = 1) :
    (∃ H : List ((Fin (m + 1) × Y) × Bool), h = H.map tauL) ∨
    ∃ (j : Fin m) (c : Bool) (H : List ((Fin (m + 1) × Y) × Bool)),
      h = (Sum.inr j, c) :: H.map tauL ∧ movesLeft lr j = bq := by
  rcases split_first_zeta h with hH | ⟨H, j, c, rest, rfl⟩
  · exact Or.inl hH
  right
  rw [tokRun_append, tokRun_cons] at hok
  obtain ⟨hH, hz, hrest⟩ := hok
  have hHred : FreeGroup.IsReduced (H.map tauL) := hred.infix ⟨[], (Sum.inr j, c) :: rest, by simp⟩
  have hnil : H = [] := by
    have := (outer_tau hH hHred h1).1
    rw [hz.2.2, FreeGroup.norm_one] at this
    exact List.length_eq_zero_iff.1 this.symm
  subst hnil
  simp only [List.map_nil, List.nil_append] at hred ⊢
  refine ⟨j, c, ?_⟩
  have hmv : movesLeft lr j = bq := hz.2.1
  have h1' : (tstep lr bq (Sum.inr j, c) s).2.1 = 1 := by rw [tstep_zeta]; exact h1
  rcases split_first_zeta rest with ⟨H', rfl⟩ | ⟨H', j', c', rest', rfl⟩
  · exact ⟨H', rfl, hmv⟩
  · exfalso
    rw [tokRun_append, tokRun_cons] at hrest
    obtain ⟨hH', hz', -⟩ := hrest
    have hH'red : FreeGroup.IsReduced (H'.map tauL) :=
      hred.infix ⟨[(Sum.inr j, c)], (Sum.inr j', c') :: rest', by simp⟩
    have hnil : H' = [] := by
      have := (outer_tau hH' hH'red h1').1
      rw [hz'.2.2, FreeGroup.norm_one] at this
      exact List.length_eq_zero_iff.1 this.symm
    subst hnil
    simp only [List.map_nil, List.nil_append, trun_nil] at hz' hred
    obtain ⟨hs', hmv', -⟩ := hz'
    have hs'' : tgtPh ((Sum.inr j : Lbl Y m), c) = srcPh ((Sum.inr j' : Lbl Y m), c') := by
      rw [← hs', tstep_zeta]
    rw [FreeGroup.isReduced_cons_cons] at hred
    have hr := hred.1
    cases c <;> cases c'
    · have e := congrArg Fin.val hs''
      simp only [tgtPh, srcPh, Fin.coe_castSucc, Fin.val_succ] at e
      have := movesLeft_succ (lr := lr) (j' : ℕ)
      rw [← e, hmv, hmv'] at this
      cases bq <;> simp at this
    · have e : j = j' := Fin.castSucc_injective _ hs''
      subst e
      simp at hr
    · have e : j = j' := Fin.succ_injective _ hs''
      subst e
      simp at hr
    · have e := congrArg Fin.val hs''
      simp only [tgtPh, srcPh, Fin.coe_castSucc, Fin.val_succ] at e
      have := movesLeft_succ (lr := lr) (j : ℕ)
      rw [e, hmv, hmv'] at this
      cases bq <;> simp at this

theorem norm_conj_le (g y : FreeGroup (Y ⊕ Y)) : g.norm ≤ (y * g * y⁻¹).norm + 2 * y.norm := by
  have e : g = y⁻¹ * (y * g * y⁻¹) * y := by group
  have h1 := FreeGroup.norm_mul_le (y⁻¹ * (y * g * y⁻¹)) y
  have h2 := FreeGroup.norm_mul_le y⁻¹ (y * g * y⁻¹)
  rw [← e] at h1
  rw [FreeGroup.norm_inv_eq] at h2
  omega

theorem norm_ωL_le (θ : Lbl Y m × Bool) : (ωL lr θ).norm ≤ 1 := by
  obtain ⟨⟨k, y⟩ | j, c⟩ := θ
  · rw [ωL_tau]; exact FreeGroup.norm_mk_le.trans (by simp)
  · rw [ωL_zeta, FreeGroup.norm_one]; omega

theorem norm_αR_le (θ : Lbl Y m × Bool) : (αR lr θ).norm ≤ 1 := by
  obtain ⟨⟨k, y⟩ | j, c⟩ := θ
  · rw [αR_tau]; exact FreeGroup.norm_mk_le.trans (by simp)
  · rw [αR_zeta, FreeGroup.norm_one]; omega

/-- A rule shortens the middle tape by at most two letters. -/
theorem norm_mid_le (bq : Bool) (θ : Lbl Y m × Bool) (s : Tri Y m) :
    s.2.2.norm ≤ (tstep lr bq θ s).2.2.norm + 2 := by
  cases bq
  · show s.2.2.norm ≤ ((ωL lr θ)⁻¹ * s.2.2 * ωL lr θ).norm + 2
    have h1 := norm_conj_le s.2.2 (ωL lr θ)⁻¹
    rw [inv_inv, FreeGroup.norm_inv_eq] at h1
    have h2 := norm_ωL_le (lr := lr) θ
    omega
  · show s.2.2.norm ≤ (αR lr θ * s.2.2 * (αR lr θ)⁻¹).norm + 2
    have h1 := norm_conj_le s.2.2 (αR lr θ)
    have h2 := norm_αR_le (lr := lr) θ
    omega

theorem tlen_mono_tau {bq : Bool} {s : Tri Y m} {H : List ((Fin (m + 1) × Y) × Bool)}
    (hok : TOkRun lr bq s (H.map tauL)) (hred : FreeGroup.IsReduced (H.map tauL))
    (h1 : s.2.1 = 1) (k : ℕ) (hk : k < H.length) :
    tlen (trun lr bq s ((H.map tauL).take k)) ≤ tlen (trun lr bq s ((H.map tauL).take (k + 1))) := by
  have pre : ∀ n, (trun lr bq s ((H.map tauL).take n)).2.1.norm = min n H.length := by
    intro n
    rw [← List.map_take]
    have := (outer_tau (by rw [List.map_take]; exact hok.take n)
      (by rw [List.map_take]; exact hred.infix (List.take_prefix n _).isInfix) h1).1
    rw [this, List.length_take]
  have hk' : k < (H.map tauL).length := by simpa using hk
  have hs : trun lr bq s ((H.map tauL).take (k + 1)) =
      tstep lr bq (H.map tauL)[k] (trun lr bq s ((H.map tauL).take k)) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk', trun_append]; rfl
  have m1 := pre k
  have m2 := pre (k + 1)
  have mid := norm_mid_le (lr := lr) bq (H.map tauL)[k] (trun lr bq s ((H.map tauL).take k))
  rw [← hs] at mid
  rw [min_eq_left (by omega)] at m1 m2
  unfold tlen
  omega

theorem tlen_mono {bq : Bool} {s : Tri Y m} {h : List (Lbl Y m × Bool)}
    (hok : TOkRun lr bq s h) (hred : FreeGroup.IsReduced h) (h1 : s.2.1 = 1) (k : ℕ)
    (hk : k < h.length) :
    tlen (trun lr bq s (h.take k)) ≤ tlen (trun lr bq s (h.take (k + 1))) := by
  rcases turn_structure hok hred h1 with ⟨H, rfl⟩ | ⟨j, c, H, rfl, -⟩
  · exact tlen_mono_tau hok hred h1 k (by simpa using hk)
  · rw [tokRun_cons] at hok
    have h1' : (tstep lr bq (Sum.inr j, c) s).2.1 = 1 := by rw [tstep_zeta]; exact h1
    have hred' : FreeGroup.IsReduced (H.map tauL) := hred.infix ⟨[(Sum.inr j, c)], [], by simp⟩
    cases k with
    | zero =>
      show tlen s ≤ tlen (tstep lr bq (Sum.inr j, c) s)
      rw [tstep_zeta]
      exact le_rfl
    | succ k =>
      exact tlen_mono_tau hok.2 hred' h1' k (by simpa using hk)

theorem turn_phase {bq : Bool} {s : Tri Y m} {h : List (Lbl Y m × Bool)}
    (hok : TOkRun lr bq s h) (hred : FreeGroup.IsReduced h) (h1 : s.2.1 = 1) :
    (∀ k, (trun lr bq s (h.take k)).1 = s.1) ∨
    ∃ (j : Fin m) (c : Bool) (H : List ((Fin (m + 1) × Y) × Bool)),
      h = (Sum.inr j, c) :: H.map tauL ∧ movesLeft lr j = bq ∧
      srcPh ((Sum.inr j : Lbl Y m), c) = s.1 ∧
      ∀ k, 1 ≤ k → (trun lr bq s (h.take k)).1 = tgtPh ((Sum.inr j : Lbl Y m), c) := by
  rcases turn_structure hok hred h1 with ⟨H, rfl⟩ | ⟨j, c, H, rfl, hmv⟩
  · left
    intro k
    rw [← List.map_take]
    exact trun_tau_phase (by rw [List.map_take]; exact hok.take k)
  · right
    rw [tokRun_cons] at hok
    refine ⟨j, c, H, rfl, hmv, hok.1.1.symm, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    show (trun lr bq (tstep lr bq (Sum.inr j, c) s) ((H.map tauL).take k)).1 = _
    rw [← List.map_take, trun_tau_phase (by rw [List.map_take]; exact hok.2.take k), tstep_zeta]

/-! ### Lemma 2.7 -/

/-- **Lemma 2.7 of 2509.17841, corrected**, for every primitive machine and both bases
(`bq = true`: `QPP⁻¹Q⁻¹`, `bq = false`: `R⁻¹P⁻¹PR`): for a reduced computation starting at
`q_j p_j u p_j⁻¹ q_j⁻¹` (resp. `r_j⁻¹ p_j⁻¹ u p_j r_j`),
1. `|W_0|_a ≤ |W_1|_a ≤ ⋯ ≤ |W_t|_a`, as in the paper;
2. either every state letter of every `W_i` has the index `j`, or the history is a connecting rule
   `ζ^{±1}` locking the outer sector (`QP`, resp. `PR`) followed by `τ`-rules, and the state
   letters of `W_1, …, W_t` all have the other index of `ζ`. -/
theorem lemma_2_7 (bq : Bool) {j : Fin (m + 1)} {u : FreeGroup (Y ⊕ Y)}
    {h : List (Lbl Y m × Bool)} {W' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)}
    (c : (prim Y lr m).ReducedComp (tw bq (j, 1, u)) h W') :
    (∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ h.length →
      ((prim Y lr m).run (tw bq (j, 1, u)) (h.take k₁)).aLen ≤
        ((prim Y lr m).run (tw bq (j, 1, u)) (h.take k₂)).aLen) ∧
    ((∀ k ≤ h.length, ∀ n, (((prim Y lr m).run (tw bq (j, 1, u)) (h.take k)).l n).1.2 = j) ∨
     ∃ (j' : Fin m) (c : Bool) (H : List ((Fin (m + 1) × Y) × Bool)),
       h = (Sum.inr j', c) :: H.map tauL ∧ movesLeft lr j' = bq ∧
       srcPh ((Sum.inr j' : Lbl Y m), c) = j ∧
       ∀ k, 1 ≤ k → k ≤ h.length → ∀ n,
         (((prim Y lr m).run (tw bq (j, 1, u)) (h.take k)).l n).1.2 =
           tgtPh ((Sum.inr j' : Lbl Y m), c)) := by
  obtain ⟨-, -, hok⟩ := tcomp_iff.1 c.1
  have step : ∀ k < h.length, ((prim Y lr m).run (tw bq (j, 1, u)) (h.take k)).aLen ≤
      ((prim Y lr m).run (tw bq (j, 1, u)) (h.take (k + 1))).aLen := by
    intro k hk
    rw [run_tw, run_tw, aLen_tw, aLen_tw]
    exact tlen_mono hok c.2 rfl k hk
  refine ⟨fun k₁ k₂ hle hk₂ => ?_, ?_⟩
  · induction k₂, hle using Nat.le_induction with
    | base => exact le_rfl
    | succ k₂ _ ih => exact (ih (by omega)).trans (step k₂ (by omega))
  · rcases turn_phase hok c.2 rfl with H | ⟨j', c', H, hh, hmv, hsrc, hk⟩
    · exact Or.inl fun k _ n => (phase_of_eq (run_tw bq _ _) n).trans (H k)
    · exact Or.inr ⟨j', c', H, hh, hmv, hsrc, fun k hk1 _ n =>
        (phase_of_eq (run_tw bq _ _) n).trans (hk k hk1)⟩

/-- Lemma 2.7 of 2509.17841 with its index claim, under the missing hypothesis: if no connecting rule
adjacent to phase `j` locks the outer sector, every state letter of every `W_i` has the index
`j`. -/
theorem lemma_2_7_index (bq : Bool) {j : Fin (m + 1)} {u : FreeGroup (Y ⊕ Y)}
    {h : List (Lbl Y m × Bool)} {W' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)}
    (hj : ∀ (j' : Fin m) (c : Bool), srcPh ((Sum.inr j' : Lbl Y m), c) = j → movesLeft lr j' ≠ bq)
    (c : (prim Y lr m).ReducedComp (tw bq (j, 1, u)) h W') :
    ∀ k ≤ h.length, ∀ n, (((prim Y lr m).run (tw bq (j, 1, u)) (h.take k)).l n).1.2 = j := by
  rcases (lemma_2_7 bq c).2 with H | ⟨j', c', H, -, hmv, hsrc, -⟩
  · exact H
  · exact absurd hmv (hj j' c' hsrc)

theorem tw_true_one (j : Fin (m + 1)) (u : FreeGroup (Y ⊕ Y)) : tw true (j, 1, u) = wQ j 1 u 1 := by
  show wQ j 1 u (1 : FreeGroup (Y ⊕ Y))⁻¹ = _
  rw [inv_one]

theorem tw_false_one (j : Fin (m + 1)) (u : FreeGroup (Y ⊕ Y)) :
    tw false (j, 1, u) = wR j 1 u 1 := by
  show wR j (1 : FreeGroup (Y ⊕ Y))⁻¹ u 1 = _
  rw [inv_one]

/-- The first claim of Lemma 2.7 of 2509.17841, base `QPP⁻¹Q⁻¹`, for every primitive machine. -/
theorem lemma_2_7_mono_Q {j : Fin (m + 1)} {u : FreeGroup (Y ⊕ Y)} {h : List (Lbl Y m × Bool)}
    {W' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} (c : (prim Y lr m).ReducedComp (wQ j 1 u 1) h W') :
    ∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ h.length →
      ((prim Y lr m).run (wQ j 1 u 1) (h.take k₁)).aLen ≤
        ((prim Y lr m).run (wQ j 1 u 1) (h.take k₂)).aLen := by
  rw [← tw_true_one] at c ⊢
  exact (lemma_2_7 true c).1

/-- The first claim of Lemma 2.7 of 2509.17841, base `R⁻¹P⁻¹PR`, for every primitive machine. -/
theorem lemma_2_7_mono_R {j : Fin (m + 1)} {u : FreeGroup (Y ⊕ Y)} {h : List (Lbl Y m × Bool)}
    {W' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} (c : (prim Y lr m).ReducedComp (wR j 1 u 1) h W') :
    ∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ h.length →
      ((prim Y lr m).run (wR j 1 u 1) (h.take k₁)).aLen ≤
        ((prim Y lr m).run (wR j 1 u 1) (h.take k₂)).aLen := by
  rw [← tw_false_one] at c ⊢
  exact (lemma_2_7 false c).1

/-! ### The index claim: where it holds and where it fails -/

/-- Lemma 2.7 of 2509.17841 for `LR(Y)` with base `R⁻¹P⁻¹PR`, as printed: the `a`-lengths are
nondecreasing and every state letter keeps the index `j`. -/
theorem LR.lemma_2_7_R {j : Fin 2} {u : FreeGroup (Y ⊕ Y)} {h : List (Lbl Y 1 × Bool)}
    {W' : Word (Fin 3 × Fin 2) (Y ⊕ Y)} (c : (LR Y).ReducedComp (wR j 1 u 1) h W') :
    (∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ h.length →
      ((LR Y).run (wR j 1 u 1) (h.take k₁)).aLen ≤ ((LR Y).run (wR j 1 u 1) (h.take k₂)).aLen) ∧
    ∀ k ≤ h.length, ∀ n, (((LR Y).run (wR j 1 u 1) (h.take k)).l n).1.2 = j := by
  refine ⟨lemma_2_7_mono_R c, ?_⟩
  rw [← tw_false_one] at c ⊢
  refine lemma_2_7_index false (fun j' _ _ => ?_) c
  rw [Fin.fin_one_eq_zero j']
  decide

/-- Lemma 2.7 of 2509.17841 for `RL(Y)` with base `QPP⁻¹Q⁻¹`, as printed. -/
theorem RL.lemma_2_7_Q {j : Fin 2} {u : FreeGroup (Y ⊕ Y)} {h : List (Lbl Y 1 × Bool)}
    {W' : Word (Fin 3 × Fin 2) (Y ⊕ Y)} (c : (RL Y).ReducedComp (wQ j 1 u 1) h W') :
    (∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ h.length →
      ((RL Y).run (wQ j 1 u 1) (h.take k₁)).aLen ≤ ((RL Y).run (wQ j 1 u 1) (h.take k₂)).aLen) ∧
    ∀ k ≤ h.length, ∀ n, (((RL Y).run (wQ j 1 u 1) (h.take k)).l n).1.2 = j := by
  refine ⟨lemma_2_7_mono_Q c, ?_⟩
  rw [← tw_true_one] at c ⊢
  refine lemma_2_7_index true (fun j' _ _ => ?_) c
  rw [Fin.fin_one_eq_zero j']
  decide

theorem admissible_tw_one (bq : Bool) (i : Fin (m + 1)) {u : FreeGroup (Y ⊕ Y)}
    (hu : u ∈ wordsOver ((hw Y m).Ys (if bq then 2 else 1))) (hu1 : u ≠ 1) :
    (hw Y m).Admissible (tw bq (i, 1, u)) := by
  cases bq
  · exact admissible_wR_of (inv_mem (one_mem _)) hu hu1 (one_mem _)
  · exact admissible_wQ_of (one_mem _) hu hu1 (inv_mem (one_mem _))

/-- Why the index claim of Lemma 2.7 fails: if the connecting rule `ζ_{j'}` locks the outer sector
of the base, then `ζ_{j'}^{±1}` alone is a reduced computation from the word in its source phase to
the word in its target phase. -/
theorem zeta_turn_comp (bq : Bool) (j' : Fin m) (hj' : movesLeft lr j' = bq) (c : Bool)
    {u : FreeGroup (Y ⊕ Y)}
    (hu : (hw Y m).Admissible (tw bq (srcPh ((Sum.inr j' : Lbl Y m), c), 1, u))) :
    (prim Y lr m).ReducedComp (tw bq (srcPh ((Sum.inr j' : Lbl Y m), c), 1, u)) [(Sum.inr j', c)]
      (tw bq (tgtPh ((Sum.inr j' : Lbl Y m), c), 1, u)) := by
  refine ⟨tcomp_iff.2 ⟨hu, ?_, ⟨rfl, hj', rfl⟩, trivial⟩, ?_⟩
  · show _ = tw bq (tstep lr bq (Sum.inr j', c) _)
    rw [tstep_zeta]
  · unfold FreeGroup.IsReduced
    exact List.isChain_singleton _

theorem of_mem_wordsOver {S : Set (Y ⊕ Y)} {x : Y ⊕ Y} (hx : x ∈ S) :
    FreeGroup.of x ∈ wordsOver S := by
  rw [mem_wordsOver_iff]
  intro p hp
  have e : (FreeGroup.of x).toWord = [(x, true)] := by
    rw [show FreeGroup.of x = FreeGroup.mk [(x, true)] from rfl, FreeGroup.toWord_mk]; rfl
  rw [e, List.mem_singleton] at hp
  rw [hp]; exact hx

theorem of_ne_one' (x : Y ⊕ Y) : FreeGroup.of x ≠ 1 := by
  intro h
  have e : (FreeGroup.of x).toWord = [(x, true)] := by
    rw [show FreeGroup.of x = FreeGroup.mk [(x, true)] from rfl, FreeGroup.toWord_mk]; rfl
  rw [h, FreeGroup.toWord_one] at e
  exact List.cons_ne_nil _ _ e.symm

/-- The index claim of Lemma 2.7 fails for the primitive machine `prim Y lr m` and the base `bq`
as soon as some connecting rule `ζ_{j'}` locks the outer sector of the base (and `Y ≠ ∅`). -/
theorem lemma_2_7_index_false (bq : Bool) (j' : Fin m) (hj' : movesLeft lr j' = bq) (y : Y) :
    ¬ ∀ (j : Fin (m + 1)) (u : FreeGroup (Y ⊕ Y)) (h : List (Lbl Y m × Bool))
      (W' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)),
      (prim Y lr m).ReducedComp (tw bq (j, 1, u)) h W' → ∀ n, (W'.l n).1.2 = j := by
  intro H
  let u : FreeGroup (Y ⊕ Y) := FreeGroup.of (if bq then Sum.inr y else Sum.inl y)
  have hu : u ∈ wordsOver ((hw Y m).Ys (if bq then 2 else 1)) := by
    apply of_mem_wordsOver
    cases bq <;> rfl
  have c := zeta_turn_comp bq j' hj' true
    (admissible_tw_one bq (srcPh ((Sum.inr j' : Lbl Y m), true)) hu (of_ne_one' _))
  have e := H _ _ _ _ c 0
  rw [tw_phase] at e
  have e' := congrArg Fin.val e
  simp [tgtPh, srcPh] at e'

/-- The index claim of Lemma 2.7 of 2509.17841 is false for `LR(Y)` with base `QPP⁻¹Q⁻¹`:
`ζ` applies to `q₁ p₁ u p₁⁻¹ q₁⁻¹` (for `u` the copy in `Y₂` of a letter of `Y`) and gives
`q₂ p₂ u p₂⁻¹ q₂⁻¹`. -/
theorem LR.lemma_2_7_index_false (y : Y) :
    ¬ ∀ (j : Fin 2) (u : FreeGroup (Y ⊕ Y)) (h : List (Lbl Y 1 × Bool))
      (W' : Word (Fin 3 × Fin 2) (Y ⊕ Y)),
      (LR Y).ReducedComp (wQ j 1 u 1) h W' → ∀ n, (W'.l n).1.2 = j := by
  intro H
  refine Primitive.lemma_2_7_index_false (lr := true) (m := 1) true 0 rfl y fun j u h W' c => ?_
  rw [tw_true_one] at c
  exact H j u h W' c

/-- The index claim of Lemma 2.7 is false for `RL(Y)` with base `R⁻¹P⁻¹PR`. -/
theorem RL.lemma_2_7_index_false (y : Y) :
    ¬ ∀ (j : Fin 2) (u : FreeGroup (Y ⊕ Y)) (h : List (Lbl Y 1 × Bool))
      (W' : Word (Fin 3 × Fin 2) (Y ⊕ Y)),
      (RL Y).ReducedComp (wR j 1 u 1) h W' → ∀ n, (W'.l n).1.2 = j := by
  intro H
  refine Primitive.lemma_2_7_index_false (lr := false) (m := 1) false 0 rfl y fun j u h W' c => ?_
  rw [tw_false_one] at c
  exact H j u h W' c

/-- The index claim of the analogue of Lemma 2.7 is false for `LR_k(Y)`, `k ≥ 2`, with either
base. -/
theorem LRk.lemma_2_7_index_false {k : ℕ} (hk : 2 ≤ k) (bq : Bool) (y : Y) :
    ¬ ∀ (j : Fin (2 * k - 1 + 1)) (u : FreeGroup (Y ⊕ Y)) (h : List (Lbl Y (2 * k - 1) × Bool))
      (W' : Word (Fin 3 × Fin (2 * k - 1 + 1)) (Y ⊕ Y)),
      (LRk Y k).ReducedComp (tw bq (j, 1, u)) h W' → ∀ n, (W'.l n).1.2 = j := by
  cases bq
  · exact Primitive.lemma_2_7_index_false (lr := true) false ⟨1, by omega⟩ rfl y
  · exact Primitive.lemma_2_7_index_false (lr := true) true ⟨0, by omega⟩ rfl y

/-- The index claim of the analogue of Lemma 2.7 is false for `RL_k(Y)`, `k ≥ 2`, with either
base. -/
theorem RLk.lemma_2_7_index_false {k : ℕ} (hk : 2 ≤ k) (bq : Bool) (y : Y) :
    ¬ ∀ (j : Fin (2 * k - 1 + 1)) (u : FreeGroup (Y ⊕ Y)) (h : List (Lbl Y (2 * k - 1) × Bool))
      (W' : Word (Fin 3 × Fin (2 * k - 1 + 1)) (Y ⊕ Y)),
      (RLk Y k).ReducedComp (tw bq (j, 1, u)) h W' → ∀ n, (W'.l n).1.2 = j := by
  cases bq
  · exact Primitive.lemma_2_7_index_false (lr := false) false ⟨0, by omega⟩ rfl y
  · exact Primitive.lemma_2_7_index_false (lr := false) true ⟨1, by omega⟩ rfl y

end Primitive

end SMachineEmulation
