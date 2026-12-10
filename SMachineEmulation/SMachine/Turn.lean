/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.TwoSided
import Mathlib.Data.List.Rotate

/-!
# Computations with base `Q_iQ_i⁻¹`

Lemma 2.5 of 2509.17841 (Lemma 3.4 of 2010.05381; Lemma 3.6 of reference [20] there): a reduced
computation with base `Q_iQ_i⁻¹` (respectively `Q_i⁻¹Q_i`) in which every rule multiplies the
`Q_iQ_{i+1}`-sector by a letter from the left (respectively the `Q_{i-1}Q_i`-sector from the
right), different rules using different letters. With `u_j` the tape word of the `j`-th word,

* `‖u_j‖ ≤ max(‖u_0‖, ‖u_t‖)` for all `j`;
* the history has the form `H₁ H₂^ℓ H₃` with `ℓ ≥ 0`, `‖H₂‖ ≤ min(‖u_0‖, ‖u_t‖)`,
  `‖H₁‖ ≤ ‖u_0‖ / 2` and `‖H₃‖ ≤ ‖u_t‖ / 2`.

On such a base the rules conjugate the tape word: `u_j = x_j u_{j-1} x_j⁻¹`. The free group part
(`turn_core`) is proved first: the steps shorten the word by two (both ends cancel), keep its length
(one end cancels: the word is rotated by one letter, always in the same direction), or lengthen it
by two (nothing cancels), in this order; during the rotations the letters `x_j` are periodic with
period the common length `p` of the words, and the history is cut accordingly
(`exists_periodic_decomp`).

"Different letters" is read as in Lemma 2.3: different letters of `Y`, so that no rule uses the
inverse of the letter of another rule (`hinj`); without this the statement fails (two rules with
letters `a` and `a⁻¹` give the reduced history `θ θ'` and the words `u, a u a⁻¹, u`).
-/

namespace SMachineEmulation

open FreeGroup

universe u v w

/-! ### Lists -/

section Lists

variable {β : Type*}

/-- For every predicate `P` and every `t` there is a first position `i ≤ t` where `P` fails (or
`i = t`). -/
theorem exists_first (P : ℕ → Prop) (t : ℕ) :
    ∃ i ≤ t, (∀ k < i, P k) ∧ (i < t → ¬ P i) := by
  induction t with
  | zero => exact ⟨0, le_rfl, fun k hk => absurd hk (Nat.not_lt_zero k), fun h => absurd h (by simp)⟩
  | succ t ih =>
    obtain ⟨i, hi, h1, h2⟩ := ih
    rcases Nat.lt_or_ge i t with hit | hit
    · exact ⟨i, by omega, h1, fun _ => h2 hit⟩
    · obtain rfl : i = t := by omega
      by_cases hP : P i
      · refine ⟨i + 1, le_rfl, fun k hk => ?_, fun h => absurd h (lt_irrefl _)⟩
        rcases Nat.lt_or_ge k i with hk' | hk'
        · exact h1 k hk'
        · obtain rfl : k = i := by omega
          exact hP
      · exact ⟨i, by omega, h1, fun _ => hP⟩

theorem rotate_of_length_eq (l : List β) (n : ℕ) (h : l.length = n) : l.rotate n = l := by
  subst h; exact List.rotate_length l

/-- A list with period `p` begins with `q` copies of its first `p` letters. -/
theorem take_mul_eq_flatten_replicate (p : ℕ) : ∀ (q : ℕ) (N : List β), q * p ≤ N.length →
    (∀ k (hk : k + p < N.length), N[k + p] = N[k]) →
    N.take (q * p) = (List.replicate q (N.take p)).flatten
  | 0, N, _, _ => by simp
  | q + 1, N, hq, hper => by
    have e : (q + 1) * p = p + q * p := by ring
    rw [e] at hq ⊢
    rw [List.take_add, take_mul_eq_flatten_replicate p q (N.drop p) (by simp; omega)
      (fun k hk => by
        simp only [List.getElem_drop, ← Nat.add_assoc]
        exact hper (p + k) (by simp at hk; omega))]
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp
    · have hNp : (N.drop p).take p = N.take p := by
        have h2p : p + p ≤ N.length := by
          have : p ≤ q * p := Nat.le_mul_of_pos_left p hq0
          omega
        apply List.ext_getElem (by simp; omega)
        intro k h1 h2
        simp only [List.getElem_take, List.getElem_drop]
        have := hper k (by simp at h1; omega)
        simp only [Nat.add_comm k p] at this
        exact this
      rw [hNp, List.replicate_succ, List.flatten_cons]

/-- A list with period `p > 0` is `A B^ℓ C` with `‖A‖, ‖C‖ ≤ p / 2` and `‖B‖ ≤ p`. -/
theorem exists_periodic_decomp (M : List β) (p : ℕ) (hp : 0 < p)
    (hper : ∀ k (hk : k + p < M.length), M[k + p] = M[k]) :
    ∃ A B C : List β, ∃ ℓ : ℕ, M = A ++ (List.replicate ℓ B).flatten ++ C ∧
      2 * A.length ≤ p ∧ B.length ≤ p ∧ 2 * C.length ≤ p := by
  by_cases hM : M.length ≤ p
  · exact ⟨[], M, [], 1, by simp, by simp, hM, by simp⟩
  · set r := M.length % p with hr
    set q := M.length / p with hq
    have hdiv : q * p + r = M.length := by rw [hr, hq, mul_comm]; exact Nat.div_add_mod _ _
    have hrp : r < p := Nat.mod_lt _ hp
    set N := M.drop (r / 2) with hN
    have hNlen : N.length = M.length - r / 2 := List.length_drop
    have hNper : ∀ k (hk : k + p < N.length), N[k + p] = N[k] := by
      intro k hk
      simp only [hN, List.getElem_drop, ← Nat.add_assoc]
      exact hper (r / 2 + k) (by simp [hN] at hk; omega)
    have hqN : q * p ≤ N.length := by
      generalize q * p = m at hdiv ⊢; omega
    refine ⟨M.take (r / 2), N.take p, N.drop (q * p), q, ?_, ?_, ?_, ?_⟩
    · rw [← take_mul_eq_flatten_replicate p q N hqN hNper, List.append_assoc,
        List.take_append_drop, hN, List.take_append_drop]
    · simp only [List.length_take]; omega
    · simp
    · simp only [List.length_drop, hNlen]
      generalize q * p = m at hdiv ⊢; omega

end Lists

/-! ### The free group part -/

section Flip

variable {α : Type*}

@[simp] theorem flipLetter_flipLetter (p : α × Bool) : flipLetter (flipLetter p) = p := by
  simp [flipLetter]

theorem flipLetter_ne (p : α × Bool) : flipLetter p ≠ p := by
  obtain ⟨a, b⟩ := p; cases b <;> simp [flipLetter]

theorem flipLetter_injective : Function.Injective (flipLetter : α × Bool → α × Bool) :=
  fun a b h => by rw [← flipLetter_flipLetter a, h, flipLetter_flipLetter]

end Flip

section FreeGroupCore

variable {α : Type*} [DecidableEq α]

/-- Conjugating a nontrivial element by a letter, on reduced words: both ends cancel, one end
cancels, or nothing cancels. -/
theorem toWord_conj (a : α × Bool) {x : FreeGroup α} (hx : x ≠ 1) :
    (FreeGroup.mk [a] * x * FreeGroup.mk [flipLetter a]).toWord =
      if x.toWord.head? = some (flipLetter a) then
        (if x.toWord.getLast? = some a then x.toWord.tail.dropLast
          else x.toWord.tail ++ [flipLetter a])
      else (if x.toWord.getLast? = some a then a :: x.toWord.dropLast
          else a :: x.toWord ++ [flipLetter a]) := by
  have hX : x.toWord ≠ [] := by rwa [Ne, FreeGroup.toWord_eq_nil_iff]
  rw [toWord_mul_mk', toWord_mk_mul', flipLetter_flipLetter]
  generalize x.toWord = X at hX ⊢
  obtain ⟨y, T, rfl⟩ := List.exists_cons_of_ne_nil hX
  by_cases hy : y = flipLetter a
  · subst hy
    cases T with
    | nil => simp [flipLetter_ne]
    | cons z T => simp
  · simp only [List.head?_cons, Option.some.injEq, hy, ↓reduceIte]
    cases T <;> simp

variable (t : ℕ) (f : ℕ → α × Bool) (u : ℕ → FreeGroup α)
  (hu : ∀ k < t, u (k + 1) = FreeGroup.mk [f k] * u k * FreeGroup.mk [flipLetter (f k)])
include hu

omit [DecidableEq α] in
theorem conj_steps_ne_one (h0 : u 0 ≠ 1) : ∀ k ≤ t, u k ≠ 1
  | 0, _ => h0
  | k + 1, hk => by
    intro h
    apply conj_steps_ne_one h0 k (by omega)
    have e : u k = (FreeGroup.mk [f k])⁻¹ * u (k + 1) * FreeGroup.mk [f k] := by
      rw [hu k (by omega), mk_flipLetter]; group
    rw [e, h]; group

/-- **Lemma 2.5 of 2509.17841, free group part.** Let `u_{k+1} = x_k u_k x_k⁻¹` for `k < t`,
where `x_0 ⋯ x_{t-1}` is reduced (`hred`) and `u_0 ≠ 1`. Then there are `i ≤ j ≤ t` and `p > 0`
with `‖u_0‖ = p + 2i`, `‖u_t‖ = p + 2(t - j)`, `‖u_k‖ ≤ max(‖u_0‖, ‖u_t‖)`, and the letters
`x_i, …, x_{j-1}` are periodic with period `p`. -/
theorem turn_core (hred : ∀ k, k + 1 < t → f (k + 1) ≠ flipLetter (f k)) (h0 : u 0 ≠ 1) :
    ∃ i j p, i ≤ j ∧ j ≤ t ∧ (u 0).norm = p + 2 * i ∧ (u t).norm = p + 2 * (t - j) ∧ 0 < p ∧
      (∀ k ≤ t, (u k).norm ≤ max (u 0).norm (u t).norm) ∧
      ∀ k, i ≤ k → k + p < j → f (k + p) = f k := by
  classical
  have hne := conj_steps_ne_one t f u hu h0
  set X : ℕ → List (α × Bool) := fun k => (u k).toWord with hXdef
  have hXne : ∀ k ≤ t, X k ≠ [] := fun k hk => by
    simp only [hXdef, Ne, FreeGroup.toWord_eq_nil_iff]; exact hne k hk
  have hnorm : ∀ k, (u k).norm = (X k).length := fun k => rfl
  have step : ∀ k < t, X (k + 1) =
      if (X k).head? = some (flipLetter (f k)) then
        (if (X k).getLast? = some (f k) then (X k).tail.dropLast
          else (X k).tail ++ [flipLetter (f k)])
      else (if (X k).getLast? = some (f k) then f k :: (X k).dropLast
          else f k :: X k ++ [flipLetter (f k)]) := by
    intro k hk
    simp only [hXdef]; rw [hu k hk]; exact toWord_conj (f k) (hne k hk.le)
  -- the cons and snoc forms
  have hcons : ∀ k, (X k).head? = some (flipLetter (f k)) →
      X k = flipLetter (f k) :: (X k).tail := fun k h => List.eq_cons_of_mem_head? h
  have hsnoc : ∀ k, (X k).getLast? = some (f k) → X k = (X k).dropLast ++ [f k] :=
    fun k h => (List.dropLast_append_getLast? _ h).symm
  -- lengths
  have lenD : ∀ k < t, (X k).head? = some (flipLetter (f k)) → (X k).getLast? = some (f k) →
      (X (k + 1)).length + 2 = (X k).length := by
    intro k hk h1 h2
    rw [step k hk]; simp only [h1, h2, ↓reduceIte]
    have e := hcons k h1
    have hT : (X k).tail ≠ [] := by
      intro hT
      rw [hT] at e
      rw [e] at h2
      simp only [List.getLast?_singleton, Option.some.injEq] at h2
      exact flipLetter_ne _ h2
    have h3 := List.length_pos_iff.2 hT
    rw [List.length_tail] at h3
    rw [List.length_dropLast, List.length_tail]
    omega
  have lenF : ∀ k < t, (X k).head? = some (flipLetter (f k)) → ¬ (X k).getLast? = some (f k) →
      (X (k + 1)).length = (X k).length := by
    intro k hk h1 h2
    rw [step k hk]; simp only [h1, h2, ↓reduceIte]
    rw [List.length_append, List.length_tail, List.length_singleton]
    have := List.length_pos_iff.2 (hXne k hk.le)
    omega
  have lenB : ∀ k < t, ¬ (X k).head? = some (flipLetter (f k)) → (X k).getLast? = some (f k) →
      (X (k + 1)).length = (X k).length := by
    intro k hk h1 h2
    rw [step k hk]; simp only [h1, h2, ↓reduceIte]
    rw [List.length_cons, List.length_dropLast]
    have := List.length_pos_iff.2 (hXne k hk.le)
    omega
  have lenU : ∀ k < t, ¬ (X k).head? = some (flipLetter (f k)) →
      ¬ (X k).getLast? = some (f k) → (X (k + 1)).length = (X k).length + 2 := by
    intro k hk h1 h2
    rw [step k hk]; simp only [h1, h2, ↓reduceIte]
    simp
  -- transitions
  have tU : ∀ k, k + 1 < t → ¬ (X k).head? = some (flipLetter (f k)) →
      ¬ (X k).getLast? = some (f k) →
      ¬ (X (k + 1)).head? = some (flipLetter (f (k + 1))) ∧
        ¬ (X (k + 1)).getLast? = some (f (k + 1)) := by
    intro k hk h1 h2
    rw [step k (by omega)]; simp only [h1, h2, ↓reduceIte]
    constructor
    · simp only [List.cons_append, List.head?_cons, Option.some.injEq]
      intro e
      apply hred k hk
      rw [e, flipLetter_flipLetter]
    · rw [List.getLast?_concat, Option.some.injEq]
      intro e
      exact hred k hk e.symm
  have tF : ∀ k, k + 1 < t → (X k).head? = some (flipLetter (f k)) →
      ¬ (X k).getLast? = some (f k) → ¬ (X (k + 1)).getLast? = some (f (k + 1)) := by
    intro k hk h1 h2
    rw [step k (by omega)]; simp only [h1, h2, ↓reduceIte]
    rw [List.getLast?_concat, Option.some.injEq]
    intro e
    exact hred k hk e.symm
  have tB : ∀ k, k + 1 < t → ¬ (X k).head? = some (flipLetter (f k)) →
      (X k).getLast? = some (f k) → ¬ (X (k + 1)).head? = some (flipLetter (f (k + 1))) := by
    intro k hk h1 h2
    rw [step k (by omega)]; simp only [h1, h2, ↓reduceIte]
    rw [List.head?_cons, Option.some.injEq]
    intro e
    apply hred k hk
    rw [e, flipLetter_flipLetter]
  -- rotations
  have rF : ∀ k < t, (X k).head? = some (flipLetter (f k)) → ¬ (X k).getLast? = some (f k) →
      X (k + 1) = (X k).rotate 1 := by
    intro k hk h1 h2
    rw [step k hk]; simp only [h1, h2, ↓reduceIte]
    conv_rhs => rw [hcons k h1]
    simp
  have rB : ∀ k < t, ¬ (X k).head? = some (flipLetter (f k)) → (X k).getLast? = some (f k) →
      X k = (X (k + 1)).rotate 1 := by
    intro k hk h1 h2
    rw [step k hk]; simp only [h1, h2, ↓reduceIte]
    conv_lhs => rw [hsnoc k h2]
    simp
  -- the three phases
  obtain ⟨i, hit, hi1, hi2⟩ := exists_first
    (fun k => (X k).head? = some (flipLetter (f k)) ∧ (X k).getLast? = some (f k)) t
  obtain ⟨m, hmt, hm1, hm2⟩ := exists_first
    (fun m => ¬ (¬ (X (i + m)).head? = some (flipLetter (f (i + m))) ∧
      ¬ (X (i + m)).getLast? = some (f (i + m)))) (t - i)
  set j := i + m with hj
  have hjt : j ≤ t := by omega
  have hflat : ∀ k, i ≤ k → k < j →
      ((X k).head? = some (flipLetter (f k)) ∧ ¬ (X k).getLast? = some (f k)) ∨
      (¬ (X k).head? = some (flipLetter (f k)) ∧ (X k).getLast? = some (f k)) := by
    intro k hik hkj
    induction k, hik using Nat.le_induction with
    | base =>
      have h1 := hi2 (by omega)
      have h2 := hm1 0 (by omega)
      simp only [Nat.add_zero] at h2
      tauto
    | succ k hik ih =>
      have h2 := hm1 (k + 1 - i) (by omega)
      rw [show i + (k + 1 - i) = k + 1 by omega] at h2
      rcases ih (by omega) with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · have := tF k (by omega) a1 a2
        tauto
      · have := tB k (by omega) a1 a2
        tauto
  have hup : ∀ k, j ≤ k → k < t →
      ¬ (X k).head? = some (flipLetter (f k)) ∧ ¬ (X k).getLast? = some (f k) := by
    intro k hjk hkt
    induction k, hjk using Nat.le_induction with
    | base =>
      have := hm2 (by omega)
      simp only [not_not] at this
      exact this
    | succ k hjk ih =>
      obtain ⟨a1, a2⟩ := ih (by omega)
      exact tU k hkt a1 a2
  -- lengths in the three phases
  have nD : ∀ k ≤ i, (X k).length + 2 * k = (X 0).length := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨a1, a2⟩ := hi1 k (by omega)
      have := lenD k (by omega) a1 a2
      have := ih (by omega)
      omega
  have nF : ∀ k, i ≤ k → k ≤ j → (X k).length = (X i).length := by
    intro k hik hkj
    induction k, hik using Nat.le_induction with
    | base => rfl
    | succ k hik ih =>
      rw [← ih (by omega)]
      rcases hflat k hik (by omega) with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact lenF k (by omega) a1 a2
      · exact lenB k (by omega) a1 a2
  have nU : ∀ k, j ≤ k → k ≤ t → (X k).length = (X j).length + 2 * (k - j) := by
    intro k hjk hkt
    induction k, hjk using Nat.le_induction with
    | base => simp
    | succ k hjk ih =>
      obtain ⟨a1, a2⟩ := hup k hjk (by omega)
      rw [lenU k (by omega) a1 a2, ih (by omega)]
      omega
  set p := (X i).length with hp
  have hp0 : 0 < p := List.length_pos_iff.2 (hXne i hit)
  refine ⟨i, j, p, by omega, hjt, ?_, ?_, hp0, ?_, ?_⟩
  · rw [hnorm, ← nD i le_rfl]
  · rw [hnorm, nU t (by omega) le_rfl, nF j (by omega) le_rfl]
  · intro k hk
    rw [hnorm, hnorm, hnorm]
    rcases Nat.lt_or_ge k i with h1 | h1
    · have := nD k h1.le
      exact le_max_of_le_left (by omega)
    · rcases Nat.lt_or_ge k j with h2 | h2
      · have := nF k h1 h2.le
        have := nD i le_rfl
        exact le_max_of_le_left (by omega)
      · have := nU k h2 hk
        have := nU t (by omega) le_rfl
        exact le_max_of_le_right (by omega)
  · intro k hik hkp
    rcases hflat k hik (by omega) with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · -- rotations to the left
      have cF : ∀ n, k + n < j → (X (k + n)).head? = some (flipLetter (f (k + n))) ∧
          ¬ (X (k + n)).getLast? = some (f (k + n)) := by
        intro n hn
        induction n with
        | zero => exact ⟨a1, a2⟩
        | succ n ih =>
          obtain ⟨b1, b2⟩ := ih (by omega)
          have := tF (k + n) (by omega) b1 b2
          rw [← Nat.add_assoc]
          rcases hflat (k + n + 1) (by omega) (by omega) with h | h
          · exact h
          · exact absurd h.2 this
      have rot : ∀ n, k + n ≤ j → X (k + n) = (X k).rotate n := by
        intro n hn
        induction n with
        | zero => simp
        | succ n ih =>
          obtain ⟨b1, b2⟩ := cF n (by omega)
          rw [← Nat.add_assoc, rF (k + n) (by omega) b1 b2, ih (by omega), List.rotate_rotate]
      have e : X (k + p) = X k := by
        rw [rot p (by omega), rotate_of_length_eq _ _ (nF k hik (by omega))]
      have b1 := (cF p (by omega)).1
      rw [e, a1, Option.some.injEq] at b1
      exact flipLetter_injective b1.symm
    · -- rotations to the right
      have cB : ∀ n, k + n < j → ¬ (X (k + n)).head? = some (flipLetter (f (k + n))) ∧
          (X (k + n)).getLast? = some (f (k + n)) := by
        intro n hn
        induction n with
        | zero => exact ⟨a1, a2⟩
        | succ n ih =>
          obtain ⟨b1, b2⟩ := ih (by omega)
          have := tB (k + n) (by omega) b1 b2
          rw [← Nat.add_assoc]
          rcases hflat (k + n + 1) (by omega) (by omega) with h | h
          · exact absurd h.1 this
          · exact h
      have rot : ∀ n, k + n ≤ j → X k = (X (k + n)).rotate n := by
        intro n hn
        induction n with
        | zero => simp
        | succ n ih =>
          obtain ⟨b1, b2⟩ := cB n (by omega)
          rw [ih (by omega), rB (k + n) (by omega) b1 b2, List.rotate_rotate, ← Nat.add_assoc,
            Nat.add_comm 1 n]
      have e : X k = X (k + p) := by
        rw [rot p (by omega), rotate_of_length_eq _ _ (nF (k + p) (by omega) (by omega))]
      have b2 := (cB p (by omega)).2
      rw [← e, a2, Option.some.injEq] at b2
      exact b2.symm

end FreeGroupCore

/-! ### Machines -/

variable {Q : Type u} {Y : Type v} {R : Type w}

namespace Rule

variable {H : Hardware Q Y} (θ : Rule H)

/-- On a word with base `Q_iQ_i⁻¹`, a rule conjugates the tape word by `α_{i+1,θ}`. -/
theorem eraseStates_apply_of_base_pos_neg {V : Word Q Y} {i : Fin (H.N + 1)}
    (hV : H.base V = [(i, true), (i, false)]) :
    (θ.apply V).eraseStates = θ.α (i + 1) * V.eraseStates * (θ.α (i + 1))⁻¹ := by
  obtain ⟨s, l, w⟩ := V
  have hs : s = 1 := by
    have := congrArg List.length hV
    simpa [Hardware.base_length] using this
  subst hs
  simp only [Hardware.base, List.ofFn_succ, Fin.succ_zero_eq_one, List.ofFn_zero,
    List.cons.injEq, Prod.mk.injEq, and_true] at hV
  obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := hV
  simp only [Word.eraseStates, apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, Fin.castSucc_zero, Fin.succ_zero_eq_one]
  generalize l 0 = a at h0 h0' ⊢
  generalize l 1 = b at h1 h1' ⊢
  obtain ⟨q, _⟩ := a; obtain ⟨q', _⟩ := b
  simp only at h0 h0' h1 h1'
  subst h0' h1'
  simp only [after, before, h0, h1]

/-- On a word with base `Q_i⁻¹Q_i`, a rule conjugates the tape word by `ω_{i,θ}⁻¹`. -/
theorem eraseStates_apply_of_base_neg_pos {V : Word Q Y} {i : Fin (H.N + 1)}
    (hV : H.base V = [(i, false), (i, true)]) :
    (θ.apply V).eraseStates = (θ.ω i)⁻¹ * V.eraseStates * θ.ω i := by
  obtain ⟨s, l, w⟩ := V
  have hs : s = 1 := by
    have := congrArg List.length hV
    simpa [Hardware.base_length] using this
  subst hs
  simp only [Hardware.base, List.ofFn_succ, Fin.succ_zero_eq_one, List.ofFn_zero,
    List.cons.injEq, Prod.mk.injEq, and_true] at hV
  obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := hV
  simp only [Word.eraseStates, apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, Fin.castSucc_zero, Fin.succ_zero_eq_one]
  generalize l 0 = a at h0 h0' ⊢
  generalize l 1 = b at h1 h1' ⊢
  obtain ⟨q, _⟩ := a; obtain ⟨q', _⟩ := b
  simp only at h0 h0' h1 h1'
  subst h0' h1'
  simp only [after, before, h0, h1]

end Rule

namespace Hardware

variable (H : Hardware Q Y)

/-- The tape word of an admissible word with base `Q_iQ_i⁻¹` or `Q_i⁻¹Q_i` is not empty (the
word is reduced). -/
theorem eraseStates_ne_one_of_turn {V : Word Q Y} (hV : H.Admissible V) {i : Fin (H.N + 1)}
    {b : Bool} (hB : H.base V = [(i, b), (i, !b)]) : V.eraseStates ≠ 1 := by
  obtain ⟨s, l, w⟩ := V
  have hs : s = 1 := by
    have := congrArg List.length hB
    simpa [Hardware.base_length] using this
  subst hs
  simp only [Hardware.base, List.ofFn_succ, Fin.succ_zero_eq_one, List.ofFn_zero,
    List.cons.injEq, Prod.mk.injEq, and_true] at hB
  obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := hB
  have hsec := hV 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hsec
  simp only [Word.eraseStates, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one]
  generalize l 0 = a at h0 h0' hsec
  generalize l 1 = c at h1 h1' hsec
  cases hsec with
  | pos => simp at h0' h1'; simp [h0'] at h1'
  | neg => simp at h0' h1'; simp [h0'] at h1'
  | right hw1 => exact hw1
  | left hw1 => exact hw1

end Hardware

namespace SMachine

variable {S : SMachine Q Y R}

/-- One step of a computation: the word after `k + 1` steps is the word after `k` steps with the
`k`-th rule applied, and it has the base of the first word. -/
theorem Comp.run_take_succ {W W' : Word Q Y} {h : List (R × Bool)} (c : S.Comp W h W') (k : ℕ)
    (hk : k < h.length) :
    S.run W (h.take (k + 1)) = (S.rl h[k]).apply (S.run W (h.take k)) ∧
      S.base (S.run W (h.take k)) = S.base W := by
  refine ⟨?_, (c.run_take k).1.base_eq⟩
  rw [List.take_add_one, List.getElem?_eq_getElem hk, run_append]
  rfl

theorem signedLetter_injective (x : R → Y × Bool) (P : R → Prop)
    (hinj : ∀ r r', P r → P r' → (x r).1 = (x r').1 → r = r') {θ θ' : R × Bool} (hθ : P θ.1)
    (hθ' : P θ'.1) (e : signedLetter x θ = signedLetter x θ') : θ = θ' := by
  have h1 : θ.1 = θ'.1 := hinj _ _ hθ hθ' (by
    have := congrArg Prod.fst e; rwa [signedLetter_fst, signedLetter_fst] at this)
  obtain ⟨r, b⟩ := θ; obtain ⟨r', b'⟩ := θ'
  simp only at h1; subst h1
  cases b <;> cases b' <;> simp_all [signedLetter] <;>
    (have := congrArg Prod.snd e; simp at this)

/-- The history part of Lemma 2.5: if the copy `L` of the history `h` (by an injective map) has
its letters periodic with period `p` between positions `i` and `j`, then `h = H₁ H₂^ℓ H₃` with
`‖H₁‖ ≤ i + p/2`, `‖H₂‖ ≤ p`, `‖H₃‖ ≤ (t - j) + p/2`. -/
theorem exists_history_decomp {β : Type*} (h : List (R × Bool)) (g : R × Bool → β)
    (hg : ∀ θ ∈ h, ∀ θ' ∈ h, g θ = g θ' → θ = θ') (i j p : ℕ) (hij : i ≤ j)
    (hjt : j ≤ h.length) (hp : 0 < p)
    (hper : ∀ k (hk : k + p < h.length), i ≤ k → k + p < j → g h[k + p] = g h[k]) :
    ∃ H₁ H₂ H₃ : List (R × Bool), ∃ ℓ : ℕ, h = H₁ ++ (List.replicate ℓ H₂).flatten ++ H₃ ∧
      2 * H₁.length ≤ 2 * i + p ∧ H₂.length ≤ p ∧ 2 * H₃.length ≤ p + 2 * (h.length - j) := by
  set M := (h.drop i).take (j - i) with hM
  have hMlen : M.length = j - i := by simp [hM]; omega
  obtain ⟨A, B, C, ℓ, hABC, hA, hB, hC⟩ := exists_periodic_decomp M p hp (by
    intro k hk
    simp only [hM, List.getElem_take, List.getElem_drop]
    have hk' : i + k + p < h.length := by rw [hMlen] at hk; omega
    have := hper (i + k) hk' (by omega) (by rw [hMlen] at hk; omega)
    simp only [← Nat.add_assoc]
    exact hg _ (List.getElem_mem _) _ (List.getElem_mem _) this)
  refine ⟨h.take i ++ A, B, C ++ h.drop j, ℓ, ?_, ?_, hB, ?_⟩
  · have e0 : h.drop j = (h.drop i).drop (j - i) := by
      rw [List.drop_drop, Nat.add_sub_cancel' hij]
    have e1 : h = h.take i ++ (M ++ h.drop j) := by
      rw [e0, hM, List.take_append_drop, List.take_append_drop]
    rw [hABC] at e1
    exact e1.trans (by simp)
  · simp only [List.length_append, List.length_take]; omega
  · simp only [List.length_append, List.length_drop]; omega

variable [DecidableEq Y]

/-- **Lemma 2.5 of 2509.17841** (Lemma 3.4 of 2010.05381), base `Q_iQ_i⁻¹`. Let
`W → ⋯ → W'` be a reduced computation with base `Q_iQ_i⁻¹` and history `h` in rules from a set `P`
of positive rules, where each rule `r ∈ P` multiplies the `Q_iQ_{i+1}`-sector on the left by the
letter `x r` (`α_{i+1,r} = x r`), different rules using different letters of `Y` (`hinj`). Let
`u_k` be the tape word after `k` steps. Then `‖u_k‖ ≤ max(‖u_0‖, ‖u_t‖)`, and `h = H₁ H₂^ℓ H₃`
with `2‖H₁‖ ≤ ‖u_0‖`, `‖H₂‖ ≤ min(‖u_0‖, ‖u_t‖)`, `2‖H₃‖ ≤ ‖u_t‖`. -/
theorem ReducedComp.lemma_2_5_left {W W' : Word Q Y} {h : List (R × Bool)}
    (c : S.ReducedComp W h W') {i : Fin (S.N + 1)} (hB : S.base W = [(i, true), (i, false)])
    (P : R → Prop) (x : R → Y × Bool) (hP : ∀ θ ∈ h, P θ.1)
    (hx : ∀ r, P r → (S.rule r).α (i + 1) = FreeGroup.mk [x r])
    (hinj : ∀ r r', P r → P r' → (x r).1 = (x r').1 → r = r') :
    (∀ k ≤ h.length,
      (S.run W (h.take k)).eraseStates.norm ≤ max W.eraseStates.norm W'.eraseStates.norm) ∧
    ∃ H₁ H₂ H₃ : List (R × Bool), ∃ ℓ : ℕ, h = H₁ ++ (List.replicate ℓ H₂).flatten ++ H₃ ∧
      2 * H₁.length ≤ W.eraseStates.norm ∧
      H₂.length ≤ min W.eraseStates.norm W'.eraseStates.norm ∧
      2 * H₃.length ≤ W'.eraseStates.norm := by
  rcases h.eq_nil_or_concat' with rfl | ⟨h0, θ0, rfl⟩
  · have := c.1.eq_run
    subst this
    exact ⟨fun k _ => by simp, [], [], [], 0, rfl, by simp, by simp, by simp⟩
  set h := h0 ++ [θ0]
  set L := h.map (signedLetter x) with hLdef
  set f : ℕ → Y × Bool := fun k => L.getD k (x θ0.1) with hf
  set u : ℕ → FreeGroup Y := fun k => (S.run W (h.take k)).eraseStates with hudef
  have hL : FreeGroup.IsReduced L := isReduced_map_signedLetter x P c.2 hP hinj
  have hlen : L.length = h.length := List.length_map _
  have hfk : ∀ k (hk : k < h.length), f k = signedLetter x h[k] := by
    intro k hk
    simp only [hf, hLdef]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk), Option.getD_some,
      List.getElem_map]
  have hu : ∀ k < h.length,
      u (k + 1) = FreeGroup.mk [f k] * u k * FreeGroup.mk [flipLetter (f k)] := by
    intro k hk
    obtain ⟨e1, e2⟩ := c.1.run_take_succ k hk
    simp only [hudef]
    rw [e1, Rule.eraseStates_apply_of_base_pos_neg _ (e2.trans hB), hfk k hk, mk_flipLetter]
    have hmem : h[k] ∈ h := List.getElem_mem hk
    generalize h[k] = θ at hmem ⊢
    obtain ⟨r, b⟩ := θ
    have hα := hx r (hP _ hmem)
    rw [mk_signedLetter]
    cases b
    · rw [rl_false, Rule.inv_α, hα]; simp
    · rw [rl_true, hα]; simp
  have hred : ∀ k, k + 1 < h.length → f (k + 1) ≠ flipLetter (f k) := by
    intro k hk
    rw [hfk k (by omega), hfk (k + 1) hk]
    have := ne_flipLetter_of_isReduced' hL k (by rw [hlen]; exact hk)
    simpa [hLdef] using this
  have u0 : u 0 = W.eraseStates := by simp [hudef]
  have ut : u h.length = W'.eraseStates := by
    simp only [hudef, List.take_length]; rw [c.1.eq_run]
  have h0' : u 0 ≠ 1 := by
    rw [u0]; exact S.eraseStates_ne_one_of_turn c.1.admissible_left (b := true) hB
  obtain ⟨i0, j0, p, hij, hjt, n0, nt, hp, hmax, hper⟩ := turn_core h.length f u hu hred h0'
  simp only [u0, ut] at n0 nt hmax
  refine ⟨fun k hk => by rw [← u0, ← ut]; simpa [u0, ut] using hmax k hk, ?_⟩
  obtain ⟨H₁, H₂, H₃, ℓ, e, l1, l2, l3⟩ := exists_history_decomp h (signedLetter x)
    (fun θ hθ θ' hθ' e => signedLetter_injective x P hinj (hP θ hθ) (hP θ' hθ') e)
    i0 j0 p hij hjt hp (fun k hk _ _ => by
      rw [← hfk _ hk, ← hfk _ (by omega)]
      exact hper k (by assumption) (by assumption))
  refine ⟨H₁, H₂, H₃, ℓ, e, by omega, ?_, by omega⟩
  exact le_min (by omega) (by omega)

/-- **Lemma 2.5 of 2509.17841** (Lemma 3.4 of 2010.05381), base `Q_i⁻¹Q_i`: the same, for rules
multiplying the `Q_{i-1}Q_i`-sector on the right by the letter `x r` (`ω_{i,r} = x r`). -/
theorem ReducedComp.lemma_2_5_right {W W' : Word Q Y} {h : List (R × Bool)}
    (c : S.ReducedComp W h W') {i : Fin (S.N + 1)} (hB : S.base W = [(i, false), (i, true)])
    (P : R → Prop) (x : R → Y × Bool) (hP : ∀ θ ∈ h, P θ.1)
    (hx : ∀ r, P r → (S.rule r).ω i = FreeGroup.mk [x r])
    (hinj : ∀ r r', P r → P r' → (x r).1 = (x r').1 → r = r') :
    (∀ k ≤ h.length,
      (S.run W (h.take k)).eraseStates.norm ≤ max W.eraseStates.norm W'.eraseStates.norm) ∧
    ∃ H₁ H₂ H₃ : List (R × Bool), ∃ ℓ : ℕ, h = H₁ ++ (List.replicate ℓ H₂).flatten ++ H₃ ∧
      2 * H₁.length ≤ W.eraseStates.norm ∧
      H₂.length ≤ min W.eraseStates.norm W'.eraseStates.norm ∧
      2 * H₃.length ≤ W'.eraseStates.norm := by
  rcases h.eq_nil_or_concat' with rfl | ⟨h0, θ0, rfl⟩
  · have := c.1.eq_run
    subst this
    exact ⟨fun k _ => by simp, [], [], [], 0, rfl, by simp, by simp, by simp⟩
  set h := h0 ++ [θ0]
  set L := (h.map (signedLetter x)).map flipLetter with hLdef
  set f : ℕ → Y × Bool := fun k => L.getD k (x θ0.1) with hf
  set u : ℕ → FreeGroup Y := fun k => (S.run W (h.take k)).eraseStates with hudef
  have hL : FreeGroup.IsReduced L :=
    isReduced_map_flipLetter (isReduced_map_signedLetter x P c.2 hP hinj)
  have hlen : L.length = h.length := by simp [hLdef]
  have hfk : ∀ k (hk : k < h.length), f k = flipLetter (signedLetter x h[k]) := by
    intro k hk
    simp only [hf, hLdef]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk), Option.getD_some,
      List.getElem_map, List.getElem_map]
  have hu : ∀ k < h.length,
      u (k + 1) = FreeGroup.mk [f k] * u k * FreeGroup.mk [flipLetter (f k)] := by
    intro k hk
    obtain ⟨e1, e2⟩ := c.1.run_take_succ k hk
    simp only [hudef]
    rw [e1, Rule.eraseStates_apply_of_base_neg_pos _ (e2.trans hB), hfk k hk,
      flipLetter_flipLetter, mk_flipLetter]
    have hmem : h[k] ∈ h := List.getElem_mem hk
    generalize h[k] = θ at hmem ⊢
    obtain ⟨r, b⟩ := θ
    have hω := hx r (hP _ hmem)
    rw [mk_signedLetter]
    cases b
    · rw [rl_false, Rule.inv_ω, hω]; simp
    · rw [rl_true, hω]; simp
  have hred : ∀ k, k + 1 < h.length → f (k + 1) ≠ flipLetter (f k) := by
    intro k hk
    have := ne_flipLetter_of_isReduced' hL k (by rw [hlen]; exact hk)
    have e1 := hfk k (by omega)
    have e2 := hfk (k + 1) hk
    simp only [hLdef, List.getElem_map] at this
    rw [e1, e2]; exact this
  have u0 : u 0 = W.eraseStates := by simp [hudef]
  have ut : u h.length = W'.eraseStates := by
    simp only [hudef, List.take_length]; rw [c.1.eq_run]
  have h0' : u 0 ≠ 1 := by
    rw [u0]; exact S.eraseStates_ne_one_of_turn c.1.admissible_left (b := false) hB
  obtain ⟨i0, j0, p, hij, hjt, n0, nt, hp, hmax, hper⟩ := turn_core h.length f u hu hred h0'
  simp only [u0, ut] at n0 nt hmax
  refine ⟨fun k hk => by rw [← u0, ← ut]; simpa [u0, ut] using hmax k hk, ?_⟩
  obtain ⟨H₁, H₂, H₃, ℓ, e, l1, l2, l3⟩ := exists_history_decomp h
    (fun θ => flipLetter (signedLetter x θ))
    (fun θ hθ θ' hθ' e => signedLetter_injective x P hinj (hP θ hθ) (hP θ' hθ')
      (flipLetter_injective e))
    i0 j0 p hij hjt hp (fun k hk _ _ => by
      rw [← hfk _ hk, ← hfk _ (by omega)]
      exact hper k (by assumption) (by assumption))
  refine ⟨H₁, H₂, H₃, ℓ, e, by omega, ?_, by omega⟩
  exact le_min (by omega) (by omega)

end SMachine

end SMachineEmulation
