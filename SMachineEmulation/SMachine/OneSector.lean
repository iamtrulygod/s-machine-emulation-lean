/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.Basic

/-!
# Computations in one sector

Lemma 2.3 of 2509.17841 (Lemma 3.3 of 2010.05381; Lemma 2.7 of reference [15] there):
a reduced computation with the two-letter base `Q_{i-1}Q_i` in which every rule multiplies the
sector by its own letter on the left (respectively on the right). Then

* (a) the history is the copy of the reduced form of `u_t u_0⁻¹` read from right to left
  (respectively of `u_0⁻¹ u_t` read from left to right); in particular, if `u_0 ≡ u_t` the
  computation is empty;
* (b) `‖H‖ ≤ ‖u_0‖ + ‖u_t‖`;
* (c) if `‖u_{j-1}‖ < ‖u_j‖` for some `1 ≤ j ≤ t - 1`, then `‖u_j‖ < ‖u_{j+1}‖`;
* (d) `‖u_j‖ ≤ max(‖u_0‖, ‖u_t‖)`,

where `u_j` is the tape word of the `j`-th word of the computation. The free group part is proved
first, for a reduced word `L = x_1 ⋯ x_t` and `u_j = x_j u_{j-1}`; the right-hand half
(`u_j = u_{j-1} x_j`, `ReducedComp.lemma_2_3_right`) follows by passing to inverses.

Sectors are numbered as in the papers: the `Q_{i-1}Q_i`-sector is sector `i`, so the base
`Q_{i-1}Q_i` is `[(i, true), (i + 1, true)]` with `i` the part of the first letter.
-/

namespace SMachineEmulation

open FreeGroup

universe u v w

section FreeGroupCore

variable {α : Type*}

theorem isReduced_reverse {L : List (α × Bool)} (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced L.reverse := by
  unfold FreeGroup.IsReduced at *
  rw [List.isChain_reverse]
  exact h.imp fun a b hab hba => (hab hba.symm).symm

variable (L : List (α × Bool)) (u : ℕ → FreeGroup α)
  (hu : ∀ k (hk : k < L.length), u (k + 1) = FreeGroup.mk [L[k]] * u k)
include hu

theorem eq_mk_reverse_take : ∀ k ≤ L.length, u k = FreeGroup.mk (L.take k).reverse * u 0
  | 0, _ => by rw [List.take_zero, List.reverse_nil, ← FreeGroup.one_eq_mk, one_mul]
  | k + 1, hk => by
    rw [hu k hk, eq_mk_reverse_take k (by omega), ← mul_assoc, FreeGroup.mul_mk,
      List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.reverse_append,
      List.reverse_singleton]

variable {L} [DecidableEq α]

/-- Lemma 2.3(a), free group part: `u_t u_0⁻¹` is the reduced word `x_t ⋯ x_1`. -/
theorem toWord_mul_inv_of_steps (hL : FreeGroup.IsReduced L) :
    (u L.length * (u 0)⁻¹).toWord = L.reverse := by
  rw [eq_mk_reverse_take L u hu _ le_rfl, List.take_length, mul_inv_cancel_right,
    FreeGroup.toWord_mk, (isReduced_reverse hL).reduce_eq]

/-- Lemma 2.3(b), free group part. -/
theorem length_le_of_steps (hL : FreeGroup.IsReduced L) :
    L.length ≤ (u 0).norm + (u L.length).norm := by
  have h1 : L.length = (u L.length * (u 0)⁻¹).norm := by
    rw [FreeGroup.norm, toWord_mul_inv_of_steps u hu hL, List.length_reverse]
  calc L.length = (u L.length * (u 0)⁻¹).norm := h1
    _ ≤ (u L.length).norm + (u 0)⁻¹.norm := FreeGroup.norm_mul_le _ _
    _ = (u 0).norm + (u L.length).norm := by rw [FreeGroup.norm_inv_eq, add_comm]

/-- Lemma 2.3(c), free group part: once the length grows it keeps growing. -/
theorem norm_lt_of_steps (hL : FreeGroup.IsReduced L) {k : ℕ} (hk : k + 1 < L.length)
    (hlt : (u k).norm < (u (k + 1)).norm) : (u (k + 1)).norm < (u (k + 2)).norm := by
  have e1 := hu k (by omega)
  have e2 := hu (k + 1) hk
  have t1 : (u (k + 1)).toWord = L[k] :: (u k).toWord := by
    rw [e1, FreeGroup.toWord_mk_mul_eq]
    split_ifs with hc
    · exfalso
      have : (u (k + 1)).norm = ((u k).toWord.tail).length := by
        rw [FreeGroup.norm, e1, FreeGroup.toWord_mk_mul_eq, ite_eq_left hc]
      rw [this, List.length_tail] at hlt
      exact absurd hlt (by simp [FreeGroup.norm])
    · rfl
  have hred := hL.getElem k hk
  rw [FreeGroup.norm, FreeGroup.norm, e2, FreeGroup.toWord_mk_mul_eq, t1]
  rw [ite_eq_right]
  · simp
  · simp only [List.head?_cons, Option.some.injEq]
    intro hc
    have h1 : L[k].1 = L[k + 1].1 := by rw [hc]
    have h2 := hred h1
    rw [hc] at h2
    simp at h2

omit [DecidableEq α] hu in
/-- A sequence of naturals that, once it increases, keeps increasing, is bounded by the larger of
its end values. -/
theorem le_max_of_increasing (n : ℕ → ℕ) (t : ℕ)
    (h2 : ∀ k, k + 1 < t → n k < n (k + 1) → n (k + 1) < n (k + 2)) :
    ∀ j ≤ t, n j ≤ max (n 0) (n t) := by
  have P : ∀ j ≤ t, n j ≤ n 0 ∨ ∃ k < j, n k < n (k + 1) := by
    intro j hj
    induction j with
    | zero => exact Or.inl le_rfl
    | succ j ih =>
      by_cases hs : n j < n (j + 1)
      · exact Or.inr ⟨j, by omega, hs⟩
      · rcases ih (by omega) with h | ⟨k, hk, hk'⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨k, by omega, hk'⟩
  have Q : ∀ k < t, n k < n (k + 1) → ∀ m, k ≤ m → m < t → n m < n (m + 1) := by
    intro k _ hk m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; exact hk
    | succ m hm ih => intro hmt; exact h2 m hmt (ih (by omega))
  intro j hj
  rcases P j hj with h | ⟨k, hk, hk'⟩
  · exact le_max_of_le_left h
  · apply le_max_of_le_right
    have : ∀ d, ∀ i, i + d = t → k + 1 ≤ i → n i ≤ n t := by
      intro d
      induction d with
      | zero => intro i hi _; rw [← hi]; simp
      | succ d ih =>
        intro i hi hki
        have := Q k (by omega) hk' i (by omega) (by omega)
        exact (le_of_lt this).trans (ih (i + 1) (by omega) (by omega))
    exact this (t - j) j (by omega) (by omega)

/-- Lemma 2.3(d), free group part. -/
theorem norm_le_max_of_steps (hL : FreeGroup.IsReduced L) :
    ∀ k ≤ L.length, (u k).norm ≤ max (u 0).norm (u L.length).norm :=
  le_max_of_increasing (fun k => (u k).norm) L.length fun _ hk hlt =>
    norm_lt_of_steps u hu hL hk hlt

end FreeGroupCore

variable {Q : Type u} {Y : Type v} {R : Type w}

namespace Rule

variable {H : Hardware Q Y} (θ : Rule H)

theorem after_of_pos {l : Q × Bool} (h : l.2 = true) : θ.after l = θ.α (H.part l.1 + 1) := by
  obtain ⟨q, b⟩ := l; subst h; rfl

theorem before_of_pos {l : Q × Bool} (h : l.2 = true) : θ.before l = θ.ω (H.part l.1) := by
  obtain ⟨q, b⟩ := l; subst h; rfl

/-- On a word with base `Q_{i-1}Q_i` (`i - 1 = j`), a rule multiplies the tape word by `α_{i,θ}`
on the left and by `ω_{i,θ}` on the right. -/
theorem eraseStates_apply_of_base {V : Word Q Y} {j : Fin (H.N + 1)}
    (hV : H.base V = [(j, true), (j + 1, true)]) :
    (θ.apply V).eraseStates = θ.α (j + 1) * V.eraseStates * θ.ω (j + 1) := by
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
  rw [after_of_pos θ h0', before_of_pos θ h1', h0, h1]

end Rule

namespace SMachine

variable {S : SMachine Q Y R}

/-- The words of a computation with base `Q_{i-1}Q_i`: each rule multiplies the tape word by
`α_{i,θ}` on the left and `ω_{i,θ}` on the right. -/
theorem Comp.eraseStates_step {W W' : Word Q Y} {h : List (R × Bool)} (c : S.Comp W h W')
    {j : Fin (S.N + 1)} (hB : S.base W = [(j, true), (j + 1, true)]) (k : ℕ) (hk : k < h.length) :
    (S.run W (h.take (k + 1))).eraseStates =
      (S.rl h[k]).α (j + 1) * (S.run W (h.take k)).eraseStates * (S.rl h[k]).ω (j + 1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, run_append]
  simp only [Option.toList_some, run_cons, run_nil]
  apply Rule.eraseStates_apply_of_base
  rw [((c.run_take k).1.base_eq), hB]

/-- The signed letter by which a signed rule multiplies the sector, if the positive rule `r`
multiplies it by `x r`. -/
def signedLetter (x : R → Y × Bool) (θ : R × Bool) : Y × Bool :=
  if θ.2 then x θ.1 else ((x θ.1).1, !(x θ.1).2)

theorem isReduced_map_signedLetter (x : R → Y × Bool) (P : R → Prop) {h : List (R × Bool)}
    (hh : FreeGroup.IsReduced h) (hP : ∀ θ ∈ h, P θ.1)
    (hinj : ∀ r r', P r → P r' → (x r).1 = (x r').1 → r = r') :
    FreeGroup.IsReduced (h.map (signedLetter x)) := by
  unfold FreeGroup.IsReduced at *
  rw [List.isChain_map]
  rw [List.IsChain.iff_mem] at hh
  refine hh.imp ?_
  rintro ⟨r, b⟩ ⟨r', b'⟩ ⟨hm, hm', hred⟩ heq
  have hr : r = r' := hinj r r' (hP _ hm) (hP _ hm') (by
    simpa [signedLetter, apply_ite] using heq)
  subst hr
  have := hred rfl
  simp only at this; subst this; rfl

variable [DecidableEq Y]

/-- **Lemma 2.3 of 2509.17841** (Lemma 3.3 of 2010.05381), rules multiplying on the left. Let
`W → ⋯ → W'` be a reduced computation with base `Q_{i-1}Q_i` and history `h` in rules from a set
`P` of positive rules, where each rule `r ∈ P` multiplies the sector on the left by the letter
`x r` (`α_{i,r} = x r`, `ω_{i,r} = 1`) and different rules of `P` use different letters of
`Y_i ∪ Y_i⁻¹` with `X ∩ X⁻¹ = ∅` (`hinj`). Let `u_k` be the tape word after `k` steps. Then
(a) the reduced form of `u_t u_0⁻¹` is the copy of `h` read from right to left, (b)
`‖h‖ ≤ ‖u_0‖ + ‖u_t‖`, (c) if `‖u_k‖ < ‖u_{k+1}‖` and `k + 1 < t` then `‖u_{k+1}‖ < ‖u_{k+2}‖`,
(d) `‖u_k‖ ≤ max(‖u_0‖, ‖u_t‖)`. -/
theorem ReducedComp.lemma_2_3_left {W W' : Word Q Y} {h : List (R × Bool)}
    (c : S.ReducedComp W h W') {j : Fin (S.N + 1)} (hB : S.base W = [(j, true), (j + 1, true)])
    (P : R → Prop) (x : R → Y × Bool) (hP : ∀ θ ∈ h, P θ.1)
    (hx : ∀ r, P r → (S.rule r).α (j + 1) = FreeGroup.mk [x r] ∧ (S.rule r).ω (j + 1) = 1)
    (hinj : ∀ r r', P r → P r' → (x r).1 = (x r').1 → r = r') :
    (W'.eraseStates * W.eraseStates⁻¹).toWord = (h.map (signedLetter x)).reverse ∧
    h.length ≤ W.eraseStates.norm + W'.eraseStates.norm ∧
    (∀ k, k + 1 < h.length → (S.run W (h.take k)).eraseStates.norm <
        (S.run W (h.take (k + 1))).eraseStates.norm →
      (S.run W (h.take (k + 1))).eraseStates.norm < (S.run W (h.take (k + 2))).eraseStates.norm) ∧
    ∀ k ≤ h.length,
      (S.run W (h.take k)).eraseStates.norm ≤ max W.eraseStates.norm W'.eraseStates.norm := by
  set L := h.map (signedLetter x) with hLdef
  set u : ℕ → FreeGroup Y := fun k => (S.run W (h.take k)).eraseStates with hudef
  have hL : FreeGroup.IsReduced L := isReduced_map_signedLetter x P c.2 hP hinj
  have hlen : L.length = h.length := List.length_map _
  have hu : ∀ k (hk : k < L.length), u (k + 1) = FreeGroup.mk [L[k]] * u k := by
    intro k hk
    rw [hlen] at hk
    simp only [hudef]
    rw [c.1.eraseStates_step hB k hk]
    have hmem : h[k] ∈ h := List.getElem_mem hk
    simp only [hLdef, List.getElem_map]
    generalize h[k] = θ at hmem ⊢
    obtain ⟨r, b⟩ := θ
    obtain ⟨hα, hω⟩ := hx r (hP _ hmem)
    cases b
    · rw [rl_false, Rule.inv_α, Rule.inv_ω, hα, hω, inv_one, mul_one, FreeGroup.inv_mk]
      rfl
    · rw [rl_true, hα, hω, mul_one]
      rfl
  have u0 : u 0 = W.eraseStates := by simp [hudef]
  have ut : u L.length = W'.eraseStates := by
    simp only [hudef, hlen, List.take_length]; rw [c.1.eq_run]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← u0, ← ut]; exact toWord_mul_inv_of_steps u hu hL
  · rw [← u0, ← ut, ← hlen]; exact length_le_of_steps u hu hL
  · intro k hk hlt
    exact norm_lt_of_steps u hu hL (by omega) hlt
  · intro k hk
    rw [← u0, ← ut]
    exact norm_le_max_of_steps u hu hL k (by omega)

/-- Lemma 2.3(a) of 2509.17841, the case `u_0 ≡ u_t`: such a computation is empty. -/
theorem ReducedComp.eq_nil_of_left {W W' : Word Q Y} {h : List (R × Bool)}
    (c : S.ReducedComp W h W') {j : Fin (S.N + 1)} (hB : S.base W = [(j, true), (j + 1, true)])
    (P : R → Prop) (x : R → Y × Bool) (hP : ∀ θ ∈ h, P θ.1)
    (hx : ∀ r, P r → (S.rule r).α (j + 1) = FreeGroup.mk [x r] ∧ (S.rule r).ω (j + 1) = 1)
    (hinj : ∀ r r', P r → P r' → (x r).1 = (x r').1 → r = r')
    (he : W'.eraseStates = W.eraseStates) : h = [] := by
  have := (c.lemma_2_3_left hB P x hP hx hinj).1
  rw [he, mul_inv_cancel, FreeGroup.toWord_one] at this
  have := congrArg List.length this
  simpa using this.symm

end SMachine

/-! ### Rules multiplying on the right

The right-hand half of Lemma 2.3 is reduced to the left-hand half by passing to the inverses
`u_j⁻¹` of the tape words: if `u_{j+1} = u_j x_{j+1}`, then `u_{j+1}⁻¹ = x_{j+1}⁻¹ u_j⁻¹`. -/

section FreeGroupCoreRight

variable {α : Type*}

/-- the inverse `a⁻¹` of a signed letter `a` -/
def flipLetter (p : α × Bool) : α × Bool := (p.1, !p.2)

theorem mk_flipLetter (p : α × Bool) :
    FreeGroup.mk [flipLetter p] = (FreeGroup.mk [p])⁻¹ := by
  rw [FreeGroup.inv_mk]; simp [FreeGroup.invRev, flipLetter]

theorem isReduced_map_flipLetter {L : List (α × Bool)} (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (L.map flipLetter) := by
  unfold FreeGroup.IsReduced at *
  rw [List.isChain_map]
  exact h.imp fun a b hab e => by simpa [flipLetter] using hab e

variable [DecidableEq α] {L : List (α × Bool)} (u : ℕ → FreeGroup α)
  (hu : ∀ k (hk : k < L.length), u (k + 1) = u k * FreeGroup.mk [L[k]])
include hu

omit [DecidableEq α] in
theorem inv_steps_of_steps_right : ∀ k (hk : k < (L.map flipLetter).length),
    (fun k => (u k)⁻¹) (k + 1) = FreeGroup.mk [(L.map flipLetter)[k]] * (fun k => (u k)⁻¹) k := by
  intro k hk
  simp only [List.getElem_map, mk_flipLetter]
  rw [hu k (by simpa using hk), mul_inv_rev]

/-- Lemma 2.3(a), free group part, rules multiplying on the right: `u_0⁻¹ u_t` is the reduced
word `x_1 ⋯ x_t`. -/
theorem toWord_inv_mul_of_steps_right (hL : FreeGroup.IsReduced L) :
    ((u 0)⁻¹ * u L.length).toWord = L := by
  have := toWord_mul_inv_of_steps (fun k => (u k)⁻¹) (inv_steps_of_steps_right u hu)
    (isReduced_map_flipLetter hL)
  simp only [List.length_map, inv_inv] at this
  rw [show (u 0)⁻¹ * u L.length = ((u L.length)⁻¹ * u 0)⁻¹ by group, FreeGroup.toWord_inv, this]
  simp [FreeGroup.invRev, flipLetter, List.map_reverse, Function.comp_def]

/-- Lemma 2.3(b), free group part, rules multiplying on the right. -/
theorem length_le_of_steps_right (hL : FreeGroup.IsReduced L) :
    L.length ≤ (u 0).norm + (u L.length).norm := by
  have := length_le_of_steps (fun k => (u k)⁻¹) (inv_steps_of_steps_right u hu)
    (isReduced_map_flipLetter hL)
  simpa [FreeGroup.norm_inv_eq] using this

/-- Lemma 2.3(c), free group part, rules multiplying on the right. -/
theorem norm_lt_of_steps_right (hL : FreeGroup.IsReduced L) {k : ℕ} (hk : k + 1 < L.length)
    (hlt : (u k).norm < (u (k + 1)).norm) : (u (k + 1)).norm < (u (k + 2)).norm := by
  have := norm_lt_of_steps (fun k => (u k)⁻¹) (inv_steps_of_steps_right u hu)
    (isReduced_map_flipLetter hL) (k := k) (by simpa using hk)
    (by simpa [FreeGroup.norm_inv_eq] using hlt)
  simpa [FreeGroup.norm_inv_eq] using this

/-- Lemma 2.3(d), free group part, rules multiplying on the right. -/
theorem norm_le_max_of_steps_right (hL : FreeGroup.IsReduced L) :
    ∀ k ≤ L.length, (u k).norm ≤ max (u 0).norm (u L.length).norm := by
  intro k hk
  have := norm_le_max_of_steps (fun k => (u k)⁻¹) (inv_steps_of_steps_right u hu)
    (isReduced_map_flipLetter hL) k (by simpa using hk)
  simpa [FreeGroup.norm_inv_eq] using this

end FreeGroupCoreRight

namespace SMachine

variable {S : SMachine Q Y R} [DecidableEq Y]

/-- **Lemma 2.3 of 2509.17841** (Lemma 3.3 of 2010.05381), rules multiplying on the right. Let
`W → ⋯ → W'` be a reduced computation with base `Q_{i-1}Q_i` and history `h` in rules from a set
`P` of positive rules, where each rule `r ∈ P` multiplies the sector on the right by the letter
`x r` (`α_{i,r} = 1`, `ω_{i,r} = x r`) and different rules of `P` use different letters of
`Y_i ∪ Y_i⁻¹` with `X ∩ X⁻¹ = ∅` (`hinj`). Let `u_k` be the tape word after `k` steps. Then
(a) the reduced form of `u_0⁻¹ u_t` is the copy of `h` read from left to right, (b)
`‖h‖ ≤ ‖u_0‖ + ‖u_t‖`, (c) if `‖u_k‖ < ‖u_{k+1}‖` and `k + 1 < t` then `‖u_{k+1}‖ < ‖u_{k+2}‖`,
(d) `‖u_k‖ ≤ max(‖u_0‖, ‖u_t‖)`. -/
theorem ReducedComp.lemma_2_3_right {W W' : Word Q Y} {h : List (R × Bool)}
    (c : S.ReducedComp W h W') {j : Fin (S.N + 1)} (hB : S.base W = [(j, true), (j + 1, true)])
    (P : R → Prop) (x : R → Y × Bool) (hP : ∀ θ ∈ h, P θ.1)
    (hx : ∀ r, P r → (S.rule r).α (j + 1) = 1 ∧ (S.rule r).ω (j + 1) = FreeGroup.mk [x r])
    (hinj : ∀ r r', P r → P r' → (x r).1 = (x r').1 → r = r') :
    (W.eraseStates⁻¹ * W'.eraseStates).toWord = h.map (signedLetter x) ∧
    h.length ≤ W.eraseStates.norm + W'.eraseStates.norm ∧
    (∀ k, k + 1 < h.length → (S.run W (h.take k)).eraseStates.norm <
        (S.run W (h.take (k + 1))).eraseStates.norm →
      (S.run W (h.take (k + 1))).eraseStates.norm < (S.run W (h.take (k + 2))).eraseStates.norm) ∧
    ∀ k ≤ h.length,
      (S.run W (h.take k)).eraseStates.norm ≤ max W.eraseStates.norm W'.eraseStates.norm := by
  set L := h.map (signedLetter x) with hLdef
  set u : ℕ → FreeGroup Y := fun k => (S.run W (h.take k)).eraseStates with hudef
  have hL : FreeGroup.IsReduced L := isReduced_map_signedLetter x P c.2 hP hinj
  have hlen : L.length = h.length := List.length_map _
  have hu : ∀ k (hk : k < L.length), u (k + 1) = u k * FreeGroup.mk [L[k]] := by
    intro k hk
    rw [hlen] at hk
    simp only [hudef]
    rw [c.1.eraseStates_step hB k hk]
    have hmem : h[k] ∈ h := List.getElem_mem hk
    simp only [hLdef, List.getElem_map]
    generalize h[k] = θ at hmem ⊢
    obtain ⟨r, b⟩ := θ
    obtain ⟨hα, hω⟩ := hx r (hP _ hmem)
    cases b
    · rw [rl_false, Rule.inv_α, Rule.inv_ω, hα, hω, inv_one, one_mul, FreeGroup.inv_mk]
      rfl
    · rw [rl_true, hα, hω, one_mul]
      rfl
  have u0 : u 0 = W.eraseStates := by simp [hudef]
  have ut : u L.length = W'.eraseStates := by
    simp only [hudef, hlen, List.take_length]; rw [c.1.eq_run]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← u0, ← ut]; exact toWord_inv_mul_of_steps_right u hu hL
  · rw [← u0, ← ut, ← hlen]; exact length_le_of_steps_right u hu hL
  · intro k hk hlt
    exact norm_lt_of_steps_right u hu hL (by omega) hlt
  · intro k hk
    rw [← u0, ← ut]
    exact norm_le_max_of_steps_right u hu hL k (by omega)

/-- Lemma 2.3(a) of 2509.17841, rules multiplying on the right, the case `u_0 ≡ u_t`: such a
computation is empty. -/
theorem ReducedComp.eq_nil_of_right {W W' : Word Q Y} {h : List (R × Bool)}
    (c : S.ReducedComp W h W') {j : Fin (S.N + 1)} (hB : S.base W = [(j, true), (j + 1, true)])
    (P : R → Prop) (x : R → Y × Bool) (hP : ∀ θ ∈ h, P θ.1)
    (hx : ∀ r, P r → (S.rule r).α (j + 1) = 1 ∧ (S.rule r).ω (j + 1) = FreeGroup.mk [x r])
    (hinj : ∀ r r', P r → P r' → (x r).1 = (x r').1 → r = r')
    (he : W'.eraseStates = W.eraseStates) : h = [] := by
  have := (c.lemma_2_3_right hB P x hP hx hinj).1
  rw [he, inv_mul_cancel, FreeGroup.toWord_one] at this
  have := congrArg List.length this
  simpa using this.symm

end SMachine

end SMachineEmulation
