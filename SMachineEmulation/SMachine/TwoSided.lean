/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.OneSector

/-!
# Computations in one sector, rules multiplying on both sides

Lemma 2.4 of 2509.17841 (Lemma 2.8 of reference [15] there): a reduced computation with the
two-letter base `Q_{i-1}Q_i` in which every rule multiplies the sector on the left by a letter of
`X_ℓ^{±1}` and on the right by a letter of `X_r^{±1}`, where `X_ℓ` and `X_r` are disjoint copies of
one set `X` of letters and each rule has its own letter of `X`. Then, with `u_j` the tape word of
the `j`-th word,

* (a) if `‖u_{j-1}‖ < ‖u_j‖` for some `1 ≤ j ≤ t - 1`, then `‖u_j‖ < ‖u_{j+1}‖` (the paper writes
  `0 ≤ j ≤ t - 1`; `u_{-1}` is not defined);
* (b) `‖u_j‖ ≤ max(‖u_0‖, ‖u_t‖)`;
* (c) `‖H‖ ≤ (‖u_0‖ + ‖u_t‖) / 2`.

The free group part is proved first: if `u_j = a_j u_{j-1} b_j` where `a_1 ⋯ a_t` and `b_1 ⋯ b_t`
are reduced words over disjoint alphabets, then `u_t = (a_t ⋯ a_1) u_0 (b_1 ⋯ b_t)`, and (c) comes
from `‖A‖ + ‖B‖ ≤ ‖A u B‖ + ‖u‖` for `A`, `B` over disjoint alphabets, proved with the
homomorphisms that delete the letters outside an alphabet (`proj`).
-/

namespace SMachineEmulation

open FreeGroup

universe u v w

section Projection

variable {α : Type*}

/-- The endomorphism of `F(α)` deleting the letters `a` with `p a = false`. -/
def proj (p : α → Bool) : FreeGroup α →* FreeGroup α :=
  FreeGroup.lift fun a => if p a then FreeGroup.of a else 1

theorem proj_mk (p : α → Bool) (L : List (α × Bool)) :
    proj p (FreeGroup.mk L) = FreeGroup.mk (L.filter fun x => p x.1) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [← List.singleton_append, ← FreeGroup.mul_mk, _root_.map_mul, ih, List.filter_append]
    rw [← FreeGroup.mul_mk]
    congr 1
    obtain ⟨a, b⟩ := a
    simp only [proj, FreeGroup.lift_mk, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.filter_cons, List.filter_nil]
    cases hp : p a <;> cases b <;> simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
    · rfl
    · rfl

theorem length_filter_add_length_filter_not (p : α → Bool) (L : List α) :
    (L.filter p).length + (L.filter fun a => !p a).length = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : p a <;> simp [h] <;> omega

variable [DecidableEq α]

/-- `‖x‖ ≥ ‖x|_p‖ + ‖x|_{¬p}‖`: deleting the letters outside `p`, resp. inside `p`, the two
results have lengths adding up to at most `‖x‖`. -/
theorem norm_proj_add_norm_proj_le (p : α → Bool) (x : FreeGroup α) :
    (proj p x).norm + (proj (fun a => !p a) x).norm ≤ x.norm := by
  rw [← FreeGroup.mk_toWord (x := x), proj_mk, proj_mk]
  have h1 := FreeGroup.norm_mk_le (L₁ := x.toWord.filter fun y => p y.1)
  have h2 := FreeGroup.norm_mk_le (L₁ := x.toWord.filter fun y => !p y.1)
  have h3 := length_filter_add_length_filter_not (fun y : α × Bool => p y.1) x.toWord
  rw [FreeGroup.mk_toWord]
  simp only [FreeGroup.norm] at h1 h2 ⊢
  omega

theorem proj_eq_self (p : α → Bool) {x : FreeGroup α} (hx : ∀ y ∈ x.toWord, p y.1 = true) :
    proj p x = x := by
  rw [← FreeGroup.mk_toWord (x := x), proj_mk, List.filter_eq_self.2 (by simpa using hx)]

theorem proj_eq_one (p : α → Bool) {x : FreeGroup α} (hx : ∀ y ∈ x.toWord, p y.1 = false) :
    proj p x = 1 := by
  rw [← FreeGroup.mk_toWord (x := x), proj_mk, List.filter_eq_nil_iff.2 (by simpa using hx)]
  rfl

/-- If `A` and `B` are words over disjoint alphabets (the letters of `A` satisfy `p`, those of
`B` do not), then `‖A‖ + ‖B‖ ≤ ‖A u B‖ + ‖u‖` for every `u`. -/
theorem norm_add_norm_le (p : α → Bool) {A B : FreeGroup α}
    (hA : ∀ y ∈ A.toWord, p y.1 = true) (hB : ∀ y ∈ B.toWord, p y.1 = false) (x : FreeGroup α) :
    A.norm + B.norm ≤ (A * x * B).norm + x.norm := by
  set q : α → Bool := fun a => !p a
  have e1 : proj p (A * x * B) = A * proj p x := by
    rw [_root_.map_mul, _root_.map_mul, proj_eq_self p hA, proj_eq_one p hB, mul_one]
  have e2 : proj q (A * x * B) = proj q x * B := by
    rw [_root_.map_mul, _root_.map_mul, proj_eq_one q (x := A) (by simpa [q] using hA),
      proj_eq_self q (x := B) (by simpa [q] using hB), one_mul]
  have i1 : A.norm ≤ (A * proj p x).norm + (proj p x).norm := by
    calc A.norm = ((A * proj p x) * (proj p x)⁻¹).norm := by rw [mul_inv_cancel_right]
      _ ≤ (A * proj p x).norm + (proj p x)⁻¹.norm := FreeGroup.norm_mul_le _ _
      _ = _ := by rw [FreeGroup.norm_inv_eq]
  have i2 : B.norm ≤ (proj q x).norm + (proj q x * B).norm := by
    calc B.norm = ((proj q x)⁻¹ * (proj q x * B)).norm := by rw [inv_mul_cancel_left]
      _ ≤ (proj q x)⁻¹.norm + (proj q x * B).norm := FreeGroup.norm_mul_le _ _
      _ = _ := by rw [FreeGroup.norm_inv_eq]
  have i3 := norm_proj_add_norm_proj_le p (A * x * B)
  have i4 := norm_proj_add_norm_proj_le p x
  change _ + (proj q x).norm ≤ _ at i4
  rw [e1] at i3
  change _ + (proj q (A * x * B)).norm ≤ _ at i3
  rw [e2] at i3
  omega

end Projection

section FreeGroupCore

variable {α : Type*}

theorem toWord_mk_mul' [DecidableEq α] (p : α × Bool) (x : FreeGroup α) :
    (FreeGroup.mk [p] * x).toWord =
      if x.toWord.head? = some (flipLetter p) then x.toWord.tail else p :: x.toWord := by
  obtain ⟨a, b⟩ := p; exact FreeGroup.toWord_mk_mul_eq a b x

theorem toWord_mul_mk' [DecidableEq α] (p : α × Bool) (x : FreeGroup α) :
    (x * FreeGroup.mk [p]).toWord =
      if x.toWord.getLast? = some (flipLetter p) then x.toWord.dropLast
      else x.toWord ++ [p] := by
  obtain ⟨a, b⟩ := p
  rw [FreeGroup.toWord_mul_mk_eq]; simp only [flipLetter, List.concat_eq_append]
  split_ifs with h1 <;> simp [h1]

/-- Two consecutive letters of a reduced word are not mutually inverse. -/
theorem ne_flipLetter_of_isReduced {L : List (α × Bool)} (hL : FreeGroup.IsReduced L) (k : ℕ)
    (hk : k + 1 < L.length) : L[k] ≠ flipLetter L[k + 1] := by
  intro h
  have := hL.getElem k hk
  rw [h] at this
  simp [flipLetter] at this

theorem ne_flipLetter_of_isReduced' {L : List (α × Bool)} (hL : FreeGroup.IsReduced L) (k : ℕ)
    (hk : k + 1 < L.length) : L[k + 1] ≠ flipLetter L[k] := by
  intro h
  apply ne_flipLetter_of_isReduced hL k hk
  rw [h]; simp [flipLetter]

variable [DecidableEq α]

/-- If multiplying by a letter on each side makes a word longer, nothing cancels. -/
theorem toWord_of_norm_lt {a b : α × Bool} {x : FreeGroup α}
    (h : x.norm < (FreeGroup.mk [a] * x * FreeGroup.mk [b]).norm) :
    (FreeGroup.mk [a] * x * FreeGroup.mk [b]).toWord = a :: x.toWord ++ [b] := by
  simp only [FreeGroup.norm, toWord_mul_mk', toWord_mk_mul'] at h ⊢
  have hne : ∀ y, x.toWord.head? = some y → x.toWord ≠ [] := by
    intro y hy he; rw [he] at hy; simp at hy
  split_ifs at h ⊢ with h1 h2 h2
  · have := List.length_pos_of_ne_nil (hne _ h1)
    simp at h; omega
  · have := List.length_pos_of_ne_nil (hne _ h1)
    simp at h; omega
  · simp at h
  · rfl

variable {L M : List (α × Bool)} (u : ℕ → FreeGroup α) (hlen : M.length = L.length)
  (hu : ∀ k (hk : k < L.length),
    u (k + 1) = FreeGroup.mk [L[k]] * u k * FreeGroup.mk [M[k]'(hlen ▸ hk)])
include hu

omit [DecidableEq α] in
/-- `u_k = (a_k ⋯ a_1) u_0 (b_1 ⋯ b_k)`. -/
theorem eq_mk_mul_mk_of_steps2 :
    ∀ k ≤ L.length, u k = FreeGroup.mk (L.take k).reverse * u 0 * FreeGroup.mk (M.take k)
  | 0, _ => by simp [← FreeGroup.one_eq_mk]
  | k + 1, hk => by
    rw [hu k hk, eq_mk_mul_mk_of_steps2 k (by omega)]
    have hkM : k < M.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hk, List.take_add_one,
      List.getElem?_eq_getElem hkM]
    simp only [Option.toList_some, List.reverse_append, List.reverse_singleton]
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
    group

/-- Lemma 2.4(a), free group part. -/
theorem norm_lt_of_steps2 (hL : FreeGroup.IsReduced L) (hM : FreeGroup.IsReduced M) {k : ℕ}
    (hk : k + 1 < L.length) (hlt : (u k).norm < (u (k + 1)).norm) :
    (u (k + 1)).norm < (u (k + 2)).norm := by
  have hkM : k + 1 < M.length := by omega
  have t1 : (u (k + 1)).toWord = L[k] :: (u k).toWord ++ [M[k]] := by
    rw [hu k (by omega)] at hlt ⊢
    exact toWord_of_norm_lt hlt
  have hn1 : (u (k + 1)).norm = (u k).norm + 2 := by
    simp [FreeGroup.norm, t1]
  rw [hn1, hu (k + 1) hk]
  show (u k).norm + 2 <
    ((FreeGroup.mk [L[k + 1]] * u (k + 1) * FreeGroup.mk [M[k + 1]]).toWord).length
  rw [toWord_mul_mk', toWord_mk_mul', t1]
  have e1 : (L[k] :: (u k).toWord ++ [M[k]]).head? ≠ some (flipLetter L[k + 1]) := by
    simpa using ne_flipLetter_of_isReduced hL k hk
  simp only [e1, ↓reduceIte]
  have e2 : (L[k + 1] :: (L[k] :: (u k).toWord ++ [M[k]])).getLast? ≠
      some (flipLetter M[k + 1]) := by
    rw [show L[k + 1] :: (L[k] :: (u k).toWord ++ [M[k]]) =
      (L[k + 1] :: L[k] :: (u k).toWord) ++ [M[k]] from rfl, List.getLast?_concat]
    simpa using ne_flipLetter_of_isReduced hM k hkM
  simp only [e2, ↓reduceIte]
  simp [FreeGroup.norm]

/-- Lemma 2.4(b), free group part. -/
theorem norm_le_max_of_steps2 (hL : FreeGroup.IsReduced L) (hM : FreeGroup.IsReduced M) :
    ∀ k ≤ L.length, (u k).norm ≤ max (u 0).norm (u L.length).norm :=
  le_max_of_increasing (fun k => (u k).norm) L.length fun _ hk hlt =>
    norm_lt_of_steps2 u hlen hu hL hM hk hlt

/-- Lemma 2.4(c), free group part: `2t ≤ ‖u_0‖ + ‖u_t‖`, if the letters on the left and on the
right come from disjoint alphabets. -/
theorem length_le_of_steps2 (hL : FreeGroup.IsReduced L) (hM : FreeGroup.IsReduced M)
    (hdisj : ∀ a ∈ L, ∀ b ∈ M, a.1 ≠ b.1) :
    2 * L.length ≤ (u 0).norm + (u L.length).norm := by
  have e := eq_mk_mul_mk_of_steps2 u hlen hu L.length le_rfl
  have hMt : M.take L.length = M := by rw [← hlen, List.take_length]
  rw [List.take_length, hMt] at e
  set p : α → Bool := fun a => decide (a ∈ L.map Prod.fst)
  have wA : (FreeGroup.mk L.reverse).toWord = L.reverse := by
    rw [FreeGroup.toWord_mk, (isReduced_reverse hL).reduce_eq]
  have wB : (FreeGroup.mk M).toWord = M := by
    rw [FreeGroup.toWord_mk, hM.reduce_eq]
  have key := norm_add_norm_le p (A := FreeGroup.mk L.reverse) (B := FreeGroup.mk M)
    (by
      intro y hy
      rw [wA, List.mem_reverse] at hy
      simp only [p, decide_eq_true_eq, List.mem_map]
      exact ⟨y, hy, rfl⟩)
    (by
      intro y hy
      rw [wB] at hy
      simp only [p, decide_eq_false_iff_not, List.mem_map, not_exists, not_and]
      intro z hz hzy
      exact hdisj z hz y hy hzy)
    (u 0)
  rw [← e] at key
  have nA : (FreeGroup.mk L.reverse).norm = L.length := by
    rw [FreeGroup.norm, wA, List.length_reverse]
  have nB : (FreeGroup.mk M).norm = L.length := by rw [FreeGroup.norm, wB, hlen]
  omega

end FreeGroupCore

variable {Q : Type u} {Y : Type v} {R : Type w}

namespace SMachine

theorem signedLetter_fst (x : R → Y × Bool) (θ : R × Bool) :
    (signedLetter x θ).1 = (x θ.1).1 := by
  unfold signedLetter; split <;> rfl

theorem mk_signedLetter (x : R → Y × Bool) (r : R) (b : Bool) :
    FreeGroup.mk [signedLetter x (r, b)] =
      if b then FreeGroup.mk [x r] else (FreeGroup.mk [x r])⁻¹ := by
  cases b
  · rw [FreeGroup.inv_mk]; rfl
  · rfl

variable {S : SMachine Q Y R} [DecidableEq Y]

/-- **Lemma 2.4 of 2509.17841.** Let `W → ⋯ → W'` be a reduced computation with base
`Q_{i-1}Q_i` and history `h` in rules from a set `P` of positive rules, where each rule `r ∈ P`
multiplies the sector on the left by the letter `xl r` and on the right by the letter `xr r`
(`α_{i,r} = xl r`, `ω_{i,r} = xr r`, signed letters, so the inverses of letters are allowed);
different rules of `P` use different letters on each side (`hinjl`, `hinjr`), and no letter is
used both on the left and on the right (`hdisj`; in the paper `X_ℓ` and `X_r` are disjoint copies
of one alphabet). Let `u_k` be the tape word after `k` steps. Then (a) if `‖u_k‖ < ‖u_{k+1}‖` and
`k + 1 < t` then `‖u_{k+1}‖ < ‖u_{k+2}‖`, (b) `‖u_k‖ ≤ max(‖u_0‖, ‖u_t‖)`,
(c) `2 ‖h‖ ≤ ‖u_0‖ + ‖u_t‖`. -/
theorem ReducedComp.lemma_2_4 {W W' : Word Q Y} {h : List (R × Bool)}
    (c : S.ReducedComp W h W') {j : Fin (S.N + 1)} (hB : S.base W = [(j, true), (j + 1, true)])
    (P : R → Prop) (xl xr : R → Y × Bool) (hP : ∀ θ ∈ h, P θ.1)
    (hx : ∀ r, P r → (S.rule r).α (j + 1) = FreeGroup.mk [xl r] ∧
      (S.rule r).ω (j + 1) = FreeGroup.mk [xr r])
    (hinjl : ∀ r r', P r → P r' → (xl r).1 = (xl r').1 → r = r')
    (hinjr : ∀ r r', P r → P r' → (xr r).1 = (xr r').1 → r = r')
    (hdisj : ∀ r r', P r → P r' → (xl r).1 ≠ (xr r').1) :
    (∀ k, k + 1 < h.length → (S.run W (h.take k)).eraseStates.norm <
        (S.run W (h.take (k + 1))).eraseStates.norm →
      (S.run W (h.take (k + 1))).eraseStates.norm < (S.run W (h.take (k + 2))).eraseStates.norm) ∧
    (∀ k ≤ h.length,
      (S.run W (h.take k)).eraseStates.norm ≤ max W.eraseStates.norm W'.eraseStates.norm) ∧
    2 * h.length ≤ W.eraseStates.norm + W'.eraseStates.norm := by
  set L := h.map (signedLetter xl) with hLdef
  set M := h.map (signedLetter xr) with hMdef
  set u : ℕ → FreeGroup Y := fun k => (S.run W (h.take k)).eraseStates with hudef
  have hL : FreeGroup.IsReduced L := isReduced_map_signedLetter xl P c.2 hP hinjl
  have hM : FreeGroup.IsReduced M := isReduced_map_signedLetter xr P c.2 hP hinjr
  have hlenL : L.length = h.length := List.length_map _
  have hlen : M.length = L.length := by simp [hMdef, hLdef]
  have hu : ∀ k (hk : k < L.length),
      u (k + 1) = FreeGroup.mk [L[k]] * u k * FreeGroup.mk [M[k]'(hlen ▸ hk)] := by
    intro k hk
    rw [hlenL] at hk
    simp only [hudef]
    rw [c.1.eraseStates_step hB k hk]
    have hmem : h[k] ∈ h := List.getElem_mem hk
    simp only [hLdef, hMdef, List.getElem_map]
    generalize h[k] = θ at hmem ⊢
    obtain ⟨r, b⟩ := θ
    obtain ⟨hα, hω⟩ := hx r (hP _ hmem)
    rw [mk_signedLetter, mk_signedLetter]
    cases b
    · rw [rl_false, Rule.inv_α, Rule.inv_ω, hα, hω]; rfl
    · rw [rl_true, hα, hω]; rfl
  have u0 : u 0 = W.eraseStates := by simp [hudef]
  have ut : u L.length = W'.eraseStates := by
    simp only [hudef, hlenL, List.take_length]; rw [c.1.eq_run]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hlt
    exact norm_lt_of_steps2 u hlen hu hL hM (by omega) hlt
  · intro k hk
    rw [← u0, ← ut]
    exact norm_le_max_of_steps2 u hlen hu hL hM k (by omega)
  · rw [← u0, ← ut, ← hlenL]
    refine length_le_of_steps2 u hlen hu hL hM ?_
    intro a ha b hb
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.1 ha
    obtain ⟨θ', hθ', rfl⟩ := List.mem_map.1 hb
    rw [signedLetter_fst, signedLetter_fst]
    exact hdisj _ _ (hP _ hθ) (hP _ hθ')

end SMachine

end SMachineEmulation
