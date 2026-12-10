/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Chain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Cyclic permutations of faulty bases

2509.17841, Section 2.1, states two facts without proof. For an admissible word `W` with faulty
base `B ≡ x v₁ y v₂ x` (`y` a letter), the cyclic permutation `B' ≡ y v₂ x v₁ y` is the faulty base
of some admissible word `W'` with the same number of tape letters. For a reduced computation
`W₀ → ⋯ → W_t` with faulty base `B` and history `H`, every cyclic permutation `B'` of `B` is the
base of a reduced computation `W₀' → ⋯ → W_t'` with the same history `H` and `|W_j'|_a = |W_j|_a`
for every `j`.

Here `y` is the `k`-th letter of `B` (`1 ≤ k < s`, `B = B₀ ⋯ B_s`), and `B' = cycPerm B k`. The word
`W'` is `W` read around the circle obtained by gluing its first and last state letters
(`Word.rot`); at the glued position it has the letter `q₀^{ε₀}` or `q_s^{ε_s}` (they have the same
base letter but may be different state letters), chosen so that both sectors next to it are
sectors (`Hardware.exists_cycAdmissible`). In a computation with at least one rule all words have
`q₀ = q_s`, and the rotation commutes with the rules (`SMachine.Comp.rot`).

* `Hardware.isFaulty_cycPerm`: a cyclic permutation of a faulty base is faulty.
* `Hardware.exists_cycPerm`: the statement about admissible words.
* `SMachine.ReducedComp.exists_cycPerm`: the statement about reduced computations.
-/

namespace SMachineEmulation

open FreeGroup

universe u v

variable {Q : Type u} {Y : Type v}

namespace Hardware

/-! ### Lists -/

section Lists

variable {β : Type*}

/-- The cyclic permutation `B' ≡ y v₂ x v₁ y` of `B ≡ x v₁ y v₂ x`, where `y` is the letter at
position `k` (2509.17841, Section 2.1). -/
def cycPerm (B : List β) (k : ℕ) : List β := B.drop k ++ (B.drop 1).take k

/-- A list `d ++ [a]` whose first letter is `a` is revolving iff `d` has no repeated letters. -/
theorem isRevolving_append_iff {d : List β} {a : β} (ha : d.head? = some a) :
    IsRevolving (d ++ [a]) ↔ d.Nodup := by
  have hd : d ≠ [] := by rintro rfl; simp at ha
  have hdl : 0 < d.length := List.length_pos_iff.2 hd
  constructor
  · rintro ⟨-, hrev⟩
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hj heq
    set B := d ++ [a]
    have hBi : B[i]? = d[i]? := List.getElem?_append_left (by omega)
    have hBj : B[j]? = d[j]? := List.getElem?_append_left hj
    have hlenB : B.length = d.length + 1 := by simp [B]
    refine hrev ((B.drop i).take (j - i + 1)) ⟨B.take i, (B.drop i).drop (j - i + 1), ?_⟩ ?_ ⟨?_, ?_⟩
    · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    · intro h
      have := congrArg List.length h
      simp only [List.length_take, List.length_drop] at this
      omega
    · simp only [List.length_take, List.length_drop]
      omega
    · rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, List.getElem?_take, List.getElem?_take,
        List.getElem?_drop, List.getElem?_drop]
      simp only [List.length_take, List.length_drop]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), show i + 0 = i by omega,
        show i + (min (j - i + 1) (B.length - i) - 1) = j by omega, hBi, hBj, heq]
  · intro hnd
    refine ⟨⟨by simp; omega, ?_⟩, ?_⟩
    · rw [List.getLast?_concat, List.head?_append, ha]; rfl
    · rintro B' hinf hne ⟨hlen, hends⟩
      obtain ⟨k, hk, hget⟩ := List.infix_iff_getElem?.1 hinf
      simp only [List.length_append, List.length_singleton] at hk
      have h0 := hget 0 (by omega)
      have h1 := hget (B'.length - 1) (by omega)
      rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega)] at hends
      simp only [Option.some.injEq] at hends
      rw [hends] at h0
      rw [Nat.zero_add] at h0
      rw [List.nodup_iff_getElem?_ne_getElem?] at hnd
      by_cases hj : B'.length - 1 + k < d.length
      · rw [List.getElem?_append_left (by omega)] at h0
        rw [List.getElem?_append_left hj] at h1
        exact hnd k (B'.length - 1 + k) (by omega) hj (h0.trans h1.symm)
      · have hj' : B'.length - 1 + k = d.length := by omega
        rw [hj', List.getElem?_concat_length] at h1
        rw [List.getElem?_append_left (by omega)] at h0
        have hk0 : k = 0 := by
          by_contra hk0
          rw [List.head?_eq_getElem?] at ha
          exact hnd 0 k (by omega) (by omega) (ha.trans (h1.trans h0.symm))
        exact hne (hinf.eq_of_length (by simp; omega))

/-- A revolving list is `a :: d' ++ [a]` with `a :: d'` without repeated letters. -/
theorem exists_eq_of_isRevolving {B : List β} (h : IsRevolving B) :
    ∃ a d', B = a :: d' ++ [a] ∧ (a :: d').Nodup := by
  have hlen := h.1.1
  have hends := h.1.2
  have hne : B ≠ [] := by rintro rfl; simp at hlen
  have e := (List.dropLast_append_getLast hne).symm
  have hhead : B.dropLast.head? = some (B.getLast hne) := by
    simp only [List.head?_dropLast, show 1 < B.length by omega, ↓reduceIte, hends,
      List.getLast?_eq_some_getLast hne]
  obtain ⟨d', hd'⟩ := List.head?_eq_some_iff.1 hhead
  refine ⟨B.getLast hne, d', ?_, ?_⟩
  · rw [← hd']; exact e
  · rw [← hd']
    rw [e] at h
    exact (isRevolving_append_iff hhead).1 h

theorem cycPerm_eq (a : β) (d' : List β) {k : ℕ} (hk : k < d'.length) :
    cycPerm (a :: d' ++ [a]) (k + 1) = d'[k] :: d'.drop (k + 1) ++ a :: d'.take k ++ [d'[k]] := by
  simp only [cycPerm, List.cons_append, List.drop_succ_cons, List.drop_zero,
    List.drop_append_of_le_length hk.le, List.take_append_of_le_length (show k + 1 ≤ d'.length by omega),
    List.drop_eq_getElem_cons hk, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  simp

theorem isChain_rot {R : β → β → Prop} {a b : β} {u w : List β} :
    List.IsChain R ((a :: u) ++ (b :: w) ++ [a]) ↔ List.IsChain R ((b :: w) ++ (a :: u) ++ [b]) := by
  have h1 : (a :: u) ++ (b :: w) ++ [a] = (a :: u) ++ b :: (w ++ [a]) := by simp
  have h2 : (b :: w) ++ (a :: u) ++ [b] = (b :: w) ++ a :: (u ++ [b]) := by simp
  rw [h1, h2, List.isChain_split (l₁ := a :: u), List.isChain_split (l₁ := b :: w)]
  simp only [List.cons_append]
  exact And.comm

/-- A cyclic permutation of a faulty base is faulty (2509.17841, Section 2.1). -/
theorem isFaulty_cycPerm {α : Type*} {B : List (α × Bool)} (hB : IsFaulty B) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k + 1 < B.length) : IsFaulty (cycPerm B k) := by
  obtain ⟨a, d', rfl, hnd⟩ := exists_eq_of_isRevolving hB.1
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk' : k < d'.length := by simp at hk; omega
  rw [cycPerm_eq a d' hk']
  have hsplit : d' = d'.take k ++ d'[k] :: d'.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk', List.take_append_drop]
  constructor
  · rw [isRevolving_append_iff]
    · have e : (a :: d'.take k) ++ (d'[k] :: d'.drop (k + 1)) = a :: d' := by
        rw [List.cons_append, ← hsplit]
      exact (List.Perm.nodup_iff (List.perm_append_comm.trans (List.Perm.of_eq e))).2 hnd
    · rfl
  · intro hr
    apply hB.2
    rw [hsplit]
    exact isChain_rot.2 hr

end Lists

/-! ### Sectors -/

variable (H : Hardware Q Y)

theorem IsSector.congr_left {l l' m : Q × Bool} {w : FreeGroup Y} (h : H.IsSector l w l')
    (he : l.2 = l'.2) (hm : H.part m.1 = H.part l.1) (hm2 : m.2 = l.2) : H.IsSector m w l' := by
  obtain ⟨qm, bm⟩ := m
  cases h with
  | pos hp hr hw =>
    simp only at hm hm2; subst hm2
    exact .pos (by rw [hm]; exact hp) (by rw [hm]; exact hr) hw
  | neg hp hr hw =>
    simp only at hm hm2; subst hm2
    exact .neg (by rw [hm]; exact hp) hr (by rw [hm]; exact hw)
  | right => exact absurd he (by simp)
  | left => exact absurd he (by simp)

theorem IsSector.congr_right {l l' m : Q × Bool} {w : FreeGroup Y} (h : H.IsSector l w l')
    (he : l.2 = l'.2) (hm : H.part m.1 = H.part l'.1) (hm2 : m.2 = l'.2) : H.IsSector l w m := by
  obtain ⟨qm, bm⟩ := m
  cases h with
  | pos hp hr hw =>
    simp only at hm hm2; subst hm2
    exact .pos (by rw [hm]; exact hp) hr (by rw [hm]; exact hw)
  | neg hp hr hw =>
    simp only at hm hm2; subst hm2
    exact .neg (by rw [hm]; exact hp) (by rw [hm]; exact hr) hw
  | right => exact absurd he (by simp)
  | left => exact absurd he (by simp)

theorem IsSector.eq_of_ne {l l' : Q × Bool} {w : FreeGroup Y} (h : H.IsSector l w l')
    (hne : l.2 ≠ l'.2) : l'.1 = l.1 := by
  cases h with
  | pos => exact absurd rfl hne
  | neg => exact absurd rfl hne
  | right => rfl
  | left => rfl

end Hardware

/-! ### Reading a word around a circle -/

namespace Word

/-- The state letters of `W` around the circle obtained by gluing the positions `0` and `s`, with
the letter `x` at the glued position. -/
def cyc (W : Word Q Y) (x : Q × Bool) (i : Fin W.s) : Q × Bool :=
  if (i : ℕ) = 0 then x else W.l i.castSucc

/-- `W` read around the circle from position `k`: the state letters `cyc x ((k + j) mod s)` and
the tape words `w_{(k + j) mod s}`. -/
def rot (W : Word Q Y) (hs : 0 < W.s) (x : Q × Bool) (k : ℕ) : Word Q Y :=
  ⟨W.s, fun j => W.cyc x ⟨(k + j) % W.s, Nat.mod_lt _ hs⟩,
    fun j => W.w ⟨(k + j) % W.s, Nat.mod_lt _ hs⟩⟩

theorem cyc_of_ne (W : Word Q Y) (x : Q × Bool) {i : Fin W.s} (h : (i : ℕ) ≠ 0) :
    W.cyc x i = W.l i.castSucc := by
  simp [cyc, h]

theorem cyc_of_eq (W : Word Q Y) (x : Q × Bool) {i : Fin W.s} (h : (i : ℕ) = 0) :
    W.cyc x i = x := by
  simp [cyc, h]

theorem cyc_self (W : Word Q Y) (i : Fin W.s) : W.cyc (W.l 0) i = W.l i.castSucc := by
  by_cases h : (i : ℕ) = 0
  · rw [cyc_of_eq _ _ h]
    congr 1
    exact Fin.ext (by simp [h])
  · exact cyc_of_ne _ _ h

theorem l_congr (W : Word Q Y) {i j : Fin (W.s + 1)} (h : (i : ℕ) = j) : W.l i = W.l j :=
  congrArg W.l (Fin.ext h)

/-- If `q₀ = q_s`, the letter around the circle at a residue `i` of the position `b` is `W.l b`. -/
theorem cyc_self' (W : Word Q Y) (hl : W.l 0 = W.l (Fin.last W.s)) (i : Fin W.s)
    (b : Fin (W.s + 1)) (h : (i : ℕ) = (b : ℕ) % W.s) : W.cyc (W.l 0) i = W.l b := by
  rw [cyc_self]
  by_cases hb : (b : ℕ) < W.s
  · exact W.l_congr (by simp [h, Nat.mod_eq_of_lt hb])
  · have hbs : (b : ℕ) = W.s := by omega
    rw [show b = Fin.last W.s from Fin.ext hbs, ← hl]
    exact W.l_congr (by simp [h, hbs])

theorem cyc_self_succ (W : Word Q Y) (hs : 0 < W.s) (hl : W.l 0 = W.l (Fin.last W.s))
    (i : Fin W.s) : W.cyc (W.l 0) ⟨((i : ℕ) + 1) % W.s, Nat.mod_lt _ hs⟩ = W.l i.succ := by
  rw [cyc_self]
  by_cases hi : (i : ℕ) + 1 < W.s
  · congr 1
    exact Fin.ext (by simp [Nat.mod_eq_of_lt hi])
  · have e1 : ((i : ℕ) + 1) % W.s = 0 := by
      rw [show (i : ℕ) + 1 = W.s by omega, Nat.mod_self]
    have e2 : i.succ = Fin.last W.s := Fin.ext (by simp; omega)
    rw [e2, ← hl]
    congr 1
    exact Fin.ext (by simp [e1])

theorem rot_l_succ (W : Word Q Y) (hs : 0 < W.s) (x : Q × Bool) (k : ℕ) (j : Fin (W.rot hs x k).s) :
    (W.rot hs x k).l j.succ = W.cyc x ⟨((k + j) % W.s + 1) % W.s, Nat.mod_lt _ hs⟩ := by
  show W.cyc x ⟨(k + ((j : ℕ) + 1)) % W.s, _⟩ = _
  congr 2
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Reading around the circle does not change the number of tape letters. -/
theorem aLen_rot [DecidableEq Y] (W : Word Q Y) (hs : 0 < W.s) (x : Q × Bool) (k : ℕ) :
    (W.rot hs x k).aLen = W.aLen := by
  have : NeZero W.s := ⟨hs.ne'⟩
  show ∑ j : Fin W.s, (W.w ⟨(k + (j : ℕ)) % W.s, Nat.mod_lt _ hs⟩).norm = ∑ j, (W.w j).norm
  calc ∑ j : Fin W.s, (W.w ⟨(k + (j : ℕ)) % W.s, Nat.mod_lt _ hs⟩).norm
        = ∑ j : Fin W.s, (W.w (Equiv.addLeft (Fin.ofNat W.s k) j)).norm :=
        Finset.sum_congr rfl fun j _ => congrArg (fun a => (W.w a).norm)
          (Fin.ext (by rw [Equiv.coe_addLeft, Fin.val_add, Fin.val_ofNat, Nat.mod_add_mod]))
    _ = ∑ j, (W.w j).norm := Equiv.sum_comp _ (fun j => (W.w j).norm)

end Word

namespace Hardware

variable (H : Hardware Q Y)

/-- `W`, with the letter `x` at the glued position, is admissible around the circle: every
`cyc x a, w_a, cyc x (a + 1)` is a sector. -/
def CycAdmissible (W : Word Q Y) (hs : 0 < W.s) (x : Q × Bool) : Prop :=
  ∀ a : Fin W.s, H.IsSector (W.cyc x a) (W.w a) (W.cyc x ⟨((a : ℕ) + 1) % W.s, Nat.mod_lt _ hs⟩)

theorem admissible_rot {W : Word Q Y} {hs : 0 < W.s} {x : Q × Bool} (h : H.CycAdmissible W hs x)
    (k : ℕ) : H.Admissible (W.rot hs x k) := by
  intro j
  rw [Word.rot_l_succ]
  exact h ⟨(k + j) % W.s, Nat.mod_lt _ hs⟩

theorem cycAdmissible_of_eq {W : Word Q Y} (hW : H.Admissible W) (hs : 0 < W.s)
    (hl : W.l 0 = W.l (Fin.last W.s)) : H.CycAdmissible W hs (W.l 0) := by
  intro a
  rw [W.cyc_self, W.cyc_self_succ hs hl]
  exact hW a

theorem base_getElem? (W : Word Q Y) (n : ℕ) :
    (H.base W)[n]? = if h : n < W.s + 1 then
      some (H.part (W.l ⟨n, h⟩).1, (W.l ⟨n, h⟩).2) else none := by
  simp only [base, List.getElem?_ofFn]

/-- The base of `W` read around the circle from position `k` is the cyclic permutation of the base
of `W` at `k`, if the letter at the glued position has the base letter of `q_s^{ε_s}`. -/
theorem base_rot {W : Word Q Y} (hs : 0 < W.s) (x : Q × Bool) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < W.s)
    (hx : (H.part x.1, x.2) = (H.part (W.l (Fin.last W.s)).1, (W.l (Fin.last W.s)).2)) :
    H.base (W.rot hs x k) = cycPerm (H.base W) k := by
  apply List.ext_getElem?
  intro n
  rw [base_getElem?, cycPerm, List.getElem?_append, List.length_drop, base_length]
  by_cases h1 : n + k < W.s
  · have e : (k + n) % W.s = k + n := Nat.mod_eq_of_lt (by omega)
    rw [dite_eq_left (by show n < W.s + 1; omega), ite_eq_left (by omega), List.getElem?_drop,
      base_getElem?, dite_eq_left (by omega)]
    simp only [Word.rot]
    rw [Word.cyc_of_ne _ _ (by simp only; omega)]
    simp only [Fin.castSucc_mk, e]
  · by_cases h2 : n + k = W.s
    · have e : (k + n) % W.s = 0 := by rw [show k + n = W.s by omega, Nat.mod_self]
      rw [dite_eq_left (by show n < W.s + 1; omega), ite_eq_left (by omega), List.getElem?_drop,
        base_getElem?, dite_eq_left (by omega)]
      simp only [Word.rot]
      rw [Word.cyc_of_eq _ _ (by simp only; exact e), hx]
      have : (⟨k + n, by omega⟩ : Fin (W.s + 1)) = Fin.last W.s := Fin.ext (by simp; omega)
      rw [this]
    · by_cases h3 : n < W.s + 1
      · have e : (k + n) % W.s = n + k - W.s := by
          rw [show k + n = W.s + (n + k - W.s) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        rw [dite_eq_left (by show n < W.s + 1; omega), ite_eq_right (by omega), List.getElem?_take,
          ite_eq_left (by omega), List.getElem?_drop, base_getElem?, dite_eq_left (by omega)]
        simp only [Word.rot]
        rw [Word.cyc_of_ne _ _ (by simp only; omega)]
        simp only [Fin.castSucc_mk, e]
        rw [W.l_congr (i := ⟨n + k - W.s, by omega⟩) (j := ⟨1 + (n - (W.s + 1 - k)), by omega⟩)
          (by show n + k - W.s = 1 + (n - (W.s + 1 - k)); omega)]
      · rw [dite_eq_right (by show ¬ n < W.s + 1; omega), ite_eq_right (by omega), List.getElem?_take,
          ite_eq_right (by omega)]

/-- For an admissible word with revolving base and `s ≥ 2`, one of `q₀^{ε₀}`, `q_s^{ε_s}` can be
put at the glued position: the two sectors next to it stay sectors. -/
theorem exists_cycAdmissible {W : Word Q Y} (hW : H.Admissible W) (hs : 1 < W.s)
    (hB : IsRevolving (H.base W)) :
    ∃ x, (H.part x.1, x.2) = (H.part (W.l (Fin.last W.s)).1, (W.l (Fin.last W.s)).2) ∧
      H.CycAdmissible W (by omega) x := by
  have hs0 : 0 < W.s := by omega
  -- the first and last base letters agree
  have hends := hB.1.2
  rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, base_length, base_getElem?,
    base_getElem?, dite_eq_left (by omega), dite_eq_left (by omega)] at hends
  simp only [Nat.add_sub_cancel, Option.some.injEq, Prod.mk.injEq] at hends
  obtain ⟨hp, hb⟩ := hends
  have e0 : (⟨0, by omega⟩ : Fin (W.s + 1)) = 0 := rfl
  have es : (⟨W.s, by omega⟩ : Fin (W.s + 1)) = Fin.last W.s := rfl
  rw [e0, es] at hp hb
  -- the positions `1` and `s - 1`
  let i1 : Fin W.s := ⟨1, hs⟩
  let il : Fin W.s := ⟨W.s - 1, by omega⟩
  have hi1 : i1.castSucc = ⟨1, by omega⟩ := rfl
  have hil : il.succ = Fin.last W.s := Fin.ext (by simp [il]; omega)
  have hsec0 := hW ⟨0, hs0⟩
  have hsecl := hW il
  rw [hil] at hsecl
  -- the sectors in the middle
  have hmid : ∀ x : Q × Bool, ∀ a : Fin W.s, (a : ℕ) ≠ 0 → (a : ℕ) + 1 < W.s →
      H.IsSector (W.cyc x a) (W.w a) (W.cyc x ⟨((a : ℕ) + 1) % W.s, Nat.mod_lt _ hs0⟩) := by
    intro x a ha ha'
    rw [W.cyc_of_ne x ha, W.cyc_of_ne x (by simp [Nat.mod_eq_of_lt ha'])]
    convert hW a using 2
    exact Fin.ext (by simp [Nat.mod_eq_of_lt ha'])
  -- the general shape: a sector at the start and at the end around the glued position
  have hcyc : ∀ x : Q × Bool, H.IsSector x (W.w ⟨0, hs0⟩) (W.l ⟨1, by omega⟩) →
      H.IsSector (W.l il.castSucc) (W.w il) x → H.CycAdmissible W hs0 x := by
    intro x h0 hl a
    by_cases ha : (a : ℕ) = 0
    · have : a = ⟨0, hs0⟩ := Fin.ext ha
      subst this
      rw [W.cyc_of_eq x rfl, W.cyc_of_ne x (by simp [Nat.mod_eq_of_lt hs]),
        W.l_congr (j := ⟨1, by omega⟩) (by simp [Nat.mod_eq_of_lt hs])]
      exact h0
    · by_cases ha' : (a : ℕ) + 1 < W.s
      · exact hmid x a ha ha'
      · have : a = il := Fin.ext (by simp [il]; omega)
        subst this
        rw [W.cyc_of_ne x ha, W.cyc_of_eq x (by
          simp only [il]; rw [show W.s - 1 + 1 = W.s by omega, Nat.mod_self])]
        exact hl
  by_cases hturn : (W.l 0).2 = (W.l ⟨1, by omega⟩).2
  · -- no turn at the start: put `q_s^{ε_s}` there
    refine ⟨W.l (Fin.last W.s), rfl, hcyc _ ?_ hsecl⟩
    exact IsSector.congr_left H hsec0 hturn hp.symm hb.symm
  · -- a turn at the start: put `q₀^{ε₀}` there
    refine ⟨W.l 0, by rw [hp, hb], hcyc _ hsec0 ?_⟩
    by_cases hturn' : (W.l il.castSucc).2 = (W.l (Fin.last W.s)).2
    · exact IsSector.congr_right H hsecl hturn' hp hb
    · -- turns at both ends: then `q₀ = q_s`
      have h1 := IsSector.eq_of_ne H hsec0 hturn
      have h2 := IsSector.eq_of_ne H hsecl hturn'
      by_cases hs2 : W.s = 2
      · have e : il.castSucc = ⟨1, by omega⟩ := Fin.ext (by simp [il]; omega)
        rw [e] at h2 hturn'
        have hq : W.l 0 = W.l (Fin.last W.s) := by
          exact Prod.ext (h1.symm.trans h2.symm) hb
        rw [hq]; exact hsecl
      · -- the base letters at positions `1` and `s - 1` agree, against revolving
        exfalso
        have hnd := (exists_eq_of_isRevolving hB)
        obtain ⟨a, d', hBd, hnd⟩ := hnd
        have hdl : (H.base W).dropLast = a :: d' := by rw [hBd, List.dropLast_concat]
        have hnd' := hdl ▸ hnd
        rw [List.nodup_iff_getElem?_ne_getElem?] at hnd'
        apply hnd' 1 (W.s - 1) (by omega) (by rw [List.length_dropLast, base_length]; omega)
        rw [List.getElem?_dropLast, List.getElem?_dropLast, ite_eq_left (by rw [base_length]; omega),
          ite_eq_left (by rw [base_length]; omega), base_getElem?, base_getElem?, dite_eq_left (by omega),
          dite_eq_left (by omega)]
        have h1' : (W.l ⟨1, by omega⟩).1 = (W.l 0).1 := h1
        have h2' : (W.l il.castSucc).1 = (W.l (Fin.last W.s)).1 := h2.symm
        have hb1 : (W.l ⟨1, by omega⟩).2 = !(W.l 0).2 := by
          revert hturn
          generalize (W.l ⟨1, by omega⟩).2 = b1
          generalize (W.l 0).2 = b0
          cases b0 <;> cases b1 <;> decide
        have hb2 : (W.l il.castSucc).2 = !(W.l (Fin.last W.s)).2 := by
          revert hturn'
          generalize (W.l il.castSucc).2 = b1
          generalize (W.l (Fin.last W.s)).2 = b0
          cases b0 <;> cases b1 <;> decide
        show some (H.part (W.l ⟨1, by omega⟩).1, (W.l ⟨1, by omega⟩).2) =
          some (H.part (W.l il.castSucc).1, (W.l il.castSucc).2)
        rw [h1', h2', hp, hb1, hb2, hb]

/-- **2509.17841, Section 2.1**: if `W` is admissible with faulty base `B ≡ x v₁ y v₂ x` (`y` the
letter at position `k`, `1 ≤ k < s`), then `B' ≡ y v₂ x v₁ y` is a faulty base of an admissible
word `W'` with `|W'|_a = |W|_a`. -/
theorem exists_cycPerm [DecidableEq Y] {W : Word Q Y} (hW : H.Admissible W)
    (hB : IsFaulty (H.base W)) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < W.s) :
    ∃ W', H.Admissible W' ∧ H.base W' = cycPerm (H.base W) k ∧ IsFaulty (H.base W') ∧
      W'.aLen = W.aLen := by
  obtain ⟨x, hx, hc⟩ := H.exists_cycAdmissible hW (by omega) hB.1
  refine ⟨W.rot (by omega) x k, H.admissible_rot hc k, H.base_rot _ x hk1 hk hx, ?_,
    W.aLen_rot _ x k⟩
  rw [H.base_rot _ x hk1 hk hx]
  exact isFaulty_cycPerm hB hk1 (by rw [base_length]; omega)

end Hardware

/-! ### Computations -/

namespace Rule

variable {H : Hardware Q Y} (θ : Rule H)

theorem admits_rot {W : Word Q Y} (hθ : θ.Admits W) (hs : 0 < W.s)
    (hl : W.l 0 = W.l (Fin.last W.s)) (k : ℕ) : θ.Admits (W.rot hs (W.l 0) k) := by
  refine ⟨H.admissible_rot (H.cycAdmissible_of_eq hθ.1 hs hl) k, fun j => ?_, fun j => hθ.2.2 _⟩
  show (W.cyc (W.l 0) _).1 = θ.src (H.part (W.cyc (W.l 0) _).1)
  rw [W.cyc_self]
  exact hθ.2.1 _

theorem apply_rot {W : Word Q Y} (hs : 0 < W.s) (hl : W.l 0 = W.l (Fin.last W.s)) (k : ℕ) :
    θ.apply (W.rot hs (W.l 0) k) = (θ.apply W).rot hs ((θ.apply W).l 0) k := by
  have hl' : (θ.apply W).l 0 = (θ.apply W).l (Fin.last W.s) := congrArg θ.move hl
  refine Word.ext' rfl (fun j => ?_) (fun j => ?_)
  · exact (congrArg θ.move (W.cyc_self ⟨(k + (j : ℕ)) % W.s, Nat.mod_lt _ hs⟩)).trans
      ((θ.apply W).cyc_self ⟨(k + (j : ℕ)) % W.s, Nat.mod_lt _ hs⟩).symm
  · have h : (k + ((j : ℕ) + 1)) % W.s =
        ((⟨(k + (j : ℕ)) % W.s, Nat.mod_lt _ hs⟩ : Fin W.s).succ : ℕ) % W.s := by
      simp only [Fin.val_succ]
      rw [Nat.mod_add_mod, Nat.add_assoc]
    exact congrArg₂ (fun u v => θ.after u * W.w ⟨(k + (j : ℕ)) % W.s, Nat.mod_lt _ hs⟩ * θ.before v)
      (W.cyc_self ⟨(k + (j : ℕ)) % W.s, Nat.mod_lt _ hs⟩)
      (W.cyc_self' hl ⟨(k + ((j : ℕ) + 1)) % W.s, Nat.mod_lt _ hs⟩ _ h)

end Rule

namespace SMachine

variable {R : Type*} {S : SMachine Q Y R}

/-- A computation whose first word has `q₀ = q_s` can be read around the circle: the same history
takes `W` read from position `k` to `W'` read from position `k`. -/
theorem Comp.rot {W W' : Word Q Y} {h : List (R × Bool)} (c : S.Comp W h W') (hs : 0 < W.s)
    (hl : W.l 0 = W.l (Fin.last W.s)) (k : ℕ) :
    ∃ hs' : 0 < W'.s, W'.l 0 = W'.l (Fin.last W'.s) ∧
      S.Comp (W.rot hs (W.l 0) k) h (W'.rot hs' (W'.l 0) k) := by
  induction c with
  | nil hW =>
    exact ⟨hs, hl, .nil (S.admissible_rot (S.cycAdmissible_of_eq hW hs hl) k)⟩
  | @cons θ W W' h hθ _ ih =>
    have hl' : ((S.rl θ).apply W).l 0 = ((S.rl θ).apply W).l (Fin.last W.s) :=
      congrArg (S.rl θ).move hl
    obtain ⟨hs', hl'', c'⟩ := ih hs hl'
    refine ⟨hs', hl'', .cons ((S.rl θ).admits_rot hθ hs hl k) ?_⟩
    rw [(S.rl θ).apply_rot hs hl k]
    exact c'

/-- In a computation with at least one rule, the first state letter of the first word is its last
one, if the base starts and ends with the same letter. -/
theorem Comp.l_zero_eq {W W' : Word Q Y} {θ : R × Bool} {h : List (R × Bool)}
    (c : S.Comp W (θ :: h) W') (hB : (S.base W).head? = (S.base W).getLast?) :
    W.l 0 = W.l (Fin.last W.s) := by
  obtain ⟨hθ, -⟩ := comp_cons_iff.1 c
  rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, Hardware.base_length,
    Hardware.base_getElem?, Hardware.base_getElem?, dite_eq_left (by omega), dite_eq_left (by omega)] at hB
  simp only [Nat.add_sub_cancel, Option.some.injEq, Prod.mk.injEq] at hB
  obtain ⟨hp, hb⟩ := hB
  refine Prod.ext ?_ hb
  rw [hθ.2.1 0, hθ.2.1 (Fin.last W.s)]
  exact congrArg _ hp

variable [DecidableEq Y]

/-- **2509.17841, Section 2.1**: given a reduced computation `W₀ → ⋯ → W_t` with faulty base `B`
and history `H`, for the cyclic permutation `B'` of `B` at position `k` there is a reduced
computation `W₀' → ⋯ → W_t'` with base `B'` and history `H`, and `|W_j'|_a = |W_j|_a` for all
`j`. -/
theorem ReducedComp.exists_cycPerm {W W' : Word Q Y} {h : List (R × Bool)}
    (c : S.ReducedComp W h W') (hB : Hardware.IsFaulty (S.base W)) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k < W.s) :
    ∃ V V', S.ReducedComp V h V' ∧ S.base V = Hardware.cycPerm (S.base W) k ∧
      Hardware.IsFaulty (S.base V) ∧
      ∀ j ≤ h.length, (S.run V (h.take j)).aLen = (S.run W (h.take j)).aLen := by
  rcases h with _ | ⟨θ, h⟩
  · obtain ⟨V, hV, hbase, hf, hlen⟩ := S.exists_cycPerm c.1.admissible_left hB hk1 hk
    refine ⟨V, V, ⟨.nil hV, c.2⟩, hbase, hf, fun j _ => ?_⟩
    simp [hlen]
  · have hs : 0 < W.s := by omega
    have hl := c.1.l_zero_eq hB.1.1.2
    have hl0 : (S.rl θ).Admits W := (comp_cons_iff.1 c.1).1
    have hbase : S.base (W.rot hs (W.l 0) k) = Hardware.cycPerm (S.base W) k :=
      S.base_rot hs _ hk1 hk (by rw [hl])
    obtain ⟨hs', -, c'⟩ := c.1.rot hs hl k
    refine ⟨_, _, ⟨c', c.2⟩, hbase, ?_, fun j hj => ?_⟩
    · rw [hbase]
      exact Hardware.isFaulty_cycPerm hB hk1 (by rw [Hardware.base_length]; omega)
    · obtain ⟨c1, -⟩ := c.1.run_take j
      have hsj : 0 < (S.run W ((θ :: h).take j)).s := by rw [c1.s_eq]; exact hs
      rcases j with _ | j
      · simp [Word.aLen_rot]
      · have c1' : S.Comp W (θ :: h.take j) (S.run W ((θ :: h).take (j + 1))) := c1
        obtain ⟨hs'', -, c2⟩ := c1'.rot hs hl k
        rw [show (θ :: h).take (j + 1) = θ :: h.take j from rfl, ← c2.eq_run, Word.aLen_rot]
        rfl

end SMachine

end SMachineEmulation
