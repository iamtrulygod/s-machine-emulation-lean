/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.PrimitiveStd

/-!
# Lemmas 2.6 and 2.8 for `LR`, `RL`, `LR_k`, `RL_k`

The statements of 2509.17841, Lemma 2.6 (and its analogues for `RL(Y)`, `LR_k(Y)`, `RL_k(Y)`),
Lemma 2.8 and the remarks after them, on the words of the machines. Items (1), (2), (4), (5) of
Lemma 2.6 are proved for every primitive machine `prim Y lr m` at once (`lemma_2_6_1`,
`lemma_2_6_2`, `lemma_2_6_4`, `lemma_2_6_5`); `LR Y`, `RL Y`, `LRk Y k`, `RLk Y k` are instances.
Item (3) and Lemma 2.8 depend on the machine through the start and end words and are stated for
each machine (`LR.lemma_2_6_3`, `RL.lemma_2_6_3`, `LRk.lemma_2_8`, `RLk.lemma_2_8`), with the
existence remarks (`LR.exists_comp`, `RL.exists_comp`, `LRk.exists_comp`, `RLk.exists_comp`).

Conventions: phases `0, …, m` are the indices `1, …, m + 1` of the paper; the copy of `u ∈ F(Y)` in
`F(Y₁)` (resp. `F(Y₂)`) is `FreeGroup.map Sum.inl u` (resp. `FreeGroup.map Sum.inr u`); `cfg i a b` is
the word `q_i a p_i b r_i`.
-/

namespace SMachineEmulation

namespace Primitive

open FreeGroup

universe u

variable {Y : Type u} [Finite Y] [DecidableEq Y] {lr : Bool} {m : ℕ}

/-! ### General primitive machines -/

/-- A computation in the standard base is empty or starts at the configuration of a triple. -/
theorem comp_eq_nil_or_cfgS {W W' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)}
    {h : List (Lbl Y m × Bool)} (hW : (hw Y m).IsConfig W) (c : (prim Y lr m).Comp W h W') :
    h = [] ∨ ∃ s, W = cfgS s := by
  rcases h with _ | ⟨θ, h⟩
  · exact Or.inl rfl
  · right
    obtain ⟨a, b, e⟩ := eq_cfgS_of_admits hW (SMachine.comp_cons_iff.1 c).1
    exact ⟨_, e⟩

/-- **Lemma 2.6(1) of 2509.17841**, for every primitive machine: in a reduced computation in the
standard base, once the `a`-length grows it keeps growing. -/
theorem lemma_2_6_1 {W W' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} {h : List (Lbl Y m × Bool)}
    (hW : (hw Y m).IsConfig W) (c : (prim Y lr m).ReducedComp W h W') (k : ℕ)
    (hk : k + 1 < h.length)
    (hlt : ((prim Y lr m).run W (h.take k)).aLen < ((prim Y lr m).run W (h.take (k + 1))).aLen) :
    ((prim Y lr m).run W (h.take (k + 1))).aLen < ((prim Y lr m).run W (h.take (k + 2))).aLen := by
  rcases comp_eq_nil_or_cfgS hW c.1 with rfl | ⟨s, rfl⟩
  · simp at hk
  · obtain ⟨-, -, hok⟩ := comp_iff.1 c.1
    rw [run_take_cfgS, run_take_cfgS, aLen_cfgS, aLen_cfgS] at hlt ⊢
    exact lenS_lt_of_lt hok c.2 k hk hlt

/-- **Lemma 2.6(2) of 2509.17841**, for every primitive machine:
`|W_i|_a ≤ max(|W_0|_a, |W_t|_a)`. -/
theorem lemma_2_6_2 {W W' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} {h : List (Lbl Y m × Bool)}
    (hW : (hw Y m).IsConfig W) (c : (prim Y lr m).ReducedComp W h W') :
    ∀ k ≤ h.length, ((prim Y lr m).run W (h.take k)).aLen ≤ max W.aLen W'.aLen := by
  rcases comp_eq_nil_or_cfgS hW c.1 with rfl | ⟨s, rfl⟩
  · intro k _; simp
  · obtain ⟨-, rfl, hok⟩ := comp_iff.1 c.1
    intro k hk
    rw [run_take_cfgS, aLen_cfgS, aLen_cfgS, aLen_cfgS]
    exact lenS_le_max hok c.2 k hk

/-- **Lemma 2.6(4) of 2509.17841**, for every primitive machine, in a slightly stronger form: a
reduced computation `q_i a p_i b r_i → ⋯ → q_i a' p_i b' r_i` that starts and ends in the same
phase with the same tape word in one sector (the paper: `b = b' = 1`) is empty. -/
theorem lemma_2_6_4 {i : Fin (m + 1)} {a b a' b' : FreeGroup (Y ⊕ Y)} {h : List (Lbl Y m × Bool)}
    (c : (prim Y lr m).ReducedComp (cfg i a b) h (cfg i a' b')) (he : a = a' ∨ b = b') :
    h = [] ∧ a = a' ∧ b = b' := by
  obtain ⟨-, hW, hok⟩ := (comp_iff (s := (i, a, b))).1 c.1
  have hW' : cfgS (i, a', b') = cfgS (runS lr (i, a, b) h) := hW
  have e := (cfgS_injective hW').symm
  have hnil : h = [] := by
    refine eq_nil_of_phase_eq hok c.2 (by rw [e]) ?_
    rw [e]
    rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  subst hnil
  simp only [runS_nil, Prod.mk.injEq] at e
  exact ⟨rfl, e.2.1, e.2.2⟩

/-- **Lemma 2.6(5) of 2509.17841**, for every primitive machine (by the projection argument; no
reducedness is needed): if one sector of `W_0 = q_i a p_i b r_i` is empty, then
`|W_i|_a ≥ |W_0|_a`. -/
theorem lemma_2_6_5 {i : Fin (m + 1)} {a b : FreeGroup (Y ⊕ Y)} {h : List (Lbl Y m × Bool)}
    {W' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} (c : (prim Y lr m).Comp (cfg i a b) h W')
    (he : a = 1 ∨ b = 1) :
    ∀ k ≤ h.length, (cfg i a b).aLen ≤ ((prim Y lr m).run (cfg i a b) (h.take k)).aLen := by
  obtain ⟨hadm, -, -⟩ := (comp_iff (s := (i, a, b))).1 c
  intro k _
  have e : cfg i a b = cfgS (i, a, b) := rfl
  rw [e, run_take_cfgS, aLen_cfgS, aLen_cfgS]
  exact lenS_le_of_empty hadm he _

/-- The connecting rule `ζ_j^{±1}` locks the sector that phase `j` empties. -/
theorem locks_zeta (j : Fin m) (c : Bool) :
    ((prim Y lr m).rl (Sum.inr j, c)).Locks (srcSec lr j) := by
  unfold Rule.Locks
  rw [rl_dom_zeta]
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact absurd h2 h1
  · intro h
    exact h.elim

/-- In the standard computation for `u`, the rule after the first `‖u‖` rules is `ζ_0`. -/
theorem hist_getElem?_norm (u : FreeGroup Y) (hm : 0 < m) :
    (hist (m := m) lr u 0)[u.norm]? = some (Sum.inr ⟨0, hm⟩, true) := by
  rw [hist_of_lt u hm, List.getElem?_append_right (by rw [length_seg]), length_seg]
  simp

theorem movesLeft_two_mul (j : ℕ) : movesLeft lr (2 * j) = lr ∧ movesLeft lr (2 * j + 1) = !lr := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, movesLeft_succ, ih.2, Bool.not_not,
      movesLeft_succ, movesLeft_succ, ih.2, Bool.not_not]
    exact ⟨rfl, rfl⟩

theorem movesLeft_last_of_odd {k : ℕ} (hk : 1 ≤ k) : movesLeft lr (2 * k - 1) = !lr := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  exact (movesLeft_two_mul j).2

/-! ### `LR(Y)` -/

theorem LR.good_eq (u : FreeGroup Y) :
    cfgS (good true (0 : Fin 2) u) = cfg 0 (FreeGroup.map Sum.inl u) 1 := rfl

theorem LR.done_eq (v : FreeGroup Y) :
    cfgS (done true (Fin.last 1) v) = cfg 1 (FreeGroup.map Sum.inl v) 1 := rfl

/-- The history of the standard computation of `LR(Y)` for `u`: the copy of `ū` (`u` read from right
to left) in the rules `τ₁(y)^{±1}`, then `ζ`, then the copy of `u` in the rules `τ₂(y)^{±1}`. -/
theorem LR.hist_eq (u : FreeGroup Y) :
    hist (m := 1) true u 0 = (u.toWord.reverse.map fun p => (Sum.inl ((0 : Fin 2), p.1), p.2)) ++
      (Sum.inr 0, true) :: u.toWord.map fun p => (Sum.inl ((1 : Fin 2), p.1), p.2) := by
  rw [hist_of_lt u (by norm_num), hist_of_ge u (by norm_num : 1 ≤ 0 + 1)]
  simp only [seg, segL, List.map_map]
  rfl

/-- **Lemma 2.6(3) of 2509.17841**: a reduced computation of `LR(Y)` from `q₁ u p₁ r₁` to
`q₂ v p₂ r₂` (`u, v ∈ F(Y₁)`) has `u = v`, `|W_i|_a = ‖u‖ =: ℓ` for all `i`, length `2ℓ + 1`; the
rule `W_ℓ → W_{ℓ+1}` locks the `QP`-sector, and the history is the copy of `ū ζ u`. -/
theorem LR.lemma_2_6_3 {u v : FreeGroup Y} {h : List (Lbl Y 1 × Bool)}
    (c : (LR Y).ReducedComp (cfg 0 (FreeGroup.map Sum.inl u) 1) h
      (cfg 1 (FreeGroup.map Sum.inl v) 1)) :
    u = v ∧
    (∀ k ≤ h.length, ((LR Y).run (cfg 0 (FreeGroup.map Sum.inl u) 1) (h.take k)).aLen = u.norm) ∧
    h.length = 2 * u.norm + 1 ∧
    (∃ θ, h[u.norm]? = some θ ∧ ((LR Y).rl θ).Locks 1) ∧
    h = (u.toWord.reverse.map fun p => (Sum.inl ((0 : Fin 2), p.1), p.2)) ++
      (Sum.inr 0, true) :: u.toWord.map fun p => (Sum.inl ((1 : Fin 2), p.1), p.2) := by
  rw [← LR.good_eq, ← LR.done_eq] at c
  obtain ⟨huv, hh, hlen, hk⟩ := standard_comp c
  refine ⟨huv, fun k hk' => by rw [← LR.good_eq]; exact hk k hk', by omega,
    ⟨(Sum.inr 0, true), ?_, locks_zeta (lr := true) 0 true⟩, by rw [hh, LR.hist_eq]⟩
  rw [hh]
  exact hist_getElem?_norm u (by norm_num)

/-- The remark after Lemma 2.6 of 2509.17841, for `LR(Y)`: for every `u ∈ F(Y)` there is a reduced
computation of the form of Lemma 2.6(3), with history the copy of `ū ζ u`. -/
theorem LR.exists_comp (u : FreeGroup Y) :
    (LR Y).ReducedComp (cfg 0 (FreeGroup.map Sum.inl u) 1)
      ((u.toWord.reverse.map fun p => (Sum.inl ((0 : Fin 2), p.1), p.2)) ++
        (Sum.inr 0, true) :: u.toWord.map fun p => (Sum.inl ((1 : Fin 2), p.1), p.2))
      (cfg 1 (FreeGroup.map Sum.inl u) 1) := by
  rw [← LR.good_eq, ← LR.done_eq, ← LR.hist_eq]
  exact exists_standard_comp u

/-! ### `RL(Y)` -/

theorem RL.good_eq (u : FreeGroup Y) :
    cfgS (good false (0 : Fin 2) u) = cfg 0 1 (FreeGroup.map Sum.inr u) := rfl

theorem RL.done_eq (v : FreeGroup Y) :
    cfgS (done false (Fin.last 1) v) = cfg 1 1 (FreeGroup.map Sum.inr v) := rfl

/-- The history of the standard computation of `RL(Y)` for `u`: the copy of `u` in the rules
`τ_s(y)^{±1}`, then `ξ`, then the copy of `ū` in the rules `τ_f(y)^{±1}`. -/
theorem RL.hist_eq (u : FreeGroup Y) :
    hist (m := 1) false u 0 = (u.toWord.map fun p => (Sum.inl ((0 : Fin 2), p.1), p.2)) ++
      (Sum.inr 0, true) :: u.toWord.reverse.map fun p => (Sum.inl ((1 : Fin 2), p.1), p.2) := by
  rw [hist_of_lt u (by norm_num), hist_of_ge u (by norm_num : 1 ≤ 0 + 1)]
  simp only [seg, segL, List.map_map]
  rfl

/-- The analogue of Lemma 2.6(3) of 2509.17841 for `RL(Y)`: a reduced computation from
`q_s p_s u r_s` to `q_f p_f v r_f` (`u, v ∈ F(Y₂)`) has `u = v`, `|W_i|_a = ‖u‖ =: ℓ`, length
`2ℓ + 1`; the rule `W_ℓ → W_{ℓ+1}` locks the `PR`-sector, and the history is the copy of `u ξ ū`. -/
theorem RL.lemma_2_6_3 {u v : FreeGroup Y} {h : List (Lbl Y 1 × Bool)}
    (c : (RL Y).ReducedComp (cfg 0 1 (FreeGroup.map Sum.inr u)) h
      (cfg 1 1 (FreeGroup.map Sum.inr v))) :
    u = v ∧
    (∀ k ≤ h.length, ((RL Y).run (cfg 0 1 (FreeGroup.map Sum.inr u)) (h.take k)).aLen = u.norm) ∧
    h.length = 2 * u.norm + 1 ∧
    (∃ θ, h[u.norm]? = some θ ∧ ((RL Y).rl θ).Locks 2) ∧
    h = (u.toWord.map fun p => (Sum.inl ((0 : Fin 2), p.1), p.2)) ++
      (Sum.inr 0, true) :: u.toWord.reverse.map fun p => (Sum.inl ((1 : Fin 2), p.1), p.2) := by
  rw [← RL.good_eq, ← RL.done_eq] at c
  obtain ⟨huv, hh, hlen, hk⟩ := standard_comp c
  refine ⟨huv, fun k hk' => by rw [← RL.good_eq]; exact hk k hk', by omega,
    ⟨(Sum.inr 0, true), ?_, locks_zeta (lr := false) 0 true⟩, by rw [hh, RL.hist_eq]⟩
  rw [hh]
  exact hist_getElem?_norm u (by norm_num)

/-- The remark after Lemma 2.6 of 2509.17841, for `RL(Y)`. -/
theorem RL.exists_comp (u : FreeGroup Y) :
    (RL Y).ReducedComp (cfg 0 1 (FreeGroup.map Sum.inr u))
      ((u.toWord.map fun p => (Sum.inl ((0 : Fin 2), p.1), p.2)) ++
        (Sum.inr 0, true) :: u.toWord.reverse.map fun p => (Sum.inl ((1 : Fin 2), p.1), p.2))
      (cfg 1 1 (FreeGroup.map Sum.inr u)) := by
  rw [← RL.good_eq, ← RL.done_eq, ← RL.hist_eq]
  exact exists_standard_comp u

/-! ### `LR_k(Y)` and `RL_k(Y)`: Lemma 2.8 -/

theorem LRk.good_eq (k : ℕ) (u : FreeGroup Y) :
    cfgS (good true (0 : Fin (2 * k - 1 + 1)) u) = cfg 0 (FreeGroup.map Sum.inl u) 1 := rfl

theorem LRk.done_eq {k : ℕ} (hk : 1 ≤ k) (v : FreeGroup Y) :
    cfgS (done true (Fin.last (2 * k - 1)) v) =
      cfg (Fin.last (2 * k - 1)) (FreeGroup.map Sum.inl v) 1 := by
  unfold done
  rw [Fin.val_last, movesLeft_last_of_odd hk]
  rfl

/-- **Lemma 2.8 of 2509.17841**: for `k ≥ 1`, a reduced computation of `LR_k(Y)` in the standard
base from `q_1 u p_1 r_1` to `q_{2k} v p_{2k} r_{2k}` (`u, v ∈ F(Y₁)`) has `u = v`,
`|W_i|_a = |W_0|_a = ‖u‖ =: ℓ` for all `i`, and length `2ℓk + 2k − 1`. Its history is `hist u 0`. -/
theorem LRk.lemma_2_8 {k : ℕ} (hk : 1 ≤ k) {u v : FreeGroup Y} {h : List (Lbl Y (2 * k - 1) × Bool)}
    (c : (LRk Y k).ReducedComp (cfg 0 (FreeGroup.map Sum.inl u) 1) h
      (cfg (Fin.last (2 * k - 1)) (FreeGroup.map Sum.inl v) 1)) :
    u = v ∧
    (∀ i ≤ h.length,
      ((LRk Y k).run (cfg 0 (FreeGroup.map Sum.inl u) 1) (h.take i)).aLen = u.norm) ∧
    h.length = 2 * k * u.norm + 2 * k - 1 ∧ h = hist true u 0 := by
  rw [← LRk.good_eq, ← LRk.done_eq hk] at c
  obtain ⟨huv, hh, hlen, hi⟩ := standard_comp c
  refine ⟨huv, fun i hi' => by rw [← LRk.good_eq]; exact hi i hi', ?_, hh⟩
  rw [hlen, show 2 * k - 1 + 1 = 2 * k by omega]
  generalize 2 * k * u.norm = X
  omega

/-- The remark after Lemma 2.8 of 2509.17841, for `LR_k(Y)`. -/
theorem LRk.exists_comp {k : ℕ} (hk : 1 ≤ k) (u : FreeGroup Y) :
    (LRk Y k).ReducedComp (cfg 0 (FreeGroup.map Sum.inl u) 1) (hist true u 0)
      (cfg (Fin.last (2 * k - 1)) (FreeGroup.map Sum.inl u) 1) := by
  rw [← LRk.good_eq, ← LRk.done_eq hk]
  exact exists_standard_comp u

theorem RLk.good_eq (k : ℕ) (u : FreeGroup Y) :
    cfgS (good false (0 : Fin (2 * k - 1 + 1)) u) = cfg 0 1 (FreeGroup.map Sum.inr u) := rfl

theorem RLk.done_eq {k : ℕ} (hk : 1 ≤ k) (v : FreeGroup Y) :
    cfgS (done false (Fin.last (2 * k - 1)) v) =
      cfg (Fin.last (2 * k - 1)) 1 (FreeGroup.map Sum.inr v) := by
  unfold done
  rw [Fin.val_last, movesLeft_last_of_odd hk]
  rfl

/-- The analogue of Lemma 2.8 of 2509.17841 for `RL_k(Y)`: for `k ≥ 1`, a reduced computation from
`q_1 p_1 u r_1` to `q_{2k} p_{2k} v r_{2k}` (`u, v ∈ F(Y₂)`) has `u = v`, `|W_i|_a = ‖u‖ =: ℓ` for
all `i`, and length `2ℓk + 2k − 1`. Its history is `hist u 0`. -/
theorem RLk.lemma_2_8 {k : ℕ} (hk : 1 ≤ k) {u v : FreeGroup Y} {h : List (Lbl Y (2 * k - 1) × Bool)}
    (c : (RLk Y k).ReducedComp (cfg 0 1 (FreeGroup.map Sum.inr u)) h
      (cfg (Fin.last (2 * k - 1)) 1 (FreeGroup.map Sum.inr v))) :
    u = v ∧
    (∀ i ≤ h.length,
      ((RLk Y k).run (cfg 0 1 (FreeGroup.map Sum.inr u)) (h.take i)).aLen = u.norm) ∧
    h.length = 2 * k * u.norm + 2 * k - 1 ∧ h = hist false u 0 := by
  rw [← RLk.good_eq, ← RLk.done_eq hk] at c
  obtain ⟨huv, hh, hlen, hi⟩ := standard_comp c
  refine ⟨huv, fun i hi' => by rw [← RLk.good_eq]; exact hi i hi', ?_, hh⟩
  rw [hlen, show 2 * k - 1 + 1 = 2 * k by omega]
  generalize 2 * k * u.norm = X
  omega

/-- The remark after Lemma 2.8 of 2509.17841, for `RL_k(Y)`. -/
theorem RLk.exists_comp {k : ℕ} (hk : 1 ≤ k) (u : FreeGroup Y) :
    (RLk Y k).ReducedComp (cfg 0 1 (FreeGroup.map Sum.inr u)) (hist false u 0)
      (cfg (Fin.last (2 * k - 1)) 1 (FreeGroup.map Sum.inr u)) := by
  rw [← RLk.good_eq, ← RLk.done_eq hk]
  exact exists_standard_comp u

end Primitive

end SMachineEmulation
