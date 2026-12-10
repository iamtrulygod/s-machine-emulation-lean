/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.Defs
import Mathlib.Order.SymmDiff
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# Fragments and the order on hardwares (CW23, Definition 3.2)

Chornomaz–Wagner (arXiv:2304.07603), Definition 3.2, the part on fragments:

* fragments `(i, w, p)`, written `[i → w i]` (`p = lt`), `[i → i w]` (`p = rt`), `[i = w]` (`p = g`);
  trivial fragments; valid sets and their equivalence (`FragValid`, `FragEquiv`,
  `fragEquiv_equivalence`);
* the valid set `F_H(A)` of an action (`SGAction.frags`) and the action `A_H(F)` of a valid set
  (`SGAction.ofFrags`), with `A_H(F_H(A)) = A` (`SGAction.ofFrags_frags`), `A_H(F') = A_H(F'')` for
  equivalent `F'`, `F''` (`SGAction.ofFrags_congr`), and `F_H(A_H(F)) ~ F`
  (`SGAction.frags_ofFrags_equiv`);
* the collection `H*` of hardwares over fixed sets `I*`, `A*` of indices and letters (`HW`), the
  order `≤` (a partial order whose nonempty subsets have greatest lower bounds, `HW.exists_isGLB`,
  and in which any two elements have a least upper bound, `HW.exists_isLUB_pair`), compatibility with
  a valid set, and the minimal compatible hardware `H_F` (`HW.ofFrags`, `HW.compatible_iff`,
  `HW.isLeast_ofFrags`); equivalent valid sets can have incomparable minimal hardwares
  (`HW.ofFrags_incomparable`).

In `HW` the alphabet tuple is a function `ι → Finset α` that is empty off the index set, so that two
hardwares with the same indices and alphabets are equal.
-/

namespace SMachineEmulation

open FreeGroup

open scoped symmDiff

universe u w

/-- the kinds `lt`, `rt`, `g` of fragments -/
inductive FragKind
  | lt
  | rt
  | g
  deriving DecidableEq, Fintype

/-- A *fragment* `(i, w, p)` (CW23, Definition 3.2): `[i → w i]` for `p = lt`, `[i → i w]` for
`p = rt`, and `[i = w]` for `p = g`. -/
@[ext]
structure Fragment (ι : Type w) (α : Type u) where
  /-- the index -/
  i : ι
  /-- the word -/
  w : FreeGroup α
  /-- the kind -/
  p : FragKind

variable {ι : Type w} {α : Type u}

/-- The fragments `[i → 1 i]` and `[i → i 1]` are *trivial* (CW23, Definition 3.2). -/
def Fragment.IsTrivial (f : Fragment ι α) : Prop := f.w = 1 ∧ f.p ≠ .g

/-- A set of fragments is *valid* (CW23, Definition 3.2): finite, and with at most one fragment of
each index and kind. -/
def FragValid (F : Set (Fragment ι α)) : Prop :=
  F.Finite ∧ ∀ f ∈ F, ∀ f' ∈ F, f.i = f'.i → f.p = f'.p → f = f'

/-- Two sets of fragments are *equivalent* (CW23, Definition 3.2) if they differ only on trivial
fragments. -/
def FragEquiv (F F' : Set (Fragment ι α)) : Prop := ∀ f ∈ F ∆ F', f.IsTrivial

/-- Equivalence of sets of fragments is an equivalence relation (CW23, Definition 3.2). -/
theorem fragEquiv_equivalence : Equivalence (@FragEquiv ι α) where
  refl F f hf := by simp at hf
  symm h f hf := h f (by rwa [symmDiff_comm])
  trans := fun {F G K} h h' f hf => by
    rcases (show F ∆ K ⊆ F ∆ G ∪ G ∆ K from symmDiff_triangle F G K) hf with hf | hf
    · exact h f hf
    · exact h' f hf

theorem FragValid.eq {F : Set (Fragment ι α)} (hF : FragValid F) {i : ι} {w w' : FreeGroup α}
    {p : FragKind} (h : ⟨i, w, p⟩ ∈ F) (h' : ⟨i, w', p⟩ ∈ F) : w = w' :=
  congrArg Fragment.w (hF.2 _ h _ h' rfl rfl)

namespace SGAction

variable {I : Type w} {H : SGHardware α I}

/-- The valid set of fragments `F_H(A)` of an action `A = (t, g)` (CW23, Definition 3.2):
`[i → t(i, l) i]`, `[i → i t(i, r)]` for every `i`, and `[i = g(i)]` when `g(i) ≠ NA`. -/
def frags (a : SGAction H) : Set (Fragment I α) :=
  {f | (f.p = .lt ∧ f.w = a.tl f.i) ∨ (f.p = .rt ∧ f.w = a.tr f.i) ∨
    (f.p = .g ∧ a.g f.i = some f.w)}

theorem mem_frags (a : SGAction H) {i : I} {w : FreeGroup α} {p : FragKind} :
    Fragment.mk i w p ∈ a.frags ↔
      (p = .lt ∧ w = a.tl i) ∨ (p = .rt ∧ w = a.tr i) ∨ (p = .g ∧ a.g i = some w) := Iff.rfl

/-- `F_H(A)` is a valid set of fragments over `H` (CW23, Definition 3.2). -/
theorem frags_valid (a : SGAction H) : FragValid a.frags := by
  refine ⟨?_, ?_⟩
  · have := H.finite_I
    refine (Set.finite_univ.image fun x : I × FragKind =>
      (⟨x.1, match x.2 with
        | .lt => a.tl x.1
        | .rt => a.tr x.1
        | .g => (a.g x.1).getD 1, x.2⟩ : Fragment I α)).subset ?_
    rintro ⟨i, w, p⟩ hf
    refine ⟨(i, p), trivial, ?_⟩
    rcases (a.mem_frags).1 hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h⟩
    · rfl
    · rfl
    · simp [h]
  · rintro ⟨i, w, p⟩ hf ⟨i', w', p'⟩ hf' hi hp
    simp only at hi hp
    subst hi hp
    simp only [Fragment.mk.injEq, true_and, and_true]
    rcases (a.mem_frags).1 hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h⟩ <;>
      rcases (a.mem_frags).1 hf' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all

/-- The fragments of `F_H(A)` are fragments over `H`. -/
theorem frags_mem (a : SGAction H) : ∀ f ∈ a.frags, f.w ∈ wordsOver (H.A f.i) := by
  rintro ⟨i, w, p⟩ hf
  rcases (a.mem_frags).1 hf with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, h⟩
  · exact a.tl_mem i
  · exact a.tr_mem i
  · exact a.g_mem i w h

/-- `F_H(A)` has no guard fragment of index `i` when `g(i) = NA` (CW23, Definition 3.2). -/
theorem frags_g_none (a : SGAction H) {i : I} (h : a.g i = none) (w : FreeGroup α) :
    Fragment.mk i w .g ∉ a.frags := by
  intro hf
  rcases (a.mem_frags).1 hf with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2⟩
  · cases h1
  · cases h1
  · simp [h] at h2

open Classical in
/-- The action `A_H(F)` of a set of fragments over `H` (CW23, Definition 3.2): `t(i, l) = w` if
`[i → w i] ∈ F` and `1` if there is none, likewise for `t(i, r)`, and `g(i) = w` if `[i = w] ∈ F` and
`NA` if there is none. -/
noncomputable def ofFrags (F : Set (Fragment I α)) (hF : ∀ f ∈ F, f.w ∈ wordsOver (H.A f.i)) :
    SGAction H where
  tl i := if h : ∃ w, Fragment.mk i w .lt ∈ F then h.choose else 1
  tr i := if h : ∃ w, Fragment.mk i w .rt ∈ F then h.choose else 1
  g i := if h : ∃ w, Fragment.mk i w .g ∈ F then some h.choose else none
  tl_mem i := by
    split_ifs with h
    · exact hF ⟨i, _, .lt⟩ h.choose_spec
    · exact one_mem _
  tr_mem i := by
    split_ifs with h
    · exact hF ⟨i, _, .rt⟩ h.choose_spec
    · exact one_mem _
  g_mem i u hu := by
    split_ifs at hu with h
    · cases hu; exact hF ⟨i, _, .g⟩ h.choose_spec

variable {F F' : Set (Fragment I α)} {hF : ∀ f ∈ F, f.w ∈ wordsOver (H.A f.i)}
  {hF' : ∀ f ∈ F', f.w ∈ wordsOver (H.A f.i)}

theorem ofFrags_tl_of_mem (hv : FragValid F) {i : I} {w : FreeGroup α} (h : Fragment.mk i w .lt ∈ F) :
    (ofFrags F hF).tl i = w := by
  have he : ∃ w, Fragment.mk i w .lt ∈ F := ⟨w, h⟩
  simp only [ofFrags, he, ↓reduceDIte]
  exact hv.eq he.choose_spec h

theorem ofFrags_tl_of_not {i : I} (h : ¬ ∃ w, Fragment.mk i w .lt ∈ F) :
    (ofFrags F hF).tl i = 1 := by
  simp only [ofFrags, h, ↓reduceDIte]

theorem ofFrags_tr_of_mem (hv : FragValid F) {i : I} {w : FreeGroup α} (h : Fragment.mk i w .rt ∈ F) :
    (ofFrags F hF).tr i = w := by
  have he : ∃ w, Fragment.mk i w .rt ∈ F := ⟨w, h⟩
  simp only [ofFrags, he, ↓reduceDIte]
  exact hv.eq he.choose_spec h

theorem ofFrags_tr_of_not {i : I} (h : ¬ ∃ w, Fragment.mk i w .rt ∈ F) :
    (ofFrags F hF).tr i = 1 := by
  simp only [ofFrags, h, ↓reduceDIte]

theorem ofFrags_g_of_mem (hv : FragValid F) {i : I} {w : FreeGroup α} (h : Fragment.mk i w .g ∈ F) :
    (ofFrags F hF).g i = some w := by
  have he : ∃ w, Fragment.mk i w .g ∈ F := ⟨w, h⟩
  simp only [ofFrags, he, ↓reduceDIte, Option.some.injEq]
  exact hv.eq he.choose_spec h

theorem ofFrags_g_of_not {i : I} (h : ¬ ∃ w, Fragment.mk i w .g ∈ F) :
    (ofFrags F hF).g i = none := by
  simp only [ofFrags, h, ↓reduceDIte]

theorem ofFrags_g_eq_some {i : I} {u : FreeGroup α} (h : (ofFrags F hF).g i = some u) :
    Fragment.mk i u .g ∈ F := by
  simp only [ofFrags] at h
  split_ifs at h with he
  · cases h; exact he.choose_spec

/-- `A_H(F_H(A)) = A` (CW23, Definition 3.2). -/
theorem ofFrags_frags (a : SGAction H) : ofFrags a.frags a.frags_mem = a := by
  have hv := a.frags_valid
  ext1
  · funext i; exact ofFrags_tl_of_mem hv ((a.mem_frags (w := a.tl i)).2 (Or.inl ⟨rfl, rfl⟩))
  · funext i
    exact ofFrags_tr_of_mem hv ((a.mem_frags (w := a.tr i)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · funext i
    rcases h : a.g i with _ | u
    · refine ofFrags_g_of_not ?_
      rintro ⟨w, hw⟩
      exact a.frags_g_none h w hw
    · exact ofFrags_g_of_mem hv ((a.mem_frags).2 (Or.inr (Or.inr ⟨rfl, h⟩)))

/-- In equivalent valid sets, the transformation fragments of one kind and index agree or are
trivial. -/
private theorem trans_eq_of_equiv (hv : FragValid F) (hv' : FragValid F') (he : FragEquiv F F')
    {p : FragKind} {i : I} {w w' : FreeGroup α} (h : Fragment.mk i w p ∈ F)
    (h' : Fragment.mk i w' p ∈ F') : w = w' := by
  by_contra hne
  have h1 : Fragment.mk i w p ∉ F' := fun h1 => hne (hv'.eq h1 h')
  have h2 : Fragment.mk i w' p ∉ F := fun h2 => hne (hv.eq h h2)
  have t1 := he _ (Set.mem_symmDiff.2 (Or.inl ⟨h, h1⟩))
  have t2 := he _ (Set.mem_symmDiff.2 (Or.inr ⟨h', h2⟩))
  exact hne (t1.1.trans t2.1.symm)

private theorem trivial_of_equiv (he : FragEquiv F F') {f : Fragment I α} (h : f ∈ F)
    (h' : f ∉ F') : f.IsTrivial :=
  he _ (Set.mem_symmDiff.2 (Or.inl ⟨h, h'⟩))

/-- `A_H(F') = A_H(F'')` for equivalent valid sets `F'`, `F''` (CW23, Definition 3.2). -/
theorem ofFrags_congr (hv : FragValid F) (hv' : FragValid F') (he : FragEquiv F F') :
    ofFrags F hF = ofFrags F' hF' := by
  have he' : FragEquiv F' F := fragEquiv_equivalence.symm he
  ext1
  · funext i
    by_cases h : ∃ w, Fragment.mk i w .lt ∈ F <;> by_cases h' : ∃ w, Fragment.mk i w .lt ∈ F'
    · obtain ⟨w, hw⟩ := h; obtain ⟨w', hw'⟩ := h'
      rw [ofFrags_tl_of_mem hv hw, ofFrags_tl_of_mem hv' hw']
      exact trans_eq_of_equiv hv hv' he hw hw'
    · obtain ⟨w, hw⟩ := h
      rw [ofFrags_tl_of_mem hv hw, ofFrags_tl_of_not h']
      exact (trivial_of_equiv he hw fun hm => h' ⟨_, hm⟩).1
    · obtain ⟨w', hw'⟩ := h'
      rw [ofFrags_tl_of_not h, ofFrags_tl_of_mem hv' hw']
      exact (trivial_of_equiv he' hw' fun hm => h ⟨_, hm⟩).1.symm
    · rw [ofFrags_tl_of_not h, ofFrags_tl_of_not h']
  · funext i
    by_cases h : ∃ w, Fragment.mk i w .rt ∈ F <;> by_cases h' : ∃ w, Fragment.mk i w .rt ∈ F'
    · obtain ⟨w, hw⟩ := h; obtain ⟨w', hw'⟩ := h'
      rw [ofFrags_tr_of_mem hv hw, ofFrags_tr_of_mem hv' hw']
      exact trans_eq_of_equiv hv hv' he hw hw'
    · obtain ⟨w, hw⟩ := h
      rw [ofFrags_tr_of_mem hv hw, ofFrags_tr_of_not h']
      exact (trivial_of_equiv he hw fun hm => h' ⟨_, hm⟩).1
    · obtain ⟨w', hw'⟩ := h'
      rw [ofFrags_tr_of_not h, ofFrags_tr_of_mem hv' hw']
      exact (trivial_of_equiv he' hw' fun hm => h ⟨_, hm⟩).1.symm
    · rw [ofFrags_tr_of_not h, ofFrags_tr_of_not h']
  · funext i
    have hg : ∀ w, Fragment.mk i w .g ∈ F ↔ Fragment.mk i w .g ∈ F' := by
      intro w
      constructor
      · intro hw
        by_contra hn
        exact (trivial_of_equiv he hw hn).2 rfl
      · intro hw
        by_contra hn
        exact (trivial_of_equiv he' hw hn).2 rfl
    by_cases h : ∃ w, Fragment.mk i w .g ∈ F
    · obtain ⟨w, hw⟩ := h
      rw [ofFrags_g_of_mem hv hw, ofFrags_g_of_mem hv' ((hg w).1 hw)]
    · rw [ofFrags_g_of_not h, ofFrags_g_of_not (fun ⟨w, hw⟩ => h ⟨w, (hg w).2 hw⟩)]

/-- `F_H(A_H(F))` is equivalent to `F` for a valid set `F` (CW23, Definition 3.2). -/
theorem frags_ofFrags_equiv (hv : FragValid F) : FragEquiv (ofFrags F hF).frags F := by
  rintro ⟨i, w, p⟩ hf
  rcases Set.mem_symmDiff.1 hf with ⟨hf, hn⟩ | ⟨hf, hn⟩
  · rcases (SGAction.mem_frags _).1 hf with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · by_cases he : ∃ w, Fragment.mk i w .lt ∈ F
      · obtain ⟨w', hw'⟩ := he
        rw [ofFrags_tl_of_mem hv hw'] at h
        exact absurd (h ▸ hw') hn
      · exact ⟨h.trans (ofFrags_tl_of_not he), by simp⟩
    · by_cases he : ∃ w, Fragment.mk i w .rt ∈ F
      · obtain ⟨w', hw'⟩ := he
        rw [ofFrags_tr_of_mem hv hw'] at h
        exact absurd (h ▸ hw') hn
      · exact ⟨h.trans (ofFrags_tr_of_not he), by simp⟩
    · exact absurd (ofFrags_g_eq_some h) hn
  · exfalso
    apply hn
    rcases p
    · exact Or.inl ⟨rfl, (ofFrags_tl_of_mem hv hf).symm⟩
    · exact Or.inr (Or.inl ⟨rfl, (ofFrags_tr_of_mem hv hf).symm⟩)
    · exact Or.inr (Or.inr ⟨rfl, ofFrags_g_of_mem hv hf⟩)

end SGAction

/-! ### The collection `H*` of hardwares -/

/-- An element `(I, A)` of `H*` (CW23, Definition 3.2): a finite set `I ⊆ I*` of indices and finite
alphabets `A_i ⊆ A*` for `i ∈ I` (encoded as `A i = ∅` for `i ∉ I`). -/
@[ext]
structure HW (ι : Type w) (α : Type u) where
  /-- the indices -/
  I : Finset ι
  /-- the alphabets -/
  A : ι → Finset α
  A_eq : ∀ i ∉ I, A i = ∅

namespace HW

/-- `H₁ ≤ H₂` iff `I₁ ⊆ I₂` and `A₁(i) ⊆ A₂(i)` for all `i ∈ I₁` (CW23, Definition 3.2): a partial
order. -/
instance : PartialOrder (HW ι α) where
  le H₁ H₂ := H₁.I ⊆ H₂.I ∧ ∀ i ∈ H₁.I, H₁.A i ⊆ H₂.A i
  le_refl _ := ⟨subset_rfl, fun _ _ => subset_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, fun i hi => (h₁.2 i hi).trans (h₂.2 i (h₁.1 hi))⟩
  le_antisymm H₁ H₂ h₁ h₂ := by
    have hI := h₁.1.antisymm h₂.1
    ext1
    · exact hI
    · funext i
      by_cases hi : i ∈ H₁.I
      · exact (h₁.2 i hi).antisymm (h₂.2 i (hI ▸ hi))
      · rw [H₁.A_eq i hi, H₂.A_eq i (hI ▸ hi)]

theorem le_def {H₁ H₂ : HW ι α} : H₁ ≤ H₂ ↔ H₁.I ⊆ H₂.I ∧ ∀ i ∈ H₁.I, H₁.A i ⊆ H₂.A i := Iff.rfl

open Classical in
/-- Every nonempty subset of `H*` has a greatest lower bound (CW23, Definition 3.2: `H*` is a
complete meet-semilattice). -/
theorem exists_isGLB (𝓗 : Set (HW ι α)) (h𝓗 : 𝓗.Nonempty) : ∃ H, IsGLB 𝓗 H := by
  obtain ⟨H₀, hH₀⟩ := h𝓗
  let I := H₀.I.filter fun i => ∀ H ∈ 𝓗, i ∈ H.I
  refine ⟨⟨I, fun i => if i ∈ I then (H₀.A i).filter fun a => ∀ H ∈ 𝓗, a ∈ H.A i else ∅,
    fun i hi => by simp [hi]⟩, ?_, ?_⟩
  · intro H hH
    refine ⟨fun i hi => (Finset.mem_filter.1 hi).2 H hH, fun i hi a ha => ?_⟩
    simp only [hi, ↓reduceIte, Finset.mem_filter] at ha
    exact ha.2 H hH
  · intro K hK
    have hI : K.I ⊆ I := fun i hi =>
      Finset.mem_filter.2 ⟨(hK hH₀).1 hi, fun H hH => (hK hH).1 hi⟩
    refine ⟨hI, fun i hi a ha => ?_⟩
    simp only [hI hi, ↓reduceIte, Finset.mem_filter]
    exact ⟨(hK hH₀).2 i hi ha, fun H hH => (hK hH).2 i hi ha⟩

open Classical in
/-- Any two elements of `H*` have a least upper bound. -/
theorem exists_isLUB_pair (H₁ H₂ : HW ι α) : ∃ H, IsLUB {H₁, H₂} H := by
  refine ⟨⟨H₁.I ∪ H₂.I, fun i => H₁.A i ∪ H₂.A i, fun i hi => ?_⟩, ?_, ?_⟩
  · simp only [Finset.mem_union, not_or] at hi
    rw [H₁.A_eq i hi.1, H₂.A_eq i hi.2, Finset.empty_union]
  · rintro H (rfl | rfl)
    · exact ⟨Finset.subset_union_left, fun _ _ => Finset.subset_union_left⟩
    · exact ⟨Finset.subset_union_right, fun _ _ => Finset.subset_union_right⟩
  · intro K hK
    have h₁ := hK (Set.mem_insert _ _)
    have h₂ := hK (Set.mem_insert_of_mem _ rfl)
    refine ⟨Finset.union_subset h₁.1 h₂.1, fun i _ => Finset.union_subset ?_ ?_⟩
    · by_cases hi : i ∈ H₁.I
      · exact h₁.2 i hi
      · rw [H₁.A_eq i hi]; exact Finset.empty_subset _
    · by_cases hi : i ∈ H₂.I
      · exact h₂.2 i hi
      · rw [H₂.A_eq i hi]; exact Finset.empty_subset _

/-- `H` is *compatible* with a set of fragments `F` (CW23, Definition 3.2): every `(i, w, p) ∈ F`
has `i ∈ I` and `w ∈ F(A_i)`. -/
def Compatible (H : HW ι α) (F : Set (Fragment ι α)) : Prop :=
  ∀ f ∈ F, f.i ∈ H.I ∧ f.w ∈ wordsOver (↑(H.A f.i) : Set α)

variable [DecidableEq ι] [DecidableEq α]

/-- the letters of the reduced word of `w` -/
def letters (w : FreeGroup α) : Finset α := (w.toWord.map Prod.fst).toFinset

/-- The minimal hardware `H_F` compatible with a finite set of fragments `F` (CW23,
Definition 3.2): the indices of `F`, and for each index the letters of its fragments. -/
def ofFrags (F : Finset (Fragment ι α)) : HW ι α where
  I := F.image Fragment.i
  A i := (F.filter fun f => f.i = i).biUnion fun f => letters f.w
  A_eq i hi := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨f, ⟨hf, rfl⟩, -⟩
      exact absurd (Finset.mem_image.2 ⟨f, hf, rfl⟩) hi
    · intro h; simp at h

theorem mem_letters {w : FreeGroup α} {a : α} : a ∈ letters w ↔ ∃ p ∈ w.toWord, p.1 = a := by
  simp [letters]

/-- `H` is compatible with `F` iff `H_F ≤ H` (CW23, Definition 3.2). -/
theorem compatible_iff (H : HW ι α) (F : Finset (Fragment ι α)) :
    H.Compatible ↑F ↔ ofFrags F ≤ H := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i _ a ha => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hi
      exact (h f hf).1
    · simp only [ofFrags, Finset.mem_biUnion, Finset.mem_filter] at ha
      obtain ⟨f, ⟨hf, rfl⟩, ha⟩ := ha
      obtain ⟨p, hp, rfl⟩ := mem_letters.1 ha
      exact mem_wordsOver_iff.1 (h f hf).2 p hp
  · intro h f hf
    have hi : f.i ∈ (ofFrags F).I := Finset.mem_image.2 ⟨f, hf, rfl⟩
    refine ⟨h.1 hi, mem_wordsOver_iff.2 fun p hp => h.2 f.i hi ?_⟩
    simp only [ofFrags, Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨f, ⟨hf, rfl⟩, mem_letters.2 ⟨p, hp, rfl⟩⟩

/-- `H_F` is the unique minimal hardware compatible with `F` (CW23, Definition 3.2). -/
theorem isLeast_ofFrags (F : Finset (Fragment ι α)) :
    IsLeast {H | H.Compatible ↑F} (ofFrags F) :=
  ⟨(compatible_iff _ F).2 le_rfl, fun _ hH => (compatible_iff _ F).1 hH⟩

/-- Equivalent valid sets of fragments can have incomparable minimal hardwares (CW23,
Definition 3.2): `{[0 → 1 0]}` and `{[1 → 1 1]}`. -/
theorem ofFrags_incomparable :
    ∃ F F' : Finset (Fragment ℕ Unit), FragValid (F : Set (Fragment ℕ Unit)) ∧
      FragValid (F' : Set (Fragment ℕ Unit)) ∧ FragEquiv (F : Set (Fragment ℕ Unit)) (F' : Set (Fragment ℕ Unit)) ∧
      ¬ ofFrags F ≤ ofFrags F' ∧ ¬ ofFrags F' ≤ ofFrags F := by
  refine ⟨{⟨0, 1, .lt⟩}, {⟨1, 1, .lt⟩}, ⟨Set.toFinite _, ?_⟩, ⟨Set.toFinite _, ?_⟩, ?_, ?_, ?_⟩
  · intro f hf f' hf' _ _; simp_all
  · intro f hf f' hf' _ _; simp_all
  · intro f hf
    rw [Set.mem_symmDiff] at hf
    rcases hf with ⟨hf, -⟩ | ⟨hf, -⟩ <;> simp only [Finset.coe_singleton,
      Set.mem_singleton_iff] at hf <;> subst hf <;> exact ⟨rfl, by decide⟩
  · intro h
    have h0 : (0 : ℕ) ∈ (ofFrags ({⟨0, 1, .lt⟩} : Finset (Fragment ℕ Unit))).I := by
      simp [ofFrags]
    have := h.1 h0
    simp [ofFrags] at this
  · intro h
    have h0 : (1 : ℕ) ∈ (ofFrags ({⟨1, 1, .lt⟩} : Finset (Fragment ℕ Unit))).I := by
      simp [ofFrags]
    have := h.1 h0
    simp [ofFrags] at this

end HW

end SMachineEmulation
