/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.Theorem810
import SMachineEmulation.SGraph.Copy

/-!
# Example 8.8: the expansion of `syn(a, b, c)` (CW23, Section 8, Figure 8)

Chornomaz–Wagner (arXiv:2304.07603), Example 8.8. Expanding `syn` adds the invisible tapes `c_a`,
`c_b`, so the seven-tape type of Example 6.6 is too small (`syn` uses all seven tapes and no internal
tape renaming map exists over it). This file rebuilds `syn` over the type `Tape` of the nine tapes
`a, b, c, a', b', d', d'', c_a, c_b`, with the same edges, instances and alphabets as
`SGraph/Example66.lean` (the constructions and proofs are those of that file, with `H_syn` on the
seven old tapes).

## Results

* `Rint`: the internal tape renaming maps (`c ↦ c_a` for `copy_A(a, a')`, `c ↦ c_b` for
  `copy_B(b, b')`).
* `Iint_eq`: the expansion of an edge labelled by an operation of `Obj₀` adds no tapes, and that of a
  copy edge adds one tape (`I^int_copy = {c}`); `card_expSt`: it adds no states, resp. two states
  (`|S_copy − SF_copy| = 2`); `card_newSt`: four new states in all.
* `hw_I`: `I_{G^exp} = {a, b, c, a', b', d', d'', c_a, c_b}`.
* `expObj1`: `EXP(Obj₁)` with the single operation `EXP(syn)`; `exp_internal`: the new tapes `c_a`, `c_b`
  are internal, and the old tapes keep their kind.
-/

namespace SMachineEmulation

namespace SStar

namespace Ex88

open FreeGroup

universe u

/-- the seven tapes of Example 6.6 and the invisible tapes `c_a`, `c_b` of Example 8.8 -/
inductive Tape
  | a | b | c | a' | b' | d' | d'' | ca | cb
  deriving DecidableEq, Fintype

/-- the states of `check0` and `inc2` -/
inductive St0
  | s | f
  deriving DecidableEq, Fintype

variable {α : Type} (δ : α)

/-! ### `Obj₀[a]` -/

/-- the hardware of `check0` and `inc2`: the tape `a` with the alphabet `{δ}` -/
def hw0 : HW Tape α where
  I := {.a}
  A i := if i = .a then {δ} else ∅
  A_eq i hi := by
    rw [Finset.mem_singleton] at hi
    simp [hi]

theorem mem_hw0 {i : Tape} (h : i ∈ (hw0 δ).I) : i = .a := Finset.mem_singleton.1 h

theorem zpow_mem_hw0 {i : Tape} (h : i ∈ (hw0 δ).I) (k : ℤ) :
    of δ ^ k ∈ wordsOver ((hw0 δ).A i : Set α) := by
  rw [mem_hw0 δ h]
  exact zpow_mem (of_mem_wordsOver (by simp [hw0])) k

/-- `[a = 1]` -/
def guardAct : SGAction (hw0 δ).toSG :=
  mkAct _ 1 1 (fun _ => some 1) (fun _ _ => one_mem _) (fun _ _ => one_mem _)
    (fun _ _ u h => by cases h; exact one_mem _)

/-- `[a → δ² a]` -/
def incAct : SGAction (hw0 δ).toSG :=
  mkAct _ (fun _ => of δ ^ (2 : ℤ)) 1 (fun _ => none) (fun _ hi => zpow_mem_hw0 δ hi 2)
    (fun _ _ => one_mem _) (fun _ _ _ h => by cases h)

/-- the actions of `check0` and `inc2` -/
def acts : Fin 2 → SGAction (hw0 δ).toSG := ![guardAct δ, incAct δ]

/-- the operation of degree `0` with the states `s`, `f`, one edge `s → f` labelled `act` (and its
inverse), no external tapes and the value tape `a` -/
def op0 (act : SGAction (hw0 δ).toSG) : Op0 Tape α where
  S := St0
  G := Graph.build (hw0 δ) ∅ Set.finite_empty {(St0.s, St0.f, act)} ∅ (Set.finite_singleton _)
    Set.finite_empty (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
    (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
  ext := ∅
  val := {.a}
  ext_sub := Finset.empty_subset _
  val_sub := subset_rfl
  disjoint := Finset.disjoint_empty_left _
  s := .s
  f := .f
  connected := Graph.connected_of _ .s fun t => by
    cases t
    · exact .refl
    · exact .single (Graph.fAdj_build₀ (p := (St0.s, St0.f, act)) rfl)
  condO := fun _ _ _ _ _ _ _ _ hi _ => absurd hi.1 hi.2.2
  inst_val _ h := h.elim
  imm := ∅
  imm_sub := Finset.empty_subset _

/-- `check0()` -/
def check0 : Op0 Tape α := op0 δ (guardAct δ)

/-- `inc2()` -/
def inc2 : Op0 Tape α := op0 δ (incAct δ)

/-- The object `Obj₀[a]` of CW23, Example 6.6: the value tape `a` and the operations `check0()`
(operation `0`) and `inc2()` (operation `1`). -/
def obj0 : Obj0 Tape α where
  val := {.a}
  INST := ∅
  k := 2
  k_pos := two_pos
  op m := op0 δ (acts δ m)
  INST_eq _ := rfl
  val_eq _ := rfl
  A_eq _ _ _ _ := rfl

theorem obj0_op_zero : (obj0 δ).op ⟨0, two_pos⟩ = check0 δ := rfl

theorem obj0_op_one : (obj0 δ).op ⟨1, one_lt_two⟩ = inc2 δ := rfl

/-- The alphabets: `A_check0(a) = A_inc2(a) = {δ}` (CW23, Example 6.6). -/
theorem obj0_alphabet (m : Fin 2) : ((obj0 δ).op m).G.H.A .a = {δ} := by
  simp [obj0, op0, Graph.build, hw0]

/-- the tapes `a`, `b`, `c` of `copy` (Example 5.4) as elements of `Tape` -/
def φc : Copy.Idx ↪ Tape where
  toFun
    | .a => .a
    | .b => .b
    | .c => .c
  inj' := by
    intro x y h
    cases x <;> cases y <;> first | rfl | cases h

section Copy

variable (A : Set α) [Finite A]

theorem copy_imm_sub : ({.a} : Finset Tape) ⊆ tapesOf (Copy.op A) φc .ext :=
  Finset.singleton_subset_iff.2 ((mem_tapesOf _ _).2 ⟨.a, rfl, rfl⟩)

/-- `copy_A` (Example 5.4) as an operation of degree `0`, with the immutable external tape `a`
(Lemma 5.6) -/
noncomputable def copyOp : Op0 Tape α := ofOperation (Copy.op A) φc {.a} (copy_imm_sub A)

/-- `copy_A` as an object of degree `0` (a proper operation) -/
noncomputable def copyObj : Obj0 Tape α := Obj.single (copyOp A)

theorem mem_copyOp_ext {i : Tape} : i ∈ (copyOp A).ext ↔ i = .a ∨ i = .b := by
  refine (mem_tapesOf (Copy.op A) φc).trans ⟨?_, ?_⟩
  · rintro ⟨j, hj, rfl⟩
    cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
    · cases hj
  · rintro (rfl | rfl)
    · exact ⟨Copy.Idx.a, rfl, rfl⟩
    · exact ⟨Copy.Idx.b, rfl, rfl⟩

theorem copyOp_val : (copyOp A).val = ∅ := by
  change tapesOf (Copy.op A) φc .val = ∅
  ext i
  refine ⟨fun h => ?_, fun h => absurd h (Finset.notMem_empty i)⟩
  obtain ⟨j, hj, -⟩ := (mem_tapesOf (Copy.op A) φc).1 h
  exact absurd hj (Copy.kind_ne_val A j)

theorem copyObj_isProper : (copyObj A).IsProper :=
  (Obj.single_isProper_iff _).2 (copyOp_val A)

end Copy

/-! ### `Obj₁[d']` -/

noncomputable section Syn

variable (A B C : Set α) [Finite A] [Finite B] [Finite C]

/-- the alphabets of `syn` -/
def hsA : Tape → Finset α
  | .a | .a' => (Set.toFinite A).toFinset
  | .b | .b' => (Set.toFinite B).toFinset
  | .c => (Set.toFinite C).toFinset
  | .d' | .d'' => {δ}
  | .ca | .cb => ∅

/-- the seven tapes of Example 6.6 -/
def I7 : Finset Tape := {.a, .b, .c, .a', .b', .d', .d''}

theorem mem_I7 : ∀ i, i ∈ I7 ↔ i ≠ .ca ∧ i ≠ .cb := by decide

/-- the hardware `H_syn`: the seven tapes of Example 6.6 -/
def hsyn : HW Tape α where
  I := I7
  A := hsA δ A B C
  A_eq i hi := by
    rw [mem_I7, not_and_or, not_not, not_not] at hi
    rcases hi with rfl | rfl <;> rfl

theorem mem_hsyn {i : Tape} : i ∈ (hsyn δ A B C).I ↔ i ≠ .ca ∧ i ≠ .cb := mem_I7 i

theorem mem_hsyn_of_A {t : Tape} (h : (hsyn δ A B C).A t ≠ ∅) : t ∈ (hsyn δ A B C).I := by
  by_contra hn
  exact h ((hsyn δ A B C).A_eq t hn)

/-- the value tape renaming map `a ↦ t` -/
def μt (t : Tape) : Tape → Tape := fun i => if i = .a then t else i

/-- the instance `Obj₀[t]` -/
def instC (t : Tape) : INST Tape α 0 where
  obj := obj0 δ
  μ := μt t
  injOn := by
    intro x hx y hy _
    change x ∈ (({Tape.a} : Finset Tape) : Set Tape) at hx
    change y ∈ (({Tape.a} : Finset Tape) : Set Tape) at hy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    rw [hx, hy]
  eq_self i hi := by
    change i ∉ ({Tape.a} : Finset Tape) at hi
    rw [Finset.mem_singleton] at hi
    simp [μt, hi]

/-- the instance `copy_A` -/
noncomputable def instCopy (A : Set α) [Finite A] : INST Tape α 0 where
  obj := copyObj A
  μ := id
  injOn := Set.injOn_id _
  eq_self _ _ := rfl

theorem instC_val (t : Tape) : (instC δ t).val = {t} := by
  change μt t '' (({Tape.a} : Finset Tape) : Set Tape) = {t}
  simp [μt]

theorem instCopy_val (A : Set α) [Finite A] : (instCopy A).val = ∅ := by
  change id '' ((copyOp A).val : Set Tape) = ∅
  rw [copyOp_val]
  simp

/-- the action `C.op()` of the instance `Obj₀[t]` (`op = check0` for `m = 0`, `inc2` for
`m = 1`) -/
def actC (t : Tape) (m : Fin 2) : PAct (OBJ Tape α 0) (Avail Tape α 0).2 where
  inst := instC δ t
  op := m
  ν := id
  injOn := Set.injOn_id _
  eq_self _ _ := rfl
  disjoint := by
    change Disjoint (id '' ((∅ : Finset Tape) : Set Tape)) _
    simp

/-- the external tape renaming map `a ↦ x`, `b ↦ y` of `copy(x, y)` -/
def νc (x y : Tape) : Tape → Tape
  | .a => x
  | .b => y
  | i => i

/-- the action `copy_A(x, y)` -/
noncomputable def actCopy (A : Set α) [Finite A] (x y : Tape) (hxy : x ≠ y) :
    PAct (OBJ Tape α 0) (Avail Tape α 0).2 where
  inst := instCopy A
  op := ⟨0, Nat.one_pos⟩
  ν := νc x y
  injOn := by
    intro i hi j hj h
    change i ∈ ((copyOp A).ext : Set Tape) at hi
    change j ∈ ((copyOp A).ext : Set Tape) at hj
    rw [Finset.mem_coe, mem_copyOp_ext] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rfl
    · exact absurd h hxy
    · exact absurd h.symm hxy
    · rfl
  eq_self i hi := by
    change i ∉ (copyOp A).ext at hi
    rw [mem_copyOp_ext] at hi
    cases i <;> simp_all [νc]
  disjoint := by
    rw [instCopy_val]
    simp

theorem actC_inst (t : Tape) (m : Fin 2) : (actC δ t m).inst = instC δ t := rfl

theorem actC_mentions {t : Tape} {m : Fin 2} {i : Tape} : (actC δ t m).Mentions i ↔ i = t := by
  unfold PAct.Mentions
  rw [actC_inst, instC_val]
  constructor
  · rintro (h | ⟨y, hy, -⟩)
    · exact h
    · exact absurd hy (Finset.notMem_empty y)
  · exact fun h => Or.inl h

theorem actC_not_mentionsVar {t : Tape} {m : Fin 2} {i : Tape} : ¬ (actC δ t m).MentionsVar i := by
  rintro ⟨y, hy, -⟩
  exact absurd hy (Finset.notMem_empty y)

theorem actCopy_mentionsVar {A : Set α} [Finite A] {x y : Tape} {hxy : x ≠ y} {i : Tape}
    (h : (actCopy A x y hxy).MentionsVar i) : i = x ∨ i = y := by
  obtain ⟨j, hj, rfl⟩ := h
  change j ∈ (copyOp A).ext at hj
  rw [mem_copyOp_ext] at hj
  rcases hj with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem actCopy_mentions {A : Set α} [Finite A] {x y : Tape} {hxy : x ≠ y} {i : Tape}
    (h : (actCopy A x y hxy).Mentions i) : i = x ∨ i = y := by
  rcases h with h | h
  · change i ∈ (instCopy A).val at h
    rw [instCopy_val] at h
    exact h.elim
  · exact actCopy_mentionsVar h

/-- `C_ab.op()`, `C_ab = Obj₀[d']` -/
abbrev cab (m : Fin 2) := actC δ .d' m

/-- `C_c.op()`, `C_c = Obj₀[d'']` -/
abbrev cc (m : Fin 2) := actC δ .d'' m

/-! #### The actions of degree `0` of `syn` -/

/-- the guards of `e₁` -/
def g₁ (i : Tape) : Option (FreeGroup α) :=
  if i = .a' ∨ i = .b' ∨ i = .d' ∨ i = .d'' then some 1 else none

/-- `e₁`: `[a' = 1], [b' = 1], [d' = 1], [d'' = 1]` -/
def e1Act : SGAction (hsyn δ A B C).toSG :=
  mkAct _ 1 1 g₁ (fun _ _ => one_mem _) (fun _ _ => one_mem _) (fun i _ u h => by
    unfold g₁ at h
    split_ifs at h
    · cases h; exact one_mem _)

/-- `[t = 1]` -/
def grd (t : Tape) : SGAction (hsyn δ A B C).toSG :=
  mkAct _ 1 1 (fun i => if i = t then some 1 else none) (fun _ _ => one_mem _)
    (fun _ _ => one_mem _) (fun i _ u h => by
      split_ifs at h
      · cases h; exact one_mem _)

/-- `[t → t x⁻¹]` -/
def dec (t : Tape) (x : α) (hx : x ∈ ((hsyn δ A B C).A t : Set α)) :
    SGAction (hsyn δ A B C).toSG :=
  mkAct _ 1 (fun i => if i = t then (of x)⁻¹ else 1) (fun _ => none) (fun _ _ => one_mem _)
    (fun i _ => by
      split_ifs with h
      · subst h; exact inv_mem (of_mem_wordsOver hx)
      · exact one_mem _)
    (fun _ _ _ h => by cases h)

theorem memA (x : A) : x.1 ∈ ((hsyn δ A B C).A .a' : Set α) := by
  simp only [hsyn, hsA, Set.Finite.coe_toFinset]; exact x.2

theorem memB (x : B) : x.1 ∈ ((hsyn δ A B C).A .b' : Set α) := by
  simp only [hsyn, hsA, Set.Finite.coe_toFinset]; exact x.2

theorem memC (x : C) : x.1 ∈ ((hsyn δ A B C).A .c : Set α) := by
  simp only [hsyn, hsA, Set.Finite.coe_toFinset]; exact x.2

/-- the states of `syn` -/
inductive SSt
  | s | s₁ | s₂ | s₃ | s₄ | t₁ | t₂ | t₃ | t₄ | s₅ | t₅ | t₆ | f
  deriving DecidableEq, Fintype

/-- the base edges of degree `0` of `G_syn` -/
def B0 : Set (SSt × SSt × SGAction (hsyn δ A B C).toSG) :=
  {(.s, .s₁, e1Act δ A B C), (.s₃, .t₁, grd δ A B C .a'), (.t₁, .t₃, grd δ A B C .b'),
      (.t₃, .s₅, grd δ A B C .c), (.t₆, .f, grd δ A B C .d'')} ∪
    Set.range (fun x : A => (SSt.s₃, SSt.s₄, dec δ A B C .a' x.1 (memA δ A B C x))) ∪
    Set.range (fun x : B => (SSt.t₁, SSt.t₂, dec δ A B C .b' x.1 (memB δ A B C x))) ∪
    Set.range (fun x : C => (SSt.t₃, SSt.t₄, dec δ A B C .c x.1 (memC δ A B C x)))

theorem a_ne_a' : Tape.a ≠ Tape.a' := by decide

theorem b_ne_b' : Tape.b ≠ Tape.b' := by decide

/-- the base edges of positive degree of `G_syn` -/
noncomputable def B1 : Set (SSt × SSt × PAct (OBJ Tape α 0) (Avail Tape α 0).2) :=
  {(.s₁, .s₂, actCopy A .a .a' a_ne_a'), (.s₂, .s₃, actCopy B .b .b' b_ne_b'),
    (.s₄, .s₃, cab δ 1), (.t₂, .t₁, cab δ 1), (.t₄, .t₃, cc δ 1), (.s₅, .t₅, cc δ 1),
    (.t₅, .s₅, cab δ 1), (.s₅, .t₆, cab δ 0)}

/-- `INST_syn`: `C_ab`, `C_c`, `copy_A`, `copy_B` -/
noncomputable def INSTsyn : Set (INST Tape α 0) :=
  {instC δ .d', instC δ .d'', instCopy A, instCopy B}

theorem val_of_mem_INST {x : INST Tape α 0} (hx : x ∈ INSTsyn δ A B) {i : Tape} (hi : i ∈ x.val) :
    i = .d' ∨ i = .d'' := by
  rcases hx with rfl | rfl | rfl | rfl
  · rw [instC_val] at hi; exact Or.inl hi
  · rw [instC_val] at hi; exact Or.inr hi
  · rw [instCopy_val] at hi; exact hi.elim
  · rw [instCopy_val] at hi; exact hi.elim

theorem B0_finite : (B0 δ A B C).Finite :=
  (((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union
    (Set.finite_range _)

theorem hwle_actC {t : Tape} (ht : (hsyn δ A B C).A t = {δ}) (m : Fin 2) :
    (actC δ t m).HWLE (hsyn δ A B C) := by
  refine ⟨fun x hx => ?_, fun y hy => absurd hy (Finset.notMem_empty y)⟩
  change x ∈ ({Tape.a} : Finset Tape) at hx
  rw [Finset.mem_singleton] at hx
  subst hx
  refine ⟨mem_hsyn_of_A δ A B C ?_, ?_⟩
  · change (hsyn δ A B C).A (μt t Tape.a) ≠ ∅
    simp [μt, ht]
  change ((obj0 δ).op m).G.H.A Tape.a ⊆ (hsyn δ A B C).A (μt t Tape.a)
  rw [obj0_alphabet]
  simp [μt, ht]

theorem hwle_actCopy {A' : Set α} [Finite A'] {x y : Tape} {hxy : x ≠ y}
    (hxI : x ∈ (hsyn δ A B C).I) (hyI : y ∈ (hsyn δ A B C).I)
    (hx : (hsyn δ A B C).A x = (Set.toFinite A').toFinset)
    (hy : (hsyn δ A B C).A y = (Set.toFinite A').toFinset) :
    (actCopy A' x y hxy).HWLE (hsyn δ A B C) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · change z ∈ (copyOp A').val at hz
    rw [copyOp_val] at hz
    exact absurd hz (Finset.notMem_empty z)
  · have hz' : z ∈ (copyOp A').ext := hz
    rw [mem_copyOp_ext] at hz'
    refine ⟨by rcases hz' with rfl | rfl; exacts [hxI, hyI], ?_⟩
    have key : ∀ j : Copy.Idx, ((hwOf (Copy.op A') φc).A (φc j) : Set α) = A' :=
      fun j => hwOf_A (Copy.op A') φc j
    rcases hz' with rfl | rfl
    · change (hwOf (Copy.op A') φc).A (φc .a) ⊆ (hsyn δ A B C).A x
      rw [hx, ← Finset.coe_subset, key, Set.Finite.coe_toFinset]
    · change (hwOf (Copy.op A') φc).A (φc .b) ⊆ (hsyn δ A B C).A y
      rw [hy, ← Finset.coe_subset, key, Set.Finite.coe_toFinset]

theorem B1_inst {p : SSt × SSt × PAct (OBJ Tape α 0) (Avail Tape α 0).2}
    (hp : p ∈ B1 δ A B) : p.2.2.inst ∈ INSTsyn δ A B := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem B1_hwle {p : SSt × SSt × PAct (OBJ Tape α 0) (Avail Tape α 0).2}
    (hp : p ∈ B1 δ A B) : p.2.2.HWLE (hsyn δ A B C) := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hwle_actCopy δ A B C (hxy := a_ne_a') ((mem_hsyn δ A B C).2 (by decide))
      ((mem_hsyn δ A B C).2 (by decide)) rfl rfl
  · exact hwle_actCopy δ A B C (hxy := b_ne_b') ((mem_hsyn δ A B C).2 (by decide))
      ((mem_hsyn δ A B C).2 (by decide)) rfl rfl
  all_goals exact hwle_actC δ A B C rfl _

theorem INST_disjoint : ∀ x ∈ INSTsyn δ A B, ∀ y ∈ INSTsyn δ A B, x ≠ y →
    Disjoint x.val y.val := by
  intro x hx y hy hne
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | simp [instC_val, instCopy_val]

theorem B0_immVar {p : SSt × SSt × SGAction (hsyn δ A B C).toSG} (hp : p ∈ B0 δ A B C)
    {i : Tape} (hi : i = .d' ∨ i = .d'') : Act0.ImmVar p.2.2 i := by
  rcases hp with (((hp | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩)
  · rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact fun _ => ⟨rfl, rfl⟩
  all_goals
    refine fun _ => ⟨rfl, ?_⟩
    rcases hi with rfl | rfl <;> rfl

theorem B1_mentionsVar {p : SSt × SSt × PAct (OBJ Tape α 0) (Avail Tape α 0).2}
    (hp : p ∈ B1 δ A B) {i : Tape} (hi : i = .d' ∨ i = .d'') : ¬ p.2.2.MentionsVar i := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro h
    rcases actCopy_mentionsVar (hxy := a_ne_a') h with rfl | rfl <;> rcases hi with h' | h' <;>
      cases h'
  · intro h
    rcases actCopy_mentionsVar (hxy := b_ne_b') h with rfl | rfl <;> rcases hi with h' | h' <;>
      cases h'
  all_goals exact actC_not_mentionsVar δ

/-- the S-graph `G_syn` of degree `1` (CW23, Example 6.6) -/
noncomputable def gsyn : SGRAPH Tape α 0 SSt :=
  Graph.build (hsyn δ A B C) (INSTsyn δ A B) (by unfold INSTsyn; exact Set.toFinite _)
    (B0 δ A B C) (B1 δ A B) (B0_finite δ A B C) (by unfold B1; exact Set.toFinite _) (fun _ hp => B1_inst δ A B hp)
    (fun _ hx _ hi => Finset.mem_coe.2 ((mem_hsyn δ A B C).2 (by
      rcases val_of_mem_INST δ A B hx hi with rfl | rfl <;> decide)))
    (fun _ hp => B1_hwle δ A B C hp)
    (INST_disjoint δ A B)
    (fun x hx _ hp i hi _ => B0_immVar δ A B C hp (val_of_mem_INST δ A B hx hi))
    (fun x hx _ hp i hi h => absurd h (B1_mentionsVar δ A B hp (val_of_mem_INST δ A B hx hi)))

/-- `G_syn` is an S-graph of degree `1`: its instances have degree `0`, and there is one. -/
theorem gsyn_INST : (gsyn δ A B C).INST = INSTsyn δ A B := rfl

theorem gsyn_connected : (gsyn δ A B C).Connected := by
  have e1 : (gsyn δ A B C).FAdj .s .s₁ :=
    Graph.fAdj_build₀ (p := (SSt.s, SSt.s₁, e1Act δ A B C)) (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
  have e2 : (gsyn δ A B C).FAdj .s₁ .s₂ :=
    Graph.fAdj_build₁ (p := (SSt.s₁, SSt.s₂, actCopy A .a .a' a_ne_a')) (Or.inl rfl)
  have e3 : (gsyn δ A B C).FAdj .s₂ .s₃ :=
    Graph.fAdj_build₁ (p := (SSt.s₂, SSt.s₃, actCopy B .b .b' b_ne_b')) (Or.inr (Or.inl rfl))
  have e34 : (gsyn δ A B C).FAdj .s₃ .s₄ :=
    Graph.fAdj_build₁_rev (p := (SSt.s₄, SSt.s₃, cab δ 1)) (Or.inr (Or.inr (Or.inl rfl)))
  have e4 : (gsyn δ A B C).FAdj .s₃ .t₁ :=
    Graph.fAdj_build₀ (p := (SSt.s₃, SSt.t₁, grd δ A B C .a'))
      (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))
  have e12 : (gsyn δ A B C).FAdj .t₁ .t₂ :=
    Graph.fAdj_build₁_rev (p := (SSt.t₂, SSt.t₁, cab δ 1)) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have e13 : (gsyn δ A B C).FAdj .t₁ .t₃ :=
    Graph.fAdj_build₀ (p := (SSt.t₁, SSt.t₃, grd δ A B C .b'))
      (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))
  have e34' : (gsyn δ A B C).FAdj .t₃ .t₄ :=
    Graph.fAdj_build₁_rev (p := (SSt.t₄, SSt.t₃, cc δ 1))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have e35 : (gsyn δ A B C).FAdj .t₃ .s₅ :=
    Graph.fAdj_build₀ (p := (SSt.t₃, SSt.s₅, grd δ A B C .c))
      (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have e55 : (gsyn δ A B C).FAdj .s₅ .t₅ :=
    Graph.fAdj_build₁ (p := (SSt.s₅, SSt.t₅, cc δ 1))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have e5 : (gsyn δ A B C).FAdj .s₅ .t₆ :=
    Graph.fAdj_build₁ (p := (SSt.s₅, SSt.t₆, cab δ 0))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  have e6 : (gsyn δ A B C).FAdj .t₆ .f :=
    Graph.fAdj_build₀ (p := (SSt.t₆, SSt.f, grd δ A B C .d''))
      (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  have r3 := ((Relation.ReflTransGen.single e1).tail e2).tail e3
  have rt1 := r3.tail e4
  have rt3 := rt1.tail e13
  have r5 := rt3.tail e35
  refine Graph.connected_of _ .s fun t => ?_
  cases t
  · exact .refl
  · exact .single e1
  · exact (Relation.ReflTransGen.single e1).tail e2
  · exact r3
  · exact r3.tail e34
  · exact rt1
  · exact rt1.tail e12
  · exact rt3
  · exact rt3.tail e34'
  · exact r5
  · exact r5.tail e55
  · exact r5.tail e5
  · exact (r5.tail e5).tail e6

/-- the regions for condition (O): the states from which the internal tape `i` is trivial without
crossing a guard `[i = 1]` -/
def R : Tape → Set SSt
  | .a' => {.s, .f, .t₁, .t₂, .t₃, .t₄, .s₅, .t₅, .t₆}
  | .b' => {.s, .f, .t₃, .t₄, .s₅, .t₅, .t₆}
  | _ => {.s, .f}

theorem internal_cases {i : Tape}
    (hi : i ∈ (gsyn δ A B C).H.I ∧ i ∉ ({.a, .b, .c} : Finset Tape) ∧ i ∉ ({.d'} : Finset Tape)) :
    i = .a' ∨ i = .b' ∨ i = .d'' := by
  obtain ⟨h₀, h₁, h₂⟩ := hi
  rw [show (gsyn δ A B C).H.I = (hsyn δ A B C).I from rfl, mem_hsyn] at h₀
  cases i <;> simp_all

theorem gsyn_condO : (gsyn δ A B C).CondO
    (fun i => i ∈ (gsyn δ A B C).H.I ∧ i ∉ ({.a, .b, .c} : Finset Tape) ∧
      i ∉ ({.d'} : Finset Tape)) .s .f := by
  refine Graph.condO_build R (fun i hi => ?_) (fun i hi => ?_) ?_ ?_ ?_
  · rcases internal_cases δ A B C hi with rfl | rfl | rfl <;> simp [R]
  · rcases internal_cases δ A B C hi with rfl | rfl | rfl <;> simp [R]
  · intro i hi p hp hpR
    rcases internal_cases δ A B C hi with rfl | rfl | rfl <;>
      rcases hp with (((hp | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) <;>
      (try rcases hp with rfl | rfl | rfl | rfl | rfl) <;>
      simp_all [R, Act0.GuardOne, Act0.Mentions, SGAction.Mentions, mkAct, e1Act, grd, dec, g₁, hsyn, I7]
  · intro i hi p hp hpR
    rcases internal_cases δ A B C hi with rfl | rfl | rfl <;>
      rcases hp with (((hp | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) <;>
      (try rcases hp with rfl | rfl | rfl | rfl | rfl) <;>
      simp_all [R, Act0.GuardOne, Act0.Mentions, SGAction.Mentions, mkAct, grd, dec, hsyn, I7]
  · intro i hi p hp hpR
    rcases internal_cases δ A B C hi with rfl | rfl | rfl <;>
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [R, actC_mentions]

/-- The operation `syn(a, b, c)` of degree `1` (CW23, Example 6.6): external tapes `a, b, c`, value
tape `d'`, internal tapes `a', b', d''`. -/
noncomputable def syn : OP Tape α 0 where
  S := SSt
  G := gsyn δ A B C
  ext := {.a, .b, .c}
  val := {.d'}
  ext_sub i hi := (mem_hsyn δ A B C).2 (by revert hi; revert i; decide)
  val_sub i hi := (mem_hsyn δ A B C).2 (by revert hi; revert i; decide)
  disjoint := by decide
  s := .s
  f := .f
  connected := gsyn_connected δ A B C
  condO := gsyn_condO δ A B C
  inst_val x hx i hi := by
    rcases val_of_mem_INST δ A B hx hi with rfl | rfl
    · exact Or.inl (Finset.mem_singleton_self _)
    · exact Or.inr ⟨by decide, by decide⟩
  imm := {.a, .b}
  imm_sub := by decide

/-- The object `Obj₁[d']` of CW23, Example 6.6: the single operation `syn`. -/
noncomputable def obj1 : Obj (OBJ Tape α 0) (Avail Tape α 0).2 := Obj.single (syn δ A B C)

/-- `Obj₁` has the value tape `d'` and the instances `C_ab = Obj₀[d']`, `C_c = Obj₀[d'']`,
`copy_A`, `copy_B`, all of degree `0`. -/
theorem obj1_val_INST : (obj1 δ A B C).val = {.d'} ∧
    (obj1 δ A B C).INST = {instC δ .d', instC δ .d'', instCopy A, instCopy B} :=
  ⟨rfl, rfl⟩

/-- `Obj₁` is not a proper operation (it has a value tape). -/
theorem obj1_not_isProper : ¬ (obj1 δ A B C).IsProper := by
  rw [obj1, Obj.single_isProper_iff]
  change ({Tape.d'} : Finset Tape) ≠ ∅
  simp

/-- The alphabets of `syn` on the value tapes of the instances are those of `Obj₀`:
`A_syn(d') = A_syn(d'') = A_check0(a) = A_inc2(a) = {δ}` (CW23, Example 6.6). -/
theorem syn_alphabet (m : Fin 2) :
    (syn δ A B C).G.H.A .d' = ((obj0 δ).op m).G.H.A .a ∧
      (syn δ A B C).G.H.A .d'' = ((obj0 δ).op m).G.H.A .a := by
  rw [obj0_alphabet]
  exact ⟨rfl, rfl⟩

end Syn

/-! ### Example 8.8 -/

noncomputable section Exp

open Expand

variable (A B C : Set α) [Finite A] [Finite B] [Finite C]

/-- the edges of positive degree of `G_syn` are the base edges `B1` -/
theorem triple_mem (k : Fin (gsyn δ A B C).nPE) :
    ((gsyn δ A B C).peT k, (gsyn δ A B C).peH k, (gsyn δ A B C).peA k) ∈ B1 δ A B := by
  rcases (gsyn δ A B C).pe_mem k with ((⟨p, -, he⟩ | ⟨p, -, he⟩) | ⟨p, hp, he⟩)
  · exact absurd (congrArg Edge.lab he) Sum.inl_ne_inr
  · exact absurd (congrArg Edge.lab he) Sum.inl_ne_inr
  · have e : p = ((gsyn δ A B C).peT k, (gsyn δ A B C).peH k, (gsyn δ A B C).peA k) :=
      Prod.ext (congrArg Edge.tail he) (Prod.ext (congrArg Edge.head he)
        (Sum.inr.inj (congrArg Edge.lab he)))
    rw [← e]
    exact hp

/-- The expansion of an edge labelled by an operation of `Obj₀` adds no tapes:
`I^int_op = ∅` (CW23, Example 8.8). -/
theorem Iint_of_actC {k : Fin (gsyn δ A B C).nPE} {t : Tape} {m : Fin 2}
    (hk : (gsyn δ A B C).peA k = actC δ t m) : Iint ExpOps.id0 (gsyn δ A B C) k = ∅ := by
  ext j
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hj, -, hv⟩
  change j ∈ (Obj.op ((gsyn δ A B C).peA k).inst.obj ((gsyn δ A B C).peA k).op).G.H.I at hj
  change j ∉ (Obj.op ((gsyn δ A B C).peA k).inst.obj ((gsyn δ A B C).peA k).op).val at hv
  rw [hk] at hj hv
  exact hv hj

/-- The expansion of a copy edge adds one tape: `I^int_copy = {c}` (CW23, Example 8.8). -/
theorem Iint_of_actCopy {k : Fin (gsyn δ A B C).nPE} {A' : Set α} [Finite A'] {x y : Tape}
    {h : x ≠ y} (hk : (gsyn δ A B C).peA k = actCopy A' x y h) :
    Iint ExpOps.id0 (gsyn δ A B C) k = {Tape.c} := by
  ext j
  change (j ∈ (Obj.op ((gsyn δ A B C).peA k).inst.obj ((gsyn δ A B C).peA k).op).G.H.I ∧
    j ∉ (Obj.op ((gsyn δ A B C).peA k).inst.obj ((gsyn δ A B C).peA k).op).ext ∧
    j ∉ (Obj.op ((gsyn δ A B C).peA k).inst.obj ((gsyn δ A B C).peA k).op).val) ↔ j = Tape.c
  rw [hk]
  constructor
  · rintro ⟨hj, hne, -⟩
    obtain ⟨i, rfl⟩ := (mem_hwOf_I (Copy.op A') φc).1 hj
    have hne' : ¬ (φc i = Tape.a ∨ φc i = Tape.b) := fun h => hne ((mem_copyOp_ext A').2 h)
    cases i
    · exact absurd (Or.inl rfl) hne'
    · exact absurd (Or.inr rfl) hne'
    · rfl
  · rintro rfl
    refine ⟨(mem_hwOf_I (Copy.op A') φc).2 ⟨Copy.Idx.c, rfl⟩, fun h => ?_, fun h => ?_⟩
    · rcases (mem_copyOp_ext A').1 h with h | h <;> exact absurd h (by decide)
    · have h' : Tape.c ∈ (copyOp A').val := h
      rw [copyOp_val] at h'
      exact absurd h' (Finset.notMem_empty _)

/-- The expansion of an edge labelled by an operation of `Obj₀` adds no states:
`S_op = SF_op` (CW23, Example 8.8). -/
theorem card_expSt_actC {k : Fin (gsyn δ A B C).nPE} {t : Tape} {m : Fin 2}
    (hk : (gsyn δ A B C).peA k = actC δ t m) :
    Nat.card {q : (xop ExpOps.id0 (gsyn δ A B C) k).S //
      q ≠ (xop ExpOps.id0 (gsyn δ A B C) k).s ∧ q ≠ (xop ExpOps.id0 (gsyn δ A B C) k).f} = 0 := by
  change Nat.card {q : (Obj.op ((gsyn δ A B C).peA k).inst.obj ((gsyn δ A B C).peA k).op).S //
    q ≠ (Obj.op ((gsyn δ A B C).peA k).inst.obj ((gsyn δ A B C).peA k).op).s ∧
      q ≠ (Obj.op ((gsyn δ A B C).peA k).inst.obj ((gsyn δ A B C).peA k).op).f} = 0
  rw [hk]
  change Nat.card {q : St0 // q ≠ .s ∧ q ≠ .f} = 0
  rw [Nat.card_eq_fintype_card]
  decide

/-- The expansion of a copy edge adds two states: `|S_copy − SF_copy| = 2` (CW23, Example 8.8). -/
theorem card_expSt_actCopy {k : Fin (gsyn δ A B C).nPE} {A' : Set α} [Finite A'] {x y : Tape}
    {h : x ≠ y} (hk : (gsyn δ A B C).peA k = actCopy A' x y h) :
    Nat.card {q : (xop ExpOps.id0 (gsyn δ A B C) k).S //
      q ≠ (xop ExpOps.id0 (gsyn δ A B C) k).s ∧ q ≠ (xop ExpOps.id0 (gsyn δ A B C) k).f} = 2 := by
  change Nat.card {q : (Obj.op ((gsyn δ A B C).peA k).inst.obj ((gsyn δ A B C).peA k).op).S //
    q ≠ (Obj.op ((gsyn δ A B C).peA k).inst.obj ((gsyn δ A B C).peA k).op).s ∧
      q ≠ (Obj.op ((gsyn δ A B C).peA k).inst.obj ((gsyn δ A B C).peA k).op).f} = 2
  rw [hk]
  change Nat.card {q : Copy.St // q ≠ .s ∧ q ≠ .f} = 2
  rw [Nat.card_eq_fintype_card]
  decide

/-- the edges of positive degree with internal tapes are the two copy edges -/
theorem copy_triple (k : Fin (gsyn δ A B C).nPE)
    (hne : (Iint ExpOps.id0 (gsyn δ A B C) k).Nonempty) :
    ((gsyn δ A B C).peT k, (gsyn δ A B C).peH k, (gsyn δ A B C).peA k) =
        (.s₁, .s₂, actCopy A .a .a' a_ne_a') ∨
      ((gsyn δ A B C).peT k, (gsyn δ A B C).peH k, (gsyn δ A B C).peA k) =
        (.s₂, .s₃, actCopy B .b .b' b_ne_b') := by
  rcases triple_mem δ A B C k with h | h | h | h | h | h | h | h
  · exact .inl h
  · exact .inr h
  all_goals
    rw [Iint_of_actC δ A B C (congrArg (fun p => p.2.2) h)] at hne
    exact absurd hne Set.not_nonempty_empty

/-- the internal tape renaming map of the `k`-th edge of positive degree: `c ↦ c_a` for
`copy_A(a, a')`, `c ↦ c_b` for `copy_B(b, b')` -/
def μE (k : Fin (gsyn δ A B C).nPE) (_ : Tape) : Tape :=
  if ((gsyn δ A B C).peA k).ν .a = .a then .ca else .cb

theorem μE_of_copy {k : Fin (gsyn δ A B C).nPE} (hne : (Iint ExpOps.id0 (gsyn δ A B C) k).Nonempty)
    (j : Tape) :
    (((gsyn δ A B C).peT k, (gsyn δ A B C).peH k, (gsyn δ A B C).peA k) =
        (.s₁, .s₂, actCopy A .a .a' a_ne_a') ∧ μE δ A B C k j = .ca) ∨
      (((gsyn δ A B C).peT k, (gsyn δ A B C).peH k, (gsyn δ A B C).peA k) =
        (.s₂, .s₃, actCopy B .b .b' b_ne_b') ∧ μE δ A B C k j = .cb) := by
  rcases copy_triple δ A B C k hne with h | h
  · refine .inl ⟨h, ?_⟩
    have hA : (gsyn δ A B C).peA k = actCopy A .a .a' a_ne_a' := congrArg (fun p => p.2.2) h
    simp only [μE, hA]
    rfl
  · refine .inr ⟨h, ?_⟩
    have hB : (gsyn δ A B C).peA k = actCopy B .b .b' b_ne_b' := congrArg (fun p => p.2.2) h
    simp only [μE, hB]
    rfl

theorem μE_A {k : Fin (gsyn δ A B C).nPE}
    (hk : (gsyn δ A B C).peA k = actCopy A .a .a' a_ne_a') (j : Tape) : μE δ A B C k j = .ca := by
  unfold μE
  rw [hk]
  split_ifs with h
  · rfl
  · exact absurd rfl h

theorem μE_B {k : Fin (gsyn δ A B C).nPE}
    (hk : (gsyn δ A B C).peA k = actCopy B .b .b' b_ne_b') (j : Tape) : μE δ A B C k j = .cb := by
  unfold μE
  rw [hk]
  split_ifs with h
  · cases h
  · rfl

theorem eq_of_triple {k k' : Fin (gsyn δ A B C).nPE}
    (h : ((gsyn δ A B C).peT k, (gsyn δ A B C).peH k, (gsyn δ A B C).peA k) =
      ((gsyn δ A B C).peT k', (gsyn δ A B C).peH k', (gsyn δ A B C).peA k')) : k = k' :=
  (gsyn δ A B C).pe.injective (Subtype.ext h)

/-- `EXP(G_syn)` has four new states, two for each copy edge (CW23, Example 8.8) -/
theorem card_newSt : Nat.card (Σ k : Fin (gsyn δ A B C).nPE,
    {q : (xop ExpOps.id0 (gsyn δ A B C) k).S //
      q ≠ (xop ExpOps.id0 (gsyn δ A B C) k).s ∧ q ≠ (xop ExpOps.id0 (gsyn δ A B C) k).f}) = 4 := by
  obtain ⟨kA, hA1, hA2, hA⟩ := (gsyn δ A B C).exists_pe (t := .s₁) (h := .s₂)
    (a := actCopy A .a .a' a_ne_a') (Or.inr ⟨_, Or.inl rfl, rfl⟩)
  obtain ⟨kB, hB1, hB2, hB⟩ := (gsyn δ A B C).exists_pe (t := .s₂) (h := .s₃)
    (a := actCopy B .b .b' b_ne_b') (Or.inr ⟨_, Or.inr (Or.inl rfl), rfl⟩)
  have hne : kA ≠ kB := fun h => by rw [h, hB1] at hA1; cases hA1
  have : ∀ k, Finite (xop ExpOps.id0 (gsyn δ A B C) k).S :=
    fun k => (xop ExpOps.id0 (gsyn δ A B C) k).G.finite_S
  rw [Nat.card_sigma, Finset.sum_eq_add kA kB hne (fun c _ hc => ?_)
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
  · exact congrArg₂ (· + ·) (card_expSt_actCopy δ A B C hA) (card_expSt_actCopy δ A B C hB)
  rcases triple_mem δ A B C c with h | h | h | h | h | h | h | h
  · exact absurd (eq_of_triple δ A B C (h.trans (by rw [hA1, hA2, hA]))) hc.1
  · exact absurd (eq_of_triple δ A B C (h.trans (by rw [hB1, hB2, hB]))) hc.2
  all_goals
    exact card_expSt_actC δ A B C
      (congrArg (fun p : SSt × SSt × PAct (OBJ Tape α 0) (Avail Tape α 0).2 => p.2.2) h)

/-- **The internal tape renaming maps of Example 8.8**: `c ↦ c_a` on `copy_A(a, a')`, `c ↦ c_b` on
`copy_B(b, b')`. -/
def Rint : IntRen ExpOps.id0 (gsyn δ A B C) where
  μ := μE δ A B C
  injOn k j hj j' hj' _ := by
    rcases (Set.eq_empty_or_nonempty (Iint ExpOps.id0 (gsyn δ A B C) k)) with he | hne
    · rw [he] at hj; exact hj.elim
    · rcases copy_triple δ A B C k hne with h | h
      · have hA : (gsyn δ A B C).peA k = actCopy A .a .a' a_ne_a' := congrArg (fun p => p.2.2) h
        rw [Iint_of_actCopy δ A B C hA] at hj hj'
        exact (Set.mem_singleton_iff.1 hj).trans (Set.mem_singleton_iff.1 hj').symm
      · have hB : (gsyn δ A B C).peA k = actCopy B .b .b' b_ne_b' := congrArg (fun p => p.2.2) h
        rw [Iint_of_actCopy δ A B C hB] at hj hj'
        exact (Set.mem_singleton_iff.1 hj).trans (Set.mem_singleton_iff.1 hj').symm
  not_mem k j hj := by
    show μE δ A B C k j ∉ (hsyn δ A B C).I
    rw [mem_hsyn]
    rcases μE_of_copy δ A B C ⟨j, hj⟩ j with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> decide
  disj k k' j hj j' hj' h := by
    rcases μE_of_copy δ A B C ⟨j, hj⟩ j with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
      rcases μE_of_copy δ A B C ⟨j', hj'⟩ j' with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
      rw [e1, e2] at h
    · exact eq_of_triple δ A B C (h1.trans h2.symm)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact eq_of_triple δ A B C (h1.trans h2.symm)

/-- `I_{G^exp} = {a, b, c, a', b', d', d'', c_a, c_b}`: the expansion adds the invisible tapes
`c_a`, `c_b` (CW23, Example 8.8). -/
theorem hw_I : (hw (Rint δ A B C)).I = Finset.univ := by
  refine Finset.eq_univ_of_forall fun i => ?_
  rw [mem_hw_I]
  by_cases hi : i ∈ (gsyn δ A B C).H.I
  · exact .inl hi
  refine .inr ?_
  have hi' : i = .ca ∨ i = .cb := by
    have := (mem_hsyn δ A B C (i := i)).not.1 hi
    rw [not_and_or, not_not, not_not] at this
    exact this
  rcases hi' with rfl | rfl
  · obtain ⟨k, -, -, hk⟩ := (gsyn δ A B C).exists_pe (t := .s₁) (h := .s₂)
      (a := actCopy A .a .a' a_ne_a') (Or.inr ⟨_, Or.inl rfl, rfl⟩)
    exact ⟨k, .c, by rw [Iint_of_actCopy δ A B C hk]; rfl, μE_A δ A B C hk .c⟩
  · obtain ⟨k, -, -, hk⟩ := (gsyn δ A B C).exists_pe (t := .s₂) (h := .s₃)
      (a := actCopy B .b .b' b_ne_b') (Or.inr ⟨_, Or.inr (Or.inl rfl), rfl⟩)
    exact ⟨k, .c, by rw [Iint_of_actCopy δ A B C hk]; rfl, μE_B δ A B C hk .c⟩

/-- `G^exp = EXP(G_syn)` (CW23, Example 8.8, Figure 8) -/
abbrev Gexp : Graph0 Tape α (St ExpOps.id0 (gsyn δ A B C)) := graph (Rint δ A B C)

theorem hsf : ∀ k, (xop ExpOps.id0 (gsyn δ A B C) k).s ≠ (xop ExpOps.id0 (gsyn δ A B C) k).f ∨
    (gsyn δ A B C).peT k = (gsyn δ A B C).peH k := by
  intro k
  refine .inl ?_
  show (Obj.op ((gsyn δ A B C).peA k).inst.obj ((gsyn δ A B C).peA k).op).s ≠
    (Obj.op ((gsyn δ A B C).peA k).inst.obj ((gsyn δ A B C).peA k).op).f
  rcases triple_mem δ A B C k with h | h | h | h | h | h | h | h <;>
    have hk := congrArg (fun p : SSt × SSt × PAct (OBJ Tape α 0) (Avail Tape α 0).2 => p.2.2) h <;>
    simp only at hk <;> rw [hk] <;> intro h' <;> cases h'

/-- `EXP(Obj₁) = Obj₁[d']^exp`, with the single operation `EXP(syn)` (CW23, Example 8.8) -/
def expObj1 : Obj0 Tape α := expObj (obj1 δ A B C) (fun _ => Rint δ A B C) (fun _ => hsf δ A B C)

/-- The tapes of `EXP(syn)`: the external and value tapes of `syn`, and internal tapes
`a', b', d''` and the new tapes `c_a`, `c_b` (CW23, Example 8.8). -/
theorem exp_internal (m : Fin (expObj1 δ A B C).k) :
    ((expObj1 δ A B C).op m).ext = {.a, .b, .c} ∧ ((expObj1 δ A B C).op m).val = {.d'} ∧
      ((expObj1 δ A B C).op m).G.H.I = Finset.univ :=
  ⟨rfl, rfl, hw_I δ A B C⟩

end Exp

end Ex88

end SStar

end SMachineEmulation
