/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.SStarComp
import SMachineEmulation.SGraph.Copy

/-!
# Example 6.6: the objects `Obj₀[a]` and `Obj₁[d']` (CW23, Section 6)

The universal index set is the type `Tape` of the seven tapes `a, b, c, a', b', d', d''` of the
example; the letters are a type `α` with a letter `δ` and finite sets `A`, `B`, `C`.

* `Obj₀[a]` (`obj0 δ`) is an object of degree `0` with the value tape `a` (alphabet `{δ}`) and two
  operations `check0()` (one edge `s → f` with `[a = 1]`) and `inc2()` (one edge `s → f` with
  `[a → δ² a]`). `VAL_Obj₀ = {δ^{2k} | k ∈ ℤ}` (`VAL_obj0`), computed with the Section 5 semantics
  (`Obj.toSObject`), and the same for the values of Section 7 (`VAL_obj0_sem`).
* `Obj₁[d']` (`obj1`) is the object of degree `1` consisting of the single operation
  `syn(a, b, c)` (`syn`), with external tapes `a, b, c`, value tape `d'`, internal tapes
  `a', b', d''`, and four instances: `C_ab = Obj₀[d']`, `C_c = Obj₀[d'']`, and the proper operations
  `copy_A`, `copy_B` of Example 5.4 (`copyObj`).

Figure 6 cannot be read from the text extraction of the paper. It was reconstructed from the
drawing commands of the PDF page (state circles, edge paths, arrow heads and label positions); the
result agrees with the discussion of conditions (5), (6) and (O) in the text. States `s, s₁, …, s₅,
f` are named in the figure; the six unnamed states are `t₁, …, t₆` here. Edges of `G_syn`
(degree `0` edges come with their inverses):

* `e₁ : s → s₁` with `[a' = 1], [b' = 1], [d' = 1], [d'' = 1]`;
* `e₂ : s₁ → s₂` with `copy_A(a, a')`, `e₃ : s₂ → s₃` with `copy_B(b, b')`;
* `s₃ → s₄` with `[a' → a' x⁻¹]` for `x ∈ A`, and `s₄ → s₃` with `C_ab.inc2()`;
* `e₄ : s₃ → t₁` with `[a' = 1]`;
* `t₁ → t₂` with `[b' → b' x⁻¹]` for `x ∈ B`, and `t₂ → t₁` with `C_ab.inc2()`;
* `t₁ → t₃` with `[b' = 1]`;
* `t₃ → t₄` with `[c → c x⁻¹]` for `x ∈ C`, and `t₄ → t₃` with `C_c.inc2()`;
* `t₃ → s₅` with `[c = 1]`;
* `s₅ → t₅` with `C_c.inc2()`, and `t₅ → s₅` with `C_ab.inc2()`;
* `e₅ : s₅ → t₆` with `C_ab.check0()`, `e₆ : t₆ → f` with `[d'' = 1]`.

The alphabets are those stated in the example: `A_syn(a) = A_syn(a') = A`, `A_syn(b) = A_syn(b') = B`,
`A_syn(c) = C`, `A_syn(d') = A_syn(d'') = {δ}`. The immutable external tapes of `syn` are taken to be
`a` and `b`, as stated at the end of the example (Definition 6.4 allows any subset of `I^ext` here).
The informal description of the IO-relation of `syn` at the end of the example uses the computations
of Section 7 and is not formalized here.
-/

namespace SMachineEmulation

namespace SStar

namespace Ex66

open FreeGroup

universe u

/-- the tapes of Example 6.6 -/
inductive Tape
  | a | b | c | a' | b' | d' | d''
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

/-! #### `VAL_Obj₀` -/

/-- the words of `op0` whose coordinate at `a` is an even power of `δ` -/
def Q (w : {i // i ∈ (hw0 δ).I} → FreeGroup α) : Prop := ∃ k : ℤ, ∀ i, w i = of δ ^ (2 * k)

theorem Q_guard {w : {i // i ∈ (hw0 δ).I} → FreeGroup α} (h : Q δ w) :
    Q δ ((guardAct δ).trans w) ∧ Q δ ((guardAct δ).inv.trans w) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨⟨k, fun i => ?_⟩, ⟨k, fun i => ?_⟩⟩ <;>
    simp [SGAction.trans, guardAct, mkAct, hk]

theorem Q_inc {w : {i // i ∈ (hw0 δ).I} → FreeGroup α} (h : Q δ w) :
    Q δ ((incAct δ).trans w) ∧ Q δ ((incAct δ).inv.trans w) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨⟨k + 1, fun i => ?_⟩, ⟨k - 1, fun i => ?_⟩⟩
  · simp only [SGAction.trans, incAct, mkAct, hk, Pi.one_apply, mul_one]
    group
  · simp only [SGAction.trans, SGAction.inv_tl, SGAction.inv_tr, incAct, mkAct, hk,
      Pi.one_apply, inv_one, mul_one]
    group

/-- the edges of `op0 act` carry `act` or `act⁻¹` -/
theorem act_of_mem (act : SGAction (hw0 δ).toSG)
    {e : SGEdge (op0 δ act).toOperation.H (op0 δ act).toOperation.S}
    (he : e ∈ (op0 δ act).toOperation.G.E) : e.act = act ∨ e.act = act.inv := by
  have he' := (Op.mem_toOperation_E _).1 he
  rcases he' with ((⟨p, hp, hpe⟩ | ⟨p, hp, hpe⟩) | ⟨p, hp, -⟩)
  · rw [Set.mem_singleton_iff] at hp
    subst hp
    injection hpe with _ _ h3
    exact Or.inl (Sum.inl.inj h3).symm
  · rw [Set.mem_singleton_iff] at hp
    subst hp
    injection hpe with _ _ h3
    exact Or.inr (Sum.inl.inj h3).symm
  · exact hp.elim

/-- a property of words preserved by every edge is preserved by `REACH` -/
theorem reach_preserves {I : Type u} {β : Type u} {H : SGHardware β I} {S : Type}
    {G : SGraph H S} (P : (I → FreeGroup β) → Prop)
    (hP : ∀ e ∈ G.E, ∀ w, P w → P (e.act.trans w)) {c c' : SGEdge.Conf H S}
    (h : (c, c') ∈ G.reach) (hc : P c.1.1) : P c'.1.1 := by
  have h' := (G.mem_reach_iff_fstep).1 h
  suffices ∀ q, Relation.ReflTransGen G.FStep (c.1.1, c.2) q → P q.1 from this _ h'
  intro q hq
  induction hq with
  | refl => exact hc
  | tail _ hs ih =>
    obtain ⟨e, he, -, -, rfl⟩ := hs
    exact hP e he _ ih

theorem reach_Q (m : Fin (obj0 δ).toSObject.k)
    {c₁ c₂ : ((obj0 δ).toSObject.op m).Conf} (h : (c₁, c₂) ∈ ((obj0 δ).toSObject.op m).G.reach)
    (hc : Q δ c₁.1.1) : Q δ c₂.1.1 := by
  refine reach_preserves (Q δ) (fun e he w hw => ?_) h hc
  have hm : ∀ w, Q δ w → Q δ ((acts δ m).trans w) ∧ Q δ ((acts δ m).inv.trans w) := by
    rcases m with ⟨_ | _ | _, hm⟩
    · exact fun w => Q_guard δ
    · exact fun w => Q_inc δ
    · exact absurd hm (by simp [Obj.toSObject, obj0])
  rcases act_of_mem δ (acts δ m) he with h' | h'
  · rw [h']; exact (hm w hw).1
  · rw [h']; exact (hm w hw).2

theorem Q_iff_restr (m : Fin (obj0 δ).toSObject.k) (w : ((obj0 δ).toSObject.op m).I → FreeGroup α) :
    Q δ w ↔ ∃ k : ℤ, ∀ x, (obj0 δ).toSObject.restr m w x = of δ ^ (2 * k) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, fun x => hk _⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, fun i => hk ⟨i.1, i.2⟩⟩

theorem valEdge_succ (k : ℤ) :
    (obj0 δ).toSObject.ValEdge (fun _ => of δ ^ (2 * k)) (fun _ => of δ ^ (2 * (k + 1))) := by
  refine ⟨⟨1, (one_lt_two : 1 < 2)⟩, (⟨fun _ => of δ ^ (2 * k), fun i => zpow_mem_hw0 δ i.2 _⟩, St0.s),
    (⟨fun _ => of δ ^ (2 * (k + 1)), fun i => zpow_mem_hw0 δ i.2 _⟩, St0.f),
    ⟨Or.inl rfl, Or.inr rfl, fun i hi => absurd i.2 ((Op.toOperation_kind_eq_int _).1 hi).2,
      fun i hi => absurd i.2 ((Op.toOperation_kind_eq_int _).1 hi).2, ?_⟩, rfl, rfl⟩
  refine SGraph.mem_reach_of_edge _ (e := ⟨St0.s, St0.f, incAct δ⟩)
    (Or.inl (Or.inl ⟨(St0.s, St0.f, incAct δ), rfl, rfl⟩)) rfl (fun _ _ h => by cases h)
    (fun i => ?_) rfl
  simp only [incAct, mkAct, Pi.one_apply, mul_one]
  group

theorem mem_VAL_obj0 (k : ℤ) : (fun _ => of δ ^ (2 * k)) ∈ (obj0 δ).toSObject.VAL := by
  induction k using Int.induction_on with
  | zero =>
    simp only [mul_zero, zpow_zero]
    exact SObject.one_mem_VAL _
  | succ n ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (valEdge_succ δ n))
  | pred n ih =>
    have h := valEdge_succ δ (-n - 1)
    rw [show -(n : ℤ) - 1 + 1 = -n by ring] at h
    exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h))

/-- `VAL_Obj₀ = {δ^{2k} | k ∈ ℤ}` (CW23, Example 6.6), for the object `Obj₀[a]` with the
semantics of Section 5. -/
theorem VAL_obj0 :
    (obj0 δ).toSObject.VAL = {v | ∃ k : ℤ, ∀ x, v x = of δ ^ (2 * k)} := by
  ext v
  constructor
  · intro hv
    have key : ∀ v₁ v₂, Relation.EqvGen (obj0 δ).toSObject.ValEdge v₁ v₂ →
        ((∃ k : ℤ, ∀ x, v₁ x = of δ ^ (2 * k)) ↔ ∃ k : ℤ, ∀ x, v₂ x = of δ ^ (2 * k)) := by
      intro v₁ v₂ h
      induction h with
      | rel x y hxy =>
        obtain ⟨m, c₁, c₂, hio, rfl, rfl⟩ := hxy
        have hr := hio.2.2.2.2
        rw [← Q_iff_restr, ← Q_iff_restr]
        exact ⟨reach_Q δ m hr, reach_Q δ m (SGraph.reach_symm _ hr)⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (key 1 v hv).1 ⟨0, fun _ => by simp⟩
  · rintro ⟨k, hk⟩
    rw [show v = fun _ => of δ ^ (2 * k) from funext hk]
    exact mem_VAL_obj0 δ k

/-! ### The copy operations as objects of degree `0` -/

/-- `VAL_Obj₀ = {δ^{2k} | k ∈ ℤ}` also for the values of Section 7 (by `Obj.VAL_zero`). -/
theorem VAL_obj0_sem :
    (obj0 δ).VAL (σ0 Tape α) = {v | ∃ k : ℤ, ∀ x, v x = of δ ^ (2 * k)} := by
  rw [Obj.VAL_zero, VAL_obj0]
  rfl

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

/-- the hardware `H_syn`: all seven tapes -/
def hsyn : HW Tape α where
  I := Finset.univ
  A := hsA δ A B C
  A_eq i hi := absurd (Finset.mem_univ i) hi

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
  refine ⟨Finset.mem_univ _, ?_⟩
  change ((obj0 δ).op m).G.H.A Tape.a ⊆ (hsyn δ A B C).A (μt t Tape.a)
  rw [obj0_alphabet]
  simp [μt, ht]

theorem hwle_actCopy {A' : Set α} [Finite A'] {x y : Tape} {hxy : x ≠ y}
    (hx : (hsyn δ A B C).A x = (Set.toFinite A').toFinset)
    (hy : (hsyn δ A B C).A y = (Set.toFinite A').toFinset) :
    (actCopy A' x y hxy).HWLE (hsyn δ A B C) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · change z ∈ (copyOp A').val at hz
    rw [copyOp_val] at hz
    exact absurd hz (Finset.notMem_empty z)
  · have hz' : z ∈ (copyOp A').ext := hz
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [mem_copyOp_ext] at hz'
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
  · exact hwle_actCopy δ A B C (hxy := a_ne_a') rfl rfl
  · exact hwle_actCopy δ A B C (hxy := b_ne_b') rfl rfl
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
    (fun _ _ _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun _ hp => B1_hwle δ A B C hp)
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
  obtain ⟨-, h₁, h₂⟩ := hi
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
      simp_all [R, Act0.GuardOne, Act0.Mentions, SGAction.Mentions, mkAct, e1Act, grd, dec, g₁, hsyn]
  · intro i hi p hp hpR
    rcases internal_cases δ A B C hi with rfl | rfl | rfl <;>
      rcases hp with (((hp | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) <;>
      (try rcases hp with rfl | rfl | rfl | rfl | rfl) <;>
      simp_all [R, Act0.GuardOne, Act0.Mentions, SGAction.Mentions, mkAct, grd, dec, hsyn]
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
  ext_sub _ _ := Finset.mem_univ _
  val_sub _ _ := Finset.mem_univ _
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

end Ex66

end SStar

end SMachineEmulation
