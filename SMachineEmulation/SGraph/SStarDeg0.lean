/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.SStar
import Mathlib.Data.Set.Finite.Range

/-!
# Degree 0: S*-graph structures of degree 0 and the operations of Section 5

In CW23, Section 6, the S-graphs, operations and objects of degree `0` are those of Section 5
(Definitions 5.1 and 5.2). In `SGraph/SStar.lean` they are the structures over the empty type of
available objects (`Op0`, `Obj0`); in `SGraph/Operation.lean` they are `Operation` and `SObject`,
with an arbitrary index type. This file gives the two conversions:

* `Op.toOperation`, `Obj.toSObject`: from degree `0` to Section 5 (the semantics: computations,
  `IO`, `VAL` of Section 5 apply);
* `ofOperation`: a Section 5 operation whose tapes are embedded into `ι` as an operation of degree
  `0` (used to reuse `copy_A` of Example 5.4).

Also `mkAct`, actions of degree `0` over a hardware of `H*` given by functions on `ι`.
-/

namespace SMachineEmulation

namespace SStar

open FreeGroup

universe u w

variable {ι α : Type u}

/-- S-graphs of degree `0` -/
abbrev Graph0 (ι α : Type u) (S : Type) :=
  Graph PEmpty.{u + 2} (PEmpty.elim : PEmpty.{u + 2} → Iface ι α) S

/-- operations of degree `0` -/
abbrev Op0 (ι α : Type u) := Op PEmpty.{u + 2} (PEmpty.elim : PEmpty.{u + 2} → Iface ι α)

/-- objects of degree `0` -/
abbrev Obj0 (ι α : Type u) := Obj PEmpty.{u + 2} (PEmpty.elim : PEmpty.{u + 2} → Iface ι α)

/-- the action of a label of degree `0` -/
def lab0 {H : HW ι α} : Label PEmpty.{u + 2} (PEmpty.elim : PEmpty.{u + 2} → Iface ι α) H →
    SGAction H.toSG
  | .inl a => a
  | .inr a => a.inst.obj.elim

theorem Edge.eta0 {H : HW ι α} {S : Type}
    (e : Edge PEmpty.{u + 2} (PEmpty.elim : PEmpty.{u + 2} → Iface ι α) H S) :
    (⟨e.tail, e.head, .inl (lab0 e.lab)⟩ : Edge _ _ H S) = e := by
  obtain ⟨t, h, a | a⟩ := e
  · rfl
  · exact a.inst.obj.elim

/-- In degree `0` every item of a flattened path is an edge (no formal inverses). -/
theorem Graph.fvalid_zero {S : Type} (G : Graph0 ι α S) {x : FEdge _ _ G.H S} (h : G.FValid x) :
    x.rev = false := by
  obtain ⟨-, hr⟩ := h
  cases hx : x.rev
  · rfl
  · obtain ⟨a, -⟩ := hr hx; exact a.inst.obj.elim

/-! ### Actions of degree `0` given by functions on `ι` -/

/-- the action of degree `0` over `H` with transformation `tl`, `tr` and guard `g` (only the
values on `H.I` matter) -/
def mkAct (H : HW ι α) (tl tr : ι → FreeGroup α) (g : ι → Option (FreeGroup α))
    (htl : ∀ i ∈ H.I, tl i ∈ wordsOver (H.A i : Set α))
    (htr : ∀ i ∈ H.I, tr i ∈ wordsOver (H.A i : Set α))
    (hg : ∀ i ∈ H.I, ∀ u, g i = some u → u ∈ wordsOver (H.A i : Set α)) : SGAction H.toSG where
  tl i := tl i
  tr i := tr i
  g i := g i
  tl_mem i := htl i i.2
  tr_mem i := htr i i.2
  g_mem i := hg i i.2

section mkAct

variable {H : HW ι α} {tl tr : ι → FreeGroup α} {g : ι → Option (FreeGroup α)} {htl htr hg}
  {i : ι}

theorem mentions_mkAct : Act0.Mentions (mkAct H tl tr g htl htr hg) i ↔
    i ∈ H.I ∧ (tl i ≠ 1 ∨ tr i ≠ 1 ∨ g i ≠ none) :=
  ⟨fun ⟨h, hm⟩ => ⟨h, hm⟩, fun ⟨h, hm⟩ => ⟨h, hm⟩⟩

theorem guardOne_mkAct : Act0.GuardOne (mkAct H tl tr g htl htr hg) i ↔ i ∈ H.I ∧ g i = some 1 :=
  ⟨fun ⟨h, hm⟩ => ⟨h, hm⟩, fun ⟨h, hm⟩ => ⟨h, hm⟩⟩

theorem guardOne_inv_mkAct : Act0.GuardOne (mkAct H tl tr g htl htr hg).inv i ↔
    i ∈ H.I ∧ (g i).map (fun u => tl i * u * tr i) = some 1 :=
  ⟨fun ⟨h, hm⟩ => ⟨h, hm⟩, fun ⟨h, hm⟩ => ⟨h, hm⟩⟩

theorem immVar_mkAct : Act0.ImmVar (mkAct H tl tr g htl htr hg) i ↔
    (i ∈ H.I → tl i = 1 ∧ tr i = 1) :=
  ⟨fun h hi => h hi, fun h hi => h hi⟩

end mkAct

/-! ### From degree `0` to Section 5 -/

namespace Op

variable (X : Op0 ι α)

/-- the S-graph of Section 3 underlying an S-graph of degree `0` -/
def sgraph0 : SGraph X.G.H.toSG X.S where
  finite_S := X.G.finite_S
  E := (fun e : SGEdge X.G.H.toSG X.S =>
    (⟨e.tail, e.head, .inl e.act⟩ : Edge PEmpty.{u + 2} PEmpty.elim X.G.H X.S)) ⁻¹' X.G.E
  finite_E := X.G.finite_E.preimage fun e₁ _ e₂ _ h => by
    obtain ⟨t₁, h₁, a₁⟩ := e₁
    obtain ⟨t₂, h₂, a₂⟩ := e₂
    simp only [Edge.mk.injEq, Sum.inl.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  inv_mem e he := X.G.inv_mem _ he e.act rfl

open Classical in
/-- the tape kinds of an operation of degree `0` -/
noncomputable def kind0 (i : {i // i ∈ X.G.H.I}) : TapeKind :=
  if i.1 ∈ X.ext then .ext else if i.1 ∈ X.val then .val else .int

theorem kind0_eq_int {i : {i // i ∈ X.G.H.I}} : X.kind0 i = .int ↔ i.1 ∉ X.ext ∧ i.1 ∉ X.val := by
  unfold kind0
  split_ifs <;> simp_all

theorem kind0_eq_val {i : {i // i ∈ X.G.H.I}} : X.kind0 i = .val ↔ i.1 ∈ X.val := by
  unfold kind0
  split_ifs with h₁ h₂
  · simp only [false_iff]
    exact Finset.disjoint_left.1 X.disjoint h₁
  · simpa using h₂
  · simpa using h₂

theorem connected0 : X.sgraph0.Connected := by
  intro s₁ s₂
  obtain ⟨N, es, st, h0, hN, hes⟩ := X.connected s₁ s₂
  refine ⟨N, fun j => ⟨(es j).e.tail, (es j).e.head, lab0 (es j).e.lab⟩, st, h0, hN, fun j => ?_⟩
  obtain ⟨hv, ht, hh⟩ := hes j
  have hr := Graph.fvalid_zero X.G hv
  refine ⟨?_, ?_, ?_⟩
  · show (⟨_, _, _⟩ : Edge _ _ _ _) ∈ X.G.E
    rw [Edge.eta0]
    exact hv.1
  · simpa [FEdge.tail, hr] using ht
  · simpa [FEdge.head, hr] using hh

theorem condO0 : X.sgraph0.CondO (fun i => X.kind0 i = .int) X.s X.f := by
  intro N es s₁ s₂ h₁ h₂ hp i hi hm
  obtain ⟨st, h0, hN, hes⟩ := hp
  obtain ⟨l₁, l₂, hle, ⟨a, ha, hg⟩, ⟨b, hb, hg'⟩, hout⟩ := X.condO
    (fun j => (⟨⟨(es j).tail, (es j).head, .inl (es j).act⟩, false⟩ : FEdge _ _ X.G.H X.S)) h₁ h₂
    ⟨st, h0, hN, fun j => ⟨⟨(hes j).1, nofun⟩, (hes j).2.1, (hes j).2.2⟩⟩ i.1
    ⟨i.2, (X.kind0_eq_int).1 hi⟩ (by
      obtain ⟨j, hj⟩ := hm
      exact ⟨j, i.2, hj⟩)
  cases ha
  cases hb
  obtain ⟨_, hg⟩ := hg
  obtain ⟨_, hg'⟩ := hg'
  exact ⟨l₁, l₂, hle, hg, hg', fun m hm' hmi => hout m hm' ⟨i.2, hmi⟩⟩

/-- An operation of degree `0` as an operation of Section 5 (CW23, Definition 5.1). -/
noncomputable def toOperation : Operation.{u, u, 0} α where
  I := {i // i ∈ X.G.H.I}
  H := X.G.H.toSG
  S := X.S
  G := X.sgraph0
  kind := X.kind0
  s := X.s
  f := X.f
  connected := X.connected0
  condO := X.condO0

theorem toOperation_kind_eq_int {i : X.toOperation.I} :
    X.toOperation.kind i = .int ↔ i.1 ∉ X.ext ∧ i.1 ∉ X.val :=
  X.kind0_eq_int

/-- the edges of `toOperation` -/
theorem mem_toOperation_E {e : SGEdge X.toOperation.H X.toOperation.S} :
    e ∈ X.toOperation.G.E ↔
      (⟨e.tail, e.head, .inl e.act⟩ : Edge PEmpty.{u + 2} PEmpty.elim X.G.H X.S) ∈ X.G.E :=
  Iff.rfl

end Op

theorem Obj.mem_op_val {O : Type w} {d : O → Iface ι α} (Y : Obj O d) (m : Fin Y.k) {i : ι}
    (h : i ∈ Y.val) : i ∈ (Y.op m).val := by
  rw [Y.val_eq m]; exact h

/-- An object of degree `0` as an object of Section 5 (CW23, Definition 5.2). -/
noncomputable def Obj.toSObject (Y : Obj0 ι α) : SObject.{u, u, 0} α where
  V := {i // i ∈ Y.val}
  valA x := ((Y.op ⟨0, Y.k_pos⟩).G.H.A x.1 : Set α)
  k := Y.k
  op m := (Y.op m).toOperation
  val m :=
    { toFun := fun x => ⟨⟨x.1, (Y.op m).val_sub (Y.mem_op_val m x.2)⟩,
        (Y.op m).kind0_eq_val.2 (Y.mem_op_val m x.2)⟩
      invFun := fun i => ⟨i.1.1, by
        have := (Y.op m).kind0_eq_val.1 i.2
        rwa [Y.val_eq m] at this⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  val_A m x := by
    show ((Y.op m).G.H.A x.1 : Set α) = ((Y.op ⟨0, Y.k_pos⟩).G.H.A x.1 : Set α)
    rw [Y.A_eq m ⟨0, Y.k_pos⟩ x.1 x.2]

theorem Obj.toSObject_restr (Y : Obj0 ι α) (m : Fin Y.toSObject.k)
    (w : (Y.toSObject.op m).I → FreeGroup α) (x : Y.toSObject.V) :
    Y.toSObject.restr m w x =
      w ⟨x.1, (Y.op m).val_sub (Y.mem_op_val m x.2)⟩ := rfl

/-! ### From Section 5 to degree `0` -/

section ofOperation

variable (op : Operation.{u, w, 0} α) (φ : op.I ↪ ι)

open Classical in
/-- the hardware of `op` with the tapes renamed by `φ` -/
noncomputable def hwOf : HW ι α where
  I := (@Set.finite_range _ _ φ op.H.finite_I).toFinset
  A i := if h : i ∈ Set.range φ then (op.H.finite_A h.choose).toFinset else ∅
  A_eq i hi := by
    simp only [Set.Finite.mem_toFinset] at hi
    simp [hi]

theorem mem_hwOf_I {i : ι} : i ∈ (hwOf op φ).I ↔ ∃ j, φ j = i := by
  simp [hwOf]

theorem hwOf_A (j : op.I) : (((hwOf op φ).A (φ j) : Finset α) : Set α) = op.H.A j := by
  have h : φ j ∈ Set.range φ := ⟨j, rfl⟩
  simp only [hwOf, h, ↓reduceDIte, Set.Finite.coe_toFinset]
  congr 1
  exact φ.injective h.choose_spec

/-- the tapes of `op` and of `hwOf op φ` -/
noncomputable def equivOf : op.I ≃ {i // i ∈ (hwOf op φ).I} where
  toFun j := ⟨φ j, (mem_hwOf_I op φ).2 ⟨j, rfl⟩⟩
  invFun i := ((mem_hwOf_I op φ).1 i.2).choose
  left_inv j := φ.injective ((mem_hwOf_I op φ).1 ((mem_hwOf_I op φ).2 ⟨j, rfl⟩)).choose_spec
  right_inv i := Subtype.ext ((mem_hwOf_I op φ).1 i.2).choose_spec

theorem equivOf_symm_apply (j : op.I) (h : φ j ∈ (hwOf op φ).I) :
    (equivOf op φ).symm ⟨φ j, h⟩ = j :=
  φ.injective ((mem_hwOf_I op φ).1 h).choose_spec

theorem toSG_A_symm (i : {i // i ∈ (hwOf op φ).I}) :
    (hwOf op φ).toSG.A i = op.H.A ((equivOf op φ).symm i) := by
  obtain ⟨j, rfl⟩ := (equivOf op φ).surjective i
  rw [Equiv.symm_apply_apply]
  exact hwOf_A op φ j

/-- an action of `op` with the tapes renamed by `φ` -/
noncomputable def mapAct (a : SGAction op.H) : SGAction (hwOf op φ).toSG where
  tl i := a.tl ((equivOf op φ).symm i)
  tr i := a.tr ((equivOf op φ).symm i)
  g i := a.g ((equivOf op φ).symm i)
  tl_mem i := by rw [toSG_A_symm]; exact a.tl_mem _
  tr_mem i := by rw [toSG_A_symm]; exact a.tr_mem _
  g_mem i u h := by rw [toSG_A_symm]; exact a.g_mem _ u h

theorem mapAct_inv (a : SGAction op.H) : (mapAct op φ a).inv = mapAct op φ a.inv := rfl

theorem mentions_mapAct {a : SGAction op.H} {j : op.I} :
    Act0.Mentions (mapAct op φ a) (φ j) ↔ a.Mentions j := by
  constructor
  · rintro ⟨h, hm⟩
    have := equivOf_symm_apply op φ j h
    simp only [SGAction.Mentions, mapAct, this] at hm
    exact hm
  · intro hm
    refine ⟨(mem_hwOf_I op φ).2 ⟨j, rfl⟩, ?_⟩
    simp only [SGAction.Mentions, mapAct, equivOf_symm_apply]
    exact hm

theorem guardOne_mapAct {a : SGAction op.H} {j : op.I} :
    Act0.GuardOne (mapAct op φ a) (φ j) ↔ a.g j = some 1 := by
  constructor
  · rintro ⟨h, hm⟩
    simpa only [mapAct, equivOf_symm_apply] using hm
  · intro hm
    refine ⟨(mem_hwOf_I op φ).2 ⟨j, rfl⟩, ?_⟩
    simpa only [mapAct, equivOf_symm_apply] using hm

/-- an edge of `op` with the tapes renamed by `φ` -/
noncomputable def mapEdge (e : SGEdge op.H op.S) :
    Edge PEmpty.{u + 2} (PEmpty.elim : PEmpty.{u + 2} → Iface ι α) (hwOf op φ) op.S :=
  ⟨e.tail, e.head, .inl (mapAct op φ e.act)⟩

/-- the S-graph of degree `0` of `op` with the tapes renamed by `φ` -/
noncomputable def graphOf : Graph0 ι α op.S where
  H := hwOf op φ
  INST := ∅
  finite_INST := Set.finite_empty
  finite_S := op.G.finite_S
  E := mapEdge op φ '' op.G.E
  finite_E := op.G.finite_E.image _
  inst_mem := by
    rintro _ ⟨e, -, rfl⟩ a ha
    cases ha
  val_sub _ hx := hx.elim
  hw_le := by
    rintro _ ⟨e, -, rfl⟩ a ha
    cases ha
  inv_mem := by
    rintro _ ⟨e, he, rfl⟩ a ha
    cases ha
    exact ⟨e.inv, op.G.inv_mem e he, rfl⟩
  disjoint _ hx := hx.elim
  immVar _ hx := hx.elim

/-- the tapes of `op` of kind `t`, renamed by `φ` -/
noncomputable def tapesOf (t : TapeKind) : Finset ι :=
  ((@Set.finite_range _ _ φ op.H.finite_I).subset
    (Set.image_subset_range φ {j | op.kind j = t})).toFinset

theorem mem_tapesOf {t : TapeKind} {i : ι} : i ∈ tapesOf op φ t ↔ ∃ j, op.kind j = t ∧ φ j = i := by
  simp [tapesOf]

theorem graphOf_connected : (graphOf op φ).Connected := by
  intro s₁ s₂
  obtain ⟨N, es, st, h0, hN, hes⟩ := op.connected s₁ s₂
  exact ⟨N, fun j => ⟨mapEdge op φ (es j), false⟩, st, h0, hN,
    fun j => ⟨⟨⟨es j, (hes j).1, rfl⟩, nofun⟩, (hes j).2.1, (hes j).2.2⟩⟩

theorem graphOf_condO :
    (graphOf op φ).CondO (fun i => i ∈ (graphOf op φ).H.I ∧ i ∉ tapesOf op φ .ext ∧
      i ∉ tapesOf op φ .val) op.s op.f := by
  classical
  intro N es s₁ s₂ h₁ h₂ hp i hi hm
  obtain ⟨st, h0, hN, hes⟩ := hp
  obtain ⟨hiI, hie, hiv⟩ := hi
  obtain ⟨j₀, rfl⟩ := (mem_hwOf_I op φ).1 hiI
  have hk : op.kind j₀ = .int := by
    cases hk : op.kind j₀
    · exact absurd ((mem_tapesOf op φ).2 ⟨j₀, hk, rfl⟩) hie
    · exact absurd ((mem_tapesOf op φ).2 ⟨j₀, hk, rfl⟩) hiv
    · rfl
  have hE : ∀ j, ∃ e ∈ op.G.E, mapEdge op φ e = (es j).e := fun j => (hes j).1.1
  choose e' he' hee' using hE
  have hr : ∀ j, (es j).rev = false := fun j => Graph.fvalid_zero _ (hes j).1
  have ht : ∀ j, (e' j).tail = st j.castSucc := fun j => by
    have h := (hes j).2.1
    simp only [FEdge.tail, hr j, Bool.false_eq_true, ite_false, ← hee'] at h
    exact h
  have hh : ∀ j, (e' j).head = st j.succ := fun j => by
    have h := (hes j).2.2
    simp only [FEdge.head, hr j, Bool.false_eq_true, ite_false, ← hee'] at h
    exact h
  have hment : ∀ j, (es j).Mentions (φ j₀) ↔ (e' j).act.Mentions j₀ := fun j => by
    simp only [FEdge.Mentions, ← hee', mapEdge, Label.Mentions]
    exact mentions_mapAct op φ
  obtain ⟨l₁, l₂, hle, hg, hg', hout⟩ := op.condO e' h₁ h₂
    ⟨st, h0, hN, fun j => ⟨he' j, ht j, hh j⟩⟩ j₀ hk
    (by obtain ⟨j, hj⟩ := hm; exact ⟨j, (hment j).1 hj⟩)
  refine ⟨l₁, l₂, hle, ⟨mapAct op φ (e' l₁).act, by rw [← hee']; rfl, ?_⟩,
    ⟨mapAct op φ (e' l₂).act, by rw [← hee']; rfl, ?_⟩,
    fun m hm' hmi => hout m hm' ((hment m).1 hmi)⟩
  · exact (guardOne_mapAct op φ).2 hg
  · exact (guardOne_mapAct op φ (a := (e' l₂).act.inv)).2 hg'

/-- A Section 5 operation with the tapes embedded into `ι` by `φ`, as an operation of degree `0`;
`imm` is the set of immutable external tapes. -/
noncomputable def ofOperation (imm : Finset ι) (himm : imm ⊆ tapesOf op φ .ext) : Op0 ι α where
  S := op.S
  G := graphOf op φ
  ext := tapesOf op φ .ext
  val := tapesOf op φ .val
  ext_sub i hi := by
    obtain ⟨j, -, rfl⟩ := (mem_tapesOf op φ).1 hi
    exact (mem_hwOf_I op φ).2 ⟨j, rfl⟩
  val_sub i hi := by
    obtain ⟨j, -, rfl⟩ := (mem_tapesOf op φ).1 hi
    exact (mem_hwOf_I op φ).2 ⟨j, rfl⟩
  disjoint := by
    refine Finset.disjoint_left.2 fun i h₁ h₂ => ?_
    obtain ⟨j₁, hk₁, rfl⟩ := (mem_tapesOf op φ).1 h₁
    obtain ⟨j₂, hk₂, he⟩ := (mem_tapesOf op φ).1 h₂
    rw [φ.injective he, hk₁] at hk₂
    cases hk₂
  s := op.s
  f := op.f
  connected := graphOf_connected op φ
  condO := graphOf_condO op φ
  inst_val _ hx := hx.elim
  imm := imm
  imm_sub := himm

end ofOperation

end SStar

end SMachineEmulation
