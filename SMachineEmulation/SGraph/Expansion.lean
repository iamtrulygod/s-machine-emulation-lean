/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.SStarDeg0
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Sigma

/-!
# Expansions (CW23, Section 8: Definitions 8.1, 8.2, Lemma 8.3)

The expansion of an S-graph `G` of positive degree replaces every edge `e` of positive degree,
labelled by `act_e = (inst_e, op_e, μ^ext_e)`, by a copy of the S-graph of the expanded operation
`op_e^exp` (an operation of degree `0`), pasted onto the tail and the head of `e`; the edges of
degree `0` are kept. The result is an S-graph of degree `0`.

## Main definitions

* `HW.Ren H H'`: a renaming of hardwares (an injection of the tapes of `H` into those of `H'`
  that enlarges the alphabets) and `HW.Ren.act`, the induced map on actions of degree `0`.
* `SStar.ExpOps`: expanded operations of the available objects, i.e. the part of a generalized
  `n`-expansion mapping (CW23, Definition 8.1 (2)) that Definition 8.2 uses; `SStar.ExpOps.id0`,
  the identity at degree `0` (`EXP⁰_OP`).
* `SStar.Graph.PE`, `SStar.Graph.pe`: the edges of positive degree and an enumeration of them.
* `SStar.Expand.IntRen`: internal tape renaming maps `μ^int_e` (Definition 8.2).
* `SStar.Expand.hw`: the hardware `H^exp_G`; `SStar.Expand.ren`: the edge tape renaming maps
  `μ_e = μ^ext ⊔ μ^val ⊔ μ^int`, as hardware renamings `H_{op_e^exp} → H^exp_G`.
* `SStar.Expand.St`: the states of `G^exp` (proper states `S_G` and, for each edge `e` of positive
  degree, the states of `op_e^exp` other than its starting and finishing states);
  `SStar.Expand.π`: the pasting map `π_e`.
* `SStar.Expand.graph`: the S-graph `G^exp = EXP^{n+1}_G(G)` of degree `0`.

## Main results

* `Expand.hw_le`, `Expand.hw_A_of_mem`: `H_G ≤ H^exp_G` with equal alphabets on `I_G`
  (Definition 8.1 (1) for `EXP^{n+1}_G`); `Expand.hw_A_int`: the alphabets of the invisible tapes.
* `Expand.mem_E_iff`: the edges of `G^exp` are the proper edges and the expanded edges.
* `Expand.π_s`, `Expand.π_f`, `Expand.π_injOn`, `Expand.π_eq_inr`, `Expand.range_π_inter`: the
  pasting identifies `op_e^s`, `op_e^f` with the tail and head of `e`, is injective elsewhere, and
  two pasted copies meet only in proper states (`G'_{e₁} ∩ G'_{e₂} ⊆ S_G`).
* `Expand.edge_of_inr`: an edge of `G^exp` with an expanded endpoint is an expanded edge of the
  edge of positive degree that endpoint comes from.
* `Expand.lemma_8_3`: Lemma 8.3, the lift of a path of expanded edges of `e` whose inner states are
  expanded states to a path of `op_e^exp`.
* `Expand.connected`: the expansion of a connected S-graph is connected (the connectedness half of
  Lemma 8.5).
* `Expand.tapes_exp`: the tapes of `op^exp` (Definition 8.4): `I^ext`, `I^val` are tapes of
  `H^exp_op` and `I^int_{op^exp} = I^int_op ⊔ I^inv_op`.
* `Expand.IntRen.nonempty`: internal tape renaming maps exist when `ι` is infinite.

Not here: condition (O) for `op^exp` (the rest of Lemma 8.5, which needs generic reductions),
Definition 8.6, Proposition 8.7, Example 8.8 and the rest of Section 8.

## Differences from the paper

* Definition 8.1 is stated in the paper for maps on all S-graphs, operations and objects of degree
  at most `n`. Definition 8.2 only uses the expanded operations `op_e^exp` of the available objects,
  so `ExpOps` records them at the level of the interfaces `Iface` (with the properties of
  Definition 8.1 (2)).
* The paper pastes `op_e^s` onto the tail and `op_e^f` onto the head of `e`. If `op_e^s = op_e^f`
  while the tail and the head of `e` differ, this identifies two states of `G`, and
  `S_G ⊆ S_{G^exp}` fails. Here `π_e` sends `op_e^s` to the tail; the results that need the head
  (`Expand.π_f`, `Expand.connected`) assume `op_e^s ≠ op_e^f` or that `e` is a loop.
* The paper's `π_e` is a bijection between edge sets for edges that are not loops. Here edge sets
  are sets, so a pasted edge can coincide with a proper edge or with a pasted edge of another `e`
  (both endpoints proper, equal labels). Lemma 8.3 is stated for the expanded edges of `e`
  (`Expand.expE`) and gives a lift, not a unique one.
* The states of `G^exp` are indexed through an enumeration `Graph.pe` of the edges of positive
  degree, because the states of an S-graph form a type in `Type` while the edges live in a higher
  universe.
-/

namespace SMachineEmulation

open FreeGroup

universe u v

namespace HW

variable {ι α : Type u}

/-- A *renaming of hardwares* `H → H'`: a map `φ` injective on `I_H`, sending `I_H` into `I_{H'}`,
with `A_H(j) ⊆ A_{H'}(φ j)`. An action over `H` becomes an action over `H'` (`Ren.act`); this is
how CW23 (Definition 8.2) reads the copy `G_e` of `G_{op_e^exp}` over `H_e ≤ H^exp_G`. -/
structure Ren (H H' : HW ι α) where
  /-- the renaming -/
  φ : ι → ι
  injOn : Set.InjOn φ (H.I : Set ι)
  mem : ∀ j ∈ H.I, φ j ∈ H'.I
  A_sub : ∀ j ∈ H.I, H.A j ⊆ H'.A (φ j)

namespace Ren

variable {H H' : HW ι α} (r : Ren H H')

/-- the renaming `H → H'` given by `H ≤ H'` -/
def ofLE (h : H ≤ H') : Ren H H' where
  φ := id
  injOn := Set.injOn_id _
  mem _ hj := h.1 hj
  A_sub := h.2

open Classical in
/-- the extension of a function on `I_H` to `ι` along `φ`, with the value `b` off `φ(I_H)` -/
noncomputable def lift {β : Sort*} (f : H.I → β) (b : β) (i : ι) : β :=
  if h : ∃ j ∈ H.I, r.φ j = i then f ⟨h.choose, h.choose_spec.1⟩ else b

theorem lift_apply {β : Sort*} (f : H.I → β) (b : β) {j : ι} (hj : j ∈ H.I) :
    r.lift f b (r.φ j) = f ⟨j, hj⟩ := by
  have h : ∃ j' ∈ H.I, r.φ j' = r.φ j := ⟨j, hj, rfl⟩
  rw [lift, dite_eq_left h]
  exact congrArg f (Subtype.ext (r.injOn h.choose_spec.1 hj h.choose_spec.2))

theorem lift_of_not {β : Sort*} (f : H.I → β) (b : β) {i : ι} (h : ¬ ∃ j ∈ H.I, r.φ j = i) :
    r.lift f b i = b := by
  rw [lift, dite_eq_right h]

theorem lift_mem {β : Sort*} (f : H.I → β) (b : β) (P : ι → β → Prop)
    (hf : ∀ j : H.I, P (r.φ j) (f j)) (hb : ∀ i, ¬ (∃ j ∈ H.I, r.φ j = i) → P i b) (i : ι) :
    P i (r.lift f b i) := by
  by_cases h : ∃ j ∈ H.I, r.φ j = i
  · obtain ⟨j, hj, rfl⟩ := h
    rw [r.lift_apply f b hj]
    exact hf ⟨j, hj⟩
  · rw [r.lift_of_not f b h]
    exact hb i h

/-- an action over `H` as an action over `H'`: the fragments of index `j` get the index `φ j`, and
the other tapes of `H'` are not mentioned -/
noncomputable def act (a : SGAction H.toSG) : SGAction H'.toSG where
  tl i := r.lift a.tl 1 i
  tr i := r.lift a.tr 1 i
  g i := r.lift a.g none i
  tl_mem i := r.lift_mem a.tl 1 (fun i w => ∀ _ : i ∈ H'.I, w ∈ wordsOver (H'.A i : Set α))
    (fun j _ => wordsOver_mono (Finset.coe_subset.2 (r.A_sub j j.2)) (a.tl_mem j))
    (fun _ _ _ => one_mem _) i i.2
  tr_mem i := r.lift_mem a.tr 1 (fun i w => ∀ _ : i ∈ H'.I, w ∈ wordsOver (H'.A i : Set α))
    (fun j _ => wordsOver_mono (Finset.coe_subset.2 (r.A_sub j j.2)) (a.tr_mem j))
    (fun _ _ _ => one_mem _) i i.2
  g_mem i u := r.lift_mem a.g none
    (fun i w => ∀ _ : i ∈ H'.I, w = some u → u ∈ wordsOver (H'.A i : Set α))
    (fun j _ hu => wordsOver_mono (Finset.coe_subset.2 (r.A_sub j j.2)) (a.g_mem j u hu))
    (fun _ _ _ hu => (Option.some_ne_none u hu.symm).elim) i i.2

variable {r}

theorem act_tl (a : SGAction H.toSG) {j : ι} (hj : j ∈ H.I) :
    (r.act a).tl ⟨r.φ j, r.mem j hj⟩ = a.tl ⟨j, hj⟩ := r.lift_apply _ _ hj

theorem act_tr (a : SGAction H.toSG) {j : ι} (hj : j ∈ H.I) :
    (r.act a).tr ⟨r.φ j, r.mem j hj⟩ = a.tr ⟨j, hj⟩ := r.lift_apply _ _ hj

theorem act_g (a : SGAction H.toSG) {j : ι} (hj : j ∈ H.I) :
    (r.act a).g ⟨r.φ j, r.mem j hj⟩ = a.g ⟨j, hj⟩ := r.lift_apply _ _ hj

theorem act_inv (a : SGAction H.toSG) : (r.act a).inv = r.act a.inv := by
  ext i : 2
  · show (r.lift a.tl 1 i)⁻¹ = r.lift (fun j => (a.tl j)⁻¹) 1 i
    by_cases h : ∃ j ∈ H.I, r.φ j = i
    · simp only [lift, dite_eq_left h]
    · simp only [lift, dite_eq_right h, inv_one]
  · show (r.lift a.tr 1 i)⁻¹ = r.lift (fun j => (a.tr j)⁻¹) 1 i
    by_cases h : ∃ j ∈ H.I, r.φ j = i
    · simp only [lift, dite_eq_left h]
    · simp only [lift, dite_eq_right h, inv_one]
  · show (r.lift a.g none i).map (fun u => r.lift a.tl 1 i * u * r.lift a.tr 1 i) =
      r.lift (fun j => (a.g j).map fun u => a.tl j * u * a.tr j) none i
    by_cases h : ∃ j ∈ H.I, r.φ j = i
    · simp only [lift, dite_eq_left h]
    · simp only [lift, dite_eq_right h, Option.map_none]

end Ren

end HW

namespace SStar

variable {ι α : Type u}

/-- **Expanded operations** (CW23, Definition 8.1 (2), as used by Definition 8.2): for every
available object `o` and every operation `m` of `o`, an operation `op o m` of degree `0` (the
expansion of the `m`-th operation of `o`) with the same external and value tapes, whose hardware
contains the hardware of the `m`-th operation, with the same alphabets on its tapes. The fields
`ext_sub` and `val_sub` say that the external and value tapes are tapes of the recorded hardware
(true for the interfaces `Obj.iface` of objects). -/
structure ExpOps (O : Type v) (d : O → Iface ι α) where
  /-- the expanded operations -/
  op : ∀ o, Fin (d o).k → Op0 ι α
  ext_eq : ∀ o m, (op o m).ext = (d o).ext m
  val_eq : ∀ o m, (op o m).val = (d o).val
  hw_le : ∀ o m, (d o).hw m ≤ (op o m).G.H
  A_eq : ∀ o m, ∀ j ∈ ((d o).hw m).I, (op o m).G.H.A j = ((d o).hw m).A j
  ext_sub : ∀ o m, (d o).ext m ⊆ ((d o).hw m).I
  val_sub : ∀ o m, (d o).val ⊆ ((d o).hw m).I

/-- `EXP⁰_OP`, the identity on operations of degree `0` (CW23, after Definition 8.1): the expanded
operations of the objects of degree `0` are their operations. -/
def ExpOps.id0 : ExpOps (OBJ ι α 0) (Avail ι α 0).2 where
  op (o : Obj0 ι α) m := o.op m
  ext_eq _ _ := rfl
  val_eq (o : Obj0 ι α) m := o.val_eq m
  hw_le _ _ := le_rfl
  A_eq _ _ _ _ := rfl
  ext_sub (o : Obj0 ι α) m := (o.op m).ext_sub
  val_sub (o : Obj0 ι α) m := by
    have h := (o.op m).val_sub
    rw [o.val_eq m] at h
    exact h

/-- edges of S-graphs of degree `0` -/
abbrev Edge0 (H : HW ι α) (S : Type) :=
  Edge PEmpty.{u + 2} (PEmpty.elim : PEmpty.{u + 2} → Iface ι α) H S

namespace Graph

variable {O : Type v} {d : O → Iface ι α} {S : Type} (G : Graph O d S)

/-- the edges of positive degree of `G`, `E_G − E⁰_G` (CW23, Definition 8.2), as triples
`(s₁, s₂, act_e)` -/
def PE : Type _ := {p : S × S × PAct O d // (⟨p.1, p.2.1, .inr p.2.2⟩ : Edge O d G.H S) ∈ G.E}

instance : Finite G.PE := by
  have := G.finite_E.to_subtype
  refine Finite.of_injective (fun p : G.PE => (⟨_, p.2⟩ : G.E)) ?_
  rintro ⟨⟨t, h, a⟩, _⟩ ⟨⟨t', h', a'⟩, _⟩ he
  simp only [Subtype.mk.injEq, Edge.mk.injEq, Sum.inr.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rfl

/-- the number of edges of positive degree -/
noncomputable def nPE : ℕ := Nat.card G.PE

/-- an enumeration of the edges of positive degree -/
noncomputable def pe : Fin G.nPE ≃ G.PE := (Finite.equivFin G.PE).symm

/-- the tail of the `k`-th edge of positive degree -/
noncomputable def peT (k : Fin G.nPE) : S := (G.pe k).1.1

/-- the head of the `k`-th edge of positive degree -/
noncomputable def peH (k : Fin G.nPE) : S := (G.pe k).1.2.1

/-- the action of the `k`-th edge of positive degree -/
noncomputable def peA (k : Fin G.nPE) : PAct O d := (G.pe k).1.2.2

theorem pe_mem (k : Fin G.nPE) :
    (⟨G.peT k, G.peH k, .inr (G.peA k)⟩ : Edge O d G.H S) ∈ G.E := (G.pe k).2

theorem exists_pe {t h : S} {a : PAct O d} (he : (⟨t, h, .inr a⟩ : Edge O d G.H S) ∈ G.E) :
    ∃ k, G.peT k = t ∧ G.peH k = h ∧ G.peA k = a := by
  have e := G.pe.apply_symm_apply ⟨(t, h, a), he⟩
  exact ⟨G.pe.symm ⟨(t, h, a), he⟩, congrArg (fun p : G.PE => p.1.1) e,
    congrArg (fun p : G.PE => p.1.2.1) e, congrArg (fun p : G.PE => p.1.2.2) e⟩

theorem peA_HWLE (k : Fin G.nPE) : (G.peA k).HWLE G.H := G.hw_le _ (G.pe_mem k) _ rfl

end Graph

namespace Expand

variable {O : Type v} {d : O → Iface ι α} (X : ExpOps O d) {S : Type} (G : Graph O d S)

/-- the expanded operation `op_e^exp` of the `k`-th edge `e` of positive degree -/
noncomputable def xop (k : Fin G.nPE) : Op0 ι α := X.op (G.peA k).inst.obj (G.peA k).op

theorem xop_ext (k : Fin G.nPE) :
    (xop X G k).ext = (d (G.peA k).inst.obj).ext (G.peA k).op := X.ext_eq _ _

theorem xop_val (k : Fin G.nPE) : (xop X G k).val = (d (G.peA k).inst.obj).val := X.val_eq _ _

theorem xop_A (k : Fin G.nPE) {j : ι} (hj : j ∈ ((d (G.peA k).inst.obj).hw (G.peA k).op).I) :
    (xop X G k).G.H.A j = ((d (G.peA k).inst.obj).hw (G.peA k).op).A j := X.A_eq _ _ j hj

/-- the internal tapes `I^int_{op_e^exp}` of the `k`-th edge of positive degree -/
def Iint (k : Fin G.nPE) : Set ι :=
  {j | j ∈ (xop X G k).G.H.I ∧ j ∉ (xop X G k).ext ∧ j ∉ (xop X G k).val}

theorem Iint_finite (k : Fin G.nPE) : (Iint X G k).Finite :=
  (xop X G k).G.H.I.finite_toSet.subset fun _ h => h.1

theorem tape_cases {k : Fin G.nPE} {j : ι} (hj : j ∈ (xop X G k).G.H.I) :
    j ∈ (xop X G k).ext ∨ j ∈ (xop X G k).val ∨ j ∈ Iint X G k := by
  by_cases he : j ∈ (xop X G k).ext
  · exact .inl he
  by_cases hv : j ∈ (xop X G k).val
  · exact .inr (.inl hv)
  exact .inr (.inr ⟨hj, he, hv⟩)

/-- **Internal tape renaming maps** `μ^int_e` (CW23, Definition 8.2), for the edges of positive
degree: injective on the internal tapes of `op_e^exp`, with images disjoint from `I_G` and from
each other. -/
structure IntRen where
  /-- the internal tape renaming map of the `k`-th edge of positive degree -/
  μ : Fin G.nPE → ι → ι
  injOn : ∀ k, Set.InjOn (μ k) (Iint X G k)
  not_mem : ∀ k, ∀ j ∈ Iint X G k, μ k j ∉ G.H.I
  disj : ∀ k k', ∀ j ∈ Iint X G k, ∀ j' ∈ Iint X G k', μ k j = μ k' j' → k = k'

variable {X G} (R : IntRen X G)

/-- the invisible tapes `I^inv_G`, the union of the images `I^int_e` of the internal tape renaming
maps -/
def inv : Set ι := ⋃ k, R.μ k '' Iint X G k

theorem inv_finite : (inv R).Finite := Set.finite_iUnion fun k => (Iint_finite X G k).image _

open Classical in
/-- the hardware `H^exp_G` (CW23, Definition 8.2): the tapes of `G` with their alphabets, and the
invisible tapes `μ^int_e(j)` with the alphabets of the internal tapes `j` of `op_e^exp` -/
noncomputable def hw : HW ι α where
  I := G.H.I ∪ (inv_finite R).toFinset
  A i := if i ∈ G.H.I then G.H.A i else
    if h : ∃ k, ∃ j ∈ Iint X G k, R.μ k j = i then (xop X G h.choose).G.H.A h.choose_spec.choose
    else ∅
  A_eq i hi := by
    rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hi
    have h : ¬ ∃ k, ∃ j ∈ Iint X G k, R.μ k j = i := fun ⟨k, j, hj, e⟩ =>
      hi.2 (Set.mem_iUnion.2 ⟨k, j, hj, e⟩)
    rw [ite_eq_right hi.1, dite_eq_right h]

theorem mem_hw_I {i : ι} :
    i ∈ (hw R).I ↔ i ∈ G.H.I ∨ ∃ k, ∃ j ∈ Iint X G k, R.μ k j = i := by
  simp only [hw, Finset.mem_union, Set.Finite.mem_toFinset, inv, Set.mem_iUnion, Set.mem_image]

theorem μ_mem_hw {k : Fin G.nPE} {j : ι} (hj : j ∈ Iint X G k) : R.μ k j ∈ (hw R).I :=
  (mem_hw_I R).2 (.inr ⟨k, j, hj, rfl⟩)

/-- `A^exp_G(i) = A_G(i)` for `i ∈ I_G` (CW23, Definition 8.1 (1) for `EXP^{n+1}_G`) -/
theorem hw_A_of_mem {i : ι} (hi : i ∈ G.H.I) : (hw R).A i = G.H.A i := by
  simp only [hw]
  exact ite_eq_left hi

/-- `H_G ≤ H^exp_G` (CW23, Definition 8.2) -/
theorem hw_le : G.H ≤ hw R :=
  HW.le_def.2 ⟨fun _ hi => (mem_hw_I R).2 (.inl hi), fun _ hi => (hw_A_of_mem R hi).ge⟩

/-- `A^exp_G(μ^int_e(j)) = A_{op_e^exp}(j)` (CW23, Definition 8.2) -/
theorem hw_A_int {k : Fin G.nPE} {j : ι} (hj : j ∈ Iint X G k) :
    (hw R).A (R.μ k j) = (xop X G k).G.H.A j := by
  have key : ∀ k' j', j' ∈ Iint X G k' → R.μ k' j' = R.μ k j →
      (xop X G k').G.H.A j' = (xop X G k).G.H.A j := by
    intro k' j' hj' he
    obtain rfl := R.disj k' k j' hj' j hj he
    rw [R.injOn _ hj' hj he]
  have h : ∃ k', ∃ j' ∈ Iint X G k', R.μ k' j' = R.μ k j := ⟨k, j, hj, rfl⟩
  simp only [hw]
  rw [ite_eq_right (R.not_mem k j hj), dite_eq_left h]
  exact key _ _ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2

open Classical in
/-- the edge tape renaming map `μ_e = μ^ext_act ⊔ μ^val_inst ⊔ μ^int_e` of the `k`-th edge of
positive degree (CW23, Definition 8.2) -/
noncomputable def renφ (k : Fin G.nPE) (j : ι) : ι :=
  if j ∈ (xop X G k).ext then (G.peA k).ν j
  else if j ∈ (xop X G k).val then (G.peA k).inst.μ j else R.μ k j

theorem renφ_ext {k : Fin G.nPE} {j : ι} (hj : j ∈ (xop X G k).ext) :
    renφ R k j = (G.peA k).ν j := by
  simp only [renφ]
  exact ite_eq_left hj

theorem renφ_val {k : Fin G.nPE} {j : ι} (hj : j ∈ (xop X G k).val) :
    renφ R k j = (G.peA k).inst.μ j := by
  simp only [renφ]
  rw [ite_eq_right (Finset.disjoint_right.1 (xop X G k).disjoint hj), ite_eq_left hj]

theorem renφ_int {k : Fin G.nPE} {j : ι} (hj : j ∈ Iint X G k) : renφ R k j = R.μ k j := by
  simp only [renφ]
  rw [ite_eq_right hj.2.1, ite_eq_right hj.2.2]

/-- the renamed external and value tapes are tapes of `G`, with larger alphabets -/
theorem renφ_vis {k : Fin G.nPE} {j : ι} (hj : j ∈ (xop X G k).ext ∨ j ∈ (xop X G k).val) :
    renφ R k j ∈ G.H.I ∧ (xop X G k).G.H.A j ⊆ G.H.A (renφ R k j) := by
  obtain ⟨hv, he⟩ := G.peA_HWLE k
  rcases hj with hj | hj
  · rw [renφ_ext R hj]
    rw [xop_ext] at hj
    rw [xop_A X G k (X.ext_sub _ _ hj)]
    exact he j hj
  · rw [renφ_val R hj]
    rw [xop_val] at hj
    rw [xop_A X G k (X.val_sub _ _ hj)]
    exact hv j hj

theorem renφ_injOn (k : Fin G.nPE) :
    Set.InjOn (renφ R k) ((xop X G k).G.H.I : Set ι) := by
  have hdisj := (G.peA k).disjoint
  have hev : ∀ {j₁ j₂}, j₁ ∈ (xop X G k).ext → j₂ ∈ (xop X G k).val →
      renφ R k j₁ ≠ renφ R k j₂ := by
    intro j₁ j₂ h₁ h₂ he
    rw [renφ_ext R h₁, renφ_val R h₂] at he
    rw [xop_ext] at h₁
    rw [xop_val] at h₂
    exact Set.disjoint_left.1 hdisj (Set.mem_image_of_mem _ h₁)
      (by rw [he]; exact Set.mem_image_of_mem _ h₂)
  have hvi : ∀ {j₁ j₂}, (j₁ ∈ (xop X G k).ext ∨ j₁ ∈ (xop X G k).val) → j₂ ∈ Iint X G k →
      renφ R k j₁ ≠ renφ R k j₂ := by
    intro j₁ j₂ h₁ h₂ he
    have := (renφ_vis R h₁).1
    rw [he, renφ_int R h₂] at this
    exact R.not_mem k j₂ h₂ this
  intro j₁ h₁ j₂ h₂ he
  rcases tape_cases X G h₁ with h₁ | h₁ | h₁ <;> rcases tape_cases X G h₂ with h₂ | h₂ | h₂
  · rw [renφ_ext R h₁, renφ_ext R h₂] at he
    rw [xop_ext] at h₁ h₂
    exact (G.peA k).injOn h₁ h₂ he
  · exact (hev h₁ h₂ he).elim
  · exact (hvi (.inl h₁) h₂ he).elim
  · exact (hev h₂ h₁ he.symm).elim
  · rw [renφ_val R h₁, renφ_val R h₂] at he
    rw [xop_val] at h₁ h₂
    exact (G.peA k).inst.injOn h₁ h₂ he
  · exact (hvi (.inr h₁) h₂ he).elim
  · exact (hvi (.inl h₂) h₁ he.symm).elim
  · exact (hvi (.inr h₂) h₁ he.symm).elim
  · rw [renφ_int R h₁, renφ_int R h₂] at he
    exact R.injOn k h₁ h₂ he

/-- the edge tape renaming map `μ_e` as a renaming `H_{op_e^exp} → H^exp_G`: the copy `G_e` of
`G_{op_e^exp}` is an S-graph over `H_e ≤ H^exp_G` (CW23, Definition 8.2) -/
noncomputable def ren (k : Fin G.nPE) : HW.Ren (xop X G k).G.H (hw R) where
  φ := renφ R k
  injOn := renφ_injOn R k
  mem j hj := by
    rcases tape_cases X G hj with h | h | h
    · exact (hw_le R).1 (renφ_vis R (.inl h)).1
    · exact (hw_le R).1 (renφ_vis R (.inr h)).1
    · rw [renφ_int R h]; exact μ_mem_hw R h
  A_sub j hj := by
    rcases tape_cases X G hj with h | h | h
    · have := renφ_vis R (.inl h)
      rw [hw_A_of_mem R this.1]; exact this.2
    · have := renφ_vis R (.inr h)
      rw [hw_A_of_mem R this.1]; exact this.2
    · rw [renφ_int R h, hw_A_int R h]

/-- `H_G ≤ H^exp_G` as a renaming: the actions of degree `0` of `G` read over `H^exp_G` -/
noncomputable def liftR : HW.Ren G.H (hw R) := HW.Ren.ofLE (hw_le R)

end Expand

end SStar
namespace SStar

variable {ι α : Type u}

namespace Graph

variable {O : Type v} {d : O → Iface ι α} {T : Type} (G' : Graph O d T)

/-- joining by edges and formal inverses is symmetric -/
theorem reflTransGen_symm {a b : T} (h : Relation.ReflTransGen G'.FAdj a b) :
    Relation.ReflTransGen G'.FAdj b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
    obtain ⟨x, hx, ht, hh⟩ := hbc
    obtain ⟨hx', ht', hh', -⟩ := FValid.inv G' hx
    exact Relation.ReflTransGen.head ⟨x.inv, hx', by rw [ht', hh], by rw [hh', ht]⟩ ih

/-- the states of a flattened path are joined by edges and formal inverses -/
theorem reflTransGen_of_isFPath {N : ℕ} {es : Fin N → FEdge O d G'.H T} {s₁ s₂ : T}
    (h : G'.IsFPath es s₁ s₂) : Relation.ReflTransGen G'.FAdj s₁ s₂ := by
  obtain ⟨st, h0, hN, hes⟩ := h
  have key : ∀ j : Fin (N + 1), Relation.ReflTransGen G'.FAdj s₁ (st j) := by
    intro j
    induction j using Fin.induction with
    | zero => exact (congrArg (Relation.ReflTransGen G'.FAdj s₁) h0).mpr .refl
    | succ j ih => exact ih.tail ⟨es j, (hes j).1, (hes j).2.1, (hes j).2.2⟩
  exact (congrArg (Relation.ReflTransGen G'.FAdj s₁) hN).mp (key (Fin.last N))

end Graph

namespace Expand

variable {O : Type v} {d : O → Iface ι α} (X : ExpOps O d) {S : Type} (G : Graph O d S)

/-- the states of `G^exp` (CW23, Definition 8.2): the proper states `S_G` and, for the `k`-th edge
`e` of positive degree, the states of `op_e^exp` other than its starting and finishing states (the
expanded states of `e`) -/
abbrev St : Type :=
  S ⊕ Σ k : Fin G.nPE, {q : (xop X G k).S // q ≠ (xop X G k).s ∧ q ≠ (xop X G k).f}

instance : Finite (St X G) := by
  have := G.finite_S
  have : ∀ k, Finite (xop X G k).S := fun k => (xop X G k).G.finite_S
  infer_instance

variable {X G}

open Classical in
/-- the pasting map `π_e` (CW23, after Definition 8.2): `op_e^s` goes to the tail and `op_e^f` to
the head of `e`, and the other states of `op_e^exp` to the expanded states of `e` -/
noncomputable def π (k : Fin G.nPE) (q : (xop X G k).S) : St X G :=
  if hs : q = (xop X G k).s then .inl (G.peT k)
  else if hf : q = (xop X G k).f then .inl (G.peH k) else .inr ⟨k, q, hs, hf⟩

theorem π_s (k : Fin G.nPE) : π k (xop X G k).s = .inl (G.peT k) := by
  rw [π, dite_eq_left rfl]

/-- `π_e(op_e^f)` is the head of `e`, unless `op_e^s = op_e^f` for an edge `e` that is not a
loop -/
theorem π_f {k : Fin G.nPE} (h : (xop X G k).s ≠ (xop X G k).f ∨ G.peT k = G.peH k) :
    π k (xop X G k).f = .inl (G.peH k) := by
  rw [π]
  by_cases hs : (xop X G k).f = (xop X G k).s
  · rw [dite_eq_left hs]
    rcases h with h | h
    · exact (h hs.symm).elim
    · rw [h]
  · rw [dite_eq_right hs, dite_eq_left rfl]

theorem π_of_ne {k : Fin G.nPE} {q : (xop X G k).S} (hs : q ≠ (xop X G k).s)
    (hf : q ≠ (xop X G k).f) : π k q = .inr ⟨k, q, hs, hf⟩ := by
  rw [π, dite_eq_right hs, dite_eq_right hf]

/-- `π_e(q)` is a proper state iff `q` is `op_e^s` or `op_e^f` -/
theorem π_eq_inl_iff {k : Fin G.nPE} {q : (xop X G k).S} :
    (∃ t, π k q = .inl t) ↔ q = (xop X G k).s ∨ q = (xop X G k).f := by
  constructor
  · rintro ⟨t, ht⟩
    by_contra h
    rw [not_or] at h
    rw [π_of_ne h.1 h.2] at ht
    cases ht
  · intro h
    by_cases hs : q = (xop X G k).s
    · exact ⟨_, by rw [π, dite_eq_left hs]⟩
    · have hf : q = (xop X G k).f := h.resolve_left hs
      exact ⟨_, by rw [π, dite_eq_right hs, dite_eq_left hf]⟩

theorem π_eq_inr {k : Fin G.nPE} {q : (xop X G k).S}
    {y : Σ k : Fin G.nPE, {q : (xop X G k).S // q ≠ (xop X G k).s ∧ q ≠ (xop X G k).f}}
    (h : π k q = .inr y) :
    ∃ (hs : q ≠ (xop X G k).s) (hf : q ≠ (xop X G k).f), y = ⟨k, q, hs, hf⟩ := by
  by_cases hs : q = (xop X G k).s
  · rw [π, dite_eq_left hs] at h
    cases h
  by_cases hf : q = (xop X G k).f
  · rw [π, dite_eq_right hs, dite_eq_left hf] at h
    cases h
  rw [π_of_ne hs hf] at h
  exact ⟨hs, hf, (Sum.inr.inj h).symm⟩

theorem π_fst {k : Fin G.nPE} {q : (xop X G k).S}
    {y : Σ k : Fin G.nPE, {q : (xop X G k).S // q ≠ (xop X G k).s ∧ q ≠ (xop X G k).f}}
    (h : π k q = .inr y) : y.1 = k := by
  obtain ⟨_, _, rfl⟩ := π_eq_inr h
  rfl

/-- `π_e` is injective on the states it sends to expanded states -/
theorem π_inj {k : Fin G.nPE} {q₁ q₂ : (xop X G k).S}
    {y : Σ k : Fin G.nPE, {q : (xop X G k).S // q ≠ (xop X G k).s ∧ q ≠ (xop X G k).f}}
    (h₁ : π k q₁ = .inr y) (h₂ : π k q₂ = .inr y) : q₁ = q₂ := by
  obtain ⟨_, _, rfl⟩ := π_eq_inr h₁
  obtain ⟨_, _, h⟩ := π_eq_inr h₂
  exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)

/-- `π_e` restricted to the states other than `op_e^s`, `op_e^f` is injective (CW23, after
Definition 8.2) -/
theorem π_injOn {k : Fin G.nPE} {q₁ q₂ : (xop X G k).S} (hs₁ : q₁ ≠ (xop X G k).s)
    (hf₁ : q₁ ≠ (xop X G k).f) (h : π k q₁ = π k q₂) : q₁ = q₂ :=
  π_inj (π_of_ne hs₁ hf₁) (h.symm.trans (π_of_ne hs₁ hf₁))

/-- two pasted copies meet only in proper states: `G'_{e₁} ∩ G'_{e₂} ⊆ S_G` for distinct edges of
positive degree (CW23, after Definition 8.2) -/
theorem range_π_inter {k k' : Fin G.nPE} (hk : k ≠ k') {q : (xop X G k).S}
    {q' : (xop X G k').S} (h : π k q = π k' q') : ∃ t, π k q = .inl t := by
  rcases hq : π k q with t | y
  · exact ⟨t, rfl⟩
  · rw [hq] at h
    exact (hk ((π_fst hq).symm.trans (π_fst h.symm))).elim

variable (R : IntRen X G)

/-- the proper edges of `G^exp` (CW23, Definition 8.2): the edges of degree `0` of `G`, with their
actions read over `H^exp_G` -/
noncomputable def properE : Set (Edge0 (hw R) (St X G)) :=
  (fun p : S × S × SGAction G.H.toSG =>
      (⟨.inl p.1, .inl p.2.1, .inl ((liftR R).act p.2.2)⟩ : Edge0 (hw R) (St X G))) ''
    {p | (⟨p.1, p.2.1, .inl p.2.2⟩ : Edge O d G.H S) ∈ G.E}

/-- the edge of `G^exp` pasted from the edge `x` of `op_e^exp`, with the action renamed by `μ_e` -/
noncomputable def expEdge (k : Fin G.nPE) (x : Edge0 (xop X G k).G.H (xop X G k).S) :
    Edge0 (hw R) (St X G) :=
  ⟨π k x.tail, π k x.head, .inl ((ren R k).act (lab0 x.lab))⟩

/-- the expanded edges of the `k`-th edge of positive degree: the edges of `G'_e` -/
noncomputable def expE (k : Fin G.nPE) : Set (Edge0 (hw R) (St X G)) :=
  expEdge R k '' (xop X G k).G.E

/-- **The expansion** `G^exp = EXP^{n+1}_G(G)` (CW23, Definition 8.2): the S-graph of degree `0`
over `H^exp_G` whose edges are the proper edges and the pasted copies of the S-graphs of the
expanded operations of the edges of positive degree -/
noncomputable def graph : Graph0 ι α (St X G) where
  H := hw R
  INST := ∅
  finite_INST := Set.finite_empty
  finite_S := inferInstance
  E := properE R ∪ ⋃ k, expE R k
  finite_E := by
    refine Set.Finite.union (Set.Finite.image _ ?_)
      (Set.finite_iUnion fun k => Set.Finite.image _ (xop X G k).G.finite_E)
    refine G.finite_E.preimage ?_
    rintro ⟨t, h, a⟩ - ⟨t', h', a'⟩ - he
    simp only [Edge.mk.injEq, Sum.inl.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rfl
  inst_mem _ _ a _ := a.inst.obj.elim
  val_sub _ hx := hx.elim
  hw_le _ _ a _ := a.inst.obj.elim
  inv_mem := by
    rintro e' (⟨⟨t, h, a⟩, he, rfl⟩ | he') b hb
    · have hb' : b = (liftR R).act a := (Sum.inl.inj hb).symm
      subst hb'
      refine .inl ⟨(h, t, a.inv), G.inv_mem _ he a rfl, ?_⟩
      show (⟨.inl h, .inl t, .inl ((liftR R).act a.inv)⟩ : Edge0 (hw R) (St X G)) =
        ⟨.inl h, .inl t, .inl ((liftR R).act a).inv⟩
      rw [HW.Ren.act_inv]
    · obtain ⟨k, he'⟩ := Set.mem_iUnion.1 he'
      obtain ⟨⟨xt, xh, xl⟩, hx, rfl⟩ := he'
      rcases xl with c | c
      · have hb' : b = (ren R k).act c := (Sum.inl.inj hb).symm
        subst hb'
        refine .inr (Set.mem_iUnion.2
          ⟨k, ⟨xh, xt, .inl c.inv⟩, (xop X G k).G.inv_mem _ hx c rfl, ?_⟩)
        show (⟨π k xh, π k xt, .inl ((ren R k).act c.inv)⟩ : Edge0 (hw R) (St X G)) =
          ⟨π k xh, π k xt, .inl ((ren R k).act c).inv⟩
        rw [HW.Ren.act_inv]
      · exact c.inst.obj.elim
  disjoint _ hx := hx.elim
  immVar _ hx := hx.elim

theorem graph_H : (graph R).H = hw R := rfl

/-- the edges of `G^exp` are the proper edges and the expanded edges (CW23, after
Definition 8.2) -/
theorem mem_E_iff {e' : Edge0 (hw R) (St X G)} :
    e' ∈ (graph R).E ↔ (∃ t h a, (⟨t, h, .inl a⟩ : Edge O d G.H S) ∈ G.E ∧
      e' = ⟨.inl t, .inl h, .inl ((liftR R).act a)⟩) ∨
      ∃ k, ∃ x ∈ (xop X G k).G.E, e' = expEdge R k x := by
  constructor
  · rintro (⟨⟨t, h, a⟩, he, rfl⟩ | he)
    · exact .inl ⟨t, h, a, he, rfl⟩
    · obtain ⟨k, x, hx, rfl⟩ := Set.mem_iUnion.1 he
      exact .inr ⟨k, x, hx, rfl⟩
  · rintro (⟨t, h, a, he, rfl⟩ | ⟨k, x, hx, rfl⟩)
    · exact .inl ⟨(t, h, a), he, rfl⟩
    · exact .inr (Set.mem_iUnion.2 ⟨k, x, hx, rfl⟩)

/-- an edge of `G^exp` with an expanded state of `e` as an endpoint is an expanded edge of `e` -/
theorem edge_of_inr {e' : Edge0 (hw R) (St X G)} (he : e' ∈ (graph R).E) {k : Fin G.nPE}
    {q : {q : (xop X G k).S // q ≠ (xop X G k).s ∧ q ≠ (xop X G k).f}}
    (h : e'.tail = .inr ⟨k, q⟩ ∨ e'.head = .inr ⟨k, q⟩) :
    ∃ x ∈ (xop X G k).G.E, e' = expEdge R k x := by
  rcases (mem_E_iff R).1 he with ⟨t, h', a, -, rfl⟩ | ⟨k', x, hx, rfl⟩
  · rcases h with h | h <;> cases h
  · have hk : k' = k := by
      rcases h with h | h
      · exact (π_fst h).symm
      · exact (π_fst h).symm
    subst hk
    exact ⟨x, hx, rfl⟩

end Expand

end SStar
namespace SStar

namespace Expand

variable {ι α : Type u} {O : Type v} {d : O → Iface ι α} {X : ExpOps O d} {S : Type}
  {G : Graph O d S} (R : IntRen X G)

/-- **Lemma 8.3** (CW23). Let `e'₁, …, e'_m` (`m ≥ 1`) be a path of `G^exp` through the states
`st 0, …, st m` whose edges are expanded edges of the `k`-th edge `e` of positive degree and whose
inner states are expanded states. Then there is a path `e₁, …, e_m` of `op_e^exp` through states
`q 0, …, q m` with `π_e(q j) = st j` and `e'_j = π_e(e_j)` (same label, read through `μ_e`), whose
inner states are neither `op_e^s` nor `op_e^f`; its first (last) state is `op_e^s` or `op_e^f`
iff `st 0` (`st m`) is a proper state. -/
theorem lemma_8_3 (k : Fin G.nPE) {m : ℕ} (hm : 0 < m) (st : Fin (m + 1) → St X G)
    (es : Fin m → Edge0 (hw R) (St X G))
    (hes : ∀ j, es j ∈ expE R k ∧ (es j).tail = st j.castSucc ∧ (es j).head = st j.succ)
    (hin : ∀ j : Fin (m + 1), j ≠ 0 → j ≠ Fin.last m → ∀ t, st j ≠ .inl t) :
    ∃ (q : Fin (m + 1) → (xop X G k).S) (xs : Fin m → Edge0 (xop X G k).G.H (xop X G k).S),
      (∀ j, π k (q j) = st j) ∧
      (∀ j, xs j ∈ (xop X G k).G.E ∧ (xs j).tail = q j.castSucc ∧ (xs j).head = q j.succ ∧
        es j = expEdge R k (xs j)) ∧
      (∀ j : Fin (m + 1), j ≠ 0 → j ≠ Fin.last m →
        q j ≠ (xop X G k).s ∧ q j ≠ (xop X G k).f) ∧
      ((∃ t, st 0 = .inl t) ↔ (q 0 = (xop X G k).s ∨ q 0 = (xop X G k).f)) ∧
      ((∃ t, st (Fin.last m) = .inl t) ↔
        (q (Fin.last m) = (xop X G k).s ∨ q (Fin.last m) = (xop X G k).f)) := by
  have hex : ∀ j, ∃ x ∈ (xop X G k).G.E, expEdge R k x = es j := fun j => (hes j).1
  choose xs hxs hxe using hex
  have hT : ∀ j, π k (xs j).tail = st j.castSucc := fun j =>
    (congrArg Edge.tail (hxe j)).trans (hes j).2.1
  have hH : ∀ j, π k (xs j).head = st j.succ := fun j =>
    (congrArg Edge.head (hxe j)).trans (hes j).2.2
  obtain ⟨q, hq₁, hq₂⟩ : ∃ q : Fin (m + 1) → (xop X G k).S,
      (∀ (j : Fin (m + 1)) (h : (j : ℕ) < m), q j = (xs ⟨j, h⟩).tail) ∧
      ∀ j : Fin (m + 1), ¬ (j : ℕ) < m → q j = (xs ⟨m - 1, by omega⟩).head :=
    ⟨fun j => if h : (j : ℕ) < m then (xs ⟨j, h⟩).tail else (xs ⟨m - 1, by omega⟩).head,
      fun _ h => dite_eq_left h, fun _ h => dite_eq_right h⟩
  have hq : ∀ j, π k (q j) = st j := by
    intro j
    have hj := j.isLt
    by_cases h : (j : ℕ) < m
    · rw [hq₁ j h, hT]
      exact congrArg st (Fin.ext rfl)
    · rw [hq₂ j h, hH]
      exact congrArg st (Fin.ext (show m - 1 + 1 = (j : ℕ) by omega))
  have hinner : ∀ j : Fin (m + 1), j ≠ 0 → j ≠ Fin.last m → ∃ y, st j = .inr y := by
    intro j h0 hl
    rcases hst : st j with t | y
    · exact (hin j h0 hl t hst).elim
    · exact ⟨y, rfl⟩
  have hnot : ∀ j : Fin (m + 1), j ≠ 0 → j ≠ Fin.last m →
      q j ≠ (xop X G k).s ∧ q j ≠ (xop X G k).f := by
    intro j h0 hl
    obtain ⟨y, hy⟩ := hinner j h0 hl
    have hny : ¬ ∃ t, π k (q j) = .inl t := by
      rintro ⟨t, ht⟩
      rw [hq j, hy] at ht
      cases ht
    rw [π_eq_inl_iff] at hny
    exact ⟨fun h => hny (.inl h), fun h => hny (.inr h)⟩
  refine ⟨q, xs, hq, fun j => ⟨hxs j, (hq₁ j.castSucc j.2).symm, ?_, (hxe j).symm⟩, hnot, ?_, ?_⟩
  · have hj := j.isLt
    by_cases h : (j : ℕ) + 1 < m
    · rw [hq₁ j.succ h]
      have hnel : j.succ ≠ Fin.last m := by
        intro e
        have := congrArg Fin.val e
        simp only [Fin.val_succ, Fin.val_last] at this
        omega
      obtain ⟨y, hy⟩ := hinner j.succ (Fin.succ_ne_zero j) hnel
      refine π_inj ((hH j).trans hy) ?_
      rw [hT]
      exact (congrArg st (Fin.ext rfl)).trans hy
    · rw [hq₂ j.succ h]
      exact congrArg (fun i => (xs i).head) (Fin.ext (show (j : ℕ) = m - 1 by omega))
  · rw [← hq 0]
    exact π_eq_inl_iff
  · rw [← hq (Fin.last m)]
    exact π_eq_inl_iff

/-- an edge of `op_e^exp` gives a step of `G^exp` between the pasted states -/
theorem fAdj_expEdge {k : Fin G.nPE} {x : Edge0 (xop X G k).G.H (xop X G k).S}
    (hx : x ∈ (xop X G k).G.E) : (graph R).FAdj (π k x.tail) (π k x.head) :=
  ⟨⟨expEdge R k x, false⟩, ⟨(mem_E_iff R).2 (.inr ⟨k, x, hx, rfl⟩),
    fun h => absurd h Bool.false_ne_true⟩, rfl, rfl⟩

/-- the pasting `π_e` maps paths of `op_e^exp` to paths of `G^exp` -/
theorem reflTransGen_π {k : Fin G.nPE} {a b : (xop X G k).S}
    (h : Relation.ReflTransGen (xop X G k).G.FAdj a b) :
    Relation.ReflTransGen (graph R).FAdj (π k a) (π k b) := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    obtain ⟨x, ⟨hx, hr⟩, ht, hh⟩ := hbc
    have hrev : x.rev = false := by
      cases hx' : x.rev
      · rfl
      · obtain ⟨c', -⟩ := hr hx'
        exact c'.inst.obj.elim
    have ht' : x.e.tail = b := by simpa [FEdge.tail, hrev] using ht
    have hh' : x.e.head = c := by simpa [FEdge.head, hrev] using hh
    refine ih.tail ?_
    rw [← ht', ← hh']
    exact fAdj_expEdge R hx

/-- with the pasting of `op_e^s`, `op_e^f` onto the tail and head of `e`, the tail and the head of
an edge `e` of positive degree are joined in `G^exp` -/
theorem reflTransGen_pe (hsf : ∀ k, (xop X G k).s ≠ (xop X G k).f ∨ G.peT k = G.peH k)
    (k : Fin G.nPE) : Relation.ReflTransGen (graph R).FAdj (.inl (G.peT k)) (.inl (G.peH k)) := by
  obtain ⟨N, es, hp⟩ := (xop X G k).connected (xop X G k).s (xop X G k).f
  have := reflTransGen_π R (Graph.reflTransGen_of_isFPath _ hp)
  rwa [π_s, π_f (hsf k)] at this

/-- a step of `G` (an edge, or the formal inverse of an edge of positive degree) joins the
corresponding proper states of `G^exp` -/
theorem reflTransGen_of_fAdj (hsf : ∀ k, (xop X G k).s ≠ (xop X G k).f ∨ G.peT k = G.peH k)
    {a b : S} (h : G.FAdj a b) : Relation.ReflTransGen (graph R).FAdj (.inl a) (.inl b) := by
  obtain ⟨⟨⟨t, h, l⟩, rev⟩, ⟨hx, hr⟩, ht, hh⟩ := h
  rcases l with c | c
  · have hrev : rev = false := by
      cases rev
      · rfl
      · obtain ⟨_, hc⟩ := hr rfl
        cases hc
    subst hrev
    have ht' : t = a := ht
    have hh' : h = b := hh
    subst ht' hh'
    exact .single ⟨⟨⟨.inl t, .inl h, .inl ((liftR R).act c)⟩, false⟩,
      ⟨(mem_E_iff R).2 (.inl ⟨t, h, c, hx, rfl⟩), fun h => absurd h Bool.false_ne_true⟩, rfl, rfl⟩
  · obtain ⟨k, hkt, hkh, -⟩ := G.exists_pe hx
    have hk := reflTransGen_pe R hsf k
    rw [hkt, hkh] at hk
    cases rev
    · have ht' : t = a := ht
      have hh' : h = b := hh
      subst ht' hh'
      exact hk
    · have ht' : h = a := ht
      have hh' : t = b := hh
      subst ht' hh'
      exact Graph.reflTransGen_symm _ hk

theorem reflTransGen_inl (hsf : ∀ k, (xop X G k).s ≠ (xop X G k).f ∨ G.peT k = G.peH k)
    {a b : S} (h : Relation.ReflTransGen G.FAdj a b) :
    Relation.ReflTransGen (graph R).FAdj (.inl a) (.inl b) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.trans (reflTransGen_of_fAdj R hsf hbc)

/-- **Connectedness of the expansion** (the connectedness part of CW23, Lemma 8.5): if `G` is
connected, so is `G^exp`, provided `op_e^s ≠ op_e^f` for every edge `e` of positive degree that is
not a loop (otherwise the paper's pasting identifies two states of `G`) -/
theorem connected (hG : G.Connected)
    (hsf : ∀ k, (xop X G k).s ≠ (xop X G k).f ∨ G.peT k = G.peH k) : (graph R).Connected := by
  have hp : ∀ z : St X G, ∃ t, Relation.ReflTransGen (graph R).FAdj (.inl t) z := by
    rintro (t | ⟨k, q, hqs, hqf⟩)
    · exact ⟨t, .refl⟩
    · obtain ⟨N, es, hpth⟩ := (xop X G k).connected (xop X G k).s q
      refine ⟨G.peT k, ?_⟩
      have := reflTransGen_π R (Graph.reflTransGen_of_isFPath _ hpth)
      rwa [π_s, π_of_ne hqs hqf] at this
  intro z₁ z₂
  obtain ⟨t₁, h₁⟩ := hp z₁
  obtain ⟨t₂, h₂⟩ := hp z₂
  obtain ⟨N, es, hpth⟩ := hG t₁ t₂
  exact (graph R).exists_isFPath ((Graph.reflTransGen_symm _ h₁).trans
    ((reflTransGen_inl R hsf (Graph.reflTransGen_of_isFPath _ hpth)).trans h₂))

end Expand

end SStar
namespace SStar

namespace Expand

variable {ι α : Type u} {O : Type v} {d : O → Iface ι α} {X : ExpOps O d}

/-- the invisible tapes are not tapes of `G` -/
theorem not_mem_of_mem_inv {S : Type} {G : Graph O d S} (R : IntRen X G) {i : ι}
    (hi : i ∈ inv R) : i ∉ G.H.I := by
  obtain ⟨k, j, hj, rfl⟩ := Set.mem_iUnion.1 hi
  exact R.not_mem k j hj

/-- the tapes of `op^exp` (CW23, Definition 8.4): the external and value tapes of `op` are tapes
of `H^exp_op`, and the internal tapes of `op^exp` are `I^int_op ⊔ I^inv_op` -/
theorem tapes_exp (op : Op O d) (R : IntRen X op.G) :
    op.ext ⊆ (hw R).I ∧ op.val ⊆ (hw R).I ∧ ∀ i,
      (i ∈ (hw R).I ∧ i ∉ op.ext ∧ i ∉ op.val) ↔
        (i ∈ op.G.H.I ∧ i ∉ op.ext ∧ i ∉ op.val) ∨ i ∈ inv R := by
  refine ⟨op.ext_sub.trans (hw_le R).1, op.val_sub.trans (hw_le R).1, fun i => ?_⟩
  constructor
  · rintro ⟨hi, he, hv⟩
    rcases (mem_hw_I R).1 hi with hi | ⟨k, j, hj, rfl⟩
    · exact .inl ⟨hi, he, hv⟩
    · exact .inr (Set.mem_iUnion.2 ⟨k, j, hj, rfl⟩)
  · rintro (⟨hi, he, hv⟩ | hi)
    · exact ⟨(hw_le R).1 hi, he, hv⟩
    · have hn := not_mem_of_mem_inv R hi
      obtain ⟨k, j, hj, rfl⟩ := Set.mem_iUnion.1 hi
      exact ⟨μ_mem_hw R hj, fun h => hn (op.ext_sub h), fun h => hn (op.val_sub h)⟩

end Expand

end SStar
namespace SStar

namespace Expand

variable {ι α : Type u} {O : Type v} {d : O → Iface ι α}

/-- Internal tape renaming maps exist when there are infinitely many tape names (CW23 takes the
tapes from the infinite set `I*`). -/
theorem IntRen.nonempty [Infinite ι] (X : ExpOps O d) {S : Type} (G : Graph O d S) :
    Nonempty (IntRen X G) := by
  classical
  have hinf : (Set.univ \ (G.H.I : Set ι)).Infinite := Set.infinite_univ.sdiff G.H.I.finite_toSet
  have := hinf.to_subtype
  have : ∀ k, Finite (Iint X G k) := fun k => (Iint_finite X G k).to_subtype
  let f : (Σ k : Fin G.nPE, Iint X G k) ↪ ↥(Set.univ \ (G.H.I : Set ι)) :=
    (Finite.equivFin _).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding _))
  have hf : ∀ k j (hj : j ∈ Iint X G k) k' j' (hj' : j' ∈ Iint X G k'),
      (f ⟨k, j, hj⟩ : ι) = f ⟨k', j', hj'⟩ → k = k' ∧ j = j' := by
    intro k j hj k' j' hj' h
    have := f.injective (Subtype.ext h)
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 this
    exact ⟨rfl, congrArg Subtype.val (eq_of_heq h2)⟩
  refine ⟨⟨fun k j => if hj : j ∈ Iint X G k then (f ⟨k, j, hj⟩ : ι) else j, ?_, ?_, ?_⟩⟩
  · intro k j₁ h₁ j₂ h₂ h
    have h' : (f ⟨k, j₁, h₁⟩ : ι) = f ⟨k, j₂, h₂⟩ := by simpa [h₁, h₂] using h
    exact (hf k j₁ h₁ k j₂ h₂ h').2
  · intro k j hj h
    have h' : (f ⟨k, j, hj⟩ : ι) ∈ G.H.I := by simpa [hj] using h
    exact (f ⟨k, j, hj⟩).2.2 h'
  · intro k k' j hj j' hj' h
    have h' : (f ⟨k, j, hj⟩ : ι) = f ⟨k', j', hj'⟩ := by simpa [hj, hj'] using h
    exact (hf k j hj k' j' hj' h').1

end Expand

end SStar
end SMachineEmulation
