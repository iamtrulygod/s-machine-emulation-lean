/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.Fragment
import SMachineEmulation.SGraph.Operation

/-!
# S*-graphs and objects of higher degree (CW23, Section 6, Definitions 6.1–6.5)

Chornomaz–Wagner (arXiv:2304.07603), Section 6. The paper fixes a universal index set `I*` and a
universal alphabet; here they are type parameters `ι` and `α`, and hardwares are the elements of
`HW ι α` (Section 3, `SGraph/Fragment.lean`).

## Encoding of the hierarchy

The paper defines instances, actions, S-graphs, operations and objects of degree `n` by a joint
recursion on `n`. Here one step of the recursion is a family of structures parameterized by a type
`O` of *available objects* (the objects of lower degree) and a map `d : O → Iface ι α` that returns
what the next degree uses of such an object (`Iface`: value tapes, operations, their hardwares,
external and immutable tapes):

* `Inst O d` (Definition 6.1), `PAct O d` (Definition 6.2, actions of positive degree; actions of
  degree `0` are the `SGAction`s over the hardware), `Graph O d S` (Definition 6.3),
  `Op O d` (Definition 6.4), `Obj O d` (Definition 6.5), and `Obj.iface`.

The levels are then defined by recursion on `n` (`Avail`): `Avail 0` is the type of objects of
degree `0` (objects over `O = PEmpty`, which have no instances and only actions of degree `0`), and
`Avail (n + 1)` is the disjoint union of `Avail n` and the objects built from instances of objects
of `Avail n`. Thus `Avail n` is the paper's `OBJ'_n` (objects of degree at most `n`), and
`Obj (Avail n).1 (Avail n).2` the objects of degree at most `n + 1` (`OBJ'`).

Differences from the paper:

* Degrees are cumulative: the paper's requirement that an S-graph of degree `n + 1` has an instance
  of degree exactly `n` (and that an object of degree `n + 1` has an operation of degree exactly
  `n + 1`) only serves to define the exact degree and is not imposed; an object of `Avail n` has
  degree at most `n`.
* Renaming maps are functions `ι → ι` that are injective on their domain and the identity outside
  it, so that an instance is determined by its object and the values of its renaming map.
* The paper says that the action `(inst, op, ν)` is over the hardware `H_op`. Condition (3) of
  Definition 6.3 and the alphabets computed in Example 6.6 use the hardware of `op` renamed by the
  value and external tape renaming maps; `PAct.HWLE` is `H_act ≤ H` for this renamed hardware.
* Immutable tapes of operations of positive degree are, as in the paper, an arbitrary subset of the
  external tapes for now (`Op.imm`); Section 7 (Definition 7.13) defines them. For operations of
  degree `0` the field `imm` is also data here.
* `Graph.Connected` asks that any two states are joined by a flattened path (the underlying directed
  graph is weakly connected); for S-graphs of degree `0` this is the strong connectivity of
  Definition 5.1.
-/

namespace SMachineEmulation

open FreeGroup

universe u v

namespace HW

variable {ι : Type u} {α : Type u}

/-- `H` as an S-graph hardware with index type `H.I` -/
def toSG (H : HW ι α) : SGHardware α H.I where
  A i := (H.A i : Set α)
  finite_I := inferInstance
  finite_A i := (H.A i).finite_toSet

end HW

namespace SStar

variable {ι : Type u} {α : Type u}

/-- What the definitions of the next degree use from an object: its value tapes, the number of
operations, and for each operation its hardware, its external tapes and its immutable external
tapes. -/
structure Iface (ι α : Type u) where
  /-- the value tapes `I^val_Obj` -/
  val : Finset ι
  /-- the number of operations -/
  k : ℕ
  /-- the hardware `H_op` of each operation -/
  hw : Fin k → HW ι α
  /-- the external tapes `I^ext_op` -/
  ext : Fin k → Finset ι
  /-- the immutable external tapes -/
  imm : Fin k → Finset ι
  imm_sub : ∀ m, imm m ⊆ ext m

section Step

variable (O : Type v) (d : O → Iface ι α)

/-- An *instance* `inst = (Obj, μ)` (CW23, Definition 6.1): an available object and a value tape
renaming map `μ = μ^val_inst`, injective on `I^val_Obj` (and the identity elsewhere). -/
@[ext]
structure Inst where
  /-- the object -/
  obj : O
  /-- the value tape renaming map -/
  μ : ι → ι
  injOn : Set.InjOn μ (d obj).val
  eq_self : ∀ i ∉ (d obj).val, μ i = i

variable {O d}

/-- `I^val_inst`, the image of the value tape renaming map -/
def Inst.val (x : Inst O d) : Set ι := x.μ '' (d x.obj).val

variable (O d)

/-- An *action of positive degree* `act = (inst, op, ν)` (CW23, Definition 6.2): an instance, an
operation of its object, and an external tape renaming map `ν = μ^ext_act`, injective on `I^ext_op`
(and the identity elsewhere), whose image is disjoint from `I^val_inst`. -/
structure PAct where
  /-- the instance -/
  inst : Inst O d
  /-- the operation -/
  op : Fin (d inst.obj).k
  /-- the external tape renaming map -/
  ν : ι → ι
  injOn : Set.InjOn ν ((d inst.obj).ext op)
  eq_self : ∀ i ∉ (d inst.obj).ext op, ν i = i
  disjoint : Disjoint (ν '' ((d inst.obj).ext op : Set ι)) inst.val

namespace PAct

variable {O d} (a : PAct O d)

/-- `I^ext_act`, the image of the external tape renaming map -/
def ext : Set ι := a.ν '' ((d a.inst.obj).ext a.op : Set ι)

/-- `act` mentions `i` (CW23, Section 6): `i ∈ I^val_inst ⊔ I^ext_act` -/
def Mentions (i : ι) : Prop := i ∈ a.inst.val ∨ i ∈ a.ext

/-- `act` mentions `i` as a variable: `i ∈ I^ext_act` -/
def MentionsVar (i : ι) : Prop := i ∈ a.ext

/-- `act` mentions `i` as an immutable variable: `(μ^ext_act)⁻¹(i)` is immutable in `op` -/
def ImmVar (i : ι) : Prop := ∃ y ∈ (d a.inst.obj).imm a.op, a.ν y = i

/-- `H_act ≤ H`, where `H_act` is the hardware of `op` renamed by `μ^val_inst` and `μ^ext_act`:
the renamed value and external tapes lie in `H` and their alphabets are contained in those of
`H`. -/
def HWLE (H : HW ι α) : Prop :=
  (∀ x ∈ (d a.inst.obj).val,
      a.inst.μ x ∈ H.I ∧ ((d a.inst.obj).hw a.op).A x ⊆ H.A (a.inst.μ x)) ∧
    ∀ y ∈ (d a.inst.obj).ext a.op, a.ν y ∈ H.I ∧ ((d a.inst.obj).hw a.op).A y ⊆ H.A (a.ν y)

end PAct

/-! ### Actions of degree `0` over `H` -/

namespace Act0

variable {H : HW ι α} (a : SGAction H.toSG)

/-- an action of degree `0` mentions `i` (as a variable): a nontrivial fragment has index `i` -/
def Mentions (i : ι) : Prop := ∃ h : i ∈ H.I, a.Mentions ⟨i, h⟩

/-- an action of degree `0` mentions `i` as an immutable variable: every fragment with index `i` is
a guard or trivial, i.e. the transformation is trivial at `i` -/
def ImmVar (i : ι) : Prop := ∀ h : i ∈ H.I, a.tl ⟨i, h⟩ = 1 ∧ a.tr ⟨i, h⟩ = 1

/-- the fragment `[i = 1]` belongs to the action -/
def GuardOne (i : ι) : Prop := ∃ h : i ∈ H.I, a.g ⟨i, h⟩ = some 1

theorem mentions_inv {i : ι} : Mentions a.inv i ↔ Mentions a i :=
  exists_congr fun _ => SGAction.mentions_inv

theorem mentions_of_guardOne {i : ι} (h : GuardOne a i) : Mentions a i := by
  obtain ⟨hi, hg⟩ := h
  exact ⟨hi, SGAction.mentions_of_g hg⟩

end Act0

/-- the label of an edge of an S-graph of positive degree: an action of degree `0` over `H` or an
action of positive degree -/
abbrev Label (H : HW ι α) := SGAction H.toSG ⊕ PAct O d

namespace Label

variable {O d} {H : HW ι α}

/-- the label mentions `i` -/
def Mentions : Label O d H → ι → Prop
  | .inl a, i => Act0.Mentions a i
  | .inr a, i => a.Mentions i

/-- the label mentions `i` as a variable -/
def MentionsVar : Label O d H → ι → Prop
  | .inl a, i => Act0.Mentions a i
  | .inr a, i => a.MentionsVar i

/-- the label mentions `i` as an immutable variable -/
def ImmVar : Label O d H → ι → Prop
  | .inl a, i => Act0.ImmVar a i
  | .inr a, i => a.ImmVar i

end Label

/-- An edge `(s₁, s₂, act)` of an S-graph of arbitrary degree. -/
structure Edge (H : HW ι α) (S : Type) where
  /-- the tail -/
  tail : S
  /-- the head -/
  head : S
  /-- the label -/
  lab : Label O d H

/-- An *S-graph of degree `n + 1`* over `(H, INST)` (CW23, Definition 6.3), for available objects
`O` of degree at most `n`: a hardware, a finite set of instances, finitely many states, and a finite
set of edges labelled by actions of degree `0` over `H` or of positive degree, such that (1)–(6) of
the definition hold. -/
structure Graph (S : Type) where
  /-- the hardware -/
  H : HW ι α
  /-- the instances `INST_G` -/
  INST : Set (Inst O d)
  finite_INST : INST.Finite
  finite_S : Finite S
  /-- the edges -/
  E : Set (Edge O d H S)
  finite_E : E.Finite
  /-- (1) -/
  inst_mem : ∀ e ∈ E, ∀ a, e.lab = .inr a → a.inst ∈ INST
  /-- (2) -/
  val_sub : ∀ x ∈ INST, x.val ⊆ (H.I : Set ι)
  /-- (3) -/
  hw_le : ∀ e ∈ E, ∀ a, e.lab = .inr a → a.HWLE H
  /-- (4) -/
  inv_mem : ∀ e ∈ E, ∀ a, e.lab = .inl a → (⟨e.head, e.tail, .inl a.inv⟩ : Edge O d H S) ∈ E
  /-- (5) -/
  disjoint : ∀ x ∈ INST, ∀ y ∈ INST, x ≠ y → Disjoint x.val y.val
  /-- (6) -/
  immVar : ∀ x ∈ INST, ∀ e ∈ E, ∀ i ∈ x.val, e.lab.MentionsVar i → e.lab.ImmVar i

/-! ### Flattened paths -/

/-- An item of a flattened path (CW23, Definition 6.4): an edge (`rev = false`) or the formal
inverse of an edge (`rev = true`). -/
structure FEdge (H : HW ι α) (S : Type) where
  /-- the edge -/
  e : Edge O d H S
  /-- formal inverse -/
  rev : Bool

namespace FEdge

variable {O d} {H : HW ι α} {S : Type} (x : FEdge O d H S)

/-- the tail -/
def tail : S := if x.rev then x.e.head else x.e.tail

/-- the head -/
def head : S := if x.rev then x.e.tail else x.e.head

/-- the item mentions `i` (a formal inverse mentions `i` iff its edge does) -/
def Mentions (i : ι) : Prop := x.e.lab.Mentions i

/-- The inverse of an item: the inverse edge for an action of degree `0`, the formal inverse
(or the edge itself) for an action of positive degree. -/
def inv : FEdge O d H S :=
  match x.e.lab with
  | .inl a => ⟨⟨x.e.head, x.e.tail, .inl a.inv⟩, false⟩
  | .inr _ => ⟨x.e, !x.rev⟩

end FEdge

namespace Graph

variable {O d} {S : Type} (G : Graph O d S)

/-- an edge of `G`, or the formal inverse of an edge of `G` with an action of positive degree -/
def FValid (x : FEdge O d G.H S) : Prop := x.e ∈ G.E ∧ (x.rev = true → ∃ a, x.e.lab = .inr a)

/-- a *flattened path* from `s₁` to `s₂` (CW23, Definition 6.4) -/
def IsFPath {N : ℕ} (es : Fin N → FEdge O d G.H S) (s₁ s₂ : S) : Prop :=
  ∃ st : Fin (N + 1) → S, st 0 = s₁ ∧ st (Fin.last N) = s₂ ∧
    ∀ j, G.FValid (es j) ∧ (es j).tail = st j.castSucc ∧ (es j).head = st j.succ

theorem FValid.inv {x : FEdge O d G.H S} (h : G.FValid x) :
    G.FValid x.inv ∧ x.inv.tail = x.head ∧ x.inv.head = x.tail ∧
      (∀ i, x.inv.Mentions i ↔ x.Mentions i) := by
  obtain ⟨he, hr⟩ := h
  rcases hl : x.e.lab with a | a
  · have hrev : x.rev = false := by
      cases hx : x.rev
      · rfl
      · obtain ⟨b, hb⟩ := hr hx; rw [hl] at hb; cases hb
    simp only [FEdge.inv, hl]
    refine ⟨⟨G.inv_mem _ he a hl, by simp⟩, ?_, ?_, fun i => ?_⟩
    · simp [FEdge.tail, FEdge.head, hrev]
    · simp [FEdge.tail, FEdge.head, hrev]
    · simp only [FEdge.Mentions, Label.Mentions, hl]
      exact Act0.mentions_inv a
  · simp only [FEdge.inv, hl]
    refine ⟨⟨he, fun _ => ⟨a, hl⟩⟩, ?_, ?_, fun i => Iff.rfl⟩
    · cases hx : x.rev <;> simp [FEdge.tail, FEdge.head, hx]
    · cases hx : x.rev <;> simp [FEdge.tail, FEdge.head, hx]

/-- The inverse flattened path `ρ⁻¹ = e_N⁻¹, …, e₁⁻¹` is a flattened path (CW23, Definition 6.4). -/
theorem IsFPath.inv {N : ℕ} {es : Fin N → FEdge O d G.H S} {s₁ s₂ : S} (h : G.IsFPath es s₁ s₂) :
    G.IsFPath (fun j => (es j.rev).inv) s₂ s₁ := by
  obtain ⟨st, h0, hN, hes⟩ := h
  refine ⟨fun j => st j.rev, by simpa using hN, by simpa using h0, fun j => ?_⟩
  obtain ⟨hv, ht, hh⟩ := hes j.rev
  obtain ⟨hv', ht', hh', -⟩ := FValid.inv G hv
  refine ⟨hv', ?_, ?_⟩
  · rw [ht', hh]
    exact congrArg st (Fin.rev_castSucc j).symm
  · rw [hh', ht]
    exact congrArg st (Fin.rev_succ j).symm

/-- `G` is connected: any two states are joined by a flattened path. -/
def Connected : Prop := ∀ s₁ s₂ : S, ∃ N, ∃ es : Fin N → FEdge O d G.H S, G.IsFPath es s₁ s₂

/-- **Condition (O)** of CW23, Definition 6.4, for the internal tapes `internal` and the states `s`,
`f`: on every flattened path between states of `{s, f}` that mentions an internal tape `i`, there
are positions `l₁ ≤ l₂` labelled by actions of degree `0` with `[i = 1] ∈ e_{l₁}` and
`[i = 1] ∈ e_{l₂}⁻¹`, such that no item outside `[l₁, l₂]` mentions `i`. -/
def CondO (internal : ι → Prop) (s f : S) : Prop :=
  ∀ ⦃N : ℕ⦄ (es : Fin N → FEdge O d G.H S) ⦃s₁ s₂ : S⦄, (s₁ = s ∨ s₁ = f) → (s₂ = s ∨ s₂ = f) →
    G.IsFPath es s₁ s₂ → ∀ i, internal i → (∃ j, (es j).Mentions i) →
      ∃ l₁ l₂ : Fin N, l₁ ≤ l₂ ∧ (∃ a, (es l₁).e.lab = .inl a ∧ Act0.GuardOne a i) ∧
        (∃ a, (es l₂).e.lab = .inl a ∧ Act0.GuardOne a.inv i) ∧
        ∀ m, (m < l₁ ∨ l₂ < m) → ¬ (es m).Mentions i

/-- A criterion for condition (O): for each internal tape `i`, a set `R i` of states containing `s`
and `f` such that every item of a flattened path (an edge, or the formal inverse of an edge with an
action of positive degree) whose tail is in `R i` either carries an action of degree `0` with the
guard `[i = 1]`, or does not mention `i` and has its head in `R i`. -/
theorem condO_of_regions {internal : ι → Prop} {s f : S} (R : ι → Set S)
    (hs : ∀ i, internal i → s ∈ R i) (hf : ∀ i, internal i → f ∈ R i)
    (hR : ∀ i, internal i → ∀ x : FEdge O d G.H S, G.FValid x → x.tail ∈ R i →
      (∃ a, x.e.lab = .inl a ∧ Act0.GuardOne a i) ∨ (x.head ∈ R i ∧ ¬ x.Mentions i)) :
    G.CondO internal s f := by
  classical
  intro N es s₁ s₂ h₁ h₂ hp i hi hex
  obtain ⟨st, h0, hN, hes⟩ := hp
  have hs₁ : s₁ ∈ R i := by rcases h₁ with rfl | rfl; exacts [hs i hi, hf i hi]
  have hs₂ : s₂ ∈ R i := by rcases h₂ with rfl | rfl; exacts [hs i hi, hf i hi]
  have ment : ∀ x : FEdge O d G.H S, (∃ a, x.e.lab = .inl a ∧ Act0.GuardOne a i) → x.Mentions i := by
    rintro x ⟨a, ha, hg⟩
    simp only [FEdge.Mentions, ha, Label.Mentions]
    exact Act0.mentions_of_guardOne a hg
  let M : Finset (Fin N) := Finset.univ.filter fun j => (es j).Mentions i
  have hM : M.Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  have inM : ∀ j, j ∈ M → (es j).Mentions i := fun j hj => (Finset.mem_filter.1 hj).2
  have mkM : ∀ j, (es j).Mentions i → j ∈ M := fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
  have pre : ∀ k : Fin (N + 1), (∀ j : Fin N, j.castSucc < k → ¬ (es j).Mentions i) →
      st k ∈ R i := by
    intro k
    induction k using Fin.induction with
    | zero => intro _; rw [h0]; exact hs₁
    | succ j ih =>
      intro h
      have hj := h j (Fin.castSucc_lt_succ (i := j))
      have htail : (es j).tail ∈ R i := by
        rw [(hes j).2.1]
        exact ih fun j' hj' => h j' (lt_trans hj' (Fin.castSucc_lt_succ (i := j)))
      rcases hR i hi (es j) (hes j).1 htail with hg | ⟨hh, -⟩
      · exact absurd (ment _ hg) hj
      · rw [← (hes j).2.2]; exact hh
  have suf : ∀ k : Fin (N + 1), (∀ j : Fin N, k ≤ j.castSucc → ¬ (es j).Mentions i) →
      st k ∈ R i := by
    intro k
    induction k using Fin.reverseInduction with
    | last => intro _; rw [hN]; exact hs₂
    | cast j ih =>
      intro h
      have hj := h j le_rfl
      obtain ⟨hv', ht', hh', hm'⟩ := FValid.inv G (hes j).1
      have hhead : (es j).inv.tail ∈ R i := by
        rw [ht', (hes j).2.2]
        exact ih fun j' hj' => h j' (le_trans (Fin.castSucc_lt_succ (i := j)).le hj')
      rcases hR i hi _ hv' hhead with hg | ⟨ht, -⟩
      · exact absurd ((hm' i).1 (ment _ hg)) hj
      · rw [← (hes j).2.1, ← hh']; exact ht
  refine ⟨M.min' hM, M.max' hM, M.min'_le _ (M.max'_mem hM), ?_, ?_, ?_⟩
  · have hlm := inM _ (M.min'_mem hM)
    have htail : (es (M.min' hM)).tail ∈ R i := by
      rw [(hes _).2.1]
      refine pre _ fun j hj hmj => ?_
      exact absurd (Fin.castSucc_lt_castSucc_iff.1 hj) (not_lt.2 (M.min'_le j (mkM j hmj)))
    rcases hR i hi _ (hes _).1 htail with hg | ⟨-, hn⟩
    · exact hg
    · exact absurd hlm hn
  · have hlm := inM _ (M.max'_mem hM)
    obtain ⟨hv', ht', -, hm'⟩ := FValid.inv G (hes (M.max' hM)).1
    have hhead : (es (M.max' hM)).inv.tail ∈ R i := by
      rw [ht', (hes _).2.2]
      refine suf _ fun j hj hmj => ?_
      have := M.le_max' j (mkM j hmj)
      have hlt : M.max' hM < j := by
        rw [Fin.le_def] at hj this
        rw [Fin.lt_def]
        simp only [Fin.val_succ, Fin.val_castSucc] at hj
        omega
      exact absurd this (not_le.2 hlt)
    rcases hR i hi _ hv' hhead with ⟨b, hb, hg⟩ | ⟨-, hn⟩
    · rcases hl : (es (M.max' hM)).e.lab with a | a
      · refine ⟨a, rfl, ?_⟩
        simp only [FEdge.inv, hl] at hb
        cases hb
        exact hg
      · simp only [FEdge.inv, hl] at hb
        cases hb
    · exact absurd ((hm' i).2 hlm) hn
  · intro m hm hmi
    rcases hm with hm | hm
    · exact absurd (M.min'_le m (mkM m hmi)) (not_le.2 hm)
    · exact absurd (M.le_max' m (mkM m hmi)) (not_le.2 hm)

/-- one step along an edge or a formal inverse -/
def FAdj (s₁ s₂ : S) : Prop := ∃ x : FEdge O d G.H S, G.FValid x ∧ x.tail = s₁ ∧ x.head = s₂

theorem exists_isFPath {s₁ s₂ : S} (h : Relation.ReflTransGen G.FAdj s₁ s₂) :
    ∃ N, ∃ es : Fin N → FEdge O d G.H S, G.IsFPath es s₁ s₂ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun i => i.elim0, fun _ => s₂, rfl, rfl, fun j => j.elim0⟩
  | @head a b hadj _ ih =>
    obtain ⟨x, hx, ht, hh⟩ := hadj
    obtain ⟨N, es, st, h0, hN, hes⟩ := ih
    refine ⟨N + 1, (Fin.cons x es : Fin (N + 1) → FEdge O d G.H S),
      (Fin.cons a st : Fin (N + 2) → S), rfl, ?_, fun j => ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]; exact hN
    · cases j using Fin.cases with
      | zero =>
        refine ⟨hx, ht, ?_⟩
        rw [show (Fin.succ 0 : Fin (N + 2)) = (0 : Fin (N + 1)).succ from rfl, Fin.cons_succ, h0]
        exact hh
      | succ j =>
        rw [Fin.cons_succ, ← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact hes j

/-- `G` is connected if every state is reached from one state `s₀` by edges and formal
inverses. -/
theorem connected_of (s₀ : S) (h : ∀ t, Relation.ReflTransGen G.FAdj s₀ t) : G.Connected := by
  have hsymm : ∀ {a b : S}, Relation.ReflTransGen G.FAdj a b → Relation.ReflTransGen G.FAdj b a := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hbc ih =>
      obtain ⟨x, hx, ht, hh⟩ := hbc
      obtain ⟨hx', ht', hh', -⟩ := FValid.inv G hx
      exact Relation.ReflTransGen.head ⟨x.inv, hx', by rw [ht', hh], by rw [hh', ht]⟩ ih
  intro s₁ s₂
  exact G.exists_isFPath ((hsymm (h s₁)).trans (h s₂))

end Graph

/-! ### Building S-graphs from base edges -/

namespace Graph

variable {O d} {S : Type}

/-- The edges generated by base edges: every `(t, h, a)` of `B0` gives the edge `(t, h, a)` and its
inverse `(h, t, a⁻¹)`; every `(t, h, a)` of `B1` gives the edge `(t, h, a)`. -/
def buildE (H : HW ι α) (B0 : Set (S × S × SGAction H.toSG)) (B1 : Set (S × S × PAct O d)) :
    Set (Edge O d H S) :=
  (fun p => (⟨p.1, p.2.1, .inl p.2.2⟩ : Edge O d H S)) '' B0 ∪
    (fun p => (⟨p.2.1, p.1, .inl p.2.2.inv⟩ : Edge O d H S)) '' B0 ∪
    (fun p => (⟨p.1, p.2.1, .inr p.2.2⟩ : Edge O d H S)) '' B1

theorem act0_immVar_inv {H : HW ι α} {a : SGAction H.toSG} {i : ι} :
    Act0.ImmVar a.inv i ↔ Act0.ImmVar a i := by
  simp only [Act0.ImmVar, SGAction.inv_tl, SGAction.inv_tr, inv_eq_one]

/-- The S-graph with the edges `buildE H B0 B1`; conditions (1)–(6) of CW23, Definition 6.3 are
stated on the base edges, and (4) holds by construction. -/
def build [Finite S] (H : HW ι α) (INST : Set (Inst O d)) (hI : INST.Finite)
    (B0 : Set (S × S × SGAction H.toSG)) (B1 : Set (S × S × PAct O d)) (h0 : B0.Finite)
    (h1 : B1.Finite) (c1 : ∀ p ∈ B1, p.2.2.inst ∈ INST) (c2 : ∀ x ∈ INST, x.val ⊆ (H.I : Set ι))
    (c3 : ∀ p ∈ B1, p.2.2.HWLE H) (c5 : ∀ x ∈ INST, ∀ y ∈ INST, x ≠ y → Disjoint x.val y.val)
    (c6a : ∀ x ∈ INST, ∀ p ∈ B0, ∀ i ∈ x.val, Act0.Mentions p.2.2 i → Act0.ImmVar p.2.2 i)
    (c6b : ∀ x ∈ INST, ∀ p ∈ B1, ∀ i ∈ x.val, p.2.2.MentionsVar i → p.2.2.ImmVar i) :
    Graph O d S where
  H := H
  INST := INST
  finite_INST := hI
  finite_S := inferInstance
  E := buildE H B0 B1
  finite_E := ((h0.image _).union (h0.image _)).union (h1.image _)
  inst_mem := by
    rintro e ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) a ha
    · cases ha
    · cases ha
    · cases ha; exact c1 p hp
  val_sub := c2
  hw_le := by
    rintro e ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) a ha
    · cases ha
    · cases ha
    · cases ha; exact c3 p hp
  inv_mem := by
    rintro e ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) a ha
    · cases ha; exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
    · cases ha
      refine Or.inl (Or.inl ⟨p, hp, ?_⟩)
      simp
    · cases ha
  disjoint := c5
  immVar := by
    rintro x hx e ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) i hi hm
    · exact c6a x hx p hp i hi hm
    · exact act0_immVar_inv.2 (c6a x hx p hp i hi ((Act0.mentions_inv _).1 hm))
    · exact c6b x hx p hp i hi hm

/-- A criterion for condition (O) for `build`: for each internal tape `i` a set `R i` of states
containing `s` and `f`, such that a base edge of degree `0` leaving `R i` forwards (backwards) has
the guard `[i = 1]` (in its inverse), or does not mention `i` and stays in `R i`, and a base edge
of positive degree touching `R i` does not mention `i` and has both ends in `R i`. -/
theorem condO_build [Finite S] {H : HW ι α} {INST : Set (Inst O d)} {hI : INST.Finite}
    {B0 : Set (S × S × SGAction H.toSG)} {B1 : Set (S × S × PAct O d)} {h0 : B0.Finite}
    {h1 : B1.Finite} {c1 c2 c3 c5 c6a c6b} {internal : ι → Prop} {s f : S} (R : ι → Set S)
    (hs : ∀ i, internal i → s ∈ R i) (hf : ∀ i, internal i → f ∈ R i)
    (r0 : ∀ i, internal i → ∀ p ∈ B0, p.1 ∈ R i →
      Act0.GuardOne p.2.2 i ∨ (p.2.1 ∈ R i ∧ ¬ Act0.Mentions p.2.2 i))
    (r0' : ∀ i, internal i → ∀ p ∈ B0, p.2.1 ∈ R i →
      Act0.GuardOne p.2.2.inv i ∨ (p.1 ∈ R i ∧ ¬ Act0.Mentions p.2.2 i))
    (r1 : ∀ i, internal i → ∀ p ∈ B1, (p.1 ∈ R i ∨ p.2.1 ∈ R i) →
      ¬ p.2.2.Mentions i ∧ p.1 ∈ R i ∧ p.2.1 ∈ R i) :
    (build H INST hI B0 B1 h0 h1 c1 c2 c3 c5 c6a c6b).CondO internal s f := by
  refine condO_of_regions _ R hs hf fun i hi x hx ht => ?_
  obtain ⟨hE, hr⟩ := hx
  obtain ⟨e, rev⟩ := x
  rcases hE with ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
  · have hrev : rev = false := by
      cases rev
      · rfl
      · obtain ⟨a, ha⟩ := hr rfl; cases ha
    subst hrev
    rcases r0 i hi p hp ht with hg | ⟨hh, hm⟩
    · exact Or.inl ⟨_, rfl, hg⟩
    · exact Or.inr ⟨hh, hm⟩
  · have hrev : rev = false := by
      cases rev
      · rfl
      · obtain ⟨a, ha⟩ := hr rfl; cases ha
    subst hrev
    rcases r0' i hi p hp ht with hg | ⟨hh, hm⟩
    · exact Or.inl ⟨_, rfl, hg⟩
    · exact Or.inr ⟨hh, fun h => hm ((Act0.mentions_inv _).1 h)⟩
  · cases rev
    · obtain ⟨hm, -, hh⟩ := r1 i hi p hp (Or.inl ht)
      exact Or.inr ⟨hh, hm⟩
    · obtain ⟨hm, hh, -⟩ := r1 i hi p hp (Or.inr ht)
      exact Or.inr ⟨hh, hm⟩

theorem fAdj_build₀ [Finite S] {H : HW ι α} {INST : Set (Inst O d)} {hI : INST.Finite}
    {B0 : Set (S × S × SGAction H.toSG)} {B1 : Set (S × S × PAct O d)} {h0 : B0.Finite}
    {h1 : B1.Finite} {c1 c2 c3 c5 c6a c6b} {p : S × S × SGAction H.toSG} (hp : p ∈ B0) :
    (build H INST hI B0 B1 h0 h1 c1 c2 c3 c5 c6a c6b).FAdj p.1 p.2.1 :=
  ⟨⟨⟨p.1, p.2.1, .inl p.2.2⟩, false⟩, ⟨Or.inl (Or.inl ⟨p, hp, rfl⟩), nofun⟩, rfl, rfl⟩

theorem fAdj_build₁ [Finite S] {H : HW ι α} {INST : Set (Inst O d)} {hI : INST.Finite}
    {B0 : Set (S × S × SGAction H.toSG)} {B1 : Set (S × S × PAct O d)} {h0 : B0.Finite}
    {h1 : B1.Finite} {c1 c2 c3 c5 c6a c6b} {p : S × S × PAct O d} (hp : p ∈ B1) :
    (build H INST hI B0 B1 h0 h1 c1 c2 c3 c5 c6a c6b).FAdj p.1 p.2.1 :=
  ⟨⟨⟨p.1, p.2.1, .inr p.2.2⟩, false⟩, ⟨Or.inr ⟨p, hp, rfl⟩, nofun⟩, rfl, rfl⟩

theorem fAdj_build₁_rev [Finite S] {H : HW ι α} {INST : Set (Inst O d)} {hI : INST.Finite}
    {B0 : Set (S × S × SGAction H.toSG)} {B1 : Set (S × S × PAct O d)} {h0 : B0.Finite}
    {h1 : B1.Finite} {c1 c2 c3 c5 c6a c6b} {p : S × S × PAct O d} (hp : p ∈ B1) :
    (build H INST hI B0 B1 h0 h1 c1 c2 c3 c5 c6a c6b).FAdj p.2.1 p.1 :=
  ⟨⟨⟨p.1, p.2.1, .inr p.2.2⟩, true⟩, ⟨Or.inr ⟨p, hp, rfl⟩, fun _ => ⟨_, rfl⟩⟩, rfl, rfl⟩

end Graph

/-- An *operation of degree `n + 1`* (CW23, Definition 6.4): a connected S-graph of degree `n + 1`
with a partition of its tapes into external, value and internal tapes (`I^int` is the rest of `I`),
states `s`, `f`, condition (O), and `I^val_inst ⊆ I^val ⊔ I^int` for every instance; `imm` is the
set of immutable external tapes, an arbitrary subset of `I^ext` in this section. -/
structure Op where
  /-- the states -/
  S : Type
  /-- the S-graph -/
  G : Graph O d S
  /-- the external tapes -/
  ext : Finset ι
  /-- the value tapes -/
  val : Finset ι
  ext_sub : ext ⊆ G.H.I
  val_sub : val ⊆ G.H.I
  disjoint : Disjoint ext val
  /-- the starting state -/
  s : S
  /-- the finishing state -/
  f : S
  connected : G.Connected
  condO : G.CondO (fun i => i ∈ G.H.I ∧ i ∉ ext ∧ i ∉ val) s f
  inst_val : ∀ x ∈ G.INST, ∀ i ∈ x.val, i ∈ val ∨ (i ∉ ext ∧ i ∉ val)
  /-- the immutable external tapes -/
  imm : Finset ι
  imm_sub : imm ⊆ ext

/-- An *object of degree `n + 1`* `Obj = (I^val, INST, op₁, …, op_k)` (CW23, Definition 6.5):
operations with the same instances and the same value tapes, with equal alphabets on the value
tapes. -/
structure Obj where
  /-- the value tapes -/
  val : Finset ι
  /-- the instances -/
  INST : Set (Inst O d)
  /-- the number of operations -/
  k : ℕ
  k_pos : 0 < k
  /-- the operations -/
  op : Fin k → Op O d
  INST_eq : ∀ j, (op j).G.INST = INST
  val_eq : ∀ j, (op j).val = val
  A_eq : ∀ j j', ∀ i ∈ val, (op j).G.H.A i = (op j').G.H.A i

variable {O d}

/-- the interface of an object, used by the next degree -/
def Obj.iface (X : Obj O d) : Iface ι α where
  val := X.val
  k := X.k
  hw m := (X.op m).G.H
  ext m := (X.op m).ext
  imm m := (X.op m).imm
  imm_sub m := (X.op m).imm_sub

/-- A *proper operation*: an object with one operation and no value tapes. -/
def Obj.IsProper (X : Obj O d) : Prop := X.k = 1 ∧ X.val = ∅

/-- the object consisting of a single operation -/
def Obj.single (X : Op O d) : Obj O d where
  val := X.val
  INST := X.G.INST
  k := 1
  k_pos := Nat.one_pos
  op _ := X
  INST_eq _ := rfl
  val_eq _ := rfl
  A_eq _ _ _ _ := rfl

theorem Obj.single_isProper_iff (X : Op O d) : (Obj.single X).IsProper ↔ X.val = ∅ :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

end Step

/-! ### The levels -/

variable (ι α) in
/-- `Avail n`: the objects of degree at most `n` (the paper's `OBJ'_n`), with their interfaces.
`Avail 0` consists of the objects of degree `0`; `Avail (n + 1)` adds the objects built from
instances of objects of `Avail n`. -/
def Avail : ℕ → (O : Type (u + 1)) × (O → Iface ι α)
  | 0 => ⟨Obj PEmpty.{u + 2} PEmpty.elim, Obj.iface⟩
  | n + 1 => ⟨(Avail n).1 ⊕ Obj (Avail n).1 (Avail n).2, Sum.elim (Avail n).2 Obj.iface⟩

variable (ι α) in
/-- `OBJ'_n`: objects of degree at most `n` -/
abbrev OBJ (n : ℕ) : Type (u + 1) := (Avail ι α n).1

variable (ι α) in
/-- `INST'_n`: instances of degree at most `n` -/
abbrev INST (n : ℕ) : Type (u + 1) := Inst (OBJ ι α n) (Avail ι α n).2

variable (ι α) in
/-- `ACT'_{n+1}` over the hardware `H`: actions of degree `0` over `H` and actions of degree at most
`n + 1` -/
abbrev ACT (n : ℕ) (H : HW ι α) : Type (u + 1) := Label (OBJ ι α n) (Avail ι α n).2 H

variable (ι α) in
/-- `SGRAPH'_{n+1}`: S-graphs of degree at most `n + 1` with states `S` -/
abbrev SGRAPH (n : ℕ) (S : Type) : Type (u + 1) := Graph (OBJ ι α n) (Avail ι α n).2 S

variable (ι α) in
/-- `OP'_{n+1}`: operations of degree at most `n + 1` -/
abbrev OP (n : ℕ) : Type (u + 1) := Op (OBJ ι α n) (Avail ι α n).2

/-- an object of degree at most `n + 1` as an element of `OBJ'_{n+1}` -/
def OBJ.mk {n : ℕ} (X : Obj (OBJ ι α n) (Avail ι α n).2) : OBJ ι α (n + 1) := Sum.inr X

/-- an object of degree at most `n` as an element of `OBJ'_{n+1}` -/
def OBJ.lift {n : ℕ} (X : OBJ ι α n) : OBJ ι α (n + 1) := Sum.inl X

/-- an object of degree `0` as an element of `OBJ'_0` -/
def OBJ.mk0 (X : Obj PEmpty.{u + 2} (PEmpty.elim : PEmpty → Iface ι α)) : OBJ ι α 0 := X

theorem iface_mk {n : ℕ} (X : Obj (OBJ ι α n) (Avail ι α n).2) :
    (Avail ι α (n + 1)).2 (OBJ.mk X) = X.iface := rfl

theorem iface_lift {n : ℕ} (X : OBJ ι α n) :
    (Avail ι α (n + 1)).2 (OBJ.lift X) = (Avail ι α n).2 X := rfl

theorem iface_mk0 (X : Obj PEmpty.{u + 2} (PEmpty.elim : PEmpty → Iface ι α)) :
    (Avail ι α 0).2 (OBJ.mk0 X) = X.iface := rfl

/-- S-graphs of degree `0` have no instances. -/
theorem Graph.INST_eq_empty_of_degree_zero {S : Type}
    (G : Graph PEmpty.{u + 2} (PEmpty.elim : PEmpty → Iface ι α) S) : G.INST = ∅ :=
  Set.eq_empty_of_forall_notMem fun x _ => x.obj.elim

/-- S-graphs of degree `0` have only actions of degree `0`. -/
theorem Graph.lab_inl_of_degree_zero {S : Type}
    (G : Graph PEmpty.{u + 2} (PEmpty.elim : PEmpty → Iface ι α) S)
    (e : Edge PEmpty.{u + 2} (PEmpty.elim : PEmpty → Iface ι α) G.H S) :
    ∃ a, e.lab = .inl a := by
  rcases e.lab with a | a
  · exact ⟨a, rfl⟩
  · exact a.inst.obj.elim

end SStar

end SMachineEmulation
