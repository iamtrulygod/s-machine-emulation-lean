/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.SStarDeg0

/-!
# Computations of S*-graphs (CW23, Section 7, Definitions 7.1–7.18)

Chornomaz–Wagner (arXiv:2304.07603), Section 7. The notions (A[n])–(G[n]) of the paper (graph
language, computations, `REACH`, values, natural domain, `IO`, immutable tapes) are defined by
recursion on the degree, together with the structures of Section 6.

## Encoding

One step of the recursion is over a type `O` of available objects with interfaces
`d : O → Iface ι α` (Section 6) and *semantic data* `σ : ∀ o, Sem (d o)`: the values `VAL_Obj`
and, for each operation, the relation `IO_op` on `ND_op × SF_op`, with the facts used by the next
degree (values contain the initial value, `IO_op` is symmetric and transitive and lives on values,
and the immutable tapes of the interface are those of Definition 7.13). Words of an operation on
`I^ext_op ⊔ I^val_Obj` are pairs `OW` of words on the two sets; the states `s`, `f` are `false`,
`true`.

The levels `SAvail ι α n` are defined by recursion: level `0` consists of the objects of degree `0`
with the semantics of this section over no objects (`σ0`), level `n + 1` adds the objects built
from instances of level `n` (`Level.succ`). In contrast with `Avail` of Section 6, the immutable
tapes in these interfaces are those of Definition 7.13 (the field `Op.imm` is not used).

## Results

Over `(O, d, σ)`, for an S-graph `G`:
* `Graph.GL` (Definition 7.2), `Graph.LIO`, `Graph.IOl` (Definition 7.3), Lemma 7.4
  (`Graph.lemma_7_4_1`, `_2`, `_3`);
* generic edges `(p, q, e)`, `Graph.GStep`, generic computations `Graph.GComp` (Definitions 7.1,
  7.3), `Graph.REACH` (Definition 7.6), Lemma 7.7 (`Graph.lemma_7_7`);
* `Graph.IOe` and Lemma 7.14 (`Graph.lemma_7_14`).

For an object `X : Obj O d`:
* `Obj.VAL` (Definition 7.8), `Obj.ND`, `Obj.ND1` (Definition 7.9), Lemma 7.10
  (`Obj.ND1_sub_GL`, `Obj.ND1_of_REACH`), `Obj.IO1`, `Obj.IO` (Definition 7.11), Lemma 7.12
  (`Obj.lemma_7_12`), `Obj.semImm` (Definition 7.13);
* Lemma 7.15 (`Obj.lemma_7_15_1`, `_2`), Propositions 7.16 and 7.17 (`Obj.prop_7_16`,
  `Obj.prop_7_17`), counters of any degree `Obj.IsCounter` (Definition 7.18), Lemma 7.22
  (`Obj.lemma_7_22`);
* the interface with semantic data of `X` (`Obj.semIface`, `Obj.semSem`).

At degree `0` (Lemma 7.5): `Graph.GL_zero`, `Graph.gstep_zero`, `Op.REACH_zero_iff` (generic
computations are the computations of Section 5), and `Obj.VAL_zero` (the values of this section
are those of Section 5).

The second half of Lemma 7.10 (internal tapes return to `1`) uses condition (O) through flattened
paths with words (`Graph.WPath`, `Graph.WPath.internal`).

Differences from the paper:

* `LIO_act` is defined for all words over the hardware, and `IO_act` restricts it to `GL_G`; the
  paper defines `LIO_act` on `L_H`. Lemma 7.4 (1) is stated for words of `L_H`.
* Condition (i) of Definition 7.3 compares the words on all tapes of the hardware of `G` outside
  `I_act`. Read with `I_G` of Definition 7.2 (which leaves out the value tapes of all instances),
  it would not constrain the value tapes of the other instances, while the proof of Lemma 7.4 uses
  that they do not change.
* `IO_op` is the projection of `IO¹_op` to the external and value coordinates, and Lemma 7.12 is
  stated as: `IO_op` lives on `ND_op × SF_op`, is reflexive there, symmetric and transitive.
* Equivalence classes in Lemma 7.15 are given by representatives (`Obj.IsREACHClass`,
  `Obj.IsIOClass`).
-/

namespace SMachineEmulation

namespace SStar

open FreeGroup

universe u v

variable {ι α : Type u}

/-- words on a finite set of tapes -/
abbrev Wd (α : Type u) (s : Finset ι) := {x // x ∈ s} → FreeGroup α

/-- words of an operation on its external tapes and the value tapes of its object -/
abbrev OW (α : Type u) (e v : Finset ι) := Wd α e × Wd α v

/-- The semantic data of an object with interface `I` (the notions (D)–(G) of CW23, Section 7):
the values, and for each operation the relation `IO_op` on `ND_op × SF_op` (`false = s`,
`true = f`), with the facts used by the next degree; the immutable tapes of `I` are those of
Definition 7.13. -/
structure Sem (I : Iface ι α) where
  /-- `VAL_Obj` -/
  VAL : Set (Wd α I.val)
  one_mem_VAL : (fun _ => 1) ∈ VAL
  /-- `IO_op` -/
  IO : (m : Fin I.k) → OW α (I.ext m) I.val × Bool → OW α (I.ext m) I.val × Bool → Prop
  IO_val : ∀ m c c', IO m c c' → c.1.2 ∈ VAL ∧ c'.1.2 ∈ VAL
  IO_symm : ∀ m c c', IO m c c' → IO m c' c
  IO_trans : ∀ m c c' c'', IO m c c' → IO m c' c'' → IO m c c''
  imm_iff : ∀ m a (ha : a ∈ I.ext m),
    a ∈ I.imm m ↔ ∀ c c', IO m c c' → c.1.1 ⟨a, ha⟩ = c'.1.1 ⟨a, ha⟩

section Semantics

variable {O : Type v} {d : O → Iface ι α} (σ : ∀ o, Sem (d o))

/-- the state of an edge selected by `false` (tail) or `true` (head) -/
def Edge.pick {H : HW ι α} {S : Type} (e : Edge O d H S) : Bool → S
  | false => e.tail
  | true => e.head

namespace Graph

variable {S : Type} (G : Graph O d S)

/-- the words over the tapes of the hardware of `G` -/
abbrev W := {i // i ∈ G.H.I} → FreeGroup α

open Classical in
/-- `w`, extended by `1` off the tapes of `G` -/
noncomputable def ext' (w : G.W) (i : ι) : FreeGroup α := if h : i ∈ G.H.I then w ⟨i, h⟩ else 1

theorem ext'_apply (w : G.W) (i : {i // i ∈ G.H.I}) : G.ext' w i = w i := by
  simp [ext']

/-- `w(I^val_inst)`, as a word on the value tapes of the object of `inst` -/
noncomputable def instWord (x : Inst O d) (w : G.W) : Wd α (d x.obj).val :=
  fun y => G.ext' w (x.μ y.1)

/-- The *graph language* `GL_G` (CW23, Definition 7.2): the words `w ∈ L_H` with
`w(I^val_inst) ∈ VAL_inst` for every instance. -/
def GL : Set G.W := {w | w ∈ G.H.toSG.L ∧ ∀ x ∈ G.INST, G.instWord x w ∈ (σ x.obj).VAL}

/-- `μ_act⁻¹(w(I_act))`: the word of `op` read off the renamed external and value tapes -/
noncomputable def pull (a : PAct O d) (w : G.W) : OW α ((d a.inst.obj).ext a.op) (d a.inst.obj).val :=
  (fun y => G.ext' w (a.ν y.1), fun y => G.ext' w (a.inst.μ y.1))

/-- `LIO_act` for an action of degree `0` (CW23, Definition 7.3) -/
def LIO0 (a : SGAction G.H.toSG) : Bool → Bool → G.W → G.W → Prop
  | false, false, w₁, w₂ => w₁ = w₂
  | true, true, w₁, w₂ => w₁ = w₂
  | false, true, w₁, w₂ => a.Accepts w₁ ∧ w₂ = a.trans w₁
  | true, false, w₁, w₂ => a.inv.Accepts w₁ ∧ w₂ = a.inv.trans w₁

/-- `LIO_act` for an action of positive degree (CW23, Definition 7.3): (i) the words agree off
`I_act`, and (ii) the pulled-back words are related by `IO_op`. -/
def LIOp (a : PAct O d) (p q : Bool) (w₁ w₂ : G.W) : Prop :=
  (∀ i : {i // i ∈ G.H.I}, i.1 ∉ a.ext → i.1 ∉ a.inst.val → w₁ i = w₂ i) ∧
    (σ a.inst.obj).IO a.op (G.pull a w₁, p) (G.pull a w₂, q)

/-- the *language input-output relation* `LIO_act^{p,q}` (CW23, Definition 7.3) -/
def LIO : Label O d G.H → Bool → Bool → G.W → G.W → Prop
  | .inl a => G.LIO0 a
  | .inr a => G.LIOp σ a

/-- `IO_act = LIO_act |_{GL_G}` -/
def IOl (l : Label O d G.H) (p q : Bool) (w₁ w₂ : G.W) : Prop :=
  w₁ ∈ G.GL σ ∧ w₂ ∈ G.GL σ ∧ G.LIO σ l p q w₁ w₂

theorem act0_triv {a : SGAction G.H.toSG} {e : Edge O d G.H S} (he : e ∈ G.E)
    (hl : e.lab = .inl a) {x : Inst O d} (hx : x ∈ G.INST) {i : ι} (hi : i ∈ x.val)
    (h : i ∈ G.H.I) : a.tl ⟨i, h⟩ = 1 ∧ a.tr ⟨i, h⟩ = 1 := by
  by_cases hm : Act0.Mentions a i
  · have := G.immVar x hx e he i hi (by rw [hl]; exact hm)
    rw [hl] at this
    exact (show Act0.ImmVar a i from this) h
  · simp only [Act0.Mentions, not_exists] at hm
    have := hm h
    simp only [SGAction.Mentions, ne_eq, not_or, not_not] at this
    exact ⟨this.1, this.2.1⟩

/-- **Lemma 7.4 (1)** (CW23): `LIO_act` is properly `L_H`-restricted to `GL_G`. -/
theorem lemma_7_4_1 {e : Edge O d G.H S} (he : e ∈ G.E) {p q : Bool} {w₁ w₂ : G.W}
    (h₁ : w₁ ∈ G.H.toSG.L) (h₂ : w₂ ∈ G.H.toSG.L) (h : G.LIO σ e.lab p q w₁ w₂) :
    w₁ ∈ G.GL σ ↔ w₂ ∈ G.GL σ := by
  suffices key : ∀ x ∈ G.INST,
      (G.instWord x w₁ ∈ (σ x.obj).VAL ↔ G.instWord x w₂ ∈ (σ x.obj).VAL) from
    ⟨fun hw => ⟨h₂, fun x hx => (key x hx).1 (hw.2 x hx)⟩,
      fun hw => ⟨h₁, fun x hx => (key x hx).2 (hw.2 x hx)⟩⟩
  intro x hx
  rcases hl : e.lab with a | a
  · rw [hl] at h
    suffices G.instWord x w₁ = G.instWord x w₂ by rw [this]
    funext y
    have hi : x.μ y.1 ∈ x.val := ⟨y.1, y.2, rfl⟩
    have hH : x.μ y.1 ∈ G.H.I := G.val_sub x hx hi
    obtain ⟨htl, htr⟩ := G.act0_triv he hl hx hi hH
    show G.ext' w₁ (x.μ y.1) = G.ext' w₂ (x.μ y.1)
    rw [show x.μ y.1 = ((⟨x.μ y.1, hH⟩ : {i // i ∈ G.H.I}) : ι) from rfl, ext'_apply, ext'_apply]
    cases p <;> cases q <;> simp only [LIO, LIO0] at h
    · rw [h]
    · obtain ⟨-, rfl⟩ := h
      simp [SGAction.trans, htl, htr]
    · obtain ⟨-, rfl⟩ := h
      simp [SGAction.trans, htl, htr]
    · rw [h]
  · rw [hl] at h
    obtain ⟨hout, hio⟩ := h
    by_cases hxa : x = a.inst
    · subst hxa
      have := (σ a.inst.obj).IO_val a.op _ _ hio
      exact ⟨fun _ => this.2, fun _ => this.1⟩
    · suffices G.instWord x w₁ = G.instWord x w₂ by rw [this]
      funext y
      have hi : x.μ y.1 ∈ x.val := ⟨y.1, y.2, rfl⟩
      have hH := G.val_sub x hx hi
      have ha : a.inst ∈ G.INST := G.inst_mem e he a hl
      have hni : x.μ y.1 ∉ a.inst.val := fun h' =>
        Set.disjoint_left.1 (G.disjoint x hx a.inst ha hxa) hi h'
      show G.ext' w₁ (x.μ y.1) = G.ext' w₂ (x.μ y.1)
      by_cases hext : x.μ y.1 ∈ a.ext
      · have himm := G.immVar x hx e he _ hi (by rw [hl]; exact hext)
        rw [hl] at himm
        obtain ⟨z, hz, hzi⟩ := (show a.ImmVar (x.μ y.1) from himm)
        have hz' := (d a.inst.obj).imm_sub a.op hz
        have := ((σ a.inst.obj).imm_iff a.op z hz').1 hz _ _ hio
        rw [← hzi]
        exact this
      · rw [show x.μ y.1 = ((⟨x.μ y.1, hH⟩ : {i // i ∈ G.H.I}) : ι) from rfl, ext'_apply,
          ext'_apply]
        exact hout ⟨_, hH⟩ hext hni

/-- **Lemma 7.4 (2)** (CW23): `(w₁, w₂) ∈ LIO_act^{p,q}` iff `(w₂, w₁) ∈ LIO_act^{q,p}`. -/
theorem lemma_7_4_2 {l : Label O d G.H} {p q : Bool} {w₁ w₂ : G.W}
    (h : G.LIO σ l p q w₁ w₂) : G.LIO σ l q p w₂ w₁ := by
  rcases l with a | a
  · cases p <;> cases q <;> simp only [LIO, LIO0] at h ⊢
    · exact h.symm
    · obtain ⟨hacc, rfl⟩ := h
      exact ⟨hacc.inv.1, hacc.inv.2.symm⟩
    · obtain ⟨hacc, rfl⟩ := h
      have := hacc.inv
      rw [SGAction.inv_inv] at this
      exact ⟨this.1, this.2.symm⟩
    · exact h.symm
  · obtain ⟨hout, hio⟩ := h
    exact ⟨fun i h₁ h₂ => (hout i h₁ h₂).symm, (σ a.inst.obj).IO_symm a.op _ _ hio⟩

/-- **Lemma 7.4 (3)** (CW23): `LIO_act` is transitive. -/
theorem lemma_7_4_3 {l : Label O d G.H} {p q r : Bool} {w₁ w₂ w₃ : G.W}
    (h : G.LIO σ l p q w₁ w₂) (h' : G.LIO σ l q r w₂ w₃) : G.LIO σ l p r w₁ w₃ := by
  rcases l with a | a
  · cases p <;> cases q <;> cases r <;> simp only [LIO, LIO0] at h h' ⊢
    · exact h.trans h'
    · subst h; exact h'
    · obtain ⟨hacc, rfl⟩ := h
      obtain ⟨-, rfl⟩ := h'
      exact hacc.inv.2.symm
    · obtain ⟨hacc, rfl⟩ := h
      subst h'
      exact ⟨hacc, rfl⟩
    · obtain ⟨hacc, rfl⟩ := h
      subst h'
      exact ⟨hacc, rfl⟩
    · obtain ⟨hacc, rfl⟩ := h
      obtain ⟨-, rfl⟩ := h'
      have := hacc.inv.2
      rw [SGAction.inv_inv] at this
      exact this.symm
    · subst h; exact h'
    · exact h.trans h'
  · obtain ⟨hout, hio⟩ := h
    obtain ⟨hout', hio'⟩ := h'
    exact ⟨fun i h₁ h₂ => (hout i h₁ h₂).trans (hout' i h₁ h₂),
      (σ a.inst.obj).IO_trans a.op _ _ _ hio hio'⟩

/-! ### Generic edges and computations -/

/-- A step along the generic edge `(p, q, e)` (CW23, Definitions 7.1 and 7.3): from `(w₁, t)` to
`(w₂, h)` where `t`, `h` are the states of `e` selected by `p`, `q` and
`(w₁, p, w₂, q) ∈ IO_act`. -/
def GStep (c c' : G.W × S) : Prop :=
  ∃ e ∈ G.E, ∃ p q : Bool, c.2 = e.pick p ∧ c'.2 = e.pick q ∧ G.IOl σ e.lab p q c.1 c'.1

theorem GStep.symm {c c' : G.W × S} (h : G.GStep σ c c') : G.GStep σ c' c := by
  obtain ⟨e, he, p, q, ht, hh, h₁, h₂, h⟩ := h
  exact ⟨e, he, q, p, hh, ht, h₂, h₁, G.lemma_7_4_2 σ h⟩

theorem GStep.gl {c c' : G.W × S} (h : G.GStep σ c c') : c.1 ∈ G.GL σ ∧ c'.1 ∈ G.GL σ := by
  obtain ⟨e, he, p, q, ht, hh, h₁, h₂, h⟩ := h
  exact ⟨h₁, h₂⟩

/-- A *generic computation* `(w₀, s₀), ε₁, (w₁, s₁), …, ε_n, (w_n, s_n)` of `G` (CW23,
Definition 7.3), with generic edges `ε_j = (p_j, q_j, e_j)`. -/
structure GComp (n : ℕ) where
  /-- the configurations -/
  c : Fin (n + 1) → G.W × S
  /-- the edges -/
  e : Fin n → Edge O d G.H S
  /-- the first components of the generic edges -/
  p : Fin n → Bool
  /-- the second components of the generic edges -/
  q : Fin n → Bool
  mem : ∀ j, e j ∈ G.E
  tail : ∀ j, (c j.castSucc).2 = (e j).pick (p j)
  head : ∀ j, (c j.succ).2 = (e j).pick (q j)
  io : ∀ j, G.IOl σ (e j).lab (p j) (q j) (c j.castSucc).1 (c j.succ).1
  gl : (c 0).1 ∈ G.GL σ

/-- Prepend a generic edge to a generic computation. -/
def GComp.cons {n : ℕ} (δ : G.GComp σ n) (c₀ : G.W × S) (e : Edge O d G.H S) (p q : Bool)
    (he : e ∈ G.E) (ht : c₀.2 = e.pick p) (hh : (δ.c 0).2 = e.pick q)
    (hio : G.IOl σ e.lab p q c₀.1 (δ.c 0).1) : G.GComp σ (n + 1) where
  c := Fin.cons c₀ δ.c
  e := Fin.cons e δ.e
  p := Fin.cons p δ.p
  q := Fin.cons q δ.q
  mem i := by
    cases i using Fin.cases with
    | zero => exact he
    | succ j => exact δ.mem j
  tail i := by
    cases i using Fin.cases with
    | zero => exact ht
    | succ j => simpa [← Fin.succ_castSucc] using δ.tail j
  head i := by
    cases i using Fin.cases with
    | zero => exact hh
    | succ j => simpa using δ.head j
  io i := by
    cases i using Fin.cases with
    | zero => exact hio
    | succ j => simpa [← Fin.succ_castSucc] using δ.io j
  gl := hio.1

/-- The *reachability relation* `REACH_G` (CW23, Definition 7.6): the pairs of starting and
finishing configurations of generic computations. -/
def REACH : Set ((G.W × S) × (G.W × S)) :=
  {x | ∃ n, ∃ δ : G.GComp σ n, δ.c 0 = x.1 ∧ δ.c (Fin.last n) = x.2}

theorem mem_REACH_iff {c c' : G.W × S} :
    (c, c') ∈ G.REACH σ ↔ c.1 ∈ G.GL σ ∧ Relation.ReflTransGen (G.GStep σ) c c' := by
  constructor
  · rintro ⟨n, δ, h0, hn⟩
    replace h0 : δ.c 0 = c := h0
    replace hn : δ.c (Fin.last n) = c' := hn
    subst h0 hn
    refine ⟨δ.gl, ?_⟩
    have : ∀ k : Fin (n + 1), Relation.ReflTransGen (G.GStep σ) (δ.c 0) (δ.c k) := by
      intro k
      induction k using Fin.induction with
      | zero => exact .refl
      | succ i ih =>
        exact ih.tail ⟨δ.e i, δ.mem i, δ.p i, δ.q i, δ.tail i, δ.head i, δ.io i⟩
    exact this _
  · rintro ⟨hgl, h⟩
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨0, ⟨fun _ => c', fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, hgl⟩, rfl, rfl⟩
    | @head c₀ c₁ hstep _ ih =>
      obtain ⟨e, he, p, q, ht, hh, hio⟩ := hstep
      obtain ⟨n, δ, h0, hn⟩ := ih hio.2.1
      replace h0 : δ.c 0 = c₁ := h0
      exact ⟨n + 1, GComp.cons σ G δ c₀ e p q he ht (h0 ▸ hh) (h0 ▸ hio), rfl, hn⟩

theorem REACH_gl {c c' : G.W × S} (h : (c, c') ∈ G.REACH σ) :
    c.1 ∈ G.GL σ ∧ c'.1 ∈ G.GL σ := by
  rw [mem_REACH_iff] at h
  obtain ⟨hgl, h⟩ := h
  refine ⟨hgl, ?_⟩
  induction h with
  | refl => exact hgl
  | tail _ hs _ => exact (GStep.gl σ G hs).2

theorem REACH_refl {c : G.W × S} (h : c.1 ∈ G.GL σ) : (c, c) ∈ G.REACH σ :=
  (G.mem_REACH_iff σ).2 ⟨h, .refl⟩

theorem REACH_symm {c c' : G.W × S} (h : (c, c') ∈ G.REACH σ) : (c', c) ∈ G.REACH σ := by
  have hgl := G.REACH_gl σ h
  rw [mem_REACH_iff] at h ⊢
  refine ⟨hgl.2, ?_⟩
  obtain ⟨-, h⟩ := h
  clear hgl
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact Relation.ReflTransGen.head (GStep.symm σ G hs) ih

theorem REACH_trans {c₁ c₂ c₃ : G.W × S} (h : (c₁, c₂) ∈ G.REACH σ)
    (h' : (c₂, c₃) ∈ G.REACH σ) : (c₁, c₃) ∈ G.REACH σ := by
  rw [mem_REACH_iff] at h h' ⊢
  exact ⟨h.1, h.2.trans h'.2⟩

/-- **Lemma 7.7** (CW23): `REACH_G` is an equivalence relation on `GL_G × S_G`. -/
theorem lemma_7_7 :
    (∀ c : G.W × S, c.1 ∈ G.GL σ → (c, c) ∈ G.REACH σ) ∧
      (∀ c c' : G.W × S, (c, c') ∈ G.REACH σ → (c', c) ∈ G.REACH σ) ∧
      (∀ c₁ c₂ c₃ : G.W × S, (c₁, c₂) ∈ G.REACH σ → (c₂, c₃) ∈ G.REACH σ →
        (c₁, c₃) ∈ G.REACH σ) :=
  ⟨fun _ h => G.REACH_refl σ h, fun _ _ h => G.REACH_symm σ h,
    fun _ _ _ h h' => G.REACH_trans σ h h'⟩

/-! ### Internal tapes along generic computations (for Lemma 7.10) -/

theorem mem_L_iff {w : G.W} :
    w ∈ G.H.toSG.L ↔ ∀ i : {i // i ∈ G.H.I}, w i ∈ wordsOver (G.H.A i.1 : Set α) := Iff.rfl

theorem trans_of_not_mentions {a : SGAction G.H.toSG} {i : ι} (hm : ¬ Act0.Mentions a i)
    (h : i ∈ G.H.I) (w : G.W) : a.trans w ⟨i, h⟩ = w ⟨i, h⟩ := by
  have : ¬ a.Mentions ⟨i, h⟩ := fun h' => hm ⟨h, h'⟩
  simp only [SGAction.Mentions, ne_eq, not_or, not_not] at this
  simp [SGAction.trans, this.1, this.2.1]

/-- the facts about one item of a flattened path, followed by the words `w`, `w'`, that carry the
value of the tape `i` -/
def WGood (i : ι) (x : FEdge O d G.H S) (w w' : G.W) : Prop :=
  (¬ x.Mentions i → ∀ h : i ∈ G.H.I, w' ⟨i, h⟩ = w ⟨i, h⟩) ∧
    ∀ b, x.e.lab = .inl b → b.inv.Accepts w'

/-- a flattened path from `s₁` to `s₂` with words `ws` along it -/
def WPath (i : ι) {N : ℕ} (es : Fin N → FEdge O d G.H S) (ws : Fin (N + 1) → G.W)
    (s₁ s₂ : S) : Prop :=
  G.IsFPath es s₁ s₂ ∧ ∀ j, G.WGood i (es j) (ws j.castSucc) (ws j.succ)

theorem WPath.cons {i : ι} {N : ℕ} {es : Fin N → FEdge O d G.H S} {ws : Fin (N + 1) → G.W}
    {t₀ t t' : S} (h : G.WPath i es ws t t') {x : FEdge O d G.H S} (hx : G.FValid x)
    (ht : x.tail = t₀) (hh : x.head = t) {w₀ : G.W} (hg : G.WGood i x w₀ (ws 0)) :
    G.WPath i (Fin.cons x es : Fin (N + 1) → _) (Fin.cons w₀ ws : Fin (N + 2) → G.W) t₀ t' := by
  obtain ⟨⟨st, h0, hN, hes⟩, hgood⟩ := h
  refine ⟨⟨(Fin.cons t₀ st : Fin (N + 2) → S), rfl, ?_, fun j => ?_⟩, fun j => ?_⟩
  · rw [← Fin.succ_last, Fin.cons_succ]; exact hN
  · cases j using Fin.cases with
    | zero =>
      refine ⟨hx, ht, ?_⟩
      rw [show (Fin.succ 0 : Fin (N + 2)) = (0 : Fin (N + 1)).succ from rfl, Fin.cons_succ, h0]
      exact hh
    | succ j =>
      rw [Fin.cons_succ, ← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
      exact hes j
  · cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ]
      exact hg
    | succ j =>
      rw [Fin.cons_succ, ← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
      exact hgood j

theorem wgood_inr {i : ι} {x : FEdge O d G.H S} {a : PAct O d} (hl : x.e.lab = .inr a)
    {w w' : G.W} (h : ∀ j : {j // j ∈ G.H.I}, j.1 ∉ a.ext → j.1 ∉ a.inst.val → w j = w' j) :
    G.WGood i x w w' := by
  refine ⟨fun hm hi => ?_, fun b hb => by rw [hl] at hb; cases hb⟩
  have hm' : ¬ (i ∈ a.inst.val ∨ i ∈ a.ext) := by
    simpa only [FEdge.Mentions, Label.Mentions, PAct.Mentions, hl] using hm
  exact (h ⟨i, hi⟩ (fun h' => hm' (Or.inr h')) (fun h' => hm' (Or.inl h'))).symm

/-- A generic step followed by a flattened path with words gives a flattened path with words. -/
theorem GStep.wpath {i : ι} {c c' : G.W × S} (hst : G.GStep σ c c') {N : ℕ}
    {es : Fin N → FEdge O d G.H S} {ws : Fin (N + 1) → G.W} {t' : S}
    (h : G.WPath i es ws c'.2 t') (h0 : ws 0 = c'.1) :
    ∃ N', ∃ es' : Fin N' → FEdge O d G.H S, ∃ ws' : Fin (N' + 1) → G.W,
      G.WPath i es' ws' c.2 t' ∧ ws' 0 = c.1 ∧ ws' (Fin.last N') = ws (Fin.last N) := by
  obtain ⟨e, he, p, q, ht, hh, -, -, hio⟩ := hst
  rcases hl : e.lab with a | a
  · rw [hl] at hio
    cases p <;> cases q <;> simp only [LIO, LIO0] at hio
    · refine ⟨N, es, ws, ?_, h0.trans hio.symm, rfl⟩
      rw [ht, ← hh]; exact h
    · obtain ⟨hacc, hw⟩ := hio
      refine ⟨N + 1, _, _, WPath.cons G h (x := ⟨e, false⟩) (w₀ := c.1) ⟨he, by simp⟩ ht.symm
        hh.symm ⟨fun hm hi => ?_, fun b hb => ?_⟩, rfl, by rw [← Fin.succ_last, Fin.cons_succ]⟩
      · rw [h0, hw]
        refine G.trans_of_not_mentions ?_ hi _
        simpa only [FEdge.Mentions, Label.Mentions, hl] using hm
      · rw [hl] at hb
        cases hb
        rw [h0, hw]
        exact hacc.inv.1
    · obtain ⟨hacc, hw⟩ := hio
      refine ⟨N + 1, _, _, WPath.cons G h (x := ⟨⟨e.head, e.tail, .inl a.inv⟩, false⟩) (w₀ := c.1)
        ⟨G.inv_mem e he a hl, by simp⟩ ht.symm hh.symm ⟨fun hm hi => ?_, fun b hb => ?_⟩, rfl,
        by rw [← Fin.succ_last, Fin.cons_succ]⟩
      · rw [h0, hw]
        exact G.trans_of_not_mentions hm hi _
      · cases hb
        rw [h0, hw, SGAction.inv_inv]
        have := hacc.inv.1
        rwa [SGAction.inv_inv] at this
    · refine ⟨N, es, ws, ?_, h0.trans hio.symm, rfl⟩
      rw [ht, ← hh]; exact h
  · rw [hl] at hio
    obtain ⟨hout, -⟩ := hio
    have hpos : ∀ r : Bool, G.FValid ⟨e, r⟩ := fun _ => ⟨he, fun _ => ⟨a, hl⟩⟩
    cases p <;> cases q
    · have h' := WPath.cons G h (x := ⟨e, true⟩) (w₀ := c'.1) (hpos true) rfl hh.symm
        (G.wgood_inr hl (fun _ _ _ => by rw [h0]))
      refine ⟨N + 2, _, _, WPath.cons G h' (x := ⟨e, false⟩) (w₀ := c.1) (hpos false) ht.symm rfl
        (G.wgood_inr hl hout), rfl, ?_⟩
      rw [← Fin.succ_last, Fin.cons_succ, ← Fin.succ_last, Fin.cons_succ]
    · exact ⟨N + 1, _, _, WPath.cons G h (x := ⟨e, false⟩) (w₀ := c.1) (hpos false) ht.symm
        hh.symm (G.wgood_inr hl (h0 ▸ hout)), rfl, by rw [← Fin.succ_last, Fin.cons_succ]⟩
    · exact ⟨N + 1, _, _, WPath.cons G h (x := ⟨e, true⟩) (w₀ := c.1) (hpos true) ht.symm
        hh.symm (G.wgood_inr hl (h0 ▸ hout)), rfl, by rw [← Fin.succ_last, Fin.cons_succ]⟩
    · have h' := WPath.cons G h (x := ⟨e, false⟩) (w₀ := c'.1) (hpos false) rfl hh.symm
        (G.wgood_inr hl (fun _ _ _ => by rw [h0]))
      refine ⟨N + 2, _, _, WPath.cons G h' (x := ⟨e, true⟩) (w₀ := c.1) (hpos true) ht.symm rfl
        (G.wgood_inr hl hout), rfl, ?_⟩
      rw [← Fin.succ_last, Fin.cons_succ, ← Fin.succ_last, Fin.cons_succ]

/-- A chain of generic steps gives a flattened path with words. -/
theorem wpath_of_rtg (i : ι) {c c' : G.W × S} (h : Relation.ReflTransGen (G.GStep σ) c c') :
    ∃ N, ∃ es : Fin N → FEdge O d G.H S, ∃ ws : Fin (N + 1) → G.W,
      G.WPath i es ws c.2 c'.2 ∧ ws 0 = c.1 ∧ ws (Fin.last N) = c'.1 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨0, fun j => j.elim0, fun _ => c'.1,
      ⟨⟨fun _ => c'.2, rfl, rfl, fun j => j.elim0⟩, fun j => j.elim0⟩, rfl, rfl⟩
  | @head c₀ c₁ hst _ ih =>
    obtain ⟨N, es, ws, hp, h0, hN⟩ := ih
    obtain ⟨N', es', ws', hp', h0', hN'⟩ := GStep.wpath σ G hst hp h0
    exact ⟨N', es', ws', hp', h0', hN'.trans hN⟩

/-- Under condition (O), an internal tape that is `1` at the start of a flattened path with words
between states of `{s, f}` is `1` at its end. -/
theorem WPath.internal {i : ι} {internal : ι → Prop} {s f : S} (hO : G.CondO internal s f)
    (hi : internal i) (hiH : i ∈ G.H.I) {N : ℕ} {es : Fin N → FEdge O d G.H S}
    {ws : Fin (N + 1) → G.W} {s₁ s₂ : S} (h : G.WPath i es ws s₁ s₂) (h₁ : s₁ = s ∨ s₁ = f)
    (h₂ : s₂ = s ∨ s₂ = f) (h0 : ws 0 ⟨i, hiH⟩ = 1) : ws (Fin.last N) ⟨i, hiH⟩ = 1 := by
  have key : ∀ k₀ (hk₀ : k₀ < N + 1), (∀ j : Fin N, k₀ ≤ j.val → ¬ (es j).Mentions i) →
      ∀ n k (hk : k < N + 1), k = k₀ + n → ws ⟨k, hk⟩ ⟨i, hiH⟩ = ws ⟨k₀, hk₀⟩ ⟨i, hiH⟩ := by
    intro k₀ hk₀ hnm n
    induction n with
    | zero => intro k hk hkn; subst hkn; rfl
    | succ n ih =>
      intro k hk hkn
      subst hkn
      have hj := (h.2 ⟨k₀ + n, by omega⟩).1 (hnm _ (Nat.le_add_right _ _)) hiH
      rw [← ih (k₀ + n) (by omega) rfl]
      exact hj
  by_cases hm : ∃ j, (es j).Mentions i
  · obtain ⟨l₁, l₂, -, -, ⟨b, hb, h', hg⟩, hout⟩ := hO es h₁ h₂ h.1 i hi hm
    have h1 : ws l₂.succ ⟨i, hiH⟩ = 1 := (h.2 l₂).2 b hb ⟨i, h'⟩ 1 hg
    have := key (l₂.val + 1) (by omega)
      (fun j hj => hout j (Or.inr (Fin.lt_def.2 (by omega)))) (N - (l₂.val + 1)) N
      (by omega) (by omega)
    exact this.trans h1
  · push Not at hm
    have := key 0 (by omega) (fun j _ => hm j) N N (by omega) (by omega)
    have e0 : (0 : Fin (N + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp)
    rw [e0] at h0
    exact this.trans h0

/-! ### `IO_e` and Lemma 7.14 -/

/-- `IO_e` (CW23, Section 7): the union of the relations `IO_ε` over the four generic edges
`ε = (p, q, e)` built from `e` -/
def IOe (e : Edge O d G.H S) (c c' : G.W × S) : Prop :=
  ∃ p q : Bool, c.2 = e.pick p ∧ c'.2 = e.pick q ∧ G.IOl σ e.lab p q c.1 c'.1

theorem gstep_iff {c c' : G.W × S} : G.GStep σ c c' ↔ ∃ e ∈ G.E, G.IOe σ e c c' := Iff.rfl

/-- **Lemma 7.14** (CW23): `REACH_G` is the reflexive-symmetric-transitive closure of
`⋃_{e ∈ E_G} IO_e` on `GL_G × S_G`. -/
theorem lemma_7_14 {c c' : G.W × S} :
    (c, c') ∈ G.REACH σ ↔
      c.1 ∈ G.GL σ ∧ Relation.EqvGen (fun x y => ∃ e ∈ G.E, G.IOe σ e x y) c c' := by
  constructor
  · intro h
    rw [mem_REACH_iff] at h
    obtain ⟨hgl, h⟩ := h
    refine ⟨hgl, ?_⟩
    induction h with
    | refl => exact .refl _
    | tail _ hs ih => exact .trans _ _ _ ih (.rel _ _ hs)
  · rintro ⟨hgl, h⟩
    have key : ∀ x y, Relation.EqvGen (fun x y => ∃ e ∈ G.E, G.IOe σ e x y) x y →
        x = y ∨ (x, y) ∈ G.REACH σ := by
      intro x y h
      induction h with
      | rel x y hxy =>
        exact Or.inr ((G.mem_REACH_iff σ).2 ⟨(GStep.gl σ G hxy).1, .single hxy⟩)
      | refl => exact Or.inl rfl
      | symm x y _ ih =>
        rcases ih with rfl | ih
        exacts [Or.inl rfl, Or.inr (G.REACH_symm σ ih)]
      | trans x y z _ _ ih ih' =>
        rcases ih with rfl | ih
        · exact ih'
        · rcases ih' with rfl | ih'
          exacts [Or.inr ih, Or.inr (G.REACH_trans σ ih ih')]
    rcases key _ _ h with rfl | h
    exacts [G.REACH_refl σ hgl, h]

/-- A set of configurations closed under `IO_e` for every edge `e` is closed under `REACH_G`. -/
theorem mem_iff_of_REACH {C : Set (G.W × S)}
    (hC : ∀ e ∈ G.E, ∀ c c', G.IOe σ e c c' → (c ∈ C ↔ c' ∈ C)) {c c' : G.W × S}
    (h : (c, c') ∈ G.REACH σ) : c ∈ C ↔ c' ∈ C := by
  rw [mem_REACH_iff] at h
  obtain ⟨-, h⟩ := h
  induction h with
  | refl => exact Iff.rfl
  | tail _ hs ih =>
    obtain ⟨e, he, hio⟩ := hs
    exact ih.trans (hC e he _ _ hio)

/-- A generic step preserves the coordinate `i` if every label either does not mention `i` or
mentions it as an immutable variable. -/
theorem ext'_eq_of_gstep {i : ι} (hiH : i ∈ G.H.I)
    (h : ∀ e ∈ G.E, e.lab.Mentions i → e.lab.ImmVar i) {c c' : G.W × S}
    (hs : G.GStep σ c c') : G.ext' c.1 i = G.ext' c'.1 i := by
  obtain ⟨e, he, p, q, -, -, -, -, hio⟩ := hs
  rcases hl : e.lab with a | a
  · rw [hl] at hio
    have ht : a.tl ⟨i, hiH⟩ = 1 ∧ a.tr ⟨i, hiH⟩ = 1 := by
      by_cases hm : Act0.Mentions a i
      · have := h e he (by rw [hl]; exact hm)
        rw [hl] at this
        exact (show Act0.ImmVar a i from this) hiH
      · have : ¬ a.Mentions ⟨i, hiH⟩ := fun h' => hm ⟨hiH, h'⟩
        simp only [SGAction.Mentions, ne_eq, not_or, not_not] at this
        exact ⟨this.1, this.2.1⟩
    rw [show i = ((⟨i, hiH⟩ : {i // i ∈ G.H.I}) : ι) from rfl, ext'_apply, ext'_apply]
    cases p <;> cases q <;> simp only [LIO, LIO0] at hio
    · rw [hio]
    · rw [hio.2]
      simp [SGAction.trans, ht.1, ht.2]
    · rw [hio.2]
      simp [SGAction.trans, SGAction.inv, ht.1, ht.2]
    · rw [hio]
  · rw [hl] at hio
    obtain ⟨hout, hio'⟩ := hio
    by_cases hm : i ∈ a.inst.val ∨ i ∈ a.ext
    · have := h e he (by rw [hl]; exact hm)
      rw [hl] at this
      obtain ⟨y, hy, hyi⟩ := (show a.ImmVar i from this)
      have := ((σ a.inst.obj).imm_iff a.op y ((d a.inst.obj).imm_sub a.op hy)).1 hy _ _ hio'
      rw [← hyi]
      exact this
    · rw [show i = ((⟨i, hiH⟩ : {i // i ∈ G.H.I}) : ι) from rfl, ext'_apply, ext'_apply]
      exact hout ⟨i, hiH⟩ (fun h' => hm (Or.inr h')) (fun h' => hm (Or.inl h'))

end Graph

/-! ### Values, natural domains, `IO` and immutable tapes -/

namespace Obj

variable (X : Obj O d)

/-- `w(I^val_Obj)` for a word of the operation `m` -/
noncomputable def valOf (m : Fin X.k) (w : (X.op m).G.W) : Wd α X.val :=
  fun y => (X.op m).G.ext' w y.1

/-- `w(I^ext_op)` for a word of the operation `m` -/
noncomputable def extOf (m : Fin X.k) (w : (X.op m).G.W) : Wd α (X.op m).ext :=
  fun y => (X.op m).G.ext' w y.1

/-- the internal coordinates of `w` are `1` -/
def IntTriv (m : Fin X.k) (w : (X.op m).G.W) : Prop :=
  ∀ i : {i // i ∈ (X.op m).G.H.I}, i.1 ∉ (X.op m).ext → i.1 ∉ (X.op m).val → w i = 1

/-- the states `s` (`false`) and `f` (`true`) of the operation `m` -/
def st (m : Fin X.k) : Bool → (X.op m).S
  | false => (X.op m).s
  | true => (X.op m).f

/-- an *input-output computation* of the operation `m` between `c₁` and `c₂` (CW23, Section 7):
a computation between configurations with states in `SF_op` and trivial internal coordinates -/
def IOComp (m : Fin X.k) (c₁ c₂ : (X.op m).G.W × (X.op m).S) : Prop :=
  (c₁, c₂) ∈ (X.op m).G.REACH σ ∧ (∃ p, c₁.2 = X.st m p) ∧ (∃ q, c₂.2 = X.st m q) ∧
    X.IntTriv m c₁.1 ∧ X.IntTriv m c₂.1

/-- the edges of the value graph `G^val_Obj` (CW23, Definition 7.8) -/
def ValEdge (v₁ v₂ : Wd α X.val) : Prop :=
  ∃ m c₁ c₂, X.IOComp σ m c₁ c₂ ∧ X.valOf m c₁.1 = v₁ ∧ X.valOf m c₂.1 = v₂

/-- The *values* `VAL_Obj` (CW23, Definition 7.8): the connected component of the initial value in
the value graph. -/
def VAL : Set (Wd α X.val) := {v | Relation.EqvGen (X.ValEdge σ) (fun _ => 1) v}

/-- The *extended natural domain* `ND¹_op = L^ext_op × VAL_Obj × 1^int_op` (CW23, Definition 7.9),
as a set of words of the operation `m`. -/
def ND1 (m : Fin X.k) : Set (X.op m).G.W :=
  {w | w ∈ (X.op m).G.H.toSG.L ∧ X.valOf m w ∈ X.VAL σ ∧ X.IntTriv m w}

/-- `IO¹_op = REACH^{SF_op}_op |_{ND¹_op}` (CW23, Definition 7.11) -/
def IO1 (m : Fin X.k) (c₁ c₂ : (X.op m).G.W × (X.op m).S) : Prop :=
  (c₁, c₂) ∈ (X.op m).G.REACH σ ∧ (∃ p, c₁.2 = X.st m p) ∧ (∃ q, c₂.2 = X.st m q) ∧
    c₁.1 ∈ X.ND1 σ m ∧ c₂.1 ∈ X.ND1 σ m

/-- `IO_op` on `ND_op × SF_op` (CW23, Definition 7.11): the projection of `IO¹_op` to the external
and value coordinates. -/
def IO (m : Fin X.k) (c₁ c₂ : OW α (X.op m).ext X.val × Bool) : Prop :=
  ∃ w₁ w₂, X.IO1 σ m (w₁, X.st m c₁.2) (w₂, X.st m c₂.2) ∧
    (X.extOf m w₁, X.valOf m w₁) = c₁.1 ∧ (X.extOf m w₂, X.valOf m w₂) = c₂.1

theorem eq_of_proj {m : Fin X.k} {w w' : (X.op m).G.W} (h : X.IntTriv m w) (h' : X.IntTriv m w')
    (he : X.extOf m w = X.extOf m w') (hv : X.valOf m w = X.valOf m w') : w = w' := by
  funext i
  by_cases hie : i.1 ∈ (X.op m).ext
  · have := congrFun he ⟨i.1, hie⟩
    simpa only [extOf, Graph.ext'_apply] using this
  · by_cases hiv : i.1 ∈ (X.op m).val
    · have := congrFun hv ⟨i.1, (X.val_eq m) ▸ hiv⟩
      simpa only [valOf, Graph.ext'_apply] using this
    · rw [h i hie hiv, h' i hie hiv]

theorem IO_val {m : Fin X.k} {c c'} (h : X.IO σ m c c') : c.1.2 ∈ X.VAL σ ∧ c'.1.2 ∈ X.VAL σ := by
  obtain ⟨w₁, w₂, ⟨-, -, -, h₁, h₂⟩, e₁, e₂⟩ := h
  rw [← e₁, ← e₂]
  exact ⟨h₁.2.1, h₂.2.1⟩

theorem IO_symm {m : Fin X.k} {c c'} (h : X.IO σ m c c') : X.IO σ m c' c := by
  obtain ⟨w₁, w₂, ⟨hr, hs₁, hs₂, h₁, h₂⟩, e₁, e₂⟩ := h
  exact ⟨w₂, w₁, ⟨Graph.REACH_symm σ _ hr, hs₂, hs₁, h₂, h₁⟩, e₂, e₁⟩

theorem IO_trans {m : Fin X.k} {c c' c''} (h : X.IO σ m c c') (h' : X.IO σ m c' c'') :
    X.IO σ m c c'' := by
  obtain ⟨w₁, w₂, ⟨hr, hs₁, -, h₁, h₂⟩, e₁, e₂⟩ := h
  obtain ⟨w₂', w₃, ⟨hr', -, hs₃, h₂', h₃⟩, e₂', e₃⟩ := h'
  have hw : w₂ = w₂' := X.eq_of_proj h₂.2.2 h₂'.2.2 (congrArg Prod.fst (e₂.trans e₂'.symm))
    (congrArg Prod.snd (e₂.trans e₂'.symm))
  subst hw
  exact ⟨w₁, w₃, ⟨Graph.REACH_trans σ _ hr hr', hs₁, hs₃, h₁, h₃⟩, e₁, e₃⟩

theorem val_mem_I (m : Fin X.k) {i : ι} (h : i ∈ X.val) : i ∈ (X.op m).G.H.I :=
  (X.op m).val_sub ((X.val_eq m).symm ▸ h)

theorem valOf_apply (m : Fin X.k) (w : (X.op m).G.W) (y : {y // y ∈ X.val}) :
    X.valOf m w y = w ⟨y.1, X.val_mem_I m y.2⟩ :=
  (X.op m).G.ext'_apply w ⟨y.1, X.val_mem_I m y.2⟩

theorem extOf_apply (m : Fin X.k) (w : (X.op m).G.W) (y : {y // y ∈ (X.op m).ext}) :
    X.extOf m w y = w ⟨y.1, (X.op m).ext_sub y.2⟩ :=
  (X.op m).G.ext'_apply w ⟨y.1, (X.op m).ext_sub y.2⟩

/-- the internal tapes of an operation are `1` at the end of a generic computation between
states of `SF_op` that starts with trivial internal tapes (condition (O)) -/
theorem intTriv_of_REACH {m : Fin X.k} {c c' : (X.op m).G.W × (X.op m).S}
    (h : (c, c') ∈ (X.op m).G.REACH σ) (hs : ∃ p, c.2 = X.st m p) (hs' : ∃ q, c'.2 = X.st m q)
    (ht : X.IntTriv m c.1) : X.IntTriv m c'.1 := by
  intro i hie hiv
  obtain ⟨-, hr⟩ := ((X.op m).G.mem_REACH_iff σ).1 h
  obtain ⟨N, es, ws, hp, h0, hN⟩ := Graph.wpath_of_rtg σ (X.op m).G i.1 hr
  have hsf : ∀ {t}, (∃ p, t = X.st m p) → t = (X.op m).s ∨ t = (X.op m).f := by
    rintro t ⟨p, rfl⟩
    cases p
    exacts [Or.inl rfl, Or.inr rfl]
  have := Graph.WPath.internal (X.op m).G (X.op m).condO (i := i.1) ⟨i.2, hie, hiv⟩ i.2 hp
    (hsf hs) (hsf hs') (by rw [h0]; exact ht i hie hiv)
  rw [hN] at this
  exact this

open Classical in
/-- the word on the value tapes of an instance read off a value word of `X` (`1` on the
internal tapes) -/
noncomputable def instOfVal (x : Inst O d) (v : Wd α X.val) : Wd α (d x.obj).val :=
  fun y => if h : x.μ y.1 ∈ X.val then v ⟨_, h⟩ else 1

theorem instWord_eq {m : Fin X.k} {w : (X.op m).G.W} (ht : X.IntTriv m w) {x : Inst O d}
    (hx : x ∈ X.INST) : (X.op m).G.instWord x w = X.instOfVal x (X.valOf m w) := by
  funext y
  have hi : x.μ y.1 ∈ x.val := ⟨y.1, y.2, rfl⟩
  have hx' : x ∈ (X.op m).G.INST := (X.INST_eq m).symm ▸ hx
  have hH := (X.op m).G.val_sub x hx' hi
  simp only [Graph.instWord, instOfVal]
  split_ifs with hv
  · rfl
  · rcases (X.op m).inst_val x hx' _ hi with h | ⟨he, hv'⟩
    · exact (hv (X.val_eq m ▸ h)).elim
    · rw [show x.μ y.1 = ((⟨x.μ y.1, hH⟩ : {i // i ∈ (X.op m).G.H.I}) : ι) from rfl,
        Graph.ext'_apply]
      exact ht _ he hv'

theorem VAL_inst {v : Wd α X.val} (hv : v ∈ X.VAL σ) {x : Inst O d} (hx : x ∈ X.INST) :
    X.instOfVal x v ∈ (σ x.obj).VAL := by
  suffices key : ∀ v₁ v₂, Relation.EqvGen (X.ValEdge σ) v₁ v₂ →
      (X.instOfVal x v₁ ∈ (σ x.obj).VAL ↔ X.instOfVal x v₂ ∈ (σ x.obj).VAL) by
    refine (key _ _ hv).1 ?_
    have : X.instOfVal x (fun _ => 1) = fun _ => 1 := by funext y; simp [instOfVal]
    rw [this]
    exact (σ x.obj).one_mem_VAL
  intro v₁ v₂ h
  induction h with
  | rel a b hab =>
    obtain ⟨m, c₁, c₂, ⟨hr, -, -, ht₁, ht₂⟩, rfl, rfl⟩ := hab
    have hgl := Graph.REACH_gl σ _ hr
    have hx' : x ∈ (X.op m).G.INST := (X.INST_eq m).symm ▸ hx
    rw [← X.instWord_eq ht₁ hx, ← X.instWord_eq ht₂ hx]
    exact ⟨fun _ => hgl.2.2 x hx', fun _ => hgl.1.2 x hx'⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Lemma 7.10 (1)** (CW23): `ND¹_op ⊆ GL_op`. -/
theorem ND1_sub_GL (m : Fin X.k) : X.ND1 σ m ⊆ (X.op m).G.GL σ := by
  rintro w ⟨hL, hv, ht⟩
  refine ⟨hL, fun x hx => ?_⟩
  have hx' : x ∈ X.INST := X.INST_eq m ▸ hx
  rw [X.instWord_eq ht hx']
  exact X.VAL_inst σ hv hx'

/-- **Lemma 7.10 (2)** (CW23): `REACH^{SF_op}_op` is properly restricted to `ND¹_op`: a generic
computation between states of `SF_op` that starts in `ND¹_op` ends in `ND¹_op`. -/
theorem ND1_of_REACH {m : Fin X.k} {c c' : (X.op m).G.W × (X.op m).S}
    (h : (c, c') ∈ (X.op m).G.REACH σ) (hs : ∃ p, c.2 = X.st m p) (hs' : ∃ q, c'.2 = X.st m q)
    (hc : c.1 ∈ X.ND1 σ m) : c'.1 ∈ X.ND1 σ m := by
  have hgl := Graph.REACH_gl σ _ h
  have ht' := X.intTriv_of_REACH σ h hs hs' hc.2.2
  exact ⟨hgl.2.1, Relation.EqvGen.trans _ _ _ hc.2.1
    (Relation.EqvGen.rel _ _ ⟨m, c, c', ⟨h, hs, hs', hc.2.2, ht'⟩, rfl, rfl⟩), ht'⟩

/-- `VAL_Obj ⊆ L^val_Obj` -/
theorem VAL_mem_words {v : Wd α X.val} (hv : v ∈ X.VAL σ) (m : Fin X.k)
    (y : {y // y ∈ X.val}) : v y ∈ wordsOver ((X.op m).G.H.A y.1 : Set α) := by
  suffices key : ∀ v₁ v₂, Relation.EqvGen (X.ValEdge σ) v₁ v₂ →
      ((∀ m y, v₁ y ∈ wordsOver ((X.op m).G.H.A y.1 : Set α)) ↔
        ∀ m y, v₂ y ∈ wordsOver ((X.op m).G.H.A y.1 : Set α)) from
    (key _ _ hv).1 (fun _ _ => one_mem _) m y
  intro v₁ v₂ h
  induction h with
  | rel a b hab =>
    obtain ⟨m', c₁, c₂, ⟨hr, -, -, -, -⟩, rfl, rfl⟩ := hab
    have hgl := Graph.REACH_gl σ _ hr
    have hw : ∀ w : (X.op m').G.W, w ∈ (X.op m').G.H.toSG.L →
        ∀ (m : Fin X.k) (y : {y // y ∈ X.val}),
          X.valOf m' w y ∈ wordsOver ((X.op m).G.H.A y.1 : Set α) := by
      intro w hw m y
      rw [X.valOf_apply, ← X.A_eq m' m y.1 y.2]
      exact (Graph.mem_L_iff _).1 hw ⟨y.1, X.val_mem_I m' y.2⟩
    exact ⟨fun _ => hw _ hgl.2.1, fun _ => hw _ hgl.1.1⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The *natural domain* `ND_op = L^ext_op × VAL_Obj` (CW23, Definition 7.9). -/
def ND (m : Fin X.k) : Set (OW α (X.op m).ext X.val) :=
  {c | (∀ y, c.1 y ∈ wordsOver ((X.op m).G.H.A y.1 : Set α)) ∧ c.2 ∈ X.VAL σ}

open Classical in
/-- the word of the operation `m` with the given external and value words and `1` on the
internal tapes -/
noncomputable def mkWord (m : Fin X.k) (c : OW α (X.op m).ext X.val) : (X.op m).G.W :=
  fun i => if h : i.1 ∈ (X.op m).ext then c.1 ⟨i.1, h⟩
    else if h' : i.1 ∈ X.val then c.2 ⟨i.1, h'⟩ else 1

theorem extOf_mkWord (m : Fin X.k) (c : OW α (X.op m).ext X.val) :
    X.extOf m (X.mkWord m c) = c.1 := by
  funext y
  rw [extOf_apply]
  simp [mkWord, y.2]

theorem valOf_mkWord (m : Fin X.k) (c : OW α (X.op m).ext X.val) :
    X.valOf m (X.mkWord m c) = c.2 := by
  funext y
  have hy : y.1 ∈ (X.op m).val := (X.val_eq m).symm ▸ y.2
  have hne : y.1 ∉ (X.op m).ext := fun h => Finset.disjoint_left.1 (X.op m).disjoint h hy
  rw [valOf_apply]
  simp [mkWord, hne, y.2]

theorem mkWord_mem_ND1 {m : Fin X.k} {c : OW α (X.op m).ext X.val} (hc : c ∈ X.ND σ m) :
    X.mkWord m c ∈ X.ND1 σ m := by
  refine ⟨(Graph.mem_L_iff _).2 fun i => ?_, by rw [valOf_mkWord]; exact hc.2,
    fun i hie hiv => ?_⟩
  · by_cases hie : i.1 ∈ (X.op m).ext
    · simp only [mkWord, hie, ↓reduceDIte]
      exact hc.1 ⟨i.1, hie⟩
    · by_cases hiv : i.1 ∈ X.val
      · simp only [mkWord, hie, hiv, ↓reduceDIte]
        exact X.VAL_mem_words σ hc.2 m ⟨i.1, hiv⟩
      · simp only [mkWord, hie, hiv, ↓reduceDIte]
        exact one_mem _
  · have hiv' : i.1 ∉ X.val := fun h => hiv ((X.val_eq m).symm ▸ h)
    simp [mkWord, hie, hiv']

/-- **Lemma 7.12** (CW23): `IO_op` is an equivalence relation on `ND_op × SF_op`. -/
theorem lemma_7_12 (m : Fin X.k) :
    (∀ c c', X.IO σ m c c' → c.1 ∈ X.ND σ m ∧ c'.1 ∈ X.ND σ m) ∧
      (∀ c, c.1 ∈ X.ND σ m → X.IO σ m c c) ∧ (∀ c c', X.IO σ m c c' → X.IO σ m c' c) ∧
      (∀ c c' c'', X.IO σ m c c' → X.IO σ m c' c'' → X.IO σ m c c'') := by
  refine ⟨fun c c' h => ?_, fun c hc => ?_, fun _ _ h => X.IO_symm σ h,
    fun _ _ _ h h' => X.IO_trans σ h h'⟩
  · obtain ⟨w₁, w₂, ⟨-, -, -, h₁, h₂⟩, e₁, e₂⟩ := h
    have hnd : ∀ w ∈ X.ND1 σ m, (X.extOf m w, X.valOf m w) ∈ X.ND σ m := fun w hw =>
      ⟨fun y => by
        change X.extOf m w y ∈ _
        rw [extOf_apply]
        exact (Graph.mem_L_iff _).1 hw.1 ⟨y.1, (X.op m).ext_sub y.2⟩, hw.2.1⟩
    exact ⟨e₁ ▸ hnd _ h₁, e₂ ▸ hnd _ h₂⟩
  · have hw := X.mkWord_mem_ND1 σ hc
    exact ⟨_, _, ⟨Graph.REACH_refl σ _ (X.ND1_sub_GL σ m hw), ⟨_, rfl⟩, ⟨_, rfl⟩, hw, hw⟩,
      Prod.ext (X.extOf_mkWord m _) (X.valOf_mkWord m _),
      Prod.ext (X.extOf_mkWord m _) (X.valOf_mkWord m _)⟩

theorem intTriv_mkWord (m : Fin X.k) (c : OW α (X.op m).ext X.val) :
    X.IntTriv m (X.mkWord m c) := fun i hie hiv => by
  have hiv' : i.1 ∉ X.val := fun h => hiv ((X.val_eq m).symm ▸ h)
  simp [mkWord, hie, hiv']

theorem mkWord_proj {m : Fin X.k} {w : (X.op m).G.W} (h : X.IntTriv m w) :
    X.mkWord m (X.extOf m w, X.valOf m w) = w :=
  X.eq_of_proj (X.intTriv_mkWord m _) h (X.extOf_mkWord m _) (X.valOf_mkWord m _)

/-- the configuration `(u ⊔ 1^int, s)` of the operation `m` for `(u, s) ∈ ND_op × SF_op` -/
noncomputable def cfg (m : Fin X.k) (c : OW α (X.op m).ext X.val × Bool) :
    (X.op m).G.W × (X.op m).S :=
  (X.mkWord m c.1, X.st m c.2)

theorem IO_nd1 {m : Fin X.k} {c c' : OW α (X.op m).ext X.val × Bool} (h : X.IO σ m c c') :
    X.mkWord m c.1 ∈ X.ND1 σ m ∧ X.mkWord m c'.1 ∈ X.ND1 σ m := by
  obtain ⟨w₁, w₂, ⟨-, -, -, h₁, h₂⟩, e₁, e₂⟩ := h
  rw [← e₁, ← e₂, X.mkWord_proj h₁.2.2, X.mkWord_proj h₂.2.2]
  exact ⟨h₁, h₂⟩

/-- `IO_op` is `REACH_op` read on `ND¹_op × SF_op` -/
theorem IO_iff_REACH {m : Fin X.k} {c c' : OW α (X.op m).ext X.val × Bool}
    (hc : X.mkWord m c.1 ∈ X.ND1 σ m) (hc' : X.mkWord m c'.1 ∈ X.ND1 σ m) :
    X.IO σ m c c' ↔ (X.cfg m c, X.cfg m c') ∈ (X.op m).G.REACH σ := by
  constructor
  · rintro ⟨w₁, w₂, ⟨hr, -, -, h₁, h₂⟩, e₁, e₂⟩
    have hm₁ : X.mkWord m c.1 = w₁ := by rw [← e₁]; exact X.mkWord_proj h₁.2.2
    have hm₂ : X.mkWord m c'.1 = w₂ := by rw [← e₂]; exact X.mkWord_proj h₂.2.2
    rw [cfg, cfg, hm₁, hm₂]
    exact hr
  · intro hr
    exact ⟨_, _, ⟨hr, ⟨_, rfl⟩, ⟨_, rfl⟩, hc, hc'⟩,
      Prod.ext (X.extOf_mkWord m _) (X.valOf_mkWord m _),
      Prod.ext (X.extOf_mkWord m _) (X.valOf_mkWord m _)⟩

/-- `C_IO ⊆ ND_op × SF_op` for a set `C` of configurations of the operation `m` (CW23,
Section 7): the pairs `(u, s)` with `(u ⊔ 1^int, s) ∈ C ∩ (ND¹_op × SF_op)` -/
def CIO (m : Fin X.k) (C : Set ((X.op m).G.W × (X.op m).S)) :
    Set (OW α (X.op m).ext X.val × Bool) :=
  {c | X.cfg m c ∈ C ∧ X.mkWord m c.1 ∈ X.ND1 σ m}

/-- an equivalence class of `REACH_op` -/
def IsREACHClass (m : Fin X.k) (C : Set ((X.op m).G.W × (X.op m).S)) : Prop :=
  ∃ c₀ : (X.op m).G.W × (X.op m).S, c₀.1 ∈ (X.op m).G.GL σ ∧ C = {c | (c₀, c) ∈ (X.op m).G.REACH σ}

/-- an equivalence class of `IO_op` -/
def IsIOClass (m : Fin X.k) (Q : Set (OW α (X.op m).ext X.val × Bool)) : Prop :=
  ∃ c₁, X.IO σ m c₁ c₁ ∧ Q = {c | X.IO σ m c₁ c}

/-- **Lemma 7.15 (1)** (CW23): for an equivalence class `C` of `REACH_op`, `C_IO` is empty or an
equivalence class of `IO_op`. -/
theorem lemma_7_15_1 {m : Fin X.k} {C : Set ((X.op m).G.W × (X.op m).S)}
    (hC : X.IsREACHClass σ m C) : X.CIO σ m C = ∅ ∨ X.IsIOClass σ m (X.CIO σ m C) := by
  obtain ⟨c₀, -, rfl⟩ := hC
  rcases (X.CIO σ m {c | (c₀, c) ∈ (X.op m).G.REACH σ}).eq_empty_or_nonempty with h | ⟨c₁, h₁, n₁⟩
  · exact Or.inl h
  refine Or.inr ⟨c₁, (X.IO_iff_REACH σ n₁ n₁).2 (Graph.REACH_refl σ _
    (Graph.REACH_gl σ _ h₁).2), Set.ext fun c => ⟨fun ⟨h, n⟩ => ?_, fun h => ?_⟩⟩
  · exact (X.IO_iff_REACH σ n₁ n).2 (Graph.REACH_trans σ _ (Graph.REACH_symm σ _ h₁) h)
  · have n := (X.IO_nd1 σ h).2
    exact ⟨Graph.REACH_trans σ _ h₁ ((X.IO_iff_REACH σ n₁ n).1 h), n⟩

/-- **Lemma 7.15 (2)** (CW23): every equivalence class `Q` of `IO_op` is `C_IO` for a unique
equivalence class `C` of `REACH_op`. -/
theorem lemma_7_15_2 {m : Fin X.k} {Q : Set (OW α (X.op m).ext X.val × Bool)}
    (hQ : X.IsIOClass σ m Q) : ∃! C, X.IsREACHClass σ m C ∧ X.CIO σ m C = Q := by
  obtain ⟨c₁, h₁, rfl⟩ := hQ
  have n₁ := (X.IO_nd1 σ h₁).1
  refine ⟨{c | (X.cfg m c₁, c) ∈ (X.op m).G.REACH σ},
    ⟨⟨_, X.ND1_sub_GL σ m n₁, rfl⟩, Set.ext fun c => ⟨fun ⟨h, n⟩ => ?_, fun h => ?_⟩⟩, ?_⟩
  · exact (X.IO_iff_REACH σ n₁ n).2 h
  · have n := (X.IO_nd1 σ h).2
    exact ⟨(X.IO_iff_REACH σ n₁ n).1 h, n⟩
  · rintro D ⟨⟨d₀, -, rfl⟩, hD⟩
    have : c₁ ∈ X.CIO σ m {c | (d₀, c) ∈ (X.op m).G.REACH σ} := by rw [hD]; exact h₁
    obtain ⟨hd, -⟩ := this
    ext c
    exact ⟨fun h => Graph.REACH_trans σ _ (Graph.REACH_symm σ _ hd) h,
      fun h => Graph.REACH_trans σ _ hd h⟩

/-- **Proposition 7.16** (CW23): if a family of sets of configurations of `op` is closed under
`IO_e` for every edge and covers `ND¹_op × SF_op`, then every pair of `IO_op` lies in one `C_{j,IO}`. -/
theorem prop_7_16 {m : Fin X.k} {J : Type*} (C : J → Set ((X.op m).G.W × (X.op m).S))
    (h₁ : ∀ j, ∀ e ∈ (X.op m).G.E, ∀ c c', (X.op m).G.IOe σ e c c' → (c ∈ C j ↔ c' ∈ C j))
    (h₂ : ∀ w ∈ X.ND1 σ m, ∀ p, ∃ j, (w, X.st m p) ∈ C j)
    {c c' : OW α (X.op m).ext X.val × Bool} (h : X.IO σ m c c') :
    ∃ j, c ∈ X.CIO σ m (C j) ∧ c' ∈ X.CIO σ m (C j) := by
  obtain ⟨n, n'⟩ := X.IO_nd1 σ h
  have hr := (X.IO_iff_REACH σ n n').1 h
  obtain ⟨j, hj⟩ := h₂ _ n c.2
  exact ⟨j, ⟨hj, n⟩, ⟨((X.op m).G.mem_iff_of_REACH σ (h₁ j) hr).1 hj, n'⟩⟩

/-- **Proposition 7.17** (CW23): if for every operation a family of sets of configurations is
closed under `IO_e` for every edge and its union meets `GL_op × SF_op` exactly in
`V_op × SF_op`, `V_op = L^ext_op × V × 1^int_op`, then `VAL_Obj` is disjoint from `V` or
contained in `V`. -/
theorem prop_7_17 (V : Set (Wd α X.val)) (J : Fin X.k → Type*)
    (C : ∀ m, J m → Set ((X.op m).G.W × (X.op m).S))
    (h₁ : ∀ m j, ∀ e ∈ (X.op m).G.E, ∀ c c', (X.op m).G.IOe σ e c c' → (c ∈ C m j ↔ c' ∈ C m j))
    (h₂ : ∀ m (w : (X.op m).G.W) p, w ∈ (X.op m).G.H.toSG.L →
      ((∃ j, (w, X.st m p) ∈ C m j) ↔ X.valOf m w ∈ V ∧ X.IntTriv m w)) :
    X.VAL σ ∩ V = ∅ ∨ X.VAL σ ⊆ V := by
  have key : ∀ v₁ v₂, Relation.EqvGen (X.ValEdge σ) v₁ v₂ → (v₁ ∈ V ↔ v₂ ∈ V) := by
    intro v₁ v₂ h
    induction h with
    | rel a b hab =>
      obtain ⟨m, c₁, c₂, ⟨hr, ⟨p, hp⟩, ⟨q, hq⟩, ht₁, ht₂⟩, rfl, rfl⟩ := hab
      have hgl := Graph.REACH_gl σ _ hr
      have hinv := (X.op m).G.mem_iff_of_REACH σ (C := {c | ∃ j, c ∈ C m j})
        (fun e he c c' hio => by
          show (∃ j, c ∈ C m j) ↔ ∃ j, c' ∈ C m j
          exact exists_congr fun j => h₁ m j e he c c' hio) hr
      have e₁ := h₂ m c₁.1 p hgl.1.1
      have e₂ := h₂ m c₂.1 q hgl.2.1
      rw [← hp] at e₁
      rw [← hq] at e₂
      exact ⟨fun ha => (e₂.1 (hinv.1 (e₁.2 ⟨ha, ht₁⟩))).1,
        fun hb => (e₁.1 (hinv.2 (e₂.2 ⟨hb, ht₂⟩))).1⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  by_cases h1 : (fun _ => (1 : FreeGroup α)) ∈ V
  · exact Or.inr fun v hv => (key _ _ hv).1 h1
  · exact Or.inl (Set.eq_empty_of_forall_notMem fun v ⟨hv, hvV⟩ => h1 ((key _ _ hv).2 hvV))

/-- `IO^{p,q}_op` on the value words (for operations without external tapes) -/
def IOv (m : Fin X.k) (p q : Bool) (v₁ v₂ : Wd α X.val) : Prop :=
  ∃ e₁ e₂, X.IO σ m ((e₁, v₁), p) ((e₂, v₂), q)

/-- A *counter* (CW23, Definition 7.18): an object with two operations `inc` (`m = 0`) and `check`
(`m = 1`) without external tapes and an enumeration `v` of `VAL_Obj` with `v₀ = 1` such that
`IO^{s,s} = IO^{f,f} = I` for both operations, `IO^{s,f}_inc = {(v_i, v_{i+1}) | i ≥ 0}` and
`IO^{s,f}_check = {(v_i, v_i) | i ≥ 1}`. -/
structure IsCounter (v : ℕ → Wd α X.val) : Prop where
  k_eq : X.k = 2
  noExt : ∀ m, (X.op m).ext = ∅
  injective : Function.Injective v
  range_eq : Set.range v = X.VAL σ
  zero : v 0 = fun _ => 1
  ss : ∀ m v₁ v₂, X.IOv σ m false false v₁ v₂ ↔ v₁ = v₂ ∧ v₁ ∈ X.VAL σ
  ff : ∀ m v₁ v₂, X.IOv σ m true true v₁ v₂ ↔ v₁ = v₂ ∧ v₁ ∈ X.VAL σ
  inc : ∀ v₁ v₂, X.IOv σ ⟨0, by omega⟩ false true v₁ v₂ ↔ ∃ i, v₁ = v i ∧ v₂ = v (i + 1)
  check : ∀ v₁ v₂, X.IOv σ ⟨1, by omega⟩ false true v₁ v₂ ↔ ∃ i, 1 ≤ i ∧ v₁ = v i ∧ v₂ = v i

/-- The *immutable* external tapes of the operation `m` (CW23, Definition 7.13): the tapes `a`
with `w₁(a) = w₂(a)` for all `(w₁, s₁, w₂, s₂) ∈ IO_op`. -/
noncomputable def semImm (m : Fin X.k) : Finset ι :=
  ((X.op m).ext.finite_toSet.subset (t := {a | a ∈ (X.op m).ext ∧
    ∀ (ha : a ∈ (X.op m).ext) (c c' : OW α (X.op m).ext X.val × Bool),
      X.IO σ m c c' → c.1.1 ⟨a, ha⟩ = c'.1.1 ⟨a, ha⟩}) fun _ h => h.1).toFinset

theorem mem_semImm {m : Fin X.k} {a : ι} : a ∈ X.semImm σ m ↔ a ∈ (X.op m).ext ∧
    ∀ (ha : a ∈ (X.op m).ext) (c c' : OW α (X.op m).ext X.val × Bool),
      X.IO σ m c c' → c.1.1 ⟨a, ha⟩ = c'.1.1 ⟨a, ha⟩ := by
  unfold semImm
  rw [Set.Finite.mem_toFinset]
  exact Iff.rfl

/-- **Lemma 7.22** (CW23): an external tape `i` of `op` that every action of `op` either does not
mention or mentions as an immutable variable is immutable in `op`. -/
theorem lemma_7_22 {m : Fin X.k} {i : ι} (hi : i ∈ (X.op m).ext)
    (h : ∀ e ∈ (X.op m).G.E, e.lab.Mentions i → e.lab.ImmVar i) : i ∈ X.semImm σ m := by
  refine (X.mem_semImm σ).2 ⟨hi, fun ha c c' hio => ?_⟩
  obtain ⟨w₁, w₂, ⟨hr, -⟩, e₁, e₂⟩ := hio
  rw [← e₁, ← e₂]
  show (X.op m).G.ext' w₁ i = (X.op m).G.ext' w₂ i
  rw [Graph.mem_REACH_iff] at hr
  obtain ⟨-, hr⟩ := hr
  have key : ∀ c₂, Relation.ReflTransGen ((X.op m).G.GStep σ) (w₁, X.st m c.2) c₂ →
      (X.op m).G.ext' w₁ i = (X.op m).G.ext' c₂.1 i := by
    intro c₂ hc
    induction hc with
    | refl => rfl
    | tail _ hs ih =>
      exact ih.trans (Graph.ext'_eq_of_gstep σ (X.op m).G ((X.op m).ext_sub hi) h hs)
  exact key _ hr

/-- the interface of `X`, with the immutable tapes of Definition 7.13 -/
noncomputable def semIface : Iface ι α where
  val := X.val
  k := X.k
  hw m := (X.op m).G.H
  ext m := (X.op m).ext
  imm m := X.semImm σ m
  imm_sub _ _ h := ((X.mem_semImm σ).1 h).1

/-- The semantic data of `X`: `VAL_Obj` and `IO_op` (Definitions 7.8 and 7.11); `IO_op` is
symmetric and transitive (Lemma 7.12). -/
noncomputable def semSem : Sem (X.semIface σ) where
  VAL := X.VAL σ
  one_mem_VAL := Relation.EqvGen.refl _
  IO := X.IO σ
  IO_val _ _ _ h := X.IO_val σ h
  IO_symm _ _ _ h := X.IO_symm σ h
  IO_trans _ _ _ _ h h' := X.IO_trans σ h h'
  imm_iff m a ha := by
    exact (X.mem_semImm σ (m := m)).trans ⟨fun h => h.2 ha, fun h => ⟨ha, fun _ => h⟩⟩

end Obj

end Semantics

/-! ### The levels -/

/-- A level of the hierarchy: available objects with interfaces and semantic data. -/
structure Level (ι α : Type u) where
  /-- the objects -/
  O : Type (u + 1)
  /-- the interfaces -/
  d : O → Iface ι α
  /-- the semantic data -/
  σ : ∀ o, Sem (d o)

/-- the next level: the objects of `L` and the objects built from instances of objects of `L` -/
noncomputable def Level.succ (L : Level ι α) : Level ι α where
  O := L.O ⊕ Obj L.O L.d
  d := Sum.elim L.d (Obj.semIface L.σ)
  σ
    | .inl o => L.σ o
    | .inr X => Obj.semSem L.σ X

variable (ι α) in
/-- the objects of degree `0` with their interfaces and semantic data -/
noncomputable def Level.zero : Level ι α :=
  ⟨Obj0 ι α, Obj.semIface (fun o : PEmpty.{u + 2} => o.elim),
    Obj.semSem (fun o : PEmpty.{u + 2} => o.elim)⟩

variable (ι α) in
/-- `SAvail ι α n`: the objects of degree at most `n` with their interfaces and semantic data
(CW23, Sections 6 and 7). Level `0` consists of the objects of degree `0`; level `n + 1` adds the
objects built from instances of objects of level `n`. -/
noncomputable def SAvail : ℕ → Level ι α
  | 0 => Level.zero ι α
  | n + 1 => (SAvail n).succ

/-! ### Degree `0` (Lemma 7.5) -/

section Deg0

variable (ι α) in
/-- the semantic data over no objects -/
def σ0 : ∀ o : PEmpty.{u + 2}, Sem ((PEmpty.elim : PEmpty.{u + 2} → Iface ι α) o) :=
  fun o => o.elim

namespace Graph

variable {S : Type} (G : Graph0 ι α S)

/-- At degree `0`, `GL_G = L_H`. -/
theorem GL_zero : G.GL (σ0 ι α) = G.H.toSG.L := by
  ext w
  simp [GL, G.INST_eq_empty_of_degree_zero]

/-- At degree `0`, a generic step is the identity or the application of an edge (CW23,
Lemma 7.5). -/
theorem gstep_zero {c c' : G.W × S} (h : G.GStep (σ0 ι α) c c') :
    c'.1 ∈ G.H.toSG.L ∧ (c = c' ∨ ∃ e : SGEdge G.H.toSG S,
      (⟨e.tail, e.head, .inl e.act⟩ : Edge PEmpty.{u + 2} PEmpty.elim G.H S) ∈ G.E ∧
        c.2 = e.tail ∧ e.act.Accepts c.1 ∧ c' = (e.act.trans c.1, e.head)) := by
  obtain ⟨⟨et, eh, el⟩, he, p, q, ht, hh, -, h2, hio⟩ := h
  obtain ⟨a, hl⟩ := G.lab_inl_of_degree_zero ⟨et, eh, el⟩
  simp only at hl
  subst hl
  refine ⟨by rw [← G.GL_zero]; exact h2, ?_⟩
  cases p <;> cases q <;> simp only [LIO, LIO0] at hio
  · exact Or.inl (Prod.ext hio (ht.trans hh.symm))
  · exact Or.inr ⟨⟨et, eh, a⟩, he, ht, hio.1, Prod.ext hio.2 hh⟩
  · exact Or.inr ⟨⟨eh, et, a.inv⟩, G.inv_mem _ he a rfl, ht, hio.1, Prod.ext hio.2 hh⟩
  · exact Or.inl (Prod.ext hio (ht.trans hh.symm))

theorem gstep_of_step {e : SGEdge G.H.toSG S}
    (he : (⟨e.tail, e.head, .inl e.act⟩ : Edge PEmpty.{u + 2} PEmpty.elim G.H S) ∈ G.E)
    {w : G.W} (hw : w ∈ G.H.toSG.L) (hacc : e.act.Accepts w) :
    G.GStep (σ0 ι α) (w, e.tail) (e.act.trans w, e.head) :=
  ⟨_, he, false, true, rfl, rfl, by rw [G.GL_zero]; exact hw,
    by rw [G.GL_zero]; exact e.act.trans_mem hw,
    (show G.LIO0 e.act false true w (e.act.trans w) from ⟨hacc, rfl⟩)⟩

end Graph

namespace Op

variable (X : Op0 ι α)

/-- **Lemma 7.5** (CW23): at degree `0`, generic computations give the computations of
Section 5: `REACH_G` is `REACH` of the S-graph of Section 5 on `L_H × S`. -/
theorem REACH_zero_iff {w w' : X.G.W} {t t' : X.S} (hw : w ∈ X.G.H.toSG.L)
    (hw' : w' ∈ X.G.H.toSG.L) :
    ((w, t), (w', t')) ∈ X.G.REACH (σ0 ι α) ↔
      ((⟨w, hw⟩, t), (⟨w', hw'⟩, t')) ∈ X.toOperation.G.reach := by
  refine ((X.G.mem_REACH_iff (σ0 ι α)).trans ?_).trans
    (SGraph.mem_reach_iff X.toOperation.G (c := (⟨w, hw⟩, t)) (c' := (⟨w', hw'⟩, t'))).symm
  constructor
  · rintro ⟨-, h⟩
    have key : ∀ y, Relation.ReflTransGen (X.G.GStep (σ0 ι α)) (w, t) y →
        ∃ hy : y.1 ∈ X.G.H.toSG.L,
          Relation.ReflTransGen X.sgraph0.Step (⟨w, hw⟩, t) (⟨y.1, hy⟩, y.2) := by
      intro y hy
      induction hy with
      | refl => exact ⟨hw, .refl⟩
      | tail _ hst ih =>
        obtain ⟨hy, ih⟩ := ih
        obtain ⟨hz, hcases⟩ := X.G.gstep_zero hst
        refine ⟨hz, ?_⟩
        rcases hcases with heq | ⟨e, he, ht, hacc, heq⟩
        · subst heq
          exact ih
        · refine ih.tail ⟨e, he, ⟨ht, hacc⟩, ?_⟩
          subst heq
          rfl
    obtain ⟨_, h'⟩ := key _ h
    exact h'
  · intro h
    refine ⟨by rw [Graph.GL_zero]; exact hw, ?_⟩
    have key : ∀ c'' : X.toOperation.Conf,
        Relation.ReflTransGen X.sgraph0.Step (⟨w, hw⟩, t) c'' →
          Relation.ReflTransGen (X.G.GStep (σ0 ι α)) (w, t) (c''.1.1, c''.2) := by
      intro c'' h
      induction h with
      | refl => exact .refl
      | tail _ hst ih =>
        obtain ⟨e, he, ⟨ht, hacc⟩, rfl⟩ := hst
        refine ih.tail ?_
        have := X.G.gstep_of_step he (Subtype.property _) hacc
        rw [← ht] at this
        exact this
    exact key _ h

end Op

namespace Obj

variable (Y : Obj0 ι α)

theorem valEdge_zero_iff {v₁ v₂ : Wd α Y.val} :
    Y.ValEdge (σ0 ι α) v₁ v₂ ↔ Y.toSObject.ValEdge v₁ v₂ := by
  constructor
  · rintro ⟨m, c₁, c₂, ⟨hr, ⟨p, hp⟩, ⟨q, hq⟩, ht₁, ht₂⟩, rfl, rfl⟩
    have hgl := Graph.REACH_gl _ _ hr
    rw [Graph.GL_zero] at hgl
    refine ⟨m, (⟨c₁.1, hgl.1⟩, c₁.2), (⟨c₂.1, hgl.2⟩, c₂.2), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hp]; cases p
      exacts [Or.inl rfl, Or.inr rfl]
    · rw [hq]; cases q
      exacts [Or.inl rfl, Or.inr rfl]
    · intro i hi
      obtain ⟨h₁, h₂⟩ := (Y.op m).kind0_eq_int.1 hi
      exact ht₁ i h₁ h₂
    · intro i hi
      obtain ⟨h₁, h₂⟩ := (Y.op m).kind0_eq_int.1 hi
      exact ht₂ i h₁ h₂
    · exact (Op.REACH_zero_iff (Y.op m) hgl.1 hgl.2).1 hr
    · funext x
      exact (Y.valOf_apply m c₁.1 x).symm
    · funext x
      exact (Y.valOf_apply m c₂.1 x).symm
  · rintro ⟨m, c₁, c₂, ⟨h₁, h₂, ht₁, ht₂, hr⟩, rfl, rfl⟩
    have hsf : ∀ t, t ∈ (Y.toSObject.op m).SF → ∃ p, t = Y.st m p := by
      rintro t (rfl | rfl)
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    refine ⟨m, (c₁.1.1, c₁.2), (c₂.1.1, c₂.2),
      ⟨(Op.REACH_zero_iff (Y.op m) c₁.1.2 c₂.1.2).2 hr, hsf _ h₁, hsf _ h₂, fun i h h' => ?_,
        fun i h h' => ?_⟩, ?_, ?_⟩
    · exact ht₁ i ((Y.op m).kind0_eq_int.2 ⟨h, h'⟩)
    · exact ht₂ i ((Y.op m).kind0_eq_int.2 ⟨h, h'⟩)
    · funext x
      exact Y.valOf_apply m c₁.1.1 x
    · funext x
      exact Y.valOf_apply m c₂.1.1 x

/-- At degree `0`, the values of Section 7 are those of Section 5 (CW23, Lemma 7.5). -/
theorem VAL_zero : Y.VAL (σ0 ι α) = Y.toSObject.VAL := by
  have : Y.ValEdge (σ0 ι α) = Y.toSObject.ValEdge := by
    funext v₁ v₂
    exact propext Y.valEdge_zero_iff
  simp only [VAL, SObject.VAL, this]
  rfl

end Obj

end Deg0

end SStar

end SMachineEmulation
