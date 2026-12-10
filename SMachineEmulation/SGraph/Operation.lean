/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.Defs
import SMachineEmulation.Relation.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-!
# Operations and objects (CW23, Section 5, Definitions 5.1 and 5.2, Proposition 5.3)

Chornomaz–Wagner (arXiv:2304.07603), Section 5:

* the reachability relation `REACH_G` of an S-graph (`SGraph.reach`), an equivalence relation on
  configurations (`SGraph.isEqvRel_reach`), equal to the reflexive transitive closure of single
  steps (`SGraph.mem_reach_iff`); its restrictions are those of Section 4 (`CW.xRestrict`,
  `CW.yRestrict`, `CW.yRel`);
* paths, connectivity, and condition (O) (`SGraph.IsPath`, `SGraph.Connected`, `SGraph.CondO`), with
  a sufficient criterion (`SGraph.condO_of_regions`);
* operations (Definition 5.1, `Operation`), input-output computations, objects (Definition 5.2,
  `SObject`), the value graph and the values `VAL_Obj` (`SObject.VAL`);
* **Proposition 5.3** (`SObject.prop_5_3`);
* the natural domain, the relation `IO_op` and its properties, immutable tapes; proper operations
  (`Operation.toObject`).

## Choices

* A fragment of an edge *mentions* `i` when it is a nontrivial fragment with index `i`
  (`SGAction.Mentions`: `t(i, l) ≠ 1`, `t(i, r) ≠ 1` or `g(i) ≠ NA`). Every action contains the
  trivial fragments `[i → 1 i]`, `[i → i 1]` for all `i` it does not transform, so condition (O) and
  the proofs of Proposition 5.3 and Lemma 5.9 only make sense for nontrivial fragments.
* The tapes of an operation are classified by `kind : I → TapeKind` (external, value, internal).
* The operations of an object have their own index types; the common set of value tapes is a type
  `V` with, for each operation, a bijection onto its value tapes, and common alphabets `valA`.
* `IO_op` is defined on `ND¹_op × SF_op`, i.e. on full `L`-words whose internal coordinates are `1`
  (`SObject.IO`); the paper's `IO_op` on `ND_op × SF_op` forgets these coordinates, which is a
  bijection. `SObject.IO_eq_xRestrict` is the paper's `IO¹_op = REACH^{SF}|_{ND¹}`.
-/

namespace SMachineEmulation

open FreeGroup CW

universe u w v

variable {α : Type u} {I : Type w} {H : SGHardware α I} {S : Type v}

namespace SGAction

/-- `a` *mentions* `i`: one of its nontrivial fragments has index `i` (CW23, Definition 5.1). -/
def Mentions (a : SGAction H) (i : I) : Prop := a.tl i ≠ 1 ∨ a.tr i ≠ 1 ∨ a.g i ≠ none

theorem mentions_inv {a : SGAction H} {i : I} : a.inv.Mentions i ↔ a.Mentions i := by
  simp only [Mentions, inv_tl, inv_tr, inv_g, ne_eq, inv_eq_one, Option.map_eq_none_iff]

theorem mentions_of_g {a : SGAction H} {i : I} {u : FreeGroup α} (h : a.g i = some u) :
    a.Mentions i :=
  Or.inr (Or.inr (by simp [h]))

/-- An action that does not mention `i` leaves the coordinate `i` unchanged. -/
theorem trans_apply_of_not_mentions {a : SGAction H} {i : I} (h : ¬ a.Mentions i)
    (w : I → FreeGroup α) : a.trans w i = w i := by
  simp only [Mentions, not_or, not_not] at h
  simp [trans, h.1, h.2.1]

end SGAction

namespace SGraph

variable (G : SGraph H S)

/-- The S-graph with edges `B ∪ B⁻¹`, for a finite set `B` of edges. -/
def ofBase [Finite S] (B : Set (SGEdge H S)) (hB : B.Finite) : SGraph H S where
  finite_S := inferInstance
  E := B ∪ SGEdge.inv '' B
  finite_E := hB.union (hB.image _)
  inv_mem := by
    rintro e (he | ⟨e', he', rfl⟩)
    · exact Or.inr ⟨e, he, rfl⟩
    · rw [SGEdge.inv_inv]; exact Or.inl he'

theorem forall_mem_ofBase [Finite S] {B : Set (SGEdge H S)} {hB : B.Finite}
    {P : SGEdge H S → Prop} (h : ∀ e ∈ B, P e ∧ P e.inv) : ∀ e ∈ (ofBase B hB).E, P e := by
  rintro e (he | ⟨e', he', rfl⟩)
  · exact (h e he).1
  · exact (h e' he').2

/-! ### Reachability -/

/-- The reachability relation `REACH_G` (CW23, Section 5): `(c₁, c₂)` such that some computation of
`G` starts at `c₁` and ends at `c₂`. -/
def reach : SetRel (SGEdge.Conf H S) (SGEdge.Conf H S) :=
  {p | ∃ n, ∃ δ : G.Computation n, δ.c 0 = p.1 ∧ δ.c (Fin.last n) = p.2}

/-- one step of a computation -/
def Step (c c' : SGEdge.Conf H S) : Prop := ∃ e ∈ G.E, e.Applicable c ∧ e.apply c = c'

theorem Step.symm {c c' : SGEdge.Conf H S} (h : G.Step c c') : G.Step c' c := by
  obtain ⟨e, he, ha, rfl⟩ := h
  exact ⟨e.inv, G.inv_mem e he, ha.inv.1, ha.inv.2⟩

/-- Prepend an edge to a computation. -/
def Computation.cons {n : ℕ} (δ : G.Computation n) (c₀ : SGEdge.Conf H S) (e : SGEdge H S)
    (he : e ∈ G.E) (ha : e.Applicable c₀) (happ : e.apply c₀ = δ.c 0) : G.Computation (n + 1) where
  c := Fin.cons c₀ δ.c
  e := Fin.cons e δ.e
  mem i := by
    cases i using Fin.cases with
    | zero => exact he
    | succ j => exact δ.mem j
  app i := by
    cases i using Fin.cases with
    | zero => exact ha
    | succ j => exact δ.app j
  step i := by
    cases i using Fin.cases with
    | zero => exact happ.symm
    | succ j => exact δ.step j

theorem mem_reach_iff {c c' : SGEdge.Conf H S} :
    (c, c') ∈ G.reach ↔ Relation.ReflTransGen G.Step c c' := by
  constructor
  · rintro ⟨n, δ, h0, hn⟩
    subst h0 hn
    have : ∀ k : Fin (n + 1), Relation.ReflTransGen G.Step (δ.c 0) (δ.c k) := by
      intro k
      induction k using Fin.induction with
      | zero => exact .refl
      | succ i ih => exact ih.tail ⟨δ.e i, δ.mem i, δ.app i, (δ.step i).symm⟩
    exact this _
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨0, ⟨fun _ => c', fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0⟩, rfl, rfl⟩
    | @head c₀ c₁ hstep _ ih =>
      obtain ⟨e, he, ha, happ⟩ := hstep
      obtain ⟨n, δ, h0, hn⟩ := ih
      replace h0 : δ.c 0 = c₁ := h0
      exact ⟨n + 1, Computation.cons G δ c₀ e he ha (happ.trans h0.symm), rfl, hn⟩

theorem reach_symm {c c' : SGEdge.Conf H S} (h : (c, c') ∈ G.reach) : (c', c) ∈ G.reach := by
  rw [mem_reach_iff] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact Relation.ReflTransGen.head (Step.symm G hs) ih

theorem reach_trans {c₁ c₂ c₃ : SGEdge.Conf H S} (h : (c₁, c₂) ∈ G.reach)
    (h' : (c₂, c₃) ∈ G.reach) : (c₁, c₃) ∈ G.reach :=
  (G.mem_reach_iff).2 (((G.mem_reach_iff).1 h).trans ((G.mem_reach_iff).1 h'))

theorem reach_refl (c : SGEdge.Conf H S) : (c, c) ∈ G.reach := (G.mem_reach_iff).2 .refl

/-- `REACH_G` is an equivalence relation on the configurations of `G` (CW23, Section 5). -/
theorem isEqvRel_reach : IsEqvRel G.reach :=
  ⟨⟨G.reach_refl⟩, ⟨fun _ _ h => G.reach_symm h⟩, ⟨fun _ _ _ h h' => G.reach_trans h h'⟩⟩

/-- One application of an edge gives a pair in `REACH_G`. -/
theorem mem_reach_of_edge {c c' : SGEdge.Conf H S} {e : SGEdge H S} (he : e ∈ G.E)
    (ht : c.2 = e.tail) (hacc : e.act.Accepts c.1)
    (hw : ∀ i, (c'.1 : I → FreeGroup α) i = e.act.tl i * (c.1 : I → FreeGroup α) i * e.act.tr i)
    (hs : c'.2 = e.head) : (c, c') ∈ G.reach := by
  refine (G.mem_reach_iff).2 (Relation.ReflTransGen.single ⟨e, he, ⟨ht, hacc⟩, ?_⟩)
  exact Prod.ext (Subtype.ext (funext fun i => (hw i).symm)) hs.symm

/-! ### Steps on plain words

To reason about reachability it is convenient to work with pairs `(w, s)` where `w` is any
`I`-tuple of group words (membership in `L_H` is preserved by edges, see
`SGraph.mem_reach_iff_fstep`). -/

/-- one step along an edge of `B`, on pairs `(w, s)` of plain words and states -/
def StepIn (B : Set (SGEdge H S)) (p q : (I → FreeGroup α) × S) : Prop :=
  ∃ e ∈ B, p.2 = e.tail ∧ e.act.Accepts p.1 ∧ q = (e.act.trans p.1, e.head)

theorem stepIn_of {B : Set (SGEdge H S)} {e : SGEdge H S} {p q : (I → FreeGroup α) × S}
    (he : e ∈ B) (ht : p.2 = e.tail) (hacc : e.act.Accepts p.1)
    (hq : ∀ i, q.1 i = e.act.tl i * p.1 i * e.act.tr i) (hs : q.2 = e.head) : StepIn B p q :=
  ⟨e, he, ht, hacc, Prod.ext (funext hq) hs⟩

/-- one step of `G` on pairs of plain words and states -/
def FStep : (I → FreeGroup α) × S → (I → FreeGroup α) × S → Prop := StepIn G.E

/-- Reachability in `G` is the reflexive transitive closure of steps on plain words. -/
theorem mem_reach_iff_fstep {c c' : SGEdge.Conf H S} :
    (c, c') ∈ G.reach ↔ Relation.ReflTransGen G.FStep (c.1.1, c.2) (c'.1.1, c'.2) := by
  rw [mem_reach_iff]
  constructor
  · intro h
    refine Relation.ReflTransGen.lift (fun c : SGEdge.Conf H S => (c.1.1, c.2)) ?_ _ _ h
    rintro d d' ⟨e, he, ⟨ht, hacc⟩, rfl⟩
    exact ⟨e, he, ht, hacc, rfl⟩
  · intro h
    suffices ∀ q, Relation.ReflTransGen G.FStep (c.1.1, c.2) q →
        ∃ hq : q.1 ∈ H.L, Relation.ReflTransGen G.Step c (⟨q.1, hq⟩, q.2) by
      obtain ⟨_, h'⟩ := this _ h
      exact h'
    intro q hq
    induction hq with
    | refl => exact ⟨c.1.2, .refl⟩
    | tail _ hstep ih =>
      obtain ⟨hb, hr⟩ := ih
      obtain ⟨e, he, ht, hacc, rfl⟩ := hstep
      exact ⟨e.act.trans_mem hb, hr.tail ⟨e, he, ⟨ht, hacc⟩, rfl⟩⟩

theorem fstep_symm {p q : (I → FreeGroup α) × S} (h : G.FStep p q) : G.FStep q p := by
  obtain ⟨e, he, ht, hacc, rfl⟩ := h
  exact ⟨e.inv, G.inv_mem e he, rfl, hacc.inv.1, Prod.ext hacc.inv.2.symm ht⟩

theorem reflTransGen_fstep_symm {p q : (I → FreeGroup α) × S}
    (h : Relation.ReflTransGen G.FStep p q) : Relation.ReflTransGen G.FStep q p := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact Relation.ReflTransGen.head (G.fstep_symm hs) ih

/-- The steps of `ofBase B` are the steps along edges of `B`, in either direction. -/
theorem fstep_ofBase_iff [Finite S] {B : Set (SGEdge H S)} {hB : B.Finite}
    {p q : (I → FreeGroup α) × S} :
    (ofBase B hB).FStep p q ↔ StepIn B p q ∨ StepIn B q p := by
  constructor
  · rintro ⟨e, he | ⟨e', he', rfl⟩, ht, hacc, rfl⟩
    · exact Or.inl ⟨e, he, ht, hacc, rfl⟩
    · have hacc' : e'.act.inv.Accepts p.1 := hacc
      refine Or.inr ⟨e', he', rfl, ?_, ?_⟩
      · have := hacc'.inv.1
        rwa [SGAction.inv_inv] at this
      · have := hacc'.inv.2
        rw [SGAction.inv_inv] at this
        exact Prod.ext this.symm ht
  · rintro (⟨e, he, ht, hacc, rfl⟩ | ⟨e, he, ht, hacc, rfl⟩)
    · exact ⟨e, Or.inl he, ht, hacc, rfl⟩
    · exact ⟨e.inv, Or.inr ⟨e, he, rfl⟩, rfl, hacc.inv.1, Prod.ext hacc.inv.2.symm ht⟩

/-- A step along an edge of `B` is a step of `ofBase B`. -/
theorem fstep_ofBase_of_stepIn [Finite S] {B : Set (SGEdge H S)} {hB : B.Finite}
    {p q : (I → FreeGroup α) × S} (h : StepIn B p q) : (ofBase B hB).FStep p q :=
  fstep_ofBase_iff.2 (Or.inl h)

namespace Computation

variable {G} {n : ℕ}

/-- If no edge before position `k` mentions `i`, the coordinate `i` at `k` is the initial one. -/
theorem coord_eq (δ : G.Computation n) (i : I) (k : Fin (n + 1))
    (h : ∀ j : Fin n, j.castSucc < k → ¬ (δ.e j).act.Mentions i) :
    ((δ.c k).1 : I → FreeGroup α) i = ((δ.c 0).1 : I → FreeGroup α) i := by
  induction k using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [δ.step j]
    change (δ.e j).act.trans (δ.c j.castSucc).1 i = _
    rw [SGAction.trans_apply_of_not_mentions (h j (Fin.castSucc_lt_succ (i := j)))]
    exact ih fun j' hj' => h j' (lt_trans hj' (Fin.castSucc_lt_succ (i := j)))

end Computation

/-! ### Paths and condition (O) -/

/-- `es = e₁, …, e_N` is a path in `G` from `s₁` to `s₂`. -/
def IsPath {N : ℕ} (es : Fin N → SGEdge H S) (s₁ s₂ : S) : Prop :=
  ∃ st : Fin (N + 1) → S, st 0 = s₁ ∧ st (Fin.last N) = s₂ ∧
    ∀ j, es j ∈ G.E ∧ (es j).tail = st j.castSucc ∧ (es j).head = st j.succ

/-- The computation path of a computation is a path (CW23, Definition 3.3). -/
theorem Computation.isPath {n : ℕ} (δ : G.Computation n) :
    G.IsPath δ.e (δ.c 0).2 (δ.c (Fin.last n)).2 :=
  ⟨fun j => (δ.c j).2, rfl, rfl,
    fun j => ⟨δ.mem j, (δ.tail_head j).1.symm, (δ.tail_head j).2.symm⟩⟩

/-- `s₁` and `s₂` are joined by an edge of `G` -/
def Adj (s₁ s₂ : S) : Prop := ∃ e ∈ G.E, e.tail = s₁ ∧ e.head = s₂

theorem Adj.symm {s₁ s₂ : S} (h : G.Adj s₁ s₂) : G.Adj s₂ s₁ := by
  obtain ⟨e, he, rfl, rfl⟩ := h
  exact ⟨e.inv, G.inv_mem e he, rfl, rfl⟩

theorem exists_isPath_of_reflTransGen {s₁ s₂ : S} (h : Relation.ReflTransGen G.Adj s₁ s₂) :
    ∃ N, ∃ es : Fin N → SGEdge H S, G.IsPath es s₁ s₂ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun i => i.elim0, fun _ => s₂, rfl, rfl, fun j => j.elim0⟩
  | @head a b hadj _ ih =>
    obtain ⟨e, he, ht, hh⟩ := hadj
    obtain ⟨N, es, st, h0, hN, hes⟩ := ih
    refine ⟨N + 1, (Fin.cons e es : Fin (N + 1) → SGEdge H S),
      (Fin.cons a st : Fin (N + 2) → S), rfl, ?_, fun j => ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]; exact hN
    · cases j using Fin.cases with
      | zero =>
        refine ⟨he, ht, ?_⟩
        rw [show (Fin.succ 0 : Fin (N + 2)) = (0 : Fin (N + 1)).succ from rfl, Fin.cons_succ, h0]
        exact hh
      | succ j =>
        rw [Fin.cons_succ, ← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact hes j

/-- The underlying directed graph of `G` is (strongly) connected. -/
def Connected : Prop := ∀ s₁ s₂ : S, ∃ N, ∃ es : Fin N → SGEdge H S, G.IsPath es s₁ s₂

/-- `G` is connected if every state can be reached from one state `s₀` by edges. -/
theorem connected_of (s₀ : S) (h : ∀ t, Relation.ReflTransGen G.Adj s₀ t) : G.Connected := by
  intro s₁ s₂
  have hsymm : ∀ {a b : S}, Relation.ReflTransGen G.Adj a b → Relation.ReflTransGen G.Adj b a := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (Adj.symm G hbc) ih
  exact G.exists_isPath_of_reflTransGen ((hsymm (h s₁)).trans (h s₂))

/-- **Condition (O)** of CW23, Definition 5.1, for the internal tapes `internal` and the states
`s`, `f`: on every path between states of `{s, f}` that mentions an internal tape `i`, there are
positions `l₁ ≤ l₂` with `[i = 1] ∈ e_{l₁}` and `[i = 1] ∈ e_{l₂}⁻¹` such that no edge outside
`[l₁, l₂]` mentions `i`. -/
def CondO (internal : I → Prop) (s f : S) : Prop :=
  ∀ ⦃N : ℕ⦄ (es : Fin N → SGEdge H S) ⦃s₁ s₂ : S⦄, (s₁ = s ∨ s₁ = f) → (s₂ = s ∨ s₂ = f) →
    G.IsPath es s₁ s₂ → ∀ i, internal i → (∃ j, (es j).act.Mentions i) →
      ∃ l₁ l₂ : Fin N, l₁ ≤ l₂ ∧ (es l₁).act.g i = some 1 ∧ (es l₂).act.inv.g i = some 1 ∧
        ∀ m, (m < l₁ ∨ l₂ < m) → ¬ (es m).act.Mentions i

/-- A criterion for condition (O): for each internal tape `i`, a set `R i` of states containing
`s` and `f` such that every edge with tail in `R i` either has the guard `[i = 1]`, or does not
mention `i` and has its head in `R i`. (`R i` contains the states reachable from `{s, f}` without
mentioning `i`.) -/
theorem condO_of_regions {internal : I → Prop} {s f : S} (R : I → Set S)
    (hs : ∀ i, internal i → s ∈ R i) (hf : ∀ i, internal i → f ∈ R i)
    (hR : ∀ i, internal i → ∀ e ∈ G.E, e.tail ∈ R i →
      e.act.g i = some 1 ∨ (e.head ∈ R i ∧ ¬ e.act.Mentions i)) :
    G.CondO internal s f := by
  classical
  intro N es s₁ s₂ h₁ h₂ hp i hi hex
  obtain ⟨st, h0, hN, hes⟩ := hp
  have hs₁ : s₁ ∈ R i := by rcases h₁ with rfl | rfl; exacts [hs i hi, hf i hi]
  have hs₂ : s₂ ∈ R i := by rcases h₂ with rfl | rfl; exacts [hs i hi, hf i hi]
  let M : Finset (Fin N) := Finset.univ.filter fun j => (es j).act.Mentions i
  have hM : M.Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  have notM : ∀ j, j ∉ M → ¬ (es j).act.Mentions i := fun j hj hm =>
    hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)
  have inM : ∀ j, j ∈ M → (es j).act.Mentions i := fun j hj => (Finset.mem_filter.1 hj).2
  -- states before the first mention lie in `R i`
  have pre : ∀ k : Fin (N + 1), (∀ j : Fin N, j.castSucc < k → ¬ (es j).act.Mentions i) →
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
      · exact absurd (SGAction.mentions_of_g hg) hj
      · rw [← (hes j).2.2]; exact hh
  -- states after the last mention lie in `R i`
  have suf : ∀ k : Fin (N + 1), (∀ j : Fin N, k ≤ j.castSucc → ¬ (es j).act.Mentions i) →
      st k ∈ R i := by
    intro k
    induction k using Fin.reverseInduction with
    | last => intro _; rw [hN]; exact hs₂
    | cast j ih =>
      intro h
      have hj := h j le_rfl
      have hhead : (es j).head ∈ R i := by
        rw [(hes j).2.2]
        exact ih fun j' hj' => h j' (le_trans (Fin.castSucc_lt_succ (i := j)).le hj')
      rcases hR i hi (es j).inv (G.inv_mem _ (hes j).1) hhead with hg | ⟨ht, -⟩
      · exact absurd (SGAction.mentions_inv.1 (SGAction.mentions_of_g hg)) hj
      · rw [← (hes j).2.1]; exact ht
  refine ⟨M.min' hM, M.max' hM, M.min'_le _ (M.max'_mem hM), ?_, ?_, ?_⟩
  · have hlm := inM _ (M.min'_mem hM)
    have htail : (es (M.min' hM)).tail ∈ R i := by
      rw [(hes _).2.1]
      refine pre _ fun j hj hmj => ?_
      have := M.min'_le j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmj⟩)
      exact absurd (Fin.castSucc_lt_castSucc_iff.1 hj) (not_lt.2 this)
    rcases hR i hi _ (hes _).1 htail with hg | ⟨-, hn⟩
    · exact hg
    · exact absurd hlm hn
  · have hlm := inM _ (M.max'_mem hM)
    have hhead : (es (M.max' hM)).head ∈ R i := by
      rw [(hes _).2.2]
      refine suf _ fun j hj hmj => ?_
      have := M.le_max' j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmj⟩)
      have hlt : M.max' hM < j := by
        rw [Fin.le_def] at hj
        rw [Fin.le_def] at this
        rw [Fin.lt_def]
        simp only [Fin.val_succ, Fin.val_castSucc] at hj
        omega
      exact absurd this (not_le.2 hlt)
    rcases hR i hi _ (G.inv_mem _ (hes _).1) hhead with hg | ⟨-, hn⟩
    · exact hg
    · exact absurd (SGAction.mentions_inv.2 hlm) hn
  · intro m hm hmi
    rcases hm with hm | hm
    · exact absurd (M.min'_le m (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmi⟩)) (not_le.2 hm)
    · exact absurd (M.le_max' m (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmi⟩)) (not_le.2 hm)

end SGraph

/-! ### Operations and objects -/

/-- The kinds of tapes of an operation: external, value, internal (CW23, Definition 5.1). -/
inductive TapeKind
  | ext
  | val
  | int
  deriving DecidableEq

/-- An *operation* `op = (G, I^ext, I^val, I^int, s, f)` (CW23, Definition 5.1): a connected S-graph
with a partition of its tapes and two states `s`, `f` satisfying condition (O). -/
structure Operation (α : Type u) where
  /-- the index type -/
  I : Type w
  /-- the hardware -/
  H : SGHardware α I
  /-- the states -/
  S : Type v
  /-- the S-graph -/
  G : SGraph H S
  /-- the partition of the tapes -/
  kind : I → TapeKind
  /-- the starting state -/
  s : S
  /-- the finishing state -/
  f : S
  connected : G.Connected
  condO : G.CondO (fun i => kind i = .int) s f

namespace Operation

variable (op : Operation.{u, w, v} α)

/-- the configurations of `op` -/
abbrev Conf := SGEdge.Conf op.H op.S

/-- `SF_op = {s, f}` -/
def SF : Set op.S := {op.s, op.f}

/-- the internal coordinates of `w` are trivial -/
def IntTrivial (w : op.I → FreeGroup α) : Prop := ∀ i, op.kind i = .int → w i = 1

/-- There is an *input-output computation* of `op` between `c₁` and `c₂` (CW23, Section 5): a
computation between configurations with states in `SF_op` whose internal coordinates are `1`. -/
def IsIO (c₁ c₂ : op.Conf) : Prop :=
  c₁.2 ∈ op.SF ∧ c₂.2 ∈ op.SF ∧ op.IntTrivial c₁.1 ∧ op.IntTrivial c₂.1 ∧ (c₁, c₂) ∈ op.G.reach

end Operation

/-- An *object* `Obj = (I^val, op₁, …, op_k)` (CW23, Definition 5.2): operations with the same value
tapes (a type `V` with a bijection onto the value tapes of each operation) and the same alphabets on
them. -/
structure SObject (α : Type u) where
  /-- the value tapes -/
  V : Type w
  /-- the alphabets of the value tapes -/
  valA : V → Set α
  /-- the number of operations -/
  k : ℕ
  /-- the operations -/
  op : Fin k → Operation.{u, w, v} α
  /-- the value tapes of each operation -/
  val : ∀ m, V ≃ {i : (op m).I // (op m).kind i = .val}
  val_A : ∀ m x, (op m).H.A (val m x).1 = valA x

namespace SObject

variable (Obj : SObject.{u, w, v} α)

/-- the value language `L^val_Obj` -/
def Lval : Set (Obj.V → FreeGroup α) := {v | ∀ x, v x ∈ wordsOver (Obj.valA x)}

/-- the value coordinates of an `L`-word of an operation -/
def restr (m : Fin Obj.k) (w : (Obj.op m).I → FreeGroup α) : Obj.V → FreeGroup α :=
  fun x => w (Obj.val m x).1

theorem restr_mem (m : Fin Obj.k) (w : (Obj.op m).H.L) : Obj.restr m w ∈ Obj.Lval := fun x => by
  rw [← Obj.val_A m x]; exact w.2 _

/-- The edges of the value graph `G^val_Obj` (CW23, Section 5): `v₁, v₂` are joined if an
input-output computation of an operation of `Obj` connects words with these value coordinates. -/
def ValEdge (v₁ v₂ : Obj.V → FreeGroup α) : Prop :=
  ∃ m, ∃ c₁ c₂ : (Obj.op m).Conf, (Obj.op m).IsIO c₁ c₂ ∧ Obj.restr m c₁.1 = v₁ ∧
    Obj.restr m c₂.1 = v₂

/-- The values `VAL_Obj` (CW23, Section 5): the connected component of the initial value `1` in
`G^val_Obj`. -/
def VAL : Set (Obj.V → FreeGroup α) := {v | Relation.EqvGen Obj.ValEdge 1 v}

theorem one_mem_VAL : (1 : Obj.V → FreeGroup α) ∈ Obj.VAL := Relation.EqvGen.refl _

theorem VAL_subset_Lval : Obj.VAL ⊆ Obj.Lval := by
  have key : ∀ v₁ v₂, Relation.EqvGen Obj.ValEdge v₁ v₂ → (v₁ ∈ Obj.Lval ↔ v₂ ∈ Obj.Lval) := by
    intro v₁ v₂ h
    induction h with
    | rel a b hab =>
      obtain ⟨m, c₁, c₂, -, rfl, rfl⟩ := hab
      exact ⟨fun _ => Obj.restr_mem m c₂.1, fun _ => Obj.restr_mem m c₁.1⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  intro v hv
  exact (key 1 v hv).1 fun _ => one_mem _

/-- `ND¹_op = L^ext_op × VAL_Obj × 1^int_op`, as a set of `L`-words of `op` (CW23, Section 5). -/
def ND1 (m : Fin Obj.k) : Set (Obj.op m).H.L :=
  {w | Obj.restr m w ∈ Obj.VAL ∧ (Obj.op m).IntTrivial w}

/-- The key step of Proposition 5.3: if `c₁` reaches `c₂`, both with states in `SF_op`, and
`c₂ ∈ ND¹_op`, then `c₁ ∈ ND¹_op`. -/
theorem mem_ND1_of_reach (m : Fin Obj.k) {c₁ c₂ : (Obj.op m).Conf}
    (h : (c₁, c₂) ∈ (Obj.op m).G.reach) (h₁ : c₁.2 ∈ (Obj.op m).SF) (h₂ : c₂.2 ∈ (Obj.op m).SF)
    (hw : c₂.1 ∈ Obj.ND1 m) : c₁.1 ∈ Obj.ND1 m := by
  have hint : (Obj.op m).IntTrivial c₁.1 := by
    obtain ⟨n, δ, h0, hn⟩ := h
    replace h0 : δ.c 0 = c₁ := h0
    replace hn : δ.c (Fin.last n) = c₂ := hn
    intro i hi
    by_cases hex : ∃ j, (δ.e j).act.Mentions i
    · have hp := δ.isPath
      rw [h0, hn] at hp
      obtain ⟨l₁, l₂, hle, hg, hg₂, hout⟩ := (Obj.op m).condO δ.e h₁ h₂ hp i hi hex
      have hc := δ.coord_eq i l₁.castSucc
        (fun j hj => hout j (Or.inl (Fin.castSucc_lt_castSucc_iff.1 hj)))
      have hacc : ((δ.c l₁.castSucc).1 : (Obj.op m).I → FreeGroup α) i = 1 :=
        (δ.app l₁).2 i 1 hg
      rw [← h0, ← hc]
      exact hacc
    · simp only [not_exists] at hex
      have hc := δ.coord_eq i (Fin.last n) (fun j _ => hex j)
      rw [← h0, ← hc, hn]
      exact hw.2 i hi
  refine ⟨?_, hint⟩
  have hio : (Obj.op m).IsIO c₁ c₂ := ⟨h₁, h₂, hint, hw.2, h⟩
  exact Relation.EqvGen.trans _ _ _ hw.1
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨m, c₁, c₂, hio, rfl, rfl⟩))

/-- **CW23, Proposition 5.3.** `REACH^{SF_op}_op` is properly restricted to
`L^ext_op × VAL_Obj × 1^int_op`. -/
theorem prop_5_3 (m : Fin Obj.k) :
    IsProperXRestrict (yRestrict (Obj.op m).G.reach (Obj.op m).SF (Obj.op m).SF)
      (Obj.ND1 m) (Obj.ND1 m) := by
  rintro ⟨c₁, c₂⟩ ⟨⟨h, h₁, h₂⟩, hor⟩
  simp only [Set.mem_prod, Set.mem_univ, and_true]
  rcases hor with hw | hw
  · exact ⟨hw, Obj.mem_ND1_of_reach m ((Obj.op m).G.reach_symm h) h₂ h₁ hw⟩
  · exact ⟨Obj.mem_ND1_of_reach m h h₁ h₂ hw, hw⟩

/-- The relation `IO_op` (CW23, Section 5), on `ND¹_op × SF_op`: pairs of configurations with
states in `SF_op` and words in `ND¹_op` that are connected by a computation. -/
def IO (m : Fin Obj.k) : SetRel (Obj.op m).Conf (Obj.op m).Conf :=
  {p | p ∈ (Obj.op m).G.reach ∧ p.1.2 ∈ (Obj.op m).SF ∧ p.2.2 ∈ (Obj.op m).SF ∧
    p.1.1 ∈ Obj.ND1 m ∧ p.2.1 ∈ Obj.ND1 m}

/-- `IO¹_op = REACH^{SF_op}_op |_{ND¹_op}` (CW23, Section 5). -/
theorem IO_eq_xRestrict (m : Fin Obj.k) :
    Obj.IO m = xRestrict (yRestrict (Obj.op m).G.reach (Obj.op m).SF (Obj.op m).SF)
      (Obj.ND1 m) (Obj.ND1 m) := by
  ext ⟨c₁, c₂⟩
  constructor
  · rintro ⟨h, h₁, h₂, hw₁, -⟩
    exact ⟨⟨h, h₁, h₂⟩, Or.inl hw₁⟩
  · intro hp
    have := Obj.prop_5_3 m hp
    obtain ⟨⟨h, h₁, h₂⟩, -⟩ := hp
    simp only [Set.mem_prod, Set.mem_univ, and_true] at this
    exact ⟨h, h₁, h₂, this.1, this.2⟩

variable {Obj}

theorem IO_refl {m : Fin Obj.k} {c : (Obj.op m).Conf} (hs : c.2 ∈ (Obj.op m).SF)
    (hw : c.1 ∈ Obj.ND1 m) : (c, c) ∈ Obj.IO m :=
  ⟨(Obj.op m).G.reach_refl c, hs, hs, hw, hw⟩

theorem IO_symm {m : Fin Obj.k} {c₁ c₂ : (Obj.op m).Conf} (h : (c₁, c₂) ∈ Obj.IO m) :
    (c₂, c₁) ∈ Obj.IO m :=
  ⟨(Obj.op m).G.reach_symm h.1, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩

theorem IO_trans {m : Fin Obj.k} {c₁ c₂ c₃ : (Obj.op m).Conf} (h : (c₁, c₂) ∈ Obj.IO m)
    (h' : (c₂, c₃) ∈ Obj.IO m) : (c₁, c₃) ∈ Obj.IO m :=
  ⟨(Obj.op m).G.reach_trans h.1 h'.1, h.2.1, h'.2.2.1, h.2.2.2.1, h'.2.2.2.2⟩

/-- `(w₁, w₂) ∈ IO^{s₁,s₂}_op` iff `(w₂, w₁) ∈ IO^{s₂,s₁}_op` (CW23, Section 5). -/
theorem mem_yRel_IO_swap {m : Fin Obj.k} {s₁ s₂ : (Obj.op m).S} {w₁ w₂ : (Obj.op m).H.L} :
    (w₁, w₂) ∈ yRel (Obj.IO m) s₁ s₂ ↔ (w₂, w₁) ∈ yRel (Obj.IO m) s₂ s₁ :=
  ⟨IO_symm, IO_symm⟩

/-- `IO^{s,s}_op` and `IO^{f,f}_op` contain the identity of `ND_op` (CW23, Section 5). -/
theorem mem_yRel_IO_self {m : Fin Obj.k} {s₀ : (Obj.op m).S} (hs : s₀ ∈ (Obj.op m).SF)
    {w : (Obj.op m).H.L} (hw : w ∈ Obj.ND1 m) : (w, w) ∈ yRel (Obj.IO m) s₀ s₀ :=
  IO_refl (c := (w, s₀)) hs hw

variable (Obj)

/-- The tape `a` is *immutable* in the `m`-th operation (CW23, Section 5): `IO_op` does not change
it. -/
def Immutable (m : Fin Obj.k) (a : (Obj.op m).I) : Prop :=
  ∀ c₁ c₂, (c₁, c₂) ∈ Obj.IO m →
    ((c₁.1 : (Obj.op m).I → FreeGroup α) a) = (c₂.1 : (Obj.op m).I → FreeGroup α) a

end SObject

namespace Operation

variable (op : Operation.{u, w, v} α)

/-- An operation without value tapes, as an object with one operation (a *proper operation*,
CW23, Section 5). -/
def toObject (h : ∀ i, op.kind i ≠ .val) : SObject.{u, w, v} α where
  V := PEmpty
  valA := PEmpty.elim
  k := 1
  op _ := op
  val _ := { toFun := PEmpty.elim, invFun := fun i => absurd i.2 (h i.1),
             left_inv := fun x => x.elim, right_inv := fun i => absurd i.2 (h i.1) }
  val_A _ x := x.elim

theorem mem_ND1_toObject (h : ∀ i, op.kind i ≠ .val) (m : Fin (op.toObject h).k) {w : op.H.L} :
    w ∈ (op.toObject h).ND1 m ↔ op.IntTrivial w := by
  constructor
  · exact fun hw => hw.2
  · intro hw
    refine ⟨?_, hw⟩
    have : (op.toObject h).restr m w.1 = 1 := funext fun x => x.elim
    rw [this]
    exact (op.toObject h).one_mem_VAL

/-- The relation `IO_op` of an operation without value tapes (CW23, Section 5): pairs of
configurations joined by an input-output computation. -/
def properIO : SetRel op.Conf op.Conf := {p | op.IsIO p.1 p.2}

/-- For a proper operation, the relation `IO` of `SObject` is `properIO`. -/
theorem toObject_IO (h : ∀ i, op.kind i ≠ .val) (m : Fin (op.toObject h).k) :
    (op.toObject h).IO m = op.properIO := by
  ext ⟨c₁, c₂⟩
  constructor
  · rintro ⟨hr, h₁, h₂, hw₁, hw₂⟩
    exact ⟨h₁, h₂, hw₁.2, hw₂.2, hr⟩
  · rintro ⟨h₁, h₂, hw₁, hw₂, hr⟩
    exact ⟨hr, h₁, h₂, (op.mem_ND1_toObject h m).2 hw₁, (op.mem_ND1_toObject h m).2 hw₂⟩

end Operation

end SMachineEmulation
