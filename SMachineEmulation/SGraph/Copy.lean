/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.Operation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Set.Finite.Range

/-!
# The copy operation (CW23, Example 5.4, Lemmas 5.5 and 5.6)

Chornomaz–Wagner (arXiv:2304.07603), Section 5. For a finite set of letters `A`, the proper
operation `copy_A(a, b)` (Figure 3 of the paper) has external tapes `a`, `b`, internal tape `c`,
all with alphabet `A`, and states `s`, `s₁`, `s₂`, `f`; its edges are the following and their
inverses:

* `e₁ = (s, s₁)` with guards `[b = 1]`, `[c = 1]`;
* for `x ∈ A`, a loop at `s₁` with `[a → x⁻¹ a]`, `[c → c x]`;
* `e_t = (s₁, s₂)` with guards `[a = 1]`, `[b = 1]`;
* for `x ∈ A`, a loop at `s₂` with `[a → x a]`, `[b → x b]`, `[c → c x⁻¹]`;
* `e₂ = (s₂, f)` with guard `[c = 1]`.

Main results: `Copy.op` (the operation; condition (O) as in Example 5.4), `Copy.lemma_5_5_1`,
`Copy.lemma_5_5_2`, `Copy.lemma_5_5_3`, and Lemma 5.6 (`Copy.lemma_5_6_ss`, `Copy.lemma_5_6_ff`,
`Copy.lemma_5_6_sf`, `Copy.lemma_5_6_fs`, `Copy.lemma_5_6_immutable`).

The renaming conventions of Example 5.4 (`copy_A(i, j)` for other indices) are not formalized.
-/

namespace SMachineEmulation

open FreeGroup CW SGraph

universe u

namespace Copy

/-- the tapes `a`, `b` (external) and `c` (internal) of `copy_A(a, b)` -/
inductive Idx
  | a
  | b
  | c
  deriving DecidableEq, Fintype

/-- the states of `copy_A(a, b)` -/
inductive St
  | s
  | s₁
  | s₂
  | f
  deriving DecidableEq, Fintype

/-- the tuple with coordinates `u`, `v`, `w` at `a`, `b`, `c` -/
def mk3 {β : Type*} (u v w : β) : Idx → β
  | .a => u
  | .b => v
  | .c => w

@[simp] theorem mk3_a {β : Type*} (u v w : β) : mk3 u v w .a = u := rfl
@[simp] theorem mk3_b {β : Type*} (u v w : β) : mk3 u v w .b = v := rfl
@[simp] theorem mk3_c {β : Type*} (u v w : β) : mk3 u v w .c = w := rfl

theorem eq_mk3 {β : Type*} (w : Idx → β) : w = mk3 (w .a) (w .b) (w .c) := by
  funext i; cases i <;> rfl

variable {α : Type u} (A : Set α)

variable {A} in
theorem mk3_mem {u v w : FreeGroup α} (hu : u ∈ wordsOver A) (hv : v ∈ wordsOver A)
    (hw : w ∈ wordsOver A) : ∀ i, mk3 u v w i ∈ wordsOver A := by
  rintro (_ | _ | _) <;> assumption

/-- a guard whose defined values are `1` -/
theorem guard_mem {g : Idx → Option (FreeGroup α)} (hg : ∀ i u, g i = some u → u = 1) :
    ∀ i u, g i = some u → u ∈ wordsOver A := fun i u h => by
  rw [hg i u h]; exact one_mem _

variable {A} in
theorem of_mem (x : A) : of x.1 ∈ wordsOver A := of_mem_wordsOver x.2

variable {A} in
theorem of_inv_mem (x : A) : (of x.1)⁻¹ ∈ wordsOver A := inv_mem (of_mem x)

variable [Finite A]

/-- the hardware of `copy_A(a, b)`: every alphabet is `A` -/
def hw : SGHardware α Idx where
  A _ := A
  finite_I := inferInstance
  finite_A _ := Set.toFinite A

/-- `e₁ = (s, s₁)` with guards `[b = 1]`, `[c = 1]` -/
def e₁ : SGEdge (hw A) St where
  tail := .s
  head := .s₁
  act := ⟨1, 1, mk3 none (some 1) (some 1), fun _ => one_mem _, fun _ => one_mem _,
    guard_mem A (by rintro (_ | _ | _) u h <;> cases h <;> rfl)⟩

/-- the loop at `s₁` for `x ∈ A`, with `[a → x⁻¹ a]`, `[c → c x]` -/
def loop₁ (x : A) : SGEdge (hw A) St where
  tail := .s₁
  head := .s₁
  act := ⟨mk3 (of x.1)⁻¹ 1 1, mk3 1 1 (of x.1), fun _ => none,
    mk3_mem (of_inv_mem x) (one_mem _) (one_mem _), mk3_mem (one_mem _) (one_mem _) (of_mem x),
    fun _ _ h => nomatch h⟩

/-- `e_t = (s₁, s₂)` with guards `[a = 1]`, `[b = 1]` -/
def eₜ : SGEdge (hw A) St where
  tail := .s₁
  head := .s₂
  act := ⟨1, 1, mk3 (some 1) (some 1) none, fun _ => one_mem _, fun _ => one_mem _,
    guard_mem A (by rintro (_ | _ | _) u h <;> cases h <;> rfl)⟩

/-- the loop at `s₂` for `x ∈ A`, with `[a → x a]`, `[b → x b]`, `[c → c x⁻¹]` -/
def loop₂ (x : A) : SGEdge (hw A) St where
  tail := .s₂
  head := .s₂
  act := ⟨mk3 (of x.1) (of x.1) 1, mk3 1 1 (of x.1)⁻¹, fun _ => none,
    mk3_mem (of_mem x) (of_mem x) (one_mem _), mk3_mem (one_mem _) (one_mem _) (of_inv_mem x),
    fun _ _ h => nomatch h⟩

/-- `e₂ = (s₂, f)` with guard `[c = 1]` -/
def e₂ : SGEdge (hw A) St where
  tail := .s₂
  head := .f
  act := ⟨1, 1, mk3 none none (some 1), fun _ => one_mem _, fun _ => one_mem _,
    guard_mem A (by rintro (_ | _ | _) u h <;> cases h; rfl)⟩

/-- the edges of Figure 3 (without the inverse edges) -/
def base : Set (SGEdge (hw A) St) :=
  {e₁ A} ∪ Set.range (loop₁ A) ∪ {eₜ A} ∪ Set.range (loop₂ A) ∪ {e₂ A}

theorem base_finite : (base A).Finite :=
  ((((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_singleton _)).union
    (Set.finite_range _)).union (Set.finite_singleton _)

/-- the S-graph of `copy_A(a, b)` (CW23, Example 5.4, Figure 3) -/
def graph : SGraph (hw A) St := ofBase (base A) (base_finite A)

/-- The steps along the edges of Figure 3. -/
theorem stepIn_base {p q : (Idx → FreeGroup α) × St} (h : StepIn (base A) p q) :
    (p.2 = .s ∧ q.2 = .s₁ ∧ p.1 .b = 1 ∧ p.1 .c = 1 ∧ q.1 = p.1) ∨
    (∃ x : A, p.2 = .s₁ ∧ q.2 = .s₁ ∧
      q.1 = mk3 ((of x.1)⁻¹ * p.1 .a) (p.1 .b) (p.1 .c * of x.1)) ∨
    (p.2 = .s₁ ∧ q.2 = .s₂ ∧ p.1 .a = 1 ∧ p.1 .b = 1 ∧ q.1 = p.1) ∨
    (∃ x : A, p.2 = .s₂ ∧ q.2 = .s₂ ∧
      q.1 = mk3 (of x.1 * p.1 .a) (of x.1 * p.1 .b) (p.1 .c * (of x.1)⁻¹)) ∨
    (p.2 = .s₂ ∧ q.2 = .f ∧ p.1 .c = 1 ∧ q.1 = p.1) := by
  obtain ⟨e, he, ht, hacc, rfl⟩ := h
  rcases he with ((((rfl | ⟨x, rfl⟩) | rfl) | ⟨x, rfl⟩) | rfl)
  · refine Or.inl ⟨ht, rfl, hacc .b 1 rfl, hacc .c 1 rfl, funext fun i => ?_⟩
    simp [SGAction.trans, e₁]
  · refine Or.inr (Or.inl ⟨x, ht, rfl, funext fun i => ?_⟩)
    cases i <;> simp [SGAction.trans, loop₁]
  · refine Or.inr (Or.inr (Or.inl ⟨ht, rfl, hacc .a 1 rfl, hacc .b 1 rfl, funext fun i => ?_⟩))
    simp [SGAction.trans, eₜ]
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ht, rfl, funext fun i => ?_⟩)))
    cases i <;> simp [SGAction.trans, loop₂]
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, rfl, hacc .c 1 rfl, funext fun i => ?_⟩)))
    simp [SGAction.trans, e₂]

theorem e₁_mem : e₁ A ∈ base A := Or.inl (Or.inl (Or.inl (Or.inl rfl)))
theorem loop₁_mem (x : A) : loop₁ A x ∈ base A := Or.inl (Or.inl (Or.inl (Or.inr ⟨x, rfl⟩)))
theorem eₜ_mem : eₜ A ∈ base A := Or.inl (Or.inl (Or.inr rfl))
theorem loop₂_mem (x : A) : loop₂ A x ∈ base A := Or.inl (Or.inr ⟨x, rfl⟩)
theorem e₂_mem : e₂ A ∈ base A := Or.inr rfl

theorem connected : (graph A).Connected := by
  refine connected_of _ St.s fun t => ?_
  have h₁ : Relation.ReflTransGen (graph A).Adj .s .s₁ := .single ⟨e₁ A, Or.inl (e₁_mem A), rfl, rfl⟩
  have h₂ : Relation.ReflTransGen (graph A).Adj .s .s₂ := h₁.tail ⟨eₜ A, Or.inl (eₜ_mem A), rfl, rfl⟩
  have h₃ : Relation.ReflTransGen (graph A).Adj .s .f := h₂.tail ⟨e₂ A, Or.inl (e₂_mem A), rfl, rfl⟩
  cases t
  exacts [.refl, h₁, h₂, h₃]

/-- the partition of the tapes of `copy(a, b)`: `a`, `b` external, `c` internal -/
def kind : Idx → TapeKind := mk3 .ext .ext .int

theorem kind_eq_int {i : Idx} : kind i = .int ↔ i = .c := by
  cases i <;> simp [kind]

/-- Condition (O) for `copy` (CW23, Example 5.4): the only edges with tail in `SF` are `e₁` and
`e₂⁻¹`, and both carry the guard `[c = 1]`. -/
theorem condO : (graph A).CondO (fun i => kind i = .int) .s .f := by
  refine condO_of_regions _ (fun _ => {.s, .f}) (fun _ _ => Or.inl rfl) (fun _ _ => Or.inr rfl) ?_
  intro i hi
  rw [kind_eq_int] at hi
  subst hi
  refine forall_mem_ofBase fun e he => ?_
  rcases he with ((((rfl | ⟨x, rfl⟩) | rfl) | ⟨x, rfl⟩) | rfl) <;>
    simp [SGEdge.inv, e₁, loop₁, eₜ, loop₂, e₂]

/-- The proper operation `copy_A(a, b)` (CW23, Example 5.4). -/
def op : Operation.{u, 0, 0} α where
  I := Idx
  H := hw A
  S := St
  G := graph A
  kind := kind
  s := .s
  f := .f
  connected := connected A
  condO := condO A

theorem kind_ne_val : ∀ i, (op A).kind i ≠ .val := by
  rintro (_ | _ | _) <;> simp [op, kind]

/-- `copy_A` as an object (a proper operation) -/
def obj : SObject.{u, 0, 0} α := (op A).toObject (kind_ne_val A)

theorem intTrivial_iff {w : Idx → FreeGroup α} : (op A).IntTrivial w ↔ w .c = 1 :=
  ⟨fun h => h .c rfl, fun h i hi => by rw [show i = .c from kind_eq_int.1 hi]; exact h⟩

/-! ### Lemma 5.5 -/

theorem fstep_iff {p q : (Idx → FreeGroup α) × St} :
    (graph A).FStep p q ↔ StepIn (base A) p q ∨ StepIn (base A) q p := fstep_ofBase_iff

/-- the invariant of Lemma 5.5 (2) under one step -/
theorem stepIn_inv₂ {p q : (Idx → FreeGroup α) × St} (h : StepIn (base A) p q) :
    q.1 .c * q.1 .a = p.1 .c * p.1 .a := by
  rcases stepIn_base A h with ⟨-, -, -, -, h⟩ | ⟨x, -, -, h⟩ | ⟨-, -, -, -, h⟩ | ⟨x, -, -, h⟩ |
      ⟨-, -, -, h⟩ <;> rw [h] <;> simp [mul_assoc]

theorem reach_inv₂ {p q : (Idx → FreeGroup α) × St}
    (h : Relation.ReflTransGen (graph A).FStep p q) : q.1 .c * q.1 .a = p.1 .c * p.1 .a := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    rcases (fstep_iff A).1 hs with hs | hs
    · rw [stepIn_inv₂ A hs, ih]
    · rw [← stepIn_inv₂ A hs, ih]

/-- **CW23, Lemma 5.5 (2).** Along a computation of `copy`, `w_c w_a` is constant. -/
theorem lemma_5_5_2 {c₁ c₂ : SGEdge.Conf (hw A) St} (h : (c₁, c₂) ∈ (graph A).reach) :
    (c₁.1 : Idx → FreeGroup α) .c * (c₁.1 : Idx → FreeGroup α) .a =
      (c₂.1 : Idx → FreeGroup α) .c * (c₂.1 : Idx → FreeGroup α) .a :=
  (reach_inv₂ A ((mem_reach_iff_fstep _).1 h)).symm

/-- A step from `s` requires `w_b = w_c = 1`. -/
theorem fstep_from_s {p q : (Idx → FreeGroup α) × St} (h : (graph A).FStep p q)
    (hs : p.2 = .s) : p.1 .b = 1 ∧ p.1 .c = 1 := by
  rcases (fstep_iff A).1 h with h | h <;>
  rcases stepIn_base A h with ⟨h₁, h₂, h₃, h₄, -⟩ | ⟨x, h₁, h₂, -⟩ | ⟨h₁, h₂, -, -, -⟩ |
      ⟨x, h₁, h₂, -⟩ | ⟨h₁, h₂, -, -⟩ <;> simp_all

/-- **CW23, Lemma 5.5 (1).** A computation of `copy` from `(w₁, s)` with `w₁(b) ≠ 1` or
`w₁(c) ≠ 1` is trivial. -/
theorem lemma_5_5_1 {c₁ c₂ : SGEdge.Conf (hw A) St} (h : (c₁, c₂) ∈ (graph A).reach)
    (hs : c₁.2 = .s)
    (hw : (c₁.1 : Idx → FreeGroup α) .b ≠ 1 ∨ (c₁.1 : Idx → FreeGroup α) .c ≠ 1) : c₁ = c₂ := by
  rw [mem_reach_iff] at h
  rcases h.cases_head with h | ⟨d, hd, -⟩
  · exact h
  · obtain ⟨e, he, ha, rfl⟩ := hd
    have := fstep_from_s A (p := ((c₁.1 : Idx → FreeGroup α), c₁.2)) (q := (e.act.trans c₁.1, e.head))
      ⟨e, he, ha.1, ha.2, rfl⟩ hs
    exact absurd this (by tauto)

/-- the invariant of Lemma 5.5 (3) under one step -/
theorem fstep_inv₃ {p q : (Idx → FreeGroup α) × St} (h : (graph A).FStep p q)
    (hp : p.2 = .s₂ ∨ p.2 = .f) (hab : p.1 .a ≠ p.1 .b) :
    (q.2 = .s₂ ∨ q.2 = .f) ∧ (q.1 .a)⁻¹ * q.1 .b = (p.1 .a)⁻¹ * p.1 .b := by
  rcases (fstep_iff A).1 h with h | h
  · rcases stepIn_base A h with ⟨h₁, -, -, -, -⟩ | ⟨x, h₁, -, -⟩ | ⟨h₁, -, -, -, -⟩ |
        ⟨x, -, h₂, h⟩ | ⟨-, h₂, -, h⟩
    · rcases hp with hp | hp <;> simp_all
    · rcases hp with hp | hp <;> simp_all
    · rcases hp with hp | hp <;> simp_all
    · refine ⟨Or.inl h₂, ?_⟩
      rw [h]; simp [mul_assoc]
    · exact ⟨Or.inr h₂, by rw [h]⟩
  · rcases stepIn_base A h with ⟨-, h₂, -, -, -⟩ | ⟨x, -, h₂, -⟩ | ⟨h₁, -, ha, hb, h⟩ |
        ⟨x, h₁, -, h⟩ | ⟨h₁, -, -, h⟩
    · rcases hp with hp | hp <;> simp_all
    · rcases hp with hp | hp <;> simp_all
    · exact absurd (by rw [h, ha, hb]) hab
    · refine ⟨Or.inl h₁, ?_⟩
      rw [h]; simp [mul_assoc]
    · exact ⟨Or.inl h₁, by rw [h]⟩

/-- **CW23, Lemma 5.5 (3).** If a computation of `copy` starts at `(w₁, t₁)` with
`t₁ ∈ {s₂, f}` and `w₁(a) ≠ w₁(b)`, then it ends at `(w₂, t₂)` with `t₂ ∈ {s₂, f}` and
`w₂(a) ≠ w₂(b)`, and `w₁(a)⁻¹ w₁(b) = w₂(a)⁻¹ w₂(b)`. -/
theorem lemma_5_5_3 {c₁ c₂ : SGEdge.Conf (hw A) St} (h : (c₁, c₂) ∈ (graph A).reach)
    (ht : c₁.2 = .s₂ ∨ c₁.2 = .f)
    (hw : (c₁.1 : Idx → FreeGroup α) .a ≠ (c₁.1 : Idx → FreeGroup α) .b) :
    (c₂.2 = .s₂ ∨ c₂.2 = .f) ∧
      (c₂.1 : Idx → FreeGroup α) .a ≠ (c₂.1 : Idx → FreeGroup α) .b ∧
      ((c₁.1 : Idx → FreeGroup α) .a)⁻¹ * (c₁.1 : Idx → FreeGroup α) .b =
        ((c₂.1 : Idx → FreeGroup α) .a)⁻¹ * (c₂.1 : Idx → FreeGroup α) .b := by
  have hne : ((c₁.1 : Idx → FreeGroup α) .a)⁻¹ * (c₁.1 : Idx → FreeGroup α) .b ≠ 1 := by
    rwa [ne_eq, inv_mul_eq_one]
  have key : ∀ q, Relation.ReflTransGen (graph A).FStep ((c₁.1 : Idx → FreeGroup α), c₁.2) q →
      (q.2 = .s₂ ∨ q.2 = .f) ∧
        (q.1 .a)⁻¹ * q.1 .b = ((c₁.1 : Idx → FreeGroup α) .a)⁻¹ * (c₁.1 : Idx → FreeGroup α) .b := by
    intro q hq
    induction hq with
    | refl => exact ⟨ht, rfl⟩
    | @tail q₁ q₂ _ hs ih =>
      have hab : q₁.1 .a ≠ q₁.1 .b := fun he => hne (by rw [← ih.2, he, inv_mul_cancel])
      obtain ⟨h₁, h₂⟩ := fstep_inv₃ A hs ih.1 hab
      exact ⟨h₁, h₂.trans ih.2⟩
  obtain ⟨h₁, h₂⟩ := key _ ((mem_reach_iff_fstep _).1 h)
  dsimp only at h₁ h₂
  refine ⟨h₁, fun he => hne ?_, h₂.symm⟩
  rw [← h₂, he, inv_mul_cancel]

/-! ### Lemma 5.6 -/

/-- the loops at `s₁` read a word `u` of `F(A)` from tape `a` and write it on tape `c` -/
theorem reach_loop₁ {u : FreeGroup α} (hu : u ∈ wordsOver A) (v x y : FreeGroup α) :
    Relation.ReflTransGen (graph A).FStep (mk3 (u * v) x y, .s₁) (mk3 v x (y * u), .s₁) := by
  induction hu using Subgroup.closure_induction generalizing v y with
  | mem z hz =>
    obtain ⟨z, hz, rfl⟩ := hz
    refine .single (fstep_ofBase_of_stepIn
      (stepIn_of (loop₁_mem A ⟨z, hz⟩) rfl (fun _ _ h => nomatch h) (fun i => ?_) rfl))
    cases i <;> simp [loop₁]
  | one => simp only [one_mul, mul_one]; exact .refl
  | mul u₁ u₂ _ _ ih₁ ih₂ =>
    have := (ih₁ (u₂ * v) y).trans (ih₂ v (y * u₁))
    simpa [mul_assoc] using this
  | inv u _ ih =>
    have := (graph A).reflTransGen_fstep_symm (ih (u⁻¹ * v) (y * u⁻¹))
    simpa [mul_assoc] using this

/-- the loops at `s₂` move a word `u` of `F(A)` from tape `c` to the left of tapes `a` and `b` -/
theorem reach_loop₂ {u : FreeGroup α} (hu : u ∈ wordsOver A) (v x y : FreeGroup α) :
    Relation.ReflTransGen (graph A).FStep (mk3 v x (y * u), .s₂) (mk3 (u * v) (u * x) y, .s₂) := by
  induction hu using Subgroup.closure_induction generalizing v x y with
  | mem z hz =>
    obtain ⟨z, hz, rfl⟩ := hz
    refine .single (fstep_ofBase_of_stepIn
      (stepIn_of (loop₂_mem A ⟨z, hz⟩) rfl (fun _ _ h => nomatch h) (fun i => ?_) rfl))
    cases i <;> simp [loop₂, mul_assoc]
  | one => simp only [one_mul, mul_one]; exact .refl
  | mul u₁ u₂ _ _ ih₁ ih₂ =>
    have := (ih₂ v x (y * u₁)).trans (ih₁ (u₂ * v) (u₂ * x) y)
    simpa [mul_assoc] using this
  | inv u _ ih =>
    have := (graph A).reflTransGen_fstep_symm (ih (u⁻¹ * v) (u⁻¹ * x) (y * u⁻¹))
    simpa [mul_assoc] using this

/-- the computation of Lemma 5.6 from `((w, 1, 1), s)` to `((w, w, 1), f)` -/
theorem reach_copy {w : FreeGroup α} (hw : w ∈ wordsOver A) :
    Relation.ReflTransGen (graph A).FStep (mk3 w 1 1, .s) (mk3 w w 1, .f) := by
  have h₁ : (graph A).FStep (mk3 w 1 1, .s) (mk3 w 1 1, .s₁) :=
    fstep_ofBase_of_stepIn (stepIn_of (e₁_mem A) rfl
      (by rintro (_ | _ | _) u h <;> cases h <;> rfl) (fun i => by simp [e₁]) rfl)
  have h₂ := reach_loop₁ A hw 1 1 1
  have h₃ : (graph A).FStep (mk3 1 1 w, .s₁) (mk3 1 1 w, .s₂) :=
    fstep_ofBase_of_stepIn (stepIn_of (eₜ_mem A) rfl
      (by rintro (_ | _ | _) u h <;> cases h <;> rfl) (fun i => by simp [eₜ]) rfl)
  have h₄ := reach_loop₂ A hw 1 1 1
  have h₅ : (graph A).FStep (mk3 w w 1, .s₂) (mk3 w w 1, .f) :=
    fstep_ofBase_of_stepIn (stepIn_of (e₂_mem A) rfl
      (by rintro (_ | _ | _) u h <;> cases h; rfl) (fun i => by simp [e₂]) rfl)
  simp only [mul_one, one_mul] at h₂ h₄
  exact ((((Relation.ReflTransGen.single h₁).trans h₂).tail h₃).trans h₄).tail h₅

theorem mem_properIO {w₁ w₂ : (hw A).L} {t₁ t₂ : St} :
    ((w₁, t₁), (w₂, t₂)) ∈ (op A).properIO ↔ (t₁ = .s ∨ t₁ = .f) ∧ (t₂ = .s ∨ t₂ = .f) ∧
      (w₁ : Idx → FreeGroup α) .c = 1 ∧ (w₂ : Idx → FreeGroup α) .c = 1 ∧
      (((w₁, t₁), (w₂, t₂)) : SGEdge.Conf (hw A) St × SGEdge.Conf (hw A) St) ∈ (graph A).reach :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h⟩ => ⟨h₁, h₂, (intTrivial_iff A).1 h₃, (intTrivial_iff A).1 h₄, h⟩,
    fun ⟨h₁, h₂, h₃, h₄, h⟩ => ⟨h₁, h₂, (intTrivial_iff A).2 h₃, (intTrivial_iff A).2 h₄, h⟩⟩

/-- `IO_copy` does not change the tape `a`. -/
theorem properIO_a {c₁ c₂ : SGEdge.Conf (hw A) St} (h : (c₁, c₂) ∈ (op A).properIO) :
    (c₁.1 : Idx → FreeGroup α) .a = (c₂.1 : Idx → FreeGroup α) .a := by
  obtain ⟨-, -, h₁, h₂, h⟩ := h
  have := lemma_5_5_2 A h
  rwa [(intTrivial_iff A).1 h₁, (intTrivial_iff A).1 h₂, one_mul, one_mul] at this

theorem val_ext {w₁ w₂ : (hw A).L} (ha : (w₁ : Idx → FreeGroup α) .a = (w₂ : Idx → FreeGroup α) .a)
    (hb : (w₁ : Idx → FreeGroup α) .b = (w₂ : Idx → FreeGroup α) .b)
    (hc : (w₁ : Idx → FreeGroup α) .c = (w₂ : Idx → FreeGroup α) .c) : w₁ = w₂ :=
  Subtype.ext (funext fun i => by cases i <;> assumption)

/-- **CW23, Lemma 5.6**, `IO^{s,s}_copy = I`. -/
theorem lemma_5_6_ss {w₁ w₂ : (hw A).L} :
    (w₁, w₂) ∈ yRel (op A).properIO St.s St.s ↔ w₁ = w₂ ∧ (w₁ : Idx → FreeGroup α) .c = 1 := by
  constructor
  · intro h
    have ha : (w₁ : Idx → FreeGroup α) .a = (w₂ : Idx → FreeGroup α) .a := properIO_a A h
    obtain ⟨-, -, h₁, h₂, h⟩ := h
    replace h₁ : (w₁ : Idx → FreeGroup α) .c = 1 := (intTrivial_iff A).1 h₁
    replace h₂ : (w₂ : Idx → FreeGroup α) .c = 1 := (intTrivial_iff A).1 h₂
    refine ⟨?_, h₁⟩
    by_cases hb₁ : (w₁ : Idx → FreeGroup α) .b = 1
    · by_cases hb₂ : (w₂ : Idx → FreeGroup α) .b = 1
      · exact val_ext A ha (hb₁.trans hb₂.symm) (h₁.trans h₂.symm)
      · have := lemma_5_5_1 A ((graph A).reach_symm h) rfl (Or.inl hb₂)
        exact (congrArg Prod.fst this).symm
    · exact congrArg Prod.fst (lemma_5_5_1 A h rfl (Or.inl hb₁))
  · rintro ⟨rfl, h⟩
    exact ⟨Or.inl rfl, Or.inl rfl, (intTrivial_iff A).2 h, (intTrivial_iff A).2 h,
      (graph A).reach_refl _⟩

/-- **CW23, Lemma 5.6**, `IO^{f,f}_copy = I`. -/
theorem lemma_5_6_ff {w₁ w₂ : (hw A).L} :
    (w₁, w₂) ∈ yRel (op A).properIO St.f St.f ↔ w₁ = w₂ ∧ (w₁ : Idx → FreeGroup α) .c = 1 := by
  constructor
  · intro h
    have ha : (w₁ : Idx → FreeGroup α) .a = (w₂ : Idx → FreeGroup α) .a := properIO_a A h
    obtain ⟨-, -, h₁, h₂, h⟩ := h
    replace h₁ : (w₁ : Idx → FreeGroup α) .c = 1 := (intTrivial_iff A).1 h₁
    replace h₂ : (w₂ : Idx → FreeGroup α) .c = 1 := (intTrivial_iff A).1 h₂
    refine ⟨?_, h₁⟩
    by_cases hab₁ : (w₁ : Idx → FreeGroup α) .a = (w₁ : Idx → FreeGroup α) .b
    · by_cases hab₂ : (w₂ : Idx → FreeGroup α) .a = (w₂ : Idx → FreeGroup α) .b
      · exact val_ext A ha (hab₁.symm.trans (ha.trans hab₂)) (h₁.trans h₂.symm)
      · have := (lemma_5_5_3 A ((graph A).reach_symm h) (Or.inr rfl) hab₂).2.2
        rw [ha] at this
        exact val_ext A ha (mul_left_cancel this).symm (h₁.trans h₂.symm)
    · have := (lemma_5_5_3 A h (Or.inr rfl) hab₁).2.2
      rw [ha] at this
      exact val_ext A ha (mul_left_cancel this) (h₁.trans h₂.symm)
  · rintro ⟨rfl, h⟩
    exact ⟨Or.inr rfl, Or.inr rfl, (intTrivial_iff A).2 h, (intTrivial_iff A).2 h,
      (graph A).reach_refl _⟩

/-- **CW23, Lemma 5.6**, `IO^{s,f}_copy = {((w, 1), (w, w)) | w ∈ F(A)}` (with the internal
coordinate `c = 1` written out). -/
theorem lemma_5_6_sf {w₁ w₂ : (hw A).L} :
    (w₁, w₂) ∈ yRel (op A).properIO St.s St.f ↔ ∃ w ∈ wordsOver A,
      (w₁ : Idx → FreeGroup α) = mk3 w 1 1 ∧ (w₂ : Idx → FreeGroup α) = mk3 w w 1 := by
  constructor
  · intro h
    have ha : (w₁ : Idx → FreeGroup α) .a = (w₂ : Idx → FreeGroup α) .a := properIO_a A h
    obtain ⟨-, -, h₁, h₂, h⟩ := h
    replace h₁ : (w₁ : Idx → FreeGroup α) .c = 1 := (intTrivial_iff A).1 h₁
    replace h₂ : (w₂ : Idx → FreeGroup α) .c = 1 := (intTrivial_iff A).1 h₂
    have hb₁ : (w₁ : Idx → FreeGroup α) .b = 1 := by
      by_contra hb
      have := congrArg Prod.snd (lemma_5_5_1 A h rfl (Or.inl hb))
      simp at this
    have hab₂ : (w₂ : Idx → FreeGroup α) .a = (w₂ : Idx → FreeGroup α) .b := by
      by_contra hab
      have := (lemma_5_5_3 A ((graph A).reach_symm h) (Or.inr rfl) hab).1
      simp at this
    refine ⟨(w₁ : Idx → FreeGroup α) .a, w₁.2 .a, ?_, ?_⟩
    · funext i; cases i
      exacts [rfl, hb₁, h₁]
    · funext i; cases i
      exacts [ha.symm, hab₂.symm.trans ha.symm, h₂]
  · rintro ⟨w, hw, h₁, h₂⟩
    refine ⟨Or.inl rfl, Or.inr rfl, (intTrivial_iff A).2 (by rw [h₁]; rfl),
      (intTrivial_iff A).2 (by rw [h₂]; rfl), ?_⟩
    rw [mem_reach_iff_fstep]
    simp only
    rw [h₁, h₂]
    exact reach_copy A hw

/-- **CW23, Lemma 5.6**, `IO^{f,s}_copy = {((w, w), (w, 1)) | w ∈ F(A)}`, by symmetry. -/
theorem lemma_5_6_fs {w₁ w₂ : (hw A).L} :
    (w₁, w₂) ∈ yRel (op A).properIO St.f St.s ↔ ∃ w ∈ wordsOver A,
      (w₁ : Idx → FreeGroup α) = mk3 w w 1 ∧ (w₂ : Idx → FreeGroup α) = mk3 w 1 1 := by
  have : (w₁, w₂) ∈ yRel (op A).properIO St.f St.s ↔ (w₂, w₁) ∈ yRel (op A).properIO St.s St.f :=
    ⟨fun ⟨h₁, h₂, h₃, h₄, h⟩ => ⟨h₂, h₁, h₄, h₃, (graph A).reach_symm h⟩,
      fun ⟨h₁, h₂, h₃, h₄, h⟩ => ⟨h₂, h₁, h₄, h₃, (graph A).reach_symm h⟩⟩
  rw [this, lemma_5_6_sf]
  exact exists_congr fun w => and_congr_right fun _ => and_comm

/-- **CW23, Lemma 5.6**: the external tape `a` is immutable in `copy(a, b)`. -/
theorem lemma_5_6_immutable (m : Fin (obj A).k) : (obj A).Immutable m Idx.a := by
  intro c₁ c₂ h
  have hIO : (obj A).IO m = (op A).properIO := Operation.toObject_IO _ _ m
  rw [hIO] at h
  exact properIO_a A h

end Copy

end SMachineEmulation
