/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.Operation
import Mathlib.Tactic.DeriveFintype

/-!
# Counters (CW23, Definition 5.7, Example 5.8, Lemma 5.9)

Chornomaz–Wagner (arXiv:2304.07603), Section 5:

* the relations `IO^{s₁,s₂}_op` on values, for objects without external tapes (`SObject.IOv`);
* **Definition 5.7**: counters (`SObject.IsCounter`), and the two remarks after it
  (`SObject.IOv_mem_VAL`, `SObject.IsCounter.reach_inc`);
* **Example 5.8**: the object `Counter0[a]` with operations `check()` and `inc()` of Figure 5
  (`Counter0.obj`);
* **Lemma 5.9**: the S-graphs of `check` and `inc` satisfy condition (O) (`Counter0.lemma_5_9`).

The paper shows after Lemma 5.9 only that `Counter0` is an object; the proof that it is a counter
(`VAL = {δ^i | i ≥ 0}` and the `IO` relations of Definition 5.7) is postponed in the paper to a
later section, and is not formalized here.

## Figure 5

The figure was read from the layout of the paper's PDF. Both operations have value tape `a`,
internal tapes `b`, `c`, `d`, alphabet `{δ}` on every tape, states `s, s₁, …, s₆, f`, and the
following edges and their inverses (`check` and `inc` differ only on the first edge):

* `s → s₁`: `[b = 1]`, `[c = 1]`, and for `inc` also `[a → δ a]`;
* a loop at `s₁`: `[a → δ⁻¹ a]`, `[c → c δ]`;
* `s₁ → s₂`: `[a = 1]`, `[b = 1]`;
* a loop at `s₂`: `[a → δ a]`, `[b → δ b]`, `[c → c δ⁻¹]`;
* `s₂ → s₃`: `[c = 1]`;
* `s₃ → s₄`: the trivial action;
* `s₄ → f`: `[b = δ]`, `[b → δ⁻¹ b]`;
* `s₄ → s₅`: `[d = 1]`;
* a loop at `s₅`: `[b → δ⁻² b]`, `[d → δ d]`;
* two edges `s₅ → s₆`: one with `[b = 1]`, one with `[b = δ⁻¹]`, `[b → δ b]`;
* a loop at `s₆`: `[b → δ b]`, `[d → δ⁻¹ d]`;
* `s₆ → s₄`: `[d = 1]`.
-/

namespace SMachineEmulation

open FreeGroup CW SGraph

universe u w v

variable {α : Type u}

/-! ### Definition 5.7 -/

namespace SObject

variable (Obj : SObject.{u, w, v} α)

/-- The relation `IO^{s₁,s₂}_op` on values (CW23, Section 5): the value coordinates of the pairs
in `IO^{s₁,s₂}_op`. For an object without external tapes this is the paper's `IO^{s₁,s₂}_op` on
`ND_op = VAL_Obj` (see `SObject.restr_injOn`). -/
def IOv (m : Fin Obj.k) (s₁ s₂ : (Obj.op m).S) :
    SetRel (Obj.V → FreeGroup α) (Obj.V → FreeGroup α) :=
  {p | ∃ w₁ w₂ : (Obj.op m).H.L, (w₁, w₂) ∈ yRel (Obj.IO m) s₁ s₂ ∧
    Obj.restr m w₁ = p.1 ∧ Obj.restr m w₂ = p.2}

/-- Without external tapes, a word of `ND¹_op` is determined by its value coordinates. -/
theorem restr_injOn (m : Fin Obj.k) (hext : ∀ i, (Obj.op m).kind i ≠ .ext) :
    Set.InjOn (fun w : (Obj.op m).H.L => Obj.restr m w) (Obj.ND1 m) := by
  intro w₁ h₁ w₂ h₂ he
  apply Subtype.ext
  funext i
  cases hk : (Obj.op m).kind i with
  | ext => exact absurd hk (hext i)
  | val =>
    have := congrFun he ((Obj.val m).symm ⟨i, hk⟩)
    simp only [restr, Equiv.apply_symm_apply] at this
    exact this
  | int => rw [h₁.2 i hk, h₂.2 i hk]

/-- Remark (1) after CW23, Definition 5.7: the relations `IO` only relate values. -/
theorem IOv_mem_VAL {m : Fin Obj.k} {s₁ s₂ : (Obj.op m).S} {v₁ v₂ : Obj.V → FreeGroup α}
    (h : (v₁, v₂) ∈ Obj.IOv m s₁ s₂) : v₁ ∈ Obj.VAL ∧ v₂ ∈ Obj.VAL := by
  obtain ⟨w₁, w₂, h, rfl, rfl⟩ := h
  exact ⟨h.2.2.2.1.1, h.2.2.2.2.1⟩

/-- **CW23, Definition 5.7.** The object `C` is a *counter*, with the enumeration `v` of its values:
`C` has two operations, `op₁ = inc` (index `0`) and `op₂ = check` (index `1`), and no external
tapes; `VAL_C = {v_i | i ≥ 0}` with `v` injective and `v₀` the initial value; for both operations
`IO^{s,s} = IO^{f,f} = I`; `IO^{s,f}_{op₁} = {(v_i, v_{i+1}) | i ≥ 0}` and
`IO^{s,f}_{op₂} = {(v_i, v_i) | i ≥ 1}`. -/
structure IsCounter (C : SObject.{u, w, v} α) (v : ℕ → C.V → FreeGroup α) : Prop where
  k_eq : C.k = 2
  noExt : ∀ m i, (C.op m).kind i ≠ .ext
  injective : Function.Injective v
  range_eq : Set.range v = C.VAL
  zero : v 0 = 1
  ss : ∀ m v₁ v₂, (v₁, v₂) ∈ C.IOv m (C.op m).s (C.op m).s ↔ v₁ = v₂ ∧ v₁ ∈ C.VAL
  ff : ∀ m v₁ v₂, (v₁, v₂) ∈ C.IOv m (C.op m).f (C.op m).f ↔ v₁ = v₂ ∧ v₁ ∈ C.VAL
  inc : ∀ v₁ v₂, (v₁, v₂) ∈ C.IOv ⟨0, by omega⟩ (C.op ⟨0, by omega⟩).s (C.op ⟨0, by omega⟩).f ↔
    ∃ i, v₁ = v i ∧ v₂ = v (i + 1)
  check : ∀ v₁ v₂,
    (v₁, v₂) ∈ C.IOv ⟨1, by omega⟩ (C.op ⟨1, by omega⟩).s (C.op ⟨1, by omega⟩).f ↔
      ∃ i, 1 ≤ i ∧ v₁ = v i ∧ v₂ = v i

/-- Remark (2) after CW23, Definition 5.7: `v_n` is obtained from `v₀` by `n` increments. -/
theorem IsCounter.reach_inc {C : SObject.{u, w, v} α} {v : ℕ → C.V → FreeGroup α}
    (hC : C.IsCounter v) (n : ℕ) :
    Relation.ReflTransGen
      (fun x y => (x, y) ∈ C.IOv ⟨0, by have := hC.k_eq; omega⟩
        (C.op ⟨0, by have := hC.k_eq; omega⟩).s (C.op ⟨0, by have := hC.k_eq; omega⟩).f)
      (v 0) (v n) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail ((hC.inc _ _).2 ⟨n, rfl, rfl⟩)

end SObject

/-! ### Example 5.8 and Lemma 5.9 -/

namespace Counter0

/-- the tapes `a` (value) and `b`, `c`, `d` (internal) of `Counter0` -/
inductive Idx
  | a
  | b
  | c
  | d
  deriving DecidableEq, Fintype

/-- the states of the operations of `Counter0` -/
inductive St
  | s
  | s₁
  | s₂
  | s₃
  | s₄
  | s₅
  | s₆
  | f
  deriving DecidableEq, Fintype

/-- the tuple with coordinates `x`, `y`, `z`, `t` at `a`, `b`, `c`, `d` -/
def mk4 {β : Type*} (x y z t : β) : Idx → β
  | .a => x
  | .b => y
  | .c => z
  | .d => t

@[simp] theorem mk4_a {β : Type*} (x y z t : β) : mk4 x y z t .a = x := rfl
@[simp] theorem mk4_b {β : Type*} (x y z t : β) : mk4 x y z t .b = y := rfl
@[simp] theorem mk4_c {β : Type*} (x y z t : β) : mk4 x y z t .c = z := rfl
@[simp] theorem mk4_d {β : Type*} (x y z t : β) : mk4 x y z t .d = t := rfl

variable (δ : α)

@[simp] theorem of_mem : of δ ∈ wordsOver ({δ} : Set α) := of_mem_wordsOver rfl

@[simp] theorem pow_of_mem (n : ℕ) : of δ ^ n ∈ wordsOver ({δ} : Set α) :=
  pow_mem (of_mem δ) n

@[simp] theorem zpow_of_mem (k : ℤ) : of δ ^ k ∈ wordsOver ({δ} : Set α) :=
  zpow_mem (of_mem δ) k

/-- the hardware of `Counter0`: every alphabet is `{δ}` -/
def hw : SGHardware α Idx where
  A _ := {δ}
  finite_I := inferInstance
  finite_A _ := Set.finite_singleton δ

/-- an action over the hardware of `Counter0` -/
def act (tl tr : Idx → FreeGroup α) (g : Idx → Option (FreeGroup α))
    (htl : ∀ i, tl i ∈ wordsOver ({δ} : Set α)) (htr : ∀ i, tr i ∈ wordsOver ({δ} : Set α))
    (hg : ∀ i u, g i = some u → u ∈ wordsOver ({δ} : Set α)) : SGAction (hw δ) :=
  ⟨tl, tr, g, htl, htr, hg⟩

/-- proves the membership side conditions of `act` -/
local macro "wmem" : tactic =>
  `(tactic| first
    | (rintro (_ | _ | _ | _) <;> simp)
    | (rintro (_ | _ | _ | _) u h <;> simp at h <;> subst h <;> simp))

/-- `s → s₁`: `[b = 1]`, `[c = 1]`, and `[a → δ a]` for `inc` -/
def e₁ (isInc : Bool) : SGEdge (hw δ) St :=
  ⟨.s, .s₁, act δ (mk4 (if isInc then of δ else 1) 1 1 1) 1 (mk4 none (some 1) (some 1) none)
    (by rintro (_ | _ | _ | _) <;> cases isInc <;> simp) (by simp) (by wmem)⟩

/-- the loop at `s₁`: `[a → δ⁻¹ a]`, `[c → c δ]` -/
def l₁ : SGEdge (hw δ) St :=
  ⟨.s₁, .s₁, act δ (mk4 (of δ)⁻¹ 1 1 1) (mk4 1 1 (of δ) 1) (fun _ => none)
    (by wmem) (by wmem) (fun _ _ h => nomatch h)⟩

/-- `s₁ → s₂`: `[a = 1]`, `[b = 1]` -/
def eₜ : SGEdge (hw δ) St :=
  ⟨.s₁, .s₂, act δ 1 1 (mk4 (some 1) (some 1) none none) (by simp) (by simp) (by wmem)⟩

/-- the loop at `s₂`: `[a → δ a]`, `[b → δ b]`, `[c → c δ⁻¹]` -/
def l₂ : SGEdge (hw δ) St :=
  ⟨.s₂, .s₂, act δ (mk4 (of δ) (of δ) 1 1) (mk4 1 1 (of δ)⁻¹ 1) (fun _ => none)
    (by wmem) (by wmem) (fun _ _ h => nomatch h)⟩

/-- `s₂ → s₃`: `[c = 1]` -/
def e₂ : SGEdge (hw δ) St :=
  ⟨.s₂, .s₃, act δ 1 1 (mk4 none none (some 1) none) (by simp) (by simp) (by wmem)⟩

/-- `s₃ → s₄`: the trivial action -/
def e₃ : SGEdge (hw δ) St :=
  ⟨.s₃, .s₄, act δ 1 1 (fun _ => none) (by simp) (by simp) (fun _ _ h => nomatch h)⟩

/-- `s₄ → f`: `[b = δ]`, `[b → δ⁻¹ b]` -/
def e₄ : SGEdge (hw δ) St :=
  ⟨.s₄, .f, act δ (mk4 1 (of δ)⁻¹ 1 1) 1 (mk4 none (some (of δ)) none none)
    (by wmem) (by simp) (by wmem)⟩

/-- `s₄ → s₅`: `[d = 1]` -/
def e₅ : SGEdge (hw δ) St :=
  ⟨.s₄, .s₅, act δ 1 1 (mk4 none none none (some 1)) (by simp) (by simp) (by wmem)⟩

/-- the loop at `s₅`: `[b → δ⁻² b]`, `[d → δ d]` -/
def l₅ : SGEdge (hw δ) St :=
  ⟨.s₅, .s₅, act δ (mk4 1 (of δ ^ (-2 : ℤ)) 1 (of δ)) 1 (fun _ => none)
    (by wmem) (by simp) (fun _ _ h => nomatch h)⟩

/-- `s₅ → s₆`: `[b = 1]` -/
def e₆ : SGEdge (hw δ) St :=
  ⟨.s₅, .s₆, act δ 1 1 (mk4 none (some 1) none none) (by simp) (by simp) (by wmem)⟩

/-- `s₅ → s₆`: `[b = δ⁻¹]`, `[b → δ b]` -/
def e₆' : SGEdge (hw δ) St :=
  ⟨.s₅, .s₆, act δ (mk4 1 (of δ) 1 1) 1 (mk4 none (some (of δ)⁻¹) none none)
    (by wmem) (by simp) (by wmem)⟩

/-- the loop at `s₆`: `[b → δ b]`, `[d → δ⁻¹ d]` -/
def l₆ : SGEdge (hw δ) St :=
  ⟨.s₆, .s₆, act δ (mk4 1 (of δ) 1 (of δ)⁻¹) 1 (fun _ => none)
    (by wmem) (by simp) (fun _ _ h => nomatch h)⟩

/-- `s₆ → s₄`: `[d = 1]` -/
def e₇ : SGEdge (hw δ) St :=
  ⟨.s₆, .s₄, act δ 1 1 (mk4 none none none (some 1)) (by simp) (by simp) (by wmem)⟩

/-- the edges of Figure 5 (without the inverse edges) -/
def baseList (isInc : Bool) : List (SGEdge (hw δ) St) :=
  [e₁ δ isInc, l₁ δ, eₜ δ, l₂ δ, e₂ δ, e₃ δ, e₄ δ, e₅ δ, l₅ δ, e₆ δ, e₆' δ, l₆ δ, e₇ δ]

/-- the S-graph of `inc` (`isInc = true`) or `check` (`isInc = false`), CW23, Figure 5 -/
def graph (isInc : Bool) : SGraph (hw δ) St :=
  ofBase {e | e ∈ baseList δ isInc} (List.finite_toSet _)

/-- the partition of the tapes: `a` is a value tape, `b`, `c`, `d` are internal -/
def kind : Idx → TapeKind := mk4 .val .int .int .int

/-- the regions used to verify condition (O) -/
def region : Idx → Set St
  | .a => Set.univ
  | .b => {.s, .f}
  | .c => {.s, .s₃, .s₄, .s₅, .s₆, .f}
  | .d => {.s, .s₁, .s₂, .s₃, .s₄, .f}

/-- **CW23, Lemma 5.9.** The S-graphs of `check` and `inc` satisfy condition (O). -/
theorem lemma_5_9 (isInc : Bool) : (graph δ isInc).CondO (fun i => kind i = .int) .s .f := by
  refine condO_of_regions _ (region) (fun i _ => by cases i <;> simp [region])
    (fun i _ => by cases i <;> simp [region]) ?_
  intro i hi
  refine forall_mem_ofBase fun e he => ?_
  change e ∈ baseList δ isInc at he
  simp only [baseList, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases i <;> simp [kind] at hi <;>
    simp [SGEdge.inv, SGAction.Mentions, region, act, e₁, l₁, eₜ, l₂, e₂, e₃, e₄, e₅, l₅, e₆, e₆',
      l₆, e₇]

theorem connected (isInc : Bool) : (graph δ isInc).Connected := by
  have mem : ∀ e ∈ baseList δ isInc, e ∈ (graph δ isInc).E := fun e he => Or.inl he
  refine connected_of _ St.s fun t => ?_
  have h₁ : Relation.ReflTransGen (graph δ isInc).Adj .s .s₁ :=
    .single ⟨e₁ δ isInc, mem _ (by simp [baseList]), rfl, rfl⟩
  have h₂ : Relation.ReflTransGen (graph δ isInc).Adj .s .s₂ :=
    h₁.tail ⟨eₜ δ, mem _ (by simp [baseList]), rfl, rfl⟩
  have h₃ : Relation.ReflTransGen (graph δ isInc).Adj .s .s₃ :=
    h₂.tail ⟨e₂ δ, mem _ (by simp [baseList]), rfl, rfl⟩
  have h₄ : Relation.ReflTransGen (graph δ isInc).Adj .s .s₄ :=
    h₃.tail ⟨e₃ δ, mem _ (by simp [baseList]), rfl, rfl⟩
  have h₅ : Relation.ReflTransGen (graph δ isInc).Adj .s .s₅ :=
    h₄.tail ⟨e₅ δ, mem _ (by simp [baseList]), rfl, rfl⟩
  have h₆ : Relation.ReflTransGen (graph δ isInc).Adj .s .s₆ :=
    h₅.tail ⟨e₆ δ, mem _ (by simp [baseList]), rfl, rfl⟩
  have hf : Relation.ReflTransGen (graph δ isInc).Adj .s .f :=
    h₄.tail ⟨e₄ δ, mem _ (by simp [baseList]), rfl, rfl⟩
  cases t
  exacts [.refl, h₁, h₂, h₃, h₄, h₅, h₆, hf]

/-- the operation `inc()` (`isInc = true`) or `check()` (`isInc = false`) of `Counter0`
(CW23, Example 5.8) -/
def oper (isInc : Bool) : Operation.{u, 0, 0} α where
  I := Idx
  H := hw δ
  S := St
  G := graph δ isInc
  kind := kind
  s := .s
  f := .f
  connected := connected δ isInc
  condO := lemma_5_9 δ isInc

/-- the value tape `a` is the only value tape -/
def valEquiv (isInc : Bool) : Unit ≃ {i : (oper δ isInc).I // (oper δ isInc).kind i = .val} where
  toFun _ := ⟨Idx.a, rfl⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i, hi⟩
    cases i
    · rfl
    all_goals cases hi

/-- **CW23, Example 5.8.** The object `Counter0[a]`, with operations `inc` (index `0`) and `check`
(index `1`). It is an object by Lemma 5.9 (`lemma_5_9`) and because both operations have
alphabet `{δ}` on the value tape `a`. -/
def obj : SObject.{u, 0, 0} α where
  V := Unit
  valA _ := {δ}
  k := 2
  op m := oper δ (decide (m = 0))
  val m := valEquiv δ (decide (m = 0))
  val_A _ _ := rfl

end Counter0

end SMachineEmulation
