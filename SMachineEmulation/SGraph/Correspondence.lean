/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.SMachine
import SMachineEmulation.SGraph.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice

/-!
# S-machines and S-graphs: CW23, Theorem 3.4

Chornomaz–Wagner (arXiv:2304.07603), Theorem 3.4.

(a) From an S-machine `S` over `H` to the S-graph `G(S)` over `G(H)` (`SMachine.toSGraph`): its
states are the states `S_H = ×_j Q_j` of `H`, its edges `E = ⋃_{τ ∈ S} E_τ`, where `E_τ`
(`SRule.edges`) consists of the edges `e_{τ,θ}` with the action `(t_τ, g_τ)` (`SRule.act`) of the
proof. `μ_H : L_H ≃ L_{G(H)} × S_H` (`Hardware.μ`).
* (i) `theorem_3_4_a_i`: every computation of `S` gives a unique computation of `G(S)` with the
  configurations `μ_H(w_i)` and edges `e_i ∈ E_{τ_i}`.
* (ii) `theorem_3_4_a_ii`: every computation of `G(S)` gives a computation of `S` with the words
  `μ_H⁻¹(w_i, s_i)`, for every choice of rules `τ_i ∈ S` with `e_i ∈ E_{τ_i}`. The paper says the
  rule `τ_i` is unique; that is false in general (`theorem_3_4_a_ii_not_unique`: two different rules
  can give the same edge).

(b) and (c), from S-graphs to S-machines, are in `SMachineEmulation/SGraph/Correspondence2.lean`.
-/

namespace SMachineEmulation.CW

open FreeGroup

universe u v

variable {α : Type u}

namespace Hardware

variable (H : Hardware.{u, v} α)

/-- The S-graph hardware `G(H) = (N̄, Y)` of an S-machine hardware (CW23, Section 3). -/
def toSG : SGHardware α (Fin H.N) := ⟨H.Y, inferInstance, H.finite_Y⟩

/-- `S_H = ×_j Q_j`, the states of `H`. -/
abbrev State := ∀ j, H.Q j

theorem finite_State : Finite H.State := by
  have := H.finite_Q
  exact Pi.finite

/-- The bijection `μ_H : L_H → L_{G(H)} × S_H`, `q₁ w₁ ⋯ w_N q_{N+1} ↦ ((w_i)_i, (q_j)_j)` (CW23,
Section 3). -/
def μ : AWord H ≃ SGEdge.Conf H.toSG H.State where
  toFun W := (⟨W.w, W.mem⟩, W.q)
  invFun c := ⟨c.2, c.1.1, c.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem μ_fst (W : AWord H) : ((H.μ W).1 : Fin H.N → FreeGroup α) = W.w := rfl
@[simp] theorem μ_snd (W : AWord H) : (H.μ W).2 = W.q := rfl

end Hardware

namespace TapeAct

/-- the left transformation of `t_τ` on a tape: `v u⁻¹` inside a subword (CW23, proof of
Theorem 3.4(a): the fragment `[i → (v_t^i)(u_t^i)⁻¹ i]`), `l` otherwise -/
def tl : TapeAct α → FreeGroup α
  | inner u v => v * u⁻¹
  | bound l _ => l

/-- the right transformation of `t_τ` on a tape -/
def tr : TapeAct α → FreeGroup α
  | inner _ _ => 1
  | bound _ r => r

/-- the guard `g_τ` on a tape: `[i = u]` inside a subword, `NA` otherwise -/
def g : TapeAct α → Option (FreeGroup α)
  | inner u _ => some u
  | bound _ _ => none

theorem Mem.tl {a : TapeAct α} {S : Set α} (h : a.Mem S) : a.tl ∈ wordsOver S := by
  cases a with
  | inner u v => exact mul_mem h.2 (inv_mem h.1)
  | bound l r => exact h.1

theorem Mem.tr {a : TapeAct α} {S : Set α} (h : a.Mem S) : a.tr ∈ wordsOver S := by
  cases a with
  | inner u v => exact one_mem _
  | bound l r => exact h.2

theorem Mem.g {a : TapeAct α} {S : Set α} (h : a.Mem S) {u : FreeGroup α} (hu : a.g = some u) :
    u ∈ wordsOver S := by
  cases a with
  | inner u' v =>
    simp only [TapeAct.g, Option.some.injEq] at hu
    exact hu ▸ h.1
  | bound l r => simp [TapeAct.g] at hu

end TapeAct

namespace SRule

variable {H : Hardware.{u, v} α} (τ : SRule H)

/-- The action `(t_τ, g_τ) = A(F_τ)` of CW23, proof of Theorem 3.4(a). -/
def act : SGAction H.toSG where
  tl i := (τ.tape i).tl
  tr i := (τ.tape i).tr
  g i := (τ.tape i).g
  tl_mem i := (τ.mem i).tl
  tr_mem i := (τ.mem i).tr
  g_mem i _ h := (τ.mem i).g h

/-- `s` agrees with `τ` on the parts mentioned by `τ` (`s = θ ⊔ σ` for some `θ ∈ Θ_τ`). -/
def Reads (s : H.State) : Prop := ∀ j q p, τ.st j = some (q, p) → s j = q

/-- the state after `τ`: the mentioned parts get the letters written by `τ` (`θ ⊔ σ ↦ θ ⊔ ρ`) -/
def move (s : H.State) : H.State := fun j => (τ.st j).elim (s j) Prod.snd

/-- the edge `(s, τ.move s, t_τ, g_τ)`; for `s = θ ⊔ σ` it is `e_{τ,θ}` -/
def edge (s : H.State) : SGEdge H.toSG H.State := ⟨s, τ.move s, τ.act⟩

/-- `E_τ = {e_{τ,θ} | θ ∈ Θ_τ}` (CW23, proof of Theorem 3.4(a)). -/
def edges : Set (SGEdge H.toSG H.State) := {e | τ.Reads e.tail ∧ e = τ.edge e.tail}

theorem edge_mem_edges {s : H.State} (h : τ.Reads s) : τ.edge s ∈ τ.edges := ⟨h, rfl⟩

/-- All edges of `E_τ` carry the same action `(t_τ, g_τ)` (CW23, Example 3.5). -/
theorem act_of_mem_edges {e : SGEdge H.toSG H.State} (he : e ∈ τ.edges) : e.act = τ.act := by
  rw [he.2]; rfl

/-- The action `(t_τ, g_τ)` is left-normal: guarded tapes have trivial right transformation. -/
theorem act_isLeftNormal : τ.act.IsLeftNormal := by
  intro i u hu
  change (τ.tape i).g = some u at hu
  change (τ.tape i).tr = 1
  cases h : τ.tape i with
  | inner u' v => rfl
  | bound l r => rw [h] at hu; simp [TapeAct.g] at hu

theorem accepts_act_iff (w : Fin H.N → FreeGroup α) :
    τ.act.Accepts w ↔ ∀ i u v, τ.tape i = .inner u v → w i = u := by
  constructor
  · intro h i u v hi
    exact h i u (by simp [act, hi, TapeAct.g])
  · intro h i u hu
    simp only [act] at hu
    rcases hi : τ.tape i with ⟨u', v'⟩ | ⟨l, r⟩
    · rw [hi] at hu
      simp only [TapeAct.g, Option.some.injEq] at hu
      subst hu
      exact h i _ _ hi
    · rw [hi] at hu
      simp [TapeAct.g] at hu

/-- `τ` is applicable to `W` iff the state of `W` agrees with `τ` and the guard `g_τ` accepts the tape
words of `W`. -/
theorem applicable_iff (W : AWord H) : τ.Applicable W ↔ τ.Reads W.q ∧ τ.act.Accepts W.w := by
  rw [accepts_act_iff]; rfl

/-- Applying `τ` to `W` is applying the edge `e_{τ,θ}` to `μ_H(W)`. -/
theorem μ_apply {W : AWord H} (h : τ.Applicable W) :
    H.μ (τ.apply W) = (τ.edge W.q).apply (H.μ W) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  funext i
  change (τ.tape i).apply (W.w i) = (τ.tape i).tl * W.w i * (τ.tape i).tr
  rcases hi : τ.tape i with ⟨u, v⟩ | ⟨l, r⟩
  · simp [TapeAct.apply, TapeAct.tl, TapeAct.tr, h.2 i u v hi]
  · rfl

/-- The action of `τ⁻¹` is the inverse of the action of `τ` (CW23, proof of Theorem 3.4(a)). -/
theorem act_inv : τ.inv.act = τ.act.inv := by
  ext1
  · funext i
    simp only [act, inv_tape, SGAction.inv_tl]
    cases τ.tape i <;> simp [TapeAct.inv, TapeAct.tl]
  · funext i
    simp only [act, inv_tape, SGAction.inv_tr]
    cases τ.tape i <;> simp [TapeAct.inv, TapeAct.tr]
  · funext i
    simp only [act, inv_tape, SGAction.inv_g]
    cases τ.tape i <;> simp [TapeAct.inv, TapeAct.g, TapeAct.tl, TapeAct.tr]

theorem reads_move {s : H.State} : τ.inv.Reads (τ.move s) := by
  intro j q p hj
  simp only [inv_st, Option.map_eq_some_iff, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at hj
  obtain ⟨a, b, hab, rfl, rfl⟩ := hj
  simp [move, hab]

theorem inv_move_move {s : H.State} (h : τ.Reads s) : τ.inv.move (τ.move s) = s := by
  funext j
  simp only [move, inv_st]
  rcases hj : τ.st j with _ | ⟨q, p⟩
  · simp
  · simp [h j q p hj]

/-- The inverse of `e_{τ,θ}` is `e_{τ⁻¹,θ}` (CW23, proof of Theorem 3.4(a)). -/
theorem inv_mem_edges {e : SGEdge H.toSG H.State} (he : e ∈ τ.edges) : e.inv ∈ τ.inv.edges := by
  obtain ⟨hr, he⟩ := he
  rw [he]
  refine ⟨τ.reads_move, ?_⟩
  simp only [SGEdge.inv, edge, act_inv, τ.inv_move_move hr]

/-- the state that agrees with `τ` on the mentioned parts and with `σ` on the others -/
def stateOf (σ : ∀ j : {j // τ.st j = none}, H.Q j) : H.State := fun j =>
  match h : τ.st j with
  | some (q, _) => q
  | none => σ ⟨j, h⟩

theorem reads_stateOf (σ : ∀ j : {j // τ.st j = none}, H.Q j) : τ.Reads (τ.stateOf σ) := by
  intro j q p hj
  simp only [stateOf]
  split
  · rename_i h; rw [hj] at h; cases h; rfl
  · rename_i h; rw [hj] at h; cases h

theorem stateOf_apply (σ : ∀ j : {j // τ.st j = none}, H.Q j) (j : {j // τ.st j = none}) :
    τ.stateOf σ j = σ j := by
  obtain ⟨j, hj⟩ := j
  simp only [stateOf]
  split
  · rename_i h; rw [hj] at h; cases h
  · rfl

theorem stateOf_eq {s : H.State} (hs : τ.Reads s) : τ.stateOf (fun j => s j) = s := by
  funext j
  simp only [stateOf]
  split
  · rename_i q p h; exact (hs j q p h).symm
  · rfl

/-- `E_τ` is in bijection with `×_{j ∈ J_τ} Q_j`, `J_τ` the parts not mentioned by `τ`: an edge
`e_{τ,θ}` is determined by the letters `θ` of its tail in these parts (CW23, proof of
Theorem 3.4(a) and Example 3.5). -/
def edgesEquiv : τ.edges ≃ ∀ j : {j // τ.st j = none}, H.Q j where
  toFun e j := e.1.tail j
  invFun σ := ⟨τ.edge (τ.stateOf σ), τ.edge_mem_edges (τ.reads_stateOf σ)⟩
  left_inv e := by
    obtain ⟨e, hr, he⟩ := e
    apply Subtype.ext
    change τ.edge (τ.stateOf fun j => e.tail j) = e
    rw [τ.stateOf_eq hr, ← he]
  right_inv σ := by
    funext j
    exact τ.stateOf_apply σ j

/-- `|E_τ| = ∏_{j ∈ J_τ} |Q_j|` (CW23, Example 3.5). -/
theorem card_edges [∀ j, Fintype (H.Q j)] [Fintype τ.edges] :
    Fintype.card τ.edges = ∏ j : {j // τ.st j = none}, Fintype.card (H.Q j) := by
  rw [Fintype.card_congr τ.edgesEquiv, Fintype.card_pi]

end SRule

namespace SMachine

variable {H : Hardware.{u, v} α} (S : SMachine H)

/-- The S-graph `G(S) = (S_H, E)` over `G(H)` with `E = ⋃_{τ ∈ S} E_τ` (CW23, Theorem 3.4(a)). -/
def toSGraph : SGraph H.toSG H.State where
  finite_S := H.finite_State
  E := ⋃ τ ∈ S.rules, τ.edges
  finite_E := by
    have := H.finite_State
    refine ((S.finite_rules.prod Set.finite_univ).image fun p => p.1.edge p.2).subset ?_
    intro e he
    simp only [Set.mem_iUnion] at he
    obtain ⟨τ, hτ, -, he⟩ := he
    exact ⟨(τ, e.tail), ⟨hτ, trivial⟩, he.symm⟩
  inv_mem := by
    intro e he
    simp only [Set.mem_iUnion] at he ⊢
    obtain ⟨τ, hτ, he⟩ := he
    exact ⟨τ.inv, S.inv_mem τ hτ, τ.inv_mem_edges he⟩

theorem mem_toSGraph_E {e : SGEdge H.toSG H.State} :
    e ∈ S.toSGraph.E ↔ ∃ τ ∈ S.rules, e ∈ τ.edges := by
  simp [toSGraph]

/-- The actions of `G(S)` are left-normal, so the corrected forms of CW23, Theorem 3.4(b)(i), (c)
apply to `G(S)`. -/
theorem toSGraph_isLeftNormal : ∀ e ∈ S.toSGraph.E, e.act.IsLeftNormal := by
  intro e he
  obtain ⟨τ, -, he⟩ := (S.mem_toSGraph_E).1 he
  rw [τ.act_of_mem_edges he]
  exact τ.act_isLeftNormal

/-- **CW23, Theorem 3.4(a)(i).** For every computation `ε = (w₀, τ₁, w₁, …, τ_n, w_n)` of `S` there is
a unique computation `μ_H(w₀), e₁, μ_H(w₁), …, e_n, μ_H(w_n)` of `G(S)` with `e_i ∈ E_{τ_i}`. -/
theorem theorem_3_4_a_i {n : ℕ} (ε : S.Computation n) :
    ∃! δ : S.toSGraph.Computation n,
      (∀ i, δ.c i = H.μ (ε.w i)) ∧ ∀ i, δ.e i ∈ (ε.τ i).edges := by
  have hr : ∀ i, (ε.τ i).Reads (ε.w i.castSucc).q := fun i => (((ε.τ i).applicable_iff _).1 (ε.app i)).1
  refine ⟨⟨fun i => H.μ (ε.w i), fun i => (ε.τ i).edge (ε.w i.castSucc).q, fun i => ?_,
    fun i => ⟨rfl, (((ε.τ i).applicable_iff _).1 (ε.app i)).2⟩, fun i => ?_⟩,
    ⟨fun i => rfl, fun i => (ε.τ i).edge_mem_edges (hr i)⟩, ?_⟩
  · exact (S.mem_toSGraph_E).2 ⟨ε.τ i, ε.mem i, (ε.τ i).edge_mem_edges (hr i)⟩
  · show H.μ (ε.w i.succ) = ((ε.τ i).edge (ε.w i.castSucc).q).apply (H.μ (ε.w i.castSucc))
    rw [ε.step i, (ε.τ i).μ_apply (ε.app i)]
  · rintro δ ⟨hc, he⟩
    refine SGraph.Computation.ext_of (hc 0) (funext fun i => ?_)
    have h1 := (he i).2
    have h2 : (δ.e i).tail = (ε.w i.castSucc).q := by
      rw [← (δ.tail_head i).1, hc]; rfl
    rw [h1, h2]

/-- **CW23, Theorem 3.4(a)(ii)**, corrected. For every computation
`(w₀, s₀), e₁, …, e_n, (w_n, s_n)` of `G(S)` there are rules `τ_i ∈ S` with `e_i ∈ E_{τ_i}`, and for
every such choice `μ_H⁻¹(w₀, s₀), τ₁, …, τ_n, μ_H⁻¹(w_n, s_n)` is a computation of `S`. (The paper
says `τ_i` is unique; see `theorem_3_4_a_ii_not_unique`.) -/
theorem theorem_3_4_a_ii {n : ℕ} (δ : S.toSGraph.Computation n) :
    (∀ i, ∃ τ ∈ S.rules, δ.e i ∈ τ.edges) ∧
      ∀ τs : Fin n → SRule H, (∀ i, τs i ∈ S.rules ∧ δ.e i ∈ (τs i).edges) →
        ∃ ε : S.Computation n, ε.τ = τs ∧ ∀ i, H.μ (ε.w i) = δ.c i := by
  refine ⟨fun i => (S.mem_toSGraph_E).1 (δ.mem i), fun τs hτs => ?_⟩
  have key : ∀ i, (τs i).Applicable (H.μ.symm (δ.c i.castSucc)) ∧
      H.μ.symm (δ.c i.succ) = (τs i).apply (H.μ.symm (δ.c i.castSucc)) := by
    intro i
    obtain ⟨hr, he⟩ := (hτs i).2
    have ht : (δ.c i.castSucc).2 = (δ.e i).tail := (δ.app i).1
    have hacc : (τs i).act.Accepts (δ.c i.castSucc).1 := by
      have := (δ.app i).2
      rwa [(τs i).act_of_mem_edges (hτs i).2] at this
    have happ : (τs i).Applicable (H.μ.symm (δ.c i.castSucc)) := by
      rw [SRule.applicable_iff]
      refine ⟨?_, hacc⟩
      change (τs i).Reads (δ.c i.castSucc).2
      rw [ht]; exact hr
    refine ⟨happ, ?_⟩
    apply H.μ.injective
    rw [Equiv.apply_symm_apply, (τs i).μ_apply happ, Equiv.apply_symm_apply, δ.step i]
    have : (H.μ.symm (δ.c i.castSucc)).q = (δ.e i).tail := ht
    rw [this, ← he]
  exact ⟨⟨fun i => H.μ.symm (δ.c i), τs, fun i => (hτs i).1, fun i => (key i).1,
    fun i => (key i).2⟩, rfl, fun i => Equiv.apply_symm_apply _ _⟩

end SMachine

/-! ### The rule in Theorem 3.4(a)(ii) is not unique -/

namespace Counterexample34a

/-- one tape with no letters, one state letter in each of the two parts -/
def hw : Hardware.{0, 0} Unit where
  N := 1
  Y _ := ∅
  Q _ := Unit
  finite_Y _ := Set.finite_empty
  finite_Q _ := inferInstance

/-- `[q₁ → q₁]` -/
def τ₁ : SRule hw where
  st j := if j = 0 then some ((), ()) else none
  tape _ := .bound 1 1
  mem _ := ⟨one_mem _, one_mem _⟩
  inner_left _ _ _ h := by simp at h
  inner_right _ _ _ h := by simp at h
  bound_left _ _ _ h hl := by simp at h; exact absurd h.1.symm hl
  bound_right _ _ _ h hr := by simp at h; exact absurd h.2.symm hr

/-- `[q₁ → q₁, q₂ → q₂]` -/
def τ₂ : SRule hw where
  st _ := some ((), ())
  tape _ := .bound 1 1
  mem _ := ⟨one_mem _, one_mem _⟩
  inner_left _ _ _ h := by simp at h
  inner_right _ _ _ h := by simp at h
  bound_left _ _ _ _ _ := rfl
  bound_right _ _ _ _ _ := rfl

theorem τ₁_inv : τ₁.inv = τ₁ := by
  ext1
  · funext j
    simp only [SRule.inv_st, τ₁]
    split_ifs <;> rfl
  · funext i
    simp [τ₁, TapeAct.inv]

theorem τ₂_inv : τ₂.inv = τ₂ := by
  ext1
  · rfl
  · funext i
    simp [τ₂, TapeAct.inv]

theorem τ₁_ne_τ₂ : τ₁ ≠ τ₂ := by
  intro h
  have := congrArg (fun τ : SRule hw => τ.st 1) h
  simp [τ₁, τ₂] at this
  exact absurd this one_ne_zero

/-- the S-machine `{τ₁, τ₂}` -/
def S : SMachine hw where
  rules := {τ₁, τ₂}
  finite_rules := Set.toFinite _
  inv_mem τ hτ := by
    rcases hτ with rfl | rfl
    · rw [τ₁_inv]; exact Or.inl rfl
    · rw [τ₂_inv]; exact Or.inr rfl

/-- the only state -/
def s₀ : hw.State := fun _ => ()

theorem edge_eq : τ₁.edge s₀ = τ₂.edge s₀ := by
  simp only [SRule.edge, SGEdge.mk.injEq, true_and]
  refine ⟨funext fun _ => rfl, ?_⟩
  ext1 <;> rfl

theorem reads₁ : τ₁.Reads s₀ := fun _ _ _ _ => rfl
theorem reads₂ : τ₂.Reads s₀ := fun _ _ _ _ => rfl

end Counterexample34a

open Counterexample34a in
/-- The uniqueness claim in CW23, Theorem 3.4(a)(ii) is false: for the S-machine
`S = {[q₁ → q₁], [q₁ → q₁, q₂ → q₂]}` (one tape, no tape letters, one state letter in each part) the
two rules are different but give the same edge of `G(S)`, which supports a computation of `G(S)`. -/
theorem theorem_3_4_a_ii_not_unique :
    ∃ δ : S.toSGraph.Computation 1, τ₁ ∈ S.rules ∧ τ₂ ∈ S.rules ∧ τ₁ ≠ τ₂ ∧
      δ.e 0 ∈ τ₁.edges ∧ δ.e 0 ∈ τ₂.edges := by
  have happ : (τ₁.edge s₀).Applicable ((⟨1, hw.toSG.one_mem_L⟩ : hw.toSG.L), s₀) := by
    refine ⟨rfl, fun i u hu => ?_⟩
    simp [SRule.edge, SRule.act, τ₁, TapeAct.g] at hu
  refine ⟨⟨fun _ => ((⟨1, hw.toSG.one_mem_L⟩ : hw.toSG.L), s₀), fun _ => τ₁.edge s₀,
    fun _ => (S.mem_toSGraph_E).2 ⟨τ₁, Or.inl rfl, τ₁.edge_mem_edges reads₁⟩, fun _ => happ,
    fun _ => ?_⟩, Or.inl rfl, Or.inr rfl, τ₁_ne_τ₂, τ₁.edge_mem_edges reads₁, ?_⟩
  · refine Prod.ext (Subtype.ext (funext fun i => ?_)) (funext fun _ => rfl)
    simp [SGEdge.apply, SGAction.trans, SRule.edge, SRule.act, τ₁, TapeAct.tl, TapeAct.tr]
  · show τ₁.edge s₀ ∈ τ₂.edges
    rw [edge_eq]; exact τ₂.edge_mem_edges reads₂

end SMachineEmulation.CW
