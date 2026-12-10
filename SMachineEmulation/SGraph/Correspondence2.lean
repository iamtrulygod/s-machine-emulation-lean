/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.Correspondence

/-!
# From S-graphs to S-machines: CW23, Theorem 3.4(b), (c)

Chornomaz–Wagner (arXiv:2304.07603), Theorem 3.4(b), (c). For an S-graph `G` over `H = (I, A)` and a
bijection `η : I → N̄`:

* the S-machine hardware `S_{G,η}(H)` (`SGraph.smHardware`): tapes `Y_j = A_{η⁻¹(j)}`, the states of
  `G` as the first part, one letter `q_j*` in each other part; the bijection
  `μ_{G,η} : L_{S_{G,η}(H)} ≃ L_H × S_G` (`SGraph.μη`);
* the rule `τ_e` of an edge `e` (`SGraph.edgeRule`), built from the maximal guarded intervals of `e`,
  and the S-machine `S(G, η) = {τ_e | e ∈ E_G}` (`SGraph.toSMachine`).

Results:

* (b)(ii) `theorem_3_4_b_ii`, (b)(iii) `theorem_3_4_b_iii`: computations of `S(G, η)` and of `G`
  correspond, as stated.
* (b)(i) says that `τ_e ↦ e` is a bijection between the rules of `S(G, η)` and the edges of `G`.
  The rule `τ_e` records, on a guarded tape `i` with `g(i) = u`, only the product `t_i^l u t_i^r`, so
  different edges can give the same rule (`theorem_3_4_b_i_false`). The map `e ↦ τ_e` is onto the
  rules, and it is injective on edges whose actions are left-normal (`t_i^r = 1` on guarded tapes):
  `theorem_3_4_b_i` proves the bijection for S-graphs all of whose actions are left-normal, which
  includes every `G(S)`.
* (c) says `G(S(G', η)) ≅ G'`. In general `G(S(G', η)) ≅ N(G')`, the S-graph with every action
  normalized (`theorem_3_4_c_normalize`); hence (c) holds when the actions of `G'` are left-normal
  (`theorem_3_4_c`), and it fails otherwise (`theorem_3_4_c_false`). Normalizing an action changes
  neither where an edge applies nor its result (`SGEdge.applicable_normalize`,
  `SGEdge.Applicable.apply_normalize`).
-/

namespace SMachineEmulation

open FreeGroup CW

universe u v w

variable {α : Type u} {I : Type w}

namespace SGraph

variable {H : SGHardware α I} {S : Type v} (G : SGraph H S) {N : ℕ} (η : I ≃ Fin N)

/-- The S-machine hardware `S_{G,η}(H)` (CW23, Section 3): `Y_j = A_{η⁻¹(j)}`, the first part is the
set of states of `G`, every other part is a single letter `q_j*`. -/
def smHardware : CW.Hardware.{u, v} α where
  N := N
  Y j := H.A (η.symm j)
  Q := Fin.cases S fun _ => PUnit
  finite_Y _ := H.finite_A _
  finite_Q j := by
    cases j using Fin.cases with
    | zero => exact G.finite_S
    | succ k => exact inferInstanceAs (Finite PUnit)

/-- the state `(s, q₂*, …, q_{N+1}*)` of `S_{G,η}(H)` -/
def stOf (s : S) : (G.smHardware η).State :=
  fun j => Fin.cases (motive := fun j => (G.smHardware η).Q j) s (fun _ => PUnit.unit) j

@[simp] theorem stOf_zero (s : S) : G.stOf η s 0 = s := rfl

theorem eq_stOf (s : (G.smHardware η).State) : s = G.stOf η (s 0) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ k => rfl

/-- The bijection `μ_{G,η} : L_{S_{G,η}(H)} → L_H × S_G`, `q₁ w₁ ⋯ w_N q_{N+1} ↦ ((w_{η(i)})_i, q₁)`
(CW23, Section 3). -/
def μη : AWord (G.smHardware η) ≃ SGEdge.Conf H S where
  toFun W := (⟨fun i => W.w (η i), fun i => by
    have := W.mem (η i)
    simpa [smHardware] using this⟩, W.q 0)
  invFun c := ⟨G.stOf η c.2, fun j => c.1.1 (η.symm j), fun j => c.1.2 _⟩
  left_inv W := by
    ext1
    · exact (G.eq_stOf η W.q).symm
    · funext j; exact congrArg W.w (η.apply_symm_apply j)
  right_inv c := by
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) rfl
    simp

@[simp] theorem μη_fst (W : AWord (G.smHardware η)) (i : I) :
    ((G.μη η W).1 : I → FreeGroup α) i = W.w (η i) := rfl

@[simp] theorem μη_snd (W : AWord (G.smHardware η)) : (G.μη η W).2 = W.q 0 := rfl

variable {G η}

/-- The tape action of `τ_e` on tape `j`, the tape of index `i = η⁻¹(j)`: inside a maximal guarded
interval (`g(i) = u`) the rule reads `u` and writes `t_i^l u t_i^r`; otherwise it puts `t_i^l` and
`t_i^r` at the ends of the tape (CW23, proof of Theorem 3.4(b)). -/
def tapeOf (a : SGAction H) (i : I) : TapeAct α :=
  (a.g i).elim (.bound (a.tl i) (a.tr i)) fun u => .inner u (a.tl i * u * a.tr i)

theorem tapeOf_none {a : SGAction H} {i : I} (h : a.g i = none) :
    tapeOf a i = .bound (a.tl i) (a.tr i) := by simp [tapeOf, h]

theorem tapeOf_some {a : SGAction H} {i : I} {u : FreeGroup α} (h : a.g i = some u) :
    tapeOf a i = .inner u (a.tl i * u * a.tr i) := by simp [tapeOf, h]

theorem tapeOf_mem (a : SGAction H) (i : I) : (tapeOf a i).Mem (H.A i) := by
  rcases h : a.g i with _ | u
  · rw [tapeOf_none h]; exact ⟨a.tl_mem i, a.tr_mem i⟩
  · rw [tapeOf_some h]
    have hu := a.g_mem i u h
    exact ⟨hu, mul_mem (mul_mem (a.tl_mem i) hu) (a.tr_mem i)⟩

theorem tapeOf_inv (a : SGAction H) (i : I) : tapeOf a.inv i = (tapeOf a i).inv := by
  rcases h : a.g i with _ | u
  · rw [tapeOf_none h, tapeOf_none (by simp [h])]
    rfl
  · rw [tapeOf_some h, tapeOf_some (u := a.tl i * u * a.tr i) (by simp [h])]
    simp [TapeAct.inv, mul_assoc]

variable (G η)

/-- The S-rule `τ_e` of an edge `e` (CW23, proof of Theorem 3.4(b)): it mentions every part (the
first with the tail and head of `e`), and its subrules are the maximal guarded intervals of `e`. -/
def edgeRule (e : SGEdge H S) : SRule (G.smHardware η) where
  st j := some (G.stOf η e.tail j, G.stOf η e.head j)
  tape j := tapeOf e.act (η.symm j)
  mem j := tapeOf_mem e.act (η.symm j)
  inner_left _ _ _ _ := rfl
  inner_right _ _ _ _ := rfl
  bound_left _ _ _ _ _ := rfl
  bound_right _ _ _ _ _ := rfl

theorem edgeRule_inv (e : SGEdge H S) : (G.edgeRule η e).inv = G.edgeRule η e.inv := by
  ext1
  · funext j; rfl
  · funext j
    exact (tapeOf_inv e.act (η.symm j)).symm

/-- The S-machine `S(G, η) = {τ_e | e ∈ E_G}` (CW23, Theorem 3.4(b)). -/
def toSMachine : SMachine (G.smHardware η) where
  rules := G.edgeRule η '' G.E
  finite_rules := G.finite_E.image _
  inv_mem := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨e.inv, G.inv_mem e he, (G.edgeRule_inv η e).symm⟩

variable {G η}

/-- `τ_e` is applicable to `W` iff `e` is applicable to `μ_{G,η}(W)`. -/
theorem applicable_edgeRule_iff (e : SGEdge H S) (W : AWord (G.smHardware η)) :
    (G.edgeRule η e).Applicable W ↔ e.Applicable (G.μη η W) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1 0 _ _ rfl, fun i u hu => ?_⟩
    refine h2 (η i) u (e.act.tl i * u * e.act.tr i) ?_
    show tapeOf e.act (η.symm (η i)) = _
    rw [η.symm_apply_apply]
    exact tapeOf_some hu
  · rintro ⟨h1, h2⟩
    refine ⟨fun j q p hj => ?_, fun j u v hj => ?_⟩
    · simp only [edgeRule, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, -⟩ := hj
      cases j using Fin.cases with
      | zero => exact h1
      | succ k => rfl
    · simp only [edgeRule] at hj
      rcases hg : e.act.g (η.symm j) with _ | u'
      · rw [tapeOf_none hg] at hj; exact absurd hj (by simp)
      · rw [tapeOf_some hg] at hj
        simp only [TapeAct.inner.injEq] at hj
        obtain ⟨rfl, -⟩ := hj
        exact (congrArg W.w (η.apply_symm_apply j)).symm.trans (h2 (η.symm j) u' hg)

/-- Applying `τ_e` to `W` is applying `e` to `μ_{G,η}(W)`. -/
theorem μη_apply_edgeRule {e : SGEdge H S} {W : AWord (G.smHardware η)}
    (h : (G.edgeRule η e).Applicable W) :
    G.μη η ((G.edgeRule η e).apply W) = e.apply (G.μη η W) := by
  have h' := (applicable_edgeRule_iff e W).1 h
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) rfl
  change (tapeOf e.act (η.symm (η i))).apply (W.w (η i)) = e.act.tl i * W.w (η i) * e.act.tr i
  rw [η.symm_apply_apply]
  rcases hg : e.act.g i with _ | u
  · rw [tapeOf_none hg]; rfl
  · rw [tapeOf_some hg]
    show e.act.tl i * u * e.act.tr i = e.act.tl i * W.w (η i) * e.act.tr i
    rw [show W.w (η i) = u from h'.2 i u hg]

variable (G η)

/-- **CW23, Theorem 3.4(b)(ii).** For every computation `ε = (w₀, τ₁, …, τ_n, w_n)` of `S(G, η)`,
there are edges `e_i ∈ E_G` with `τ_{e_i} = τ_i`, and for every such choice
`μ_{G,η}(w₀), e₁, …, e_n, μ_{G,η}(w_n)` is a computation of `G`. (When the actions of `G` are
left-normal, `e_i = φ(τ_i)` is unique, by `theorem_3_4_b_i`.) -/
theorem theorem_3_4_b_ii {n : ℕ} (ε : (G.toSMachine η).Computation n) :
    (∀ i, ∃ e ∈ G.E, G.edgeRule η e = ε.τ i) ∧
      ∀ es : Fin n → SGEdge H S, (∀ i, es i ∈ G.E ∧ G.edgeRule η (es i) = ε.τ i) →
        ∃ δ : G.Computation n, δ.e = es ∧ ∀ i, δ.c i = G.μη η (ε.w i) := by
  refine ⟨fun i => ε.mem i, fun es hes => ?_⟩
  have happ : ∀ i, (G.edgeRule η (es i)).Applicable (ε.w i.castSucc) := fun i => by
    rw [(hes i).2]; exact ε.app i
  refine ⟨⟨fun i => G.μη η (ε.w i), es, fun i => (hes i).1,
    fun i => (applicable_edgeRule_iff _ _).1 (happ i), fun i => ?_⟩, rfl, fun i => rfl⟩
  rw [ε.step i, ← (hes i).2, μη_apply_edgeRule (happ i)]

/-- **CW23, Theorem 3.4(b)(iii).** For every computation `δ = (w₀, s₀), e₁, …, e_n, (w_n, s_n)` of `G`,
`μ_{G,η}⁻¹(w₀, s₀), τ_{e₁}, …, τ_{e_n}, μ_{G,η}⁻¹(w_n, s_n)` is a computation of `S(G, η)`. -/
theorem theorem_3_4_b_iii {n : ℕ} (δ : G.Computation n) :
    ∃ ε : (G.toSMachine η).Computation n,
      (∀ i, ε.τ i = G.edgeRule η (δ.e i)) ∧ ∀ i, G.μη η (ε.w i) = δ.c i := by
  have happ : ∀ i, (G.edgeRule η (δ.e i)).Applicable ((G.μη η).symm (δ.c i.castSucc)) := by
    intro i
    rw [applicable_edgeRule_iff, Equiv.apply_symm_apply]; exact δ.app i
  refine ⟨⟨fun i => (G.μη η).symm (δ.c i), fun i => G.edgeRule η (δ.e i),
    fun i => ⟨δ.e i, δ.mem i, rfl⟩, happ, fun i => ?_⟩, fun i => rfl,
    fun i => Equiv.apply_symm_apply _ _⟩
  apply (G.μη η).injective
  rw [Equiv.apply_symm_apply, μη_apply_edgeRule (happ i), Equiv.apply_symm_apply, δ.step i]

/-! ### (b)(i): rules and edges -/

/-- Every rule of `S(G, η)` is `τ_e` for an edge `e` of `G`. -/
theorem edgeRule_surjOn : Set.SurjOn (G.edgeRule η) G.E (G.toSMachine η).rules :=
  fun _ hτ => hτ

variable {G η}

/-- `e ↦ τ_e` is injective on edges with left-normal actions. -/
theorem edgeRule_inj {e e' : SGEdge H S} (he : e.act.IsLeftNormal) (he' : e'.act.IsLeftNormal)
    (h : G.edgeRule η e = G.edgeRule η e') : e = e' := by
  have hst := congrArg (fun τ : SRule (G.smHardware η) => τ.st 0) h
  simp only [edgeRule, Option.some.injEq] at hst
  have h1 : e.tail = e'.tail := (Prod.ext_iff.1 hst).1
  have h2 : e.head = e'.head := (Prod.ext_iff.1 hst).2
  have htape : ∀ i, tapeOf e.act i = tapeOf e'.act i := fun i => by
    have := congrArg (fun τ : SRule (G.smHardware η) => τ.tape (η i)) h
    simpa [edgeRule] using this
  have hact : e.act = e'.act := by
    have key : ∀ i, e.act.g i = e'.act.g i ∧ e.act.tl i = e'.act.tl i ∧ e.act.tr i = e'.act.tr i := by
      intro i
      have hi := htape i
      rcases hg : e.act.g i with _ | u <;> rcases hg' : e'.act.g i with _ | u'
      · rw [tapeOf_none hg, tapeOf_none hg'] at hi
        simp only [TapeAct.bound.injEq] at hi
        exact ⟨rfl, hi⟩
      · rw [tapeOf_none hg, tapeOf_some hg'] at hi; exact absurd hi (by simp)
      · rw [tapeOf_some hg, tapeOf_none hg'] at hi; exact absurd hi (by simp)
      · rw [tapeOf_some hg, tapeOf_some hg'] at hi
        simp only [TapeAct.inner.injEq] at hi
        obtain ⟨rfl, h2⟩ := hi
        rw [he i u hg, he' i u hg', mul_one, mul_one, mul_left_inj] at h2
        exact ⟨rfl, h2, by rw [he i u hg, he' i u hg']⟩
    ext1
    · funext i; exact (key i).2.1
    · funext i; exact (key i).2.2
    · funext i; exact (key i).1
  cases e; cases e'
  simp only at h1 h2 hact
  subst h1 h2 hact
  rfl

variable (G η)

/-- **CW23, Theorem 3.4(b)(i)**, for S-graphs whose actions are left-normal: `e ↦ τ_e` is a
bijection from the edges of `G` onto the rules of `S(G, η)`. (Without the hypothesis it is false:
`theorem_3_4_b_i_false`.) -/
theorem theorem_3_4_b_i (hG : ∀ e ∈ G.E, e.act.IsLeftNormal) :
    Set.BijOn (G.edgeRule η) G.E (G.toSMachine η).rules :=
  ⟨fun e he => ⟨e, he, rfl⟩, fun _ he _ he' h => edgeRule_inj (hG _ he) (hG _ he') h,
    G.edgeRule_surjOn η⟩

/-! ### (c): partial duality -/

/-- the states of `G(S(G, η))` are the states of `G` -/
def stEquiv : (G.smHardware η).State ≃ S where
  toFun s := s 0
  invFun := G.stOf η
  left_inv s := (G.eq_stOf η s).symm
  right_inv _ := rfl

theorem reads_edgeRule_iff (e : SGEdge H S) (s : (G.smHardware η).State) :
    (G.edgeRule η e).Reads s ↔ s = G.stOf η e.tail := by
  constructor
  · intro h
    rw [G.eq_stOf η s, h 0 _ _ rfl]; rfl
  · rintro rfl j q p hj
    simp only [edgeRule, Option.some.injEq, Prod.mk.injEq] at hj
    exact hj.1

theorem act_edgeRule_map (e : SGEdge H S) :
    (G.edgeRule η e).act.map η.symm (fun _ => rfl) = e.act.normalize := by
  ext1
  · funext i
    change (tapeOf e.act (η.symm (η.symm.symm i))).tl = _
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply, SGAction.normalize]
    rcases hg : e.act.g i with _ | u
    · rw [tapeOf_none hg]; rfl
    · rw [tapeOf_some hg]; rfl
  · funext i
    change (tapeOf e.act (η.symm (η.symm.symm i))).tr = _
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply, SGAction.normalize]
    rcases hg : e.act.g i with _ | u
    · rw [tapeOf_none hg]; rfl
    · rw [tapeOf_some hg]; rfl
  · funext i
    change (tapeOf e.act (η.symm (η.symm.symm i))).g = _
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply, SGAction.normalize]
    rcases hg : e.act.g i with _ | u
    · rw [tapeOf_none hg]; rfl
    · rw [tapeOf_some hg]; rfl

theorem map_edge_edgeRule (e : SGEdge H S) :
    SGEdge.map (G.stEquiv η) η.symm (fun _ => rfl) ((G.edgeRule η e).edge (G.stOf η e.tail)) =
      e.normalize := by
  simp only [SGEdge.map, SRule.edge, SGEdge.normalize, act_edgeRule_map, SGEdge.mk.injEq,
    and_true]
  exact ⟨rfl, rfl⟩

/-- **CW23, Theorem 3.4(c)**, general form: `G(S(G, η)) ≅ N(G)`, where `N(G)` is `G` with every action
normalized. -/
theorem theorem_3_4_c_normalize : Nonempty (SGraph.Iso (G.toSMachine η).toSGraph G.normalize) := by
  refine ⟨⟨G.stEquiv η, η.symm, fun _ => rfl, ?_⟩⟩
  ext e'
  constructor
  · rintro ⟨e, he, rfl⟩
    refine ⟨(G.edgeRule η e).edge (G.stOf η e.tail), ?_, G.map_edge_edgeRule η e⟩
    exact (SMachine.mem_toSGraph_E _).2 ⟨_, ⟨e, he, rfl⟩,
      (G.edgeRule η e).edge_mem_edges ((G.reads_edgeRule_iff η e _).2 rfl)⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨e, he, rfl⟩, hr, hx⟩ := (SMachine.mem_toSGraph_E _).1 hx
    rw [(G.reads_edgeRule_iff η e _).1 hr] at hx
    subst hx
    exact ⟨e, he, (G.map_edge_edgeRule η e).symm⟩

theorem normalize_E_eq (hG : ∀ e ∈ G.E, e.act.IsLeftNormal) : G.normalize.E = G.E := by
  ext e
  constructor
  · rintro ⟨e', he', rfl⟩
    have : e'.normalize = e' := by
      simp [SGEdge.normalize, SGAction.normalize_eq_self _ (hG e' he')]
    rwa [this]
  · intro he
    refine ⟨e, he, ?_⟩
    simp [SGEdge.normalize, SGAction.normalize_eq_self _ (hG e he)]

/-- **CW23, Theorem 3.4(c)**, for S-graphs whose actions are left-normal: `G(S(G, η)) ≅ G`. (Without
the hypothesis it is false: `theorem_3_4_c_false`.) -/
theorem theorem_3_4_c (hG : ∀ e ∈ G.E, e.act.IsLeftNormal) :
    Nonempty (SGraph.Iso (G.toSMachine η).toSGraph G) := by
  obtain ⟨φ⟩ := G.theorem_3_4_c_normalize η
  exact ⟨⟨φ.σ, φ.ι, φ.hA, by rw [← G.normalize_E_eq hG]; exact φ.hE⟩⟩

end SGraph

/-! ### Counterexample to Theorem 3.4(b)(i) and (c) as printed -/

namespace Counterexample34bc

/-- one index with the alphabet `{a}` (`a = ()`) -/
def H : SGHardware Unit Unit := ⟨fun _ => Set.univ, inferInstance, fun _ => Set.finite_univ⟩

/-- the letter `a` -/
def a : FreeGroup Unit := FreeGroup.of ()

/-- the action `{[1 → a 1 a⁻¹], [1 = 1]}` -/
def act : SGAction H where
  tl _ := a
  tr _ := a⁻¹
  g _ := some 1
  tl_mem _ := of_mem_wordsOver (Set.mem_univ _)
  tr_mem _ := inv_mem (of_mem_wordsOver (Set.mem_univ _))
  g_mem _ _ h := by simp at h; exact h ▸ one_mem _

/-- the loop `e` at the only state, labelled by `act` -/
def e : SGEdge H Unit := ⟨(), (), act⟩

/-- the S-graph with the edges `e`, `e⁻¹` -/
def G : SGraph H Unit where
  finite_S := inferInstance
  E := {e, e.inv}
  finite_E := Set.toFinite _
  inv_mem x hx := by
    rcases hx with rfl | rfl
    · exact Or.inr rfl
    · rw [SGEdge.inv_inv]; exact Or.inl rfl

/-- the enumeration of the index set -/
def η : Unit ≃ Fin 1 := Equiv.ofUnique Unit (Fin 1)

theorem a_ne_inv : a ≠ a⁻¹ := by
  intro h
  have := congrArg FreeGroup.toWord h
  simp [a, FreeGroup.toWord_inv, FreeGroup.invRev] at this

theorem e_ne_inv : e ≠ e.inv := by
  intro h
  have := congrArg (fun x : SGEdge H Unit => x.act.tl ()) h
  exact a_ne_inv this

theorem edgeRule_eq : G.edgeRule η e = G.edgeRule η e.inv := by
  ext1
  · funext j; rfl
  · funext j
    simp only [SGraph.edgeRule, e, SGEdge.inv]
    rw [SGraph.tapeOf_some (u := 1) rfl, SGraph.tapeOf_some (u := a * 1 * a⁻¹) (by simp [act])]
    simp [act]

theorem subsingleton_state (s t : (G.smHardware η).State) : s = t := by
  rw [G.eq_stOf η s, G.eq_stOf η t]
  rfl

end Counterexample34bc

open Counterexample34bc in
/-- CW23, Theorem 3.4(b)(i) is false as printed: for the S-graph with one state, one index with
alphabet `{a}` and the two loops labelled `{[1 → a 1 a⁻¹], [1 = 1]}` and its inverse
`{[1 → a⁻¹ 1 a], [1 = 1]}`, the two edges give the same rule of `S(G, η)`. -/
theorem theorem_3_4_b_i_false : ¬ Set.InjOn (G.edgeRule η) G.E := fun h =>
  e_ne_inv (h (Or.inl rfl) (Or.inr rfl) edgeRule_eq)

open Counterexample34bc in
/-- CW23, Theorem 3.4(c) is false as printed: for the same S-graph, `G(S(G, η))` has a single edge,
so it is not isomorphic to `G`. -/
theorem theorem_3_4_c_false : ¬ Nonempty (SGraph.Iso (G.toSMachine η).toSGraph G) := by
  rintro ⟨φ⟩
  have key : ∀ x ∈ (G.toSMachine η).toSGraph.E,
      x = (G.edgeRule η e).edge (G.stOf η ()) := by
    intro x hx
    obtain ⟨_, ⟨y, hy, rfl⟩, hr, hx⟩ := (SMachine.mem_toSGraph_E _).1 hx
    have hy' : G.edgeRule η y = G.edgeRule η e := by
      rcases hy with rfl | rfl
      · rfl
      · exact edgeRule_eq.symm
    rw [hx, hy', subsingleton_state x.tail (G.stOf η ())]
  have h1 : e ∈ G.E := Or.inl rfl
  have h2 : e.inv ∈ G.E := Or.inr rfl
  rw [φ.hE] at h1 h2
  obtain ⟨x, hx, hxe⟩ := h1
  obtain ⟨y, hy, hye⟩ := h2
  rw [key x hx] at hxe
  rw [key y hy] at hye
  exact e_ne_inv (hxe.symm.trans hye)

end SMachineEmulation
