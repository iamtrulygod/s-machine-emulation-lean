/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.Hardware
import Mathlib.Tactic.Group
import Mathlib.Data.Set.Finite.Basic

/-!
# S-graphs (CW23, Definitions 3.2 and 3.3)

Chornomaz–Wagner (arXiv:2304.07603, cited as CW23), Section 3:

* an S-graph hardware `H = (I, A)`: a finite index set `I` and finite alphabets `A_i` (`SGHardware`);
  the `L`-words `L_H = ×_i F(A_i)` (`SGHardware.L`);
* transformations, guards, actions and the inverse action (`SGAction`);
* S-graphs: finite symmetric directed multigraphs whose edges are labelled by actions; an edge is
  identified with its quadruple (tail, head, transformation, guard) (`SGEdge`, `SGraph`);
* configurations, application of an edge, computations (Definition 3.3), and isomorphism of
  S-graphs (`SGraph.Iso`).

The fragments of Definition 3.2 are in `SMachineEmulation/SGraph/Fragment.lean`.

Also: *left-normal* actions (guarded tapes have trivial right transformation) and the
normalization of an action (`SGAction.normalize`), which changes neither applicability nor results;
they are used to state the corrected form of Theorem 3.4 (b)(i), (c) in
`SMachineEmulation/SGraph/Correspondence.lean`.
-/

namespace SMachineEmulation

open FreeGroup

universe u w w'

variable {α : Type u} {I : Type w}

/-- An *S-graph hardware* `H = (I, A)` (CW23, Definition 3.2): a finite index set `I` and an `I`-tuple
of finite (not necessarily disjoint) alphabets `A_i ⊆ α`. -/
structure SGHardware (α : Type u) (I : Type w) where
  /-- the alphabets -/
  A : I → Set α
  finite_I : Finite I
  finite_A : ∀ i, (A i).Finite

namespace SGHardware

variable (H : SGHardware α I)

/-- `L_H = ×_{i ∈ I} F(A_i)`, the set of `L`-words (CW23, Definition 3.2): `I`-tuples of reduced
words. -/
def L : Set (I → FreeGroup α) := {w | ∀ i, w i ∈ wordsOver (H.A i)}

theorem one_mem_L : (1 : I → FreeGroup α) ∈ H.L := fun _ => one_mem _

end SGHardware

/-- An *action* `(t, g)` over `H` (CW23, Definition 3.2): a transformation `t`, given by the words
`t(i, l) = tl i` and `t(i, r) = tr i` in `L_i`, and a guard `g`, with `g i = none` for the value `NA`
and `g i = some u` (`u ∈ L_i`) otherwise. -/
@[ext]
structure SGAction (H : SGHardware α I) where
  /-- `t(i, l)` -/
  tl : I → FreeGroup α
  /-- `t(i, r)` -/
  tr : I → FreeGroup α
  /-- the guard; `none` is `NA` -/
  g : I → Option (FreeGroup α)
  tl_mem : ∀ i, tl i ∈ wordsOver (H.A i)
  tr_mem : ∀ i, tr i ∈ wordsOver (H.A i)
  g_mem : ∀ i u, g i = some u → u ∈ wordsOver (H.A i)

namespace SGAction

variable {H : SGHardware α I} (a : SGAction H)

/-- the transformation as a map `L → L`: `t(w) = (t_i^l w_i t_i^r)_i` (CW23, Definition 3.2) -/
def trans (w : I → FreeGroup α) : I → FreeGroup α := fun i => a.tl i * w i * a.tr i

theorem trans_mem {w : I → FreeGroup α} (hw : w ∈ H.L) : a.trans w ∈ H.L := fun i =>
  mul_mem (mul_mem (a.tl_mem i) (hw i)) (a.tr_mem i)

/-- The guard *accepts* `w` (CW23, Definition 3.3): `g(i) = NA` or `g(i) = w_i` for every `i`. -/
def Accepts (w : I → FreeGroup α) : Prop := ∀ i u, a.g i = some u → w i = u

/-- The *inverse action* `(t, g)⁻¹ = (t', g')` (CW23, Definition 3.2): `t'(i, p) = t(i, p)⁻¹`, and
`g'(i) = t_i^l g(i) t_i^r` (or `NA`). -/
def inv : SGAction H where
  tl i := (a.tl i)⁻¹
  tr i := (a.tr i)⁻¹
  g i := (a.g i).map fun u => a.tl i * u * a.tr i
  tl_mem i := inv_mem (a.tl_mem i)
  tr_mem i := inv_mem (a.tr_mem i)
  g_mem i u h := by
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact mul_mem (mul_mem (a.tl_mem i) (a.g_mem i v hv)) (a.tr_mem i)

@[simp] theorem inv_tl (i : I) : a.inv.tl i = (a.tl i)⁻¹ := rfl
@[simp] theorem inv_tr (i : I) : a.inv.tr i = (a.tr i)⁻¹ := rfl
@[simp] theorem inv_g (i : I) : a.inv.g i = (a.g i).map fun u => a.tl i * u * a.tr i := rfl

@[simp] theorem inv_inv : a.inv.inv = a := by
  ext1
  · funext i; simp
  · funext i; simp
  · funext i
    simp only [inv_g, inv_tl, inv_tr, Option.map_map]
    cases a.g i <;> simp [Function.comp_def, mul_assoc]

/-- If the guard of `a` accepts `w`, then the guard of `a⁻¹` accepts `t(w)` and `t'(t(w)) = w`
(CW23, Definition 3.3). -/
theorem Accepts.inv {a : SGAction H} {w : I → FreeGroup α} (h : a.Accepts w) :
    a.inv.Accepts (a.trans w) ∧ a.inv.trans (a.trans w) = w := by
  refine ⟨fun i u hu => ?_, ?_⟩
  · simp only [inv_g, Option.map_eq_some_iff] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    simp [trans, h i v hv]
  · funext i
    simp [trans, mul_assoc]

/-- `a` is *left-normal*: on every guarded index the right transformation is trivial. The actions
of the S-graph `G(S)` of an S-machine are left-normal (CW23, proof of Theorem 3.4(a) and
Example 3.5). -/
def IsLeftNormal : Prop := ∀ i u, a.g i = some u → a.tr i = 1

/-- The *normalization* of `a`: on a guarded index `i` with `g(i) = u`, the fragments
`[i → t^l i t^r]` become `[i → (t^l u t^r u⁻¹) i]`; nothing else changes. -/
def normalize : SGAction H where
  tl i := (a.g i).elim (a.tl i) fun u => a.tl i * u * a.tr i * u⁻¹
  tr i := (a.g i).elim (a.tr i) fun _ => 1
  g := a.g
  tl_mem i := by
    rcases h : a.g i with _ | u
    · exact a.tl_mem i
    · have hu := a.g_mem i u h
      exact mul_mem (mul_mem (mul_mem (a.tl_mem i) hu) (a.tr_mem i)) (inv_mem hu)
  tr_mem i := by
    rcases a.g i with _ | u
    · exact a.tr_mem i
    · exact one_mem _
  g_mem := a.g_mem

theorem isLeftNormal_normalize : a.normalize.IsLeftNormal := fun i u h => by
  simp only [normalize] at h ⊢
  simp [h]

theorem normalize_eq_self (h : a.IsLeftNormal) : a.normalize = a := by
  ext1
  · funext i
    simp only [normalize]
    rcases hg : a.g i with _ | u
    · rfl
    · simp [h i u hg]
  · funext i
    simp only [normalize]
    rcases hg : a.g i with _ | u
    · rfl
    · simp [h i u hg]
  · rfl

theorem accepts_normalize {w : I → FreeGroup α} : a.normalize.Accepts w ↔ a.Accepts w := Iff.rfl

/-- The normalized action acts as the action on every accepted word. -/
theorem Accepts.trans_normalize {a : SGAction H} {w : I → FreeGroup α} (h : a.Accepts w) :
    a.normalize.trans w = a.trans w := by
  funext i
  simp only [trans, normalize]
  rcases hg : a.g i with _ | u
  · rfl
  · simp [h i u hg]

theorem normalize_inv : a.normalize.inv = a.inv.normalize := by
  ext1
  · funext i
    simp only [inv_tl, normalize, inv_g]
    rcases a.g i with _ | u
    · rfl
    · simp [mul_assoc]
  · funext i
    simp only [inv_tr, normalize, inv_g]
    rcases a.g i with _ | u
    · rfl
    · simp
  · funext i
    simp only [inv_g, normalize]
    rcases a.g i with _ | u
    · rfl
    · simp [mul_assoc]

end SGAction

/-- An edge `(s₁, s₂, t, g)` of an S-graph over `H` with states `S` (CW23, Definition 3.2). -/
@[ext]
structure SGEdge (H : SGHardware α I) (S : Type w') where
  /-- the tail `T(e)` -/
  tail : S
  /-- the head `H(e)` -/
  head : S
  /-- the label `Lab(e)` -/
  act : SGAction H

namespace SGEdge

variable {H : SGHardware α I} {S : Type w'} (e : SGEdge H S)

/-- The inverse edge `(s₂, s₁, (t, g)⁻¹)`. -/
def inv : SGEdge H S := ⟨e.head, e.tail, e.act.inv⟩

@[simp] theorem inv_inv : e.inv.inv = e := by
  simp [inv]

/-- A *configuration* `(w, s) ∈ L_H × S_G` (CW23, Definition 3.3). -/
abbrev Conf (H : SGHardware α I) (S : Type w') := H.L × S

/-- `e` is *applicable* to `(w, s)` (CW23, Definition 3.3): `s` is the tail of `e` and the guard
accepts `w`. -/
def Applicable (c : Conf H S) : Prop := c.2 = e.tail ∧ e.act.Accepts c.1

/-- `e(w, s) = (t(w), s₂)` (CW23, Definition 3.3), defined for every configuration. -/
def apply (c : Conf H S) : Conf H S := (⟨e.act.trans c.1, e.act.trans_mem c.1.2⟩, e.head)

/-- If `e` is applicable to `(w, s)`, then `e⁻¹` is applicable to `e(w, s)` and
`e⁻¹(e(w, s)) = (w, s)` (CW23, Definition 3.3). -/
theorem Applicable.inv {e : SGEdge H S} {c : Conf H S} (h : e.Applicable c) :
    e.inv.Applicable (e.apply c) ∧ e.inv.apply (e.apply c) = c := by
  obtain ⟨h1, h2⟩ := h
  have := h2.inv
  refine ⟨⟨rfl, this.1⟩, ?_⟩
  obtain ⟨⟨w, hw⟩, s⟩ := c
  simp only at h1
  subst h1
  simp only [apply, SGEdge.inv, Prod.mk.injEq, and_true]
  exact Subtype.ext this.2

/-- the edge with normalized action -/
def normalize : SGEdge H S := ⟨e.tail, e.head, e.act.normalize⟩

theorem applicable_normalize {c : Conf H S} : e.normalize.Applicable c ↔ e.Applicable c := Iff.rfl

theorem Applicable.apply_normalize {e : SGEdge H S} {c : Conf H S} (h : e.Applicable c) :
    e.normalize.apply c = e.apply c := by
  simp only [apply, normalize, h.2.trans_normalize]

theorem normalize_inv : e.normalize.inv = e.inv.normalize := by
  simp [normalize, inv, SGAction.normalize_inv]

end SGEdge

/-- An *S-graph* over `H` with states `S` (CW23, Definition 3.2): a finite directed graph, loops and
multiple edges allowed, whose edges are labelled by actions over `H` and identified with their
quadruples `(s₁, s₂, t, g)`, and which is symmetric: with every edge it contains the inverse edge. -/
structure SGraph (H : SGHardware α I) (S : Type w') where
  finite_S : Finite S
  /-- the edges -/
  E : Set (SGEdge H S)
  finite_E : E.Finite
  inv_mem : ∀ e ∈ E, e.inv ∈ E

namespace SGraph

variable {H : SGHardware α I} {S : Type w'} (G : SGraph H S)

/-- A *computation* `(w₀, s₀), e₁, (w₁, s₁), …, e_n, (w_n, s_n)` of `G` (CW23, Definition 3.3):
every `e_i` is an edge of `G` applicable to `(w_{i-1}, s_{i-1})` with `e_i(w_{i-1}, s_{i-1}) =
(w_i, s_i)`. -/
structure Computation (n : ℕ) where
  /-- the configurations -/
  c : Fin (n + 1) → SGEdge.Conf H S
  /-- the computation path -/
  e : Fin n → SGEdge H S
  mem : ∀ i, e i ∈ G.E
  app : ∀ i, (e i).Applicable (c i.castSucc)
  step : ∀ i, c i.succ = (e i).apply (c i.castSucc)

namespace Computation

variable {G} {n : ℕ}

/-- The computation path is a path in `G`: `s_{i-1} = T(e_i)` and `s_i = H(e_i)` (CW23,
Definition 3.3). -/
theorem tail_head (δ : G.Computation n) (i : Fin n) :
    (δ.c i.castSucc).2 = (δ.e i).tail ∧ (δ.c i.succ).2 = (δ.e i).head :=
  ⟨(δ.app i).1, by rw [δ.step]; rfl⟩

/-- For a configuration and a path there is at most one computation supported by the path with that
starting configuration (CW23, Definition 3.3). -/
theorem ext_of {δ δ' : G.Computation n} (h0 : δ.c 0 = δ'.c 0) (he : δ.e = δ'.e) : δ = δ' := by
  have hc : δ.c = δ'.c := by
    funext i
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih => rw [δ.step, δ'.step, he, ih]
  cases δ; cases δ'
  simp only at hc he
  subst hc he
  rfl

end Computation

/-- The S-graph with every action normalized (`SGAction.normalize`). -/
def normalize : SGraph H S where
  finite_S := G.finite_S
  E := SGEdge.normalize '' G.E
  finite_E := G.finite_E.image _
  inv_mem := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨e.inv, G.inv_mem e he, (SGEdge.normalize_inv e).symm⟩

end SGraph

namespace SGAction

variable {I' : Type*} {H : SGHardware α I} {H' : SGHardware α I'}

/-- An action reindexed along a bijection `ι : I ≃ I'` of index sets with `A'_{ι i} = A_i`. -/
def map (ι : I ≃ I') (hA : ∀ i, H'.A (ι i) = H.A i) (a : SGAction H) : SGAction H' where
  tl i' := a.tl (ι.symm i')
  tr i' := a.tr (ι.symm i')
  g i' := a.g (ι.symm i')
  tl_mem i' := by rw [← ι.apply_symm_apply i', hA, ι.symm_apply_apply]; exact a.tl_mem _
  tr_mem i' := by rw [← ι.apply_symm_apply i', hA, ι.symm_apply_apply]; exact a.tr_mem _
  g_mem i' u h := by
    rw [← ι.apply_symm_apply i', hA]; exact a.g_mem _ u h

end SGAction

namespace SGEdge

variable {I' : Type*} {S' : Type*} {H : SGHardware α I} {H' : SGHardware α I'} {S : Type w'}

/-- An edge with renamed states and reindexed action. -/
def map (σ : S ≃ S') (ι : I ≃ I') (hA : ∀ i, H'.A (ι i) = H.A i) (e : SGEdge H S) : SGEdge H' S' :=
  ⟨σ e.tail, σ e.head, e.act.map ι hA⟩

end SGEdge

namespace SGraph

variable {I' : Type*} {S' : Type*} {H : SGHardware α I} {H' : SGHardware α I'} {S : Type w'}

/-- An *isomorphism* `G ≅ G'` of S-graphs (CW23, Section 3): bijections between the states and
between the index sets (with the same alphabets) which carry the edges of `G` onto those of `G'`. -/
structure Iso (G : SGraph H S) (G' : SGraph H' S') where
  /-- the renaming of states -/
  σ : S ≃ S'
  /-- the reindexing -/
  ι : I ≃ I'
  hA : ∀ i, H'.A (ι i) = H.A i
  hE : G'.E = SGEdge.map σ ι hA '' G.E

end SGraph

end SMachineEmulation
