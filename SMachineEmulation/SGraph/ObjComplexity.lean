/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.Theorem810
import SMachineEmulation.SGraph.Complexity

/-!
# Complexity of objects (CW23, Section 9: Definition 9.3, Lemma 9.4)

Chornomaz–Wagner (arXiv:2304.07603), Section 9. For a computation `ε` of an S-graph, `tm(ε)` is its
length, `sp(ε)` the largest size of its words and `ar(ε)` the sum of these sizes, where the size of a
word is the sum of the lengths of its tape words. For an operation `op` of an object, a computation
*realizes* `(w₁, w₂) ∈ IO^{s₁,s₂}_op` if it goes from `(w₁ ⊔ 1^int, s₁)` to `(w₂ ⊔ 1^int, s₂)`; it
*EXP-realizes* the pair if it is a computation of `EXP(op)` doing the same. `TMSP_op ≤ (f, g)` says
that every such pair with words of size at most `n` is realized in time `f(n)` and space `g(n)`.

The definitions are stated for any object `X` and semantics `σ`. For an object `o` at degree `n` of
the hierarchy of expanded objects (`EAvail`, `SGraph/Theorem810.lean`) EXP-realizing computations
are the realizing computations of `EXP(o)`, an object of degree `0`; by Theorem 8.10 (g) the IO
relations of `o` and `EXP(o)` agree (`ExpLevel.IO_iff`).

## Results

* `Graph.GComp.tm`, `sp`, `ar`, the empty computation `nil`, the inverse computation `rev`
  (`sp_rev`, `ar_rev`).
* `Obj.Realizes`, `Obj.io_iff_exists_realizes`, `Obj.tmOp`, `spOp`, `arOp`, `TMOp`, `SPOp`, `AROp`,
  `Obj.TMSPleOp`, `Obj.TMSPle`, `Obj.TMSPasymp`, `Obj.TMSPasymp₁` (Definition 9.3);
  `ExpLevel.TMSPle` for objects of the expansion hierarchy.
* `Obj.lemma_9_4_rev`: `TMSP_Obj ≤ (f, g)` iff every pair of `IO_op` that does not go from `f` to
  `s` is realized within the bounds at `n = max(|w₁|, |w₂|)`.
* `Obj.lemma_9_4`: Lemma 9.4: for growth functions `f`, `g` with `g(n) ≥ n`, `TMSP_Obj ≤ (f, g)`
  iff every essential quadruple (`s₁ = op_s` and `s₂ = op_f`, or `s₁ = s₂` and `w₁ ≠ w₂`) is
  realized within the bounds at `n = max(|w₁|, |w₂|)`.
-/

namespace SMachineEmulation

namespace SStar

open CW

universe u v

variable {ι α : Type u} [DecidableEq α]

namespace Graph

variable {O : Type v} {d : O → Iface ι α} {σ : ∀ o, Sem (d o)} {S : Type} {G : Graph O d S}

/-- the size `|w| = ∑_{i ∈ I_G} |w(i)|` of a word of an S-graph (CW23, Definition 9.3) -/
def wsize (w : G.W) : ℕ := ∑ i, (w i).norm

namespace GComp

/-- the time `tm(ε) = |ε|` of a computation (CW23, Definition 9.3) -/
def tm {n : ℕ} (_ : G.GComp σ n) : ℕ := n

/-- the space `sp(ε) = max {|w'| | w' ∈ [ε]}` of a computation (CW23, Definition 9.3) -/
def sp {n : ℕ} (δ : G.GComp σ n) : ℕ := Finset.univ.sup fun j => wsize (δ.c j).1

/-- the area `ar(ε) = ∑_{w' ∈ [ε]} |w'|` of a computation (CW23, Definition 9.3) -/
def ar {n : ℕ} (δ : G.GComp σ n) : ℕ := ∑ j, wsize (δ.c j).1

theorem wsize_le_sp {n : ℕ} (δ : G.GComp σ n) (j : Fin (n + 1)) : wsize (δ.c j).1 ≤ δ.sp :=
  Finset.le_sup (f := fun j => wsize (δ.c j).1) (Finset.mem_univ j)

theorem sp_le {n : ℕ} (δ : G.GComp σ n) {b : ℕ} (h : ∀ j, wsize (δ.c j).1 ≤ b) : δ.sp ≤ b :=
  Finset.sup_le fun j _ => h j

/-- the empty computation at a configuration whose word is in `GL_G` -/
def nil (c : G.W × S) (hc : c.1 ∈ G.GL σ) : G.GComp σ 0 where
  c _ := c
  e := Fin.elim0
  p := Fin.elim0
  q := Fin.elim0
  mem j := j.elim0
  tail j := j.elim0
  head j := j.elim0
  io j := j.elim0
  gl := hc

theorem sp_nil (c : G.W × S) (hc : c.1 ∈ G.GL σ) : (nil c hc).sp = wsize c.1 :=
  le_antisymm (sp_le _ fun _ => le_rfl) (wsize_le_sp (nil c hc) 0)

/-- the inverse computation `ε⁻¹` (CW23, proof of Lemma 9.4) -/
def rev {n : ℕ} (δ : G.GComp σ n) : G.GComp σ n where
  c j := δ.c j.rev
  e j := δ.e j.rev
  p j := δ.q j.rev
  q j := δ.p j.rev
  mem j := δ.mem j.rev
  tail j := by
    show (δ.c j.castSucc.rev).2 = (δ.e j.rev).pick (δ.q j.rev)
    rw [Fin.rev_castSucc]
    exact δ.head j.rev
  head j := by
    show (δ.c j.succ.rev).2 = (δ.e j.rev).pick (δ.p j.rev)
    rw [Fin.rev_succ]
    exact δ.tail j.rev
  io j := by
    show G.IOl σ (δ.e j.rev).lab (δ.q j.rev) (δ.p j.rev) (δ.c j.castSucc.rev).1 (δ.c j.succ.rev).1
    rw [Fin.rev_castSucc, Fin.rev_succ]
    have h := δ.io j.rev
    exact ⟨h.2.1, h.1, G.lemma_7_4_2 σ h.2.2⟩
  gl := δ.gl_all _

omit [DecidableEq α] in
theorem rev_c {n : ℕ} (δ : G.GComp σ n) (j : Fin (n + 1)) : δ.rev.c j = δ.c j.rev := rfl

omit [DecidableEq α] in
theorem rev_c_zero {n : ℕ} (δ : G.GComp σ n) : δ.rev.c 0 = δ.c (Fin.last n) := by
  rw [rev_c, Fin.rev_zero]

omit [DecidableEq α] in
theorem rev_c_last {n : ℕ} (δ : G.GComp σ n) : δ.rev.c (Fin.last n) = δ.c 0 := by
  rw [rev_c, Fin.rev_last]

theorem sp_rev {n : ℕ} (δ : G.GComp σ n) : δ.rev.sp = δ.sp := by
  refine le_antisymm (sp_le _ fun j => wsize_le_sp δ j.rev) (sp_le _ fun j => ?_)
  have := wsize_le_sp δ.rev j.rev
  rwa [rev_c, Fin.rev_rev] at this

theorem ar_rev {n : ℕ} (δ : G.GComp σ n) : δ.rev.ar = δ.ar :=
  Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl

end GComp

end Graph

namespace Obj

variable {O : Type v} {d : O → Iface ι α} (σ : ∀ o, Sem (d o)) (X : Obj O d)

/-- the size `|w ⊔ 1^int|` of the word of the operation `m` with the given external and value
words -/
noncomputable def osize (m : Fin X.k) (u : OW α (X.op m).ext X.val) : ℕ :=
  Graph.wsize (X.mkWord m u)

/-- `δ` *realizes* `(w₁, w₂) ∈ IO^{s₁,s₂}_op` (CW23, Definition 9.3): it is a computation of `op`
between `(w₁ ⊔ 1^int, s₁)` and `(w₂ ⊔ 1^int, s₂)`. For `X = EXP(Obj)` this is *EXP-realizing*. -/
def Realizes (m : Fin X.k) (c c' : OW α (X.op m).ext X.val × Bool) {N : ℕ}
    (δ : (X.op m).G.GComp σ N) : Prop :=
  δ.c 0 = X.cfg m c ∧ δ.c (Fin.last N) = X.cfg m c'

omit [DecidableEq α] in
/-- `(w₁, w₂) ∈ IO^{s₁,s₂}_op` iff some computation realizes it, for `w₁, w₂` in the natural domain
(CW23, Definition 9.3) -/
theorem io_iff_exists_realizes {m : Fin X.k} {c c' : OW α (X.op m).ext X.val × Bool}
    (hc : X.mkWord m c.1 ∈ X.ND1 σ m) (hc' : X.mkWord m c'.1 ∈ X.ND1 σ m) :
    X.IO σ m c c' ↔ ∃ N, ∃ δ : (X.op m).G.GComp σ N, X.Realizes σ m c c' δ :=
  X.IO_iff_REACH σ hc hc'

omit [DecidableEq α] in
theorem exists_realizes {m : Fin X.k} {c c' : OW α (X.op m).ext X.val × Bool} (h : X.IO σ m c c') :
    ∃ N, ∃ δ : (X.op m).G.GComp σ N, X.Realizes σ m c c' δ :=
  (X.io_iff_exists_realizes σ (X.IO_nd1 σ h).1 (X.IO_nd1 σ h).2).1 h

/-- `tm_op(w₁, s₁, w₂, s₂)`: the minimal time of a realizing computation (CW23, Definition 9.3) -/
noncomputable def tmOp (m : Fin X.k) (c c' : OW α (X.op m).ext X.val × Bool) : ℕ :=
  sInf {N | ∃ δ : (X.op m).G.GComp σ N, X.Realizes σ m c c' δ}

/-- `sp_op(w₁, s₁, w₂, s₂)`: the minimal space of a realizing computation -/
noncomputable def spOp (m : Fin X.k) (c c' : OW α (X.op m).ext X.val × Bool) : ℕ :=
  sInf {s | ∃ N, ∃ δ : (X.op m).G.GComp σ N, X.Realizes σ m c c' δ ∧ δ.sp = s}

/-- `ar_op(w₁, s₁, w₂, s₂)`: the minimal area of a realizing computation -/
noncomputable def arOp (m : Fin X.k) (c c' : OW α (X.op m).ext X.val × Bool) : ℕ :=
  sInf {s | ∃ N, ∃ δ : (X.op m).G.GComp σ N, X.Realizes σ m c c' δ ∧ δ.ar = s}

/-- the pairs of `IO_op` with words of size at most `n` -/
def ioLe (m : Fin X.k) (n : ℕ) : Set ((OW α (X.op m).ext X.val × Bool) ×
    (OW α (X.op m).ext X.val × Bool)) :=
  {x | X.IO σ m x.1 x.2 ∧ X.osize m x.1.1 ≤ n ∧ X.osize m x.2.1 ≤ n}

/-- the time complexity `TM_op(n)` (CW23, Definition 9.3; `sSup` of an unbounded set is `0`) -/
noncomputable def TMOp (m : Fin X.k) (n : ℕ) : ℕ :=
  sSup ((fun x => X.tmOp σ m x.1 x.2) '' X.ioLe σ m n)

/-- the space complexity `SP_op(n)` -/
noncomputable def SPOp (m : Fin X.k) (n : ℕ) : ℕ :=
  sSup ((fun x => X.spOp σ m x.1 x.2) '' X.ioLe σ m n)

/-- the area complexity `AR_op(n)` -/
noncomputable def AROp (m : Fin X.k) (n : ℕ) : ℕ :=
  sSup ((fun x => X.arOp σ m x.1 x.2) '' X.ioLe σ m n)

/-- `(w₁, s₁, w₂, s₂)` is realized in time `f(n)` and space `g(n)` for `n = max(|w₁|, |w₂|)` -/
def BoundedAt (m : Fin X.k) (f g : ℕ → ℝ) (c c' : OW α (X.op m).ext X.val × Bool) : Prop :=
  ∃ N, ∃ δ : (X.op m).G.GComp σ N, X.Realizes σ m c c' δ ∧
    (N : ℝ) ≤ f (max (X.osize m c.1) (X.osize m c'.1)) ∧
    (δ.sp : ℝ) ≤ g (max (X.osize m c.1) (X.osize m c'.1))

/-- `TMSP_op ≤ (f, g)` (CW23, Definition 9.3): every `(w₁, w₂) ∈ IO^{s₁,s₂}_op` with
`|w₁|, |w₂| ≤ n` is realized by a computation of time at most `f(n)` and space at most `g(n)`. -/
def TMSPleOp (m : Fin X.k) (f g : ℕ → ℝ) : Prop :=
  ∀ n c c', X.IO σ m c c' → X.osize m c.1 ≤ n → X.osize m c'.1 ≤ n →
    ∃ N, ∃ δ : (X.op m).G.GComp σ N, X.Realizes σ m c c' δ ∧ (N : ℝ) ≤ f n ∧ (δ.sp : ℝ) ≤ g n

/-- `TMSP_Obj ≤ (f, g)` (CW23, Definition 9.3): `TMSP_op ≤ (f, g)` for every operation -/
def TMSPle (f g : ℕ → ℝ) : Prop := ∀ m, X.TMSPleOp σ m f g

/-- `TMSP_Obj ≼ (f', g')` (CW23, Definition 9.3) -/
def TMSPasymp (f' g' : ℕ → ℝ) : Prop :=
  ∃ f g, IsGrowth f ∧ IsGrowth g ∧ X.TMSPle σ f g ∧ GrowthEquiv f f' ∧ GrowthEquiv g g'

/-- `TMSP_Obj ≼₁ (f', g')` (CW23, Definition 9.3) -/
def TMSPasymp₁ (f' g' : ℕ → ℝ) : Prop :=
  ∃ f g, IsGrowth f ∧ IsGrowth g ∧ X.TMSPle σ f g ∧ GrowthEquiv₁ f f' ∧ GrowthEquiv₁ g g'

/-- the *essential* quadruples of CW23, Section 9: `s₁ = op_s` and `s₂ = op_f`, or `s₁ = s₂` and
`w₁ ≠ w₂` -/
def Essential {m : Fin X.k} (c c' : OW α (X.op m).ext X.val × Bool) : Prop :=
  (c.2 = false ∧ c'.2 = true) ∨ (c.2 = c'.2 ∧ c.1 ≠ c'.1)

variable {σ X}

theorem boundedAt_of_TMSPleOp {m : Fin X.k} {f g : ℕ → ℝ} (h : X.TMSPleOp σ m f g)
    {c c' : OW α (X.op m).ext X.val × Bool} (hio : X.IO σ m c c') : X.BoundedAt σ m f g c c' :=
  h _ c c' hio (le_max_left _ _) (le_max_right _ _)

theorem TMSPleOp_of_boundedAt {m : Fin X.k} {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (h : ∀ c c', X.IO σ m c c' → X.BoundedAt σ m f g c c') : X.TMSPleOp σ m f g := by
  intro n c c' hio hn hn'
  obtain ⟨N, δ, hδ, h₁, h₂⟩ := h c c' hio
  exact ⟨N, δ, hδ, h₁.trans (hf (max_le hn hn')), h₂.trans (hg (max_le hn hn'))⟩

/-- the inverse computation realizes the inverse pair (CW23, proof of Lemma 9.4) -/
theorem BoundedAt.symm {m : Fin X.k} {f g : ℕ → ℝ} {c c' : OW α (X.op m).ext X.val × Bool}
    (h : X.BoundedAt σ m f g c c') : X.BoundedAt σ m f g c' c := by
  obtain ⟨N, δ, ⟨h0, hN⟩, h₁, h₂⟩ := h
  refine ⟨N, δ.rev, ⟨by rw [Graph.GComp.rev_c_zero, hN], by rw [Graph.GComp.rev_c_last, h0]⟩,
    ?_, ?_⟩
  · rwa [max_comm]
  · rwa [Graph.GComp.sp_rev, max_comm]

/-- the empty computation realizes `(w, s₁, w, s₁)` in time `0` and space `|w|` -/
theorem boundedAt_refl {m : Fin X.k} {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n : ℕ, (n : ℝ) ≤ g n)
    {c : OW α (X.op m).ext X.val × Bool} (hc : X.mkWord m c.1 ∈ X.ND1 σ m) :
    X.BoundedAt σ m f g c c := by
  refine ⟨0, Graph.GComp.nil (X.cfg m c) (X.ND1_sub_GL σ m hc), ⟨rfl, rfl⟩, by
    exact_mod_cast hf _, ?_⟩
  rw [Graph.GComp.sp_nil, max_self]
  exact hg _

/-- **Lemma 9.4, reduction by inverse computations** (CW23): `TMSP_Obj ≤ (f, g)` iff every pair of
`IO_op` not going from `op_f` to `op_s` is realized within the bounds at `n = max(|w₁|, |w₂|)`. -/
theorem lemma_9_4_rev {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g) :
    X.TMSPle σ f g ↔ ∀ m c c', X.IO σ m c c' → (c.2 = false ∨ c'.2 = true) →
      X.BoundedAt σ m f g c c' := by
  refine ⟨fun h m c c' hio _ => boundedAt_of_TMSPleOp (h m) hio, fun h m => ?_⟩
  refine TMSPleOp_of_boundedAt hf hg fun c c' hio => ?_
  by_cases hs : c.2 = false ∨ c'.2 = true
  · exact h m c c' hio hs
  · rw [not_or, Bool.not_eq_false, Bool.not_eq_true] at hs
    exact (h m c' c (X.IO_symm σ hio) (.inl hs.2)).symm

/-- **Lemma 9.4** (CW23): for growth functions `f`, `g` with `g(n) ≥ n`, `TMSP_Obj ≤ (f, g)` iff
every essential quadruple of every operation is realized within the bounds at
`n = max(|w₁|, |w₂|)`. -/
theorem lemma_9_4 {f g : ℕ → ℝ} (hf : IsGrowth f) (hg : Monotone g) (hgn : ∀ n : ℕ, (n : ℝ) ≤ g n) :
    X.TMSPle σ f g ↔ ∀ m c c', X.IO σ m c c' → X.Essential c c' → X.BoundedAt σ m f g c c' := by
  rw [lemma_9_4_rev hf.1 hg]
  refine ⟨fun h m c c' hio he => h m c c' hio ?_, fun h m c c' hio hs => ?_⟩
  · rcases he with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact .inl h₁
    · cases h₂ : c.2
      · exact .inl rfl
      · exact .inr (h₁ ▸ h₂)
  by_cases hs' : c.2 = c'.2
  · by_cases hw : c.1 = c'.1
    · have e : c = c' := Prod.ext hw hs'
      subst e
      exact boundedAt_refl hf.2 hgn (X.IO_nd1 σ hio).1
    · exact h m c c' hio (.inr ⟨hs', hw⟩)
  · refine h m c c' hio (.inl ⟨?_, ?_⟩) <;> cases h₁ : c.2 <;> cases h₂ : c'.2 <;> simp_all

end Obj

/-! ### Objects of the expansion hierarchy -/

namespace ExpLevel

variable {ι' α' : Type} [DecidableEq α']

/-- `TMSP_o ≤ (f, g)` for an object `o` of degree `n`, through its expansion `EXP(o)` (CW23,
Definition 9.3) -/
def TMSPle (n : ℕ) (o : (EAvail ι' α' n).L.O) (f g : ℕ → ℝ) : Prop :=
  ((EAvail ι' α' n).E.obj o).TMSPle (σ0 ι' α') f g

omit [DecidableEq α'] in
/-- the IO relations of `o` and `EXP(o)` agree (CW23, Theorem 8.10 (g), used in Definition 9.3) -/
theorem IO_iff (n : ℕ) (o : (EAvail ι' α' n).L.O) (m) (c c') :
    ((EAvail ι' α' n).E.obj o).IO (σ0 ι' α') m c c' ↔
      ((EAvail ι' α' n).L.σ o).IO m ((EAvail ι' α' n).E.toI o m c) ((EAvail ι' α' n).E.toI o m c') :=
  ((EAvail ι' α' n).faithful o).IO_iff m c c'

end ExpLevel

end SStar

end SMachineEmulation
