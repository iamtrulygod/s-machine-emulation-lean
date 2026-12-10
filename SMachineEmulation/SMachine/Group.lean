/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Fin.Basic

/-!
# The groups `M(S)` and `G(S)` of an S-machine

Following 2509.17841, Section 7.1 (and 2010.05381, Section 6.1). The group `M(S)` has generators
the state letters `Q`, the tape letters `Y`, and letters `θ_i` for every positive rule `θ` and every
`i ∈ {0, …, N}` (in the paper `θ_{N+1} = θ_0`), and relations

* `(θ, q)`-relations: `q_i θ_{i+1} = θ_i ω_{i,θ} q_i' α_{i+1,θ}`, where `θ` reads `q_i` and writes
  `q_i'` in part `i` (the paper writes `v_i` for `ω_{i,θ}` and `u_{i+1}` for `α_{i+1,θ}`);
* `(θ, a)`-relations: `θ_i a = a θ_i` for `a ∈ Y_i(θ)`.

Here `θ_i` is the copy of `θ` for the `Q_{i-1}Q_i`-sector (sector `i`; sector `0` is `Q_N Q_0`).
`G(S)` adds the hub relation `W_ac = 1`, and `M_Ω(S)`, `G_Ω(S)` add relators `Ω ⊆ F(Y)`.

The paper defines these groups for a cyclic machine, and uses Lemma 2.1 to assume that the words
`α_{i,θ}`, `ω_{i,θ}` have length at most one; the definitions below make sense in general (for a
non-cyclic machine, `Y_0 = ∅`, and they are the groups of the machine viewed as cyclic).

The main statement proved here is Lemma 8.2 of 2509.17841 (Lemma 7.2 of 2010.05381): if
`Y_0 = ∅` (the paper's `Y_{s+1} = ∅`), every accepted configuration is trivial in `G(S)` and
`G_Ω(S)`. The paper deduces it from trapezia (its Lemma 7.3); here it is proved directly: if `W` is
a θ-admissible configuration then `W · θ = θ₀⁻¹ W θ₀` in `M(S)` (`SMachine.conj_apply`).
-/

namespace SMachineEmulation

open FreeGroup
open Fin.NatCast

universe u v w

variable {Q : Type u} {Y : Type v} {R : Type w}

/-- A telescoping product: if `t_i⁻¹ x_i t_{i+1} = b_i x'_i a_{i+1}` for `i ≤ n` and `t_{j+1}`
commutes with `y_j` for `j < n`, then `t_0⁻¹ (x_0 y_0 x_1 ⋯ y_{n-1} x_n) t_{n+1}` equals
`b_0 (x'_0 (a_1 y_0 b_1) x'_1 ⋯ (a_n y_{n-1} b_n) x'_n) a_{n+1}`. -/
theorem conj_telescope {G : Type*} [Group G] (x x' y a b t : ℕ → G) (n : ℕ)
    (hx : ∀ i ≤ n, (t i)⁻¹ * x i * t (i + 1) = b i * x' i * a (i + 1))
    (hy : ∀ j < n, (t (j + 1))⁻¹ * y j * t (j + 1) = y j) :
    (t 0)⁻¹ * (x 0 * ((List.range n).map fun j => y j * x (j + 1)).prod) * t (n + 1) =
      b 0 * (x' 0 * ((List.range n).map fun j => a (j + 1) * y j * b (j + 1) * x' (j + 1)).prod) *
        a (n + 1) := by
  induction n with
  | zero => simpa using hx 0 le_rfl
  | succ n ih =>
    have ih := ih (fun i hi => hx i (by omega)) (fun j hj => hy j (by omega))
    have e1 := hx (n + 1) le_rfl
    have e2 := hy n (by omega)
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    calc (t 0)⁻¹ * (x 0 * (((List.range n).map fun j => y j * x (j + 1)).prod *
            (y n * x (n + 1)))) * t (n + 1 + 1)
        = ((t 0)⁻¹ * (x 0 * ((List.range n).map fun j => y j * x (j + 1)).prod) * t (n + 1)) *
            ((t (n + 1))⁻¹ * y n * t (n + 1)) * ((t (n + 1))⁻¹ * x (n + 1) * t (n + 1 + 1)) := by
          group
      _ = _ := by rw [ih, e1, e2]; group

/-- `List.ofFn` as a map over `List.range`. -/
theorem ofFn_eq_map_range {β : Type*} {n : ℕ} (f : Fin n → β) (g : ℕ → β)
    (h : ∀ j : Fin n, f j = g j) : List.ofFn f = (List.range n).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact h ⟨i, by simpa using h1⟩

namespace SMachine

variable (S : SMachine Q Y R)

/-- The generators of `M(S)`: state letters, tape letters, and `θ_i` for `θ ∈ Θ⁺` and
`0 ≤ i ≤ N`. -/
abbrev Gen := Q ⊕ Y ⊕ (R × Fin (S.N + 1))

/-- the generator `q` -/
def qGen (q : Q) : FreeGroup S.Gen := FreeGroup.of (Sum.inl q)

/-- tape words, inside the free group on the generators -/
def aHom : FreeGroup Y →* FreeGroup S.Gen := FreeGroup.map fun a => Sum.inr (Sum.inl a)

/-- the generator `θ_i` -/
def tGen (r : R) (i : Fin (S.N + 1)) : FreeGroup S.Gen := FreeGroup.of (Sum.inr (Sum.inr (r, i)))

/-- words over `Q ∪ Y`, inside the free group on the generators -/
def wHom : FreeGroup (Q ⊕ Y) →* FreeGroup S.Gen :=
  FreeGroup.map (Sum.elim Sum.inl fun a => Sum.inr (Sum.inl a))

/-- The `(θ, q)`-relator `q_i θ_{i+1} (θ_i ω_{i,θ} q_i' α_{i+1,θ})⁻¹`. -/
def thetaQRel (r : R) (i : Fin (S.N + 1)) : FreeGroup S.Gen :=
  S.qGen ((S.rule r).src i) * S.tGen r (i + 1) *
    (S.tGen r i * S.aHom ((S.rule r).ω i) * S.qGen ((S.rule r).tgt i) *
      S.aHom ((S.rule r).α (i + 1)))⁻¹

/-- The `(θ, a)`-relator `θ_i a (a θ_i)⁻¹`. -/
def thetaARel (r : R) (i : Fin (S.N + 1)) (a : Y) : FreeGroup S.Gen :=
  S.tGen r i * S.aHom (FreeGroup.of a) * (S.aHom (FreeGroup.of a) * S.tGen r i)⁻¹

/-- The defining relators of `M(S)`: the `(θ, q)`-relators for `θ ∈ Θ⁺`, `0 ≤ i ≤ N`, and the
`(θ, a)`-relators for `a ∈ Y_i(θ)`. -/
def rels : Set (FreeGroup S.Gen) :=
  Set.range (fun p : R × Fin (S.N + 1) => S.thetaQRel p.1 p.2) ∪
    {x | ∃ r i a, a ∈ (S.rule r).dom ∩ S.Ys i ∧ x = S.thetaARel r i a}

/-- The group `M(S)` (2509.17841, Section 7.1). -/
abbrev MGroup := PresentedGroup S.rels

/-- The group `M_Ω(S) = M(S)/⟨⟨Ω⟩⟩`, with `a`-relators `Ω ⊆ F(Y)` (2509.17841, Section 7.1). -/
abbrev MGroupΩ (Ω : Set (FreeGroup Y)) := PresentedGroup (S.rels ∪ S.aHom '' Ω)

/-- `wHom` on tape words is `aHom`. -/
theorem wHom_map_inr (x : FreeGroup Y) : S.wHom (FreeGroup.map Sum.inr x) = S.aHom x := by
  have : S.wHom.comp (FreeGroup.map Sum.inr) = S.aHom := by
    ext a; rfl
  exact DFunLike.congr_fun this x

section Conj

variable {S} {rels' : Set (FreeGroup S.Gen)}

/-- the generator `θ_0^{±1}` of a signed rule -/
def tSigned (θ : R × Bool) : FreeGroup S.Gen :=
  if θ.2 then S.tGen θ.1 0 else (S.tGen θ.1 0)⁻¹

/-- `θ_i` commutes with the tape words over `Y_i(θ)`. -/
theorem commute_of_mem (hrels : S.rels ⊆ rels') (r : R) (i : Fin (S.N + 1)) {u : FreeGroup Y}
    (hu : u ∈ wordsOver ((S.rule r).dom ∩ S.Ys i)) :
    Commute (PresentedGroup.mk rels' (S.aHom u)) (PresentedGroup.mk rels' (S.tGen r i)) := by
  let f : FreeGroup Y →* PresentedGroup rels' := (PresentedGroup.mk rels').comp S.aHom
  have : wordsOver ((S.rule r).dom ∩ S.Ys i) ≤
      (Subgroup.centralizer {PresentedGroup.mk rels' (S.tGen r i)}).comap f := by
    rw [wordsOver, Subgroup.closure_le]
    rintro _ ⟨a, ha, rfl⟩
    simp only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff, f,
      MonoidHom.coe_comp, Function.comp_apply]
    have hrel : S.thetaARel r i a ∈ rels' := hrels (Or.inr ⟨r, i, a, ha, rfl⟩)
    have := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := rels')
      (x := S.tGen r i * S.aHom (FreeGroup.of a)) (y := S.aHom (FreeGroup.of a) * S.tGen r i)
      hrel
    simp only [_root_.map_mul] at this
    exact this.symm
  have hmem := this hu
  simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff, f,
    MonoidHom.coe_comp, Function.comp_apply] at hmem
  exact hmem

/-- The image in `M(S)` (or in a quotient) of a configuration, as a product over `List.range`. -/
theorem mk_config (q : Fin (S.N + 1) → Q) (v : Fin S.N → FreeGroup Y) :
    PresentedGroup.mk rels' (S.wHom (S.config q v).toFreeGroup) =
      PresentedGroup.mk rels' (S.qGen (q ((0 : ℕ) : Fin (S.N + 1)))) *
        ((List.range S.N).map fun j =>
        (if hj : j < S.N then PresentedGroup.mk rels' (S.aHom (v ⟨j, hj⟩)) else 1) *
          PresentedGroup.mk rels' (S.qGen (q ((j + 1 : ℕ) : Fin (S.N + 1))))).prod := by
  simp only [Word.toFreeGroup, Hardware.config, _root_.map_mul, _root_.map_list_prod,
    List.map_ofFn]
  congr 1
  congr 1
  apply ofFn_eq_map_range
  intro j
  have hj : ((j.val + 1 : ℕ) : Fin (S.N + 1)) = j.succ := by ext; simp
  simp only [Function.comp_apply, _root_.map_mul, j.isLt, ↓reduceDIte, hj, wHom_map_inr]
  rfl

/-- If `θ` is a positive rule locking the `Q_N Q_0`-sector and `W` a θ-admissible configuration,
then `W · θ = θ₀⁻¹ W θ₀` in `M(S)` (and in every quotient of `M(S)`). -/
theorem conj_apply_config (hrels : S.rels ⊆ rels') (r : R) (w : Fin S.N → FreeGroup Y)
    (hw : ∀ j, w j ∈ wordsOver ((S.rule r).dom ∩ S.Ys j.succ)) (h0 : (S.rule r).Locks 0) :
    PresentedGroup.mk rels' (S.wHom ((S.rule r).apply (S.config (S.rule r).src w)).toFreeGroup) =
      (PresentedGroup.mk rels' (S.tGen r 0))⁻¹ *
        PresentedGroup.mk rels' (S.wHom (S.config (S.rule r).src w).toFreeGroup) *
        PresentedGroup.mk rels' (S.tGen r 0) := by
  have hcast_succ : ∀ k : ℕ, ((k + 1 : ℕ) : Fin (S.N + 1)) = (k : Fin (S.N + 1)) + 1 := fun k => by
    simp
  have hcast_fin : ∀ (j : ℕ) (hj : j < S.N), ((j + 1 : ℕ) : Fin (S.N + 1)) = Fin.succ ⟨j, hj⟩ :=
    fun j hj => Fin.ext (by rw [Fin.val_natCast]; exact Nat.mod_eq_of_lt (by omega))
  have hcast_last : ((S.N + 1 : ℕ) : Fin (S.N + 1)) = 0 := by simp
  have hcast_zero : ((0 : ℕ) : Fin (S.N + 1)) = 0 := by simp
  let tf : ℕ → PresentedGroup rels' := fun k =>
    PresentedGroup.mk rels' (S.tGen r (k : Fin (S.N + 1)))
  let xf : ℕ → PresentedGroup rels' := fun k =>
    PresentedGroup.mk rels' (S.qGen ((S.rule r).src (k : Fin (S.N + 1))))
  let xf' : ℕ → PresentedGroup rels' := fun k =>
    PresentedGroup.mk rels' (S.qGen ((S.rule r).tgt (k : Fin (S.N + 1))))
  let af : ℕ → PresentedGroup rels' := fun k =>
    PresentedGroup.mk rels' (S.aHom ((S.rule r).α (k : Fin (S.N + 1))))
  let bf : ℕ → PresentedGroup rels' := fun k =>
    PresentedGroup.mk rels' (S.aHom ((S.rule r).ω (k : Fin (S.N + 1))))
  let yf : ℕ → PresentedGroup rels' := fun k =>
    if hk : k < S.N then PresentedGroup.mk rels' (S.aHom (w ⟨k, hk⟩)) else 1
  let yf' : ℕ → PresentedGroup rels' := fun k =>
    if hk : k < S.N then
      PresentedGroup.mk rels'
        (S.aHom ((S.rule r).α (Fin.succ ⟨k, hk⟩) * w ⟨k, hk⟩ * (S.rule r).ω (Fin.succ ⟨k, hk⟩)))
    else 1
  have key := conj_telescope xf xf' yf af bf tf S.N
    (fun i _ => by
      have hrel : S.thetaQRel r (i : Fin (S.N + 1)) ∈ rels' :=
        hrels (Or.inl ⟨(r, (i : Fin (S.N + 1))), rfl⟩)
      have := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := rels') hrel
      simp only [_root_.map_mul] at this
      simp only [tf, xf, xf', af, bf, hcast_succ]
      rw [mul_assoc, this]; group)
    (fun j hj => by
      simp only [tf, yf, hj, ↓reduceDIte]
      have hc := commute_of_mem hrels r ((j + 1 : ℕ) : Fin (S.N + 1)) (u := w ⟨j, hj⟩)
        (by rw [hcast_fin j hj]; exact hw _)
      rw [mul_assoc, hc.eq]; group)
  have hprod : ((List.range S.N).map fun j => af (j + 1) * yf j * bf (j + 1) * xf' (j + 1)) =
      (List.range S.N).map fun j => yf' j * xf' (j + 1) := by
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    simp only [af, yf, bf, yf', hj, ↓reduceDIte, hcast_fin j hj, _root_.map_mul]
  have htN : tf (S.N + 1) = tf 0 := by simp only [tf, hcast_last, hcast_zero]
  have hb0 : bf 0 = 1 := by simp only [bf, hcast_zero, h0.ω_eq_one, _root_.map_one]
  have haN : af (S.N + 1) = 1 := by simp only [af, hcast_last, h0.α_eq_one, _root_.map_one]
  rw [htN, hb0, haN, hprod, one_mul, mul_one] at key
  rw [Rule.apply_config, mk_config, mk_config]
  simp only [tf, hcast_zero] at key
  exact key.symm

variable [DecidableEq Y]

/-- `W · θ = θ₀⁻¹ W θ₀` in `M(S)` for a configuration `W` admitted by a positive rule `θ` that
locks the `Q_N Q_0`-sector. -/
theorem conj_apply_pos (hrels : S.rels ⊆ rels') (r : R) {W : Word Q Y} (hW : S.IsConfig W)
    (hθ : (S.rule r).Admits W) (h0 : (S.rule r).Locks 0) :
    PresentedGroup.mk rels' (S.wHom ((S.rule r).apply W).toFreeGroup) =
      (PresentedGroup.mk rels' (S.tGen r 0))⁻¹ * PresentedGroup.mk rels' (S.wHom W.toFreeGroup) *
        PresentedGroup.mk rels' (S.tGen r 0) := by
  obtain ⟨q, w, rfl⟩ := hW.exists_eq_config
  have hc := (S.isConfig_config_iff q w).1 hW
  have hq : q = (S.rule r).src := funext fun i => by
    have := hθ.2.1 i
    simp only [Hardware.config, hc.1 i] at this
    exact this
  subst hq
  exact conj_apply_config hrels r w (fun j => mem_wordsOver_inter.2 ⟨hθ.2.2 j, hc.2 j⟩) h0

/-- `W · θ = t⁻¹ W t` in `M(S)`, with `t = θ₀^{±1}`, for a configuration `W` admitted by a
(positive or negative) rule `θ` that locks the `Q_N Q_0`-sector. -/
theorem conj_apply (hrels : S.rels ⊆ rels') (θ : R × Bool) {W : Word Q Y} (hW : S.IsConfig W)
    (hθ : (S.rl θ).Admits W) (h0 : (S.rule θ.1).Locks 0) :
    PresentedGroup.mk rels' (S.wHom ((S.rl θ).apply W).toFreeGroup) =
      (PresentedGroup.mk rels' (tSigned θ))⁻¹ * PresentedGroup.mk rels' (S.wHom W.toFreeGroup) *
        PresentedGroup.mk rels' (tSigned θ) := by
  obtain ⟨r, _ | _⟩ := θ
  · -- a negative rule: `V = W · θ⁻¹` satisfies `V · θ = W`
    simp only [rl_false] at hθ ⊢
    simp only [tSigned, Bool.false_eq_true, ↓reduceIte, _root_.map_inv, inv_inv]
    have hV : (S.rule r).Admits ((S.rule r)⁻¹.apply W) := by
      simpa using hθ.apply
    have hVW : (S.rule r).apply ((S.rule r)⁻¹.apply W) = W := by
      simpa using hθ.inv_apply_apply
    have hVc : S.IsConfig ((S.rule r)⁻¹.apply W) :=
      ⟨hθ.admissible_apply, (Rule.base_apply _ _).trans hW.2⟩
    have := conj_apply_pos hrels r hVc hV h0
    rw [hVW] at this
    rw [this]; group
  · simp only [rl_true] at hθ ⊢
    simp only [tSigned, ↓reduceIte]
    exact conj_apply_pos hrels r hW hθ h0

/-- Along a computation of configurations, `W' = g⁻¹ W g` in `M(S)`, where `g` is the copy of the
history in the letters `θ₀` (if every rule locks the `Q_N Q_0`-sector). This is the algebraic
content of the trapezium of the computation (2509.17841, Lemma 7.3, and the proof of
Lemma 8.2). -/
theorem Comp.conj (hrels : S.rels ⊆ rels') (h0 : ∀ r, (S.rule r).Locks 0) {W W' : Word Q Y}
    {h : List (R × Bool)} (c : S.Comp W h W') (hW : S.IsConfig W) :
    PresentedGroup.mk rels' (S.wHom W'.toFreeGroup) =
      (PresentedGroup.mk rels' (h.map tSigned).prod)⁻¹ *
        PresentedGroup.mk rels' (S.wHom W.toFreeGroup) *
        PresentedGroup.mk rels' (h.map tSigned).prod := by
  induction c with
  | nil _ => simp
  | @cons θ W W' h hθ hc ih =>
    have hc1 : S.IsConfig ((S.rl θ).apply W) :=
      ⟨hθ.admissible_apply, (Rule.base_apply _ _).trans hW.2⟩
    rw [ih hc1, conj_apply hrels θ hW hθ (h0 θ.1)]
    simp only [List.map_cons, List.prod_cons, _root_.map_mul]
    group

end Conj

end SMachine

namespace RecSMachine

variable (S : RecSMachine Q Y R)

/-- The hub relator `W_ac`: the accept configuration as a word in the generators. -/
def hub : FreeGroup S.Gen := S.wHom S.accConfig.toFreeGroup

/-- The group `G(S) = M(S)/⟨⟨W_ac⟩⟩` (2509.17841, Section 7.1). -/
abbrev GGroup := PresentedGroup (S.rels ∪ {S.hub})

/-- The group `G_Ω(S) = G(S)/⟨⟨Ω⟩⟩` (2509.17841, Section 7.1). -/
abbrev GGroupΩ (Ω : Set (FreeGroup Y)) := PresentedGroup (S.rels ∪ S.aHom '' Ω ∪ {S.hub})

variable {S} [DecidableEq Y]

/-- **Lemma 8.2 of 2509.17841** (Lemma 7.2 of 2010.05381), for any quotient of `G(S)`: if the
`Q_N Q_0`-sector has empty tape alphabet (the paper's `Y_{s+1} = ∅`), then every accepted
configuration `W` is trivial. -/
theorem mk_eq_one_of_accepts {rels' : Set (FreeGroup S.Gen)} (hrels : S.rels ⊆ rels')
    (hhub : S.hub ∈ rels') (hY : S.Ys 0 = ∅) {W : Word Q Y} (hW : S.IsConfig W)
    (hacc : S.Accepts W) : PresentedGroup.mk rels' (S.wHom W.toFreeGroup) = 1 := by
  obtain ⟨h, c⟩ := hacc
  have h0 : ∀ r, (S.rule r).Locks 0 := fun r => by simp [Rule.Locks, hY]
  have := SMachine.Comp.conj hrels h0 c hW
  rw [show S.wHom S.accConfig.toFreeGroup = S.hub from rfl, PresentedGroup.one_of_mem hhub] at this
  have := congrArg (fun x => PresentedGroup.mk rels' (h.map SMachine.tSigned).prod * x *
    (PresentedGroup.mk rels' (h.map SMachine.tSigned).prod)⁻¹) this
  simp only [mul_one, mul_inv_cancel] at this
  rw [this]; group

/-- Lemma 8.2 of 2509.17841 in `G(S)`. -/
theorem lemma_8_2 (hY : S.Ys 0 = ∅) {W : Word Q Y} (hW : S.IsConfig W) (hacc : S.Accepts W) :
    PresentedGroup.mk (S.rels ∪ {S.hub}) (S.wHom W.toFreeGroup) = 1 :=
  mk_eq_one_of_accepts Set.subset_union_left (Or.inr rfl) hY hW hacc

/-- Lemma 8.2 of 2509.17841 in `G_Ω(S)`. -/
theorem lemma_8_2_Ω (Ω : Set (FreeGroup Y)) (hY : S.Ys 0 = ∅) {W : Word Q Y}
    (hW : S.IsConfig W) (hacc : S.Accepts W) :
    PresentedGroup.mk (S.rels ∪ S.aHom '' Ω ∪ {S.hub}) (S.wHom W.toFreeGroup) = 1 :=
  mk_eq_one_of_accepts (Set.subset_union_left.trans Set.subset_union_left) (Or.inr rfl) hY hW hacc

end RecSMachine

end SMachineEmulation
