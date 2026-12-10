/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.SMachine
import SMachineEmulation.SMachine.Defs
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recognizing S-machines and their complexity (CW23, Definitions 9.1 and 9.2)

For the S-machines of CW23, Definition 3.1 (`SMachineEmulation.CW.SMachine`):

* growth functions and the preorders `≼` (`GrowthLE`) and `≼₁` (`GrowthLE₁`) of Definition 9.1,
  with the paper's characterization `f ≼₁ g ↔ max(f, n) ≼ max(g, n)` (`growthLE₁_iff_max`);
* recognizing S-machines, input and accept words, the language `L_S`, the time, space and area of a
  word and the complexity functions `TM_S`, `SP_S`, `AR_S`, and the bounds `TMSP_S ≤ (f, g)`,
  `TMSP_S ≼ (f, g)`, `TMSP_S ≼₁ (f, g)` of Definition 9.2.

`GrowthLE` and `GrowthLE₁` are those of `SMachineEmulation/SMachine/Defs.lean`; the time and space
functions there are for the S-machines of arXiv:2509.17841 and are not used here.
-/

namespace SMachineEmulation

open FreeGroup

/-! ### Growth functions (CW23, Definition 9.1) -/

namespace CW

/-- A *growth function* (CW23, Definition 9.1): a nondecreasing function `ℕ → [0, ∞)`. -/
def IsGrowth (f : ℕ → ℝ) : Prop := Monotone f ∧ ∀ n, 0 ≤ f n

/-- `f ∼ g` (CW23, Definition 9.1). -/
def GrowthEquiv (f g : ℕ → ℝ) : Prop := GrowthLE f g ∧ GrowthLE g f

/-- `f ∼₁ g` (CW23, Definition 9.1). -/
def GrowthEquiv₁ (f g : ℕ → ℝ) : Prop := GrowthLE₁ f g ∧ GrowthLE₁ g f

end CW

open CW

theorem GrowthLE₁.refl (f : ℕ → ℝ) (hf : IsGrowth f) : GrowthLE₁ f f :=
  ⟨1, fun n => by
    have := hf.1 (show n ≤ 1 * n by omega)
    push_cast; nlinarith [hf.2 (1 * n)]⟩

theorem GrowthLE₁.trans {f g h : ℕ → ℝ} (hh : IsGrowth h)
    (h₁ : GrowthLE₁ f g) (h₂ : GrowthLE₁ g h) : GrowthLE₁ f h := by
  obtain ⟨C, hC⟩ := h₁
  obtain ⟨D, hD⟩ := h₂
  refine ⟨C * C * D + C * D + C + 1, fun n => ?_⟩
  have h1 := hC n
  have h2 := hD (C * n)
  have hK : C * D ≤ C * C * D + C * D + C + 1 := by linarith [Nat.zero_le (C * C * D)]
  have hmono : h (D * (C * n)) ≤ h ((C * C * D + C * D + C + 1) * n) :=
    hh.1 (calc D * (C * n) = (C * D) * n := by ring
      _ ≤ _ := Nat.mul_le_mul_right n hK)
  have hpos := hh.2 (D * (C * n))
  have hpos' := hh.2 ((C * C * D + C * D + C + 1) * n)
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast at h1 h2 hmono hpos' ⊢
  have h3 : (C : ℝ) * g (C * n) ≤ C * (D * h (D * (C * n)) + D * (C * n) + D) :=
    mul_le_mul_of_nonneg_left h2 hC0
  have h4 : (C : ℝ) * D * h (D * (C * n)) ≤
      (C * C * D + C * D + C + 1) * h ((C * C * D + C * D + C + 1) * n) := by
    have := mul_le_mul_of_nonneg_left hmono (mul_nonneg hC0 hD0)
    nlinarith [mul_nonneg (mul_nonneg hC0 hC0) hD0]
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC0 hC0) hD0) hn0, mul_nonneg hC0 hn0]

/-- `f ≼₁ g` iff `max(f, n) ≼ max(g, n)`, for a growth function `g` (CW23, Definition 9.1). -/
theorem growthLE₁_iff_max {f g : ℕ → ℝ} (hg : IsGrowth g) :
    GrowthLE₁ f g ↔ GrowthLE (fun n => max (f n) n) (fun n => max (g n) n) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨2 * C + 1, fun n => ?_⟩
    have h1 := hC n
    have hmono : g (C * n) ≤ g ((2 * C + 1) * n) := hg.1 (by nlinarith [Nat.zero_le n])
    have hpos := hg.2 (C * n)
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast at h1 hmono ⊢
    have hM : g ((2 * C + 1) * n) ≤ max (g ((2 * C + 1) * n)) ((2 * C + 1) * n) := le_max_left _ _
    have hM' : ((2 * C + 1) * n : ℝ) ≤ max (g ((2 * C + 1) * n)) ((2 * C + 1) * n) :=
      le_max_right _ _
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith
  · rintro ⟨C, hC⟩
    refine ⟨C * C + C, fun n => ?_⟩
    have h1 := hC n
    have hmono : g (C * n) ≤ g ((C * C + C) * n) := hg.1 (by nlinarith [Nat.zero_le n])
    have hpos := hg.2 (C * n)
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast at h1 hmono ⊢
    have hf : f n ≤ max (f n) n := le_max_left _ _
    have hmax : max (g (C * n)) (C * n) ≤ g (C * n) + C * n :=
      max_le (by nlinarith) (by nlinarith)
    have := mul_le_mul_of_nonneg_left hmax hC0
    have h5 : (C : ℝ) * g (C * n) ≤ (C * C + C) * g ((C * C + C) * n) := by
      nlinarith [hg.2 ((C * C + C) * n)]
    nlinarith

namespace CW

universe u v

variable {α : Type u}

/-! ### Recognizing S-machines (CW23, Definition 9.2) -/

/-- A *recognizing S-machine* (CW23, Definition 9.2): an S-machine with an input tape `i*`, starting
states `q^s_j` and finishing states `q^f_j`, which differ in some part. (The relation symbol between
`q^s_j` and `q^f_j` in the condition on some part `j` is lost in the available text; it is read as
`≠`, see `notes/CW23.md`.) -/
structure RecSMachine (α : Type u) where
  /-- the hardware -/
  hw : Hardware.{u, v} α
  /-- the S-machine -/
  toSMachine : SMachine hw
  /-- the input tape `i*` -/
  inTape : Fin hw.N
  /-- the starting states `q^s` -/
  start : ∀ j, hw.Q j
  /-- the finishing states `q^f` -/
  finish : ∀ j, hw.Q j
  start_ne_finish : ∃ j, start j ≠ finish j

namespace RecSMachine

variable (S : RecSMachine.{u, v} α)

/-- `w` and `W = I(w)`: `W` is the *input word* `q^s_1 w_1 ⋯ w_N q^s_{N+1}` with `w_{i*} = w` and all
other tapes empty (CW23, Definition 9.2). It exists iff `w ∈ F(Y_{i*})`. -/
def IsInputWord (w : FreeGroup α) (W : AWord S.hw) : Prop :=
  W.q = S.start ∧ ∀ i, W.w i = if i = S.inTape then w else 1

/-- the *accept word* `W_ac = q^f_1 ⋯ q^f_{N+1}`, all tapes empty (CW23, Definition 9.2) -/
def accWord : AWord S.hw where
  q := S.finish
  w := fun _ => 1
  mem := fun _ => one_mem _

/-- `ε` is an *accepting computation* of `w`: a computation between `I(w)` and `W_ac`. -/
def IsAccepting (w : FreeGroup α) {n : ℕ} (ε : S.toSMachine.Computation n) : Prop :=
  S.IsInputWord w ε.first ∧ ε.last = S.accWord

/-- The *language* `L_S ⊆ F(Y_{i*})` recognized by `S` (CW23, Definition 9.2): the words with an
accepting computation. -/
def language : Set (FreeGroup α) :=
  {w | ∃ n, ∃ ε : S.toSMachine.Computation n, S.IsAccepting w ε}

theorem mem_wordsOver_of_mem_language {w : FreeGroup α} (hw : w ∈ S.language) :
    w ∈ wordsOver (S.hw.Y S.inTape) := by
  obtain ⟨n, ε, h, -⟩ := hw
  have := (ε.first).mem S.inTape
  simpa [h.2] using this

/-- `tm_S(w)`: the minimal time of an accepting computation of `w` (CW23, Definition 9.2). -/
noncomputable def tm (w : FreeGroup α) : ℕ :=
  sInf {t | ∃ ε : S.toSMachine.Computation t, S.IsAccepting w ε}

variable [DecidableEq α]

/-- `sp_S(w)`: the minimal space of an accepting computation of `w` (CW23, Definition 9.2). -/
noncomputable def sp (w : FreeGroup α) : ℕ :=
  sInf {m | ∃ n, ∃ ε : S.toSMachine.Computation n, S.IsAccepting w ε ∧ ε.sp = m}

/-- `ar_S(w)`: the minimal area of an accepting computation of `w` (CW23, Definition 9.2). -/
noncomputable def ar (w : FreeGroup α) : ℕ :=
  sInf {m | ∃ n, ∃ ε : S.toSMachine.Computation n, S.IsAccepting w ε ∧ ε.ar = m}

/-- The *time complexity* `TM_S(n) = max {tm_S(w) | w ∈ L_S, |w| ≤ n}`, the maximum of the empty set
being `0` (CW23, Definition 9.2). The set is finite (`finite_language_norm_le`). -/
noncomputable def TM (n : ℕ) : ℕ := sSup (S.tm '' {w | w ∈ S.language ∧ w.norm ≤ n})

/-- The *space complexity* `SP_S(n) = max {sp_S(w) | w ∈ L_S, |w| ≤ n}` (CW23, Definition 9.2). -/
noncomputable def SP (n : ℕ) : ℕ := sSup (S.sp '' {w | w ∈ S.language ∧ w.norm ≤ n})

/-- The *area complexity* `AR_S(n) = max {ar_S(w) | w ∈ L_S, |w| ≤ n}` (CW23, Definition 9.2). -/
noncomputable def AR (n : ℕ) : ℕ := sSup (S.ar '' {w | w ∈ S.language ∧ w.norm ≤ n})

/-- `TMSP_S ≤ (f, g)` (CW23, Definition 9.2): every `w ∈ L_S` with `|w| ≤ n` has an accepting
computation of time at most `f(n)` and space at most `g(n)`. -/
def TMSPle (f g : ℕ → ℝ) : Prop :=
  ∀ n w, w ∈ S.language → w.norm ≤ n →
    ∃ t, ∃ ε : S.toSMachine.Computation t, S.IsAccepting w ε ∧ (t : ℝ) ≤ f n ∧ (ε.sp : ℝ) ≤ g n

/-- `TMSP_S ≼ (f', g')` (CW23, Definition 9.2): `TMSP_S ≤ (f, g)` for growth functions with
`(f, g) ∼ (f', g')`. -/
def TMSPasymp (f' g' : ℕ → ℝ) : Prop :=
  ∃ f g, IsGrowth f ∧ IsGrowth g ∧ S.TMSPle f g ∧ GrowthEquiv f f' ∧ GrowthEquiv g g'

/-- `TMSP_S ≼₁ (f', g')` (CW23, Definition 9.2): `TMSP_S ≤ (f, g)` for growth functions with
`(f, g) ∼₁ (f', g')`. -/
def TMSPasymp₁ (f' g' : ℕ → ℝ) : Prop :=
  ∃ f g, IsGrowth f ∧ IsGrowth g ∧ S.TMSPle f g ∧ GrowthEquiv₁ f f' ∧ GrowthEquiv₁ g g'

/-- There are finitely many words of length at most `n` in `L_S`, since `L_S ⊆ F(Y_{i*})` and
`Y_{i*}` is finite. -/
theorem finite_language_norm_le (n : ℕ) : {w | w ∈ S.language ∧ w.norm ≤ n}.Finite := by
  have hY := S.hw.finite_Y S.inTape
  have : Finite ((S.hw.Y S.inTape) × Bool) := by
    have := hY.to_subtype; infer_instance
  have hL := List.finite_length_le ((S.hw.Y S.inTape) × Bool) n
  refine ((hL.image fun L => FreeGroup.mk (L.map fun p => (p.1.1, p.2)))).subset ?_
  rintro w ⟨hw, hn⟩
  have hmem := mem_wordsOver_iff.1 (S.mem_wordsOver_of_mem_language hw)
  refine ⟨w.toWord.attach.map fun p => (⟨p.1.1, hmem p.1 p.2⟩, p.1.2), ?_, ?_⟩
  · show (List.map _ w.toWord.attach).length ≤ n
    simpa [FreeGroup.norm] using hn
  · simp only [List.map_map]
    conv_rhs => rw [← FreeGroup.mk_toWord (x := w)]
    congr 1
    conv_rhs => rw [← List.attach_map_subtype_val w.toWord]
    rfl

theorem tm_le_TM {w : FreeGroup α} (hw : w ∈ S.language) {n : ℕ} (hn : w.norm ≤ n) :
    S.tm w ≤ S.TM n :=
  le_csSup ((S.finite_language_norm_le n).image _).bddAbove ⟨w, ⟨hw, hn⟩, rfl⟩

omit [DecidableEq α] in
/-- An accepted word has an accepting computation of time `tm_S(w)`. -/
theorem exists_isAccepting_tm {w : FreeGroup α} (hw : w ∈ S.language) :
    ∃ ε : S.toSMachine.Computation (S.tm w), S.IsAccepting w ε := by
  obtain ⟨n, ε, h⟩ := hw
  exact Nat.sInf_mem (s := {t | ∃ ε : S.toSMachine.Computation t, S.IsAccepting w ε}) ⟨n, ε, h⟩

/-- If `TMSP_S ≤ (f, g)`, then `ar_S(w) ≤ (f(n) + 1) g(n)` for `w ∈ L_S` with `|w| ≤ n`: the area
bound used in CW23, Section 2 (proof of Theorem 2.1). -/
theorem ar_le_of_TMSPle {f g : ℕ → ℝ} (h : S.TMSPle f g) {n : ℕ} {w : FreeGroup α}
    (hw : w ∈ S.language) (hn : w.norm ≤ n) : (S.ar w : ℝ) ≤ (f n + 1) * g n := by
  obtain ⟨t, ε, hε, ht, hsp⟩ := h n w hw hn
  have har : S.ar w ≤ ε.ar := Nat.sInf_le ⟨t, ε, hε, rfl⟩
  have h1 : (ε.ar : ℝ) ≤ ((t : ℝ) + 1) * ε.sp := by exact_mod_cast ε.ar_le
  have hsp0 : (0 : ℝ) ≤ ε.sp := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  calc (S.ar w : ℝ) ≤ ε.ar := by exact_mod_cast har
    _ ≤ ((t : ℝ) + 1) * ε.sp := h1
    _ ≤ (f n + 1) * g n := by
      apply mul_le_mul (by linarith) hsp (by positivity) (by linarith)

/-- `TMSP_S ≼₁ (f', g')` means that `TMSP_S ≤ (f, g)` for growth functions with `f ≼₁ f'` and
`g ≼₁ g'`: the requirement `(f, g) ∼₁ (f', g')` in Definition 9.2 can be weakened to
`(f, g) ≼₁ (f', g')`, for growth functions `f'`, `g'`. -/
theorem tmspAsymp₁_iff {f' g' : ℕ → ℝ} (hf' : IsGrowth f') (hg' : IsGrowth g') :
    S.TMSPasymp₁ f' g' ↔
      ∃ f g, IsGrowth f ∧ IsGrowth g ∧ S.TMSPle f g ∧ GrowthLE₁ f f' ∧ GrowthLE₁ g g' := by
  constructor
  · rintro ⟨f, g, hf, hg, h, hff, hgg⟩
    exact ⟨f, g, hf, hg, h, hff.1, hgg.1⟩
  · rintro ⟨f, g, hf, hg, h, hff, hgg⟩
    refine ⟨fun n => max (f n) (f' n), fun n => max (g n) (g' n), ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun a b hab => max_le_max (hf.1 hab) (hf'.1 hab), fun n => le_max_of_le_left (hf.2 n)⟩
    · exact ⟨fun a b hab => max_le_max (hg.1 hab) (hg'.1 hab), fun n => le_max_of_le_left (hg.2 n)⟩
    · intro n w hw hn
      obtain ⟨t, ε, hε, ht, hsp⟩ := h n w hw hn
      exact ⟨t, ε, hε, le_max_of_le_left ht, le_max_of_le_left hsp⟩
    · exact maxLE hf' hff
    · exact maxLE hg' hgg
where
  /-- `max(f, f') ∼₁ f'` when `f ≼₁ f'` -/
  maxLE {f f' : ℕ → ℝ} (hf' : IsGrowth f') (hff : GrowthLE₁ f f') :
      GrowthEquiv₁ (fun n => max (f n) (f' n)) f' := by
    obtain ⟨C, hC⟩ := hff
    refine ⟨⟨C + 1, fun n => ?_⟩, ⟨1, fun n => ?_⟩⟩
    · have h1 := hC n
      have hm1 : f' (C * n) ≤ f' ((C + 1) * n) := hf'.1 (by nlinarith [Nat.zero_le n])
      have hm2 : f' n ≤ f' ((C + 1) * n) := hf'.1 (by nlinarith [Nat.zero_le n])
      have hp := hf'.2 (C * n)
      have hp' := hf'.2 ((C + 1) * n)
      have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast at h1 hm1 hm2 ⊢
      refine max_le ?_ ?_
      · nlinarith
      · nlinarith
    · have hm : f' n ≤ f' (1 * n) := hf'.1 (by omega)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      have : f' n ≤ max (f (1 * n)) (f' (1 * n)) := le_trans hm (le_max_right _ _)
      nlinarith

end RecSMachine

end CW

end SMachineEmulation
