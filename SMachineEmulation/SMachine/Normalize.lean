/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.Time
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Group

/-!
# Lemma 2.1: normalizing the rules

Lemma 2.1 of 2509.17841 (Lemma 2.1 of reference [15] there; Lemma 3.1 of 2010.05381): *every
recognizing S-machine `S` is equivalent to a recognizing S-machine such that
`|α_{θ,i}|_a, |ω_{θ,i}|_a ≤ 1` for every rule `θ`.* Two recognizing machines are *equivalent* if
they have the same language and Θ-equivalent time functions (2509.17841, Section 2.1). The paper
also notes that [15] gives the stronger form `‖a‖ + ‖b‖ ≤ 1` for every part `q_i → b q_i' a` of
every rule, which is condition (3) of Lemma 3.1 of 2010.05381; condition (1) there (one-letter
bases) holds for every rule as defined in 2509.17841.

The construction: each rule `θ` is split into `K` rules `θ^{(0)}, …, θ^{(K-1)}` passing through new
state letters `(θ, m, i)` (`0 < m < K`, one in each part `i`); the step `θ^{(m)}` multiplies the
tape words by the `m`-th piece of `α_{i,θ}` and `ω_{i,θ}`. The pieces are given by a `Schedule`:
partial products `pa θ i m`, `pw θ i m` going from `1` (at `m = 0`) to `α_{i,θ}`, `ω_{i,θ}` (at
`m = K`). The tape alphabet, the parts, the domains (hence the locked sectors), the input sectors
and the cyclic structure are unchanged; the start and end letters are the old ones.

Proved here, for every schedule (`Schedule.recMachine`):
* a computation of `S` with history `g` gives a computation of the new machine with history of
  length `K ‖g‖` between the same words (`Schedule.comp_lift`);
* conversely every reduced computation of the new machine between words with old state letters
  comes from a computation of `S` of `1/K` its length (`Schedule.exists_comp_of_comp`);
* hence the language is the same and `TM'(n) = K · TM_S(n)` (`Schedule.language_eq`,
  `Schedule.TM_eq`).

For the schedule `canonical` (first all letters of the `α`'s, one per step and sector, then all
letters of the `ω`'s), every rule of the new machine has `‖α_i‖, ‖ω_i‖ ≤ 1` and
`‖ω_i‖ + ‖α_{i+1}‖ ≤ 1` (`RecSMachine.lemma_2_1`).

The paper claims nothing about the groups here: Section 7.1 of 2509.17841 defines `M(S)`, `G(S)`
for a machine already in this form (letters `v_i`, `u_{i+1}` of length at most one), so the groups
studied later are those of the normalized machine, not of `S`.
-/

namespace SMachineEmulation

open FreeGroup

universe u v w x

variable {Q : Type u} {Y : Type v} {R : Type w}

/-! ### Adding state letters -/

namespace Hardware

/-- The hardware `H` with extra state letters `E`, the letter `e` lying in part `pe e`; the tape
alphabet and the sectors are those of `H`. -/
abbrev addStates (H : Hardware Q Y) {E : Type x} [Finite E] (pe : E → Fin (H.N + 1)) :
    Hardware (Q ⊕ E) Y where
  N := H.N
  part := Sum.elim H.part pe
  sec := H.sec
  cyclic := H.cyclic
  finite_Q := by have := H.finite_Q; infer_instance
  finite_Y := H.finite_Y
  sec_ne_zero := H.sec_ne_zero

end Hardware

namespace Word

/-- renaming the state letters of a word -/
def mapStates {Q' : Type*} (f : Q → Q') (W : Word Q Y) : Word Q' Y :=
  ⟨W.s, fun j => (f (W.l j).1, (W.l j).2), W.w⟩

@[simp] theorem mapStates_s {Q' : Type*} (f : Q → Q') (W : Word Q Y) : (W.mapStates f).s = W.s :=
  rfl

theorem mapStates_injective {Q' : Type*} {f : Q → Q'} (hf : Function.Injective f) :
    Function.Injective (mapStates (Y := Y) f) := by
  intro W W' h
  obtain ⟨s, l, w⟩ := W
  obtain ⟨s', l', w'⟩ := W'
  simp only [mapStates, Word.mk.injEq] at h
  obtain ⟨rfl, hl, hw⟩ := h
  simp only [heq_eq_eq] at hl hw
  subst hw
  congr
  funext j
  have := congrFun hl j
  simp only [Prod.mk.injEq] at this
  exact Prod.ext (hf this.1) this.2

end Word

namespace Hardware

variable (H : Hardware Q Y) {E : Type x} [Finite E] (pe : E → Fin (H.N + 1))

theorem IsSector.addStates {f : Q → Q ⊕ E} (hf : ∀ q, (H.addStates pe).part (f q) = H.part q)
    {l l' : Q × Bool} {w : FreeGroup Y} (h : H.IsSector l w l') :
    (H.addStates pe).IsSector (f l.1, l.2) w (f l'.1, l'.2) := by
  cases h with
  | pos hp hr hw => exact .pos (by rw [hf, hf]; exact hp) (by rw [hf]; exact hr) (by rw [hf]; exact hw)
  | neg hp hr hw => exact .neg (by rw [hf, hf]; exact hp) (by rw [hf]; exact hr) (by rw [hf]; exact hw)
  | right hw1 hr hw => exact .right hw1 (by rw [hf]; exact hr) (by rw [hf]; exact hw)
  | left hw1 hl hw => exact .left hw1 (by rw [hf]; exact hl) (by rw [hf]; exact hw)

theorem IsSector.of_addStates {l l' : Q × Bool} {w : FreeGroup Y}
    (h : (H.addStates pe).IsSector (Sum.inl l.1, l.2) w (Sum.inl l'.1, l'.2)) : H.IsSector l w l' := by
  obtain ⟨q, b⟩ := l
  obtain ⟨q', b'⟩ := l'
  cases h with
  | pos hp hr hw => exact .pos hp hr hw
  | neg hp hr hw => exact .neg hp hr hw
  | right hw1 hr hw => exact .right hw1 hr hw
  | left hw1 hl hw => exact .left hw1 hl hw

theorem admissible_mapStates {f : Q → Q ⊕ E} (hf : ∀ q, (H.addStates pe).part (f q) = H.part q)
    {W : Word Q Y} (hW : H.Admissible W) : (H.addStates pe).Admissible (W.mapStates f) :=
  fun j => IsSector.addStates H pe hf (hW j)

theorem admissible_of_mapStates {W : Word Q Y}
    (hW : (H.addStates pe).Admissible (W.mapStates Sum.inl)) : H.Admissible W :=
  fun j => IsSector.of_addStates H pe (hW j)

end Hardware

/-! ### Schedules and the normalized machine -/

/-- A *schedule* for splitting every rule of `S` into `K` steps: partial products `pa r i m`,
`pw r i m` of `α_{i,r}` and `ω_{i,r}`, from `1` at `m = 0` to `α_{i,r}`, `ω_{i,r}` at `m = K`, all in
`F(Y_i(r))`. The `m`-th step multiplies sector `i` on the left by `pa r i (m+1) (pa r i m)⁻¹` and on
the right by `(pw r i m)⁻¹ pw r i (m+1)`. -/
structure Schedule (S : SMachine Q Y R) (K : ℕ) where
  /-- the part of `α_{i,r}` written after `m` steps -/
  pa : R → Fin (S.N + 1) → ℕ → FreeGroup Y
  /-- the part of `ω_{i,r}` written after `m` steps -/
  pw : R → Fin (S.N + 1) → ℕ → FreeGroup Y
  pa_zero : ∀ r i, pa r i 0 = 1
  pw_zero : ∀ r i, pw r i 0 = 1
  pa_K : ∀ r i, pa r i K = (S.rule r).α i
  pw_K : ∀ r i, pw r i K = (S.rule r).ω i
  pa_mem : ∀ r i m, pa r i m ∈ wordsOver ((S.rule r).dom ∩ S.Ys i)
  pw_mem : ∀ r i m, pw r i m ∈ wordsOver ((S.rule r).dom ∩ S.Ys i)

namespace Schedule

variable {S : SMachine Q Y R} {K : ℕ} (σ : Schedule S K)

/-- The new state letters: `(r, m, i)` is the letter of part `i` after `m` steps of rule `r`. -/
abbrev Mid (S : SMachine Q Y R) (K : ℕ) := R × Fin K × Fin (S.N + 1)

/-- The hardware of the normalized machine: the old one with the letters `Mid S K` added. -/
abbrev hw (S : SMachine Q Y R) (K : ℕ) : Hardware (Q ⊕ Mid S K) Y :=
  haveI : Finite R := S.finite_R
  S.toHardware.addStates fun e : Mid S K => e.2.2

@[simp] theorem hw_part_inl (S : SMachine Q Y R) (K : ℕ) (q : Q) :
    (hw S K).part (Sum.inl q) = S.part q := rfl

@[simp] theorem hw_part_inr (S : SMachine Q Y R) (K : ℕ) (e : Mid S K) :
    (hw S K).part (Sum.inr e) = e.2.2 := rfl

variable (S K) in
/-- The state letter of part `i` after `m` steps of rule `r`: the old letter `src r i` at `m = 0`,
the new letter `(r, m, i)` for `0 < m < K`, and the old letter `tgt r i` for `m ≥ K`. -/
def stateAt (r : R) (i : Fin (S.N + 1)) (m : ℕ) : Q ⊕ Mid S K :=
  if m = 0 then Sum.inl ((S.rule r).src i)
  else if h : m < K then Sum.inr (r, ⟨m, h⟩, i) else Sum.inl ((S.rule r).tgt i)

variable (S K) in
@[simp] theorem part_stateAt (r : R) (i : Fin (S.N + 1)) (m : ℕ) :
    (hw S K).part (stateAt S K r i m) = i := by
  unfold stateAt
  split_ifs <;> simp [(S.rule r).part_src, (S.rule r).part_tgt]

variable (S K) in
@[simp] theorem elim_stateAt (r : R) (i : Fin (S.N + 1)) (m : ℕ) :
    Sum.elim S.part (fun e : Mid S K => e.2.2) (stateAt S K r i m) = i :=
  part_stateAt S K r i m

variable (S K) in
theorem stateAt_zero (r : R) (i : Fin (S.N + 1)) :
    stateAt S K r i 0 = Sum.inl ((S.rule r).src i) := by simp [stateAt]

variable (S K) in
theorem stateAt_of_le (r : R) (i : Fin (S.N + 1)) {m : ℕ} (h0 : 0 < m) (hm : K ≤ m) :
    stateAt S K r i m = Sum.inl ((S.rule r).tgt i) := by
  simp [stateAt, Nat.pos_iff_ne_zero.1 h0, Nat.not_lt.2 hm]

variable (S K) in
theorem stateAt_of_lt (r : R) (i : Fin (S.N + 1)) {m : ℕ} (h0 : 0 < m) (hm : m < K) :
    stateAt S K r i m = Sum.inr (r, ⟨m, hm⟩, i) := by
  simp [stateAt, Nat.pos_iff_ne_zero.1 h0, hm]

/-- The rule of `S` that writes the first `m` pieces of `α_{i,r}`, `ω_{i,r}` and does not change
the state letters (an auxiliary rule of the old hardware). -/
def partRule (r : R) (m : ℕ) : Rule S.toHardware where
  src := (S.rule r).src
  tgt := (S.rule r).src
  part_src := (S.rule r).part_src
  part_tgt := (S.rule r).part_src
  dom := (S.rule r).dom
  α i := σ.pa r i m
  ω i := σ.pw r i m
  α_mem i := σ.pa_mem r i m
  ω_mem i := σ.pw_mem r i m

/-- The `m`-th step `r^{(m)}` of the rule `r`. -/
def stepRule (r : R) (m : Fin K) : Rule (hw S K) where
  src i := stateAt S K r i (m : ℕ)
  tgt i := stateAt S K r i ((m : ℕ) + 1)
  part_src i := part_stateAt S K r i _
  part_tgt i := part_stateAt S K r i _
  dom := (S.rule r).dom
  α i := σ.pa r i ((m : ℕ) + 1) * (σ.pa r i m)⁻¹
  ω i := (σ.pw r i m)⁻¹ * σ.pw r i ((m : ℕ) + 1)
  α_mem i := mul_mem (σ.pa_mem r i _) (inv_mem (σ.pa_mem r i _))
  ω_mem i := mul_mem (inv_mem (σ.pw_mem r i _)) (σ.pw_mem r i _)

/-- The normalized S-machine: positive rules `r^{(m)}`, `r ∈ R`, `m < K`. -/
def machine : SMachine (Q ⊕ Mid S K) Y (R × Fin K) where
  toHardware := hw S K
  finite_R := by have := S.finite_R; infer_instance
  rule p := σ.stepRule p.1 p.2

@[simp] theorem machine_rule (p : R × Fin K) : σ.machine.rule p = σ.stepRule p.1 p.2 := rfl

/-- The step rules lock the same sectors as the rule they come from. -/
theorem stepRule_locks_iff (r : R) (m : Fin K) (i : Fin (S.N + 1)) :
    (σ.stepRule r m).Locks i ↔ (S.rule r).Locks i := Iff.rfl

variable (S K) in
/-- a word of `S` as a word of the normalized machine -/
abbrev lift (W : Word Q Y) : Word (Q ⊕ Mid S K) Y := W.mapStates Sum.inl

/-- The word after `m` steps of `r` applied to `W`. -/
def mid (r : R) (W : Word Q Y) (m : ℕ) : Word (Q ⊕ Mid S K) Y :=
  ((σ.partRule r m).apply W).mapStates fun q => stateAt S K r (S.part q) m

theorem mid_l (r : R) (W : Word Q Y) (m : ℕ) (j : Fin ((σ.mid r W m).s + 1)) :
    (σ.mid r W m).l j = (stateAt S K r (S.part (W.l j).1) m, (W.l j).2) := by
  simp [mid, Word.mapStates, Rule.apply_l, Rule.move, partRule, (S.rule r).part_src]

theorem mid_zero (r : R) {W : Word Q Y} (hθ : (S.rule r).Admits W) :
    σ.mid r W 0 = lift S K W := by
  obtain ⟨s, l, w⟩ := W
  simp only [mid, lift, Word.mapStates, Rule.apply, Word.mk.injEq, heq_eq_eq, true_and]
  constructor
  · funext j
    simp only [Rule.move, partRule, (S.rule r).part_src, stateAt_zero, Prod.mk.injEq, and_true]
    exact congrArg Sum.inl (hθ.2.1 j).symm
  · funext j
    generalize l j.castSucc = a
    generalize l j.succ = b
    obtain ⟨q, _ | _⟩ := a <;> obtain ⟨q', _ | _⟩ := b <;>
      simp [Rule.after, Rule.before, partRule, σ.pa_zero, σ.pw_zero]

theorem mid_K (hK : 0 < K) (r : R) (W : Word Q Y) :
    σ.mid r W K = lift S K ((S.rule r).apply W) := by
  obtain ⟨s, l, w⟩ := W
  simp only [mid, lift, Word.mapStates, Rule.apply, Word.mk.injEq, heq_eq_eq, true_and]
  constructor
  · funext j
    simp only [Rule.move, partRule, (S.rule r).part_src, stateAt_of_le S K r _ hK le_rfl]
  · funext j
    generalize l j.castSucc = a
    generalize l j.succ = b
    obtain ⟨q, _ | _⟩ := a <;> obtain ⟨q', _ | _⟩ := b <;>
      simp [Rule.after, Rule.before, partRule, σ.pa_K, σ.pw_K]

theorem apply_mid (r : R) (W : Word Q Y) (m : Fin K) :
    (σ.stepRule r m).apply (σ.mid r W m) = σ.mid r W ((m : ℕ) + 1) := by
  obtain ⟨s, l, w⟩ := W
  simp only [mid, Word.mapStates, Rule.apply, Word.mk.injEq, heq_eq_eq, true_and]
  constructor
  · funext j
    simp [Rule.move, partRule, stepRule, (S.rule r).part_src]
  · funext j
    generalize l j.castSucc = a
    generalize l j.succ = b
    obtain ⟨q, _ | _⟩ := a <;> obtain ⟨q', _ | _⟩ := b <;>
      simp [Rule.after, Rule.before, partRule, stepRule, Rule.move, (S.rule r).part_src] <;>
      group

variable (S K) in
theorem admissible_mapStates' {f : Q → Q ⊕ Mid S K} (hf : ∀ q, (hw S K).part (f q) = S.part q)
    {W : Word Q Y} (hW : S.Admissible W) : (hw S K).Admissible (W.mapStates f) := by
  have := S.finite_R
  exact Hardware.admissible_mapStates S.toHardware (fun e : Mid S K => e.2.2) hf hW

theorem admissible_lift {W : Word Q Y} (hW : S.Admissible W) : (hw S K).Admissible (lift S K W) :=
  admissible_mapStates' S K (fun _ => rfl) hW

theorem admissible_of_lift {W : Word Q Y} (hW : (hw S K).Admissible (lift S K W)) :
    S.Admissible W := by
  have := S.finite_R
  exact Hardware.admissible_of_mapStates S.toHardware (fun e : Mid S K => e.2.2) hW

theorem admissible_mid (r : R) {W : Word Q Y} (hθ : (S.rule r).Admits W) (m : ℕ) :
    (hw S K).Admissible (σ.mid r W m) := by
  have hp : (σ.partRule r m).Admits W := hθ
  exact admissible_mapStates' S K (fun q => part_stateAt S K r _ m) hp.admissible_apply

theorem admits_mid (r : R) {W : Word Q Y} (hθ : (S.rule r).Admits W) (m : Fin K) :
    (σ.stepRule r m).Admits (σ.mid r W m) := by
  refine ⟨σ.admissible_mid r hθ m, fun j => ?_, fun j => ?_⟩
  · rw [mid_l]
    simp [stepRule]
  · exact mul_mem (mul_mem ((σ.partRule r m).after_mem_dom _) (hθ.2.2 j))
      ((σ.partRule r m).before_mem_dom _)

theorem apply_mid_inv (r : R) {W : Word Q Y} (hθ : (S.rule r).Admits W) (m : Fin K) :
    (σ.machine.rl ((r, m), false)).apply (σ.mid r W ((m : ℕ) + 1)) = σ.mid r W m := by
  rw [← σ.apply_mid r W m]
  exact (σ.admits_mid r hθ m).inv_apply_apply

/-! ### From computations of `S` to computations of the normalized machine -/

variable (K) in
/-- the history `r^{(0)} r^{(1)} ⋯ r^{(K-1)}` that replaces the rule `r` -/
def block (r : R) : List ((R × Fin K) × Bool) := (List.finRange K).map fun m => ((r, m), true)

theorem length_block (r : R) : (block K r).length = K := by simp [block]

theorem comp_mid_drop (r : R) {U : Word Q Y} (hU : (S.rule r).Admits U) (n : ℕ) (hn : n ≤ K) :
    σ.machine.Comp (σ.mid r U (K - n)) ((block K r).drop (K - n)) (σ.mid r U K) := by
  induction n with
  | zero =>
    rw [Nat.sub_zero, List.drop_of_length_le (by rw [length_block])]
    exact .nil (σ.admissible_mid r hU K)
  | succ n ih =>
    have hk : K - (n + 1) < K := by omega
    have e1 : K - n = K - (n + 1) + 1 := by omega
    rw [List.drop_eq_getElem_cons (by rw [length_block]; exact hk)]
    have e2 : (block K r)[K - (n + 1)]'(by rw [length_block]; exact hk) =
        ((r, ⟨K - (n + 1), hk⟩), true) := by
      simp [block]
    rw [e2]
    refine .cons (σ.admits_mid r hU ⟨K - (n + 1), hk⟩) ?_
    have e3 : (σ.machine.rl ((r, ⟨K - (n + 1), hk⟩), true)).apply (σ.mid r U (K - (n + 1))) =
        σ.mid r U (K - (n + 1) + 1) := σ.apply_mid r U ⟨K - (n + 1), hk⟩
    rw [e3]
    have := ih (by omega)
    rwa [e1] at this

/-- The `K` steps of `r` go from `W` to `W · r`. -/
theorem comp_block (hK : 0 < K) (r : R) {U : Word Q Y} (hU : (S.rule r).Admits U) :
    σ.machine.Comp (lift S K U) (block K r) (lift S K ((S.rule r).apply U)) := by
  have := σ.comp_mid_drop r hU K le_rfl
  rwa [Nat.sub_self, List.drop_zero, σ.mid_zero r hU, σ.mid_K hK] at this

theorem comp_block_inv (hK : 0 < K) (r : R) {W : Word Q Y} (hW : (S.rule r)⁻¹.Admits W) :
    σ.machine.Comp (lift S K W) (FreeGroup.invRev (block K r))
      (lift S K ((S.rule r)⁻¹.apply W)) := by
  have hU : (S.rule r).Admits ((S.rule r)⁻¹.apply W) := by simpa using hW.apply
  have e : (S.rule r).apply ((S.rule r)⁻¹.apply W) = W := by simpa using hW.inv_apply_apply
  have := (σ.comp_block hK r hU).inv
  rwa [e] at this

variable (K) in
/-- the history of the normalized machine that replaces the history `g` of `S`: each rule `r` by
`r^{(0)} ⋯ r^{(K-1)}`, each `r⁻¹` by `(r^{(K-1)})⁻¹ ⋯ (r^{(0)})⁻¹` -/
def liftHist : List (R × Bool) → List ((R × Fin K) × Bool)
  | [] => []
  | (r, true) :: g => block K r ++ liftHist g
  | (r, false) :: g => FreeGroup.invRev (block K r) ++ liftHist g

theorem length_liftHist (g : List (R × Bool)) : (liftHist K g).length = K * g.length := by
  induction g with
  | nil => simp [liftHist]
  | cons θ g ih =>
    obtain ⟨r, _ | _⟩ := θ <;>
      simp only [liftHist, List.length_append, ih, length_block, FreeGroup.invRev,
        List.length_reverse, List.length_map, List.length_cons, Nat.mul_add, Nat.mul_one] <;>
      omega

/-- A computation of `S` with history `g` gives a computation of the normalized machine between
the same words, with history `liftHist K g` of length `K ‖g‖`. -/
theorem comp_lift (hK : 0 < K) {W W' : Word Q Y} {g : List (R × Bool)} (c : S.Comp W g W') :
    σ.machine.Comp (lift S K W) (liftHist K g) (lift S K W') := by
  induction c with
  | nil hW => exact .nil (admissible_lift hW)
  | @cons θ W W' g hθ _ ih =>
    obtain ⟨r, _ | _⟩ := θ
    · exact (σ.comp_block_inv hK r hθ).append ih
    · exact (σ.comp_block hK r hθ).append ih

/-! ### From reduced computations of the normalized machine to computations of `S` -/

theorem stateAt_eq_inr {r : R} {i : Fin (S.N + 1)} {n : ℕ} {e : Mid S K}
    (h : stateAt S K r i n = Sum.inr e) : e.1 = r ∧ (e.2.1 : ℕ) = n ∧ e.2.2 = i ∧ 0 < n := by
  by_cases h0 : n = 0
  · rw [h0, stateAt_zero] at h
    simp at h
  · by_cases h1 : n < K
    · rw [stateAt_of_lt S K r i (Nat.pos_of_ne_zero h0) h1, Sum.inr.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl, Nat.pos_of_ne_zero h0⟩
    · rw [stateAt_of_le S K r i (Nat.pos_of_ne_zero h0) (Nat.le_of_not_lt h1)] at h
      simp at h

theorem stateAt_eq_inl {r : R} {i : Fin (S.N + 1)} {n : ℕ} {q : Q}
    (h : stateAt S K r i n = Sum.inl q) : n = 0 ∨ K ≤ n := by
  by_cases h0 : n = 0
  · exact Or.inl h0
  · by_cases h1 : n < K
    · rw [stateAt_of_lt S K r i (Nat.pos_of_ne_zero h0) h1] at h
      simp at h
    · exact Or.inr (Nat.le_of_not_lt h1)

/-- A rule of the normalized machine that applies to a word with an old state letter in front is
a first step `r^{(0)}` or the inverse of a last step `r^{(K-1)}`. -/
theorem eq_of_admits_lift {W : Word Q Y} {θ : (R × Fin K) × Bool}
    (hθ : (σ.machine.rl θ).Admits (lift S K W)) :
    (θ.2 = true ∧ (θ.1.2 : ℕ) = 0) ∨ (θ.2 = false ∧ (θ.1.2 : ℕ) + 1 = K) := by
  have h0 := hθ.2.1 0
  obtain ⟨⟨r, m⟩, _ | _⟩ := θ
  · change Sum.inl (W.l 0).1 = stateAt S K r (S.part (W.l 0).1) ((m : ℕ) + 1) at h0
    have := m.isLt
    rcases stateAt_eq_inl h0.symm with h | h
    · omega
    · exact Or.inr ⟨rfl, show (m : ℕ) + 1 = K by omega⟩
  · change Sum.inl (W.l 0).1 = stateAt S K r (S.part (W.l 0).1) (m : ℕ) at h0
    rcases stateAt_eq_inl h0.symm with h | h
    · exact Or.inl ⟨rfl, h⟩
    · exact absurd m.isLt (by omega)

/-- A rule of the normalized machine that applies to a word whose first state letter is the new
letter `(r, m, i)` is `r^{(m)}` or `(r^{(m-1)})⁻¹`. -/
theorem eq_of_admits_inr {V : Word (Q ⊕ Mid S K) Y} {θ : (R × Fin K) × Bool}
    (hθ : (σ.machine.rl θ).Admits V) {e : Mid S K} (hV : (V.l 0).1 = Sum.inr e) :
    θ = ((e.1, e.2.1), true) ∨ (θ.2 = false ∧ θ.1.1 = e.1 ∧ (θ.1.2 : ℕ) + 1 = e.2.1) := by
  have h0 := hθ.2.1 0
  rw [hV] at h0
  obtain ⟨⟨r, m⟩, _ | _⟩ := θ
  · change Sum.inr e = stateAt S K r e.2.2 ((m : ℕ) + 1) at h0
    obtain ⟨h1, h2, -, -⟩ := stateAt_eq_inr h0.symm
    exact Or.inr ⟨rfl, h1.symm, h2.symm⟩
  · change Sum.inr e = stateAt S K r e.2.2 (m : ℕ) at h0
    obtain ⟨h1, h2, -, -⟩ := stateAt_eq_inr h0.symm
    left
    rw [h1, Fin.ext h2]

theorem admits_of_lift_true {W : Word Q Y} {r : R} {m : Fin K}
    (hθ : (σ.machine.rl ((r, m), true)).Admits (lift S K W)) (hm : (m : ℕ) = 0) :
    (S.rule r).Admits W := by
  refine ⟨admissible_of_lift hθ.1, fun j => ?_, hθ.2.2⟩
  have := hθ.2.1 j
  change Sum.inl (W.l j).1 = stateAt S K r (S.part (W.l j).1) (m : ℕ) at this
  rw [hm, stateAt_zero] at this
  exact Sum.inl_injective this

theorem admits_of_lift_false {W : Word Q Y} {r : R} {m : Fin K}
    (hθ : (σ.machine.rl ((r, m), false)).Admits (lift S K W)) (hm : (m : ℕ) + 1 = K) :
    (S.rule r)⁻¹.Admits W := by
  refine ⟨admissible_of_lift hθ.1, fun j => ?_, hθ.2.2⟩
  have := hθ.2.1 j
  change Sum.inl (W.l j).1 = stateAt S K r (S.part (W.l j).1) ((m : ℕ) + 1) at this
  rw [stateAt_of_le S K r _ (Nat.succ_pos _) hm.ge] at this
  exact Sum.inl_injective this

theorem mid_l_zero (r : R) (U : Word Q Y) {n : ℕ} (h0 : 0 < n) (hn : n < K) :
    ((σ.mid r U n).l 0).1 = Sum.inr (r, ⟨n, hn⟩, S.part (U.l 0).1) := by
  rw [mid_l]
  exact stateAt_of_lt S K r _ h0 hn

theorem isReduced_last {α : Type*} {L : List (α × Bool)} {a b : α × Bool}
    (h : FreeGroup.IsReduced (L ++ [b])) (ha : L.getLast? = some a) : a.1 = b.1 → a.2 = b.2 := by
  have e := List.dropLast_append_getLast? a ha
  have hi : [a, b] <:+: L ++ [b] := ⟨L.dropLast, [], by simpa using congrArg (· ++ [b]) e⟩
  exact (FreeGroup.isReduced_cons_cons.1 (h.infix hi)).1

/-- Where a reduced computation of the normalized machine that starts at `lift W` can be after the
history `h`: at a lifted word, after whole blocks; inside the block of `r` that starts at `U`, after
its step `m`; or inside the inverse block of `r` that ends at `U`, after the inverse of its step
`m`. -/
def Reach (W : Word Q Y) (h : List ((R × Fin K) × Bool)) (V : Word (Q ⊕ Mid S K) Y) : Prop :=
  (∃ W₀ g, V = lift S K W₀ ∧ S.Comp W g W₀ ∧ h.length = K * g.length) ∨
  (∃ r U g, ∃ m : Fin K, (m : ℕ) + 1 < K ∧ V = σ.mid r U ((m : ℕ) + 1) ∧ (S.rule r).Admits U ∧
    S.Comp W g U ∧ h.length = K * g.length + ((m : ℕ) + 1) ∧ h.getLast? = some ((r, m), true)) ∨
  (∃ r U g, ∃ m : Fin K, 0 < (m : ℕ) ∧ V = σ.mid r U m ∧ (S.rule r).Admits U ∧
    S.Comp W g ((S.rule r).apply U) ∧ h.length + m = K * g.length + K ∧
    h.getLast? = some ((r, m), false))

theorem reach (hK : 0 < K) {W : Word Q Y} (hW : S.Admissible W) (h : List ((R × Fin K) × Bool)) :
    ∀ V, σ.machine.Comp (lift S K W) h V → FreeGroup.IsReduced h → σ.Reach W h V := by
  induction h using List.reverseRecOn with
  | nil =>
    intro V c _
    exact Or.inl ⟨W, [], c.eq_run, .nil hW, rfl⟩
  | append_singleton h₀ θ ih =>
    intro V c hr
    obtain ⟨c1, c2⟩ := SMachine.comp_append_iff.1 c
    have hr₀ : FreeGroup.IsReduced h₀ := hr.infix (List.prefix_append _ _).isInfix
    obtain ⟨hθ, rfl⟩ := SMachine.comp_singleton_iff.1 c2
    have hlen : (h₀ ++ [θ]).length = h₀.length + 1 := by simp
    have hlast : (h₀ ++ [θ]).getLast? = some θ := by simp
    rcases ih _ c1 hr₀ with ⟨W₀, g, hV, cg, hl⟩ | ⟨r, U, g, m, hm, hV, hU, cg, hl, hla⟩ |
        ⟨r, U, g, m, hm, hV, hU, cg, hl, hla⟩
    · -- at a lifted word
      rw [hV] at hθ ⊢
      obtain ⟨⟨r, m⟩, b⟩ := θ
      rcases σ.eq_of_admits_lift hθ with ⟨hb, hm0⟩ | ⟨hb, hmK⟩
      · simp only at hb hm0
        subst b
        have hU := σ.admits_of_lift_true hθ hm0
        have e : (σ.machine.rl ((r, m), true)).apply (lift S K W₀) = σ.mid r W₀ ((m : ℕ) + 1) := by
          have := σ.apply_mid r W₀ m
          rwa [show σ.mid r W₀ (m : ℕ) = lift S K W₀ by rw [hm0]; exact σ.mid_zero r hU] at this
        by_cases h1 : (m : ℕ) + 1 < K
        · exact Or.inr (Or.inl ⟨r, W₀, g, m, h1, e, hU, cg, by rw [hlen, hl]; omega, hlast⟩)
        · refine Or.inl ⟨(S.rule r).apply W₀, g ++ [(r, true)], ?_,
            cg.append (SMachine.comp_singleton_iff.2 ⟨hU, rfl⟩), ?_⟩
          · rw [e, show (m : ℕ) + 1 = K by omega]
            exact σ.mid_K hK r W₀
          · rw [hlen, hl, List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one]
            omega
      · simp only at hb hmK
        subst b
        have hW₀ := σ.admits_of_lift_false hθ hmK
        obtain ⟨U, hUdef⟩ : ∃ U, U = (S.rule r)⁻¹.apply W₀ := ⟨_, rfl⟩
        have hU : (S.rule r).Admits U := by rw [hUdef]; simpa using hW₀.apply
        have eU : (S.rule r).apply U = W₀ := by rw [hUdef]; simpa using hW₀.inv_apply_apply
        have e : (σ.machine.rl ((r, m), false)).apply (lift S K W₀) = σ.mid r U m := by
          have := σ.apply_mid_inv r hU m
          rwa [hmK, σ.mid_K hK, eU] at this
        rcases Nat.eq_zero_or_pos (m : ℕ) with hm0 | hm0
        · refine Or.inl ⟨U, g ++ [(r, false)], ?_,
            cg.append (SMachine.comp_singleton_iff.2 ⟨hW₀, hUdef⟩), ?_⟩
          · rw [e, hm0]
            exact σ.mid_zero r hU
          · rw [hlen, hl, List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one]
            omega
        · exact Or.inr (Or.inr ⟨r, U, g, m, hm0, e, hU, by rw [eU]; exact cg,
            by rw [hlen, hl]; omega, hlast⟩)
    · -- inside a block
      rw [hV] at hθ ⊢
      have hl0 := σ.mid_l_zero r U (Nat.succ_pos _) hm
      rcases σ.eq_of_admits_inr hθ hl0 with he | ⟨hb, hr', hm'⟩
      · subst he
        have e := σ.apply_mid r U ⟨(m : ℕ) + 1, hm⟩
        by_cases h2 : (m : ℕ) + 1 + 1 < K
        · exact Or.inr (Or.inl ⟨r, U, g, ⟨(m : ℕ) + 1, hm⟩, h2, e, hU, cg,
            by rw [hlen, hl]; rfl, hlast⟩)
        · refine Or.inl ⟨(S.rule r).apply U, g ++ [(r, true)], ?_,
            cg.append (SMachine.comp_singleton_iff.2 ⟨hU, rfl⟩), ?_⟩
          · refine e.trans ?_
            rw [show (m : ℕ) + 1 + 1 = K by omega]
            exact σ.mid_K hK r U
          · rw [hlen, hl, List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one]
            omega
      · exfalso
        obtain ⟨⟨r', m'⟩, b'⟩ := θ
        simp only at hb hr' hm'
        have := isReduced_last hr hla (Prod.ext hr'.symm (Fin.ext (by simp only; omega)))
        exact absurd (this.trans hb) (by simp)
    · -- inside an inverse block
      rw [hV] at hθ ⊢
      have hl0 := σ.mid_l_zero r U hm m.isLt
      rcases σ.eq_of_admits_inr hθ hl0 with he | ⟨hb, hr', hm'⟩
      · exfalso
        subst he
        have := isReduced_last hr hla rfl
        exact absurd this (by simp)
      · obtain ⟨⟨r', m'⟩, b'⟩ := θ
        simp only at hb hr' hm'
        subst b' r'
        have e : (σ.machine.rl ((r, m'), false)).apply (σ.mid r U m) = σ.mid r U m' := by
          have := σ.apply_mid_inv r hU m'
          rwa [hm'] at this
        rcases Nat.eq_zero_or_pos (m' : ℕ) with hm0 | hm0
        · refine Or.inl ⟨U, g ++ [(r, false)], ?_,
            cg.append (SMachine.comp_singleton_iff.2 ⟨hU.apply, hU.inv_apply_apply.symm⟩), ?_⟩
          · rw [e, hm0]
            exact σ.mid_zero r hU
          · rw [hlen, List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one]
            omega
        · exact Or.inr (Or.inr ⟨r, U, g, m', hm0, e, hU, cg, by rw [hlen]; omega, hlast⟩)

/-- A reduced computation of the normalized machine between two words with old state letters
comes from a computation of `S` between the same words, `K` times shorter. -/
theorem exists_comp_of_comp (hK : 0 < K) {W W' : Word Q Y} {h : List ((R × Fin K) × Bool)}
    (c : σ.machine.Comp (lift S K W) h (lift S K W')) (hr : FreeGroup.IsReduced h) :
    ∃ g, S.Comp W g W' ∧ h.length = K * g.length := by
  have hl : ((lift S K W').l 0).1 = Sum.inl (W'.l 0).1 := rfl
  rcases σ.reach hK (admissible_of_lift c.admissible_left) h _ c hr with
    ⟨W₀, g, hV, cg, hlen⟩ | ⟨r, U, g, m, hm, hV, -⟩ | ⟨r, U, g, m, hm, hV, -⟩
  · rw [Word.mapStates_injective Sum.inl_injective hV]
    exact ⟨g, cg, hlen⟩
  · have := congrArg (fun V : Word (Q ⊕ Mid S K) Y => (V.l 0).1) hV
    rw [hl, σ.mid_l_zero r U (Nat.succ_pos _) hm] at this
    exact absurd this Sum.inl_ne_inr
  · have := congrArg (fun V : Word (Q ⊕ Mid S K) Y => (V.l 0).1) hV
    rw [hl, σ.mid_l_zero r U hm m.isLt] at this
    exact absurd this Sum.inl_ne_inr

end Schedule

/-! ### The time function -/

namespace RecSMachine

variable (S : RecSMachine Q Y R)

variable {S} in
theorem time_eq_zero {W : Word Q Y} (h : ¬ S.Accepts W) : S.time W = 0 := by
  rw [RecSMachine.time, Nat.sInf_eq_zero]
  exact Or.inr (Set.eq_empty_of_forall_notMem fun t ⟨h', c, _⟩ => h ⟨h', c⟩)

variable [DecidableEq Y]

/-- The time function is non-decreasing (2509.17841, Section 2.1). -/
theorem TM_mono : Monotone S.TM := by
  intro m n hmn
  rcases (S.time '' {W | S.IsInputConfig W ∧ S.Accepts W ∧ W.aLen ≤ m}).eq_empty_or_nonempty with
    he | hne
  · rw [RecSMachine.TM, he, csSup_empty]
    exact bot_le
  · exact csSup_le_csSup ((S.finite_inputConfigs n).image _).bddAbove hne
      (Set.image_mono fun W hW => ⟨hW.1, hW.2.1, hW.2.2.trans hmn⟩)

end RecSMachine

theorem sSup_image_mul (K : ℕ) {B : Set ℕ} (hB : B.Finite) : sSup ((K * ·) '' B) = K * sSup B := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp
  · apply le_antisymm
    · exact csSup_le (hne.image _) fun _ ⟨b, hb, e⟩ =>
        e ▸ Nat.mul_le_mul_left K (le_csSup hB.bddAbove hb)
    · exact le_csSup (hB.image _).bddAbove ⟨sSup B, Nat.sSup_mem hne hB.bddAbove, rfl⟩

/-! ### The normalized recognizing machine -/

namespace Schedule

variable {S : RecSMachine Q Y R} {K : ℕ} (σ : Schedule S.toSMachine K)

/-- The normalized recognizing machine: its start and end letters and its input sectors are those
of `S`. -/
def recMachine : RecSMachine (Q ⊕ Mid S.toSMachine K) Y (R × Fin K) where
  toSMachine := σ.machine
  start i := Sum.inl (S.start i)
  stop i := Sum.inl (S.stop i)
  part_start i := S.part_start i
  part_stop i := S.part_stop i
  input := S.input
  zero_notMem_input := S.zero_notMem_input

theorem isInputConfig_lift_iff {W : Word Q Y} :
    σ.recMachine.IsInputConfig (lift S.toSMachine K W) ↔ S.IsInputConfig W := by
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, hs⟩, hi⟩
    exact ⟨⟨⟨admissible_of_lift (S := S.toSMachine) ha, hb⟩, fun j => Sum.inl_injective (hs j)⟩, hi⟩
  · rintro ⟨⟨⟨ha, hb⟩, hs⟩, hi⟩
    exact ⟨⟨⟨admissible_lift (K := K) ha, hb⟩, fun j => congrArg Sum.inl (hs j)⟩, hi⟩

/-- A start configuration of the normalized machine has old state letters. -/
theorem exists_eq_lift_of_isStartConfig {W' : Word (Q ⊕ Mid S.toSMachine K) Y}
    (h : σ.recMachine.IsStartConfig W') : ∃ W, W' = lift S.toSMachine K W := by
  obtain ⟨s, l, w⟩ := W'
  have hs : ∀ j, (l j).1 = Sum.inl (S.start ((hw S.toSMachine K).part (l j).1)) := h.2
  refine ⟨⟨s, fun j => (S.start ((hw S.toSMachine K).part (l j).1), (l j).2), w⟩, ?_⟩
  simp only [Word.mapStates, Word.mk.injEq, heq_eq_eq, true_and, and_true]
  funext j
  exact Prod.ext (hs j) rfl

theorem accepts_lift_iff (hK : 0 < K) {W : Word Q Y} :
    σ.recMachine.Accepts (lift S.toSMachine K W) ↔ S.Accepts W := by
  constructor
  · rintro ⟨h, c⟩
    obtain ⟨h', ⟨c', hr⟩, -, -⟩ := c.exists_reducedComp
    obtain ⟨g, cg, -⟩ := σ.exists_comp_of_comp hK (W' := S.accConfig) c' hr
    exact ⟨g, cg⟩
  · rintro ⟨g, c⟩
    exact ⟨_, σ.comp_lift hK c⟩

/-- `TM'(W) = K · TM_S(W)`. -/
theorem time_lift (hK : 0 < K) (W : Word Q Y) :
    σ.recMachine.time (lift S.toSMachine K W) = K * S.time W := by
  by_cases hacc : S.Accepts W
  · apply le_antisymm
    · obtain ⟨g, c, hg⟩ := hacc.exists_comp_time
      rw [← hg, ← length_liftHist]
      exact Nat.sInf_le ⟨_, σ.comp_lift hK c, rfl⟩
    · obtain ⟨h, c, hh⟩ := ((σ.accepts_lift_iff hK).2 hacc).exists_comp_time
      obtain ⟨h', ⟨c', hr⟩, hle, -⟩ := c.exists_reducedComp
      obtain ⟨g, cg, hg⟩ := σ.exists_comp_of_comp hK (W' := S.accConfig) c' hr
      rw [← hh]
      calc K * S.time W ≤ K * g.length := Nat.mul_le_mul_left K (Nat.sInf_le ⟨g, cg, rfl⟩)
        _ = h'.length := hg.symm
        _ ≤ h.length := hle
  · rw [RecSMachine.time_eq_zero hacc,
      RecSMachine.time_eq_zero fun h => hacc ((σ.accepts_lift_iff hK).1 h), Nat.mul_zero]

/-- The normalized machine has the language of `S`. -/
theorem language_eq (hK : 0 < K) : σ.recMachine.language = S.language := by
  ext u
  constructor
  · rintro ⟨W', hW', hacc, rfl⟩
    obtain ⟨W, rfl⟩ := σ.exists_eq_lift_of_isStartConfig hW'.1
    exact ⟨W, σ.isInputConfig_lift_iff.1 hW', (σ.accepts_lift_iff hK).1 hacc, rfl⟩
  · rintro ⟨W, hW, hacc, rfl⟩
    exact ⟨lift S.toSMachine K W, σ.isInputConfig_lift_iff.2 hW, (σ.accepts_lift_iff hK).2 hacc,
      rfl⟩

variable [DecidableEq Y]

/-- The time function of the normalized machine is `K` times that of `S`. -/
theorem TM_eq (hK : 0 < K) (n : ℕ) : σ.recMachine.TM n = K * S.TM n := by
  have e : σ.recMachine.time ''
      {W' | σ.recMachine.IsInputConfig W' ∧ σ.recMachine.Accepts W' ∧ W'.aLen ≤ n} =
      (K * ·) '' (S.time '' {W | S.IsInputConfig W ∧ S.Accepts W ∧ W.aLen ≤ n}) := by
    ext t
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨W', ⟨hW', hacc, hn⟩, rfl⟩
      obtain ⟨W, rfl⟩ := σ.exists_eq_lift_of_isStartConfig hW'.1
      exact ⟨S.time W, ⟨W, ⟨σ.isInputConfig_lift_iff.1 hW', (σ.accepts_lift_iff hK).1 hacc, hn⟩,
        rfl⟩, (σ.time_lift hK W).symm⟩
    · rintro ⟨_, ⟨W, ⟨hW, hacc, hn⟩, rfl⟩, rfl⟩
      exact ⟨lift S.toSMachine K W, ⟨σ.isInputConfig_lift_iff.2 hW, (σ.accepts_lift_iff hK).2 hacc,
        hn⟩, σ.time_lift hK W⟩
  rw [RecSMachine.TM, RecSMachine.TM, e, sSup_image_mul _ ((S.finite_inputConfigs n).image _)]

/-- The time functions are Θ-equivalent (2509.17841, Section 2.1), with the preorder `≼` of
Section 1.1 (`GrowthLE₁`). -/
theorem growthLE₁_TM (hK : 0 < K) :
    GrowthLE₁ (fun n => (σ.recMachine.TM n : ℝ)) (fun n => (S.TM n : ℝ)) ∧
      GrowthLE₁ (fun n => (S.TM n : ℝ)) (fun n => (σ.recMachine.TM n : ℝ)) := by
  constructor
  · refine ⟨K, fun n => ?_⟩
    dsimp only
    have h1 : K * S.TM n ≤ K * S.TM (K * n) :=
      Nat.mul_le_mul_left K (S.TM_mono (Nat.le_mul_of_pos_left n hK))
    rw [σ.TM_eq hK]
    exact_mod_cast (h1.trans (Nat.le_add_right _ (K * n))).trans (Nat.le_add_right _ K)
  · refine ⟨1, fun n => ?_⟩
    simp only [Nat.cast_one, one_mul]
    have h1 : S.TM n ≤ K * S.TM n := Nat.le_mul_of_pos_left _ hK
    rw [σ.TM_eq hK]
    exact_mod_cast (h1.trans (Nat.le_add_right _ n)).trans (Nat.le_add_right _ 1)

end Schedule

/-! ### The canonical schedule: one letter per step -/

/-- The form of the rules given by Lemma 2.1 of 2509.17841, with conditions (2) and (3) of Lemma
3.1 of 2010.05381: in every part `q_i → ω_{i,θ} q_i' α_{i+1,θ}` of every rule,
`|ω_{i,θ}|, |α_{i+1,θ}| ≤ 1` and `|ω_{i,θ}| + |α_{i+1,θ}| ≤ 1`. -/
def SMachine.IsNormalized [DecidableEq Y] (S : SMachine Q Y R) : Prop :=
  ∀ r i, ((S.rule r).α i).norm ≤ 1 ∧ ((S.rule r).ω i).norm ≤ 1 ∧
    ((S.rule r).ω i).norm + ((S.rule r).α (i + 1)).norm ≤ 1

namespace Schedule

variable [DecidableEq Y]

theorem mk_mem_wordsOver_of_sublist {T : Set Y} {x : FreeGroup Y} (hx : x ∈ wordsOver T)
    {L : List (Y × Bool)} (hL : L.Sublist x.toWord) : FreeGroup.mk L ∈ wordsOver T := by
  rw [mem_wordsOver_iff] at hx ⊢
  intro p hp
  rw [FreeGroup.toWord_mk] at hp
  exact hx p (hL.subset (FreeGroup.reduce.red.sublist.subset hp))

theorem le_of_fin (M : ℕ) {n : ℕ} (i : Fin (n + 1)) : (i : ℕ) * M + M ≤ (n + 1) * M := by
  have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt i.isLt)
  rwa [Nat.succ_mul] at this

/-- Adding at most one letter at the left end of a suffix multiplies by at most one letter. -/
theorem norm_drop_step (L : List (Y × Bool)) {a b : ℕ} (h : b = a ∨ b = a + 1) :
    (FreeGroup.mk (L.drop (L.length - b)) * (FreeGroup.mk (L.drop (L.length - a)))⁻¹).norm ≤ 1 := by
  rcases h with rfl | rfl
  · rw [mul_inv_cancel, FreeGroup.norm_one]
    exact Nat.zero_le _
  · by_cases ha : a < L.length
    · have e : L.length - a = L.length - (a + 1) + 1 := by omega
      rw [e, List.drop_eq_getElem_cons (by omega : L.length - (a + 1) < L.length),
        ← List.singleton_append, ← FreeGroup.mul_mk, mul_inv_cancel_right]
      exact FreeGroup.norm_mk_le.trans (by simp)
    · rw [Nat.sub_eq_zero_of_le (by omega : L.length ≤ a),
        Nat.sub_eq_zero_of_le (by omega : L.length ≤ a + 1), mul_inv_cancel, FreeGroup.norm_one]
      exact Nat.zero_le _

/-- Adding at most one letter at the right end of a prefix multiplies by at most one letter. -/
theorem norm_take_step (L : List (Y × Bool)) {a b : ℕ} (h : b = a ∨ b = a + 1) :
    ((FreeGroup.mk (L.take a))⁻¹ * FreeGroup.mk (L.take b)).norm ≤ 1 := by
  rcases h with rfl | rfl
  · rw [inv_mul_cancel, FreeGroup.norm_one]
    exact Nat.zero_le _
  · by_cases ha : a < L.length
    · rw [List.take_add_one, List.getElem?_eq_getElem ha, Option.toList_some, ← FreeGroup.mul_mk,
        inv_mul_cancel_left]
      exact FreeGroup.norm_mk_le.trans (by simp)
    · rw [List.take_of_length_le (by omega : L.length ≤ a),
        List.take_of_length_le (by omega : L.length ≤ a + 1), inv_mul_cancel, FreeGroup.norm_one]
      exact Nat.zero_le _

variable (S : SMachine Q Y R) (M : ℕ)

/-- The canonical schedule, for a bound `M` on the lengths of the `α_{i,r}` and `ω_{i,r}`: with
`K = 2 (N + 1) M` steps, step `m < (N + 1) M` writes the next letter (from the right) of
`α_{i,r}`, `i = ⌊m / M⌋`, and step `(N + 1) M + m` the next letter (from the left) of `ω_{i,r}`,
`i = ⌊m / M⌋`; a step whose letter does not exist writes nothing. -/
def canonical (hM : ∀ r i, ((S.rule r).α i).norm ≤ M ∧ ((S.rule r).ω i).norm ≤ M) :
    Schedule S (2 * ((S.N + 1) * M)) where
  pa r i m := FreeGroup.mk (((S.rule r).α i).toWord.drop
    (((S.rule r).α i).toWord.length - min M (m - (i : ℕ) * M)))
  pw r i m := FreeGroup.mk (((S.rule r).ω i).toWord.take
    (min M (m - (S.N + 1) * M - (i : ℕ) * M)))
  pa_zero r i := by simp [FreeGroup.one_eq_mk]
  pw_zero r i := by simp [FreeGroup.one_eq_mk]
  pa_K r i := by
    have := le_of_fin M i
    rw [min_eq_left (by omega),
      Nat.sub_eq_zero_of_le (show ((S.rule r).α i).toWord.length ≤ M from (hM r i).1),
      List.drop_zero, FreeGroup.mk_toWord]
  pw_K r i := by
    have := le_of_fin M i
    rw [min_eq_left (by omega),
      List.take_of_length_le (show ((S.rule r).ω i).toWord.length ≤ M from (hM r i).2),
      FreeGroup.mk_toWord]
  pa_mem r i m := mk_mem_wordsOver_of_sublist ((S.rule r).α_mem i) (List.drop_sublist _ _)
  pw_mem r i m := mk_mem_wordsOver_of_sublist ((S.rule r).ω_mem i) (List.take_sublist _ _)

variable (hM : ∀ r i, ((S.rule r).α i).norm ≤ M ∧ ((S.rule r).ω i).norm ≤ M)

theorem canonical_α (r : R) (m : Fin (2 * ((S.N + 1) * M))) (i : Fin (S.N + 1)) :
    ((canonical S M hM).machine.rule (r, m)).α i =
      FreeGroup.mk (((S.rule r).α i).toWord.drop
        (((S.rule r).α i).toWord.length - min M ((m : ℕ) + 1 - (i : ℕ) * M))) *
      (FreeGroup.mk (((S.rule r).α i).toWord.drop
        (((S.rule r).α i).toWord.length - min M ((m : ℕ) - (i : ℕ) * M))))⁻¹ := rfl

theorem canonical_ω (r : R) (m : Fin (2 * ((S.N + 1) * M))) (i : Fin (S.N + 1)) :
    ((canonical S M hM).machine.rule (r, m)).ω i =
      (FreeGroup.mk (((S.rule r).ω i).toWord.take (min M ((m : ℕ) - (S.N + 1) * M - (i : ℕ) * M))))⁻¹ *
      FreeGroup.mk (((S.rule r).ω i).toWord.take
        (min M ((m : ℕ) + 1 - (S.N + 1) * M - (i : ℕ) * M))) := rfl

theorem norm_canonical_α (r : R) (m : Fin (2 * ((S.N + 1) * M))) (i : Fin (S.N + 1)) :
    (((canonical S M hM).machine.rule (r, m)).α i).norm ≤ 1 := by
  rw [canonical_α]
  exact norm_drop_step _ (by omega)

theorem norm_canonical_ω (r : R) (m : Fin (2 * ((S.N + 1) * M))) (i : Fin (S.N + 1)) :
    (((canonical S M hM).machine.rule (r, m)).ω i).norm ≤ 1 := by
  rw [canonical_ω]
  exact norm_take_step _ (by omega)

/-- In the first half of the steps the `ω`'s are empty. -/
theorem canonical_ω_eq_one (r : R) (m : Fin (2 * ((S.N + 1) * M)))
    (hm : (m : ℕ) < (S.N + 1) * M) (i : Fin (S.N + 1)) :
    ((canonical S M hM).machine.rule (r, m)).ω i = 1 := by
  rw [canonical_ω, show min M ((m : ℕ) + 1 - (S.N + 1) * M - (i : ℕ) * M) =
    min M ((m : ℕ) - (S.N + 1) * M - (i : ℕ) * M) by omega, inv_mul_cancel]

/-- In the second half of the steps the `α`'s are empty. -/
theorem canonical_α_eq_one (r : R) (m : Fin (2 * ((S.N + 1) * M)))
    (hm : (S.N + 1) * M ≤ m) (i : Fin (S.N + 1)) :
    ((canonical S M hM).machine.rule (r, m)).α i = 1 := by
  have := le_of_fin M i
  rw [canonical_α, show min M ((m : ℕ) + 1 - (i : ℕ) * M) = min M ((m : ℕ) - (i : ℕ) * M) by omega,
    mul_inv_cancel]

theorem isNormalized_canonical : (canonical S M hM).machine.IsNormalized := by
  show ∀ (p : R × Fin (2 * ((S.N + 1) * M))) (i : Fin (S.N + 1)),
    (((canonical S M hM).machine.rule p).α i).norm ≤ 1 ∧
      (((canonical S M hM).machine.rule p).ω i).norm ≤ 1 ∧
      (((canonical S M hM).machine.rule p).ω i).norm +
        (((canonical S M hM).machine.rule p).α (i + 1 : Fin (S.N + 1))).norm ≤ 1
  rintro ⟨r, m⟩ i
  refine ⟨norm_canonical_α S M hM r m i, norm_canonical_ω S M hM r m i, ?_⟩
  by_cases hph : (m : ℕ) < (S.N + 1) * M
  · rw [canonical_ω_eq_one S M hM r m hph, FreeGroup.norm_one, zero_add]
    exact norm_canonical_α S M hM r m _
  · rw [canonical_α_eq_one S M hM r m (Nat.le_of_not_lt hph), FreeGroup.norm_one, add_zero]
    exact norm_canonical_ω S M hM r m i

end Schedule

theorem SMachine.exists_norm_bound [DecidableEq Y] (S : SMachine Q Y R) :
    ∃ M, 0 < M ∧ ∀ r i, ((S.rule r).α i).norm ≤ M ∧ ((S.rule r).ω i).norm ≤ M := by
  have := S.finite_R
  obtain ⟨B, hB⟩ := (Set.finite_range fun p : R × Fin (S.N + 1) =>
    ((S.rule p.1).α p.2).norm + ((S.rule p.1).ω p.2).norm).bddAbove
  refine ⟨B + 1, Nat.succ_pos _, fun r i => ?_⟩
  have : ((S.rule r).α i).norm + ((S.rule r).ω i).norm ≤ B := hB ⟨(r, i), rfl⟩
  constructor <;> omega

/-- **Lemma 2.1** of 2509.17841 (Lemma 2.1 of its reference [15]; Lemma 3.1 of 2010.05381): every
recognizing S-machine `S` is equivalent to a recognizing S-machine whose rules have
`|α_{i,θ}|, |ω_{i,θ}| ≤ 1`, and moreover `|ω_{i,θ}| + |α_{i+1,θ}| ≤ 1` (2010.05381, Lemma 3.1
(2), (3); condition (1) there holds for every rule here).

*Equivalent* (2509.17841, Section 2.1): the same language, and Θ-equivalent time functions; here
the time function is exactly multiplied by `K`. The new machine is `Schedule.recMachine` for the
canonical schedule: the hardware of `S` with new state letters (`Schedule.hw`), the same tape
alphabet, sectors, domains, input sectors, start and end letters. The paper claims nothing about
the groups `M(S)`, `G(S)`; the later sections use the groups of the normalized machine. -/
theorem RecSMachine.lemma_2_1 [DecidableEq Y] (S : RecSMachine Q Y R) :
    ∃ K, 0 < K ∧ ∃ σ : Schedule S.toSMachine K, σ.recMachine.IsNormalized ∧
      σ.recMachine.language = S.language ∧ (∀ n, σ.recMachine.TM n = K * S.TM n) ∧
      GrowthLE₁ (fun n => (σ.recMachine.TM n : ℝ)) (fun n => (S.TM n : ℝ)) ∧
      GrowthLE₁ (fun n => (S.TM n : ℝ)) (fun n => (σ.recMachine.TM n : ℝ)) := by
  obtain ⟨M, hM0, hM⟩ := S.exists_norm_bound
  have hK : 0 < 2 * ((S.N + 1) * M) := Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.succ_pos _) hM0)
  set σ := Schedule.canonical S.toSMachine M hM
  exact ⟨_, hK, σ, Schedule.isNormalized_canonical S.toSMachine M hM, σ.language_eq hK,
    σ.TM_eq hK, σ.growthLE₁_TM hK⟩

end SMachineEmulation
