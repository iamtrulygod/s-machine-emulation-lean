/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.TM.Defs
import SMachineEmulation.SGraph.Complexity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The statement of CW23, Theorem 1.1

Chornomaz–Wagner (arXiv:2304.07603), Theorem 1.1: for a multi-tape non-deterministic Turing machine
`M` and every `ε > 0` there is an S-machine `S_ε` with `L_{S_ε} = L_M` and
`TMSP_{S_ε} ≼₁ (TM_M^{1+ε}, TM_M)`.

Here it is a definition, `Theorem_1_1 : Prop`, with no proof. The ingredients:

* Turing machines, their languages and time functions: `SMachineEmulation.TuringMachine`
  (CW23, Definition 13.1);
* recognizing S-machines in the sense of CW23, Definitions 3.1 and 9.2, their languages and
  `TMSP_S ≼₁ (f, g)`: `SMachineEmulation.CW.RecSMachine`, `RecSMachine.TMSPasymp₁`.

`L_M` is a set of words over the input alphabet `A` of `M`, `L_S` a set of reduced group words over
the input tape of `S`. The paper takes all letters from one fixed countable set, so that
`L_S = L_M` is an equality of sets of group words (a positive word being a reduced group word). Here
the letters of `S` form a type `β`, and the input letters of `M` are identified with letters of `S`
through an injection `ι : A → β`; `L_S = L_M` reads `L_S = {ι(w) | w ∈ L_M}` (`Emulates`). The two
readings are equivalent, since an S-machine uses finitely many letters and these can be renamed.

`Theorem_1_1_lin` is the same statement with `TM_M(n)^{1+ε}` replaced by `max(TM_M(n), n)^{1+ε}`.
The proof in CW23, Section 15, reduces to Turing rewriting systems `T` with `n ≼ TM_T` and bounds the
time of `S_ε` by a multiple of `TM_T(|w|)^{1+ε} + |w|^{1+ε}`, which is the form `Theorem_1_1_lin`.
The two forms agree for every machine with `n ≼ TM_M` (`emulates_of_emulatesLin`). For a machine
with sublinear time function (say one whose start and accept states coincide, so that
`L_M = A*` and `TM_M = 0`) `Theorem_1_1` asks for a linear-time S-machine recognizing a language of
positive words, which the paper does not construct. See `notes/CW23.md`.

`RecSMachine.ar_le_of_TMSPle` and `Emulates.ar_le` give the area bound
`ar_S(w) ≤ C (max(TM_M(Cn), Cn) + 1)^{2+ε}` used in CW23, Section 2 (Theorem 2.1 and Theorem 2.2).
-/

namespace SMachineEmulation

open CW

universe u

/-- The reduced group word over `β` of the positive word `w` over `A`, with letters renamed by `ι`. -/
def posWord {A β : Type*} (ι : A → β) (w : List A) : FreeGroup β :=
  FreeGroup.mk (w.map fun a => (ι a, true))

namespace TuringMachine

variable (M : TuringMachine.{u})

/-- `M.TM` as a real function. -/
noncomputable def T (n : ℕ) : ℝ := M.TM n

/-- `S` *emulates* `M` with exponent `1 + ε` in the sense of CW23, Theorem 1.1: `L_S = L_M` (the
input letters of `M` identified with letters of `S` by `ι`) and
`TMSP_S ≼₁ (TM_M^{1+ε}, TM_M)`. -/
def Emulates (ε : ℝ) {β : Type u} [DecidableEq β] (ι : M.A → β) (S : CW.RecSMachine.{u, u} β) :
    Prop :=
  S.language = posWord ι '' M.language ∧
    S.TMSPasymp₁ (fun n => M.T n ^ (1 + ε)) M.T

/-- The form of `Emulates` that the proof in CW23, Section 15 gives: `TMSP_S ≼₁
(max(TM_M, n)^{1+ε}, TM_M)`. -/
def EmulatesLin (ε : ℝ) {β : Type u} [DecidableEq β] (ι : M.A → β) (S : CW.RecSMachine.{u, u} β) :
    Prop :=
  S.language = posWord ι '' M.language ∧
    S.TMSPasymp₁ (fun n => max (M.T n) n ^ (1 + ε)) M.T

end TuringMachine

/-- **CW23, Theorem 1.1** (statement only). For every multi-tape non-deterministic Turing machine `M`
and every `ε > 0` there is a recognizing S-machine `S_ε` (CW23, Definitions 3.1 and 9.2) with
`L_{S_ε} = L_M` and `TMSP_{S_ε} ≼₁ (TM_M^{1+ε}, TM_M)`. -/
def Theorem_1_1 : Prop :=
  ∀ (M : TuringMachine.{u}) (ε : ℝ), 0 < ε →
    ∃ (β : Type u) (_ : DecidableEq β) (ι : M.A → β), Function.Injective ι ∧
      ∃ S : CW.RecSMachine.{u, u} β, M.Emulates ε ι S

/-- CW23, Theorem 1.1 in the form proved in CW23, Section 15:
`TMSP_{S_ε} ≼₁ (max(TM_M, n)^{1+ε}, TM_M)`. -/
def Theorem_1_1_lin : Prop :=
  ∀ (M : TuringMachine.{u}) (ε : ℝ), 0 < ε →
    ∃ (β : Type u) (_ : DecidableEq β) (ι : M.A → β), Function.Injective ι ∧
      ∃ S : CW.RecSMachine.{u, u} β, M.EmulatesLin ε ι S

namespace TuringMachine

variable (M : TuringMachine.{u})

theorem T_nonneg (n : ℕ) : 0 ≤ M.T n := Nat.cast_nonneg _

theorem T_mono : Monotone M.T := fun _ _ h => Nat.cast_le.2 (M.TM_mono h)

theorem isGrowth_T : IsGrowth M.T := ⟨M.T_mono, M.T_nonneg⟩

theorem isGrowth_T_rpow {p : ℝ} (hp : 0 ≤ p) : IsGrowth fun n => M.T n ^ p :=
  ⟨fun _ _ h => Real.rpow_le_rpow (M.T_nonneg _) (M.T_mono h) hp,
    fun _ => Real.rpow_nonneg (M.T_nonneg _) _⟩

theorem isGrowth_maxT_rpow {p : ℝ} (hp : 0 ≤ p) : IsGrowth fun n => max (M.T n) n ^ p :=
  ⟨fun _ _ h => Real.rpow_le_rpow (le_max_of_le_left (M.T_nonneg _))
      (max_le_max (M.T_mono h) (Nat.cast_le.2 h)) hp,
    fun _ => Real.rpow_nonneg (le_max_of_le_left (M.T_nonneg _)) _⟩

/-- `TM_M^{1+ε} ≼₁ max(TM_M, n)^{1+ε}`. -/
theorem growthLE₁_T_rpow_maxT_rpow {p : ℝ} (hp : 0 ≤ p) :
    GrowthLE₁ (fun n => M.T n ^ p) (fun n => max (M.T n) n ^ p) :=
  ⟨1, fun n => by
    have h1 : M.T n ^ p ≤ max (M.T n) n ^ p :=
      Real.rpow_le_rpow (M.T_nonneg _) (le_max_left _ _) hp
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [Nat.cast_one, one_mul]
    linarith⟩

/-- If `n ≼ TM_M`, then `max(TM_M, n)^p ≼ TM_M^p` for `p ≥ 1`. -/
theorem growthLE_maxT_rpow (hlin : GrowthLE (fun n => (n : ℝ)) M.T) {p : ℝ} (hp : 1 ≤ p) :
    GrowthLE (fun n => max (M.T n) n ^ p) (fun n => M.T n ^ p) := by
  obtain ⟨C, hC⟩ := hlin
  have hp0 : 0 ≤ p := by linarith
  set D : ℕ := C + 1 with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) C]
  refine ⟨⌈(2 * (D : ℝ)) ^ p⌉₊ + D, fun n => ?_⟩
  set K : ℕ := ⌈(2 * (D : ℝ)) ^ p⌉₊ + D with hK
  -- `max(T n, n) ≤ D (T(Dn) + 1)`
  have hTn : M.T n ≤ M.T (D * n) := M.T_mono (by nlinarith [Nat.zero_le n])
  have hTC : M.T (C * n) ≤ M.T (D * n) := M.T_mono (by rw [hD]; nlinarith [Nat.zero_le n])
  have hT0 := M.T_nonneg (D * n)
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hn := hC n
  have hmax : max (M.T n) n ≤ D * (M.T (D * n) + 1) := by
    rw [hD]; push_cast
    refine max_le (by nlinarith) ?_
    nlinarith [mul_le_mul_of_nonneg_left hTC hC0]
  -- `(T + 1)^p ≤ 2^p (T^p + 1)`
  have hT1 : (M.T (D * n) + 1) ^ p ≤ 2 ^ p * (M.T (D * n) ^ p + 1) := by
    rcases le_total (M.T (D * n)) 1 with h | h
    · calc (M.T (D * n) + 1) ^ p ≤ (2 : ℝ) ^ p :=
            Real.rpow_le_rpow (by linarith) (by linarith) hp0
        _ ≤ 2 ^ p * (M.T (D * n) ^ p + 1) := by
            have := Real.rpow_nonneg hT0 p
            have h2 := Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) p
            nlinarith
    · calc (M.T (D * n) + 1) ^ p ≤ (2 * M.T (D * n)) ^ p :=
            Real.rpow_le_rpow (by linarith) (by linarith) hp0
        _ = 2 ^ p * M.T (D * n) ^ p := Real.mul_rpow (by norm_num) hT0
        _ ≤ 2 ^ p * (M.T (D * n) ^ p + 1) := by
            have h2 := Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) p
            nlinarith
  have hKmono : M.T (D * n) ^ p ≤ M.T (K * n) ^ p :=
    Real.rpow_le_rpow hT0 (M.T_mono (by rw [hK]; nlinarith [Nat.zero_le n])) hp0
  have hceil : (2 * (D : ℝ)) ^ p ≤ ⌈(2 * (D : ℝ)) ^ p⌉₊ := Nat.le_ceil _
  have hKreal : (K : ℝ) = ⌈(2 * (D : ℝ)) ^ p⌉₊ + D := by rw [hK]; push_cast; ring
  have hpow : max (M.T n) n ^ p ≤ (2 * (D : ℝ)) ^ p * (M.T (D * n) ^ p + 1) := by
    calc max (M.T n) n ^ p ≤ (D * (M.T (D * n) + 1)) ^ p :=
          Real.rpow_le_rpow (le_max_of_le_left (M.T_nonneg n)) hmax hp0
      _ = (D : ℝ) ^ p * (M.T (D * n) + 1) ^ p := Real.mul_rpow (by linarith) (by linarith)
      _ ≤ (D : ℝ) ^ p * (2 ^ p * (M.T (D * n) ^ p + 1)) :=
          mul_le_mul_of_nonneg_left hT1 (Real.rpow_nonneg (by linarith) _)
      _ = (2 * (D : ℝ)) ^ p * (M.T (D * n) ^ p + 1) := by
          rw [Real.mul_rpow (by norm_num) (by linarith)]; ring
  have hTp0 := Real.rpow_nonneg hT0 p
  have hq0 : (0 : ℝ) ≤ (2 * (D : ℝ)) ^ p := Real.rpow_nonneg (by linarith) _
  rw [hKreal]
  have hD0 : (0 : ℝ) ≤ D := by linarith
  nlinarith

/-- `Emulates` implies `EmulatesLin`. -/
theorem Emulates.emulatesLin {ε : ℝ} (hε : 0 < ε) {β : Type u} [DecidableEq β] {ι : M.A → β}
    {S : CW.RecSMachine.{u, u} β} (h : M.Emulates ε ι S) : M.EmulatesLin ε ι S := by
  refine ⟨h.1, ?_⟩
  have hp : (0 : ℝ) ≤ 1 + ε := by linarith
  obtain ⟨f, g, hf, hg, hS, hff, hgg⟩ :=
    (S.tmspAsymp₁_iff (M.isGrowth_T_rpow hp) M.isGrowth_T).1 h.2
  exact (S.tmspAsymp₁_iff (M.isGrowth_maxT_rpow hp) M.isGrowth_T).2
    ⟨f, g, hf, hg, hS, hff.trans (M.isGrowth_maxT_rpow hp) (M.growthLE₁_T_rpow_maxT_rpow hp), hgg⟩

/-- For a machine with `n ≼ TM_M`, `EmulatesLin` implies `Emulates`: the two forms of Theorem 1.1
agree for such machines. -/
theorem emulates_of_emulatesLin (hlin : GrowthLE (fun n => (n : ℝ)) M.T) {ε : ℝ} (hε : 0 < ε)
    {β : Type u} [DecidableEq β] {ι : M.A → β} {S : CW.RecSMachine.{u, u} β}
    (h : M.EmulatesLin ε ι S) : M.Emulates ε ι S := by
  refine ⟨h.1, ?_⟩
  have hp : (0 : ℝ) ≤ 1 + ε := by linarith
  obtain ⟨f, g, hf, hg, hS, hff, hgg⟩ :=
    (S.tmspAsymp₁_iff (M.isGrowth_maxT_rpow hp) M.isGrowth_T).1 h.2
  have h1 : GrowthLE₁ (fun n => max (M.T n) n ^ (1 + ε)) (fun n => M.T n ^ (1 + ε)) := by
    obtain ⟨C, hC⟩ := M.growthLE_maxT_rpow hlin (show (1 : ℝ) ≤ 1 + ε by linarith)
    refine ⟨C, fun n => ?_⟩
    have h1 := hC n
    have h2 : (0 : ℝ) ≤ C * n := mul_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg n)
    linarith
  exact (S.tmspAsymp₁_iff (M.isGrowth_T_rpow hp) M.isGrowth_T).2
    ⟨f, g, hf, hg, hS, hff.trans (M.isGrowth_T_rpow hp) h1, hgg⟩

end TuringMachine

/-- `Theorem_1_1` implies `Theorem_1_1_lin`. -/
theorem Theorem_1_1.lin (h : Theorem_1_1.{u}) : Theorem_1_1_lin.{u} := by
  intro M ε hε
  obtain ⟨β, _, ι, hι, S, hS⟩ := h M ε hε
  exact ⟨β, inferInstance, ι, hι, S, hS.emulatesLin M hε⟩

namespace TuringMachine

variable (M : TuringMachine.{u})

/-- The area bound of CW23, Section 2: if `S` emulates `M` with exponent `1 + ε`, then there is a
constant `C` with `ar_S(w) ≤ C (max(TM_M(Cn), Cn) + 1)^{2+ε}` for every `w ∈ L_S` with `|w| ≤ n`. -/
theorem Emulates.ar_le {ε : ℝ} (hε : 0 < ε) {β : Type u} [DecidableEq β] {ι : M.A → β}
    {S : CW.RecSMachine.{u, u} β} (h : M.Emulates ε ι S) :
    ∃ C : ℕ, ∀ n w, w ∈ S.language → w.norm ≤ n →
      (S.ar w : ℝ) ≤ C * (max (M.T (C * n)) (C * n) + 1) ^ (2 + ε) := by
  have hp : (0 : ℝ) ≤ 1 + ε := by linarith
  obtain ⟨f, g, hf, hg, hS, ⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩ :=
    (S.tmspAsymp₁_iff (M.isGrowth_T_rpow hp) M.isGrowth_T).1 h.2
  set C := max C₁ C₂ + 1 with hC
  refine ⟨(2 * C + 2) * (2 * C + 1), fun n w hw hn => ?_⟩
  set K := max (M.T (C * n)) (C * n) + 1 with hKdef
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hC1 : (C₁ : ℝ) ≤ C := by rw [hC]; push_cast; linarith [le_max_left (C₁ : ℝ) C₂]
  have hC2 : (C₂ : ℝ) ≤ C := by rw [hC]; push_cast; linarith [le_max_right (C₁ : ℝ) C₂]
  have hC1' : C₁ * n ≤ C * n := Nat.mul_le_mul_right n (by rw [hC]; omega)
  have hC2' : C₂ * n ≤ C * n := Nat.mul_le_mul_right n (by rw [hC]; omega)
  have hK1 : 1 ≤ K := by rw [hKdef]; linarith [le_max_left (M.T (C * n)) (C * n), M.T_nonneg (C * n)]
  have hTK : M.T (C * n) ≤ K := by rw [hKdef]; linarith [le_max_left (M.T (C * n)) (C * n)]
  have hnK : ((C * n : ℕ) : ℝ) ≤ K := by
    rw [hKdef]; push_cast; linarith [le_max_right (M.T (C * n)) (C * n)]
  have hp1 : (1 : ℝ) ≤ 1 + ε := by linarith
  have hKp : K ≤ K ^ (1 + ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hK1 hp1
  have hKp1 : 1 ≤ K ^ (1 + ε) := Real.one_le_rpow hK1 hp
  -- the time bound
  have hf' : f n + 1 ≤ (2 * C + 2) * K ^ (1 + ε) := by
    have h1 := hC₁ n
    have hT : M.T (C₁ * n) ^ (1 + ε) ≤ K ^ (1 + ε) :=
      Real.rpow_le_rpow (M.T_nonneg _) ((M.T_mono hC1').trans hTK) hp
    have hTp0 := Real.rpow_nonneg (M.T_nonneg (C₁ * n)) (1 + ε)
    have hCn : (C₁ : ℝ) * n ≤ K := by
      have : ((C₁ : ℝ) * n) ≤ ((C * n : ℕ) : ℝ) := by push_cast; nlinarith
      linarith
    have hC₁0 : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hT hC₁0, mul_le_mul_of_nonneg_left hT hC0]
  -- the space bound
  have hg' : g n ≤ (2 * C + 1) * K := by
    have h2 := hC₂ n
    have hT : M.T (C₂ * n) ≤ K := (M.T_mono hC2').trans hTK
    have hCn : (C₂ : ℝ) * n ≤ K := by
      have : ((C₂ : ℝ) * n) ≤ ((C * n : ℕ) : ℝ) := by push_cast; nlinarith
      linarith
    have hC₂0 : (0 : ℝ) ≤ C₂ := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hT hC₂0]
  have har := S.ar_le_of_TMSPle hS hw hn
  have hg0 : 0 ≤ g n := hg.2 n
  have hf0 : 0 ≤ f n := hf.2 n
  have hK0 : 0 ≤ K := by linarith
  have hsplit : K ^ (2 + ε) = K ^ (1 + ε) * K := by
    rw [show (2 : ℝ) + ε = (1 + ε) + 1 by ring, Real.rpow_add (by linarith), Real.rpow_one]
  set C' : ℕ := (2 * C + 2) * (2 * C + 1) with hC'
  have hCC' : C ≤ C' := by rw [hC']; nlinarith
  have hKK' : K ≤ max (M.T (C' * n)) (C' * n) + 1 := by
    rw [hKdef]
    have h1 : M.T (C * n) ≤ M.T (C' * n) := M.T_mono (Nat.mul_le_mul_right n hCC')
    have h2 : (C : ℝ) * n ≤ C' * n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hCC') hn0
    linarith [max_le_max h1 h2]
  have hC'0 : (0 : ℝ) ≤ C' := Nat.cast_nonneg _
  calc (S.ar w : ℝ) ≤ (f n + 1) * g n := har
    _ ≤ ((2 * C + 2) * K ^ (1 + ε)) * ((2 * C + 1) * K) :=
        mul_le_mul hf' hg' hg0 (by positivity)
    _ = C' * K ^ (2 + ε) := by rw [hsplit, hC']; push_cast; ring
    _ ≤ C' * (max (M.T (C' * n)) (C' * n) + 1) ^ (2 + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK0 hKK' (by linarith)) hC'0

end TuringMachine

end SMachineEmulation
