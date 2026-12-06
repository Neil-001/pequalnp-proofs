import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_lib_29174_aux

abbrev V := Fin 14
abbrev Domain := V → ℕ

def base : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 6], [6, 12], [0, 13], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [0, 6], [0, 1]]

def initial : Domain := fun v =>
  ([16252, 15353, 16355, 14311, 16271, 12191, 8126, 15997, 15611, 15865, 15347, 14287, 12222, 8188] : List ℕ).getD v 0

def narrow (d : Domain) (i : V) (s : ℕ) : Domain :=
  fun v => if v = i then d v &&& s else d v

def closed (d : Domain) (s : ℕ) : Bool := decide (∀ v : V, s.testBit v = true →
  (base.getD v []).any s.testBit = true ∨ ∀ w : V, (d v).testBit w = true → s.testBit w = true)

def good (d : Domain) (p q : ℕ) : Bool := p.testBit 2 && q.testBit 5 &&
  decide (∀ v : V, p.testBit v = true → q.testBit v = false) && closed d p && closed d q

inductive Tree where
  | leaf (p q : ℕ)
  | fork (i : V) (s : ℕ) (left right : Tree)

def check : Tree → Domain → Bool
  | .leaf p q, d => good d p q
  | .fork i s l r, d => check l (narrow d i s) && check r (narrow d i (16383 ^^^ s))

set_option maxRecDepth 10000 in
def cert : Tree :=
(.fork 9 8105
 (.leaf 8278 8105)
 (.fork 12 15914
 (.leaf 469 15914)
 (.fork 8 7593
 (.leaf 8790 7593)
 (.fork 5 11818
 (.leaf 4565 11818)
 (.fork 4 5013
 (.leaf 5013 11370)
 (.fork 7 7337
 (.leaf 9046 7337)
 (.fork 13 9172
 (.leaf 9172 7211)
 (.fork 9 13281
 (.fork 4 3102
 (.leaf 3102 13281)
 (.fork 6 7786
 (.leaf 8597 7786)
 (.leaf 468 15915)))
 (.fork 11 11342
 (.leaf 11342 5041)
 (.fork 2 7045
 (.leaf 7045 9338)
 (.fork 2 9286
 (.leaf 9286 7097)
 (.fork 6 980
 (.leaf 980 15403)
 (.fork 10 9330
 (.leaf 7053 9330)
 (.fork 0 7209
 (.leaf 9174 7209)
 (.fork 3 9294
 (.leaf 9294 7089)
 (.fork 4 3100
 (.fork 1 13283
 (.leaf 3100 13283)
 (.fork 4 2076
 (.fork 10 14307
 (.leaf 2076 14307)
 (.fork 3 5005
 (.leaf 5005 11378)
 (.fork 4 28
 (.leaf 28 16355)
 (.leaf 2068 14315))))
 (.fork 13 14440
 (.leaf 1943 14440)
 (.fork 1 15339
 (.leaf 1044 15339)
 (.leaf 8077 8306)))))
 (.fork 6 7272
 (.leaf 9111 7272)
 (.fork 4 919
 (.leaf 919 15464)
 (.leaf 8597 7786)))))))))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certified : check cert initial = true := by decide +kernel

def Fits (x : V → V) (d : Domain) := ∀ v, (d v).testBit (x v) = true

theorem narrowFits {x : V → V} {d : Domain} (h : Fits x d) (i : V) (s : ℕ)
    (hs : s.testBit (x i) = true) : Fits x (narrow d i s) := by
  intro v
  by_cases e : v = i
  · subst v
    simp [narrow, Nat.testBit_and, h i, hs]
  · simpa [narrow, e] using h v

theorem extract (x : V → V) (t : Tree) (d : Domain) (hf : Fits x d) (hc : check t d = true) :
    ∃ d' p q, Fits x d' ∧ good d' p q = true := by
  induction t generalizing d with
  | leaf p q => exact ⟨d, p, q, hf, hc⟩
  | fork i s l r hl hr =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hc
    cases e : s.testBit (x i) with
    | true => exact hl _ (narrowFits hf i s e) a
    | false =>
      have full : ∀ v : V, Nat.testBit 16383 v = true := by decide
      exact hr _ (narrowFits hf i _ (by simp [Nat.testBit_xor, full, e])) b

theorem walk {M : List (List ℕ)} {x : V → V} {d : Domain}
    (hx : ∀ v : V, (x v).val ∈ M.getD v []) (hd : Fits x d)
    (hb : ∀ v : V, ∀ w ∈ base.getD v [], w ∈ M.getD v [] ∧ w < 14)
    (s : ℕ) (a : V) (ha : s.testBit a = true) (hc : closed d s = true) :
    ∃ f : ℕ → V, f 0 = a ∧ (∀ i, (f (i+1)).val ∈ M.getD (f i) []) ∧
      ∀ i, s.testBit (f i) = true := by
  let T := {v : V // s.testBit v = true}
  have next (v : T) : ∃ w : T, w.val.val ∈ M.getD v.val [] := by
    rcases of_decide_eq_true hc v.val v.property with h | h
    · obtain ⟨w, hw, hs⟩ := List.any_eq_true.mp h
      obtain ⟨hm, hlt⟩ := hb _ _ hw
      exact ⟨⟨⟨w, hlt⟩, hs⟩, hm⟩
    · exact ⟨⟨x v.val, h _ (hd _)⟩, hx _⟩
  let f : ℕ → T := Nat.rec ⟨a, ha⟩ (fun _ v => (next v).choose)
  exact ⟨fun i => (f i).val, rfl, fun i => (next (f i)).choose_spec, fun i => (f i).property⟩

end PEqualNP.Outside.L_lib_29174_aux

open PEqualNP.Outside.L_lib_29174_aux

theorem PEqualNP.Outside.L_lib_29174 : (let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 6], [6, 12], [0, 13], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  change ∀ v : ℕ, v < 14 → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card at h
  have initialOK : ∀ v w : V, (base.getD v []).toFinset.card ≤ 2 → w ≠ v → w.val ∉ base.getD v [] → (initial v).testBit w = true := by
    decide +kernel
  have extra (v : V) : ∃ w : V, w.val ∈ M.getD v [] ∧ (initial v).testBit w = true := by
    obtain ⟨_, hb, hc⟩ := h v v.isLt
    by_cases small : (base.getD v []).toFinset.card ≤ 2
    case neg =>
      have known : ∀ u : V, ¬ (base.getD u []).toFinset.card ≤ 2 →
          ∃ w : V, w.val ∈ base.getD u [] ∧ (initial u).testBit w = true := by decide +kernel
      obtain ⟨w, mem, ok⟩ := known v small
      exact ⟨w, (h v v.isLt).1 _ mem, ok⟩
    have ex : ∃ w ∈ M.getD v [], w ∉ base.getD v [] := by
      by_contra! hn
      have sub : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
        intro w hw
        exact List.mem_toFinset.mpr (hn w (List.mem_toFinset.mp hw))
      have := Finset.card_le_card sub
      omega
    obtain ⟨w, hw, hn⟩ := ex
    obtain ⟨hlt, hne⟩ := hb _ hw
    exact ⟨⟨w, hlt⟩, hw, initialOK v _ small (fun e => hne (congrArg Fin.val e)) hn⟩
  let x := fun v => (extra v).choose
  obtain ⟨d, p, q, hd, hg⟩ := extract x cert initial (fun v => (extra v).choose_spec.2) certified
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨hp,hq⟩,hne⟩,hcp⟩,hcq⟩ := hg
  have hb (v : V) (w : ℕ) (hw : w ∈ base.getD v []) : w ∈ M.getD v [] ∧ w < 14 := by
    have hm := (h v v.isLt).1 _ hw
    exact ⟨hm, ((h v v.isLt).2.1 w hm).1⟩
  obtain ⟨f, hf, fs, fm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb p 2 hp hcp
  obtain ⟨g, hg, gs, gm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb q 5 hq hcq
  refine ⟨fun i => (f i).val, fun i => (g i).val, congrArg Fin.val hf, congrArg Fin.val hg,
    fun i => ⟨fs i, gs i⟩, ?_⟩
  intro i j e
  change (f i).val = (g j).val at e
  have hn := hne (f i) (fm i)
  rw [e, gm j] at hn
  contradiction
