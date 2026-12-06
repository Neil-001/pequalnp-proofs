import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_lib_29213_aux

abbrev V := Fin 13
abbrev Domain := V → ℕ

def base : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 6], [6, 12], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [0, 6]]

def initial : Domain := fun v =>
  ([8060, 8177, 7155, 8135, 8079, 3999, 8124, 7805, 7419, 7673, 5111, 6119, 4030] : List ℕ).getD v 0

def narrow (d : Domain) (i : V) (s : ℕ) : Domain :=
  fun v => if v = i then d v &&& s else d v

def closed (d : Domain) (s : ℕ) : Bool := decide (∀ v : V, s.testBit v = true →
  (base.getD v []).any s.testBit = true ∨ ∀ w : V, (d v).testBit w = true → s.testBit w = true)

def good (d : Domain) (p q : ℕ) : Bool := p.testBit 4 && q.testBit 7 &&
  decide (∀ v : V, p.testBit v = true → q.testBit v = false) && closed d p && closed d q

inductive Tree where
  | leaf (p q : ℕ)
  | fork (i : V) (s : ℕ) (left right : Tree)

def check : Tree → Domain → Bool
  | .leaf p q, d => good d p q
  | .fork i s l r, d => check l (narrow d i s) && check r (narrow d i (8191 ^^^ s))

set_option maxRecDepth 10000 in
def cert : Tree :=
(.fork 11 8101
 (.leaf 90 8101)
 (.fork 10 6053
 (.leaf 2138 6053)
 (.fork 9 7081
 (.leaf 1110 7081)
 (.fork 8 6569
 (.leaf 1622 6569)
 (.fork 2 5029
 (.leaf 3162 5029)
 (.fork 6 3924
 (.leaf 3924 4267)
 (.fork 7 6313
 (.leaf 1878 6313)
 (.fork 1 3666
 (.leaf 3666 4525)
 (.fork 4 3860
 (.leaf 3860 4331)
 (.fork 1 899
 (.fork 6 7292
 (.leaf 7292 899)
 (.fork 12 7228
 (.leaf 7228 963)
 (.fork 1 898
 (.fork 0 7293
 (.leaf 7293 898)
 (.fork 5 3132
 (.leaf 3132 5059)
 (.fork 12 4270
 (.leaf 3921 4270)
 (.fork 11 4036
 (.leaf 4155 4036)
 (.fork 9 4985
 (.leaf 4985 3206)
 (.leaf 2134 6057))))))
 (.fork 12 8108
 (.leaf 83 8108)
 (.fork 5 3900
 (.leaf 3900 4291)
 (.fork 0 3925
 (.leaf 3925 4266)
 (.leaf 4153 4038)))))))
 (.fork 3 3981
 (.leaf 4210 3981)
 (.fork 5 3892
 (.leaf 3892 4299)
 (.fork 5 170
 (.fork 0 8021
 (.leaf 8021 170)
 (.leaf 4153 4038))
 (.fork 0 3893
 (.leaf 3893 4298)
 (.fork 0 4153
 (.leaf 4153 4038)
 (.fork 12 8110
 (.leaf 81 8110)
 (.leaf 4152 4039)))))))))))))))))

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
      have full : ∀ v : V, Nat.testBit 8191 v = true := by decide
      exact hr _ (narrowFits hf i _ (by simp [Nat.testBit_xor, full, e])) b

theorem walk {M : List (List ℕ)} {x : V → V} {d : Domain}
    (hx : ∀ v : V, (x v).val ∈ M.getD v []) (hd : Fits x d)
    (hb : ∀ v : V, ∀ w ∈ base.getD v [], w ∈ M.getD v [] ∧ w < 13)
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

end PEqualNP.Outside.L_lib_29213_aux

open PEqualNP.Outside.L_lib_29213_aux

theorem PEqualNP.Outside.L_lib_29213 : (let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 6], [6, 12], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [0, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  change ∀ v : ℕ, v < 13 → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card at h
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
  have hb (v : V) (w : ℕ) (hw : w ∈ base.getD v []) : w ∈ M.getD v [] ∧ w < 13 := by
    have hm := (h v v.isLt).1 _ hw
    exact ⟨hm, ((h v v.isLt).2.1 w hm).1⟩
  obtain ⟨f, hf, fs, fm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb p 4 hp hcp
  obtain ⟨g, hg, gs, gm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb q 7 hq hcq
  refine ⟨fun i => (f i).val, fun i => (g i).val, congrArg Fin.val hf, congrArg Fin.val hg,
    fun i => ⟨fs i, gs i⟩, ?_⟩
  intro i j e
  change (f i).val = (g j).val at e
  have hn := hne (f i) (fm i)
  rw [e, gm j] at hn
  contradiction
