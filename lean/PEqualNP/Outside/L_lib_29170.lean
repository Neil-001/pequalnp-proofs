import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_lib_29170_aux

abbrev V := Fin 14
abbrev Domain := V → ℕ

def base : List (List ℕ) := [[2, 4], [0, 7], [4, 10], [1, 6], [5, 11], [3, 13], [0, 1], [0, 8], [2, 9], [0, 2], [4, 5], [5, 12], [3, 5], [3, 6]]

def initial : Domain := fun v =>
  ([16362, 16252, 15339, 16309, 14287, 8151, 16316, 15998, 15611, 15866, 15311, 10207, 12247, 8119] : List ℕ).getD v 0

def narrow (d : Domain) (i : V) (s : ℕ) : Domain :=
  fun v => if v = i then d v &&& s else d v

def closed (d : Domain) (s : ℕ) : Bool := decide (∀ v : V, s.testBit v = true →
  (base.getD v []).any s.testBit = true ∨ ∀ w : V, (d v).testBit w = true → s.testBit w = true)

def good (d : Domain) (p q : ℕ) : Bool := p.testBit 1 && q.testBit 3 &&
  decide (∀ v : V, p.testBit v = true → q.testBit v = false) && closed d p && closed d q

inductive Tree where
  | leaf (p q : ℕ)
  | fork (i : V) (s : ℕ) (left right : Tree)

def check : Tree → Domain → Bool
  | .leaf p q, d => good d p q
  | .fork i s l r, d => check l (narrow d i s) && check r (narrow d i (16383 ^^^ s))

set_option maxRecDepth 10000 in
def cert : Tree :=
(.fork 13 10150
 (.leaf 10150 6233)
 (.fork 5 1958
 (.leaf 1958 14425)
 (.fork 10 1926
 (.leaf 1926 14457)
 (.fork 3 6681
 (.leaf 9702 6681)
 (.fork 12 6739
 (.leaf 6739 9644)
 (.fork 11 2643
 (.leaf 2643 13740)
 (.fork 4 723
 (.fork 3 15660
 (.leaf 723 15660)
 (.fork 4 595
 (.leaf 595 15788)
 (.fork 6 16236
 (.leaf 147 16236)
 (.fork 1 16230
 (.leaf 16230 153)
 (.fork 0 15977
 (.leaf 406 15977)
 (.fork 9 7064
 (.leaf 9319 7064)
 (.fork 2 7052
 (.leaf 9331 7052)
 (.fork 8 7576
 (.leaf 8807 7576)
 (.fork 0 771
 (.fork 7 15612
 (.leaf 771 15612)
 (.fork 0 3
 (.leaf 3 16380)
 (.fork 8 15721
 (.leaf 662 15721)
 (.leaf 386 15997))))
 (.fork 6 16252
 (.leaf 131 16252)
 (.fork 10 8076
 (.leaf 8307 8076)
 (.fork 10 10188
 (.fork 5 6195
 (.leaf 6195 10188)
 (.fork 10 16268
 (.leaf 115 16268)
 (.leaf 14387 1996)))
 (.fork 7 14584
 (.leaf 1799 14584)
 (.fork 9 15352
 (.leaf 1031 15352)
 (.fork 2 14445
 (.leaf 1938 14445)
 (.leaf 390 15993))))))))))))))))
 (.fork 2 902
 (.leaf 902 15481)
 (.fork 0 8809
 (.fork 12 7574
 (.leaf 7574 8809)
 (.fork 3 1964
 (.leaf 14419 1964)
 (.leaf 8183 8200)))
 (.fork 0 899
 (.fork 6 15484
 (.leaf 899 15484)
 (.fork 3 15420
 (.leaf 963 15420)
 (.fork 9 7064
 (.leaf 9319 7064)
 (.fork 10 8076
 (.leaf 8307 8076)
 (.fork 8 6584
 (.leaf 9799 6584)
 (.fork 10 10188
 (.fork 5 6195
 (.leaf 6195 10188)
 (.fork 2 15244
 (.leaf 1139 15244)
 (.fork 10 16268
 (.leaf 115 16268)
 (.leaf 14387 1996))))
 (.fork 9 15352
 (.leaf 1031 15352)
 (.fork 1 14450
 (.leaf 14450 1933)
 (.fork 9 898
 (.leaf 898 15485)
 (.fork 2 8295
 (.leaf 8295 8088)
 (.leaf 9331 7052)))))))))))
 (.fork 0 6243
 (.fork 5 6243
 (.fork 3 10140
 (.fork 4 10140
 (.leaf 6243 10140)
 (.fork 0 10857
 (.fork 12 5526
 (.leaf 5526 10857)
 (.fork 3 6044
 (.leaf 10339 6044)
 (.leaf 8183 8200)))
 (.fork 5 4195
 (.leaf 4195 12188)
 (.leaf 3494 12889))))
 (.leaf 16343 40))
 (.leaf 438 15945))
 (.fork 13 14742
 (.fork 12 14742
 (.leaf 14742 1641)
 (.fork 10 7235
 (.fork 3 9148
 (.leaf 7235 9148)
 (.fork 10 7689
 (.leaf 8694 7689)
 (.leaf 14774 1609)))
 (.fork 3 10124
 (.leaf 6259 10124)
 (.leaf 8151 8232))))
 (.fork 6 7132
 (.leaf 9251 7132)
 (.fork 12 6550
 (.leaf 6550 9833)
 (.fork 3 956
 (.fork 10 15427
 (.leaf 15427 956)
 (.fork 3 10124
 (.leaf 6259 10124)
 (.leaf 16343 40)))
 (.fork 11 2454
 (.leaf 2454 13929)
 (.fork 3 8200
 (.leaf 8183 8200)
 (.fork 10 7689
 (.leaf 8694 7689)
 (.fork 5 6582
 (.leaf 6582 9801)
 (.fork 2 5095
 (.leaf 5095 11288)
 (.fork 9 9186
 (.leaf 9186 7197)
 (.fork 10 16268
 (.leaf 115 16268)
 (.fork 4 8662
 (.leaf 8662 7721)
 (.fork 2 10726
 (.leaf 10726 5657)
 (.fork 8 10722
 (.leaf 10722 5661)
 (.fork 12 14419
 (.leaf 14419 1964)
 (.fork 9 8082
 (.leaf 8082 8301)
 (.fork 6 9196
 (.leaf 7187 9196)
 (.leaf 8243 8140)))))))))))))))))))))))))))))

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

end PEqualNP.Outside.L_lib_29170_aux

open PEqualNP.Outside.L_lib_29170_aux

theorem PEqualNP.Outside.L_lib_29170 : (let N : List (List ℕ) := [[2, 4], [0, 7], [4, 10], [1, 6], [5, 11], [3, 13], [0, 1], [0, 8], [2, 9], [0, 2], [4, 5], [5, 12], [3, 5], [3, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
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
  obtain ⟨f, hf, fs, fm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb p 1 hp hcp
  obtain ⟨g, hg, gs, gm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb q 3 hq hcq
  refine ⟨fun i => (f i).val, fun i => (g i).val, congrArg Fin.val hf, congrArg Fin.val hg,
    fun i => ⟨fs i, gs i⟩, ?_⟩
  intro i j e
  change (f i).val = (g j).val at e
  have hn := hne (f i) (fm i)
  rw [e, gm j] at hn
  contradiction
