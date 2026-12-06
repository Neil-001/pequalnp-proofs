import Mathlib.Data.Tree.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_lib_30627_aux

abbrev V := Fin 24
abbrev Domain := V → ℕ

def base : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [16, 17], [6, 7], [7, 18], [8, 19], [9, 20], [21, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6, 17], [5, 6], [7, 8], [8, 9], [9, 10], [0, 10, 22], [0, 10], [0, 1]]

def initial : Domain := fun v =>
  ([16771070, 16752637, 16777187, 16744423, 16580591, 16776991, 16514879, 16252543, 15727871, 10485247, 8387582, 2, 16773113, 4, 16760819, 16744399, 32, 16646047, 16514687, 16252159, 15727103, 1, 12581886, 8388604] : List ℕ).getD v 0

def narrow (d : Domain) (i : V) (s : ℕ) : Domain :=
  fun v => if v = i then d v &&& s else d v

def closed (d : Domain) (s : ℕ) : Bool := (List.finRange 24).all fun v =>
  if s.testBit v then (base.getD v []).any s.testBit || ((d v &&& s) == d v) else true

def good (d : Domain) (p q : ℕ) : Bool := p.testBit 10 && q.testBit 19 &&
  decide (∀ v : V, p.testBit v = true → q.testBit v = false) && closed d p && closed d q

abbrev CertificateTree := BinaryTree ((ℕ × ℕ) ⊕ (V × ℕ))

def leaf (p q : ℕ) : CertificateTree := .node (.inl (p,q)) .nil .nil

def fork (i : V) (s : ℕ) (l r : CertificateTree) : CertificateTree := .node (.inr (i,s)) l r

def check : CertificateTree → Domain → Bool
  | .nil, _ => false
  | .node (.inl (p,q)) _ _, d => good d p q
  | .node (.inr (i,s)) l r, d => check l (narrow d i s) && check r (narrow d i (16777215 ^^^ s))

set_option maxRecDepth 10000 in
def cert : CertificateTree :=
(fork 22 15397546
(leaf 1379669 15397546)
(fork 18 7297621
(leaf 9479594 7297621)
(fork 17 7035797
(leaf 9741418 7035797)
(fork 5 11922730
(leaf 11922730 4854485)
(fork 15 11922890
(leaf 11922890 4854325)
(fork 3 11890122
(leaf 11890122 4887093)
(fork 14 11922770
(leaf 11922770 4854445)
(fork 23 11906396
(leaf 11906396 4870819)
(fork 2 7166949
(fork 17 9610266
(leaf 9610266 7166949)
(fork 2 6937317
(leaf 9839898 6937317)
(fork 12 7068409
(leaf 9708806 7068409)
(fork 7 11791610
(leaf 11791610 4985605)
(fork 9 9171706
(leaf 7605509 9171706)
(fork 6 11791482
(leaf 11791482 4985733)
(fork 6 7035477
(leaf 9741738 7035477)
(leaf 9479530 7297685))))))))
(fork 2 9446406
(fork 12 7330809
(leaf 9446406 7330809)
(fork 0 7324665
(leaf 9452550 7324665)
(fork 12 9442305
(fork 22 7334910
(leaf 9442305 7334910)
(fork 8 11009535
(leaf 11009535 5767680)
(fork 18 8911999
(leaf 8911999 7865216)
(fork 7 11009279
(leaf 11009279 5767936)
(fork 2 8403975
(leaf 8403975 8373240)
(fork 9 9434106
(leaf 7343109 9434106)
(fork 6 10747007
(leaf 10747007 6030208)
(fork 17 8561690
(leaf 8561690 8215525)
(fork 19 9433338
(leaf 7343877 9433338)
(fork 12 8393729
(leaf 8393729 8383486)
(fork 7 11577002
(leaf 11577002 5200213)
(leaf 12625066 4152149))))))))))))
(leaf 9782614 6994601))))
(leaf 9774426 7002789)))))))))))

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

theorem extract (x : V → V) (t : CertificateTree) (d : Domain) (hf : Fits x d) (hc : check t d = true) :
    ∃ d' p q, Fits x d' ∧ good d' p q = true := by
  induction t generalizing d with
  | nil => simp [check] at hc
  | node tag l r hl hr =>
    rcases tag with ⟨p,q⟩ | ⟨i,s⟩
    · exact ⟨d,p,q,hf,hc⟩
    · obtain ⟨hleft,hright⟩ := Bool.and_eq_true_iff.mp hc
      cases e : s.testBit (x i) with
      | true => exact hl _ (narrowFits hf i s e) hleft
      | false =>
        have full : ∀ v : V, Nat.testBit 16777215 v = true := by decide
        exact hr _ (narrowFits hf i _ (by simp [Nat.testBit_xor, full, e])) hright

set_option maxHeartbeats 2000000 in
theorem walk {M : List (List ℕ)} {x : V → V} {d : Domain}
    (hx : ∀ v : V, (x v).val ∈ M.getD v []) (hd : Fits x d)
    (hb : ∀ v : V, ∀ w ∈ base.getD v [], w ∈ M.getD v [] ∧ w < 24)
    (s : ℕ) (a : V) (ha : s.testBit a = true) (hc : closed d s = true) :
    ∃ f : ℕ → V, f 0 = a ∧ (∀ i, (f (i+1)).val ∈ M.getD (f i) []) ∧
      ∀ i, s.testBit (f i) = true := by
  unfold closed at hc
  let T := {v : V // s.testBit v = true}
  have next (v : T) : ∃ w : T, w.val.val ∈ M.getD v.val [] := by
    have hv := List.all_eq_true.mp hc v.val (List.mem_finRange _)
    simp only [v.property, ite_true, Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with h | h
    · obtain ⟨w, hw, hs⟩ := List.any_eq_true.mp h
      obtain ⟨hm, hlt⟩ := hb _ _ hw
      exact ⟨⟨⟨w, hlt⟩, hs⟩, hm⟩
    · have hs : (d v.val &&& s).testBit (x v.val) = true := by rw [h]; exact hd _
      rw [Nat.testBit_and, hd _, Bool.true_and] at hs
      exact ⟨⟨x v.val, hs⟩, hx _⟩
  let f : ℕ → T := Nat.rec ⟨a, ha⟩ (fun _ v => (next v).choose)
  exact ⟨fun i => (f i).val, rfl, fun i => (next (f i)).choose_spec, fun i => (f i).property⟩

end PEqualNP.Outside.L_lib_30627_aux

open PEqualNP.Outside.L_lib_30627_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_30627 : (let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [16, 17], [6, 7], [7, 18], [8, 19], [9, 20], [21, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6, 17], [5, 6], [7, 8], [8, 9], [9, 10], [0, 10, 22], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  change ∀ v : ℕ, v < 24 → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card at h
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
  have hb (v : V) (w : ℕ) (hw : w ∈ base.getD v []) : w ∈ M.getD v [] ∧ w < 24 := by
    have hm := (h v v.isLt).1 _ hw
    exact ⟨hm, ((h v v.isLt).2.1 w hm).1⟩
  obtain ⟨f, hf, fs, fm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb p 10 hp hcp
  obtain ⟨g, hg, gs, gm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb q 19 hq hcq
  refine ⟨fun i => (f i).val, fun i => (g i).val, congrArg Fin.val hf, congrArg Fin.val hg,
    fun i => ⟨fs i, gs i⟩, ?_⟩
  intro i j e
  change (f i).val = (g j).val at e
  have hn := hne (f i) (fm i)
  rw [e, gm j] at hn
  contradiction
