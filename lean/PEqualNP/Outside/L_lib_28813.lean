import Mathlib.Data.Tree.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_lib_28813_aux

abbrev V := Fin 11
abbrev Domain := V → ℕ

def base : List (List ℕ) := [[1, 6], [3, 7], [4, 10], [2, 8], [0, 5], [0, 1], [1, 3], [2, 3], [2, 10], [4, 5], [4, 9]]

def initial : Domain := fun v =>
  ([1980, 1909, 1003, 1779, 1998, 2012, 1973, 1907, 763, 1487, 495] : List ℕ).getD v 0

def narrow (d : Domain) (i : V) (s : ℕ) : Domain :=
  fun v => if v = i then d v &&& s else d v

def closed (d : Domain) (s : ℕ) : Bool := (List.finRange 11).all fun v =>
  if s.testBit v then (base.getD v []).any s.testBit || ((d v &&& s) == d v) else true

def good (d : Domain) (p q : ℕ) : Bool := p.testBit 3 && q.testBit 10 &&
  decide (∀ v : V, p.testBit v = true → q.testBit v = false) && closed d p && closed d q

abbrev CertificateTree := BinaryTree ((ℕ × ℕ) ⊕ (V × ℕ))

def leaf (p q : ℕ) : CertificateTree := .node (.inl (p,q)) .nil .nil

def fork (i : V) (s : ℕ) (l r : CertificateTree) : CertificateTree := .node (.inr (i,s)) l r

def check : CertificateTree → Domain → Bool
  | .nil, _ => false
  | .node (.inl (p,q)) _ _, d => good d p q
  | .node (.inr (i,s)) l r, d => check l (narrow d i s) && check r (narrow d i (2047 ^^^ s))

set_option maxRecDepth 10000 in
def cert : CertificateTree :=
(fork 7 1954
(leaf 93 1954)
(fork 1 1826
(leaf 221 1826)
(fork 8 345
(leaf 345 1702)
(fork 6 1109
(leaf 938 1109)
(fork 3 89
(leaf 89 1958)
(fork 0 1301
(fork 3 746
(leaf 746 1301)
(fork 0 1045
(leaf 1002 1045)
(fork 2 750
(leaf 750 1297)
(fork 7 1778
(leaf 269 1778)
(fork 4 222
(leaf 222 1825)
(fork 4 1552
(leaf 495 1552)
(leaf 284 1763)))))))
(fork 4 158
(fork 6 1889
(leaf 158 1889)
(fork 8 810
(leaf 810 1237)
(leaf 392 1655)))
(fork 2 239
(fork 4 1808
(leaf 239 1808)
(fork 1 1110
(fork 8 937
(leaf 937 1110)
(fork 6 1781
(leaf 266 1781)
(fork 2 175
(leaf 175 1872)
(fork 3 682
(leaf 682 1365)
(fork 0 1717
(leaf 330 1717)
(fork 7 1971
(leaf 76 1971)
(leaf 29 2018)))))))
(leaf 220 1827)))
(fork 2 268
(leaf 268 1779)
(fork 6 1489
(leaf 558 1489)
(fork 5 1888
(leaf 159 1888)
(fork 1 1363
(fork 5 684
(leaf 684 1363)
(fork 9 975
(leaf 975 1072)
(leaf 255 1792)))
(fork 8 394
(leaf 394 1653)
(fork 5 556
(leaf 556 1491)
(fork 4 1296
(leaf 751 1296)
(fork 5 936
(leaf 936 1111)
(fork 9 975
(leaf 975 1072)
(leaf 255 1792))))))))))))))))))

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
        have full : ∀ v : V, Nat.testBit 2047 v = true := by decide
        exact hr _ (narrowFits hf i _ (by simp [Nat.testBit_xor, full, e])) hright

set_option maxHeartbeats 2000000 in
theorem walk {M : List (List ℕ)} {x : V → V} {d : Domain}
    (hx : ∀ v : V, (x v).val ∈ M.getD v []) (hd : Fits x d)
    (hb : ∀ v : V, ∀ w ∈ base.getD v [], w ∈ M.getD v [] ∧ w < 11)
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

end PEqualNP.Outside.L_lib_28813_aux

open PEqualNP.Outside.L_lib_28813_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_28813 : (let N : List (List ℕ) := [[1, 6], [3, 7], [4, 10], [2, 8], [0, 5], [0, 1], [1, 3], [2, 3], [2, 10], [4, 5], [4, 9]]
∀ M : List (List ℕ), M.length = 11 →
  (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  change ∀ v : ℕ, v < 11 → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card at h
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
  have hb (v : V) (w : ℕ) (hw : w ∈ base.getD v []) : w ∈ M.getD v [] ∧ w < 11 := by
    have hm := (h v v.isLt).1 _ hw
    exact ⟨hm, ((h v v.isLt).2.1 w hm).1⟩
  obtain ⟨f, hf, fs, fm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb p 3 hp hcp
  obtain ⟨g, hg, gs, gm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb q 10 hq hcq
  refine ⟨fun i => (f i).val, fun i => (g i).val, congrArg Fin.val hf, congrArg Fin.val hg,
    fun i => ⟨fs i, gs i⟩, ?_⟩
  intro i j e
  change (f i).val = (g j).val at e
  have hn := hne (f i) (fm i)
  rw [e, gm j] at hn
  contradiction
