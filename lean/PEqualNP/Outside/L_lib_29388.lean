import Mathlib.Data.Tree.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_lib_29388_aux

abbrev V := Fin 17
abbrev Domain := V → ℕ

def base : List (List ℕ) := [[9, 10], [2, 11], [3, 4], [12, 13], [5, 6], [6, 14], [7, 15], [8, 16], [0, 1], [1, 2, 10], [1, 2], [2, 3], [4, 5, 13], [4, 5], [6, 7], [7, 8], [0, 8]]

def initial : Domain := fun v =>
  ([129534, 129017, 131043, 118775, 130959, 114591, 98111, 65151, 130812, 2, 130041, 129011, 16, 122831, 114495, 97919, 65278] : List ℕ).getD v 0

def narrow (d : Domain) (i : V) (s : ℕ) : Domain :=
  fun v => if v = i then d v &&& s else d v

def closed (d : Domain) (s : ℕ) : Bool := (List.finRange 17).all fun v =>
  if s.testBit v then (base.getD v []).any s.testBit || ((d v &&& s) == d v) else true

def good (d : Domain) (p q : ℕ) : Bool := p.testBit 2 && q.testBit 15 &&
  decide (∀ v : V, p.testBit v = true → q.testBit v = false) && closed d p && closed d q

abbrev CertificateTree := BinaryTree ((ℕ × ℕ) ⊕ (V × ℕ))

def leaf (p q : ℕ) : CertificateTree := .node (.inl (p,q)) .nil .nil

def fork (i : V) (s : ℕ) (l r : CertificateTree) : CertificateTree := .node (.inr (i,s)) l r

def check : CertificateTree → Domain → Bool
  | .nil, _ => false
  | .node (.inl (p,q)) _ _, d => good d p q
  | .node (.inr (i,s)) l r, d => check l (narrow d i s) && check r (narrow d i (131071 ^^^ s))

set_option maxRecDepth 10000 in
def cert : CertificateTree :=
(fork 14 64810
 (leaf 66261 64810)
 (fork 13 48586
 (leaf 82485 48586)
 (fork 11 56818
 (fork 13 74253
 (leaf 74253 56818)
 (fork 11 40306
 (leaf 90765 40306)
 (fork 6 79485
 (leaf 79485 51586)
 (fork 5 79421
 (leaf 79421 51650)
 (fork 5 48426
 (leaf 82645 48426)
 (leaf 66229 64842))))))
 (fork 5 48426
 (leaf 82645 48426)
 (fork 4 87701
 (leaf 87701 43370)
 (fork 2 87781
 (leaf 87781 43290)
 (fork 10 120545
 (fork 4 10526
 (leaf 10526 120545)
 (fork 2 2310
 (leaf 2310 128761)
 (fork 1 54770
 (fork 13 76301
 (leaf 76301 54770)
 (leaf 66229 64842))
 (fork 7 21740
 (leaf 21740 109331)
 (fork 6 71253
 (leaf 71253 59818)
 (fork 10 104081
 (leaf 26990 104081)
 (fork 3 52554
 (leaf 78517 52554)
 (fork 11 43858
 (leaf 87213 43858)
 (fork 14 29244
 (leaf 29244 101827)
 (fork 6 24684
 (leaf 24684 106387)
 (fork 10 128681
 (leaf 2390 128681)
 (fork 16 96958
 (leaf 96958 34113)
 (fork 7 31422
 (leaf 31422 99649)
 (fork 5 15167
 (leaf 15167 115904)
 (fork 13 11023
 (leaf 11023 120048)
 (fork 0 127145
 (leaf 3926 127145)
 (fork 15 110161
 (leaf 20910 110161)
 (fork 14 23343
 (leaf 23343 107728)
 (leaf 88366 42705)))))))))))))))))))
 (fork 1 54770
 (fork 13 76301
 (leaf 76301 54770)
 (leaf 66229 64842))
 (fork 6 71253
 (leaf 71253 59818)
 (fork 3 52554
 (leaf 78517 52554)
 (fork 11 43858
 (leaf 87213 43858)
 (fork 7 29436
 (leaf 29436 101635)
 (fork 14 29244
 (leaf 29244 101827)
 (fork 6 28796
 (leaf 28796 102275)
 (fork 0 127145
 (leaf 3926 127145)
 (fork 16 127144
 (leaf 3927 127144)
 (fork 5 12860
 (leaf 12860 118211)
 (fork 8 37360
 (leaf 93711 37360)
 (fork 10 130601
 (fork 15 130601
 (leaf 470 130601)
 (fork 6 342
 (leaf 342 130729)
 (leaf 2132 128939)))
 (fork 16 88750
 (leaf 88750 42321)
 (fork 14 64299
 (leaf 66772 64299)
 (fork 11 35587
 (leaf 95484 35587)
 (fork 13 8717
 (leaf 8717 122354)
 (fork 15 109650
 (leaf 21421 109650)
 (fork 13 64842
 (leaf 66229 64842)
 (fork 7 3285
 (fork 1 127786
 (leaf 3285 127786)
 (leaf 97532 33539))
 (fork 7 20654
 (leaf 20654 110417)
 (leaf 69463 61608))))))))))))))))))))))))))))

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
        have full : ∀ v : V, Nat.testBit 131071 v = true := by decide
        exact hr _ (narrowFits hf i _ (by simp [Nat.testBit_xor, full, e])) hright

set_option maxHeartbeats 2000000 in
theorem walk {M : List (List ℕ)} {x : V → V} {d : Domain}
    (hx : ∀ v : V, (x v).val ∈ M.getD v []) (hd : Fits x d)
    (hb : ∀ v : V, ∀ w ∈ base.getD v [], w ∈ M.getD v [] ∧ w < 17)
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

end PEqualNP.Outside.L_lib_29388_aux

open PEqualNP.Outside.L_lib_29388_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_29388 : (let N : List (List ℕ) := [[9, 10], [2, 11], [3, 4], [12, 13], [5, 6], [6, 14], [7, 15], [8, 16], [0, 1], [1, 2, 10], [1, 2], [2, 3], [4, 5, 13], [4, 5], [6, 7], [7, 8], [0, 8]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  change ∀ v : ℕ, v < 17 → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card at h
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
  have hb (v : V) (w : ℕ) (hw : w ∈ base.getD v []) : w ∈ M.getD v [] ∧ w < 17 := by
    have hm := (h v v.isLt).1 _ hw
    exact ⟨hm, ((h v v.isLt).2.1 w hm).1⟩
  obtain ⟨f, hf, fs, fm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb p 2 hp hcp
  obtain ⟨g, hg, gs, gm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb q 15 hq hcq
  refine ⟨fun i => (f i).val, fun i => (g i).val, congrArg Fin.val hf, congrArg Fin.val hg,
    fun i => ⟨fs i, gs i⟩, ?_⟩
  intro i j e
  change (f i).val = (g j).val at e
  have hn := hne (f i) (fm i)
  rw [e, gm j] at hn
  contradiction
