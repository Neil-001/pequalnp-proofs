import Mathlib.Data.Tree.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_lib_30343_aux

abbrev V := Fin 16
abbrev Domain := V → ℕ

def base : List (List ℕ) := [[3, 8], [5, 13], [5, 6], [4, 11], [1, 12], [6, 7], [7, 14], [0, 15], [3, 9], [4, 10], [3, 4], [1, 4], [1, 5], [2, 5], [0, 7], [0, 3]]

def initial : Domain := fun v =>
  ([65270, 57309, 65435, 63463, 61421, 65311, 48959, 32638, 64759, 63983, 64487, 63469, 61405, 57307, 49022, 32758] : List ℕ).getD v 0

def narrow (d : Domain) (i : V) (s : ℕ) : Domain :=
  fun v => if v = i then d v &&& s else d v

def closed (d : Domain) (s : ℕ) : Bool := (List.finRange 16).all fun v =>
  if s.testBit v then (base.getD v []).any s.testBit || ((d v &&& s) == d v) else true

def good (d : Domain) (p q : ℕ) : Bool := p.testBit 1 && q.testBit 2 &&
  decide (∀ v : V, p.testBit v = true → q.testBit v = false) && closed d p && closed d q

abbrev CertificateTree := BinaryTree ((ℕ × ℕ) ⊕ (V × ℕ))

def leaf (p q : ℕ) : CertificateTree := .node (.inl (p,q)) .nil .nil

def fork (i : V) (s : ℕ) (l r : CertificateTree) : CertificateTree := .node (.inr (i,s)) l r

def check : CertificateTree → Domain → Bool
  | .nil, _ => false
  | .node (.inl (p,q)) _ _, d => good d p q
  | .node (.inr (i,s)) l r, d => check l (narrow d i s) && check r (narrow d i (65535 ^^^ s))

set_option maxRecDepth 10000 in
def cert : CertificateTree :=
(fork 12 30549
(leaf 34986 30549)
(fork 4 26453
(leaf 39082 26453)
(fork 10 26437
(leaf 39098 26437)
(fork 9 25413
(leaf 40122 25413)
(fork 13 44170
(leaf 44170 21365)
(fork 11 36012
(leaf 29523 36012)
(fork 3 38060
(fork 13 27475
(leaf 27475 38060)
(leaf 12290 53245))
(fork 15 40626
(fork 3 24909
(leaf 40626 24909)
(fork 11 26957
(fork 15 38578
(leaf 38578 26957)
(fork 13 26443
(leaf 26443 39092)
(fork 11 53229
(leaf 12306 53229)
(fork 5 22331
(leaf 22331 43204)
(fork 1 22491
(leaf 22491 43044)
(fork 1 34818
(leaf 34818 30717)
(fork 14 60492
(leaf 5043 60492)
(fork 7 6066
(leaf 6066 59469)
(fork 8 49637
(leaf 15898 49637)
(fork 2 48268
(leaf 17267 48268)
(fork 13 12290
(leaf 12290 53245)
(fork 10 55269
(leaf 10266 55269)
(fork 9 54245
(leaf 11290 54245)
(fork 0 53477
(leaf 12058 53477)
(fork 3 55277
(leaf 10258 55277)
(fork 10 28485
(leaf 37050 28485)
(fork 7 20708
(leaf 44827 20708)
(fork 6 44108
(leaf 21427 44108)
(fork 6 4210
(fork 2 61325
(leaf 4210 61325)
(fork 2 47260
(leaf 18275 47260)
(fork 6 4196
(leaf 61339 4196)
(fork 5 10274
(fork 12 55261
(leaf 10274 55261)
(leaf 32938 32597))
(fork 5 37683
(leaf 37683 27852)
(leaf 61403 4132))))))
(fork 5 10274
(fork 12 55261
(leaf 10274 55261)
(leaf 32938 32597))
(fork 5 37683
(leaf 37683 27852)
(leaf 61403 4132))))))))))))))))))))))
(fork 15 39092
(fork 13 26443
(leaf 26443 39092)
(fork 8 49637
(leaf 15898 49637)
(fork 1 18251
(leaf 18251 47284)
(fork 13 8210
(leaf 8210 57325)
(leaf 12290 53245)))))
(fork 11 40108
(fork 13 25427
(leaf 25427 40108)
(leaf 12290 53245))
(fork 8 29011
(fork 13 29011
(leaf 29011 36524)
(fork 8 55797
(leaf 9738 55797)
(fork 0 55541
(leaf 9994 55541)
(fork 10 44674
(leaf 44674 20861)
(fork 2 40604
(leaf 24931 40604)
(fork 14 52812
(leaf 12723 52812)
(fork 5 28979
(leaf 28979 36556)
(fork 7 22772
(leaf 42763 22772)
(fork 7 12722
(leaf 12722 52813)
(fork 8 57669
(leaf 7866 57669)
(fork 6 44620
(leaf 20915 44620)
(fork 1 20947
(leaf 20947 44588)
(fork 1 35850
(leaf 35850 29685)
(fork 6 4210
(fork 2 61325
(leaf 4210 61325)
(fork 6 6260
(leaf 59275 6260)
(fork 10 13826
(leaf 13826 51709)
(fork 7 1698
(fork 12 63837
(leaf 1698 63837)
(fork 5 35882
(leaf 35882 29653)
(fork 4 59741
(leaf 5794 59741)
(fork 5 1570
(leaf 1570 63965)
(leaf 59339 6196)))))
(fork 12 31069
(leaf 34466 31069)
(fork 12 63317
(leaf 2218 63317)
(fork 5 35882
(leaf 35882 29653)
(fork 5 1570
(leaf 1570 63965)
(leaf 59339 6196)))))))))
(fork 10 13826
(leaf 13826 51709)
(fork 7 1698
(fork 12 63837
(leaf 1698 63837)
(fork 5 35882
(leaf 35882 29653)
(fork 4 59741
(leaf 5794 59741)
(fork 5 1570
(leaf 1570 63965)
(leaf 59339 6196)))))
(fork 12 31069
(leaf 34466 31069)
(fork 12 63317
(leaf 2218 63317)
(fork 5 35882
(leaf 35882 29653)
(fork 5 1570
(leaf 1570 63965)
(leaf 59339 6196)))))))))))))))))))))
(fork 15 40612
(fork 13 24923
(fork 10 40612
(leaf 24923 40612)
(fork 13 26435
(leaf 26435 39100)
(leaf 8210 57325)))
(fork 4 51701
(fork 8 51701
(leaf 13834 51701)
(fork 0 51445
(leaf 14090 51445)
(fork 13 12290
(leaf 12290 53245)
(fork 9 43658
(leaf 43658 21877)
(fork 10 54757
(leaf 10778 54757)
(leaf 11778 53757))))))
(leaf 40610 24925)))
(leaf 37042 28493)))))))
(fork 5 7995
(fork 15 57540
(leaf 7995 57540)
(fork 11 27725
(leaf 37810 27725)
(fork 3 25677
(leaf 39858 25677)
(fork 13 24667
(fork 10 40868
(leaf 24667 40868)
(fork 13 26435
(leaf 26435 39100)
(leaf 8210 57325)))
(fork 0 51445
(fork 4 51445
(leaf 14090 51445)
(leaf 40866 24669))
(fork 1 19531
(leaf 19531 46004)
(fork 10 44930
(fork 13 44930
(leaf 44930 20605)
(leaf 12290 53245))
(fork 5 5923
(fork 4 59612
(leaf 5923 59612)
(fork 9 48002
(leaf 48002 17533)
(fork 10 14082
(leaf 14082 51453)
(fork 5 1827
(leaf 1827 63708)
(fork 1 52187
(leaf 52187 13348)
(fork 11 61389
(leaf 4146 61389)
(fork 3 59341
(leaf 6194 59341)
(fork 13 8978
(leaf 8978 56557)
(leaf 12290 53245)))))))))
(fork 8 57797
(leaf 7738 57797)
(fork 10 14082
(leaf 14082 51453)
(fork 1 39066
(leaf 39066 26469)
(fork 2 47260
(leaf 18275 47260)
(fork 12 30813
(leaf 34722 30813)
(fork 5 2090
(leaf 2090 63445)
(leaf 50 65485)))))))))))))))
(fork 1 7963
(fork 15 57572
(leaf 7963 57572)
(fork 11 27725
(leaf 37810 27725)
(fork 3 25677
(leaf 39858 25677)
(fork 1 3083
(leaf 3083 62452)
(fork 0 57573
(leaf 7962 57573)
(fork 5 8228
(leaf 57307 8228)
(fork 13 24667
(fork 10 40868
(leaf 24667 40868)
(fork 1 5890
(leaf 5890 59645)
(leaf 18 65517)))
(fork 8 57829
(fork 1 7706
(leaf 7706 57829)
(fork 7 30452
(leaf 35083 30452)
(fork 0 63221
(leaf 2314 63221)
(fork 10 36738
(leaf 36738 28797)
(fork 8 24901
(leaf 40634 24901)
(fork 13 15898
(leaf 15898 49637)
(fork 8 33154
(leaf 33154 32381)
(fork 2 48796
(leaf 16739 48796)
(fork 14 30324
(leaf 35211 30324)
(fork 9 35714
(leaf 35714 29821)
(fork 6 13940
(leaf 51595 13940)
(fork 0 63733
(leaf 1802 63733)
(fork 12 65372
(fork 14 65372
(leaf 163 65372)
(fork 6 48988
(leaf 16547 48988)
(fork 12 32349
(leaf 33186 32349)
(fork 7 2218
(leaf 2218 63317)
(leaf 418 65117)))))
(fork 14 51242
(leaf 51242 14293)
(leaf 49442 16093)))))))))))))))
(fork 10 44930
(fork 13 44930
(leaf 44930 20605)
(leaf 12290 53245))
(fork 10 14082
(leaf 14082 51453)
(fork 2 47260
(leaf 18275 47260)
(fork 1 6170
(leaf 6170 59365)
(fork 7 30964
(leaf 34571 30964)
(fork 12 63581
(fork 7 1954
(leaf 1954 63581)
(fork 12 30813
(leaf 34722 30813)
(leaf 2218 63317)))
(fork 14 61218
(leaf 61218 4317)
(fork 14 30836
(leaf 34699 30836)
(leaf 51242 14293)))))))))))))))))
(fork 1 35018
(fork 5 30517
(leaf 35018 30517)
(fork 1 34954
(leaf 34954 30581)
(fork 7 14260
(leaf 51275 14260)
(leaf 18634 46901))))
(fork 15 49380
(fork 13 16155
(leaf 16155 49380)
(fork 7 6068
(leaf 59467 6068)
(fork 14 60490
(leaf 60490 5045)
(fork 5 38709
(leaf 26826 38709)
(fork 15 32964
(leaf 32571 32964)
(fork 5 8226
(leaf 8226 57309)
(fork 13 10443
(leaf 10443 55092)
(fork 6 8061
(leaf 57474 8061)
(fork 6 8290
(fork 2 57245
(leaf 8290 57245)
(fork 6 8260
(leaf 57275 8260)
(fork 2 65437
(leaf 98 65437)
(fork 8 26947
(leaf 26947 38588)
(fork 11 48332
(leaf 17203 48332)
(fork 10 22307
(fork 4 43228
(leaf 22307 43228)
(fork 10 18211
(leaf 18211 47324)
(leaf 30467 35068)))
(fork 0 26691
(leaf 26691 38844)
(fork 3 42445
(fork 14 23090
(leaf 23090 42445)
(fork 3 24908
(fork 0 40627
(leaf 40627 24908)
(leaf 40890 24645))
(fork 12 65364
(leaf 171 65364)
(fork 10 61252
(fork 11 61252
(leaf 4283 61252)
(fork 10 59204
(leaf 6331 59204)
(leaf 20259 45276)))
(fork 14 57412
(leaf 8123 57412)
(leaf 19250 46285))))))
(fork 14 20530
(fork 11 45005
(leaf 20530 45005)
(fork 10 42949
(leaf 22586 42949)
(leaf 28419 37116)))
(fork 10 61252
(fork 11 61252
(leaf 4283 61252)
(fork 14 17202
(leaf 17202 48333)
(leaf 8123 57412)))
(fork 14 26378
(fork 0 39157
(leaf 26378 39157)
(fork 14 22842
(leaf 22842 42693)
(fork 8 39413
(leaf 26122 39413)
(leaf 23098 42437))))
(leaf 8123 57412))))))))))))
(fork 7 26762
(leaf 26762 38773)
(leaf 57147 8388)))))))))))
(fork 1 18443
(leaf 18443 47092)
(fork 11 19533
(leaf 46002 19533)
(fork 3 17485
(leaf 48050 17485)
(fork 8 24901
(leaf 40634 24901)
(fork 10 32579
(fork 4 32956
(fork 13 32579
(leaf 32579 32956)
(fork 11 57325
(leaf 8210 57325)
(fork 9 54245
(leaf 11290 54245)
(fork 14 60492
(leaf 5043 60492)
(fork 7 6066
(leaf 6066 59469)
(fork 0 53477
(leaf 12058 53477)
(fork 2 48268
(leaf 17267 48268)
(fork 3 55277
(leaf 10258 55277)
(fork 8 53733
(leaf 11802 53733)
(fork 15 37810
(leaf 37810 27725)
(fork 12 24413
(leaf 41122 24413)
(fork 2 46996
(leaf 18539 46996)
(fork 7 20708
(leaf 44827 20708)
(fork 12 55125
(leaf 10410 55125)
(fork 5 40994
(leaf 40994 24541)
(fork 5 17203
(leaf 17203 48332)
(leaf 61403 4132)))))))))))))))))
(fork 9 45986
(leaf 45986 19549)
(fork 10 47010
(leaf 47010 18525)
(fork 11 28485
(leaf 37050 28485)
(fork 13 25427
(leaf 25427 40108)
(leaf 12290 53245))))))
(fork 12 22621
(leaf 42914 22621)
(fork 2 46996
(leaf 18539 46996)
(fork 4 18525
(leaf 47010 18525)
(fork 9 31555
(fork 13 31555
(leaf 31555 33980)
(leaf 10266 55269))
(fork 15 34724
(fork 13 30811
(leaf 30811 34724)
(fork 0 55541
(leaf 9994 55541)
(fork 10 42882
(leaf 42882 22653)
(fork 7 22772
(leaf 42763 22772)
(fork 5 26147
(leaf 26147 39388)
(fork 9 41858
(leaf 41858 23677)
(fork 5 6196
(leaf 59339 6196)
(fork 12 30941
(leaf 34594 30941)
(fork 7 10146
(leaf 10146 55389)
(leaf 2218 63317))))))))))
(fork 11 20301
(leaf 45234 20301)
(fork 3 18253
(leaf 47282 18253)
(fork 11 40108
(fork 13 25427
(leaf 25427 40108)
(leaf 12290 53245))
(fork 14 60492
(leaf 5043 60492)
(fork 2 44173
(leaf 21362 44173)
(fork 7 6066
(leaf 6066 59469)
(fork 6 44108
(leaf 21427 44108)
(fork 2 60556
(leaf 4979 60556)
(fork 5 54067
(fork 7 11468
(leaf 54067 11468)
(fork 6 48987
(fork 13 48987
(leaf 48987 16548)
(fork 6 40829
(leaf 24706 40829)
(fork 5 17203
(leaf 17203 48332)
(leaf 24770 40765))))
(fork 13 65435
(leaf 65435 100)
(fork 5 17203
(leaf 17203 48332)
(leaf 24770 40765)))))
(fork 5 8226
(leaf 8226 57309)
(leaf 65499 36)))))))))))))))))))))))))))))))))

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
        have full : ∀ v : V, Nat.testBit 65535 v = true := by decide
        exact hr _ (narrowFits hf i _ (by simp [Nat.testBit_xor, full, e])) hright

set_option maxHeartbeats 2000000 in
theorem walk {M : List (List ℕ)} {x : V → V} {d : Domain}
    (hx : ∀ v : V, (x v).val ∈ M.getD v []) (hd : Fits x d)
    (hb : ∀ v : V, ∀ w ∈ base.getD v [], w ∈ M.getD v [] ∧ w < 16)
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

end PEqualNP.Outside.L_lib_30343_aux

open PEqualNP.Outside.L_lib_30343_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_30343 : (let N : List (List ℕ) := [[3, 8], [5, 13], [5, 6], [4, 11], [1, 12], [6, 7], [7, 14], [0, 15], [3, 9], [4, 10], [3, 4], [1, 4], [1, 5], [2, 5], [0, 7], [0, 3]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  change ∀ v : ℕ, v < 16 → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card at h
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
  have hb (v : V) (w : ℕ) (hw : w ∈ base.getD v []) : w ∈ M.getD v [] ∧ w < 16 := by
    have hm := (h v v.isLt).1 _ hw
    exact ⟨hm, ((h v v.isLt).2.1 w hm).1⟩
  obtain ⟨f, hf, fs, fm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb p 1 hp hcp
  obtain ⟨g, hg, gs, gm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb q 2 hq hcq
  refine ⟨fun i => (f i).val, fun i => (g i).val, congrArg Fin.val hf, congrArg Fin.val hg,
    fun i => ⟨fs i, gs i⟩, ?_⟩
  intro i j e
  change (f i).val = (g j).val at e
  have hn := hne (f i) (fm i)
  rw [e, gm j] at hn
  contradiction
