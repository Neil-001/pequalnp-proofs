import Mathlib.Data.Tree.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_lib_29757_aux

abbrev V := Fin 15
abbrev Domain := V → ℕ

def base : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 12], [5, 13], [6, 14], [0, 1], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [5, 6], [0, 6]]

def initial : Domain := fun v =>
  ([32382, 31229, 30707, 28647, 24527, 16287, 32700, 2, 32505, 4, 31731, 30695, 28623, 24479, 16318] : List ℕ).getD v 0

def narrow (d : Domain) (i : V) (s : ℕ) : Domain :=
  fun v => if v = i then d v &&& s else d v

def closed (d : Domain) (s : ℕ) : Bool := (List.finRange 15).all fun v =>
  if s.testBit v then (base.getD v []).any s.testBit || ((d v &&& s) == d v) else true

def good (d : Domain) (p q : ℕ) : Bool := p.testBit 1 && q.testBit 11 &&
  decide (∀ v : V, p.testBit v = true → q.testBit v = false) && closed d p && closed d q

abbrev CertificateTree := BinaryTree ((ℕ × ℕ) ⊕ (V × ℕ))

def leaf (p q : ℕ) : CertificateTree := .node (.inl (p,q)) .nil .nil

def fork (i : V) (s : ℕ) (l r : CertificateTree) : CertificateTree := .node (.inr (i,s)) l r

def check : CertificateTree → Domain → Bool
  | .nil, _ => false
  | .node (.inl (p,q)) _ _, d => good d p q
  | .node (.inr (i,s)) l r, d => check l (narrow d i s) && check r (narrow d i (32767 ^^^ s))

set_option maxRecDepth 10000 in
def cert : CertificateTree :=
(fork 13 28053
(leaf 4714 28053)
(fork 11 23973
(leaf 8794 23973)
(fork 4 19861
(leaf 12906 19861)
(fork 12 14026
(leaf 14026 18741)
(fork 10 9970
(leaf 9970 22797)
(fork 14 22186
(leaf 22186 10581)
(fork 3 1739
(leaf 1739 31028)
(fork 5 5802
(leaf 5802 26965)
(fork 2 17895
(fork 13 14872
(leaf 17895 14872)
(fork 4 6680
(leaf 26087 6680)
(fork 11 31653
(leaf 1114 31653)
(fork 11 24037
(leaf 8730 24037)
(fork 6 11604
(leaf 21163 11604)
(fork 2 1415
(fork 6 31352
(leaf 1415 31352)
(leaf 21291 11476))
(fork 10 17667
(fork 6 15100
(leaf 17667 15100)
(fork 10 1283
(leaf 1283 31484)
(leaf 17474 15293)))
(fork 10 5202
(leaf 5202 27565)
(fork 1 8434
(leaf 8434 24333)
(fork 2 16966
(fork 8 15801
(fork 5 15801
(leaf 16966 15801)
(fork 8 28113
(leaf 4654 28113)
(fork 12 21323
(leaf 21323 11444)
(fork 2 582
(leaf 582 32185)
(fork 6 15224
(leaf 17543 15224)
(fork 14 25110
(leaf 25110 7657)
(fork 0 27729
(leaf 5038 27729)
(fork 6 27728
(leaf 5039 27728)
(leaf 21291 11476)))))))))
(fork 5 15416
(leaf 17351 15416)
(fork 12 5071
(fork 14 27696
(leaf 5071 27696)
(fork 14 21290
(leaf 21290 11477)
(fork 12 4939
(leaf 4939 27828)
(fork 8 28145
(leaf 4622 28145)
(fork 5 15289
(leaf 17478 15289)
(fork 0 27761
(leaf 5006 27761)
(fork 1 20494
(leaf 20494 12273)
(fork 1 259
(leaf 259 32508)
(fork 2 1094
(leaf 1094 31673)
(leaf 17414 15353))))))))))
(fork 12 21066
(leaf 21066 11701)
(leaf 25591 7176)))))
(fork 6 14936
(leaf 17831 14936)
(fork 8 23945
(fork 12 23945
(leaf 8822 23945)
(fork 8 28145
(leaf 4622 28145)
(fork 6 27760
(leaf 5007 27760)
(leaf 21291 11476))))
(fork 12 4875
(leaf 4875 27892)
(fork 3 8970
(leaf 8970 23797)
(fork 1 12563
(leaf 12563 20204)
(fork 12 20558
(fork 1 20558
(fork 8 12209
(fork 5 12209
(leaf 20558 12209)
(fork 8 31705
(leaf 1062 31705)
(fork 0 31833
(leaf 934 31833)
(fork 12 4622
(leaf 4622 28145)
(leaf 21066 11701)))))
(fork 12 4622
(leaf 4622 28145)
(leaf 21066 11701)))
(fork 12 21066
(leaf 21066 11701)
(fork 8 28145
(leaf 4622 28145)
(fork 6 27760
(leaf 5007 27760)
(leaf 21291 11476)))))
(leaf 25591 7176)))))))))))))))))
(fork 8 23977
(fork 2 8790
(leaf 8790 23977)
(fork 4 4694
(fork 3 28073
(fork 8 28073
(leaf 4694 28073)
(fork 6 11604
(leaf 21163 11604)
(fork 10 17667
(fork 6 15100
(leaf 17667 15100)
(fork 13 15004
(leaf 17763 15004)
(fork 10 1283
(leaf 1283 31484)
(leaf 17474 15293))))
(fork 10 5714
(leaf 5714 27053)
(fork 13 10776
(leaf 21991 10776)
(fork 11 19429
(leaf 13338 19429)
(fork 11 28069
(leaf 4698 28069)
(fork 1 8434
(leaf 8434 24333)
(fork 0 27689
(fork 3 27689
(leaf 5078 27689)
(leaf 778 31989))
(fork 3 9034
(leaf 9034 23733)
(fork 6 19048
(leaf 13719 19048)
(fork 3 17195
(leaf 17195 15572)
(leaf 29687 3080)))))))))))))
(fork 8 32241
(leaf 526 32241)
(fork 10 30067
(leaf 30067 2700)
(fork 1 29171
(leaf 29171 3596)
(fork 0 31857
(leaf 910 31857)
(fork 14 31792
(leaf 975 31792)
(fork 6 31856
(leaf 911 31856)
(fork 6 11096
(leaf 21671 11096)
(leaf 21291 11476)))))))))
(leaf 29671 3096)))
(fork 6 11604
(leaf 21163 11604)
(fork 10 17667
(fork 6 15100
(leaf 17667 15100)
(fork 13 15004
(leaf 17763 15004)
(fork 2 9111
(leaf 9111 23656)
(fork 10 1283
(leaf 1283 31484)
(leaf 17474 15293)))))
(fork 4 5146
(fork 11 27621
(leaf 5146 27621)
(fork 1 8434
(leaf 8434 24333)
(fork 10 13394
(fork 3 19373
(leaf 13394 19373)
(leaf 8778 23989))
(fork 5 11312
(fork 12 21455
(leaf 21455 11312)
(fork 2 25591
(leaf 25591 7176)
(fork 3 17359
(leaf 17359 15408)
(fork 4 5142
(fork 8 27625
(leaf 5142 27625)
(fork 6 27240
(leaf 5527 27240)
(fork 5 11304
(leaf 21463 11304)
(fork 0 27753
(leaf 5014 27753)
(fork 13 27545
(leaf 5222 27545)
(fork 6 11476
(leaf 21291 11476)
(fork 1 16643
(leaf 16643 16124)
(fork 14 27688
(leaf 5079 27688)
(fork 3 8778
(leaf 8778 23989)
(fork 3 17067
(leaf 17067 15700)
(leaf 29687 3080)))))))))))
(leaf 29671 3096)))))
(fork 0 23593
(fork 2 9174
(leaf 9174 23593)
(fork 6 27224
(leaf 5543 27224)
(fork 13 10776
(leaf 21991 10776)
(fork 0 27737
(fork 5 5030
(leaf 5030 27737)
(fork 3 19561
(leaf 13206 19561)
(fork 0 23601
(leaf 9166 23601)
(fork 3 9034
(leaf 9034 23733)
(fork 8 32241
(leaf 526 32241)
(fork 6 31856
(leaf 911 31856)
(leaf 4651 28116)))))))
(fork 3 9166
(leaf 9166 23601)
(fork 4 5142
(fork 8 27625
(leaf 5142 27625)
(fork 0 27753
(leaf 5014 27753)
(fork 3 17195
(fork 6 15572
(leaf 17195 15572)
(leaf 5015 27752))
(leaf 29687 3080))))
(leaf 29671 3096)))))))
(fork 12 5071
(fork 14 27696
(leaf 5071 27696)
(fork 14 21290
(leaf 21290 11477)
(fork 8 11729
(leaf 21038 11729)
(fork 12 4939
(leaf 4939 27828)
(fork 1 20494
(leaf 20494 12273)
(fork 1 259
(leaf 259 32508)
(fork 0 27761
(leaf 5006 27761)
(fork 2 9302
(leaf 9302 23465)
(fork 6 27768
(leaf 4999 27768)
(fork 6 10964
(leaf 21803 10964)
(fork 3 17327
(leaf 17327 15440)
(fork 2 903
(leaf 903 31864)
(leaf 5126 27641)))))))))))))
(fork 12 21066
(leaf 21066 11701)
(fork 2 25591
(leaf 25591 7176)
(fork 6 27224
(leaf 5543 27224)
(fork 13 10776
(leaf 21991 10776)
(fork 0 27225
(fork 5 5542
(leaf 5542 27225)
(fork 3 25418
(leaf 25418 7349)
(fork 1 16643
(leaf 16643 16124)
(fork 14 21926
(leaf 21926 10841)
(fork 3 975
(leaf 975 31792)
(fork 4 5142
(fork 8 27625
(leaf 5142 27625)
(fork 0 27241
(leaf 5526 27241)
(fork 14 27688
(leaf 5079 27688)
(fork 3 3080
(leaf 29687 3080)
(fork 6 31956
(leaf 811 31956)
(leaf 5015 27752))))))
(leaf 29671 3096)))))))
(fork 1 16643
(leaf 16643 16124)
(fork 4 5142
(fork 8 27625
(fork 3 27625
(leaf 5142 27625)
(fork 8 32241
(leaf 526 32241)
(fork 6 31856
(leaf 911 31856)
(leaf 21291 11476))))
(fork 4 7184
(fork 3 25583
(leaf 25583 7184)
(leaf 29687 3080))
(fork 5 4646
(leaf 4646 28121)
(fork 5 4906
(leaf 4906 27861)
(fork 3 25166
(leaf 25166 7601)
(fork 3 811
(fork 6 31956
(leaf 811 31956)
(fork 3 778
(leaf 778 31989)
(leaf 5015 27752)))
(leaf 29687 3080)))))))
(leaf 29671 3096))))))))))))))
(fork 10 5714
(leaf 5714 27053)
(fork 4 19349
(leaf 13418 19349)
(fork 11 31653
(leaf 1114 31653)
(fork 11 19941
(leaf 12826 19941)
(fork 1 8434
(leaf 8434 24333)
(fork 5 11312
(fork 12 21455
(leaf 21455 11312)
(fork 2 25591
(leaf 25591 7176)
(fork 3 17359
(leaf 17359 15408)
(fork 5 11304
(leaf 21463 11304)
(fork 0 27689
(leaf 5078 27689)
(fork 3 27593
(fork 8 27593
(leaf 5174 27593)
(fork 13 27545
(leaf 5222 27545)
(fork 6 27208
(leaf 5559 27208)
(fork 3 8778
(leaf 8778 23989)
(leaf 29687 3080)))))
(fork 13 31637
(leaf 1130 31637)
(fork 8 27561
(leaf 5206 27561)
(fork 6 15060
(leaf 17707 15060)
(fork 13 13207
(leaf 13207 19560)
(leaf 21479 11288)))))))))))
(fork 14 29482
(leaf 29482 3285)
(fork 12 4939
(leaf 4939 27828)
(fork 0 23593
(fork 2 9174
(leaf 9174 23593)
(fork 3 27689
(fork 0 27689
(leaf 5078 27689)
(fork 8 27561
(leaf 5206 27561)
(fork 6 27224
(leaf 5543 27224)
(fork 13 10776
(leaf 21991 10776)
(fork 3 25162
(leaf 25162 7605)
(fork 8 19945
(leaf 12822 19945)
(fork 3 3080
(leaf 29687 3080)
(fork 5 942
(leaf 942 31825)
(fork 6 31956
(leaf 811 31956)
(leaf 13207 19560))))))))))
(fork 0 31857
(leaf 910 31857)
(fork 14 31792
(leaf 975 31792)
(leaf 21414 11353)))))
(fork 1 16643
(fork 6 16124
(leaf 16643 16124)
(leaf 5039 27728))
(fork 0 28241
(fork 5 4526
(fork 1 4526
(leaf 4526 28241)
(fork 0 27729
(leaf 5038 27729)
(fork 5 4906
(leaf 4906 27861)
(fork 8 28113
(leaf 4654 28113)
(fork 2 9302
(leaf 9302 23465)
(fork 2 5158
(leaf 5158 27609)
(fork 6 31864
(leaf 903 31864)
(leaf 21803 10964))))))))
(fork 6 27348
(leaf 5419 27348)
(fork 3 25418
(leaf 25418 7349)
(fork 13 9111
(fork 2 9111
(leaf 9111 23656)
(fork 13 27541
(leaf 5226 27541)
(fork 12 21574
(fork 8 11193
(leaf 21574 11193)
(fork 0 10809
(leaf 21958 10809)
(fork 3 19945
(leaf 12822 19945)
(leaf 526 32241))))
(fork 3 19560
(fork 6 19560
(leaf 13207 19560)
(fork 3 683
(leaf 683 32084)
(leaf 29687 3080)))
(fork 8 32241
(leaf 526 32241)
(fork 0 31857
(leaf 910 31857)
(fork 6 31856
(leaf 911 31856)
(leaf 5031 27736))))))))
(fork 12 20558
(fork 1 20558
(fork 8 12209
(leaf 20558 12209)
(fork 0 11825
(leaf 20942 11825)
(fork 12 4110
(leaf 4110 28657)
(leaf 21066 11701))))
(fork 12 21066
(leaf 21066 11701)
(fork 8 28145
(leaf 4622 28145)
(fork 0 27761
(leaf 5006 27761)
(fork 14 27696
(leaf 5071 27696)
(fork 2 9302
(leaf 9302 23465)
(fork 6 27768
(leaf 4999 27768)
(fork 3 943
(leaf 943 31824)
(leaf 29687 3080)))))))))
(fork 2 25591
(leaf 25591 7176)
(fork 13 11288
(leaf 21479 11288)
(fork 3 17391
(leaf 17391 15376)
(leaf 29687 3080)))))))))
(fork 5 4906
(leaf 4906 27861)
(fork 3 25418
(leaf 25418 7349)
(fork 5 4142
(fork 1 4142
(leaf 4142 28625)
(fork 8 28113
(leaf 4654 28113)
(fork 2 9302
(leaf 9302 23465)
(fork 2 5158
(leaf 5158 27609)
(fork 6 31864
(leaf 903 31864)
(leaf 21803 10964))))))
(fork 6 27348
(leaf 5419 27348)
(fork 13 9111
(fork 2 9111
(leaf 9111 23656)
(fork 13 27541
(leaf 5226 27541)
(fork 12 21574
(fork 8 11193
(leaf 21574 11193)
(fork 3 19945
(leaf 12822 19945)
(leaf 526 32241)))
(fork 3 19560
(fork 6 19560
(leaf 13207 19560)
(fork 3 683
(leaf 683 32084)
(leaf 29687 3080)))
(fork 8 32241
(leaf 526 32241)
(fork 6 31856
(leaf 911 31856)
(leaf 5031 27736)))))))
(fork 12 20558
(fork 1 20558
(fork 8 12209
(leaf 20558 12209)
(fork 12 4110
(leaf 4110 28657)
(leaf 21066 11701)))
(fork 12 21066
(leaf 21066 11701)
(fork 8 28145
(leaf 4622 28145)
(fork 14 27696
(leaf 5071 27696)
(fork 2 9302
(leaf 9302 23465)
(fork 6 27768
(leaf 4999 27768)
(fork 3 943
(leaf 943 31824)
(leaf 29687 3080))))))))
(fork 2 25591
(leaf 25591 7176)
(fork 13 11288
(leaf 21479 11288)
(fork 3 17391
(leaf 17391 15376)
(leaf 29687 3080))))))))))))))))))))))))))))))))))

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
        have full : ∀ v : V, Nat.testBit 32767 v = true := by decide
        exact hr _ (narrowFits hf i _ (by simp [Nat.testBit_xor, full, e])) hright

set_option maxHeartbeats 2000000 in
theorem walk {M : List (List ℕ)} {x : V → V} {d : Domain}
    (hx : ∀ v : V, (x v).val ∈ M.getD v []) (hd : Fits x d)
    (hb : ∀ v : V, ∀ w ∈ base.getD v [], w ∈ M.getD v [] ∧ w < 15)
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

end PEqualNP.Outside.L_lib_29757_aux

open PEqualNP.Outside.L_lib_29757_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_29757 : (let N : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 12], [5, 13], [6, 14], [0, 1], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  change ∀ v : ℕ, v < 15 → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card at h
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
  have hb (v : V) (w : ℕ) (hw : w ∈ base.getD v []) : w ∈ M.getD v [] ∧ w < 15 := by
    have hm := (h v v.isLt).1 _ hw
    exact ⟨hm, ((h v v.isLt).2.1 w hm).1⟩
  obtain ⟨f, hf, fs, fm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb p 1 hp hcp
  obtain ⟨g, hg, gs, gm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb q 11 hq hcq
  refine ⟨fun i => (f i).val, fun i => (g i).val, congrArg Fin.val hf, congrArg Fin.val hg,
    fun i => ⟨fs i, gs i⟩, ?_⟩
  intro i j e
  change (f i).val = (g j).val at e
  have hn := hne (f i) (fm i)
  rw [e, gm j] at hn
  contradiction
