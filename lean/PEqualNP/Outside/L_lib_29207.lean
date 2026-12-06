import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_lib_29207_aux

abbrev V := Fin 13
abbrev Domain := V → ℕ

def base : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [4, 5], [5, 11], [6, 12], [0, 1], [1, 8, 9], [1, 2, 9], [1, 2], [3, 4], [5, 6], [0, 6]]

def initial : Domain := fun v =>
  ([7806, 8177, 7155, 8135, 6095, 3999, 8124, 2, 2, 7673, 7143, 6047, 4030] : List ℕ).getD v 0

def narrow (d : Domain) (i : V) (s : ℕ) : Domain :=
  fun v => if v = i then d v &&& s else d v

def closed (d : Domain) (s : ℕ) : Bool := decide (∀ v : V, s.testBit v = true →
  (base.getD v []).any s.testBit = true ∨ ∀ w : V, (d v).testBit w = true → s.testBit w = true)

def good (d : Domain) (p q : ℕ) : Bool := p.testBit 4 && q.testBit 10 &&
  decide (∀ v : V, p.testBit v = true → q.testBit v = false) && closed d p && closed d q

inductive Tree where
  | leaf (p q : ℕ)
  | fork (i : V) (s : ℕ) (left right : Tree)

def check : Tree → Domain → Bool
  | .leaf p q, d => good d p q
  | .fork i s l r, d => check l (narrow d i s) && check r (narrow d i (8191 ^^^ s))

set_option maxRecDepth 10000 in
def cert : Tree :=
(.fork 10 6053
 (.leaf 2138 6053)
 (.fork 9 5049
 (.leaf 5049 3142)
 (.fork 1 2770
 (.leaf 2770 5421)
 (.fork 2 7061
 (.fork 11 7061
 (.leaf 7061 1130)
 (.fork 4 5013
 (.fork 2 5013
 (.leaf 5013 3178)
 (.fork 12 5802
 (.leaf 2389 5802)
 (.fork 3 1739
 (.leaf 6452 1739)
 (.fork 4 669
 (.fork 1 7522
 (.leaf 669 7522)
 (.fork 4 668
 (.leaf 668 7523)
 (.fork 6 8044
 (.leaf 147 8044)
 (.leaf 2772 5419))))
 (.fork 6 2772
 (.leaf 2772 5419)
 (.fork 5 1706
 (.leaf 6485 1706)
 (.fork 10 3809
 (.fork 12 4382
 (.leaf 4382 3809)
 (.fork 5 318
 (.leaf 318 7873)
 (.fork 4 282
 (.leaf 282 7909)
 (.fork 6 3940
 (.leaf 4251 3940)
 (.fork 1 3426
 (.leaf 4765 3426)
 (.fork 3 5450
 (.leaf 2741 5450)
 (.fork 11 3852
 (.leaf 4339 3852)
 (.leaf 2967 5224))))))))
 (.fork 9 6905
 (.leaf 6905 1286)
 (.leaf 2134 6057)))))))))
 (.fork 0 4153
 (.leaf 4153 4038)
 (.fork 1 3394
 (.leaf 4797 3394)
 (.fork 3 1804
 (.leaf 6387 1804)
 (.fork 3 3274
 (.fork 2 4917
 (.leaf 4917 3274)
 (.fork 12 5674
 (.leaf 2517 5674)
 (.fork 6 2772
 (.leaf 2772 5419)
 (.fork 3 1610
 (.leaf 6581 1610)
 (.fork 11 3724
 (.leaf 4467 3724)
 (.fork 6 5224
 (.leaf 2967 5224)
 (.fork 9 5993
 (.leaf 2198 5993)
 (.leaf 2896 5295))))))))
 (.fork 12 5422
 (.fork 9 2769
 (.leaf 2769 5422)
 (.fork 2 2773
 (.fork 12 5418
 (.leaf 2773 5418)
 (.fork 10 4033
 (.leaf 4158 4033)
 (.fork 2 2262
 (.leaf 2262 5929)
 (.fork 6 2780
 (.leaf 2780 5411)
 (.fork 6 6264
 (.leaf 6264 1927)
 (.fork 6 2396
 (.leaf 2396 5795)
 (.fork 5 1322
 (.leaf 6869 1322)
 (.fork 1 5443
 (.fork 5 2748
 (.leaf 2748 5443)
 (.fork 1 7874
 (.leaf 317 7874)
 (.leaf 2259 5932)))
 (.leaf 2162 6029)))))))))
 (.fork 10 3777
 (.fork 12 4414
 (.leaf 4414 3777)
 (.fork 4 26
 (.leaf 26 8165)
 (.fork 5 190
 (.leaf 190 8001)
 (.fork 5 1705
 (.leaf 6486 1705)
 (.fork 5 314
 (.leaf 314 7877)
 (.leaf 2096 6095))))))
 (.fork 6 2780
 (.leaf 2780 5411)
 (.fork 2 2390
 (.leaf 2390 5801)
 (.fork 5 1961
 (.leaf 6230 1961)
 (.fork 5 2096
 (.leaf 2096 6095)
 (.fork 3 1929
 (.leaf 6262 1929)
 (.fork 6 6264
 (.leaf 6264 1927)
 (.fork 6 2396
 (.leaf 2396 5795)
 (.fork 5 1706
 (.leaf 6485 1706)
 (.fork 1 8131
 (.leaf 60 8131)
 (.leaf 2162 6029)))))))))))))
 (.fork 10 3397
 (.fork 12 4794
 (.leaf 4794 3397)
 (.fork 4 26
 (.leaf 26 8165)
 (.fork 5 190
 (.leaf 190 8001)
 (.fork 6 3908
 (.leaf 4283 3908)
 (.fork 3 1999
 (.leaf 6192 1999)
 (.fork 2 1013
 (.leaf 1013 7178)
 (.fork 10 1991
 (.leaf 6200 1991)
 (.fork 11 3975
 (.fork 6 4216
 (.leaf 4216 3975)
 (.leaf 4411 3780))
 (.fork 1 243
 (.leaf 243 7948)
 (.fork 5 1965
 (.leaf 6226 1965)
 (.leaf 2096 6095)))))))))))
 (.fork 9 6905
 (.leaf 6905 1286)
 (.fork 6 2780
 (.leaf 2780 5411)
 (.fork 12 6200
 (.leaf 6200 1991)
 (.fork 1 5794
 (.leaf 2397 5794)
 (.leaf 2387 5804)))))))))))))
 (.fork 4 668
 (.leaf 668 7523)
 (.fork 0 4153
 (.leaf 4153 4038)
 (.fork 1 3394
 (.leaf 4797 3394)
 (.fork 3 1804
 (.leaf 6387 1804)
 (.fork 12 5422
 (.fork 9 2769
 (.leaf 2769 5422)
 (.fork 2 2134
 (.leaf 2134 6057)
 (.fork 3 3786
 (.leaf 4405 3786)
 (.leaf 2166 6025))))
 (.fork 10 3397
 (.fork 12 4794
 (.leaf 4794 3397)
 (.fork 3 1999
 (.leaf 6192 1999)
 (.fork 5 190
 (.leaf 190 8001)
 (.fork 6 3908
 (.leaf 4283 3908)
 (.fork 10 1991
 (.leaf 6200 1991)
 (.fork 11 8069
 (.leaf 122 8069)
 (.fork 4 347
 (.leaf 347 7844)
 (.fork 4 4186
 (.leaf 4186 4005)
 (.fork 2 373
 (.fork 11 7818
 (.leaf 373 7818)
 (.leaf 2064 6127))
 (.fork 9 6121
 (.fork 11 2070
 (.leaf 2070 6121)
 (.leaf 1015 7176))
 (.fork 6 2768
 (.leaf 2768 5423)
 (.fork 11 2967
 (.leaf 2967 5224)
 (.leaf 118 8073)))))))))))))
 (.fork 9 6905
 (.leaf 6905 1286)
 (.fork 2 2134
 (.leaf 2134 6057)
 (.fork 3 3786
 (.leaf 4405 3786)
 (.leaf 2166 6025))))))))))))))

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

end PEqualNP.Outside.L_lib_29207_aux

open PEqualNP.Outside.L_lib_29207_aux

theorem PEqualNP.Outside.L_lib_29207 : (let N : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [4, 5], [5, 11], [6, 12], [0, 1], [1, 8, 9], [1, 2, 9], [1, 2], [3, 4], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 10 ∧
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
  obtain ⟨g, hg, gs, gm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb q 10 hq hcq
  refine ⟨fun i => (f i).val, fun i => (g i).val, congrArg Fin.val hf, congrArg Fin.val hg,
    fun i => ⟨fs i, gs i⟩, ?_⟩
  intro i j e
  change (f i).val = (g j).val at e
  have hn := hne (f i) (fm i)
  rw [e, gm j] at hn
  contradiction
