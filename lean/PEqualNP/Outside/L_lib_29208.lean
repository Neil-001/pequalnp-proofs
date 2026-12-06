import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_lib_29208_aux

abbrev V := Fin 13
abbrev Domain := V → ℕ

def base : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [4, 11], [5, 6], [0, 6], [0, 12], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [0, 1]]

def initial : Domain := fun v =>
  ([7806, 8177, 7155, 6119, 8079, 8094, 4030, 2, 2, 7673, 7143, 6095, 4092] : List ℕ).getD v 0

def narrow (d : Domain) (i : V) (s : ℕ) : Domain :=
  fun v => if v = i then d v &&& s else d v

def closed (d : Domain) (s : ℕ) : Bool := decide (∀ v : V, s.testBit v = true →
  (base.getD v []).any s.testBit = true ∨ ∀ w : V, (d v).testBit w = true → s.testBit w = true)

def good (d : Domain) (p q : ℕ) : Bool := p.testBit 2 && q.testBit 11 &&
  decide (∀ v : V, p.testBit v = true → q.testBit v = false) && closed d p && closed d q

inductive Tree where
  | leaf (p q : ℕ)
  | fork (i : V) (s : ℕ) (left right : Tree)

def check : Tree → Domain → Bool
  | .leaf p q, d => good d p q
  | .fork i s l r, d => check l (narrow d i s) && check r (narrow d i (8191 ^^^ s))

set_option maxRecDepth 10000 in
def cert : Tree :=
(.fork 11 6986
 (.leaf 1205 6986)
 (.fork 5 6954
 (.leaf 1237 6954)
 (.fork 4 1941
 (.leaf 1941 6250)
 (.fork 10 2021
 (.leaf 2021 6170)
 (.fork 2 997
 (.leaf 997 7194)
 (.fork 9 2985
 (.leaf 5206 2985)
 (.fork 12 5844
 (.leaf 5844 2347)
 (.fork 6 1748
 (.leaf 1748 6443)
 (.fork 5 3120
 (.fork 3 5071
 (.leaf 5071 3120)
 (.fork 1 6994
 (.leaf 1197 6994)
 (.fork 11 7115
 (.leaf 1076 7115)
 (.fork 2 5063
 (.leaf 5063 3128)
 (.fork 6 348
 (.leaf 348 7843)
 (.fork 6 2144
 (.fork 4 6047
 (.leaf 6047 2144)
 (.leaf 6127 2064))
 (.fork 0 6185
 (.leaf 2006 6185)
 (.fork 5 7842
 (.fork 1 7842
 (.leaf 349 7842)
 (.leaf 1068 7123))
 (.fork 10 6087
 (.leaf 6087 2104)
 (.fork 9 8097
 (.leaf 94 8097)
 (.fork 3 1038
 (.leaf 1038 7153)
 (.fork 12 8016
 (.leaf 175 8016)
 (.fork 1 7890
 (.leaf 301 7890)
 (.fork 12 4188
 (.leaf 4188 4003)
 (.fork 4 927
 (.leaf 927 7264)
 (.fork 9 8081
 (.leaf 110 8081)
 (.fork 11 8129
 (.leaf 62 8129)
 (.fork 4 4126
 (.leaf 4126 4065)
 (.leaf 5103 3088)))))))))))))))))))
 (.fork 5 6826
 (.leaf 1365 6826)
 (.fork 11 8131
 (.fork 1 8131
 (.leaf 60 8131)
 (.fork 11 7115
 (.leaf 1076 7115)
 (.fork 2 5111
 (.leaf 5111 3080)
 (.fork 3 1933
 (.leaf 1933 6258)
 (.fork 3 4142
 (.fork 9 4049
 (.leaf 4142 4049)
 (.fork 3 46
 (.leaf 46 8145)
 (.fork 6 3954
 (.leaf 4237 3954)
 (.leaf 1118 7073))))
 (.fork 9 4017
 (.leaf 4174 4017)
 (.fork 10 8129
 (.leaf 62 8129)
 (.leaf 1030 7161))))))))
 (.fork 3 174
 (.leaf 174 8017)
 (.fork 1 6386
 (.fork 3 1805
 (.leaf 1805 6386)
 (.fork 9 4017
 (.leaf 4174 4017)
 (.fork 4 1054
 (.leaf 1054 7137)
 (.fork 4 3088
 (.leaf 5103 3088)
 (.leaf 5269 2922)))))
 (.fork 6 2168
 (.fork 10 6023
 (.leaf 6023 2168)
 (.fork 6 2160
 (.fork 3 6031
 (.leaf 6031 2160)
 (.fork 4 5023
 (.leaf 5023 3168)
 (.leaf 5103 3088)))
 (.leaf 92 8099)))
 (.fork 6 1364
 (.leaf 1364 6827)
 (.fork 0 6185
 (.leaf 2006 6185)
 (.fork 2 4102
 (.fork 9 4089
 (.leaf 4102 4089)
 (.leaf 1110 7081))
 (.fork 10 5253
 (.leaf 5253 2938)
 (.fork 10 1030
 (.fork 9 7161
 (.leaf 1030 7161)
 (.fork 12 6264
 (.leaf 1927 6264)
 (.leaf 5460 2731)))
 (.fork 9 8097
 (.leaf 94 8097)
 (.fork 3 5390
 (.leaf 5390 2801)
 (.fork 1 7442
 (.fork 4 7442
 (.leaf 749 7442)
 (.leaf 28 8163))
 (.fork 12 4444
 (.leaf 4444 3747)
 (.fork 3 911
 (.leaf 911 7280)
 (.fork 9 8113
 (.leaf 78 8113)
 (.fork 4 4126
 (.leaf 4126 4065)
 (.leaf 5103 3088)))))))))))))))))))))))))))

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

end PEqualNP.Outside.L_lib_29208_aux

open PEqualNP.Outside.L_lib_29208_aux

theorem PEqualNP.Outside.L_lib_29208 : (let N : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [4, 11], [5, 6], [0, 6], [0, 12], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 11 ∧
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
  obtain ⟨f, hf, fs, fm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb p 2 hp hcp
  obtain ⟨g, hg, gs, gm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb q 11 hq hcq
  refine ⟨fun i => (f i).val, fun i => (g i).val, congrArg Fin.val hf, congrArg Fin.val hg,
    fun i => ⟨fs i, gs i⟩, ?_⟩
  intro i j e
  change (f i).val = (g j).val at e
  have hn := hne (f i) (fm i)
  rw [e, gm j] at hn
  contradiction
