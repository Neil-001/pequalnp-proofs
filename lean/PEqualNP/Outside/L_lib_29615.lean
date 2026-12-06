import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.L_lib_29615_aux

abbrev Cl := Finset (ℕ × Bool)
abbrev Rows := Finset (Fin 390)

def graph := (List.range (13 * 30)).map fun (v : ℕ) =>
  ((v / 30) * 30 + (v % 30 + 1) % 30) ::
    ((if (v % 30) % 2 = 0 ∧ v / 30 + 1 < 13 then [v + 30] else []) ++
     (if (v % 30) % 2 = 1 ∧ 1 ≤ v / 30 then [v - 30] else []))

def tail (i : Fin 390) : Finset ℕ := (graph.getD i []).toFinset
def supp (i : Fin 390) : Finset ℕ := insert (i:ℕ) (tail i)
def units (a : ℕ → Bool) := a 0 = true ∧ a 15 = false
def rowOK (a : ℕ → Bool) (i : Fin 390) := ∃ y ∈ tail i, a y = a i
def models (a : ℕ → Bool) (S : Rows) := units a ∧ ∀ i ∈ S, rowOK a i
def satCl (a : ℕ → Bool) (C : Cl) := ∃ p ∈ C, a p.1 = p.2
def entails (S : Rows) (C : Cl) := ∀ a, models a S → satCl a C
def small (C : Cl) := ∃ S : Rows, S.card ≤ 36 ∧ entails S C

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sourceModel (S : Rows) (hs : S.card ≤ 36) : ∃ a, models a S := by
  let holes : Rows := Finset.univ.filter (fun i : Fin 390 =>
    i.val / 30 < 12 ∧ 15 ≤ i.val % 30 ∧ i.val % 2 = 0)
  have hsize : holes.card = 84 := by decide
  obtain ⟨d, hd, hds⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := holes) (by omega)
  let a (x : ℕ) := decide (x / 30 > d.val / 30 ∨ x % 30 = 0 ∨ x % 30 > d.val % 30)
  have check : ∀ d ∈ holes, units (fun x : ℕ => decide
        (x / 30 > d.val / 30 ∨ x % 30 = 0 ∨ x % 30 > d.val % 30)) ∧
      ∀ i : Fin 390, i ≠ d → rowOK (fun x : ℕ => decide
        (x / 30 > d.val / 30 ∨ x % 30 = 0 ∨ x % 30 > d.val % 30)) i := by
    unfold units rowOK
    have htail (i : Fin 390) : tail i =
        (((i.val / 30 * 30 + (i.val % 30 + 1) % 30) ::
        ((if i.val % 30 % 2 = 0 ∧ i.val / 30 + 1 < 13 then [i.val + 30] else []) ++
         (if i.val % 30 % 2 = 1 ∧ 1 ≤ i.val / 30 then [i.val - 30] else [])))).toFinset := by
      simp [tail, graph, List.getD_eq_getElem?_getD, i.isLt]
    simp_rw [htail]
    intro z hz
    have hh := (Finset.mem_filter.mp hz).2
    change z.val / 30 < 12 ∧ 15 ≤ z.val % 30 ∧ z.val % 2 = 0 at hh
    have ze : z.val % 30 % 2 = 0 := by omega
    constructor
    · constructor <;> simp <;> omega
    · intro i ine
      let eastV := i.val / 30 * 30 + (i.val % 30 + 1) % 30
      have he := Nat.mod_lt i.val (by decide : 0 < 30)
      have hz' := Nat.mod_lt z.val (by decide : 0 < 30)
      have il := i.isLt
      by_cases hc : (eastV / 30 > z.val / 30 ∨ eastV % 30 = 0 ∨ eastV % 30 > z.val % 30) ↔
        (i.val / 30 > z.val / 30 ∨ i.val % 30 = 0 ∨ i.val % 30 > z.val % 30)
      · exact ⟨eastV, List.mem_toFinset.mpr List.mem_cons_self, decide_eq_decide.mpr hc⟩
      · have ne : i.val ≠ z.val := fun h => ine (Fin.ext h)
        have sides : i.val % 30 = 0 ∨ i.val % 30 = z.val % 30 := by dsimp [eastV] at hc; omega
        have below : i.val / 30 ≤ z.val / 30 := by dsimp [eastV] at hc; omega
        have parity : i.val % 30 % 2 = 0 := by rcases sides with h | h <;> simp [h,ze]
        have vert : i.val % 30 % 2 = 0 ∧ i.val / 30 + 1 < 13 := ⟨parity,by omega⟩
        refine ⟨i.val + 30, ?_, decide_eq_decide.mpr ?_⟩
        · simp [vert]
        · rcases sides with h | h <;> omega
  exact ⟨a, (check d hd).1, fun i hi => (check d hd).2 i (fun he => hds (he ▸ hi))⟩

theorem consequence (S T : Rows) (A B : Cl) (x : ℕ)
    (ha : entails S A) (hb : entails T B) :
    entails (S ∪ T) (A.erase (x,true) ∪ B.erase (x,false)) := by
  intro a h
  have l := ha a ⟨h.1, fun i hi => h.2 i (Finset.mem_union_left _ hi)⟩
  have r := hb a ⟨h.1, fun i hi => h.2 i (Finset.mem_union_right _ hi)⟩
  cases hx : a x with
  | false =>
    obtain ⟨p,hp,he⟩ := l
    exact ⟨p, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by rintro rfl; simp_all, hp⟩), he⟩
  | true =>
    obtain ⟨p,hp,he⟩ := r
    exact ⟨p, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by rintro rfl; simp_all, hp⟩), he⟩

def HallBound := ∀ S : Rows, 37 ≤ S.card → S.card ≤ 72 →
  S.card + 5 ≤ (S.biUnion supp \ {0,15}).card

def Peel := ∀ (S : Rows) (P : Finset ℕ), S.Nonempty → S.card ≤ (S.biUnion supp \ P).card →
    ∃ T : Rows, T.Nonempty ∧ T ⊆ S ∧ ∃ m : T → ℕ, Function.Injective m ∧
      ∀ i : T, m i ∈ supp i ∧ m i ∉ P ∧ ∀ j ∈ S \ T, m i ∉ supp j

def Repair := ∀ (T : Rows) (m : T → ℕ), Function.Injective m → (∀ i : T, m i ∈ supp i) →
  ∀ a : ℕ → Bool, ∃ b : ℕ → Bool, (∀ x, x ∉ Set.range m → b x = a x) ∧ ∀ i ∈ T, rowOK b i

theorem compress (hall : HallBound) (peel : Peel) (repair : Repair)
    (S : Rows) (C : Cl) (hwidth : C.card ≤ 5) (hsize : S.card ≤ 72) (h : entails S C) :
    small C := by
  classical
  let pool := S.powerset.filter (fun T => entails T C)
  have hS : S ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, h⟩
  obtain ⟨U,hU,hmin⟩ := Finset.exists_min_image pool Finset.card ⟨S,hS⟩
  have hu := (Finset.mem_filter.mp hU).2
  have sub : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  by_cases sz : U.card ≤ 36
  · exact ⟨U, sz, hu⟩
  have ne : U.Nonempty := Finset.card_pos.mp (by omega)
  let V := C.image Prod.fst
  let P : Finset ℕ := {0,15} ∪ V
  have hb := hall U (by omega) ((Finset.card_le_card sub).trans hsize)
  have hv : V.card ≤ 5 := Finset.card_image_le.trans hwidth
  have bound : U.card ≤ (U.biUnion supp \ P).card := by
    have eqn : U.biUnion supp \ P = (U.biUnion supp \ {0,15}) \ V := by ext; simp [P]; tauto
    rw [eqn]
    have := Finset.le_card_sdiff V (U.biUnion supp \ {0,15})
    omega
  obtain ⟨T,ht,htU,m,hm,hmate⟩ := peel U P ne bound
  have keep : entails (U \ T) C := by
    intro a ha
    obtain ⟨b,hfix,hgood⟩ := repair T m hm (fun i => (hmate i).1) a
    have fixed (x : ℕ) (hx : x ∈ P) : b x = a x := hfix _ (by
      rintro ⟨i,rfl⟩
      exact (hmate i).2.1 hx)
    have keepRow (j : Fin 390) (hj : j ∈ U \ T) (y : ℕ) (hy : y ∈ supp j) : b y = a y := by
      apply hfix
      rintro ⟨i,rfl⟩
      exact (hmate i).2.2 j hj hy
    have modB : models b U := by
      refine ⟨⟨(fixed 0 (by simp [P])).trans ha.1.1, (fixed 15 (by simp [P])).trans ha.1.2⟩,?_⟩
      intro j hj
      by_cases jt : j ∈ T
      · exact hgood j jt
      · have hj' := Finset.mem_sdiff.mpr ⟨hj,jt⟩
        obtain ⟨y,hy,hey⟩ := ha.2 j hj'
        exact ⟨y,hy,(keepRow j hj' y (Finset.mem_insert_of_mem hy)).trans
          (hey.trans (keepRow j hj' j (Finset.mem_insert_self ..)).symm)⟩
    obtain ⟨p,hp,he⟩ := hu b modB
    exact ⟨p,hp,(fixed p.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))).symm.trans he⟩
  have hp : U \ T ∈ pool := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans sub), keep⟩
  have hle := hmin _ hp
  have hlt : (U \ T).card < U.card := by
    rw [Finset.card_sdiff_of_subset htU]
    have := Finset.card_pos.mpr ht
    have := Finset.card_le_card htU
    omega
  omega

def inputList : List Cl :=
  ([{(0,true)}, {(15,false)}] : List Cl) ++
    (List.range graph.length).map (fun w =>
      insert (w,false) ((graph.getD w []).toFinset.image (fun y => (y,true)))) ++
    (List.range graph.length).map (fun w =>
      insert (w,true) ((graph.getD w []).toFinset.image (fun y => (y,false))))

theorem small_inputs : ∀ D ∈ inputList, small D := by
  intro D hd
  simp only [inputList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hd
  have gl : graph.length = 390 := by simp [graph]
  rcases hd with ((rfl | rfl) | ⟨w,hw,rfl⟩) | ⟨w,hw,rfl⟩
  · exact ⟨∅, by simp, fun a h => ⟨(0,true), by simp, h.1.1⟩⟩
  · exact ⟨∅, by simp, fun a h => ⟨(15,false), by simp, h.1.2⟩⟩
  · let i : Fin 390 := ⟨w, by omega⟩
    refine ⟨{i}, by simp, ?_⟩
    intro a h
    obtain ⟨y, hy, ey⟩ := h.2 i (by simp)
    cases hw' : a w with
    | false => exact ⟨(w,false), Finset.mem_insert_self .., hw'⟩
    | true => exact ⟨(y,true), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy), ey.trans hw'⟩
  · let i : Fin 390 := ⟨w, by omega⟩
    refine ⟨{i}, by simp, ?_⟩
    intro a h
    obtain ⟨y, hy, ey⟩ := h.2 i (by simp)
    cases hw' : a w with
    | true => exact ⟨(w,true), Finset.mem_insert_self .., hw'⟩
    | false => exact ⟨(y,false), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy), ey.trans hw'⟩

theorem finish (hall : HallBound) (peel : Peel) (repair : Repair) :
    ¬ (∀ R : Cl → Prop, (∀ D ∈ inputList, R D) →
      (∀ (C1 C2 : Cl) (x : ℕ), R C1 → R C2 → (x,true) ∈ C1 → (x,false) ∈ C2 →
        (¬ ∃ y : ℕ, (y,true) ∈ C1.erase (x,true) ∪ C2.erase (x,false) ∧
          (y,false) ∈ C1.erase (x,true) ∪ C2.erase (x,false)) →
        (C1.erase (x,true) ∪ C2.erase (x,false)).card ≤ 5 →
        R (C1.erase (x,true) ∪ C2.erase (x,false))) → R ∅) := by
  intro der
  have h := der small small_inputs (by
    rintro A B x ⟨S,hs,ha⟩ ⟨T,ht,hb⟩ _ _ _ hw
    apply compress hall peel repair (S ∪ T) _ hw _ (consequence S T A B x ha hb)
    exact (Finset.card_union_le S T).trans (by omega))
  obtain ⟨S,hs,he⟩ := h
  obtain ⟨a,ha⟩ := sourceModel S hs
  obtain ⟨p,hp,_⟩ := he a ha
  exact Finset.notMem_empty p hp

theorem peelRows {ι V : Type*} [DecidableEq ι] [DecidableEq V]
    (S : Finset ι) (N : ι → Finset V) (P : Finset V)
    (hne : S.Nonempty) (hs : S.card ≤ (S.biUnion N \ P).card) :
    ∃ T : Finset ι, T.Nonempty ∧ T ⊆ S ∧ ∃ m : T → V,
      Function.Injective m ∧ ∀ i : T, m i ∈ N i ∧ m i ∉ P ∧
        ∀ j ∈ S \ T, m i ∉ N j := by
  classical
  let U (A : Finset ι) := A.biUnion N \ P
  let deficit (A : Finset ι) : ℤ := (A.card : ℤ) - ((U A).card : ℤ)
  let proper := S.powerset.filter (· ≠ S)
  have he : ∅ ∈ proper := by simp [proper, hne.ne_empty.symm]
  obtain ⟨A, ha, hmax⟩ := proper.exists_max_image deficit ⟨∅, he⟩
  obtain ⟨haS', hne'⟩ := Finset.mem_filter.mp ha
  have haS := Finset.mem_powerset.mp haS'
  have hmax' (B : Finset ι) (hB : B ⊆ S) : deficit B ≤ deficit A := by
    by_cases e : B = S
    · subst B
      have h0 := hmax ∅ he
      have : deficit ∅ = 0 := by simp [deficit, U]
      have : deficit S ≤ 0 := by dsimp [deficit, U]; omega
      omega
    · exact hmax B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB, e⟩)
  let T := S \ A
  have ht : T.Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    exact fun h => hne' (Finset.Subset.antisymm haS h)
  let Q (i : T) := (N i \ P) \ U A
  have hall (X : Finset T) : X.card ≤ (X.biUnion Q).card := by
    let B := X.image Subtype.val
    have hb : B ⊆ T := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hi h => (Finset.mem_sdiff.mp (hb h)).2 hi
    have hsB : A ∪ B ⊆ S := Finset.union_subset haS (fun _ h => (Finset.mem_sdiff.mp (hb h)).1)
    have hr := hmax' (A ∪ B) hsB
    have hc := Finset.card_union_of_disjoint hdisj
    have hcb : B.card = X.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hu : U A ⊆ U (A ∪ B) := by
      intro v hv
      obtain ⟨hh,hp⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨j,hj,hv⟩ := Finset.mem_biUnion.mp hh
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_union_left _ hj,hv⟩,hp⟩
    have hdiff : U (A ∪ B) \ U A = X.biUnion Q := by
      ext v
      simp only [U, Q, B, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_union,
        Finset.mem_image]
      aesop
    have hadd := Finset.card_sdiff_add_card_eq_card hu
    rw [hdiff] at hadd
    dsimp only [deficit] at hr
    omega
  obtain ⟨m,hm,hq⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' Q).mp hall
  refine ⟨T, ht, Finset.sdiff_subset, m, hm, ?_⟩
  intro i
  obtain ⟨hp, ha⟩ := Finset.mem_sdiff.mp (hq i)
  obtain ⟨hn,hp⟩ := Finset.mem_sdiff.mp hp
  refine ⟨hn,hp,?_⟩
  intro j hj hv
  have hjA : j ∈ A := by
    obtain ⟨hjS,hjt⟩ := Finset.mem_sdiff.mp hj
    by_contra h
    exact hjt (Finset.mem_sdiff.mpr ⟨hjS,h⟩)
  exact ha (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j,hjA,hv⟩,hp⟩)

theorem repair {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (head : ι → ℕ) (tail : ι → Finset ℕ)
    (nonempty : ∀ i ∈ T, (tail i).Nonempty)
    (f : T → ℕ) (inj : Function.Injective f)
    (incident : ∀ i : T, f i ∈ insert (head i) (tail i)) (a : ℕ → Bool) :
    ∃ b : ℕ → Bool, (∀ x, x ∉ Set.range f → b x = a x) ∧
      ∀ i ∈ T, ∃ y ∈ tail i, b y = b (head i) := by
  classical
  let neighbor (i : T) := (nonempty i i.property).choose
  let dest (i : T) := if f i = head i then neighbor i else head i
  let step (x : ℕ) := if h : x ∈ Set.range f then dest h.choose else x
  have atMate (i : T) : step (f i) = dest i := by
    have h : f i ∈ Set.range f := ⟨i, rfl⟩
    simp only [step, dite_eq_left h]
    rw [inj h.choose_spec]
  let good (x : ℕ) := ∃ n : ℕ, step^[n] x ∉ Set.range f ∧ a (step^[n] x) = true
  let b (x : ℕ) := decide (good x)
  refine ⟨b, ?_, ?_⟩
  · intro x hx
    have eqstep : step x = x := dite_eq_right hx
    have eqiter (n : ℕ) : step^[n] x = x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply, eqstep, ih]
    have hgood : good x ↔ a x = true := by
      constructor
      · rintro ⟨n, _, h⟩
        simpa only [eqiter] using h
      · exact fun h => ⟨0, hx, h⟩
    simp [b, hgood]
  · have same (i : T) : b (f i) = b (dest i) := by
      rw [← atMate]
      suffices good (f i) ↔ good (step (f i)) by simp only [b, this]
      constructor
      · rintro ⟨n, hn, ha⟩
        cases n with
        | zero => exact False.elim (hn ⟨i, rfl⟩)
        | succ n => exact ⟨n, hn, ha⟩
      · rintro ⟨n, hn, ha⟩
        exact ⟨n+1, hn, ha⟩
    intro row hr
    let i : T := ⟨row, hr⟩
    rcases eq_or_ne (f i) (head i) with h | h
    · refine ⟨neighbor i, (nonempty i i.property).choose_spec, ?_⟩
      simpa only [dest, ite_eq_left h, h] using (same i).symm
    · refine ⟨f i, (Finset.mem_insert.mp (incident i)).resolve_left h, ?_⟩
      simpa only [dest, ite_eq_right h] using same i

def east (c : Fin 30) : Fin 30 := ⟨(c.val+1) % 30, by omega⟩

private def west (c : Fin 30) : Fin 30 := ⟨(c.val+29) % 30, by omega⟩

private theorem eastReach : ∀ c d : Fin 30, ∃ n : Fin 30, east^[n.val] c = d := by
  intro c d
  have iterate (n : Nat) : (east^[n] c).val = (c.val+n)%30 := by
    induction n with
    | zero => simp [Nat.mod_eq_of_lt c.isLt]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change ((east^[n] c).val+1)%30 = _
      rw [ih]
      omega
  refine ⟨⟨(d.val+30-c.val)%30, Nat.mod_lt _ (by decide)⟩, Fin.ext ?_⟩
  rw [iterate]
  simp only
  omega

private theorem westReach : ∀ c d : Fin 30, ∃ n : Fin 30, west^[n.val] c = d := by
  intro c d
  have iterate (n : Nat) : (west^[n] c).val = (c.val+29*n)%30 := by
    induction n with
    | zero => simp [Nat.mod_eq_of_lt c.isLt]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change ((west^[n] c).val+29)%30 = _
      rw [ih]
      omega
  refine ⟨⟨(c.val+30-d.val)%30, Nat.mod_lt _ (by decide)⟩, Fin.ext ?_⟩
  rw [iterate]
  simp only
  omega
private lemma layerCost {a v b W area : ℕ} (h : a ≤ 2*v+b) (hv : v ≤ W)
    (hzero : b = 0 → v < 15 → a = 0) (hW : W ≤ 6) (harea : area ≤ W^2) :
    area + a ≤ (W+b)^2 := by
  by_cases hb : b = 0
  · have := hzero hb (by omega)
    subst b
    simp_all
  · have hb1 : 1 ≤ b := by omega
    have hmul := Nat.mul_le_mul_left W hb1
    have hsquare := Nat.mul_le_mul_left b hb1
    nlinarith

private lemma joinSides {a b x y : ℕ} (h : a ≤ x^2) (h' : b ≤ y^2) (hc : x+y ≤ 6) : a+b ≤ 36 := by
  have hsq := Nat.pow_le_pow_left hc 2
  nlinarith only [h, h', hsq, Nat.zero_le (x*y)]

set_option maxHeartbeats 8000000 in
private lemma numBound (a b p q bp bq : Fin 13 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 15 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 15 → a i = 0)
    (pvert : ∀ i j : Fin 13, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 13, j.val=i.val+1 → q j ≤ q i + bq i)
    (zero : ∃ i, a i = 0 ∧ p i = 0 ∧ q i = 0)
    (total : ∑ i, b i ≤ 6) : ∑ i, a i ≤ 36 := by
  have total' : b 0+b 1+b 2+b 3+b 4+b 5+b 6+b 7+b 8+b 9+b 10+b 11+b 12 ≤ 6 := by
    simpa [Fin.sum_univ_succ, Nat.add_assoc] using total
  have split0 := split 0
  have split1 := split 1
  have split2 := split 2
  have split3 := split 3
  have split4 := split 4
  have split5 := split 5
  have split6 := split 6
  have split7 := split 7
  have split8 := split 8
  have split9 := split 9
  have split10 := split 10
  have split11 := split 11
  have split12 := split 12
  rcases zero with ⟨i,ha,hp,hq⟩
  fin_cases i
  · have hcenter : a 0 = 0 := ha
    have pV0 : p 0 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pDone : 0 ≤ (bp 0)^2 := (show 0 ≤ (bp 0)^2 by omega)
    have qV0 : q 0 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV1 : q 1 ≤ bq 0 := by have := qvert 0 1 (by decide); omega
    have qA1 := layerCost (aqer 1) qV1 (qzero 1) (by omega) (show 0 ≤ (bq 0)^2 by omega)
    have qV2 : q 2 ≤ (bq 0+b 1) := by have := qvert 1 2 (by decide); omega
    have qA2 := layerCost (aqer 2) qV2 (qzero 2) (by omega) qA1
    have qV3 : q 3 ≤ ((bq 0+b 1)+b 2) := by have := qvert 2 3 (by decide); omega
    have qA3 := layerCost (aqer 3) qV3 (qzero 3) (by omega) qA2
    have qV4 : q 4 ≤ (((bq 0+b 1)+b 2)+b 3) := by have := qvert 3 4 (by decide); omega
    have qA4 := layerCost (aqer 4) qV4 (qzero 4) (by omega) qA3
    have qV5 : q 5 ≤ ((((bq 0+b 1)+b 2)+b 3)+b 4) := by have := qvert 4 5 (by decide); omega
    have qA5 := layerCost (aqer 5) qV5 (qzero 5) (by omega) qA4
    have qV6 : q 6 ≤ (((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5) := by have := qvert 5 6 (by decide); omega
    have qA6 := layerCost (aqer 6) qV6 (qzero 6) (by omega) qA5
    have qV7 : q 7 ≤ ((((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5)+b 6) := by have := qvert 6 7 (by decide); omega
    have qA7 := layerCost (aqer 7) qV7 (qzero 7) (by omega) qA6
    have qV8 : q 8 ≤ (((((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5)+b 6)+b 7) := by have := qvert 7 8 (by decide); omega
    have qA8 := layerCost (aqer 8) qV8 (qzero 8) (by omega) qA7
    have qV9 : q 9 ≤ ((((((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8) := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) qA8
    have qV10 : q 10 ≤ (((((((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9) := by have := qvert 9 10 (by decide); omega
    have qA10 := layerCost (aqer 10) qV10 (qzero 10) (by omega) qA9
    have qV11 : q 11 ≤ ((((((((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10) := by have := qvert 10 11 (by decide); omega
    have qA11 := layerCost (aqer 11) qV11 (qzero 11) (by omega) qA10
    have qV12 : q 12 ≤ (((((((((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11) := by have := qvert 11 12 (by decide); omega
    have qA12 := layerCost (aqer 12) qV12 (qzero 12) (by omega) qA11
    have qDone : ((((((((((((0+a 1)+a 2)+a 3)+a 4)+a 5)+a 6)+a 7)+a 8)+a 9)+a 10)+a 11)+a 12) ≤ (((((((((((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12))^2 := qA12
    have hcap : bp 0 + ((((((((((((bq 0+b 1)+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12) ≤ 6 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 1 = 0 := ha
    have pV1 : p 1 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV0 : p 0 ≤ bp 1 := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) (show 0 ≤ (bp 1)^2 by omega)
    have pDone : (0+a 0) ≤ ((bp 1+b 0))^2 := pA0
    have qV1 : q 1 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV2 : q 2 ≤ bq 1 := by have := qvert 1 2 (by decide); omega
    have qA2 := layerCost (aqer 2) qV2 (qzero 2) (by omega) (show 0 ≤ (bq 1)^2 by omega)
    have qV3 : q 3 ≤ (bq 1+b 2) := by have := qvert 2 3 (by decide); omega
    have qA3 := layerCost (aqer 3) qV3 (qzero 3) (by omega) qA2
    have qV4 : q 4 ≤ ((bq 1+b 2)+b 3) := by have := qvert 3 4 (by decide); omega
    have qA4 := layerCost (aqer 4) qV4 (qzero 4) (by omega) qA3
    have qV5 : q 5 ≤ (((bq 1+b 2)+b 3)+b 4) := by have := qvert 4 5 (by decide); omega
    have qA5 := layerCost (aqer 5) qV5 (qzero 5) (by omega) qA4
    have qV6 : q 6 ≤ ((((bq 1+b 2)+b 3)+b 4)+b 5) := by have := qvert 5 6 (by decide); omega
    have qA6 := layerCost (aqer 6) qV6 (qzero 6) (by omega) qA5
    have qV7 : q 7 ≤ (((((bq 1+b 2)+b 3)+b 4)+b 5)+b 6) := by have := qvert 6 7 (by decide); omega
    have qA7 := layerCost (aqer 7) qV7 (qzero 7) (by omega) qA6
    have qV8 : q 8 ≤ ((((((bq 1+b 2)+b 3)+b 4)+b 5)+b 6)+b 7) := by have := qvert 7 8 (by decide); omega
    have qA8 := layerCost (aqer 8) qV8 (qzero 8) (by omega) qA7
    have qV9 : q 9 ≤ (((((((bq 1+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8) := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) qA8
    have qV10 : q 10 ≤ ((((((((bq 1+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9) := by have := qvert 9 10 (by decide); omega
    have qA10 := layerCost (aqer 10) qV10 (qzero 10) (by omega) qA9
    have qV11 : q 11 ≤ (((((((((bq 1+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10) := by have := qvert 10 11 (by decide); omega
    have qA11 := layerCost (aqer 11) qV11 (qzero 11) (by omega) qA10
    have qV12 : q 12 ≤ ((((((((((bq 1+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11) := by have := qvert 11 12 (by decide); omega
    have qA12 := layerCost (aqer 12) qV12 (qzero 12) (by omega) qA11
    have qDone : (((((((((((0+a 2)+a 3)+a 4)+a 5)+a 6)+a 7)+a 8)+a 9)+a 10)+a 11)+a 12) ≤ ((((((((((((bq 1+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12))^2 := qA12
    have hcap : (bp 1+b 0) + (((((((((((bq 1+b 2)+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12) ≤ 6 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 2 = 0 := ha
    have pV2 : p 2 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV1 : p 1 ≤ bp 2 := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) (show 0 ≤ (bp 2)^2 by omega)
    have pV0 : p 0 ≤ (bp 2+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) pA1
    have pDone : ((0+a 1)+a 0) ≤ (((bp 2+b 1)+b 0))^2 := pA0
    have qV2 : q 2 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV3 : q 3 ≤ bq 2 := by have := qvert 2 3 (by decide); omega
    have qA3 := layerCost (aqer 3) qV3 (qzero 3) (by omega) (show 0 ≤ (bq 2)^2 by omega)
    have qV4 : q 4 ≤ (bq 2+b 3) := by have := qvert 3 4 (by decide); omega
    have qA4 := layerCost (aqer 4) qV4 (qzero 4) (by omega) qA3
    have qV5 : q 5 ≤ ((bq 2+b 3)+b 4) := by have := qvert 4 5 (by decide); omega
    have qA5 := layerCost (aqer 5) qV5 (qzero 5) (by omega) qA4
    have qV6 : q 6 ≤ (((bq 2+b 3)+b 4)+b 5) := by have := qvert 5 6 (by decide); omega
    have qA6 := layerCost (aqer 6) qV6 (qzero 6) (by omega) qA5
    have qV7 : q 7 ≤ ((((bq 2+b 3)+b 4)+b 5)+b 6) := by have := qvert 6 7 (by decide); omega
    have qA7 := layerCost (aqer 7) qV7 (qzero 7) (by omega) qA6
    have qV8 : q 8 ≤ (((((bq 2+b 3)+b 4)+b 5)+b 6)+b 7) := by have := qvert 7 8 (by decide); omega
    have qA8 := layerCost (aqer 8) qV8 (qzero 8) (by omega) qA7
    have qV9 : q 9 ≤ ((((((bq 2+b 3)+b 4)+b 5)+b 6)+b 7)+b 8) := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) qA8
    have qV10 : q 10 ≤ (((((((bq 2+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9) := by have := qvert 9 10 (by decide); omega
    have qA10 := layerCost (aqer 10) qV10 (qzero 10) (by omega) qA9
    have qV11 : q 11 ≤ ((((((((bq 2+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10) := by have := qvert 10 11 (by decide); omega
    have qA11 := layerCost (aqer 11) qV11 (qzero 11) (by omega) qA10
    have qV12 : q 12 ≤ (((((((((bq 2+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11) := by have := qvert 11 12 (by decide); omega
    have qA12 := layerCost (aqer 12) qV12 (qzero 12) (by omega) qA11
    have qDone : ((((((((((0+a 3)+a 4)+a 5)+a 6)+a 7)+a 8)+a 9)+a 10)+a 11)+a 12) ≤ (((((((((((bq 2+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12))^2 := qA12
    have hcap : ((bp 2+b 1)+b 0) + ((((((((((bq 2+b 3)+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12) ≤ 6 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 3 = 0 := ha
    have pV3 : p 3 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV2 : p 2 ≤ bp 3 := by have := pvert 2 3 (by decide); omega
    have pA2 := layerCost (aper 2) pV2 (pzero 2) (by omega) (show 0 ≤ (bp 3)^2 by omega)
    have pV1 : p 1 ≤ (bp 3+b 2) := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) pA2
    have pV0 : p 0 ≤ ((bp 3+b 2)+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) pA1
    have pDone : (((0+a 2)+a 1)+a 0) ≤ ((((bp 3+b 2)+b 1)+b 0))^2 := pA0
    have qV3 : q 3 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV4 : q 4 ≤ bq 3 := by have := qvert 3 4 (by decide); omega
    have qA4 := layerCost (aqer 4) qV4 (qzero 4) (by omega) (show 0 ≤ (bq 3)^2 by omega)
    have qV5 : q 5 ≤ (bq 3+b 4) := by have := qvert 4 5 (by decide); omega
    have qA5 := layerCost (aqer 5) qV5 (qzero 5) (by omega) qA4
    have qV6 : q 6 ≤ ((bq 3+b 4)+b 5) := by have := qvert 5 6 (by decide); omega
    have qA6 := layerCost (aqer 6) qV6 (qzero 6) (by omega) qA5
    have qV7 : q 7 ≤ (((bq 3+b 4)+b 5)+b 6) := by have := qvert 6 7 (by decide); omega
    have qA7 := layerCost (aqer 7) qV7 (qzero 7) (by omega) qA6
    have qV8 : q 8 ≤ ((((bq 3+b 4)+b 5)+b 6)+b 7) := by have := qvert 7 8 (by decide); omega
    have qA8 := layerCost (aqer 8) qV8 (qzero 8) (by omega) qA7
    have qV9 : q 9 ≤ (((((bq 3+b 4)+b 5)+b 6)+b 7)+b 8) := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) qA8
    have qV10 : q 10 ≤ ((((((bq 3+b 4)+b 5)+b 6)+b 7)+b 8)+b 9) := by have := qvert 9 10 (by decide); omega
    have qA10 := layerCost (aqer 10) qV10 (qzero 10) (by omega) qA9
    have qV11 : q 11 ≤ (((((((bq 3+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10) := by have := qvert 10 11 (by decide); omega
    have qA11 := layerCost (aqer 11) qV11 (qzero 11) (by omega) qA10
    have qV12 : q 12 ≤ ((((((((bq 3+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11) := by have := qvert 11 12 (by decide); omega
    have qA12 := layerCost (aqer 12) qV12 (qzero 12) (by omega) qA11
    have qDone : (((((((((0+a 4)+a 5)+a 6)+a 7)+a 8)+a 9)+a 10)+a 11)+a 12) ≤ ((((((((((bq 3+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12))^2 := qA12
    have hcap : (((bp 3+b 2)+b 1)+b 0) + (((((((((bq 3+b 4)+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12) ≤ 6 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 4 = 0 := ha
    have pV4 : p 4 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV3 : p 3 ≤ bp 4 := by have := pvert 3 4 (by decide); omega
    have pA3 := layerCost (aper 3) pV3 (pzero 3) (by omega) (show 0 ≤ (bp 4)^2 by omega)
    have pV2 : p 2 ≤ (bp 4+b 3) := by have := pvert 2 3 (by decide); omega
    have pA2 := layerCost (aper 2) pV2 (pzero 2) (by omega) pA3
    have pV1 : p 1 ≤ ((bp 4+b 3)+b 2) := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) pA2
    have pV0 : p 0 ≤ (((bp 4+b 3)+b 2)+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) pA1
    have pDone : ((((0+a 3)+a 2)+a 1)+a 0) ≤ (((((bp 4+b 3)+b 2)+b 1)+b 0))^2 := pA0
    have qV4 : q 4 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV5 : q 5 ≤ bq 4 := by have := qvert 4 5 (by decide); omega
    have qA5 := layerCost (aqer 5) qV5 (qzero 5) (by omega) (show 0 ≤ (bq 4)^2 by omega)
    have qV6 : q 6 ≤ (bq 4+b 5) := by have := qvert 5 6 (by decide); omega
    have qA6 := layerCost (aqer 6) qV6 (qzero 6) (by omega) qA5
    have qV7 : q 7 ≤ ((bq 4+b 5)+b 6) := by have := qvert 6 7 (by decide); omega
    have qA7 := layerCost (aqer 7) qV7 (qzero 7) (by omega) qA6
    have qV8 : q 8 ≤ (((bq 4+b 5)+b 6)+b 7) := by have := qvert 7 8 (by decide); omega
    have qA8 := layerCost (aqer 8) qV8 (qzero 8) (by omega) qA7
    have qV9 : q 9 ≤ ((((bq 4+b 5)+b 6)+b 7)+b 8) := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) qA8
    have qV10 : q 10 ≤ (((((bq 4+b 5)+b 6)+b 7)+b 8)+b 9) := by have := qvert 9 10 (by decide); omega
    have qA10 := layerCost (aqer 10) qV10 (qzero 10) (by omega) qA9
    have qV11 : q 11 ≤ ((((((bq 4+b 5)+b 6)+b 7)+b 8)+b 9)+b 10) := by have := qvert 10 11 (by decide); omega
    have qA11 := layerCost (aqer 11) qV11 (qzero 11) (by omega) qA10
    have qV12 : q 12 ≤ (((((((bq 4+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11) := by have := qvert 11 12 (by decide); omega
    have qA12 := layerCost (aqer 12) qV12 (qzero 12) (by omega) qA11
    have qDone : ((((((((0+a 5)+a 6)+a 7)+a 8)+a 9)+a 10)+a 11)+a 12) ≤ (((((((((bq 4+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12))^2 := qA12
    have hcap : ((((bp 4+b 3)+b 2)+b 1)+b 0) + ((((((((bq 4+b 5)+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12) ≤ 6 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 5 = 0 := ha
    have pV5 : p 5 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV4 : p 4 ≤ bp 5 := by have := pvert 4 5 (by decide); omega
    have pA4 := layerCost (aper 4) pV4 (pzero 4) (by omega) (show 0 ≤ (bp 5)^2 by omega)
    have pV3 : p 3 ≤ (bp 5+b 4) := by have := pvert 3 4 (by decide); omega
    have pA3 := layerCost (aper 3) pV3 (pzero 3) (by omega) pA4
    have pV2 : p 2 ≤ ((bp 5+b 4)+b 3) := by have := pvert 2 3 (by decide); omega
    have pA2 := layerCost (aper 2) pV2 (pzero 2) (by omega) pA3
    have pV1 : p 1 ≤ (((bp 5+b 4)+b 3)+b 2) := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) pA2
    have pV0 : p 0 ≤ ((((bp 5+b 4)+b 3)+b 2)+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) pA1
    have pDone : (((((0+a 4)+a 3)+a 2)+a 1)+a 0) ≤ ((((((bp 5+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
    have qV5 : q 5 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV6 : q 6 ≤ bq 5 := by have := qvert 5 6 (by decide); omega
    have qA6 := layerCost (aqer 6) qV6 (qzero 6) (by omega) (show 0 ≤ (bq 5)^2 by omega)
    have qV7 : q 7 ≤ (bq 5+b 6) := by have := qvert 6 7 (by decide); omega
    have qA7 := layerCost (aqer 7) qV7 (qzero 7) (by omega) qA6
    have qV8 : q 8 ≤ ((bq 5+b 6)+b 7) := by have := qvert 7 8 (by decide); omega
    have qA8 := layerCost (aqer 8) qV8 (qzero 8) (by omega) qA7
    have qV9 : q 9 ≤ (((bq 5+b 6)+b 7)+b 8) := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) qA8
    have qV10 : q 10 ≤ ((((bq 5+b 6)+b 7)+b 8)+b 9) := by have := qvert 9 10 (by decide); omega
    have qA10 := layerCost (aqer 10) qV10 (qzero 10) (by omega) qA9
    have qV11 : q 11 ≤ (((((bq 5+b 6)+b 7)+b 8)+b 9)+b 10) := by have := qvert 10 11 (by decide); omega
    have qA11 := layerCost (aqer 11) qV11 (qzero 11) (by omega) qA10
    have qV12 : q 12 ≤ ((((((bq 5+b 6)+b 7)+b 8)+b 9)+b 10)+b 11) := by have := qvert 11 12 (by decide); omega
    have qA12 := layerCost (aqer 12) qV12 (qzero 12) (by omega) qA11
    have qDone : (((((((0+a 6)+a 7)+a 8)+a 9)+a 10)+a 11)+a 12) ≤ ((((((((bq 5+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12))^2 := qA12
    have hcap : (((((bp 5+b 4)+b 3)+b 2)+b 1)+b 0) + (((((((bq 5+b 6)+b 7)+b 8)+b 9)+b 10)+b 11)+b 12) ≤ 6 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 6 = 0 := ha
    have pV6 : p 6 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV5 : p 5 ≤ bp 6 := by have := pvert 5 6 (by decide); omega
    have pA5 := layerCost (aper 5) pV5 (pzero 5) (by omega) (show 0 ≤ (bp 6)^2 by omega)
    have pV4 : p 4 ≤ (bp 6+b 5) := by have := pvert 4 5 (by decide); omega
    have pA4 := layerCost (aper 4) pV4 (pzero 4) (by omega) pA5
    have pV3 : p 3 ≤ ((bp 6+b 5)+b 4) := by have := pvert 3 4 (by decide); omega
    have pA3 := layerCost (aper 3) pV3 (pzero 3) (by omega) pA4
    have pV2 : p 2 ≤ (((bp 6+b 5)+b 4)+b 3) := by have := pvert 2 3 (by decide); omega
    have pA2 := layerCost (aper 2) pV2 (pzero 2) (by omega) pA3
    have pV1 : p 1 ≤ ((((bp 6+b 5)+b 4)+b 3)+b 2) := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) pA2
    have pV0 : p 0 ≤ (((((bp 6+b 5)+b 4)+b 3)+b 2)+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) pA1
    have pDone : ((((((0+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ (((((((bp 6+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
    have qV6 : q 6 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV7 : q 7 ≤ bq 6 := by have := qvert 6 7 (by decide); omega
    have qA7 := layerCost (aqer 7) qV7 (qzero 7) (by omega) (show 0 ≤ (bq 6)^2 by omega)
    have qV8 : q 8 ≤ (bq 6+b 7) := by have := qvert 7 8 (by decide); omega
    have qA8 := layerCost (aqer 8) qV8 (qzero 8) (by omega) qA7
    have qV9 : q 9 ≤ ((bq 6+b 7)+b 8) := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) qA8
    have qV10 : q 10 ≤ (((bq 6+b 7)+b 8)+b 9) := by have := qvert 9 10 (by decide); omega
    have qA10 := layerCost (aqer 10) qV10 (qzero 10) (by omega) qA9
    have qV11 : q 11 ≤ ((((bq 6+b 7)+b 8)+b 9)+b 10) := by have := qvert 10 11 (by decide); omega
    have qA11 := layerCost (aqer 11) qV11 (qzero 11) (by omega) qA10
    have qV12 : q 12 ≤ (((((bq 6+b 7)+b 8)+b 9)+b 10)+b 11) := by have := qvert 11 12 (by decide); omega
    have qA12 := layerCost (aqer 12) qV12 (qzero 12) (by omega) qA11
    have qDone : ((((((0+a 7)+a 8)+a 9)+a 10)+a 11)+a 12) ≤ (((((((bq 6+b 7)+b 8)+b 9)+b 10)+b 11)+b 12))^2 := qA12
    have hcap : ((((((bp 6+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + ((((((bq 6+b 7)+b 8)+b 9)+b 10)+b 11)+b 12) ≤ 6 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 7 = 0 := ha
    have pV7 : p 7 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV6 : p 6 ≤ bp 7 := by have := pvert 6 7 (by decide); omega
    have pA6 := layerCost (aper 6) pV6 (pzero 6) (by omega) (show 0 ≤ (bp 7)^2 by omega)
    have pV5 : p 5 ≤ (bp 7+b 6) := by have := pvert 5 6 (by decide); omega
    have pA5 := layerCost (aper 5) pV5 (pzero 5) (by omega) pA6
    have pV4 : p 4 ≤ ((bp 7+b 6)+b 5) := by have := pvert 4 5 (by decide); omega
    have pA4 := layerCost (aper 4) pV4 (pzero 4) (by omega) pA5
    have pV3 : p 3 ≤ (((bp 7+b 6)+b 5)+b 4) := by have := pvert 3 4 (by decide); omega
    have pA3 := layerCost (aper 3) pV3 (pzero 3) (by omega) pA4
    have pV2 : p 2 ≤ ((((bp 7+b 6)+b 5)+b 4)+b 3) := by have := pvert 2 3 (by decide); omega
    have pA2 := layerCost (aper 2) pV2 (pzero 2) (by omega) pA3
    have pV1 : p 1 ≤ (((((bp 7+b 6)+b 5)+b 4)+b 3)+b 2) := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) pA2
    have pV0 : p 0 ≤ ((((((bp 7+b 6)+b 5)+b 4)+b 3)+b 2)+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) pA1
    have pDone : (((((((0+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ ((((((((bp 7+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
    have qV7 : q 7 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV8 : q 8 ≤ bq 7 := by have := qvert 7 8 (by decide); omega
    have qA8 := layerCost (aqer 8) qV8 (qzero 8) (by omega) (show 0 ≤ (bq 7)^2 by omega)
    have qV9 : q 9 ≤ (bq 7+b 8) := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) qA8
    have qV10 : q 10 ≤ ((bq 7+b 8)+b 9) := by have := qvert 9 10 (by decide); omega
    have qA10 := layerCost (aqer 10) qV10 (qzero 10) (by omega) qA9
    have qV11 : q 11 ≤ (((bq 7+b 8)+b 9)+b 10) := by have := qvert 10 11 (by decide); omega
    have qA11 := layerCost (aqer 11) qV11 (qzero 11) (by omega) qA10
    have qV12 : q 12 ≤ ((((bq 7+b 8)+b 9)+b 10)+b 11) := by have := qvert 11 12 (by decide); omega
    have qA12 := layerCost (aqer 12) qV12 (qzero 12) (by omega) qA11
    have qDone : (((((0+a 8)+a 9)+a 10)+a 11)+a 12) ≤ ((((((bq 7+b 8)+b 9)+b 10)+b 11)+b 12))^2 := qA12
    have hcap : (((((((bp 7+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + (((((bq 7+b 8)+b 9)+b 10)+b 11)+b 12) ≤ 6 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 8 = 0 := ha
    have pV8 : p 8 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV7 : p 7 ≤ bp 8 := by have := pvert 7 8 (by decide); omega
    have pA7 := layerCost (aper 7) pV7 (pzero 7) (by omega) (show 0 ≤ (bp 8)^2 by omega)
    have pV6 : p 6 ≤ (bp 8+b 7) := by have := pvert 6 7 (by decide); omega
    have pA6 := layerCost (aper 6) pV6 (pzero 6) (by omega) pA7
    have pV5 : p 5 ≤ ((bp 8+b 7)+b 6) := by have := pvert 5 6 (by decide); omega
    have pA5 := layerCost (aper 5) pV5 (pzero 5) (by omega) pA6
    have pV4 : p 4 ≤ (((bp 8+b 7)+b 6)+b 5) := by have := pvert 4 5 (by decide); omega
    have pA4 := layerCost (aper 4) pV4 (pzero 4) (by omega) pA5
    have pV3 : p 3 ≤ ((((bp 8+b 7)+b 6)+b 5)+b 4) := by have := pvert 3 4 (by decide); omega
    have pA3 := layerCost (aper 3) pV3 (pzero 3) (by omega) pA4
    have pV2 : p 2 ≤ (((((bp 8+b 7)+b 6)+b 5)+b 4)+b 3) := by have := pvert 2 3 (by decide); omega
    have pA2 := layerCost (aper 2) pV2 (pzero 2) (by omega) pA3
    have pV1 : p 1 ≤ ((((((bp 8+b 7)+b 6)+b 5)+b 4)+b 3)+b 2) := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) pA2
    have pV0 : p 0 ≤ (((((((bp 8+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) pA1
    have pDone : ((((((((0+a 7)+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ (((((((((bp 8+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
    have qV8 : q 8 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV9 : q 9 ≤ bq 8 := by have := qvert 8 9 (by decide); omega
    have qA9 := layerCost (aqer 9) qV9 (qzero 9) (by omega) (show 0 ≤ (bq 8)^2 by omega)
    have qV10 : q 10 ≤ (bq 8+b 9) := by have := qvert 9 10 (by decide); omega
    have qA10 := layerCost (aqer 10) qV10 (qzero 10) (by omega) qA9
    have qV11 : q 11 ≤ ((bq 8+b 9)+b 10) := by have := qvert 10 11 (by decide); omega
    have qA11 := layerCost (aqer 11) qV11 (qzero 11) (by omega) qA10
    have qV12 : q 12 ≤ (((bq 8+b 9)+b 10)+b 11) := by have := qvert 11 12 (by decide); omega
    have qA12 := layerCost (aqer 12) qV12 (qzero 12) (by omega) qA11
    have qDone : ((((0+a 9)+a 10)+a 11)+a 12) ≤ (((((bq 8+b 9)+b 10)+b 11)+b 12))^2 := qA12
    have hcap : ((((((((bp 8+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + ((((bq 8+b 9)+b 10)+b 11)+b 12) ≤ 6 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 9 = 0 := ha
    have pV9 : p 9 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV8 : p 8 ≤ bp 9 := by have := pvert 8 9 (by decide); omega
    have pA8 := layerCost (aper 8) pV8 (pzero 8) (by omega) (show 0 ≤ (bp 9)^2 by omega)
    have pV7 : p 7 ≤ (bp 9+b 8) := by have := pvert 7 8 (by decide); omega
    have pA7 := layerCost (aper 7) pV7 (pzero 7) (by omega) pA8
    have pV6 : p 6 ≤ ((bp 9+b 8)+b 7) := by have := pvert 6 7 (by decide); omega
    have pA6 := layerCost (aper 6) pV6 (pzero 6) (by omega) pA7
    have pV5 : p 5 ≤ (((bp 9+b 8)+b 7)+b 6) := by have := pvert 5 6 (by decide); omega
    have pA5 := layerCost (aper 5) pV5 (pzero 5) (by omega) pA6
    have pV4 : p 4 ≤ ((((bp 9+b 8)+b 7)+b 6)+b 5) := by have := pvert 4 5 (by decide); omega
    have pA4 := layerCost (aper 4) pV4 (pzero 4) (by omega) pA5
    have pV3 : p 3 ≤ (((((bp 9+b 8)+b 7)+b 6)+b 5)+b 4) := by have := pvert 3 4 (by decide); omega
    have pA3 := layerCost (aper 3) pV3 (pzero 3) (by omega) pA4
    have pV2 : p 2 ≤ ((((((bp 9+b 8)+b 7)+b 6)+b 5)+b 4)+b 3) := by have := pvert 2 3 (by decide); omega
    have pA2 := layerCost (aper 2) pV2 (pzero 2) (by omega) pA3
    have pV1 : p 1 ≤ (((((((bp 9+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2) := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) pA2
    have pV0 : p 0 ≤ ((((((((bp 9+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) pA1
    have pDone : (((((((((0+a 8)+a 7)+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ ((((((((((bp 9+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
    have qV9 : q 9 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV10 : q 10 ≤ bq 9 := by have := qvert 9 10 (by decide); omega
    have qA10 := layerCost (aqer 10) qV10 (qzero 10) (by omega) (show 0 ≤ (bq 9)^2 by omega)
    have qV11 : q 11 ≤ (bq 9+b 10) := by have := qvert 10 11 (by decide); omega
    have qA11 := layerCost (aqer 11) qV11 (qzero 11) (by omega) qA10
    have qV12 : q 12 ≤ ((bq 9+b 10)+b 11) := by have := qvert 11 12 (by decide); omega
    have qA12 := layerCost (aqer 12) qV12 (qzero 12) (by omega) qA11
    have qDone : (((0+a 10)+a 11)+a 12) ≤ ((((bq 9+b 10)+b 11)+b 12))^2 := qA12
    have hcap : (((((((((bp 9+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + (((bq 9+b 10)+b 11)+b 12) ≤ 6 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 10 = 0 := ha
    have pV10 : p 10 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV9 : p 9 ≤ bp 10 := by have := pvert 9 10 (by decide); omega
    have pA9 := layerCost (aper 9) pV9 (pzero 9) (by omega) (show 0 ≤ (bp 10)^2 by omega)
    have pV8 : p 8 ≤ (bp 10+b 9) := by have := pvert 8 9 (by decide); omega
    have pA8 := layerCost (aper 8) pV8 (pzero 8) (by omega) pA9
    have pV7 : p 7 ≤ ((bp 10+b 9)+b 8) := by have := pvert 7 8 (by decide); omega
    have pA7 := layerCost (aper 7) pV7 (pzero 7) (by omega) pA8
    have pV6 : p 6 ≤ (((bp 10+b 9)+b 8)+b 7) := by have := pvert 6 7 (by decide); omega
    have pA6 := layerCost (aper 6) pV6 (pzero 6) (by omega) pA7
    have pV5 : p 5 ≤ ((((bp 10+b 9)+b 8)+b 7)+b 6) := by have := pvert 5 6 (by decide); omega
    have pA5 := layerCost (aper 5) pV5 (pzero 5) (by omega) pA6
    have pV4 : p 4 ≤ (((((bp 10+b 9)+b 8)+b 7)+b 6)+b 5) := by have := pvert 4 5 (by decide); omega
    have pA4 := layerCost (aper 4) pV4 (pzero 4) (by omega) pA5
    have pV3 : p 3 ≤ ((((((bp 10+b 9)+b 8)+b 7)+b 6)+b 5)+b 4) := by have := pvert 3 4 (by decide); omega
    have pA3 := layerCost (aper 3) pV3 (pzero 3) (by omega) pA4
    have pV2 : p 2 ≤ (((((((bp 10+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3) := by have := pvert 2 3 (by decide); omega
    have pA2 := layerCost (aper 2) pV2 (pzero 2) (by omega) pA3
    have pV1 : p 1 ≤ ((((((((bp 10+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2) := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) pA2
    have pV0 : p 0 ≤ (((((((((bp 10+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) pA1
    have pDone : ((((((((((0+a 9)+a 8)+a 7)+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ (((((((((((bp 10+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
    have qV10 : q 10 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV11 : q 11 ≤ bq 10 := by have := qvert 10 11 (by decide); omega
    have qA11 := layerCost (aqer 11) qV11 (qzero 11) (by omega) (show 0 ≤ (bq 10)^2 by omega)
    have qV12 : q 12 ≤ (bq 10+b 11) := by have := qvert 11 12 (by decide); omega
    have qA12 := layerCost (aqer 12) qV12 (qzero 12) (by omega) qA11
    have qDone : ((0+a 11)+a 12) ≤ (((bq 10+b 11)+b 12))^2 := qA12
    have hcap : ((((((((((bp 10+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + ((bq 10+b 11)+b 12) ≤ 6 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 11 = 0 := ha
    have pV11 : p 11 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV10 : p 10 ≤ bp 11 := by have := pvert 10 11 (by decide); omega
    have pA10 := layerCost (aper 10) pV10 (pzero 10) (by omega) (show 0 ≤ (bp 11)^2 by omega)
    have pV9 : p 9 ≤ (bp 11+b 10) := by have := pvert 9 10 (by decide); omega
    have pA9 := layerCost (aper 9) pV9 (pzero 9) (by omega) pA10
    have pV8 : p 8 ≤ ((bp 11+b 10)+b 9) := by have := pvert 8 9 (by decide); omega
    have pA8 := layerCost (aper 8) pV8 (pzero 8) (by omega) pA9
    have pV7 : p 7 ≤ (((bp 11+b 10)+b 9)+b 8) := by have := pvert 7 8 (by decide); omega
    have pA7 := layerCost (aper 7) pV7 (pzero 7) (by omega) pA8
    have pV6 : p 6 ≤ ((((bp 11+b 10)+b 9)+b 8)+b 7) := by have := pvert 6 7 (by decide); omega
    have pA6 := layerCost (aper 6) pV6 (pzero 6) (by omega) pA7
    have pV5 : p 5 ≤ (((((bp 11+b 10)+b 9)+b 8)+b 7)+b 6) := by have := pvert 5 6 (by decide); omega
    have pA5 := layerCost (aper 5) pV5 (pzero 5) (by omega) pA6
    have pV4 : p 4 ≤ ((((((bp 11+b 10)+b 9)+b 8)+b 7)+b 6)+b 5) := by have := pvert 4 5 (by decide); omega
    have pA4 := layerCost (aper 4) pV4 (pzero 4) (by omega) pA5
    have pV3 : p 3 ≤ (((((((bp 11+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4) := by have := pvert 3 4 (by decide); omega
    have pA3 := layerCost (aper 3) pV3 (pzero 3) (by omega) pA4
    have pV2 : p 2 ≤ ((((((((bp 11+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3) := by have := pvert 2 3 (by decide); omega
    have pA2 := layerCost (aper 2) pV2 (pzero 2) (by omega) pA3
    have pV1 : p 1 ≤ (((((((((bp 11+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2) := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) pA2
    have pV0 : p 0 ≤ ((((((((((bp 11+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) pA1
    have pDone : (((((((((((0+a 10)+a 9)+a 8)+a 7)+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ ((((((((((((bp 11+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
    have qV11 : q 11 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qV12 : q 12 ≤ bq 11 := by have := qvert 11 12 (by decide); omega
    have qA12 := layerCost (aqer 12) qV12 (qzero 12) (by omega) (show 0 ≤ (bq 11)^2 by omega)
    have qDone : (0+a 12) ≤ ((bq 11+b 12))^2 := qA12
    have hcap : (((((((((((bp 11+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + (bq 11+b 12) ≤ 6 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega
  · have hcenter : a 12 = 0 := ha
    have pV12 : p 12 ≤ 0 := by simpa using Nat.le_of_eq hp
    have pV11 : p 11 ≤ bp 12 := by have := pvert 11 12 (by decide); omega
    have pA11 := layerCost (aper 11) pV11 (pzero 11) (by omega) (show 0 ≤ (bp 12)^2 by omega)
    have pV10 : p 10 ≤ (bp 12+b 11) := by have := pvert 10 11 (by decide); omega
    have pA10 := layerCost (aper 10) pV10 (pzero 10) (by omega) pA11
    have pV9 : p 9 ≤ ((bp 12+b 11)+b 10) := by have := pvert 9 10 (by decide); omega
    have pA9 := layerCost (aper 9) pV9 (pzero 9) (by omega) pA10
    have pV8 : p 8 ≤ (((bp 12+b 11)+b 10)+b 9) := by have := pvert 8 9 (by decide); omega
    have pA8 := layerCost (aper 8) pV8 (pzero 8) (by omega) pA9
    have pV7 : p 7 ≤ ((((bp 12+b 11)+b 10)+b 9)+b 8) := by have := pvert 7 8 (by decide); omega
    have pA7 := layerCost (aper 7) pV7 (pzero 7) (by omega) pA8
    have pV6 : p 6 ≤ (((((bp 12+b 11)+b 10)+b 9)+b 8)+b 7) := by have := pvert 6 7 (by decide); omega
    have pA6 := layerCost (aper 6) pV6 (pzero 6) (by omega) pA7
    have pV5 : p 5 ≤ ((((((bp 12+b 11)+b 10)+b 9)+b 8)+b 7)+b 6) := by have := pvert 5 6 (by decide); omega
    have pA5 := layerCost (aper 5) pV5 (pzero 5) (by omega) pA6
    have pV4 : p 4 ≤ (((((((bp 12+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5) := by have := pvert 4 5 (by decide); omega
    have pA4 := layerCost (aper 4) pV4 (pzero 4) (by omega) pA5
    have pV3 : p 3 ≤ ((((((((bp 12+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4) := by have := pvert 3 4 (by decide); omega
    have pA3 := layerCost (aper 3) pV3 (pzero 3) (by omega) pA4
    have pV2 : p 2 ≤ (((((((((bp 12+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3) := by have := pvert 2 3 (by decide); omega
    have pA2 := layerCost (aper 2) pV2 (pzero 2) (by omega) pA3
    have pV1 : p 1 ≤ ((((((((((bp 12+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2) := by have := pvert 1 2 (by decide); omega
    have pA1 := layerCost (aper 1) pV1 (pzero 1) (by omega) pA2
    have pV0 : p 0 ≤ (((((((((((bp 12+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1) := by have := pvert 0 1 (by decide); omega
    have pA0 := layerCost (aper 0) pV0 (pzero 0) (by omega) pA1
    have pDone : ((((((((((((0+a 11)+a 10)+a 9)+a 8)+a 7)+a 6)+a 5)+a 4)+a 3)+a 2)+a 1)+a 0) ≤ (((((((((((((bp 12+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0))^2 := pA0
    have qV12 : q 12 ≤ 0 := by simpa using Nat.le_of_eq hq
    have qDone : 0 ≤ (bq 12)^2 := (show 0 ≤ (bq 12)^2 by omega)
    have hcap : ((((((((((((bp 12+b 11)+b 10)+b 9)+b 8)+b 7)+b 6)+b 5)+b 4)+b 3)+b 2)+b 1)+b 0) + bq 12 ≤ 6 := by omega
    have hs := joinSides pDone qDone hcap
    rw [show (∑ i, a i) = a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7+a 8+a 9+a 10+a 11+a 12 by simp [Fin.sum_univ_succ, Nat.add_assoc]]
    rw [hcenter]
    omega

theorem sideCount (S B P : Finset (Fin 30)) (f : Fin 30 → Fin 30)
    (inj : Function.Injective f) (flip : ∀ c, c ∉ P → f c ∈ P)
    (closed : ∀ c ∈ S, f c ∈ S ∪ B) :
    S.card ≤ 2 * (S ∩ P).card + B.card := by
  have sub : (S \ P).image f ⊆ (S ∩ P) ∪ B := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hs, hp⟩ := Finset.mem_sdiff.mp hc
    rcases Finset.mem_union.mp (closed c hs) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, flip _ hp⟩)
    · exact Finset.mem_union_right _ h
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ inj] at bound
  have parts := Finset.card_sdiff_add_card_inter S P
  omega

theorem rowUniform (S B : Finset (Fin 30)) (f : Fin 30 → Fin 30)
    (reach : ∀ c d, ∃ n : Fin 30, f^[n.val] c = d)
    (closed : ∀ c ∈ S, f c ∈ S ∪ B) (hB : B.card = 0) :
    S = ∅ ∨ S = Finset.univ := by
  rcases S.eq_empty_or_nonempty with h | ⟨c, hc⟩
  · exact Or.inl h
  right
  have step (x : Fin 30) (hx : x ∈ S) : f x ∈ S := by
    simpa only [Finset.card_eq_zero.mp hB, Finset.union_empty] using closed x hx
  have steps (n : ℕ) : f^[n] c ∈ S := by
    induction n with
    | zero => exact hc
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  apply Finset.eq_univ_of_forall
  intro d
  obtain ⟨n, rfl⟩ := reach c d
  exact steps n.val

private theorem vertCount (S T B P : Finset (Fin 30))
    (h : ∀ c ∈ P, c ∈ S → c ∈ T ∪ B) :
    (S ∩ P).card ≤ (T ∩ P).card + (B ∩ P).card := by
  apply le_trans (Finset.card_le_card (t := (T ∩ P) ∪ (B ∩ P)) ?_) (Finset.card_union_le _ _)
  intro c hc
  obtain ⟨hs,hp⟩ := Finset.mem_inter.mp hc
  rcases Finset.mem_union.mp (h c hp hs) with ht | hb
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ht,hp⟩)
  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb,hp⟩)

private theorem emptyBound (S B : Fin 13 → Finset (Fin 30))
    (P : Finset (Fin 30)) (hp : P.card = 15) (hq : (Finset.univ \ P).card = 15)
    (f : Fin 30 → Fin 30) (inj : Function.Injective f)
    (flip : ∀ c, f c ∈ P ↔ c ∉ P)
    (reach : ∀ c d, ∃ n : Fin 30, f^[n.val] c = d)
    (hor : ∀ r c, c ∈ S r → f c ∈ S r ∪ B r)
    (down : ∀ (r t : Fin 13), t.val = r.val+1 →
      ∀ c ∈ P, c ∈ S r → c ∈ S t ∪ B t)
    (up : ∀ (r t : Fin 13), t.val = r.val+1 →
      ∀ c ∈ Finset.univ \ P, c ∈ S t → c ∈ S r ∪ B r)
    (zero : ∃ i, S i = ∅) (total : ∑ i, (B i).card ≤ 6) :
    ∑ i, (S i).card ≤ 36 := by
  let Q := Finset.univ \ P
  have qc (c : Fin 30) : c ∈ Q ↔ c ∉ P := by simp [Q]
  have split (i : Fin 13) : (B i ∩ P).card + (B i ∩ Q).card = (B i).card := by
    have h : B i ∩ Q = B i \ P := by ext; simp [Q]
    rw [h,Nat.add_comm,Finset.card_sdiff_add_card_inter]
  apply numBound (fun i => (S i).card) (fun i => (B i).card)
    (fun i => (S i ∩ P).card) (fun i => (S i ∩ Q).card)
    (fun i => (B i ∩ P).card) (fun i => (B i ∩ Q).card) split
  · intro i
    exact sideCount _ _ _ _ inj (fun c => (flip c).mpr) (hor i)
  · intro i
    apply sideCount _ _ _ _ inj _ (hor i)
    intro c hn
    exact (qc _).mpr (fun hf => hn ((qc _).mpr ((flip c).mp hf)))
  · intro i hb hv
    rcases rowUniform (S i) (B i) f reach (hor i) hb with he | he
    · simp [he]
    · simp [he,hp] at hv
  · intro i hb hv
    rcases rowUniform (S i) (B i) f reach (hor i) hb with he | he
    · simp [he]
    · simp [he,Q,hq] at hv
  · exact fun i j hij => vertCount _ _ _ _ (down i j hij)
  · exact fun i j hij => vertCount _ _ _ _ (up i j hij)
  · obtain ⟨i, hi⟩ := zero
    exact ⟨i,by simp [hi]⟩
  · exact total

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem rowSeparator (A B U : Fin 13 → Finset (Fin 30))
    (part : ∀ r c, c ∈ A r ∨ c ∈ B r ∨ c ∈ U r)
    (dis : ∀ r, Disjoint (A r) (U r))
    (hor : ∀ r c, c ∈ A r → east c ∉ U r)
    (down : ∀ (r s : Fin 13) (c : Fin 30), s.val = r.val+1 → c.val % 2=0 → c ∈ A r → c ∉ U s)
    (up : ∀ (r s : Fin 13) (c : Fin 30), s.val = r.val+1 → c.val % 2=1 → c ∈ A s → c ∉ U r)
    (ha : 37 ≤ ∑ r, (A r).card) (hu : 37 ≤ ∑ r, (U r).card) : 7 ≤ ∑ r, (B r).card := by
  by_contra! ht
  have total : ∑ i, (B i).card ≤ 6 := by omega
  obtain ⟨i,hi⟩ : ∃ i, (B i).card = 0 := by
    by_contra! hn
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 13)))
      (f := fun _ => 1) (g := fun i => (B i).card) (fun i _ => Nat.one_le_iff_ne_zero.mpr (hn i))
    simp at h
    omega
  let E := Finset.univ.filter (fun c : Fin 30 => c.val % 2=0)
  let O := Finset.univ.filter (fun c : Fin 30 => c.val % 2=1)
  have ca (r : Fin 13) (c : Fin 30) (h : c ∉ U r) : c ∈ A r ∪ B r := by
    rcases part r c with h' | h' | h'
    · exact Finset.mem_union_left _ h'
    · exact Finset.mem_union_right _ h'
    · contradiction
  have cu (r : Fin 13) (c : Fin 30) (h : c ∉ A r) : c ∈ U r ∪ B r := by
    rcases part r c with h' | h' | h'
    · contradiction
    · exact Finset.mem_union_right _ h'
    · exact Finset.mem_union_left _ h'
  have ah (r c) (hc : c ∈ A r) := ca r _ (hor r c hc)
  rcases rowUniform (A i) (B i) east eastReach (ah i) hi with h | h
  · have bound := emptyBound A B E (by decide) (by decide) east
      (by intro x y h; apply Fin.ext; have := congrArg Fin.val h; simp [east] at this; omega)
      (by decide) eastReach ah
      (fun r t rt c hc ha => ca _ _ (down r t c rt (by simpa [E] using hc) ha))
      (fun r t rt c hc ha => ca _ _ (up r t c rt (by simp [E] at hc; omega) ha))
      ⟨i,h⟩ total
    omega
  · have iu : U i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      exact Finset.disjoint_left.mp (dis i) (by simp [h]) hc
    have ew : ∀ c, east (west c) = c := by decide
    have bound := emptyBound U B O (by decide) (by decide) west
      (by intro x y h; apply Fin.ext; have := congrArg Fin.val h; simp [west] at this; omega)
      (by decide) westReach
      (fun r c hc => cu _ _ (fun ha => (hor r (west c) ha) (by rwa [ew])))
      (fun r t rt c hc hu => cu _ _ (fun ha => up r t c rt (by simpa [O] using hc) ha hu))
      (fun r t rt c hc hu => cu _ _ (fun ha => down r t c rt (by simp [O] at hc; omega) ha hu))
      ⟨i,iu⟩ total
    omega
def SeparatorStatement := ∀ (A B U : Fin 13 → Finset (Fin 30)),
  (∀ r c, c ∈ A r ∨ c ∈ B r ∨ c ∈ U r) →
  (∀ r, Disjoint (A r) (U r)) →
  (∀ r c, c ∈ A r → east c ∉ U r) →
  (∀ (r s : Fin 13) (c : Fin 30), s.val = r.val+1 → c.val % 2=0 → c ∈ A r → c ∉ U s) →
  (∀ (r s : Fin 13) (c : Fin 30), s.val = r.val+1 → c.val % 2=1 → c ∈ A s → c ∉ U r) →
  37 ≤ ∑ r, (A r).card → 37 ≤ ∑ r, (U r).card → 7 ≤ ∑ r, (B r).card

def atCell (r : Fin 13) (c : Fin 30) : Fin 390 := finProdFinEquiv (r,c)

def rowSlice (S : Rows) (r : Fin 13) : Finset (Fin 30) :=
  Finset.univ.filter (fun c => atCell r c ∈ S)

set_option maxRecDepth 10000 in
theorem rowSliceSum (S : Rows) : (∑ r, (rowSlice S r).card) = S.card := by
  let f (i : Fin 390) := if i ∈ S then 1 else 0
  have h : (∑ x : Fin 13 × Fin 30, f (finProdFinEquiv x)) = ∑ i, f i :=
    Equiv.sum_comp (finProdFinEquiv (m := 13) (n := 30)) f
  rw [Fintype.sum_prod_type] at h
  simp [f] at h
  exact h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem cellIncidence :
    (∀ r c, (atCell r (east c)).val ∈ supp (atCell r c)) ∧
    (∀ (r s : Fin 13) (c : Fin 30), s.val = r.val+1 → c.val % 2=0 →
      (atCell s c).val ∈ supp (atCell r c)) ∧
    (∀ (r s : Fin 13) (c : Fin 30), s.val = r.val+1 → c.val % 2=1 →
      (atCell r c).val ∈ supp (atCell s c)) := by
  have support (r : Fin 13) (c : Fin 30) :
      supp (atCell r c) =
        insert (c.val+30*r.val)
          (((r.val*30+(c.val+1)%30) ::
           ((if c.val % 2=0 ∧ r.val+1<13 then [c.val+30*r.val+30] else []) ++
            (if c.val % 2=1 ∧ 1≤r.val then [c.val+30*r.val-30] else []))).toFinset) := by
    have hi := (atCell r c).isLt
    have cv : (atCell r c).val % 30 = c.val := by
      change (c.val + 30*r.val) % 30 = c.val
      omega
    have rv : (atCell r c).val / 30 = r.val := by
      change (c.val + 30*r.val) / 30 = r.val
      omega
    simp [supp, tail, graph, List.getD_eq_getElem?_getD, hi, rv]
    have hstep : ((atCell r c).val + 1) % 30 = (c.val+1)%30 := by omega
    have hpar : (atCell r c).val % 2 = c.val % 2 := by omega
    rw [hstep,hpar]
    rfl
  constructor
  · intro r c
    rw [support]
    apply Finset.mem_insert_of_mem
    apply List.mem_toFinset.mpr
    apply List.mem_cons.mpr
    left
    change (c.val+1)%30 + 30*r.val = r.val*30+(c.val+1)%30
    omega
  constructor
  · intro r t c rt even
    have hr : r.val+1<13 := by omega
    rw [support]
    have hval : (atCell t c).val = c.val+30*r.val+30 := by
      change c.val+30*t.val = _
      omega
    simp [even, hr, hval]
  · intro r t c rt odd
    have ht : 1≤t.val := by omega
    rw [support]
    have hval : (atCell r c).val = c.val+30*t.val-30 := by
      change c.val+30*r.val = _
      omega
    simp [odd, ht, hval]

theorem hallFromSeparator (sep : SeparatorStatement) : HallBound := by
  intro S hs ht
  let W := S.biUnion supp
  let I : Rows := Finset.univ.filter (fun i => i.val ∈ W)
  let B := I \ S
  let U := (Finset.univ : Rows) \ I
  have sub : S ⊆ I := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_insert_self ..⟩⟩
  have bound : I.card ≤ W.card := by
    rw [← Finset.card_image_of_injective I Fin.val_injective]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hj).2
  have hB : B.card + S.card = I.card := Finset.card_sdiff_add_card_eq_card sub
  have hU : U.card + I.card = 390 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    simpa [U] using h
  have large : S.card + 7 ≤ W.card := by
    by_cases h : 37 ≤ U.card
    · have avoid {v w : Fin 390} (hv : v ∈ S) (hw : w.val ∈ supp v) : w ∉ U := by
        intro hwu
        exact (Finset.mem_sdiff.mp hwu).2 (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨v,hv,hw⟩⟩)
      have cut := sep (rowSlice S) (rowSlice B) (rowSlice U)
      have cut' : 7 ≤ B.card := by
        rw [← rowSliceSum B]
        apply cut
        · intro r c
          simp only [rowSlice, Finset.mem_filter, Finset.mem_univ, true_and, B, U,
            Finset.mem_sdiff]
          tauto
        · intro r
          apply Finset.disjoint_left.mpr
          intro c hc hu
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).2).2
            (sub (Finset.mem_filter.mp hc).2)
        · intro r c hc hu
          exact avoid (Finset.mem_filter.mp hc).2 (cellIncidence.1 r c) (Finset.mem_filter.mp hu).2
        · intro r s c hrs hpar hc hu
          exact avoid (Finset.mem_filter.mp hc).2 (cellIncidence.2.1 r s c hrs hpar)
            (Finset.mem_filter.mp hu).2
        · intro r s c hrs hpar hc hu
          exact avoid (Finset.mem_filter.mp hc).2 (cellIncidence.2.2 r s c hrs hpar)
            (Finset.mem_filter.mp hu).2
        · rwa [rowSliceSum]
        · rwa [rowSliceSum]
      omega
    · omega
  have hp : ({0,15} : Finset ℕ).card = 2 := by decide
  have := Finset.card_le_card_sdiff_add_card (s := W) (t := {0,15})
  change S.card + 5 ≤ (W \ {0,15}).card
  omega

theorem peeling : Peel := fun S P ne bound => peelRows S supp P ne bound

theorem repairing : Repair := by
  intro T m inj inc a
  apply repair T (fun i : Fin 390 => i.val) tail _ m inj inc a
  intro i _
  have hi : i.val < 13 * 30 := i.isLt
  simp [tail, graph, List.getD_eq_getElem?_getD]

end PEqualNP.Outside.L_lib_29615_aux

theorem PEqualNP.Outside.L_lib_29615 : (
  let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
    ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
      (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
        (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
          (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
        (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
        R (C1.erase (x, true) ∪ C2.erase (x, false))) →
      R C
  let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
    ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
  let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
    (List.range (k * m)).map (fun v =>
      ((v / m) * m + (v % m + 1) % m) ::
        ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
         (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
  ¬ Der (Cls (Ring 13 30) 0 15) 5 ∅) := by
  exact PEqualNP.Outside.L_lib_29615_aux.finish
    (PEqualNP.Outside.L_lib_29615_aux.hallFromSeparator PEqualNP.Outside.L_lib_29615_aux.rowSeparator)
    PEqualNP.Outside.L_lib_29615_aux.peeling PEqualNP.Outside.L_lib_29615_aux.repairing
