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

namespace PEqualNP.Outside.L_lib_29571_aux

abbrev Cl := Finset (ℕ × Bool)
abbrev Rows := Finset (Fin 308)

def graph := (List.range (11 * 28)).map fun (v : ℕ) =>
  ((v / 28) * 28 + (v % 28 + 1) % 28) ::
    ((if (v % 28) % 2 = 0 ∧ v / 28 + 1 < 11 then [v + 28] else []) ++
     (if (v % 28) % 2 = 1 ∧ 1 ≤ v / 28 then [v - 28] else []))

def tail (i : Fin 308) : Finset ℕ := (graph.getD i []).toFinset
def supp (i : Fin 308) : Finset ℕ := insert (i:ℕ) (tail i)
def units (a : ℕ → Bool) := a 0 = true ∧ a 14 = false
def rowOK (a : ℕ → Bool) (i : Fin 308) := ∃ y ∈ tail i, a y = a i
def models (a : ℕ → Bool) (S : Rows) := units a ∧ ∀ i ∈ S, rowOK a i
def satCl (a : ℕ → Bool) (C : Cl) := ∃ p ∈ C, a p.1 = p.2
def entails (S : Rows) (C : Cl) := ∀ a, models a S → satCl a C
def small (C : Cl) := ∃ S : Rows, S.card ≤ 36 ∧ entails S C

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sourceModel (S : Rows) (hs : S.card ≤ 36) : ∃ a, models a S := by
  let holes : Rows := Finset.univ.filter (fun i : Fin 308 =>
    i.val / 28 < 10 ∧ 14 ≤ i.val % 28 ∧ i.val % 2 = 0)
  have hsize : holes.card = 70 := by decide
  obtain ⟨d, hd, hds⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := holes) (by omega)
  let a (x : ℕ) := decide (x / 28 > d.val / 28 ∨ x % 28 = 0 ∨ x % 28 > d.val % 28)
  have check : ∀ d ∈ holes, units (fun x : ℕ => decide
        (x / 28 > d.val / 28 ∨ x % 28 = 0 ∨ x % 28 > d.val % 28)) ∧
      ∀ i : Fin 308, i ≠ d → rowOK (fun x : ℕ => decide
        (x / 28 > d.val / 28 ∨ x % 28 = 0 ∨ x % 28 > d.val % 28)) i := by
    unfold units rowOK
    have htail (i : Fin 308) : tail i =
        (((i.val / 28 * 28 + (i.val % 28 + 1) % 28) ::
        ((if i.val % 28 % 2 = 0 ∧ i.val / 28 + 1 < 11 then [i.val + 28] else []) ++
         (if i.val % 28 % 2 = 1 ∧ 1 ≤ i.val / 28 then [i.val - 28] else [])))).toFinset := by
      simp [tail, graph, List.getD_eq_getElem?_getD, i.isLt]
    simp_rw [htail]
    intro z hz
    have hh := (Finset.mem_filter.mp hz).2
    change z.val / 28 < 10 ∧ 14 ≤ z.val % 28 ∧ z.val % 2 = 0 at hh
    have ze : z.val % 28 % 2 = 0 := by omega
    constructor
    · constructor <;> simp <;> omega
    · intro i ine
      let eastV := i.val / 28 * 28 + (i.val % 28 + 1) % 28
      have he := Nat.mod_lt i.val (by decide : 0 < 28)
      have hz' := Nat.mod_lt z.val (by decide : 0 < 28)
      have il := i.isLt
      by_cases hc : (eastV / 28 > z.val / 28 ∨ eastV % 28 = 0 ∨ eastV % 28 > z.val % 28) ↔
        (i.val / 28 > z.val / 28 ∨ i.val % 28 = 0 ∨ i.val % 28 > z.val % 28)
      · exact ⟨eastV, List.mem_toFinset.mpr List.mem_cons_self, decide_eq_decide.mpr hc⟩
      · have ne : i.val ≠ z.val := fun h => ine (Fin.ext h)
        have sides : i.val % 28 = 0 ∨ i.val % 28 = z.val % 28 := by dsimp [eastV] at hc; omega
        have below : i.val / 28 ≤ z.val / 28 := by dsimp [eastV] at hc; omega
        have parity : i.val % 28 % 2 = 0 := by rcases sides with h | h <;> simp [h,ze]
        have vert : i.val % 28 % 2 = 0 ∧ i.val / 28 + 1 < 11 := ⟨parity,by omega⟩
        refine ⟨i.val + 28, ?_, decide_eq_decide.mpr ?_⟩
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
  S.card + 5 ≤ (S.biUnion supp \ {0,14}).card

def Peel := ∀ (S : Rows) (P : Finset ℕ), S.Nonempty → S.card ≤ (S.biUnion supp \ P).card →
    ∃ T : Rows, T.Nonempty ∧ T ⊆ S ∧ ∃ m : T → ℕ, Function.Injective m ∧
      ∀ i : T, m i ∈ supp i ∧ m i ∉ P ∧ ∀ j ∈ S \ T, m i ∉ supp j

def Repair := ∀ (T : Rows) (m : T → ℕ), Function.Injective m → (∀ i : T, m i ∈ supp i) →
  ∀ a : ℕ → Bool, ∃ b : ℕ → Bool, (∀ x, x ∉ Set.range m → b x = a x) ∧ ∀ i ∈ T, rowOK b i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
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
  let P : Finset ℕ := {0,14} ∪ V
  have hb := hall U (by omega) ((Finset.card_le_card sub).trans hsize)
  have hv : V.card ≤ 5 := Finset.card_image_le.trans hwidth
  have bound : U.card ≤ (U.biUnion supp \ P).card := by
    have eqn : U.biUnion supp \ P = (U.biUnion supp \ {0,14}) \ V := by
      ext y
      simp only [P, Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hy,h⟩ => ⟨⟨hy, fun e => h (.inl e)⟩, fun e => h (.inr e)⟩,
        fun ⟨⟨hy,hb⟩,hv⟩ => ⟨hy, fun e => e.elim hb hv⟩⟩
    rw [eqn]
    have := Finset.le_card_sdiff V (U.biUnion supp \ {0,14})
    omega
  obtain ⟨T,ht,htU,m,hm,hmate⟩ := peel U P ne bound
  have keep : entails (U \ T) C := by
    intro a ha
    obtain ⟨b,hfix,hgood⟩ := repair T m hm (fun i => (hmate i).1) a
    have fixed (x : ℕ) (hx : x ∈ P) : b x = a x := hfix _ (by
      rintro ⟨i,rfl⟩
      exact (hmate i).2.1 hx)
    have keepRow (j : Fin 308) (hj : j ∈ U \ T) (y : ℕ) (hy : y ∈ supp j) : b y = a y := by
      apply hfix
      rintro ⟨i,rfl⟩
      exact (hmate i).2.2 j hj hy
    have modB : models b U := by
      refine ⟨⟨(fixed 0 (by simp [P])).trans ha.1.1, (fixed 14 (by simp [P])).trans ha.1.2⟩,?_⟩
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
  ([{(0,true)}, {(14,false)}] : List Cl) ++
    (List.range graph.length).map (fun w =>
      insert (w,false) ((graph.getD w []).toFinset.image (fun y => (y,true)))) ++
    (List.range graph.length).map (fun w =>
      insert (w,true) ((graph.getD w []).toFinset.image (fun y => (y,false))))

theorem small_inputs : ∀ D ∈ inputList, small D := by
  intro D hd
  simp only [inputList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hd
  have gl : graph.length = 308 := by simp [graph]
  rcases hd with ((rfl | rfl) | ⟨w,hw,rfl⟩) | ⟨w,hw,rfl⟩
  · exact ⟨∅, by simp, fun a h => ⟨(0,true), by simp, h.1.1⟩⟩
  · exact ⟨∅, by simp, fun a h => ⟨(14,false), by simp, h.1.2⟩⟩
  · let i : Fin 308 := ⟨w, by omega⟩
    refine ⟨{i}, by simp, ?_⟩
    intro a h
    obtain ⟨y, hy, ey⟩ := h.2 i (by simp)
    cases hw' : a w with
    | false => exact ⟨(w,false), Finset.mem_insert_self .., hw'⟩
    | true => exact ⟨(y,true), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy), ey.trans hw'⟩
  · let i : Fin 308 := ⟨w, by omega⟩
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

def east (c : Fin 28) : Fin 28 := ⟨(c.val+1) % 28, by omega⟩

private def west (c : Fin 28) : Fin 28 := ⟨(c.val+27) % 28, by omega⟩

private theorem eastReach : ∀ c d : Fin 28, ∃ n : Fin 28, east^[n.val] c = d := by
  intro c d
  have iterate (n : Nat) : (east^[n] c).val = (c.val+n)%28 := by
    induction n with
    | zero => simp [Nat.mod_eq_of_lt c.isLt]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change ((east^[n] c).val+1)%28 = _
      rw [ih]
      omega
  refine ⟨⟨(d.val+28-c.val)%28, Nat.mod_lt _ (by decide)⟩, Fin.ext ?_⟩
  rw [iterate]
  simp only
  omega

private theorem westReach : ∀ c d : Fin 28, ∃ n : Fin 28, west^[n.val] c = d := by
  intro c d
  have iterate (n : Nat) : (west^[n] c).val = (c.val+27*n)%28 := by
    induction n with
    | zero => simp [Nat.mod_eq_of_lt c.isLt]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change ((west^[n] c).val+27)%28 = _
      rw [ih]
      omega
  refine ⟨⟨(c.val+28-d.val)%28, Nat.mod_lt _ (by decide)⟩, Fin.ext ?_⟩
  rw [iterate]
  simp only
  omega
def linked {ι : Type*} (v b : ι → Nat) (W : Nat) : List ι → Prop
  | [] => True
  | i :: js => v i ≤ W ∧ linked v b (v i + b i) js
theorem linkedMono {ι : Type*} (v b : ι → Nat) {u w : Nat} (h : u ≤ w)
    (xs : List ι) (ok : linked v b u xs) : linked v b w xs := by
  cases xs with
  | nil => trivial
  | cons i js => exact ⟨ok.1.trans h,ok.2⟩

theorem pathBound {ι : Type*} (a b v : ι → Nat) (cap : Nat)
    (step : ∀ i W, v i ≤ W → W ≤ cap → W^2 + a i ≤ (W+b i)^2)
    (xs : List ι) (w : Nat) (budget : w + (xs.map b).sum ≤ cap)
    (path : linked v b w xs) : w^2 + (xs.map a).sum ≤ (w+(xs.map b).sum)^2 := by
  induction xs generalizing w with
  | nil => simp
  | cons i js ih =>
    change w + (b i + (js.map b).sum) ≤ cap at budget
    have head := step i w path.1 (by omega)
    have tail := ih (w+b i) (by omega) (linkedMono v b (Nat.add_le_add_right path.1 _) js path.2)
    change w^2 + (a i + (js.map a).sum) ≤ (w+(b i+(js.map b).sum))^2
    rw [← Nat.add_assoc w]
    omega

def edgesOk {ι : Type*} (edge : ι → ι → Bool) (s : ι) : List ι → Bool
  | [] => true
  | j :: js => edge s j && edgesOk edge j js

theorem adjacentLink {ι : Type*} (edge : ι → ι → Bool)
    (v b : ι → Nat) (next : ∀ i j, edge i j = true → v j ≤ v i + b i)
    (s : ι) (xs : List ι) (ok : edgesOk edge s xs = true) :
    linked v b (v s+b s) xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons i js ih =>
    obtain ⟨h,t⟩ : edge s i = true ∧ edgesOk edge i js = true := by simpa only [edgesOk, Bool.and_eq_true] using ok
    exact ⟨next s i h,ih i t⟩

theorem raiseCost {ι : Type*} (v b c : ι → Nat) (le : ∀ i, b i ≤ c i)
    (xs : List ι) (w : Nat) (h : linked v b w xs) : linked v c w xs := by
  induction xs generalizing w with
  | nil => trivial
  | cons i js ih =>
    exact ⟨h.1, linkedMono v c (Nat.add_le_add_left (le i) _) js (ih _ h.2)⟩

private lemma layerCost {a v b W area : ℕ} (h : a ≤ 2*v+b) (hv : v ≤ W)
    (hzero : b = 0 → v < 14 → a = 0) (hW : W ≤ 6) (harea : area ≤ W^2) :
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
private lemma numBound (a b p q bp bq : Fin 11 → ℕ)
    (split : ∀ i, bp i + bq i = b i)
    (aper : ∀ i, a i ≤ 2*p i+b i)
    (aqer : ∀ i, a i ≤ 2*q i+b i)
    (pzero : ∀ i, b i = 0 → p i < 14 → a i = 0)
    (qzero : ∀ i, b i = 0 → q i < 14 → a i = 0)
    (pvert : ∀ i j : Fin 11, j.val=i.val+1 → p i ≤ p j + bp j)
    (qvert : ∀ i j : Fin 11, j.val=i.val+1 → q j ≤ q i + bq i)
    (zero : ∃ i, a i = 0 ∧ p i = 0 ∧ q i = 0)
    (total : ∑ i, b i ≤ 6) : ∑ i, a i ≤ 36 := by
  rcases zero with ⟨z,hz,hp,hq⟩
  let left (i : Fin 11) := ((List.finRange 11).take i.val).reverse
  let right (i : Fin 11) := (List.finRange 11).drop (i.val+1)
  let down (i j : Fin 11) := decide (i.val = j.val+1)
  let up (i j : Fin 11) := decide (j.val = i.val+1)
  have indexed : ∀ i, (left i).reverse ++ [i] ++ right i = List.finRange 11 := by decide
  have descent : ∀ i, edgesOk down i (left i) = true := by decide
  have ascent : ∀ i, edgesOk up i (right i) = true := by decide
  have parts (f : Fin 11 → Nat) :
      ((left z).map f).sum + f z + ((right z).map f).sum = ∑ i, f i := by
    have h := congrArg (fun l : List (Fin 11) => (l.map f).sum) (indexed z)
    rw [Fin.sum_univ_def]; simpa [List.map_reverse, List.sum_reverse, Nat.add_assoc] using h
  have lp := adjacentLink down p bp (fun i j h => pvert j i (of_decide_eq_true h)) z (left z) (descent z)
  have lq := adjacentLink up q bq (fun i j h => qvert i j (of_decide_eq_true h)) z (right z) (ascent z)
  rw [hp, Nat.zero_add] at lp
  rw [hq, Nat.zero_add] at lq
  have BP (i) : bp i ≤ b i := by have := split i; omega
  have BQ (i) : bq i ≤ b i := by have := split i; omega
  have budget : bp z + ((left z).map b).sum + (bq z + ((right z).map b).sum) ≤ 6 := by
    have h := parts b
    have hs := split z
    omega
  have leftCost := pathBound a b p 6 (fun i W hv hw => by
    have h := layerCost (aper i) hv (pzero i) hw (Nat.le_refl (W^2))
    omega) (left z) (bp z) (by omega) (raiseCost p bp b BP _ _ lp)
  have rightCost := pathBound a b q 6 (fun i W hv hw => by
    have h := layerCost (aqer i) hv (qzero i) hw (Nat.le_refl (W^2))
    omega) (right z) (bq z) (by omega) (raiseCost q bq b BQ _ _ lq)
  have combined := joinSides (show ((left z).map a).sum ≤ _ by omega)
    (show ((right z).map a).sum ≤ _ by omega) budget
  have count := parts a
  omega

theorem sideCount (S B P : Finset (Fin 28)) (f : Fin 28 → Fin 28)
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

theorem rowUniform (S B : Finset (Fin 28)) (f : Fin 28 → Fin 28)
    (reach : ∀ c d, ∃ n : Fin 28, f^[n.val] c = d)
    (closed : ∀ c ∈ S, f c ∈ S ∪ B) (hB : B.card = 0) :
    S = ∅ ∨ S = Finset.univ := by
  rcases S.eq_empty_or_nonempty with h | ⟨c, hc⟩
  · exact Or.inl h
  right
  have step (x : Fin 28) (hx : x ∈ S) : f x ∈ S := by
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

private theorem vertCount (S T B P : Finset (Fin 28))
    (h : ∀ c ∈ P, c ∈ S → c ∈ T ∪ B) :
    (S ∩ P).card ≤ (T ∩ P).card + (B ∩ P).card := by
  apply le_trans (Finset.card_le_card (t := (T ∩ P) ∪ (B ∩ P)) ?_) (Finset.card_union_le _ _)
  intro c hc
  obtain ⟨hs,hp⟩ := Finset.mem_inter.mp hc
  rcases Finset.mem_union.mp (h c hp hs) with ht | hb
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ht,hp⟩)
  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb,hp⟩)

private theorem emptyBound (S B : Fin 11 → Finset (Fin 28))
    (P : Finset (Fin 28)) (hp : P.card = 14) (hq : (Finset.univ \ P).card = 14)
    (f : Fin 28 → Fin 28) (inj : Function.Injective f)
    (flip : ∀ c, f c ∈ P ↔ c ∉ P)
    (reach : ∀ c d, ∃ n : Fin 28, f^[n.val] c = d)
    (hor : ∀ r c, c ∈ S r → f c ∈ S r ∪ B r)
    (down : ∀ (r t : Fin 11), t.val = r.val+1 →
      ∀ c ∈ P, c ∈ S r → c ∈ S t ∪ B t)
    (up : ∀ (r t : Fin 11), t.val = r.val+1 →
      ∀ c ∈ Finset.univ \ P, c ∈ S t → c ∈ S r ∪ B r)
    (zero : ∃ i, S i = ∅) (total : ∑ i, (B i).card ≤ 6) :
    ∑ i, (S i).card ≤ 36 := by
  let Q := Finset.univ \ P
  have qc (c : Fin 28) : c ∈ Q ↔ c ∉ P := by simp [Q]
  have split (i : Fin 11) : (B i ∩ P).card + (B i ∩ Q).card = (B i).card := by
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
theorem rowSeparator (A B U : Fin 11 → Finset (Fin 28))
    (part : ∀ r c, c ∈ A r ∨ c ∈ B r ∨ c ∈ U r)
    (dis : ∀ r, Disjoint (A r) (U r))
    (hor : ∀ r c, c ∈ A r → east c ∉ U r)
    (down : ∀ (r s : Fin 11) (c : Fin 28), s.val = r.val+1 → c.val % 2=0 → c ∈ A r → c ∉ U s)
    (up : ∀ (r s : Fin 11) (c : Fin 28), s.val = r.val+1 → c.val % 2=1 → c ∈ A s → c ∉ U r)
    (ha : 37 ≤ ∑ r, (A r).card) (hu : 37 ≤ ∑ r, (U r).card) : 7 ≤ ∑ r, (B r).card := by
  by_contra! ht
  have total : ∑ i, (B i).card ≤ 6 := by omega
  obtain ⟨i,hi⟩ : ∃ i, (B i).card = 0 := by
    by_contra! hn
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 11)))
      (f := fun _ => 1) (g := fun i => (B i).card) (fun i _ => Nat.one_le_iff_ne_zero.mpr (hn i))
    simp at h
    omega
  let E := Finset.univ.filter (fun c : Fin 28 => c.val % 2=0)
  let O := Finset.univ.filter (fun c : Fin 28 => c.val % 2=1)
  have ca (r : Fin 11) (c : Fin 28) (h : c ∉ U r) : c ∈ A r ∪ B r := by
    rcases part r c with h' | h' | h'
    · exact Finset.mem_union_left _ h'
    · exact Finset.mem_union_right _ h'
    · exact (h h').elim
  have cu (r : Fin 11) (c : Fin 28) (h : c ∉ A r) : c ∈ U r ∪ B r := by
    rcases part r c with h' | h' | h'
    · exact (h h').elim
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
def SeparatorStatement := ∀ (A B U : Fin 11 → Finset (Fin 28)),
  (∀ r c, c ∈ A r ∨ c ∈ B r ∨ c ∈ U r) →
  (∀ r, Disjoint (A r) (U r)) →
  (∀ r c, c ∈ A r → east c ∉ U r) →
  (∀ (r s : Fin 11) (c : Fin 28), s.val = r.val+1 → c.val % 2=0 → c ∈ A r → c ∉ U s) →
  (∀ (r s : Fin 11) (c : Fin 28), s.val = r.val+1 → c.val % 2=1 → c ∈ A s → c ∉ U r) →
  37 ≤ ∑ r, (A r).card → 37 ≤ ∑ r, (U r).card → 7 ≤ ∑ r, (B r).card

def atCell (r : Fin 11) (c : Fin 28) : Fin 308 := finProdFinEquiv (r,c)

def rowSlice (S : Rows) (r : Fin 11) : Finset (Fin 28) :=
  Finset.univ.filter (fun c => atCell r c ∈ S)

set_option maxRecDepth 10000 in
theorem rowSliceSum (S : Rows) : (∑ r, (rowSlice S r).card) = S.card := by
  let f (i : Fin 308) := if i ∈ S then 1 else 0
  have h : (∑ x : Fin 11 × Fin 28, f (finProdFinEquiv x)) = ∑ i, f i :=
    Equiv.sum_comp (finProdFinEquiv (m := 11) (n := 28)) f
  rw [Fintype.sum_prod_type] at h
  simp [f] at h
  exact h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem cellIncidence :
    (∀ r c, (atCell r (east c)).val ∈ supp (atCell r c)) ∧
    (∀ (r s : Fin 11) (c : Fin 28), s.val = r.val+1 → c.val % 2=0 →
      (atCell s c).val ∈ supp (atCell r c)) ∧
    (∀ (r s : Fin 11) (c : Fin 28), s.val = r.val+1 → c.val % 2=1 →
      (atCell r c).val ∈ supp (atCell s c)) := by
  have support (r : Fin 11) (c : Fin 28) :
      supp (atCell r c) =
        insert (c.val+28*r.val)
          (((r.val*28+(c.val+1)%28) ::
           ((if c.val % 2=0 ∧ r.val+1<11 then [c.val+28*r.val+28] else []) ++
            (if c.val % 2=1 ∧ 1≤r.val then [c.val+28*r.val-28] else []))).toFinset) := by
    have hi := (atCell r c).isLt
    have cv : (atCell r c).val % 28 = c.val := by
      change (c.val + 28*r.val) % 28 = c.val
      omega
    have rv : (atCell r c).val / 28 = r.val := by
      change (c.val + 28*r.val) / 28 = r.val
      omega
    simp [supp, tail, graph, List.getD_eq_getElem?_getD, hi, rv]
    have hstep : ((atCell r c).val + 1) % 28 = (c.val+1)%28 := by omega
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
    change (c.val+1)%28 + 28*r.val = r.val*28+(c.val+1)%28
    omega
  constructor
  · intro r t c rt even
    have hr : r.val+1<11 := by omega
    rw [support]
    have hval : (atCell t c).val = c.val+28*r.val+28 := by
      change c.val+28*t.val = _
      omega
    simp [even, hr, hval]
  · intro r t c rt odd
    have ht : 1≤t.val := by omega
    rw [support]
    have hval : (atCell r c).val = c.val+28*t.val-28 := by
      change c.val+28*r.val = _
      omega
    simp [odd, ht, hval]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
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
  have hU : U.card + I.card = 308 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    simpa [U] using h
  have large : S.card + 7 ≤ W.card := by
    by_cases h : 37 ≤ U.card
    · have avoid {v w : Fin 308} (hv : v ∈ S) (hw : w.val ∈ supp v) : w ∉ U := by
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
          by_cases ins : atCell r c ∈ S
          · exact Or.inl ins
          · by_cases ini : atCell r c ∈ I
            · exact Or.inr (Or.inl ⟨ini,ins⟩)
            · exact Or.inr (Or.inr ini)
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
        · exact hs.trans_eq (rowSliceSum S).symm
        · exact h.trans_eq (rowSliceSum U).symm
      omega
    · omega
  have hp : ({0,14} : Finset ℕ).card = 2 := by decide
  have := Finset.card_le_card_sdiff_add_card (s := W) (t := {0,14})
  change S.card + 5 ≤ (W \ {0,14}).card
  omega

theorem peeling : Peel := fun S P ne bound => peelRows S supp P ne bound

theorem repairing : Repair := by
  intro T m inj inc a
  apply repair T (fun i : Fin 308 => i.val) tail _ m inj inc a
  intro i _
  have hi : i.val < 11 * 28 := i.isLt
  simp [tail, graph, List.getD_eq_getElem?_getD]

end PEqualNP.Outside.L_lib_29571_aux

theorem PEqualNP.Outside.L_lib_29571 : (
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
  ¬ Der (Cls (Ring 11 28) 0 14) 5 ∅)  := by
  exact PEqualNP.Outside.L_lib_29571_aux.finish
    (PEqualNP.Outside.L_lib_29571_aux.hallFromSeparator PEqualNP.Outside.L_lib_29571_aux.rowSeparator)
    PEqualNP.Outside.L_lib_29571_aux.peeling PEqualNP.Outside.L_lib_29571_aux.repairing
