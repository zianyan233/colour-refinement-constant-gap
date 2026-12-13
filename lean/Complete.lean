import TiedFast
import TiedBridge

namespace TiedTips
open Vtx

def SimpleAt {V : Type} (S : V → Prop) (N : V → List V) (v : V) : Prop :=
  (N v).Nodup ∧ v ∉ N v ∧ ∀ w ∈ N v, S w ∧ v ∈ N w

def Safe {V : Type} (S : V → Prop) (N : V → List V) : Prop :=
  ∀ v, S v → SimpleAt S N v

def valid (h : Nat) : Vtx → Prop
  | A j _ | B j _ | C j _ => 1 ≤ j ∧ j ≤ h
  | D _ => True

variable {h j : Nat}

theorem railBound (h : Nat) (v : Vtx) : (rail h v).length ≤ 3 := by
  cases v <;> simp only [rail]
  all_goals first | exact Nat.le_refl _ | (split <;> first | exact Nat.le_refl _ | split <;> simp)

theorem railThin (hh : 2 ≤ h) (v : Vtx) : (rail h v).length = 2 ↔
    ∃ b, v = A h b ∨ v = B h b ∨ v = C h b := by
  cases v with
  | D b => simp [rail]
  | A j b | B j b | C j b =>
    by_cases e : j = 1
    · subst j; simp [rail,show 1 ≠ h by omega]
    by_cases d : j = h
    · subst j; simp [rail,e]
    · simp [rail,e,d]

theorem railGoodD (hh : 2 ≤ h) (b : Bool) :
    SimpleAt (valid h) (rail h) (D b) := by
  cases b <;> simp [SimpleAt,rail,valid,show 1 ≤ h by omega]


theorem upA (lo : 1 ≤ j) (hi : j < h) (b : Bool) :
    A j b ∈ rail h (A (j+1) b) := by
  by_cases last : j+1 = h
  · rw [show rail h (A (j+1) b) = [A (j+1-1) b,B h b] by simp only [rail,if_neg (show j+1 ≠ 1 by omega),if_pos last]]; simp
  · simp [rail,last,show j ≠ 0 by omega]

theorem downA (lo : 1 < j) (hi : j ≤ h) (b : Bool) :
    A j b ∈ rail h (A (j-1) b) := by
  by_cases first : j-1 = 1
  · have : j = 2 := by omega
    subst j
    simp [rail]
  · simp [rail, first, show j-1 ≠ h by omega, show j-1+1=j by omega]

theorem railGoodA (hh : 2 ≤ h) (lo : 1 ≤ j) (hi : j ≤ h) (b : Bool) :
    SimpleAt (valid h) (rail h) (A j b) := by
  unfold SimpleAt
  by_cases first : j = 1
  · subst j
    have nxt := upA (h:=h) (j:=1) (by omega) (by omega) b
    rw [show rail h (A 1 b) = [A 2 b,spoke b false,spoke b true] from rfl]
    cases b <;> simp [valid,spoke,hh,hi,nxt]
      <;> simp_all [rail]
  by_cases last : j = h
  · subst j
    have prv := downA (h:=h) (j:=h) (by omega) (by omega) b
    rw [show rail h (A h b) = [A (h-1) b,B h b] by simp [rail,first]]
    cases b <;> simp [valid,lo,show h ≠ h-1 by omega,
      show 1 ≤ h-1 by omega,show h-1 ≤ h by omega,prv]
      <;> simp_all [rail] <;> omega
  have prv := downA (h:=h) (j:=j) (by omega) hi b
  have nxt := upA (h:=h) (j:=j) lo (by omega) b
  have rev : A j b ∈ rail h (A j (!b)) := by simp [rail,first,last]
  rw [show rail h (A j b) = [A (j-1) b,A (j+1) b,A j (!b)] by simp [rail,first,last]]
  refine ⟨?_,?_,?_⟩
  · cases b <;> simp <;> omega
  · cases b <;> simp <;> omega
  · rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨⟨⟨by omega,by omega⟩,prv⟩,⟨⟨by omega,by omega⟩,nxt⟩,
      ⟨⟨lo,hi⟩,rev⟩,fun _ e => (List.not_mem_nil e).elim⟩

theorem upB (lo : 1 ≤ j) (hi : j < h) (b : Bool) :
    B j b ∈ rail h (B (j+1) b) := by
  by_cases last : j+1 = h
  · rw [show rail h (B (j+1) b) = [B (j+1-1) b,A h b] by simp only [rail,if_neg (show j+1 ≠ 1 by omega),if_pos last]]; simp
  · simp [rail,last,show j ≠ 0 by omega]

theorem downB (lo : 1 < j) (hi : j ≤ h) (b : Bool) :
    B j b ∈ rail h (B (j-1) b) := by
  by_cases first : j-1 = 1
  · have : j = 2 := by omega
    subst j
    simp [rail]
  · simp [rail, first, show j-1 ≠ h by omega, show j-1+1=j by omega]

theorem railGoodB (hh : 2 ≤ h) (lo : 1 ≤ j) (hi : j ≤ h) (b : Bool) :
    SimpleAt (valid h) (rail h) (B j b) := by
  unfold SimpleAt
  by_cases first : j = 1
  · subst j
    have nxt := upB (h:=h) (j:=1) (by omega) (by omega) b
    rw [show rail h (B 1 b) = [B 2 b,D b,A 1 false] from rfl]
    cases b <;> simp [valid,hh,hi,nxt]
      <;> simp_all [rail,spoke]
  by_cases last : j = h
  · subst j
    have prv := downB (h:=h) (j:=h) (by omega) (by omega) b
    rw [show rail h (B h b) = [B (h-1) b,A h b] by simp [rail,first]]
    cases b <;> simp [valid,lo,show h ≠ h-1 by omega,
      show 1 ≤ h-1 by omega,show h-1 ≤ h by omega,prv]
      <;> simp_all [rail] <;> omega
  have prv := downB (h:=h) (j:=j) (by omega) hi b
  have nxt := upB (h:=h) (j:=j) lo (by omega) b
  have rev : B j b ∈ rail h (B j (!b)) := by simp [rail,first,last]
  rw [show rail h (B j b) = [B (j-1) b,B (j+1) b,B j (!b)] by simp [rail,first,last]]
  refine ⟨?_,?_,?_⟩
  · cases b <;> simp <;> omega
  · cases b <;> simp <;> omega
  · rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨⟨⟨by omega,by omega⟩,prv⟩,⟨⟨by omega,by omega⟩,nxt⟩,
      ⟨⟨lo,hi⟩,rev⟩,fun _ e => (List.not_mem_nil e).elim⟩

theorem upC (lo : 1 ≤ j) (hi : j < h) (b : Bool) :
    C j b ∈ rail h (C (j+1) b) := by
  by_cases last : j+1 = h
  · rw [show rail h (C (j+1) b) = [C (j+1-1) b,C h (!b)] by simp only [rail,if_neg (show j+1 ≠ 1 by omega),if_pos last]]; simp
  · simp [rail,last,show j ≠ 0 by omega]

theorem downC (lo : 1 < j) (hi : j ≤ h) (b : Bool) :
    C j b ∈ rail h (C (j-1) b) := by
  by_cases first : j-1 = 1
  · have : j = 2 := by omega
    subst j
    simp [rail]
  · simp [rail, first, show j-1 ≠ h by omega, show j-1+1=j by omega]

theorem railGoodC (hh : 2 ≤ h) (lo : 1 ≤ j) (hi : j ≤ h) (b : Bool) :
    SimpleAt (valid h) (rail h) (C j b) := by
  unfold SimpleAt
  by_cases first : j = 1
  · subst j
    have nxt := upC (h:=h) (j:=1) (by omega) (by omega) b
    rw [show rail h (C 1 b) = [C 2 b,D b,A 1 true] from rfl]
    cases b <;> simp [valid,hh,hi,nxt]
      <;> simp_all [rail,spoke]
  by_cases last : j = h
  · subst j
    have prv := downC (h:=h) (j:=h) (by omega) (by omega) b
    rw [show rail h (C h b) = [C (h-1) b,C h (!b)] by simp [rail,first]]
    cases b <;> simp [valid,lo,show h-1 ≠ h by omega, show h ≠ h-1 by omega,
      show 1 ≤ h-1 by omega,show h-1 ≤ h by omega,prv]
      <;> simp_all [rail] <;> omega
  have prv := downC (h:=h) (j:=j) (by omega) hi b
  have nxt := upC (h:=h) (j:=j) lo (by omega) b
  have rev : C j b ∈ rail h (C j (!b)) := by simp [rail,first,last]
  rw [show rail h (C j b) = [C (j-1) b,C (j+1) b,C j (!b)] by simp [rail,first,last]]
  refine ⟨?_,?_,?_⟩
  · cases b <;> simp <;> omega
  · cases b <;> simp <;> omega
  · rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨⟨⟨by omega,by omega⟩,prv⟩,⟨⟨by omega,by omega⟩,nxt⟩,
      ⟨⟨lo,hi⟩,rev⟩,fun _ e => (List.not_mem_nil e).elim⟩

theorem railSafe (hh : 2 ≤ h) : Safe (valid h) (rail h) := by
  intro v hv
  cases v with
  | D b => exact railGoodD hh b
  | A j b => exact railGoodA hh hv.1 hv.2 b
  | B j b => exact railGoodB hh hv.1 hv.2 b
  | C j b => exact railGoodC hh hv.1 hv.2 b

end TiedTips

namespace TiedTips
open Site

variable {V : Type} {S : V → Prop} {N : V → List V} {L p : Nat} {σ : V → V}

def active (S : V → Prop) (N : V → List V) (L p : Nat) : Site V → Prop
  | core v => S v
  | arm v _ j => (S v ∧ (N v).length = 2) ∧ (1 ≤ j ∧ j ≤ L)
  | pad i => 1 ≤ i ∧ i ≤ p

theorem coreOK (good : Safe S N) (long : 1 ≤ L) (v : V) (hv : S v) :
    SimpleAt (active S N L p) (wire N L σ) (core v) := by
  obtain ⟨nd,ne,r⟩ := good v hv
  have m : ((N v).map core).Nodup :=
    List.Pairwise.map core (fun _ _ e h => e (Site.core.inj h)) nd
  have back : ∀ z ∈ (N v).map core,
      active S N L p z ∧ core v ∈ wire N L σ z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨ok,rev⟩ := r x hx
    refine ⟨ok,?_⟩
    have i : core v ∈ (N x).map core := List.mem_map_of_mem rev
    simp only [wire]
    split
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ i)
    · exact i
  have n : core v ∉ (N v).map core := by
    intro e
    obtain ⟨x,hx,he⟩ := List.mem_map.mp e
    exact ne ((Site.core.inj he) ▸ hx)
  unfold SimpleAt
  by_cases thin : (N v).length = 2
  · rw [show wire N L σ (core v) =
       arm v false 1 :: arm v true 1 :: (N v).map core by simp [wire,thin]]
    refine ⟨?_,?_,?_⟩
    · simp [m,List.nodup_cons]
    · simpa only [List.mem_cons, reduceCtorEq, false_or] using n
    · rw [List.forall_mem_cons,List.forall_mem_cons]
      refine ⟨⟨⟨⟨hv,thin⟩,Nat.le_refl _,long⟩,?_⟩,⟨⟨⟨hv,thin⟩,Nat.le_refl _,long⟩,?_⟩,back⟩
      all_goals simp [wire]
  · rw [show wire N L σ (core v) = (N v).map core by simp [wire,thin]]
    exact ⟨m,n,back⟩

def Link {W : Type} (R : W → Prop) (F : W → List W) (v w : W) : Prop :=
  v ≠ w ∧ R w ∧ v ∈ F w

theorem twoGood {W : Type} {R : W → Prop} {F : W → List W} {v a b : W}
    (row : F v = [a,b]) (l : Link R F v a) (r : Link R F v b) (ne : a ≠ b) :
    SimpleAt R F v := by
  unfold SimpleAt
  rw [row]
  refine ⟨by simp [ne],by simp [l.1,r.1],?_⟩
  rw [List.forall_mem_cons,List.forall_mem_cons]
  exact ⟨l.2,r.2,fun _ e => (List.not_mem_nil e).elim⟩

theorem wireOK
    (good : Safe S N) (long : 1 ≤ L)
    (closed : ∀ v, S v → (N v).length = 2 →
      (S (σ v) ∧ (N (σ v)).length = 2) ∧ σ (σ v) = v) :
    Safe (active S N L p) (wire N L σ) := by
  intro u hu
  cases u with
  | pad a => simp [SimpleAt,wire]
  | core v => exact coreOK good long v hu
  | arm v b j =>
    obtain ⟨⟨hv,d⟩,lo,hi⟩ := hu
    refine twoGood (a:=if j = 1 then core v else arm v b (j-1))
      (b:=if j = L then arm (σ v) (!b) j else arm v b (j+1)) rfl ?_ ?_ ?_
    · split
      · subst j
        refine ⟨by simp, hv,?_⟩
        cases b <;> simp [wire,d]
      · refine ⟨by simp [show j ≠ j-1 by omega],
          ⟨⟨hv,d⟩,by omega,by omega⟩,?_⟩
        simp [wire,show j-1 ≠ L by omega,show j-1+1=j by omega]
    · split
      · subst j
        obtain ⟨pair,inv⟩ := closed v hv d
        refine ⟨by cases b <;> simp, ⟨pair,lo,hi⟩,?_⟩
        simp [wire,inv]
      · refine ⟨by simp,⟨⟨hv,d⟩,by omega,by omega⟩,?_⟩
        simp [wire,show j ≠ 0 by omega]
    · split <;> split <;> simp <;> omega

end TiedTips

namespace TiedTips
open Vtx Site

def sections {V : Type} (f : Nat → List V) : Nat → List V
  | 0 => []
  | n+1 => f (n+1) ++ sections f n

variable {V : Type} {f : Nat → List V} {n i k : Nat} {v : V}

theorem inSection : v ∈ sections f n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ v ∈ f i := by
  induction n with
  | zero =>
    simp only [sections,List.not_mem_nil,false_iff]
    rintro ⟨i,lo,hi,_⟩
    omega
  | succ n ih =>
    rw [sections,List.mem_append,ih]
    constructor
    · rintro (e|⟨i,lo,hi,mem⟩)
      · exact ⟨n+1,by omega,by omega,e⟩
      · exact ⟨i,lo,by omega,mem⟩
    · rintro ⟨i,lo,hi,mem⟩
      by_cases e : i = n+1
      · subst i; exact Or.inl mem
      · exact Or.inr ⟨i,lo,by omega,mem⟩

theorem sectionSize (lens : ∀ i, (f i).length = k) :
    (sections f n).length = k*n := by
  induction n with
  | zero => simp [sections]
  | succ n ih =>
    rw [sections,List.length_append,lens,ih,Nat.mul_succ,Nat.add_comm]

theorem sectionUnique (loc : V → Nat) (pos : ∀ i, ∀ x ∈ f i, loc x = i)
    (each : ∀ i, (f i).Nodup) : (sections f n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [sections,List.nodup_append]
    refine ⟨each _,ih,?_⟩
    intro a ha b hb e
    subst b
    obtain ⟨i,_,hi,m⟩ := inSection.mp hb
    have l := pos i a m
    have r := pos (n+1) a ha
    omega

theorem readSection (w : Nat) (P : Prop)
    (test : ∀ i, v ∈ f i ↔ w = i ∧ P) :
    v ∈ sections f n ↔ (1 ≤ w ∧ w ≤ n) ∧ P := by
  rw [inSection]
  constructor
  · rintro ⟨i,lo,hi,g⟩
    obtain ⟨rfl,h⟩ := (test i).mp g
    exact ⟨⟨lo,hi⟩,h⟩
  · rintro ⟨⟨lo,hi⟩,z⟩
    exact ⟨w,lo,hi,(test w).mpr ⟨rfl,z⟩⟩

abbrev Point := Site Vtx

def normals (i : Nat) : List Point :=
  [core (A i false),core (A i true),core (B i false),core (B i true),
   core (C i false),core (C i true)]

def ring (h i : Nat) : List Point :=
  [arm (A h false) false i,arm (A h false) true i,arm (A h true) false i,arm (A h true) true i,
   arm (B h false) false i,arm (B h false) true i,arm (B h true) false i,arm (B h true) true i,
   arm (C h false) false i,arm (C h false) true i,arm (C h true) false i,arm (C h true) true i]

def lonely (i : Nat) : List Point := [pad i]

def loc : Point → Nat
  | core (A i _) | core (B i _) | core (C i _) | arm _ _ i | pad i => i
  | core (D _) => 0

def ground (h : Nat) : List Point :=
  core (D false) :: core (D true) :: sections normals h

def points (h L p : Nat) : List Point :=
  ground h ++ (sections (ring h) L ++ sections lonely p)

theorem pointsSize (h L p : Nat) : (points h L p).length = 6*h + 2 + 12*L + p := by
  have a : ∀ i, (normals i).length = 6 := fun _ => rfl
  have b : ∀ i, (ring h i).length = 12 := fun _ => rfl
  have d : ∀ i, (lonely i).length = 1 := fun _ => rfl
  simp only [points,ground,List.length_append,List.length_cons,sectionSize a,
    sectionSize b,sectionSize d]
  omega

theorem groundUnique (h : Nat) : (ground h).Nodup := by
  have nd : (sections normals h).Nodup := by
    apply sectionUnique loc
    · intro i; simp [normals,loc]
    · intro i; simp [normals]
  have no (b : Bool) : core (D b) ∉ sections normals h := by
    simp [inSection,normals]
  simp [ground,no,nd]

theorem ringUnique (h L : Nat) : (sections (ring h) L).Nodup := by
  apply sectionUnique loc
  · intro i; simp [ring,loc]
  · intro i; simp [ring]

theorem padUnique (p : Nat) : (sections lonely p).Nodup := by
  apply sectionUnique loc
  · intro i; simp [lonely,loc]
  · intro i; simp [lonely]

theorem pointsUnique (h L p : Nat) : (points h L p).Nodup := by
  rw [points,List.nodup_append,List.nodup_append]
  refine ⟨groundUnique h, ⟨ringUnique h L,padUnique p,?_⟩,?_⟩
  · intro a ha b hb e
    subst b
    obtain ⟨i,_,_,mem⟩ := inSection.mp hb
    have : a = pad i := by simpa [lonely] using mem
    subst a
    simp [inSection,ring] at ha
  · intro a ha b hb e
    subst b
    cases a with
    | core u => simp [inSection,ring,lonely] at hb
    | arm u b j => simp [ground,inSection,normals] at ha
    | pad j => simp [ground,inSection,normals] at ha

theorem inCore (h : Nat) (v : Vtx) : core v ∈ ground h ↔ valid h v := by
  cases v with
  | D b => cases b <;> simp [ground,valid]
  | A j b =>
    have eq : core (A j b) ∈ sections normals h ↔ (1 ≤ j ∧ j ≤ h) ∧ True := by
      apply readSection j True
      intro i
      cases b <;> simp [normals]
    simpa [ground,valid] using eq
  | B j b =>
    have eq : core (B j b) ∈ sections normals h ↔ (1 ≤ j ∧ j ≤ h) ∧ True := by
      apply readSection j True
      intro i
      cases b <;> simp [normals]
    simpa [ground,valid] using eq
  | C j b =>
    have eq : core (C j b) ∈ sections normals h ↔ (1 ≤ j ∧ j ≤ h) ∧ True := by
      apply readSection j True
      intro i
      cases b <;> simp [normals]
    simpa [ground,valid] using eq

theorem inRing {h : Nat} (hh : 2 ≤ h) (L : Nat) (v : Vtx) (b : Bool) (j : Nat) :
    arm v b j ∈ sections (ring h) L ↔
      (valid h v ∧ (rail h v).length = 2) ∧ (1 ≤ j ∧ j ≤ L) := by
  rw [and_comm]
  apply readSection j (valid h v ∧ (rail h v).length = 2)
  intro i
  rw [railThin hh]
  cases v with
  | D d => simp [ring]
  | A k d | B k d | C k d =>
    by_cases h' : k = h
    · subst k
      cases d <;> cases b <;> simp [ring,valid,show 1 ≤ h by omega]
    · simp [ring,h']

theorem pointsActive {h : Nat} (hh : 2 ≤ h) (L p : Nat) (v : Point) :
    v ∈ points h L p ↔ active (valid h) (rail h) L p v := by
  cases v with
  | core u =>
    simp only [points,List.mem_append,inCore, active]
    simp [inSection,ring,lonely]
  | arm u b j =>
    simp only [points,List.mem_append,inRing hh, active]
    simp [ground,inSection,normals,lonely]
  | pad j =>
    have z : pad j ∈ sections lonely p ↔ (1 ≤ j ∧ j ≤ p) ∧ True :=
      readSection j True (by intro i; simp [lonely])
    simp only [points,List.mem_append,z, active]
    simp [ground,inSection,normals,ring]

end TiedTips

namespace TiedTips

/-- A neighbour list encodes a simple undirected graph with maximum degree four. -/
def SimpleFour {V : Type} (F : V → List V) : Prop :=
  ∀ v, (F v).Nodup ∧ v ∉ F v ∧ (F v).length ≤ 4 ∧ ∀ w, w ∈ F v ↔ v ∈ F w

def Witness (n t : Nat) : Prop :=
  ∃ (V : Type) (vs : List V) (F G : V → List V),
    vs.Nodup ∧ vs.length = n ∧ (∀ v, v ∈ vs) ∧
    SimpleFour F ∧ SimpleFour G ∧ firstAt F G vs t

variable {V : Type} {vs : List V} {N F G : V → List V}

def trim (ok : Safe (fun x => x ∈ vs) N) (v : {x // x ∈ vs}) :
    List {x // x ∈ vs} :=
  (N v.val).attachWith (fun x => x ∈ vs) (fun w hw => ((ok v.val v.property).2.2 w hw).1)

theorem trimMap (ok : Safe (fun x => x ∈ vs) N) (v : {x // x ∈ vs}) :
    (trim ok v).map Subtype.val = N v.val :=
  List.attachWith_map_subtype_val _

theorem trimMem (ok : Safe (fun x => x ∈ vs) N) (v w : {x // x ∈ vs}) :
    w ∈ trim ok v ↔ w.val ∈ N v.val := List.mem_attachWith _ w

theorem ndVal {S : V → Prop} {l : List (Subtype S)}
    (n : (l.map Subtype.val).Nodup) : l.Nodup :=
  List.Pairwise.of_map (S:=fun x y => x ≠ y) Subtype.val
    (fun _ _ a b => a (congrArg Subtype.val b)) n

theorem trimSimple (ok : Safe (fun x => x ∈ vs) N) (bnd : ∀ z, (N z).length ≤ 4) :
    SimpleFour (trim ok) := by
  intro v
  obtain ⟨a,b,c⟩ := ok v.val v.property
  refine ⟨ndVal ?_,fun e => b ((trimMem ok v v).mp e),?_,?_⟩
  · rw [trimMap]; exact a
  · rw [← List.length_map (f:=Subtype.val),trimMap]; exact bnd _
  · intro w
    rw [trimMem,trimMem]
    exact ⟨fun e => (c _ e).2,fun e => ((ok w.val w.property).2.2 _ e).2⟩

theorem trimHist (ok : Safe (fun x => x ∈ vs) N) (t : Nat) :
    hist (trim ok) vs.attach t = hist N vs t := by
  have e := embedCR (F:=trim ok) (G:=N) Subtype.val
    (fun v => (trimMap ok v).symm) t
  unfold hist
  rw [← e,← List.map_map,List.attach_map_subtype_val]

theorem restrictWitness {n t : Nat} (size : vs.length = n) (nd : vs.Nodup)
    (f : Safe (fun x => x ∈ vs) F) (g : Safe (fun x => x ∈ vs) G)
    (bf : ∀ z, (F z).length ≤ 4) (bg : ∀ z, (G z).length ≤ 4)
    (d : firstAt F G vs t) : Witness n t := by
  refine ⟨{x // x ∈ vs},vs.attach,trim f,trim g,ndVal ?_,?_,List.mem_attach vs,
    trimSimple f bf,trimSimple g bg,?_⟩
  · rw [List.attach_map_subtype_val]; exact nd
  · rw [List.length_attach,size]
  · rw [firstEq] at d ⊢
    simp only [trimHist]
    exact d

end TiedTips

namespace TiedTips
open Vtx Site

variable {h L p : Nat}

theorem wireBound (σ : Vtx → Vtx) (v : Point) :
    (wire (rail h) L σ v).length ≤ 4 := by
  cases v with
  | core x =>
    have m := railBound h x
    by_cases t : (rail h x).length = 2
    · simp [wire,t]
    · simp only [wire,if_neg t,List.length_map]; omega
  | arm x b j => simp [wire]
  | pad i => simp [wire]

theorem pointSafe (hh : 2 ≤ h) (ll : 1 ≤ L) (σ : Vtx → Vtx)
    (sw : ∀ v, valid h v → (rail h v).length = 2 →
     (valid h (σ v) ∧ (rail h (σ v)).length = 2) ∧ σ (σ v) = v) :
    Safe (fun v => v ∈ points h L p) (wire (rail h) L σ) := by
  have z : (fun v => v ∈ points h L p) = active (valid h) (rail h) L p :=
    funext fun v => propext (pointsActive hh L p v)
  rw [z]
  exact wireOK (railSafe hh) ll sw

theorem flipSafe (hh : 2 ≤ h) (ll : 1 ≤ L) :
    Safe (fun v => v ∈ points h L p) (wire (rail h) L (twist (C h false) (C h true))) := by
  apply pointSafe hh ll
  intro v hv d
  by_cases a : v = C h false
  · subst v; simp [twist,valid,rail,show h ≠ 1 by omega,show 1 ≤ h by omega]
  by_cases b : v = C h true
  · subst v; simp [twist,valid,rail,show h ≠ 1 by omega,show 1 ≤ h by omega]
  simp [twist,a,b,hv,d]

theorem paired (hh : 2 ≤ h) (ll : 1 ≤ L) (p : Nat) :
    Witness (6*h+2+12*L+p) (6*h+1+L+1) := by
  have mem : arm (C h false) false L ∈ points h L p := by
    rw [pointsActive hh]
    simp [active,rail,valid,ll,show 1 ≤ h by omega,show h ≠ 1 by omega]
  have d := transfer (railBound h) (fun i hi => (terminal hh).1 i hi false true)
    (terminal hh).2 ll (points h L p) mem
  exact restrictWitness (pointsSize h L p) (pointsUnique h L p)
    (pointSafe hh ll id (fun _ a b => ⟨⟨a,b⟩,rfl⟩)) (flipSafe hh ll)
    (wireBound id) (wireBound _) d

theorem allOrders (n : Nat) (large : 81 ≤ n) : Witness n (n-66) := by
  let h := 2+(n-81)/6
  let L := 1+(n-81)%6
  let p := 66-11*L
  have hh : 2 ≤ h := by unfold h; omega
  have ll : 1 ≤ L := by unfold L; omega
  have size : 6*h+2+12*L+p = n := by unfold p L h; omega
  have step : 6*h+1+L+1 = n-66 := by unfold L h; omega
  have d := paired hh ll p
  rw [size,step] at d
  exact d

end TiedTips
