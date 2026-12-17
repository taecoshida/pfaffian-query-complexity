import Pf
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

structure Graph (V : Type) where
  adj : V → V → Prop
  sym : ∀ {i j}, adj i j → adj j i

instance : CoeFun (Graph V) (fun _ => V → V → Prop) := ⟨Graph.adj⟩

variable {H : Graph V} {A B : Mat V K} {t : K}
def edge (a b i j : V) := (i = a ∧ j = b) ∨ (i = b ∧ j = a)
def agree (H : Graph V) (l : List V) (A B : Mat V K) :=
  ∀ i ∈ l, ∀ j ∈ l, H i j → A i j = B i j
def except (l : List V) (a b : V) (A B : Mat V K) :=
  ∀ i ∈ l, ∀ j ∈ l, ¬edge a b i j → A i j = B i j

-- For each feasible first response one may leave at least one position unread.
-- Reading every other position is then the most informative allowed second batch.
def Win (H : Graph V) (l : List V) (n : Nat) (t : K) :=
  ∀ A : Mat V K, pf A (n+1) l = t →
    ∃ a b r, l.Perm (a::b::r) ∧ ¬ H a b ∧
      ∀ B C : Mat V K, pf B (n+1) l = t → pf C (n+1) l = t →
        agree H l A B → agree H l A C → except l a b B C → B a b = C a b

def Live (H : Graph V) (l : List V) (n : Nat) (t : K) :=
  ∀ A : Mat V K, pf A (n+1) l = t →
    ∃ a b r, l.Perm (a::b::r) ∧ ¬ H a b ∧
      ∀ B : Mat V K, pf B (n+1) l = t → agree H l A B → pf B n r ≠ 0

theorem Live.move (p : l.Perm r) (ht : t ≠ 0) (w : Live H l n t) :
    ∃ u : K, u ≠ 0 ∧ Live H r n u := by
  obtain ⟨k,h,f⟩ := permPf K p
  have eq (D : Mat V K) : pf D (n+1) l = t ↔ pf D (n+1) r = t/k := by
    have e : pf D (n+1) l = k * pf D (n+1) r := f D _ []
    rw [e]; grind
  refine ⟨t/k,by grind,?_⟩
  intro A e
  obtain ⟨a,b,s,g,d,c⟩ := w A ((eq A).mpr e)
  exact ⟨a,b,s,p.symm.trans g,d,fun B y z => c B ((eq B).mpr y)
    (fun i hi j hj => z i (p.mem_iff.mp hi) j (p.mem_iff.mp hj))⟩

theorem Live.back (p : l.Perm r) (ht : t ≠ 0) (f : ∀ u : K, u ≠ 0 → Live H r n u) :
    Live H l n t := by
  obtain ⟨k,h,g⟩ := permPf K p
  have eq (D : Mat V K) : pf D (n+1) l = t → pf D (n+1) r = t/k := by
    have e : pf D (n+1) l = k * pf D (n+1) r := g D _ []
    rw [e]; grind
  intro A e
  obtain ⟨a,b,s,q,d,c⟩ := f (t/k) (by grind) A (eq A e)
  exact ⟨a,b,s,p.trans q,d,fun B y z => c B (eq B y)
    (fun i hi j hj => z i (p.mem_iff.mpr hi) j (p.mem_iff.mpr hj))⟩

noncomputable def put (A : Mat V K) (a b : V) (x : K) : Mat V K := by
  classical
  exact ⟨fun i j => if i = j then 0 else if i = a ∧ j = b then x else
    if i = b ∧ j = a then -x else A i j,
    by intro i j; have := A.skew i j; split <;> split <;> grind,
    by intro i; simp⟩

theorem putOther (A : Mat V K) (x : K) (h : ¬edge a b c d) :
    (put A a b x) c d = A c d := by
  simp only [put]; have := A.diag c; unfold edge at h; grind
theorem putHere (A : Mat V K) (x : K) (h : a ≠ b) : (put A a b x) a b = x := by
  simp [put,h]

theorem decomp (p : l.Perm (a::b::r)) (nd : l.Nodup) (e : except l a b A B) :
    pf A (n+1) (a::b::r) - pf B (n+1) (a::b::r) = (A a b - B a b) * pf A n r := by
  have h := p.nodup_iff.mp nd
  simp only [List.nodup_cons,List.mem_cons] at h
  apply linear; intro i hi j hj
  apply e _ (p.mem_iff.mpr (.tail _ (.tail _ hi))) _ (p.mem_iff.mpr hj)
  unfold edge; grind

theorem win_iff_live (nd : l.Nodup) : Win H l n t ↔ Live H l n t := by
  constructor
  · intro w A e
    obtain ⟨a,b,s,p,m,f⟩ := w A e
    refine ⟨a,b,s,p,m,?_⟩
    intro B y z q
    have ne : a ≠ b := by have := p.nodup_iff.mp nd; simp at this; exact this.1.1
    let C := put B a b (B a b + 1)
    have eq : except l a b B C := fun _ _ _ _ h => (putOther _ _ h).symm
    have u : pf B (n+1) (a::b::s) = pf C (n+1) (a::b::s) := by
      have k := decomp (n:=n) p nd eq; rw [q] at k; grind
    have v : pf C (n+1) l = t := by
      obtain ⟨k,_,g⟩ := permPf K p
      have h (D : Mat V K) : pf D (n+1) l = k * pf D (n+1) (a::b::s) := g D _ []
      rw [h,← u,← h,y]
    have ag : agree H l A C := by
      intro i hi j hj w
      apply (z _ hi _ hj w).trans
      apply eq _ hi _ hj; have hw := H.sym w; unfold edge; grind
    have bad := f B C y v z ag eq
    change B a b = (put B a b (B a b + 1)) a b at bad
    rw [putHere _ _ ne] at bad; grind
  · intro w A e
    obtain ⟨a,b,s,p,m,f⟩ := w A e
    refine ⟨a,b,s,p,m,?_⟩
    intro B C y z g _ eq
    have nz := f B y g
    have k := decomp (n:=n) p nd eq
    obtain ⟨j,h,u⟩ := permPf K p
    have z' (D : Mat V K) : pf D (n+1) l = j * pf D (n+1) (a::b::s) := u D _ []
    rw [z'] at y z; grind

theorem pick {F : V → List V → K} (ht : cut F l ≠ 0) :
    ∃ i s, l.Perm (i::s) ∧ F i s ≠ 0 := by
  apply Classical.byContradiction; intro h
  apply ht; apply cut0; intro i s p; apply Classical.byContradiction
  exact fun e => h ⟨i,s,p,e⟩

def Iso (H : Graph V) (a : V) (l : List V) := ∀ i ∈ l, ¬ H a i
def Close (H : Graph V) (l : List V) :=
  ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ¬H a b → ∀ i ∈ l, ∀ j ∈ l, i ≠ j → ¬H i j → edge a b i j
def Shape (H : Graph V) (l : List V) :=
  ∃ a s, l.Perm (a::s) ∧ Iso H a s ∧ Close H s
def Star (H : Graph V) (l : List V) :=
  ∃ a b c d, l.Perm [a,b,c,d] ∧ H a b ∧ H a c ∧ H a d ∧ ¬ H b c ∧ ¬ H b d ∧ ¬ H c d

theorem Shape.perm (p : l.Perm r) (h : Shape H l) : Shape H r := by
  obtain ⟨i,s,q,g,u⟩ := h
  exact ⟨i,s,p.symm.trans q,g,u⟩

theorem pull (h : a ∈ l) : ∃ s, l.Perm (a::s) := by
  classical
  exact ⟨_, List.perm_cons_erase h⟩
theorem pull2 (ha : a ∈ l) (hb : b ∈ l) (h : a ≠ b) : ∃ s, l.Perm (a::b::s) := by
  obtain ⟨s,p⟩ := pull ha
  obtain ⟨r,q⟩ := pull ((List.mem_cons.mp (p.mem_iff.mp hb)).resolve_left (Ne.symm h))
  exact ⟨r,p.trans (q.cons _)⟩
end D3
