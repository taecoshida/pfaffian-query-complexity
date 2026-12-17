import Separate
namespace MTG
set_option autoImplicit false
variable {n : Nat}

namespace Holes
variable {i j : Fin n}
theorem cover (ne : i ≠ j) : (i,j) ∈ edges n ∨ (j,i) ∈ edges n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact False.elim (ne rfl)
      | succ j => left; rw [edges]; exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩))
    | succ i =>
      cases j using Fin.cases with
      | zero => right; rw [edges]; exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
      | succ j =>
        rcases ih (fun h => ne (congrArg Fin.succ h)) with h|h
        · left; rw [edges]; exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(i,j),h,rfl⟩))
        · right; rw [edges]; exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(j,i),h,rfl⟩))

def a (n : Nat) : Fin (n+4) := 0
def b (n : Nat) : Fin (n+4) := (0 : Fin (n+3)).succ
def c (n : Nat) : Fin (n+4) := (0 : Fin (n+2)).succ.succ
def d (n : Nat) : Fin (n+4) := (0 : Fin (n+1)).succ.succ.succ
def p (n : Nat) := (a n,b n)
def q (n : Nat) := (c n,d n)
def front (n : Nat) := ((edges (n+4)).erase (p n)).erase (q n)
def liftE {m : Nat} (r : Edge m) : Edge (m+1) := (r.1.succ,r.2.succ)
def firstList (n : Nat) := (front n).map liftE
theorem pMem (n : Nat) : p n ∈ edges (n+4) := by
  rw [edges]
  exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨0,List.mem_finRange _,rfl⟩))
theorem qMem (n : Nat) : q n ∈ edges (n+4) := by
  have u : ((0 : Fin (n+2)),(0 : Fin (n+1)).succ) ∈ edges (n+2) := by
    rw [edges]; exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨0,List.mem_finRange _,rfl⟩))
  have v : ((0 : Fin (n+2)).succ,(0 : Fin (n+1)).succ.succ) ∈ edges (n+3) := by
    rw [edges]
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,u,rfl⟩))
  rw [edges]
  exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,v,rfl⟩))

theorem lens (n : Nat) : (firstList n).length + (n+5) + 1 = N (n+5) := by
  have ne : q n ≠ p n := by
    intro h; have k := congrArg (fun e => e.1.val) h; change 2 = 0 at k; omega
  have m := (List.mem_erase_of_ne ne).mpr (qMem n)
  simp only [firstList,front,List.length_map,List.length_erase_of_mem m,
    List.length_erase_of_mem (pMem n),lenEdges,N]; omega

theorem legal (n : Nat) (r : Edge (n+5)) (h : r ∈ firstList n) : r.1 ≠ r.2 := by
  obtain ⟨k,u,rfl⟩ := List.mem_map.mp h
  exact fun eq => validEdges _ k (List.mem_of_mem_erase (List.mem_of_mem_erase u)) (Fin.succ_inj.mp eq)

def val (A : Alt n) (r : Edge n) := A (axis r.1) (axis r.2)
variable {A B C : Alt (n+5)}
def same (A B : Alt (n+5)) := readEdges (firstList n) A = readEdges (firstList n) B
def bit1 (A : Alt (n+5)) := val A.sub (p n)
def bit2 (A : Alt (n+5)) := val A.sub (q n)

theorem entry (h : same A B) (r : Edge (n+4)) (m : r ∈ edges (n+4))
    (u : r = p n → bit1 A = bit1 B) (v : r = q n → bit2 A = bit2 B) :
    val A.sub r = val B.sub r := by
  by_cases hp : r = p n
  · subst r; exact u rfl
  by_cases hq : r = q n
  · subst r; exact v rfl
  have k : r ∈ front n := (List.mem_erase_of_ne hq).mpr ((List.mem_erase_of_ne hp).mpr m)
  have g := List.map_inj_left.mp h (liftE r) (List.mem_map.mpr ⟨r,k,rfl⟩)
  simpa only [val,liftE,axisS,Alt.sub] using g

theorem interior (h : same A B) (u : bit1 A = bit1 B) (v : bit2 A = bit2 B) :
    A.sub = B.sub := by
  apply readInj
  apply List.map_congr_left; intro r m
  exact entry h r m (fun _ => u) (fun _ => v)

theorem column (h : same A B) (i : Fin (n+4))
    (u : i = a n ∨ i = b n → bit1 A = bit1 B)
    (v : i = c n ∨ i = d n → bit2 A = bit2 B) :
    ∀ x, A.sub x (axis i) = B.sub x (axis i) := by
  have e : A.sub.row (axis i) = B.sub.row (axis i) := by
    apply Lin.byAxis; intro j
    change A.sub (axis i) (axis j) = B.sub (axis i) (axis j)
    by_cases eq : i = j
    · subst j; rw [A.sub.diag,B.sub.diag]
    rcases cover eq with k|k
    · exact entry h _ k (fun m => u (.inl (congrArg Prod.fst m))) (fun m => v (.inl (congrArg Prod.fst m)))
    · rw [A.sub.sym,B.sub.sym]
      exact entry h _ k (fun m => u (.inr (congrArg Prod.snd m))) (fun m => v (.inr (congrArg Prod.snd m)))
  intro x; rw [A.sub.sym,B.sub.sym]; exact congrArg (fun L : Lin _ => L x) e

theorem atCenter (h : same A B) (g : same A C)
    (u : bit1 A = bit1 B ∨ bit1 A = bit1 C) (v : bit2 A = bit2 B ∨ bit2 A = bit2 C)
    (i : Fin (n+4)) : (∀ x, A.sub x (axis i) = B.sub x (axis i)) ∨
        (∀ x, A.sub x (axis i) = C.sub x (axis i)) := by
  by_cases ne : i = a n ∨ i = b n
  · have k : ¬(i = c n ∨ i = d n) := by
      intro t
      have U : i.val = 0 ∨ i.val = 1 := ne.imp (congrArg Fin.val) (congrArg Fin.val)
      have W : i.val = 2 ∨ i.val = 3 := t.imp (congrArg Fin.val) (congrArg Fin.val)
      omega
    exact u.imp (fun e => column h i (fun _ => e) (fun m => False.elim (k m)))
      (fun e => column g i (fun _ => e) (fun m => False.elim (k m)))
  · exact v.imp (fun e => column h i (fun m => False.elim (ne m)) (fun _ => e))
      (fun e => column g i (fun m => False.elim (ne m)) (fun _ => e))

theorem no3 (ha : A.nd) (hb : B.nd) (hc : C.nd) (h : same A B) (g : same A C)
    {x y w : V (n+4)} (hx : Rad A.sub x) (hy : Rad B.sub y) (hw : Rad C.sub w) :
    x ⊹ y ≠ w := by
  rcases majority (bit1 A) (bit1 B) (bit1 C) (bit2 A) (bit2 B) (bit2 C) with m|m|m
  · exact tripleFree ha hx hy hw (atCenter h g m.1 m.2)
  · rw [add_comm]; exact tripleFree hb hy hx hw (atCenter (Eq.symm h) (Eq.trans (Eq.symm h) g) m.1 m.2)
  · intro eq
    apply tripleFree hc hw hy hx (atCenter (Eq.trans (Eq.symm g) h) (Eq.symm g) m.1.symm m.2.symm)
    rw [← eq,undo]
end Holes
end MTG
