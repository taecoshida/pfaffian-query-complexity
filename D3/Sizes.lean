import Batch
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

variable {H : Graph V} {t : K} {x y z : V}

theorem degNone (iso : Iso H a l) : deg H a l = 0 := by
  induction l with
  | nil => rfl
  | cons i s ih =>
    have m := iso i (.head _)
    have g := ih (fun j hj => iso j (.tail _ hj))
    simp [wt,deg,g,m]

theorem costNone (x : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → ¬ H i j) (nd : l.Nodup) :
    cost H l = 0 := by
  induction l with
  | nil => rfl
  | cons i s ih =>
    have h := List.nodup_cons.mp nd
    rw [cost,degNone (H:=H) (a:=i) (l:=s)
      (fun j hj => x i (.head _) j (.tail _ hj) (by have := h.1; grind))]
    exact Nat.zero_add _ |>.trans (ih (fun a ha b hb => x a (.tail _ ha) b (.tail _ hb)) h.2)

theorem degAll (h : ∀ j ∈ l, H a j) : deg H a l = l.length := by
  induction l with
  | nil => rfl
  | cons i s ih =>
    have m := h i (.head _)
    have g := ih (fun j hj => h j (.tail _ hj))
    simp [wt,deg,g,m,Nat.add_comm]

theorem costAll (h : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → H i j) (nd : l.Nodup) :
    cost H l = N l.length := by
  induction l with
  | nil => simp [cost,N]
  | cons i s ih =>
    have d := List.nodup_cons.mp nd
    rw [cost,degAll (H:=H) (a:=i) (l:=s)
      (fun j hj => h i (.head _) j (.tail _ hj) (by have := d.1; grind)),
      ih (fun a ha b hb => h a (.tail _ ha) b (.tail _ hb)) d.2,List.length_cons,Ns]

theorem costHole (nd : l.Nodup) (cl : Close H l) (p : l.Perm (a::b::r)) (m : ¬H a b) :
    cost H l + 1 = N l.length := by
  have h := remainCost nd p m
  have d := p.nodup_iff.mp nd
  have ab : a ≠ b := by simp at d; grind
  have u := cl a (p.mem_iff.mpr (.head _)) b (p.mem_iff.mpr (.tail _ (.head _))) ab m
  have z : cost (remaining H a b) l = 0 :=
    costNone (fun i hi j hj ne e => e.2 (u i hi j hj ne e.1)) nd
  omega

theorem near (nd : l.Nodup) (cl : Close H l) :
    cost H l = N l.length ∨ cost H l + 1 = N l.length := by
  by_cases h : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → H i j
  · exact .inl (costAll h nd)
  · simp only [Classical.not_forall] at h
    obtain ⟨a,ha,b,hb,ne,k⟩ := h
    obtain ⟨s,q⟩ := pull2 ha hb ne
    exact .inr (costHole nd cl q k)

theorem sizes (ht : t ≠ 0) (nd : l.Nodup) (len : l.length = 2*n+4)
    (w : Batches H l (n+2) t (N l.length - 1)) :
    cost H l + l.length = N l.length ∨ cost H l + l.length = N l.length + 1 := by
  rcases (theoremD3 ht nd len).mp w with h|⟨_,g⟩
  · obtain ⟨i,s,p,o,cl⟩ := h
    have k := near (List.nodup_cons.mp (p.nodup_iff.mp nd)).2 cl
    rw [costPerm H p,cost,degNone o,p.length_eq,List.length_cons,Ns]
    omega
  · obtain ⟨a,b,c,d,p,v1,v2,v3,m1,m2,m3⟩ := g
    rw [costPerm H p,p.length_eq]
    simp [cost,deg,wt,N,v1,v2,v3,m1,m2,m3]

def thin (z a b : V) : Graph V :=
  ⟨fun i j => i ≠ z ∧ j ≠ z ∧ ¬ edge a b i j,fun h => by unfold edge at *; grind⟩

theorem attained (t : K) (ht : t ≠ 0) (nd : l.Nodup) (len : l.length = 2*n+4) :
    ∃ H : Graph V, Batches H l (n+2) t (N l.length - 1) ∧
      cost H l + l.length = N l.length := by
  obtain _|⟨z,_|⟨a,_|⟨b,r⟩⟩⟩ := l <;> simp only [List.length_cons,List.length_nil] at len
  all_goals try omega
  have d := List.nodup_cons.mp nd
  have o : Iso (thin z a b) z (a::b::r) := fun _ _ e => e.1 rfl
  have cl : Close (thin z a b) (a::b::r) := by
    intro i hi j hj _ m x hx y hy _ k
    have f (v : V) (h : v ∈ a::b::r) : v ≠ z := fun e => d.1 (e ▸ h)
    have u := f i hi
    have v := f j hj
    have w := f x hx
    have g := f y hy
    simp only [thin,edge] at m k ⊢; grind
  refine ⟨thin z a b,(theoremD3 ht nd (n:=n) len).mpr (.inl ⟨_,_,.refl _,o,cl⟩),?_⟩
  have k := costHole (a:=a) (b:=b) (r:=r) d.2 cl (.refl _) (by simp [thin,edge])
  rw [cost,degNone o,List.length_cons,Ns]
  omega

theorem firstMinimum (t : K) (ht : t ≠ 0) (nd : l.Nodup) (len : l.length = 2*n+4) :
    (∃ H : Graph V, Batches H l (n+2) t (N l.length - 1) ∧ cost H l = N l.length - l.length) ∧
    (∀ H : Graph V, Batches H l (n+2) t (N l.length - 1) → N l.length - l.length ≤ cost H l) := by
  obtain ⟨H,w,u⟩ := attained t ht nd len
  refine ⟨⟨H,w,by omega⟩,?_⟩
  intro G g; have v := sizes ht nd len g; omega
#print axioms firstMinimum
end D3
