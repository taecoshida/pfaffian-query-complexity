import Split
namespace MTG
set_option autoImplicit false
variable {α β γ : Type} {m n : Nat}
def Inj (f : α → β) := ∀ x y, f x = f y → x = y
def Pack (α : Type) (n : Nat) := ∃ xs : List α, xs.Nodup ∧ xs.length = n
def Size (α : Type) (n : Nat) := ∃ xs : List α, xs.Nodup ∧ xs.length = n ∧ ∀ x, x ∈ xs
theorem Size.pack (h : Size α n) : Pack α n := by
  obtain ⟨xs,a,b,_⟩ := h; exact ⟨xs,a,b⟩
theorem mapNd {f : α → β} (i : Inj f) {xs : List α} (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr; refine ⟨?_,ih h2⟩
    intro h'; obtain ⟨b,hb,hb'⟩ := List.mem_map.mp h'
    exact h1 (i b a hb' ▸ hb)
theorem Pack.map (h : Pack α n) (f : α → β) (i : Inj f) : Pack β n := by
  obtain ⟨xs,d,hx⟩ := h; exact ⟨xs.map f,mapNd i d,by simp [hx]⟩
theorem Size.map (h : Size α n) (f : α → β) (i : Inj f) (s : ∀ y, ∃ x, f x = y) : Size β n := by
  obtain ⟨xs,d,hx,p⟩ := h
  refine ⟨xs.map f,mapNd i d,by simp [hx],fun y => ?_⟩
  obtain ⟨x,h⟩ := s y; exact List.mem_map.mpr ⟨x,p _,h⟩
theorem Pack.le (h : Pack α m) (s : Size α n) : m ≤ n := by
  obtain ⟨xs,d,rfl⟩ := h; obtain ⟨ys,_,rfl,r⟩ := s
  exact d.length_le_of_subset (fun {_} _ => r _)
theorem onto (ha : Size α n) (hb : Size β n) (f : α → β) (i : Inj f) (b : β) : ∃ a, f a = b := by
  obtain ⟨xs,d,hx,_⟩ := ha
  apply Classical.byContradiction; intro h
  have no : b ∉ xs.map f := by
    intro t; obtain ⟨x,_,v⟩ := List.mem_map.mp t; exact h ⟨x,v⟩
  have p : Pack β (n+1) := ⟨b::xs.map f,List.nodup_cons.mpr ⟨no,mapNd i d⟩,by simp [hx]⟩
  exact Nat.not_succ_le_self _ (p.le hb)
def pairs (xs : List α) (ys : List β) := xs.flatMap (fun x => ys.map (fun y => (x,y)))
theorem pairLength (xs : List α) (ys : List β) : (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    change (ys.map (fun y => (x,y)) ++ pairs xs ys).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
theorem pairNd {xs : List α} {ys : List β} (a : xs.Nodup) (b : ys.Nodup) : (pairs xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _; exact mapNd (fun _ _ h => congrArg Prod.snd h) b
  · apply List.Pairwise.imp _ a
    intro x y ne u hu v hv eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact ne (congrArg Prod.fst eq)
theorem Pack.times (a : Pack α m) (b : Pack β n) : Pack (α × β) (m*n) := by
  obtain ⟨xs,d,rfl⟩ := a; obtain ⟨ys,t,rfl⟩ := b
  exact ⟨pairs xs ys,pairNd d t,pairLength ..⟩
theorem Size.times (a : Size α m) (b : Size β n) : Size (α × β) (m*n) := by
  obtain ⟨xs,d,rfl,p⟩ := a; obtain ⟨ys,t,rfl,q⟩ := b
  refine ⟨pairs xs ys,pairNd d t,pairLength ..,fun (x,y) => ?_⟩
  exact List.mem_flatMap.mpr ⟨x,p _,List.mem_map.mpr ⟨y,q _,rfl⟩⟩
theorem excl (a : Size α n) (x : α) : Pack { y : α // y ≠ x } (n-1) := by
  classical
  obtain ⟨xs,d,rfl,p⟩ := a
  let ys := xs.erase x
  have h : ys.Nodup := d.erase _
  have hx : x ∉ ys := d.not_mem_erase
  have claim : ∀ zs : List α, zs.Nodup → x ∉ zs →
      ∃ us : List {y : α // y ≠ x}, us.map Subtype.val = zs ∧ us.Nodup := by
    intro zs
    induction zs with
    | nil => exact fun _ _ => ⟨[],rfl,by simp⟩
    | cons z zs ih =>
      intro hn hn'
      simp only [List.mem_cons,not_or] at hn'
      obtain ⟨us,hu,hnod⟩ := ih (List.nodup_cons.mp hn).2 hn'.2
      refine ⟨⟨z,Ne.symm hn'.1⟩::us,by simp [hu],List.nodup_cons.mpr ⟨?_,hnod⟩⟩
      intro hz
      apply (List.nodup_cons.mp hn).1
      rw [← hu]; exact List.mem_map_of_mem hz
  obtain ⟨us,u,v⟩ := claim ys h hx
  exact ⟨us,v,by rw [← List.length_map (f:=Subtype.val),u]; exact List.length_erase_of_mem (p _)⟩
theorem singleton (a : α) (h : ∀ x, x = a) : Size α 1 :=
  ⟨[a],by simp,rfl,fun x => by simp [h x]⟩
theorem sizeBool : Size Bool 2 := ⟨[false,true],by decide,rfl,by decide⟩
theorem sizeV (n : Nat) : Size (V n) (2^n) := by
  induction n with
  | zero => exact singleton z empty_eq
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    apply (sizeBool.times ih).map (fun (a,x) => cat a x)
    · rintro ⟨a,x⟩ ⟨b,y⟩ h
      exact Prod.ext (congrArg hd h) (congrArg tl h)
    · intro x; exact ⟨(hd x,tl x),cat_eta _⟩
theorem sizeLin (n : Nat) : Size (Lin n) (2^n) := by
  induction n with
  | zero =>
    apply singleton zeroL; intro x; apply Lin.byAxis; exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    apply (sizeBool.times ih).map (fun (a,l) => linCons a l)
    · rintro ⟨a,k⟩ ⟨b,l⟩ h
      change linCons a k = linCons b l at h
      apply Prod.ext
      · simpa using congrArg (fun f : Lin (n+1) => f e) h
      · apply Lin.ext; intro x
        simpa using congrArg (fun f : Lin (n+1) => f (up x)) h
    · intro l; refine ⟨(l e,l.rest),?_⟩; apply Lin.byAxis; intro i
      cases i using Fin.cases <;> simp [Lin.rest]
def N : Nat → Nat
  | 0 => 0
  | n+1 => n + N n
theorem triangular (n : Nat) : 2 * N n = n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [N,Nat.left_distrib,ih,Nat.add_sub_cancel,Nat.succ_mul n n]
    cases n with
    | zero => rfl
    | succ n => rw [Nat.add_sub_cancel,Nat.mul_succ (n+1) n]; omega
theorem sizeAlt (n : Nat) : Size (Alt n) (2^N n) := by
  induction n with
  | zero =>
    apply singleton nullA; intro A; apply Alt.ext; intro x y
    rw [empty_eq x,A.zero]; rfl
  | succ n ih =>
    rw [N,Nat.pow_add]
    apply ((sizeLin n).times ih).map (fun (a,b) => border a b)
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      change border a b = border c d at h
      exact Prod.ext (by simpa using congrArg Alt.top h) (by simpa using congrArg Alt.sub h)
    · exact fun A => ⟨(A.top,A.sub),blocks A⟩
theorem dual {A : Alt n} (h : A.nd) (l : Lin n) : ∃ x, A.row x = l := by
  apply onto (sizeV n) (sizeLin n) A.row _ l
  intro x y e
  apply add_eq_z.mp; apply h; intro t
  rw [A.plus,xor0]; exact congrArg (fun f : Lin n => f t) e
end MTG
