import Std
/- Binary alternating forms, with the standard basis of the coordinate space. -/
namespace MTG
set_option autoImplicit false
variable {n : Nat}
abbrev V (n : Nat) := Fin n → Bool
def z : V n := fun _ => false
def add (x y : V n) : V n := fun i => x i ^^ y i
infixl:65 " ⊹ " => MTG.add
def cat (a : Bool) (x : V n) : V (n+1) := Fin.cases a x
def hd (x : V (n+1)) := x 0
def tl (x : V (n+1)) : V n := fun i => x i.succ
def up (x : V n) := cat false x
def e : V (n+1) := cat true z
def axis (i : Fin n) : V n := fun j => decide (j = i)
@[simp] theorem hd_cat (a : Bool) (x : V n) : hd (cat a x) = a := rfl
@[simp] theorem tl_cat (a : Bool) (x : V n) : tl (cat a x) = x := rfl
@[simp] theorem cat_eta (x : V (n+1)) : cat (hd x) (tl x) = x := by
  funext i; cases i using Fin.cases <;> rfl
@[simp] theorem cat_zero : cat false (z : V n) = z := by
  funext i; cases i using Fin.cases <;> rfl
@[simp] theorem axis0 : axis (0 : Fin (n+1)) = e := by
  funext i; cases i using Fin.cases <;> simp [axis,e,cat,z] <;> exact fun h => Nat.succ_ne_zero _ (congrArg Fin.val h)
@[simp] theorem axisS (i : Fin n) : axis i.succ = up (axis i) := by
  funext j; cases j using Fin.cases <;> simp [axis,up,cat] <;> exact fun h => Nat.succ_ne_zero _ (congrArg Fin.val h.symm)
@[simp] theorem hd_add (x y : V (n+1)) : hd (x ⊹ y) = (hd x ^^ hd y) := rfl
@[simp] theorem tl_add (x y : V (n+1)) : tl (x ⊹ y) = tl x ⊹ tl y := rfl
@[simp] theorem add_z (x : V n) : x ⊹ z = x := by funext i; simp [add,z]
@[simp] theorem z_add (x : V n) : z ⊹ x = x := by funext i; simp [add,z]
@[simp] theorem add_self (x : V n) : x ⊹ x = z := by funext i; simp [add,z]
theorem add_comm (x y : V n) : x ⊹ y = y ⊹ x := by funext i; exact Bool.xor_comm .. 
theorem add_assoc (x y t : V n) : (x ⊹ y) ⊹ t = x ⊹ (y ⊹ t) := by
  funext i; exact Bool.xor_assoc .. 
@[simp] theorem undo (x y : V n) : (x ⊹ y) ⊹ y = x := by rw [add_assoc,add_self,add_z]
theorem add_eq_z {x y : V n} : x ⊹ y = z ↔ x = y := by
  constructor
  · intro h; rw [← undo x y,h,z_add]
  · rintro rfl; exact add_self _
theorem up_add (x y : V n) : up (x ⊹ y) = up x ⊹ up y := by
  funext i; cases i using Fin.cases <;> rfl
theorem cat_true (x : V n) : cat true x = e ⊹ up x := by
  funext i; cases i using Fin.cases <;> simp [cat,e,up,add,z]
theorem empty_eq (x : V 0) : x = z := by funext i; exact Fin.elim0 i
theorem xor0 {x y : Bool} : (x ^^ y) = false ↔ x = y := by cases x <;> cases y <;> decide
theorem x4 (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  simp only [Bool.xor_left_comm, Bool.xor_comm]
theorem andX (a b c : Bool) : ((a ^^ b) && c) = ((a && c) ^^ (b && c)) := by
  cases a <;> cases b <;> cases c <;> decide

structure Lin (n : Nat) where
  f : V n → Bool
  plus : ∀ x y, f (x ⊹ y) = (f x ^^ f y)
instance : CoeFun (Lin n) (fun _ => V n → Bool) := ⟨Lin.f⟩
@[ext] theorem Lin.ext {f g : Lin n} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; congr; exact funext h
@[simp] theorem Lin.zero (l : Lin n) : l z = false := by
  have h := l.plus z z; simpa using h
def zeroL : Lin n := ⟨fun _ => false, fun _ _ => rfl⟩
def coord (i : Fin n) : Lin n := ⟨fun x => x i, fun _ _ => rfl⟩
def Lin.sum (l k : Lin n) : Lin n := ⟨fun x => l x ^^ k x, by
  intro x y; rw [l.plus,k.plus]; exact x4 ..⟩
def Lin.rest (l : Lin (n+1)) : Lin n := ⟨fun x => l (up x), by
  intro x y; rw [up_add,l.plus]⟩
def linCons (a : Bool) (l : Lin n) : Lin (n+1) :=
  ⟨fun x => (hd x && a) ^^ l (tl x), by
    intro x y; rw [hd_add,tl_add,andX,l.plus]; exact x4 ..⟩
@[simp] theorem linCons_e (a : Bool) (l : Lin n) : linCons a l e = a := by
  simp [linCons,e]
@[simp] theorem linCons_up (a : Bool) (l : Lin n) (x : V n) : linCons a l (up x) = l x := by simp [linCons,up]
theorem Lin.byAxis {l k : Lin n} (h : ∀ i, l (axis i) = k (axis i)) : l = k := by
  induction n with
  | zero => apply Lin.ext; intro x; rw [empty_eq x]; simp
  | succ n ih =>
    have hr : l.rest = k.rest := ih (fun i => by simpa [Lin.rest] using h i.succ)
    have a : l e = k e := by simpa using h 0
    have b : ∀ x, l (up x) = k (up x) := fun x => congrArg (fun f : Lin n => f x) hr
    apply Lin.ext; intro x
    rw [← cat_eta x]
    cases hd x
    · exact b _
    · rw [cat_true,l.plus,k.plus,a,b]

structure Alt (n : Nat) where
  f : V n → V n → Bool
  plus : ∀ x y t, f (x ⊹ y) t = (f x t ^^ f y t)
  sym : ∀ x y, f x y = f y x
  diag : ∀ x, f x x = false
instance : CoeFun (Alt n) (fun _ => V n → V n → Bool) := ⟨Alt.f⟩
@[ext] theorem Alt.ext {A B : Alt n} (h : ∀ x y, A x y = B x y) : A = B := by
  cases A; cases B; congr; exact funext fun x => funext (h x)
theorem Alt.right (A : Alt n) (x y t : V n) :
    A x (y ⊹ t) = (A x y ^^ A x t) := by
  rw [A.sym,A.plus,A.sym y,A.sym t]
@[simp] theorem Alt.zero (A : Alt n) (x : V n) : A z x = false := by
  have h := A.plus z z x; simpa using h
@[simp] theorem Alt.zeroR (A : Alt n) (x : V n) : A x z = false := by rw [A.sym,A.zero]
def Alt.nd (A : Alt n) := ∀ x, (∀ y, A x y = false) → x = z
def Alt.row (A : Alt n) (x : V n) : Lin n := ⟨A x, A.right x⟩
def Alt.sum (A B : Alt n) : Alt n := ⟨fun x y => A x y ^^ B x y, by
  intro x y t; rw [A.plus,B.plus]; exact x4 .., by
  intro x y; rw [A.sym,B.sym], by intro x; simp [A.diag,B.diag]⟩
def nullA : Alt n := ⟨fun _ _ => false, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
def Alt.sub (A : Alt (n+1)) : Alt n :=
  ⟨fun x y => A (up x) (up y), by intro x y t; rw [up_add,A.plus],
   fun _ _ => A.sym .., fun _ => A.diag ..⟩
def Alt.top (A : Alt (n+1)) : Lin n := (A.row e).rest
def border (l : Lin n) (A : Alt n) : Alt (n+1) where
  f x y := ((hd x && l (tl y)) ^^ (hd y && l (tl x))) ^^ A (tl x) (tl y)
  plus x y t := by
    simp only [hd_add,tl_add,l.plus,A.plus,andX,Bool.and_comm (hd t)]
    simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  sym x y := by rw [A.sym,Bool.xor_comm (hd x && _)]
  diag x := by simp [A.diag]
@[simp] theorem border_top (l : Lin n) (A : Alt n) : (border l A).top = l := by
  apply Lin.ext; intro x; simp [Alt.top,Lin.rest,Alt.row,border,e,up]
@[simp] theorem border_sub (l : Lin n) (A : Alt n) : (border l A).sub = A := by
  apply Alt.ext; intro x y; simp [Alt.sub,border,up]
theorem byBlocks {A B : Alt (n+1)} (h : A.top = B.top) (k : A.sub = B.sub) : A = B := by
  have a : ∀ x, A e (up x) = B e (up x) := fun x => congrArg (fun f : Lin n => f x) h
  have b : ∀ x y, A (up x) (up y) = B (up x) (up y) :=
    fun x y => congrArg (fun C : Alt n => C x y) k
  apply Alt.ext; intro x y; rw [← cat_eta x,← cat_eta y]
  cases hd x <;> cases hd y <;>
    simp only [cat_true,← show ∀ u : V n, up u = cat false u from fun _ => rfl,
      A.plus,B.plus,A.right,B.right,A.diag,B.diag,A.sym (up _) e,B.sym (up _) e,a,b]
theorem blocks (A : Alt (n+1)) : border A.top A.sub = A := by
  apply byBlocks <;> simp
theorem sum_border (a b : Lin n) (A B : Alt n) :
    (border a A).sum (border b B) = border (a.sum b) (A.sum B) := by
  apply byBlocks
  · change (border a A).top.sum (border b B).top = _
    simp
  · change (border a A).sub.sum (border b B).sub = _
    simp
end MTG
