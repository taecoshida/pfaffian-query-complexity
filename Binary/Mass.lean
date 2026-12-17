import Rounds
namespace MTG
set_option autoImplicit false
variable {n : Nat}
noncomputable def cube (n : Nat) := Classical.choose (sizeV n)
theorem cubeSpec (n : Nat) : (cube n).Nodup ∧ (cube n).length = 2^n ∧ ∀ x, x ∈ cube n :=
  Classical.choose_spec (sizeV n)
noncomputable def total (f : V n → Int) := ((cube n).map f).sum
def sg (b : Bool) : Int := if b then -1 else 1
theorem sgX (a b : Bool) : sg (a ^^ b) = sg a * sg b := by cases a <;> cases b <;> decide
theorem orderSum {l k : List Int} (h : l.Perm k) : l.sum = k.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b
theorem translate (f : V n → Int) (u : V n) :
    total (fun x => f (x ⊹ u)) = total f := by
  have p : ((cube n).map (fun x => x ⊹ u)).Perm (cube n) := by
    have i : Inj (fun x => x ⊹ u) := by
      intro x y h; simpa using congrArg (fun t => t ⊹ u) h
    apply (List.perm_ext_iff_of_nodup (mapNd i (cubeSpec n).1) (cubeSpec n).1).mpr
    intro x; exact ⟨fun _ => (cubeSpec n).2.2 _, fun _ =>
      List.mem_map.mpr ⟨x ⊹ u,(cubeSpec n).2.2 _,undo ..⟩⟩
  simpa [total,List.map_map,Function.comp_def] using orderSum (p.map f)
theorem totalAdd (f g : V n → Int) :
    total (fun x => f x + g x) = total f + total g := by
  unfold total; induction cube n with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]; omega
theorem scale (c : Int) (f : V n → Int) :
    total (fun x => c * f x) = c * total f := by
  unfold total; induction cube n with
  | nil => simp
  | cons _ _ ih => simp [Int.mul_add,ih]
theorem totalZero : total (fun _ : V n => (0:Int)) = 0 := by
  unfold total; induction cube n <;> simp_all
theorem flip (f : V n → V n → Int) :
    total (fun x => total (f x)) = total (fun y => total (fun x => f x y)) := by
  have aux (xs : List (V n)) :
      (xs.map (fun x => total (f x))).sum = total (fun y => (xs.map (fun x => f x y)).sum) := by
    induction xs with
    | nil => simp [totalZero]
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,totalAdd]
  exact aux (cube n)
theorem delta (h : V n → Int) (a : ∀ x, x ≠ z → h x = 0) : total h = h z := by
  classical
  have aux (l : List (V n)) (d : l.Nodup) :
      (l.map h).sum = if z ∈ l then h z else 0 := by
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨no,nd⟩ := List.nodup_cons.mp d
      by_cases e : x = z
      · subst x; simp [ih nd,no]
      · simp [ih nd,a x e,Ne.symm e]
  simpa [total,(cubeSpec n).2.2] using aux (cube n) (cubeSpec n).1
theorem totalOne : total (fun _ : V n => (1:Int)) = (2:Int)^n := by
  have aux (l : List (V n)) : (l.map (fun _ => (1:Int))).sum = (l.length : Int) := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons]; omega
  simpa [total,(cubeSpec n).2.1] using aux (cube n)
noncomputable def mass (f : V n → Bool) := total fun x => sg (f x)
def Polar (A : Alt n) (f : V n → Bool) :=
  ∀ x y, f (x ⊹ y) = ((f x ^^ f y) ^^ f z ^^ A x y)
theorem raw (A : Alt n) : ∃ f, Polar A f := by
  induction n with
  | zero =>
    refine ⟨fun _ => false,?_⟩; intro x y; rw [empty_eq x,A.zero]; rfl
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih A.sub
    refine ⟨fun x => (hd x && A.top (tl x)) ^^ f (tl x),?_⟩
    intro x y
    have b : A x y = (((hd x && A.top (tl y)) ^^ (hd y && A.top (tl x))) ^^ A.sub (tl x) (tl y)) :=
      congrArg (fun C : Alt (n+1) => C x y) (blocks A).symm
    dsimp only
    rw [b,hd_add,tl_add,A.top.plus,hf _ _,show hd (z : V (n+1)) = false by rfl,
        show tl (z : V (n+1)) = z by rfl]
    simp only [andX,Bool.and_comm (hd x) (_ ^^ _),Bool.and_comm (hd y) (_ ^^ _),Bool.false_and,Bool.false_xor]
    simp only [Bool.and_comm,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
end MTG
