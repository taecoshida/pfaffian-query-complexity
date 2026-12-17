import Signs
namespace MTG
set_option autoImplicit false
variable {n : Nat} {A B : Alt n} {f g : V n → Bool}
def Translates (f g : V n → Bool) := ∃ u, ∀ x, g x = f (x ⊹ u)
theorem translateUnique (h : A.nd) (p : Normal A f) (q : Normal A g) :
    Translates f g := by
  let l : Lin n := ⟨fun x => (g x ^^ f x) ^^ (g z ^^ f z),by
    intro x y; rw [p.1 x y,q.1 x y]
    exact (show ∀ a b c d i j k : Bool,
      ((a ^^ b ^^ i ^^ k) ^^ (c ^^ d ^^ j ^^ k) ^^ (i ^^ j)) =
      ((a ^^ c ^^ (i ^^ j)) ^^ (b ^^ d ^^ (i ^^ j))) by decide) _ _ _ _ _ _ _⟩
  obtain ⟨u,hu⟩ := dual h l
  let b := g z ^^ f u
  have r (x : V n) : g x = (b ^^ f (x ⊹ u)) := by
    have hx : A u x = (g x ^^ f x ^^ (g z ^^ f z)) :=
      congrArg (fun l' : Lin n => l' x) hu
    rw [p.1 x u,A.sym x u,hx]
    unfold b
    exact (show ∀ a c d i j : Bool, a = (i ^^ c ^^ (d ^^ c ^^ j ^^ (a ^^ d ^^ (i ^^ j)))) by decide) _ _ _ _ _
  have t : mass g = sg b * mass f := by
    unfold mass
    simp only [r,sgX,scale,translate (fun x => sg (f x))]
  cases hb : b
  · exact ⟨u,fun x => by simpa [hb] using r x⟩
  · rw [hb,show sg true = -1 from rfl,Int.neg_one_mul] at t
    have := p.2; have := q.2; omega
theorem familyIff (h : A.nd) (p : Normal A f) (q : Normal B g) :
    Translates f g ↔ A = B := by
  constructor
  · rintro ⟨u,t⟩
    have r (a b : V n) : corr g a b = corr f a b := by
      have s (x a : V n) : (x ⊹ a) ⊹ u = (x ⊹ u) ⊹ a := by
        rw [add_assoc,add_assoc,add_comm a u]
      unfold corr; simp only [t,s _ a,s _ b]
      exact translate (fun x => sg (f x) * sg (f (x ⊹ a)) * sg (f (x ⊹ b))) u
    apply Alt.ext; intro x y
    rw [← signAnswer p,← signAnswer q]; unfold answer; rw [r]
  · rintro rfl; exact translateUnique h p q

def diff (f : V n → Bool) (s t x : V n) := f (x ⊹ s) ^^ f (x ⊹ t)
theorem diffRule (p : Polar A f) (s t x : V n) :
    diff f s t x = ((f s ^^ f t) ^^ A (s ⊹ t) x) := by
  unfold diff; rw [p x s,p x t,A.plus,A.sym s x,A.sym t x]
  exact (show ∀ i j k l a b : Bool, ((i ^^ j ^^ l ^^ a) ^^ (i ^^ k ^^ l ^^ b))
    = ((j ^^ k) ^^ (a ^^ b)) by decide) _ _ _ _ _ _
theorem diffRealize (h : A.nd) (p : Polar A f) {l : Lin n} (ne : l ≠ zeroL) (b : Bool) :
    ∃ s t, s ≠ t ∧ diff f s t = (fun x => b ^^ l x) := by
  obtain ⟨u,hu⟩ := dual h l
  have eq (x : V n) : A u x = l x := congrArg (fun k : Lin n => k x) hu
  have nz : u ≠ z := by
    intro he; apply ne; apply Lin.ext; intro x; rw [← eq,he,A.zero]; rfl
  have ex : ∃ x, l x = (f z ^^ f u ^^ b) := by
    cases f z ^^ f u ^^ b
    · exact ⟨z,l.zero⟩
    · exact Lin.hit ne
  obtain ⟨x,hx⟩ := ex
  refine ⟨u ⊹ x,x,?_,?_⟩
  · intro he; exact nz (by rw [← undo u x,he,add_self])
  · funext y; rw [diffRule p,undo,eq,p u x,eq,hx]
    exact (show ∀ i j k b c : Bool, ((i ^^ j ^^ k ^^ (k ^^ i ^^ b)) ^^ j ^^ c)
      = (b ^^ c) by decide) _ _ _ _ _
theorem sameDifferences (ha : A.nd) (hb : B.nd) (p : Polar A f) (q : Polar B g)
    {s t : V n} (hne : s ≠ t) : ∃ u v, u ≠ v ∧ diff g u v = diff f s t := by
  have ne : A.row (s ⊹ t) ≠ zeroL := by
    intro he
    exact hne (add_eq_z.mp (ha _ (fun x => congrArg (fun k : Lin n => k x) he)))
  obtain ⟨u,v,k,r⟩ := diffRealize hb q ne (f s ^^ f t)
  exact ⟨u,v,k,by rw [r]; funext x; exact (diffRule p _ _ _).symm⟩

def success (f : V n → Bool) (S : V n → Prop) :=
  ∀ s t, s ≠ t → ∃ x, S x ∧ diff f s t x = true
def robust (f : V n → Bool) (S : V n → Prop) (k : Nat) :=
  ∀ er : List (V n), er.length ≤ k → success f (fun x => S x ∧ x ∉ er)
theorem oldTests (ha : A.nd) (hb : B.nd) (p : Polar A f) (q : Polar B g)
    (S : V n → Prop) (k : Nat) : robust f S k ↔ robust g S k := by
  constructor
  · intro h er he s t ht
    obtain ⟨u,v,ne,r⟩ := sameDifferences hb ha q p ht
    rw [← r]; exact h er he u v ne
  · intro h er he s t ht
    obtain ⟨u,v,ne,r⟩ := sameDifferences ha hb p q ht
    rw [← r]; exact h er he u v ne
#print axioms familyIff
#print axioms oldTests
end MTG
