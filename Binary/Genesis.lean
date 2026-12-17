import Families
/- Query bounds in terms of the actual signs of correlations.
One candidate is a normalized Boolean function with a nondegenerate polar form.
Row order is ignored, coordinate labels are fixed. -/
namespace MTG
set_option autoImplicit false
variable {n r : Nat}
structure Candidate (n : Nat) where
  A : Alt n
  good : A.nd
  f : V n → Bool
  norm : Normal A f
noncomputable def representative (a : Good n) : Candidate n :=
  ⟨a.val,a.property,Classical.choose (existsNormal a.property),
   Classical.choose_spec (existsNormal a.property)⟩
def Recovers {α : Type} (t : Candidate n → α) :=
  ∀ a b, t a = t b → Translates a.f b.f
noncomputable def ask (a b : Fin r → V n) (c : Candidate n) : V r :=
  fun i => answer c.f (a i) (b i)
noncomputable def readSigns (xs : List (Edge n)) (c : Candidate n) :=
  xs.map fun p => answer c.f (axis p.1) (axis p.2)
theorem reads (xs : List (Edge n)) (c : Candidate n) :
    readSigns xs c = readEdges xs c.A := by simp [readSigns,readEdges,signAnswer c.norm]
theorem fixedMin (m : Nat) (a b : Fin r → V (2*m+4)) (ok : Recovers (ask a b)) :
    N (2*m+4) ≤ r := by
  apply fixedProbeLower m a b
  intro A B ha hb e
  let x := representative ⟨A,ha⟩
  let y := representative ⟨B,hb⟩
  apply (familyIff x.good x.norm y.norm).mp
  apply ok x y
  funext i; unfold ask; rw [signAnswer x.norm,signAnswer y.norm]
  exact congrFun e i
theorem fixedAttained (n : Nat) : ∃ xs : List (Edge n),
    xs.length = N n ∧ (∀ p ∈ xs, p.1 ≠ p.2) ∧ Recovers (readSigns xs) := by
  obtain ⟨xs,l,v,h⟩ := fixedUpper n
  refine ⟨xs,l,v,?_⟩; intro a b e
  rw [reads,reads] at e
  exact (familyIff a.good a.norm b.norm).mpr (h _ _ e)
-- Any successful strategy of worst depth r gives a recovering r-bit
-- transcript by padding halted branches. The bound even allows arbitrary bits.
theorem adaptiveMin (m : Nat) (t : Candidate (2*m) → V r) (ok : Recovers t) :
    N (2*m) ≤ r+1 := by
  apply adaptiveLower m r (fun x => t (representative x))
  intro a b h
  apply Subtype.ext
  exact (familyIff (representative a).good (representative a).norm
    (representative b).norm).mp (ok _ _ h)

theorem adaptiveAttained (n : Nat) : ∃ (xs : List (Edge (n+2))) (ys : List Bool → List (Edge (n+2))),
    (∀ p ∈ xs, p.1 ≠ p.2) ∧
    (∀ t, (∀ p ∈ ys t, p.1 ≠ p.2) ∧ xs.length + (ys t).length + 1 = N (n+2)) ∧
    Recovers (fun c => (readSigns xs c,readSigns (ys (readSigns xs c)) c)) := by
  obtain ⟨xs,ys,d,l,h⟩ := twoRounds n
  refine ⟨xs,ys,d,l,?_⟩
  intro a b eq
  have eq1 : readSigns xs a = readSigns xs b := congrArg Prod.fst eq
  have eq2 : readSigns (ys (readSigns xs a)) a = readSigns (ys (readSigns xs b)) b :=
    congrArg Prod.snd eq
  rw [← eq1,reads,reads,reads] at eq2
  rw [reads,reads] at eq1
  exact (familyIff a.good a.norm b.norm).mpr (h _ _ a.good b.good eq1 eq2)

theorem invisible (a b : Candidate n) (S : V n → Prop) (k : Nat) :
    robust a.f S k ↔ robust b.f S k :=
  oldTests a.good b.good a.norm.1 b.norm.1 S k

-- MTG-005. Arbitrary coordinate sets, rows and alphabets, including infinite ones.
def separatesRows {I X Y : Type} (R : I → X → Y) (S : X → Prop) :=
  ∀ i j, i ≠ j → ∃ x, S x ∧ R i x ≠ R j x
def tolerates {I X Y : Type} (R : I → X → Y) (S : X → Prop) (k : Nat) :=
  ∀ e : List X, e.length ≤ k → separatesRows R (fun x => S x ∧ x ∉ e)
theorem erasures {I J X Y Z : Type} (R : I → X → Y) (P : J → X → Z)
    (h : ∀ S, separatesRows R S ↔ separatesRows P S) (S : X → Prop) (k : Nat) :
    tolerates R S k ↔ tolerates P S k :=
  ⟨fun a e t => (h _).mp (a e t),fun b e t => (h _).mpr (b e t)⟩
#print axioms triangular
#print axioms fixedMin
#print axioms fixedAttained
#print axioms adaptiveMin
#print axioms adaptiveAttained
#print axioms invisible
#print axioms erasures
end MTG
