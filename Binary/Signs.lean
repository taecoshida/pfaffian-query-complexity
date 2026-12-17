import Mass
namespace MTG
set_option autoImplicit false
variable {n : Nat} {A : Alt n} {f g : V n → Bool}

theorem rowHit (h : A.nd) {x : V n} (k : x ≠ z) : ∃ y, A x y = true := by
  apply Lin.hit (l:=A.row x); intro e
  exact k (h x (fun y => congrArg (fun l : Lin n => l y) e))
theorem cancelChar (h : A.nd) {a : V n} (ha : a ≠ z) :
    total (fun x => sg (A a x)) = 0 := by
  obtain ⟨u,hu⟩ := rowHit h ha
  have t := translate (fun x => sg (A a x)) u
  simp only [A.right,hu,Bool.xor_comm _ true,sgX,scale,show sg true = -1 from rfl] at t
  omega
theorem massSq (h : A.nd) (p : Polar A f) : mass f * mass f = (2:Int)^n := by
  let F := fun x a => sg (f x) * sg (f (a ⊹ x))
  have hs (x : V n) : total (F x) = mass f * sg (f x) := by
    unfold F; rw [scale,translate (fun y => sg (f y)),Int.mul_comm]; rfl
  have hz (a : V n) (ha : a ≠ z) : total (fun x => F x a) = 0 := by
    have r : (fun x => F x a) = (fun x => sg (f a ^^ f z) * sg (A a x)) := by
      funext x; unfold F; rw [p a x,← sgX,← sgX]
      exact congrArg sg ((show ∀ b c d e : Bool, (b ^^ (c ^^ b ^^ d ^^ e)) =
        (c ^^ d ^^ e) by decide) _ _ _ _)
    rw [r,scale,cancelChar h ha,Int.mul_zero]
  have hz0 : total (fun x => F x z) = (2:Int)^n := by
    have r : (fun x => F x z) = (fun _ => (1:Int)) := by
      funext x; unfold F; rw [z_add,← sgX,Bool.xor_self]; rfl
    rw [r,totalOne]
  have t := flip F
  rw [delta _ hz,hz0] at t
  simpa only [hs,scale,mass] using t

def Normal (A : Alt n) (f : V n → Bool) := Polar A f ∧ 0 < mass f
theorem existsNormal (h : A.nd) : ∃ f, Normal A f := by
  obtain ⟨f,p⟩ := raw A
  have nz : mass f ≠ 0 := by
    intro hh; have t := massSq h p; rw [hh,Int.zero_mul] at t
    have pos : (0:Int) < 2^n := Int.pow_pos (by decide)
    omega
  by_cases e : 0 < mass f
  · exact ⟨f,p,e⟩
  refine ⟨fun x => true ^^ f x,?_,?_⟩
  · intro x y; dsimp only; rw [p x y]
    generalize f x = a; generalize f y = b; generalize f z = c; generalize A x y = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  · unfold mass at *
    simp only [sgX,scale,show sg true = -1 from rfl]; omega

noncomputable def corr (f : V n → Bool) (a b : V n) :=
  total (fun x => sg (f x) * sg (f (x ⊹ a)) * sg (f (x ⊹ b)))
theorem triple (p : Polar A f) (a b : V n) : corr f a b = sg (A a b) * mass f := by
  have r : (fun x => sg (f x) * sg (f (x ⊹ a)) * sg (f (x ⊹ b))) =
      (fun x => sg (A a b) * sg (f (x ⊹ (a ⊹ b)))) := by
    funext x; rw [← sgX,← sgX,← sgX,p x a,p x b,p x (a ⊹ b),p a b,A.right]
    apply congrArg sg
    exact (show ∀ i j k l m r s : Bool,
      (i ^^ (i ^^ j ^^ l ^^ m) ^^ (i ^^ k ^^ l ^^ r)) =
        (s ^^ (i ^^ (j ^^ k ^^ l ^^ s) ^^ l ^^ (m ^^ r))) by decide) _ _ _ _ _ _ _
  unfold corr; rw [r,scale,translate (fun y => sg (f y))]; rfl
noncomputable def answer (f : V n → Bool) (a b : V n) : Bool := decide (corr f a b < 0)
theorem signAnswer (p : Normal A f) (a b : V n) : answer f a b = A a b := by
  unfold answer; rw [triple p.1]; have h := p.2
  cases A a b <;> simp [sg] <;> omega
#print axioms massSq
#print axioms existsNormal
#print axioms signAnswer
end MTG
