import Pf
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

-- The polynomial left in a fibre of the two-hole model.
def residual (u v x y z : K) := u*x + v*y + u*v*z

theorem collision (t du dv dx dy dz : K)
    (extra : dz = 0 ∨ ∃ c : K, c ≠ 0 ∧ c ≠ 1) :
    ∃ u v x y z : K, residual u v x y z = t ∧
      residual (u+du) (v+dv) (x+dx) (y+dy) (z+dz) = t := by
  unfold residual
  by_cases hu : du = 0
  case neg =>
    let b := t - (1+dv)*(t+dy) - du*(1+dv)*dz
    have h : du * (b/du) = b := by grind
    refine ⟨0,1,b/du-dx,t,0,by grind,?_⟩
    rw [show b/du-dx+dx = b/du from by grind,show ∀ s : K, 0+s = s from by intro; grind,h]
    unfold b; grind
  by_cases hv : dv = 0
  case neg =>
    let b := t - (1+du)*(t+dx) - (1+du)*dv*dz
    have h : dv * (b/dv) = b := by grind
    refine ⟨1,0,t,b/dv-dy,0,by grind,?_⟩
    rw [show b/dv-dy+dy = b/dv from by grind,show ∀ s : K, 0+s = s from by intro; grind,h]
    unfold b; grind
  subst du; subst dv
  by_cases hy : dy = 0
  · exact ⟨0,1,0,t,0,by grind,by grind⟩
  have key : ∃ u : K, u ≠ 0 ∧ dy+u*dz ≠ 0 := by
    by_cases e : dy+1*dz = 0
    · rcases extra with z|⟨c,hc,ne⟩
      · grind
      · exact ⟨c,hc,by grind⟩
    · exact ⟨1,Ne.symm Field.zero_ne_one,e⟩
  obtain ⟨u,h,k⟩ := key
  let v := (-u*dx)/(dy+u*dz)
  have f : v * (dy+u*dz) = -u*dx := by unfold v; grind
  have g : u*(t/u) = t := by grind
  exact ⟨u,v,t/u,0,0,by grind,by grind⟩

theorem adjacent (t du dv dx dy : K) :
    ∃ u v x y : K, u*x+v*y = t ∧ (u+du)*(x+dx)+(v+dv)*(y+dy) = t := by
  by_cases h : du = 0
  case neg =>
    let b := t - (1+dv)*(t+dy)
    have e : du*(b/du) = b := by grind
    refine ⟨0,1,b/du-dx,t,by grind,?_⟩
    rw [show b/du-dx+dx = b/du from by grind,show ∀ s : K, 0+s = s from by intro; grind,e]; unfold b; grind
  by_cases k : dv = 0
  case neg =>
    let b := t - (1+du)*(t+dx)
    have e : dv*(b/dv) = b := by grind
    refine ⟨1,0,t,b/dv-dy,by grind,?_⟩
    rw [show b/dv-dy+dy = b/dv from by grind,show ∀ s : K, 0+s = s from by intro; grind,e]; unfold b; grind
  subst du; subst dv
  by_cases u : dy = 0
  · exact ⟨0,1,0,t,by grind,by grind⟩
  · have m : (-dx/dy)*dy = -dx := by grind
    exact ⟨1,-dx/dy,t,0,by grind,by grind⟩
#print axioms collision
#print axioms adjacent
end D3
