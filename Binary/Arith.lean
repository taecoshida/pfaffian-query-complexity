import Count
namespace MTG
example (a b : Nat) : (a+1)*(b+2)=a*b+b+2*a+2 := by grind
theorem density (x k y : Nat) (hx : 1 ≤ x) (h : (x+2)*y ≤ 3*k*x) :
    (4*x+2)*(2*x*x*y) ≤ 3*((2*x-1)*(x*k))*(4*x) := by
  have q : (4*x+2)*(2*x*x*y) ≤ (4*x)*(2*x-1)*((x+2)*y) := by
    have a : (4*x+2)*(2*x) ≤ 4*(2*x-1)*(x+2) := by
      have b : 2*x-1+1 = 2*x := by omega
      have e : 4*(2*x-1)*(x+2)+8 = (4*x+2)*(2*x)+8*x := by grind
      omega
    have b := Nat.mul_le_mul_right (x*y) a
    grind
  have r := Nat.mul_le_mul_left ((4*x)*(2*x-1)) h
  exact Nat.le_trans q (by grind)
end MTG
