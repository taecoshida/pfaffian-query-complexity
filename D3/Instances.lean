import Main
namespace D3
open Lean.Grind
-- Concrete tests of both small characteristics.

section
local instance : Inv (Fin 2) := ⟨id⟩
local instance : Div (Fin 2) := ⟨fun a b => a*b⟩
local instance : HPow (Fin 2) Int (Fin 2) := ⟨fun a i => a ^ i.natAbs⟩
local instance : Field (Fin 2) where
  div_eq_mul_inv := by intros; rfl
  zero_ne_one := by decide
  inv_zero := rfl
  mul_inv_cancel := by decide
  zpow_zero := by intro x; change x ^ (0 : Nat) = 1; exact Semiring.pow_zero _
  zpow_succ := by
    intro x n; change x ^ ((n:Int)+1).natAbs = x ^ (n:Int).natAbs * x
    rw [show ((n:Int)+1).natAbs = n+1 from by omega,show (n:Int).natAbs = n from rfl]
    exact Semiring.pow_succ _ _
  zpow_neg := by
    intro x m; change x ^ (-m).natAbs = x ^ m.natAbs
    rw [Int.natAbs_neg]

theorem over2 (n : Nat) :
    ∃ H : Graph (Fin (2*n+4)),
      Batches H (List.finRange (2*n+4)) (n+2) (1 : Fin 2) (N (2*n+4) - 1) ∧
      cost H (List.finRange (2*n+4)) = N (2*n+4) - (2*n+4) :=
  (exactTwoBatches n (1 : Fin 2) (by decide)).2.2.2.1
#print axioms over2
end

section
local instance : Inv (Fin 3) := ⟨id⟩
local instance : Div (Fin 3) := ⟨fun a b => a*b⟩
local instance : HPow (Fin 3) Int (Fin 3) := ⟨fun a i => a ^ i.natAbs⟩
local instance : Field (Fin 3) where
  div_eq_mul_inv := by intros; rfl
  zero_ne_one := by decide
  inv_zero := rfl
  mul_inv_cancel := by decide
  zpow_zero := by intro x; change x ^ (0 : Nat) = 1; exact Semiring.pow_zero _
  zpow_succ := by
    intro x n; change x ^ ((n:Int)+1).natAbs = x ^ (n:Int).natAbs * x
    rw [show ((n:Int)+1).natAbs = n+1 from by omega,show (n:Int).natAbs = n from rfl]
    exact Semiring.pow_succ _ _
  zpow_neg := by
    intro x m; change x ^ (-m).natAbs = x ^ m.natAbs
    rw [Int.natAbs_neg]

theorem over3 (n : Nat) :
    ∃ H : Graph (Fin (2*n+4)),
      Batches H (List.finRange (2*n+4)) (n+2) (1 : Fin 3) (N (2*n+4) - 1) ∧
      cost H (List.finRange (2*n+4)) = N (2*n+4) - (2*n+4) :=
  (exactTwoBatches n (1 : Fin 3) (by decide)).2.2.2.1
#print axioms over3
end

theorem overRat (n : Nat) :
    ∃ H : Graph (Fin (2*n+4)),
      Batches H (List.finRange (2*n+4)) (n+2) (1 : Rat) (N (2*n+4) - 1) ∧
      cost H (List.finRange (2*n+4)) = N (2*n+4) - (2*n+4) :=
  (exactTwoBatches n (1 : Rat) (by decide)).2.2.2.1
#print axioms overRat
end D3
