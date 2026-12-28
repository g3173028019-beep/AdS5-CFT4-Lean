import AdS5CFT4.Perturbative.MagnonNumberShell
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
/-! # Every number-shell vector, not merely chosen homogeneous seeds.
The Euler polynomial operator acts diagonally on each actual monomial.
The true arbitrary-Q central shell is exactly the total Bose+Fermi
degree-Q support condition, so no missing occupation subspace remains. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
theorem eul_coeff (p:Poly) (d:Bool→₀ℕ):
    (eul p).coeff d=((d false:ℂ)+(d true:ℂ))*p.coeff d:=by
  induction p using MvPolynomial.induction_on' with
  | monomial m c=>
    unfold eul
    rw [X_mul_pderiv_monomial,X_mul_pderiv_monomial,MvPolynomial.coeff_add,MvPolynomial.coeff_smul,MvPolynomial.coeff_smul,coeff_monomial]
    rw [nsmul_eq_mul,nsmul_eq_mul]
    by_cases E:m=d
    · subst m;simp <;>ring
    · simp [E,Ne.symm E]
  | add p q hp hq=>
    have E:eul (p+q)=eul p+eul q:=by unfold eul;rw [(pderiv false).map_add,(pderiv true).map_add];ring
    rw [E,MvPolynomial.coeff_add,hp,hq,MvPolynomial.coeff_add];ring
def totalOccupation (x y:Bool) (d:Bool→₀ℕ):ℕ:=d false+d true+fc x y
theorem num_coeff (f:Wave) (x y:Bool) (d:Bool→₀ℕ):
    (num f x y).coeff d=(totalOccupation x y d:ℂ)*(f x y).coeff d:=by
  rw [num_formula,MvPolynomial.coeff_add,eul_coeff,←map_natCast C,coeff_C_mul]
  unfold totalOccupation;push_cast;ring
theorem shell_coeff_iff (n:ℕ) (f:Wave):
    Shell n f ↔ ∀ x y d,totalOccupation x y d≠n→(f x y).coeff d=0:=by
  constructor
  · intro H x y d D
    have E:=congrArg (fun p:Poly=>p.coeff d) (congrFun (congrFun H x) y)
    change (num f x y).coeff d=(C (n:ℂ)*f x y).coeff d at E
    rw [num_coeff,coeff_C_mul] at E
    by_contra C
    have T:=mul_right_cancel₀ C E
    exact D (by exact_mod_cast T)
  · intro H
    unfold Shell
    funext x y
    apply MvPolynomial.ext
    intro d
    change (num f x y).coeff d=(C (n:ℂ)*f x y).coeff d
    rw [num_coeff,coeff_C_mul]
    by_cases D:totalOccupation x y d=n
    · rw [D]
    · rw [H x y d D,mul_zero,mul_zero]
def shellSpace (n:ℕ):Submodule ℂ Wave where
  carrier:={f | ∀ x y d,totalOccupation x y d≠n→(f x y).coeff d=0}
  zero_mem':=by intro x y d D;change (0:Poly).coeff d=0;simp
  add_mem':=by
    intro f g F G x y d D
    change (f x y+g x y).coeff d=0
    rw [MvPolynomial.coeff_add,F x y d D,G x y d D,add_zero]
  smul_mem':=by
    intro a f F x y d D
    change (a • f x y).coeff d=0
    rw [MvPolynomial.coeff_smul,F x y d D,smul_zero]
theorem mem_shellSpace (n:ℕ) (f:Wave):f∈shellSpace n ↔ Shell n f:=(shell_coeff_iff _ _).symm
end AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc
#print axioms AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc.shell_coeff_iff
