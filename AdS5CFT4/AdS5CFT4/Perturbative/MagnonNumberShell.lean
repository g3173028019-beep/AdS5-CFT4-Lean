import AdS5CFT4.Perturbative.MagnonSymmetricAlgebra

/-! # Preserved fixed-charge sectors of the full polynomial representation

The scalar central element is the number operator on two bosonic and two
fermionic modes. Prove its commutation with all physical Q,S directly,
including the derivative lowering and X-raising terms, then evaluate it
on actual graded-homogeneous polynomials using the finite Euler identity.
Every positive shell below is inhabited by an explicit nonzero monomial. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc
open MvPolynomial
set_option linter.unusedSimpArgs false
def eul (p : Poly) :=X false*pderiv false p+X true*pderiv true p
def fc (x y : Bool) :=x.toNat+y.toNat
def scale (a : ℂ) (f : Wave) : Wave:=fun x y=>C a*f x y
def Shell (n : ℕ) (f : Wave) : Prop:=num f=scale (n:ℂ) f

theorem num_formula (f : Wave) (x y : Bool) : num f x y=eul (f x y)+(fc x y:Poly)*f x y:=by
  cases x <;>cases y <;>simp [eul,num,bos,fer,theta,erase,fc,sign] <;>ring
theorem eul_d (a : Bool) (p : Poly) : pderiv a (eul p)=pderiv a p+eul (pderiv a p):=by
  cases a <;>simp [eul,pderiv_mul,pderiv_comm true false] <;>ring
theorem eul_X (a : Bool) (p : Poly) : eul (X a*p)=X a*p+X a*eul p:=by
  cases a <;>simp [eul,pderiv_mul] <;>ring
theorem eul_linear (a b : ℂ) (p q : Poly) : eul (C a*p+C b*q)=C a*eul p+C b*eul q:=by simp [eul,pderiv_C_mul];ring
theorem eul_zero : eul 0=0:=by simp [eul] <;>ring
theorem eul_neg (p:Poly) : eul (-p)= -eul p:=by simp [eul] <;>ring
theorem num_linear (a b : ℂ) (f g : Wave) : num (lin a b f g)=lin a b (num f) (num g):=by
  funext x y;simp only [lin,num_formula,eul_linear];ring

theorem comm_A (i j : Bool) (f : Wave) : num (Aop i j f)=Aop i j (num f):=by
  funext x y;cases i <;>cases x <;>cases y <;>simp [num_formula,Aop,theta,fc,sign,eul_zero,eul_neg,eul_d] <;>ring
theorem comm_B (i j : Bool) (f : Wave) : num (Bop i j f)=Bop i j (num f):=by
  funext x y;cases j <;>cases x <;>cases y <;>simp [num_formula,Bop,erase,fc,sign,eul_zero,eul_neg,eul_X] <;>ring

theorem scale_op (z a b : ℂ) (i j k l : Bool) (f : Wave) :
    op a b i j k l (scale z f)=scale z (op a b i j k l f):=by
  have L : scale z f=lin z 0 f f:=by funext x y;simp [scale,lin]
  rw [L,op,A_lin,B_lin];funext x y;simp [op,lin,scale];ring

theorem shell_op {n : ℕ} {f : Wave} (H : Shell n f) (a b : ℂ) (i j k l : Bool) :
    Shell n (op a b i j k l f):=by
  unfold Shell;rw [op,num_linear,comm_A,comm_B,show num f=scale (n:ℂ) f from H]
  exact scale_op _ _ _ _ _ _ _ _

theorem euler_homogeneous {p : Poly} {d : ℕ} (H : p.IsHomogeneous d) : eul p=(d:Poly)*p:=by
  have E:=H.sum_X_mul_pderiv
  simpa [eul,Fintype.sum_bool,nsmul_eq_mul,add_comm] using E

theorem actual_shell {n : ℕ} {f : Wave}
    (degree : ∀x y,(f x y).IsHomogeneous (n-fc x y))
    (support : ∀x y,n<fc x y→f x y=0) : Shell n f:=by
  unfold Shell;funext x y;rw [num_formula,euler_homogeneous (degree x y),scale,map_natCast]
  by_cases V : fc x y≤n
  · rw [Nat.cast_sub V];ring
  · simp [support x y (lt_of_not_ge V)]

def scalar_seed (n : ℕ) : Wave:=fun x y=>if x || y then 0 else X false^n
theorem inhabited (n : ℕ) : Shell n (scalar_seed n) ∧ scalar_seed n false false≠0:=by
  constructor
  · apply actual_shell
    · intro x y;cases x <;>cases y <;>simp [scalar_seed,fc,isHomogeneous_zero]
      simpa using (isHomogeneous_X (R:=ℂ) (false:Bool)).pow n
    · intro x y;cases x <;>cases y <;>simp [scalar_seed,fc]
  · simp [scalar_seed,pow_ne_zero _ (X_ne_zero false)]
end AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc
#print axioms AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc.shell_op
#print axioms AdS5CFT4.Perturbative.MagnonRep.SymmetricOsc.inhabited
