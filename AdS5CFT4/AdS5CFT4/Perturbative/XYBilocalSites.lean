import AdS5CFT4.Perturbative.RationalRMatrix
import Mathlib.Algebra.Group.End

/-! Actual finite binary-polarization chain operators.
A state is a complex wavefunction on all finite spin
words; P literally exchanges the specified input sites,
and Z multiplies by the spin polarization. The ordered
bilocal is the z-component commutator-form
B_ij=(Z_i−Z_j)P_ij/2, equivalent to the anti-symmetric
two-site raising/lowering action. No abstract conserved
Yangian charge is imposed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XYBilocal
open Equiv Equiv.Perm
open scoped BigOperators
variable {n:ℕ}
abbrev Config(n:ℕ):=Fin n→Bool
abbrev State(n:ℕ):=Config n→ℂ
abbrev Op(n:ℕ):=Module.End ℂ (State n)

def mag (b:Bool):ℂ:=if b then 1 else -1

def permOp(p:Equiv.Perm (Fin n)):Op n where
  toFun f:=fun w=>f (w∘p)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def Z(i:Fin n):Op n where
  toFun f:=fun w=>mag (w i)*f w
  map_add' f g:=by funext w;simp [Pi.add_apply];ring
  map_smul' c f:=by funext w;simp [Pi.smul_apply,smul_eq_mul];ring

def P(i j:Fin n):Op n:=permOp (Equiv.swap i j)

theorem permOp_mul(p q:Equiv.Perm (Fin n)):permOp p*permOp q=permOp (p*q):=by
  ext f w
  rfl

theorem permOp_one:permOp (1:Equiv.Perm (Fin n))=1:=by
  ext f w
  rfl

theorem P_square(i j:Fin n):P i j*P i j=1:=by
  unfold P
  rw [permOp_mul,swap_mul_self,permOp_one]

theorem P_comm(i j:Fin n):P i j=P j i:=by unfold P;rw [Equiv.swap_comm]

theorem perm_Z(p:Equiv.Perm (Fin n))(i:Fin n):
    permOp p*Z i=Z (p i)*permOp p:=by
  ext f w
  rfl

theorem perm_P (p:Equiv.Perm (Fin n))(i j:Fin n):
    permOp p*P i j=P (p i) (p j)*permOp p:=by
  unfold P
  rw [permOp_mul,permOp_mul,mul_swap_eq_swap_mul]

def B(i j:Fin n):Op n:=(1/2:ℂ) • ((Z i-Z j)*P i j)

theorem actual_B_action(i j:Fin n)(f:State n)(w:Config n):
    B i j f w=((mag (w i)-mag (w j))/2)*f (w∘Equiv.swap i j):=by
  unfold B
  change (1/2:ℂ)*((mag (w i))*f (w∘Equiv.swap i j)-
    (mag (w j))*f (w∘Equiv.swap i j))=_
  ring

theorem B_anti(i j:Fin n):B j i= -B i j:=by
  apply LinearMap.ext
  intro f
  funext w
  change B j i f w= -B i j f w
  rw [actual_B_action,actual_B_action,Equiv.swap_comm j i]
  ring

theorem B_square_read(i j:Fin n):B i j*P i j=(1/2:ℂ) • (Z i-Z j):=by
  unfold B
  rw [smul_mul_assoc,mul_assoc,P_square,mul_one]

theorem perm_B (p:Equiv.Perm (Fin n))(i j:Fin n):
    permOp p*B i j=B (p i) (p j)*permOp p:=by
  unfold B
  rw [mul_smul_comm,smul_mul_assoc,←mul_assoc,mul_sub,perm_Z,perm_Z,
    ←sub_mul,mul_assoc,perm_P,←mul_assoc]

theorem B_equal_spin(i j:Fin n)(f:State n)(w:Config n)(H:w i=w j):B i j f w=0:=by
  rw [actual_B_action,H,sub_self,zero_div,zero_mul]

theorem B_up_down(i j:Fin n)(f:State n)(w:Config n)(H:w i=true)(K:w j=false):
    B i j f w=f (w∘Equiv.swap i j):=by
  rw [actual_B_action,H,K]
  norm_num [mag]

theorem B_down_up(i j:Fin n)(f:State n)(w:Config n)(H:w i=false)(K:w j=true):
    B i j f w= -f (w∘Equiv.swap i j):=by
  rw [actual_B_action,H,K]
  norm_num [mag]

#print axioms perm_B
#print axioms actual_B_action
end AdS5CFT4.Perturbative.XYBilocal
