import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul

/-! Actual arbitrary-length polynomial j=1/2 singleton Lax generators.
The local noncompact Lie commutators are verified as genuine
differential-operator identities, and any distinct-site first-order
operators with independent coefficient polynomials commute. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.FullRTT
open MvPolynomial Complex

abbrev P(n:ℕ):=MvPolynomial (Fin n) ℂ
abbrev Op(n:ℕ):=Module.End ℂ (P n)

def firstOrder {n:ℕ}(i:Fin n)(a b:P n):Op n:=
    (LinearMap.mulLeft ℂ a).comp (pderiv i).toLinearMap+LinearMap.mulLeft ℂ b
def jp {n:ℕ}(i:Fin n):Op n:=firstOrder i (X i^2) (X i)
def j0 {n:ℕ}(i:Fin n):Op n:=firstOrder i (X i) (C (1/2))
def jm {n:ℕ}(i:Fin n):Op n:=firstOrder i (-1) 0
def bracket {n:ℕ}(a b:Op n):Op n:=a*b-b*a

theorem firstOrder_apply {n:ℕ}(i:Fin n)(a b f:P n):firstOrder i a b f=a*pderiv i f+b*f:=rfl
theorem jp_apply {n:ℕ}(i:Fin n)(f:P n):jp i f=X i^2*pderiv i f+X i*f:=rfl
theorem j0_apply {n:ℕ}(i:Fin n)(f:P n):j0 i f=X i*pderiv i f+C (1/2)*f:=rfl
theorem jm_apply {n:ℕ}(i:Fin n)(f:P n):jm i f= -pderiv i f:=by simp [jm,firstOrder_apply]

theorem bracket_self {n:ℕ}(a:Op n):bracket a a=0:=by simp [bracket]
theorem bracket_swap {n:ℕ}(a b:Op n):bracket b a= -bracket a b:=by simp [bracket,neg_sub]
theorem bracket_neg_l {n:ℕ}(a b:Op n):bracket (-a) b= -bracket a b:=by
  apply LinearMap.ext
  intro f
  simp only [bracket,LinearMap.sub_apply,LinearMap.neg_apply,Module.End.mul_apply,map_neg,neg_sub]
  abel
theorem bracket_neg_r {n:ℕ}(a b:Op n):bracket a (-b)= -bracket a b:=by
  apply LinearMap.ext
  intro f
  simp only [bracket,LinearMap.sub_apply,LinearMap.neg_apply,Module.End.mul_apply,map_neg,neg_sub]
  abel

theorem zero_plus_lie {n:ℕ}(i:Fin n):bracket (j0 i) (jp i)=jp i:=by
  apply LinearMap.ext
  intro f
  simp only [bracket,LinearMap.sub_apply,Module.End.mul_apply,j0_apply,jp_apply,map_add,pderiv_mul,
    pderiv_pow,pderiv_C,pderiv_X_self,Nat.reduceSub,pow_one,zero_mul,mul_zero,one_mul,mul_one,
    add_zero,zero_add]
  ring

theorem zero_minus_lie {n:ℕ}(i:Fin n):bracket (j0 i) (jm i)= -jm i:=by
  apply LinearMap.ext
  intro f
  simp only [bracket,LinearMap.sub_apply,LinearMap.neg_apply,Module.End.mul_apply,j0_apply,jm_apply,
    map_add,map_neg,pderiv_mul,pderiv_C,pderiv_X_self,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add]
  ring

theorem plus_minus_lie {n:ℕ}(i:Fin n):bracket (jp i) (jm i)=(2:ℂ) • j0 i:=by
  apply LinearMap.ext
  intro f
  simp only [bracket,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,jp_apply,jm_apply,j0_apply,
    map_add,map_neg,pderiv_mul,pderiv_pow,pderiv_X_self,Nat.reduceSub,pow_one,zero_mul,mul_zero,
    one_mul,mul_one,add_zero,zero_add,smul_eq_C_mul]
  ring_nf
  rw [map_ofNat, mul_assoc f]
  have E : (2:P n)*C (1/2)=1:=by
    rw [←map_ofNat (C : ℂ →+* P n),←map_mul]
    norm_num
  rw [E,mul_one]

theorem firstOrder_distinct_commute {n:ℕ}{i j:Fin n}(a b c d:P n)
    (A:pderiv i c=0)(B:pderiv i d=0)(C0:pderiv j a=0)(D:pderiv j b=0):
    Commute (firstOrder i a b) (firstOrder j c d):=by
  show firstOrder i a b*firstOrder j c d=firstOrder j c d*firstOrder i a b
  apply LinearMap.ext
  intro f
  simp only [Module.End.mul_apply,firstOrder_apply,map_add,pderiv_mul,A,B,C0,D,zero_mul,
    zero_add,pderiv_comm i j]
  ring

#print axioms zero_plus_lie
#print axioms zero_minus_lie
#print axioms plus_minus_lie
#print axioms firstOrder_distinct_commute
end AdS5CFT4.Perturbative.SL2.FullRTT
