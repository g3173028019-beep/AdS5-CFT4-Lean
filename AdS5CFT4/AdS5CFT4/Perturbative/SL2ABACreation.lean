import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Complex.Basic
/-! # Actual two-site collinear j=1/2 creation operator.
Use the same scalar divided-jet realization as the previously measured
SL2 light-ray kernel: S⁺=z²∂+z and S⁰=z∂+1/2, S⁻=−∂.
The source rational auxiliary Lax is here in the physical complex
spectral convention L(u)=uI+i[[S⁰,S⁻],[S⁺,−S⁰]].
Its actual lower-left two-site entry is K+i u R. All objects below
are true polynomial differential operators, not fitted matrices. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.ABA
open MvPolynomial Complex Matrix
abbrev P:=MvPolynomial (Fin 2) ℂ
abbrev End:=Module.End ℂ P
def plus (i:Fin 2):End:=(LinearMap.mulLeft ℂ ((X i:P)^2)).comp (pderiv i).toLinearMap+LinearMap.mulLeft ℂ (X i)
def zero (i:Fin 2):End:=(LinearMap.mulLeft ℂ (X i)).comp (pderiv i).toLinearMap+(1/2:ℂ) • (1:End)
def minus (i:Fin 2):End:= -(pderiv (R:=ℂ) i).toLinearMap
def R:End:=plus 0+plus 1
def K:End:=zero 0*plus 1-plus 0*zero 1
def COp(u:ℂ):End:=K+(I*u) • R

def lax (i:Fin 2)(u:ℂ):Matrix (Fin 2) (Fin 2) End:=
  fun a b=>if a=0 then if b=0 then u • 1+I • zero i else I • minus i
    else if b=0 then I • plus i else u • 1-I • zero i

theorem plus_apply(i:Fin 2)(p:P):plus i p=(X i)^2*pderiv i p+X i*p:=by
  rfl
theorem zero_apply(i:Fin 2)(p:P):zero i p=X i*pderiv i p+C (1/2)*p:=by
  simp [zero,LinearMap.mulLeft_apply,MvPolynomial.smul_eq_C_mul]
theorem R_apply(p:P):R p=plus 0 p+plus 1 p:=rfl
theorem K_apply(p:P):K p=zero 0 (plus 1 p)-plus 0 (zero 1 p):=rfl

private theorem creation_algebra {T:Type*}[Ring T][Algebra ℂ T](u:ℂ)(p q z w:T):
    (I • p)*(u • 1+I • w)+(u • 1-I • z)*(I • q)=z*q-p*w+(I*u) • (p+q):=by
  simp only [mul_add,sub_mul,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,smul_smul,one_mul,mul_one,I_mul_I,
    neg_one_smul,sub_neg_eq_add]
  rw [show u*I=I*u by ring]
  abel

theorem actual_lax_creation(u:ℂ):(lax 0 u*lax 1 u) (1:Fin 2) 0=COp u:=by
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  simp only [lax,show (1:Fin 2)≠0 by decide,if_true,if_false]
  exact creation_algebra u (plus 0) (plus 1) (zero 0) (zero 1)

theorem actual_plus_monomial(i:Fin 2)(k:ℕ):
    plus i ((X i:P)^k)=C ((k:ℂ)+1)*(X i)^(k+1):=by
  rw [plus_apply,pderiv_pow,pderiv_X_self,mul_one]
  cases k with
  | zero=>simp
  | succ k=>simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ,C_add,C_1,map_natCast] <;> ring

theorem R_K_commute:Commute R K:=by
  show R*K=K*R
  apply LinearMap.ext
  intro p
  change R (K p)=K (R p)
  have D: pderiv (0:Fin 2) (2:P)=0:=(pderiv (R:=ℂ) (0:Fin 2)).map_natCast 2
  have E: pderiv (1:Fin 2) (2:P)=0:=(pderiv (R:=ℂ) (1:Fin 2)).map_natCast 2
  simp only [Module.End.mul_apply,R_apply,K_apply,plus_apply,zero_apply,map_sub,map_add,
    pderiv_mul,pderiv_pow,pderiv_C,pderiv_X_self,
    pderiv_X_of_ne (by decide:(0:Fin 2)≠1),pderiv_X_of_ne (by decide:(1:Fin 2)≠0),
    Nat.reduceSub,pow_one,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,
    pderiv_comm (1:Fin 2) (0:Fin 2),D,E]
  ring_nf
  simp only [D,E,mul_zero,add_zero,sub_zero]

theorem creation_commute(u v:ℂ):Commute (COp u) (COp v):=by
  have H:R*K=K*R:=R_K_commute.eq
  unfold COp
  show (K+(I*u) • R)*(K+(I*v) • R)=(K+(I*v) • R)*(K+(I*u) • R)
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,smul_add,smul_smul,H]
  rw [show I*u*(I*v)=I*v*(I*u) by ring]
  abel

end AdS5CFT4.Perturbative.SL2.ABA
#print axioms AdS5CFT4.Perturbative.SL2.ABA.actual_lax_creation
#print axioms AdS5CFT4.Perturbative.SL2.ABA.R_K_commute
#print axioms AdS5CFT4.Perturbative.SL2.ABA.creation_commute
