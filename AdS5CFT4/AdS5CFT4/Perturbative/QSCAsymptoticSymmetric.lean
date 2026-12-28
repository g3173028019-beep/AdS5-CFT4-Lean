import AdS5CFT4.Perturbative.QSCPhysicalQTransport
import AdS5CFT4.Perturbative.QSCAnalyticParityDivision

/-! Actual symmetric version of Eq.(5): Q^-−Q^+
= P P^*(Q^-+Q^+)/2, equivalent to original update
because P^*P=0. In the inverse-rapidity coordinate w
the normalized source is odd for even reduced P,Q
series. This is an exact physical parity, and enables
the even-order asymptotic construction. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

-- Use actual vecMulVec, not an arbitrary matrix.
theorem physical_symmetric_equiv(Qm Qp:Mat4)(p r:Vec4)(N:r⬝ᵥp=0):
    Qm=U p r*Qp ↔ Qm-Qp=(1/2:ℂ) • (vecMulVec p r*(Qm+Qp)):=by
  let T:=vecMulVec p r
  have Z:T*T=0:=rank_nilpotent p r N
  constructor
  · intro E
    rw [E,U,add_mul,one_mul]
    change Qp+T*Qp-Qp=(1/2:ℂ) • (T*(Qp+T*Qp+Qp))
    rw [mul_add,mul_add,←mul_assoc,Z,zero_mul,add_zero]
    module
  · intro E
    have K:=congrArg (fun x:Mat4=>T*x) E
    change T*(Qm-Qp)=T*((1/2:ℂ) • (T*(Qm+Qp))) at K
    rw [mul_sub,Matrix.mul_smul,←mul_assoc,Z,zero_mul,smul_zero,sub_eq_zero] at K
    rw [U,add_mul,one_mul]
    change Qm=Qp+T*Qp
    change Qm-Qp=(1/2:ℂ) • (T*(Qm+Qp)) at E
    rw [mul_add,K] at E
    have J : (1/2:ℂ) • (T*Qp+T*Qp)=T*Qp := by module
    rw [J] at E
    exact (sub_eq_iff_eq_add.mp E).trans (add_comm _ _)

def symResidual(p r F G:ℂ→Vec4)(w:ℂ):Vec4:=fun a=>
  F w a-G w a-(w/2)*p w a*(∑b:Fin 4,r w b*(F w b+G w b))

theorem symResidual_odd(p r F G:ℂ→Vec4)
    (P:Function.Even p)(R:Function.Even r)
    (H:∀w,F (-w)=G w)(J:∀w,G (-w)=F w)(a:Fin 4):
    Function.Odd (fun w=>symResidual p r F G w a):=by
  intro w
  unfold symResidual
  dsimp only
  rw [P w,R w,H w,J w]
  have E:(∑b:Fin 4,r w b*(G w b+F w b))=∑b:Fin 4,r w b*(F w b+G w b):=by
    apply Finset.sum_congr rfl
    intro b _
    rw [add_comm]
  rw [E]
  ring

theorem symResidual_analytic(p r F G:ℂ→Vec4)
    (P:∀a,AnalyticAt ℂ (fun w=>p w a) 0)(R:∀a,AnalyticAt ℂ (fun w=>r w a) 0)
    (H:∀a,AnalyticAt ℂ (fun w=>F w a) 0)(J:∀a,AnalyticAt ℂ (fun w=>G w a) 0)
    (a:Fin 4):AnalyticAt ℂ (fun w=>symResidual p r F G w a) 0:=by
  unfold symResidual
  simp only [Fin.sum_univ_four]
  fun_prop

theorem symResidual_add_scaled(p r F G X Y:ℂ→Vec4)(c:ℂ→ℂ)(w:ℂ)(a:Fin 4):
    symResidual p r (fun z b=>F z b+c z*X z b) (fun z b=>G z b+c z*Y z b) w a=
      symResidual p r F G w a+c w*symResidual p r X Y w a:=by
  unfold symResidual
  dsimp only
  simp only [Fin.sum_univ_four]
  ring

#print axioms physical_symmetric_equiv
#print axioms symResidual_odd
#print axioms symResidual_analytic
#print axioms symResidual_add_scaled
end AdS5CFT4.Perturbative.QSC.MixedQ
