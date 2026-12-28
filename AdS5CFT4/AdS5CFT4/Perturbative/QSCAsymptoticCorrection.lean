import AdS5CFT4.Perturbative.QSCAsymptoticShiftChart
import AdS5CFT4.Perturbative.QSCAsymptoticLinearSolve

/-! The actual normalized symmetric residual at w=1/u.
Adding a finite even monomial w^n v changes it by
w^n times an actual analytic odd residual. Its first
derivative is −i ((h−n)I−M)v; this is the actual
inhomogeneous QSC coefficient operator. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

def actualResidual(p r:ℂ→Vec4)(m:Vec4)(h:ℂ)(B:ℂ→Vec4):ℂ→Vec4:=
  symResidual p r (shiftedField (fun a=>h-m a) B (-I/2)) (shiftedField (fun a=>h-m a) B (I/2))
def correctionResidual(p r:ℂ→Vec4)(m:Vec4)(h:ℂ)(v:Vec4)(n:ℕ):ℂ→Vec4:=
  symResidual p r (shiftCorrection (fun a=>h-m a) v n (-I/2)) (shiftCorrection (fun a=>h-m a) v n (I/2))

theorem actualResidual_add(p r:ℂ→Vec4)(m:Vec4)(h:ℂ)(B:ℂ→Vec4)(v:Vec4)(n:ℕ)(w:ℂ)(a:Fin 4):
    actualResidual p r m h (fun z a=>B z a+z^n*v a) w a=
      actualResidual p r m h B w a+w^n*correctionResidual p r m h v n w a:=by
  unfold actualResidual correctionResidual
  have E(c:ℂ):shiftedField (fun a=>h-m a) (fun z a=>B z a+z^n*v a) c=
      (fun z a=>shiftedField (fun a=>h-m a) B c z a+z^n*shiftCorrection (fun a=>h-m a) v n c z a):=by
    funext z
    exact shiftedField_add_monomial _ _ _ _ _ _
  rw [E,E]
  exact symResidual_add_scaled _ _ _ _ _ _ _ _ _

theorem correction_odd(p r:ℂ→Vec4)(m:Vec4)(h:ℂ)(v:Vec4)(n:ℕ)
    (P:Function.Even p)(R:Function.Even r)(a:Fin 4):
    Function.Odd (fun w=>correctionResidual p r m h v n w a):=by
  unfold correctionResidual
  apply symResidual_odd _ _ _ _ P R
  · intro w
    rw [shiftCorrection_reflect,neg_div,neg_neg]
  · intro w
    rw [shiftCorrection_reflect,neg_div]

theorem correction_analytic(p r:ℂ→Vec4)(m:Vec4)(h:ℂ)(v:Vec4)(n:ℕ)
    (P:∀a,AnalyticAt ℂ (fun w=>p w a) 0)(R:∀a,AnalyticAt ℂ (fun w=>r w a) 0)(a:Fin 4):
    AnalyticAt ℂ (fun w=>correctionResidual p r m h v n w a) 0:=by
  unfold correctionResidual
  exact symResidual_analytic _ _ _ _ P R (shiftCorrection_analytic _ _ _ _) (shiftCorrection_analytic _ _ _ _) a

theorem correction_jet(p r:ℂ→Vec4)(m:Vec4)(h:ℂ)(v:Vec4)(n:ℕ)
    (P:∀a,AnalyticAt ℂ (fun w=>p w a) 0)(R:∀a,AnalyticAt ℂ (fun w=>r w a) 0)(a:Fin 4):
    HasDerivAt (fun w=>correctionResidual p r m h v n w a)
      (-I*((coeffOperator m (p 0) (r 0) (h-(n:ℂ))*ᵥv) a)) 0:=by
  let X:=shiftCorrection (fun a=>h-m a) v n (-I/2)
  let Y:=shiftCorrection (fun a=>h-m a) v n (I/2)
  have A:∀b,AnalyticAt ℂ (fun w=>X w b) 0:=shiftCorrection_analytic _ _ _ _
  have B:∀b,AnalyticAt ℂ (fun w=>Y w b) 0:=shiftCorrection_analytic _ _ _ _
  let T:=fun w:ℂ=>p w a*(∑b:Fin 4,r w b*(X w b+Y w b))
  have Tdiff:AnalyticAt ℂ T 0:=by
    unfold T
    simp only [Fin.sum_univ_four]
    fun_prop
  have J:HasDerivAt (fun w:ℂ=>w/2*T w) (T 0/2) 0:=by
    have L:HasDerivAt (fun w:ℂ=>w/2) (1/2) 0:=(hasDerivAt_id' (x:=(0:ℂ))).div_const 2
    have W:=L.mul Tdiff.differentiableAt.hasDerivAt
    convert W using 1
    simp
    ring
  have D:HasDerivAt (fun w=>X w a-Y w a-w/2*T w)
      ((h-m a-(n:ℂ))*(-I/2)*v a-(h-m a-(n:ℂ))*(I/2)*v a-T 0/2) 0:=
    ((shiftCorrection_jet _ _ _ _ a).sub (shiftCorrection_jet _ _ _ _ a)).sub J
  have K:(fun w=>correctionResidual p r m h v n w a)=(fun w=>X w a-Y w a-w/2*T w):=by
    funext w
    unfold correctionResidual symResidual X Y T
    ring
  rw [K]
  apply D.congr_deriv
  rw [coeffOperator_apply]
  have Z:X 0=v:=shiftCorrection_zero _ _ _ _
  have Z':Y 0=v:=shiftCorrection_zero _ _ _ _
  unfold T
  rw [Z,Z']
  simp only [Fin.sum_univ_four]
  ring_nf
  simp [I_sq] <;>ring

#print axioms actualResidual_add
#print axioms correction_odd
#print axioms correction_jet
end AdS5CFT4.Perturbative.QSC.MixedQ
