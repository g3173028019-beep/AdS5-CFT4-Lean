import AdS5CFT4.Perturbative.QSCAsymptoticGeneralMonomial
import AdS5CFT4.Perturbative.QSCKonishiLeadingBasis
import Mathlib.Analysis.Calculus.Deriv.Star

/-! An actual conjugation symmetry of the even
inverse-rapidity source. The author's real/imaginary
P coefficient gauge has real row signs. On the real
w-axis the two physical half shifts are exchanged by
conjugation, and the full symmetric QQ residual has
the opposite row reality to the seed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open scoped ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false

def Reality (s:Vec4)(f:ℂ→Vec4):Prop:=∀w a,conj (f (conj w) a)=s a*f w a

def RowSigns(s:Vec4):Prop:=∀a,conj (s a)=s a ∧ s a*s a=1

theorem conj_two_actual:conj (2:ℂ)=2:=by apply Complex.ext <;>norm_num

theorem shifted_real_conj(s:Vec4)(B:ℂ→Vec4)(E:Vec4)(R:Reality E B)
    (S:∀a,conj (s a)=s a)(c:ℂ)(C:conj c= -c)(t:ℝ)(a:Fin 4):
    conj (shiftedField s B c (t:ℂ) a)=E a*shiftedField s B (-c) (t:ℂ) a:=by
  have Re:(1+c*(t:ℂ)).re=1:=by
    have I0:c.re=0:=by
      have H:=congrArg Complex.re C
      simp only [conj_re,neg_re] at H
      linarith
    simp [Complex.add_re,Complex.mul_re,I0]
  have A:(1+c*(t:ℂ)).arg≠Real.pi:=
    fun H=>by have L:=(Complex.arg_eq_pi_iff.mp H).1;rw [Re] at L;norm_num at L
  have B0:conj (1+c*(t:ℂ))=1+(-c)*(t:ℂ):=by simp [C]
  have W:conj (wShift c (t:ℂ))=wShift (-c) (t:ℂ):=by unfold wShift; simp only [div_eq_mul_inv,map_mul,map_inv₀,conj_ofReal,B0]
  have H:=R (wShift (-c) (t:ℂ)) a
  have V:conj (wShift (-c) (t:ℂ))=wShift c (t:ℂ):=by rw [←W,conj_conj]
  rw [V] at H
  unfold shiftedField
  have T:=Complex.conj_cpow (1+c*(t:ℂ)) (s a) A
  rw [S a,B0] at T
  rw [map_mul,←T,H]
  ring

theorem actual_residual_reality_real(s:Vec4)(p r B:ℂ→Vec4)(m:Vec4)(h:ℂ)
    (Sign:RowSigns s)(BQ:Reality (-s) B)
    (M:∀a,conj (m a)=m a)(H:conj h=h)(t:ℝ)
    (PP:∀a,conj (p (t:ℂ) a)=s a*p (t:ℂ) a)(RR:∀a,conj (r (t:ℂ) a)= -s a*r (t:ℂ) a)(a:Fin 4):
    conj (actualResidual p r m h B (t:ℂ) a)=s a*actualResidual p r m h B (t:ℂ) a:=by
  have K(a:Fin 4):conj (h-m a)=h-m a:=by rw [map_sub,H,M a]
  have A(a:Fin 4):conj (shiftedField (fun b=>h-m b) B (-I/2) (t:ℂ) a)=
      -s a*shiftedField (fun b=>h-m b) B (I/2) (t:ℂ) a:=by
    simpa only [Pi.neg_apply,neg_div,neg_neg] using shifted_real_conj _ B (-s) BQ K (-I/2) (by simp [div_eq_mul_inv,conj_two_actual]) t a
  have D(a:Fin 4):conj (shiftedField (fun b=>h-m b) B (I/2) (t:ℂ) a)=
      -s a*shiftedField (fun b=>h-m b) B (-I/2) (t:ℂ) a:=by
    simpa only [Pi.neg_apply,neg_div] using shifted_real_conj _ B (-s) BQ K (I/2) (by simp [div_eq_mul_inv,conj_two_actual]) t a
  unfold actualResidual symResidual
  simp only [map_sub,map_mul,map_add,map_sum,A,D,PP,RR]
  have half:conj ((t:ℂ)/2)=(t:ℂ)/2:=by simp [div_eq_mul_inv,conj_two_actual]
  rw [half]
  have X(b:Fin 4):
      -s b*r (t:ℂ) b*(-s b*shiftedField (fun b=>h-m b) B (I/2) (t:ℂ) b+
          -s b*shiftedField (fun b=>h-m b) B (-I/2) (t:ℂ) b)=
        r (t:ℂ) b*(shiftedField (fun b=>h-m b) B (-I/2) (t:ℂ) b+
          shiftedField (fun b=>h-m b) B (I/2) (t:ℂ) b):=by
    calc
      _=(s b*s b)*(r (t:ℂ) b*(shiftedField (fun b=>h-m b) B (-I/2) (t:ℂ) b+
          shiftedField (fun b=>h-m b) B (I/2) (t:ℂ) b)):=by ring
      _=_:=by rw [(Sign b).2,one_mul]
  simp_rw [X]
  ring

theorem kin_real_m(a:Fin 4):conj (kinM a)=kinM a:=by fin_cases a <;>norm_num [kinM,conj_two_actual]
theorem kin_real_h(d:ℝ)(i:Fin 4):conj (kinH d i)=kinH d i:=by fin_cases i <;>simp [kinH,div_eq_mul_inv,conj_two_actual]

#print axioms shifted_real_conj
#print axioms actual_residual_reality_real
end AdS5CFT4.Perturbative.QSC.MixedQ
