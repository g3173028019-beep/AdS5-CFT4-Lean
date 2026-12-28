import AdS5CFT4.Perturbative.QSCPolynomialParameterLimit
import AdS5CFT4.Perturbative.QSCParameterSeedStep

/-! The genuine even QQ residual is polynomial in a
complex parameter whenever the actual reduced source
and current finite seed are polynomial in it.
The exponents are fixed physical charges. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix

theorem paramPoly_shifted (B:ℂ→ℂ→Vec4)(s:Vec4)(c:ℂ)
    (P:∀a,ParamPolynomial (fun u w=>B u w a))(a:Fin 4):
    ParamPolynomial (fun u w=>shiftedField s (B u) c w a):=by
  unfold shiftedField
  exact paramPoly_mul (paramPoly_const (fun w=>(1+c*w)^(s a)))
    (paramPoly_comp_right (P a) (wShift c))

theorem paramPoly_actualResidual(p r B:ℂ→ℂ→Vec4)(m:Vec4)(h:ℂ)
    (P:∀a,ParamPolynomial (fun u w=>p u w a))
    (R:∀a,ParamPolynomial (fun u w=>r u w a))
    (S:∀a,ParamPolynomial (fun u w=>B u w a))(a:Fin 4):
    ParamPolynomial (fun u w=>actualResidual (p u) (r u) m h (B u) w a):=by
  let F:ℂ→ℂ→Vec4:=fun u w=>shiftedField (fun a=>h-m a) (B u) (-I/2) w
  let G:ℂ→ℂ→Vec4:=fun u w=>shiftedField (fun a=>h-m a) (B u) (I/2) w
  have HF(b:Fin 4):ParamPolynomial (fun u w=>F u w b):=paramPoly_shifted B _ _ S b
  have HG(b:Fin 4):ParamPolynomial (fun u w=>G u w b):=paramPoly_shifted B _ _ S b
  have M:ParamPolynomial (fun u w=>∑b:Fin 4,r u w b*(F u w b+G u w b)):=by
    apply paramPoly_sum
    intro b _
    exact paramPoly_mul (R b) (paramPoly_add (HF b) (HG b))
  change ParamPolynomial (fun u w=>F u w a-G u w a-(w/2)*p u w a*(∑b:Fin 4,r u w b*(F u w b+G u w b)))
  exact paramPoly_sub (paramPoly_sub (HF a) (HG a))
    (paramPoly_mul (paramPoly_mul (paramPoly_const (fun w=>w/2)) (P a)) M)

#print axioms paramPoly_actualResidual
end AdS5CFT4.Perturbative.QSC.MixedQ
