import AdS5CFT4.Perturbative.S4MirrorDynTrace
/-! Quotient by the actual spin-four Baxter polynomial, in cubic
coefficient coordinates. Every arithmetic certificate evaluated on
one of the measured four roots is an actual rational-function identity,
rather than a root sample or a fitted high-degree expression. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Finset
set_option backward.isDefEq.respectTransparency false
@[ext] structure R4 where
  c0 : ℂ
  c1 : ℂ
  c2 : ℂ
  c3 : ℂ
def R4.eval(a:R4)(u:ℂ):ℂ:=a.c0+a.c1*u+a.c2*u^2+a.c3*u^3
def R4.const(c:ℂ):R4:=⟨c,0,0,0⟩
def R4.mul(a b:R4):R4:=
  let c4:=a.c1*b.c3+a.c2*b.c2+a.c3*b.c1
  let c5:=a.c2*b.c3+a.c3*b.c2
  let c6:=a.c3*b.c3
  ⟨a.c0*b.c0-(27/560)*c4-(13/14)*(27/560)*c6,
    a.c0*b.c1+a.c1*b.c0-(27/560)*c5,
    a.c0*b.c2+a.c1*b.c1+a.c2*b.c0+(13/14)*c4+((13/14)^2-27/560)*c6,
    a.c0*b.c3+a.c1*b.c2+a.c2*b.c1+a.c3*b.c0+(13/14)*c5⟩
theorem R4.eval_const(c u:ℂ):(R4.const c).eval u=c:=by simp [R4.const,R4.eval]
theorem R4.eval_mul(a b:R4)(u:ℂ)(U:P u=0):(a.mul b).eval u=a.eval u*b.eval u:=by
  have E:u^4=(13/14)*u^2-27/560:=by unfold P at U;linear_combination (12/35)*U
  have F:u^5=(13/14)*u^3-(27/560)*u:=by linear_combination u*E
  have G:u^6=((13/14)^2-27/560)*u^2-(13/14)*(27/560):=by
    linear_combination (u^2+(13/14))*E
  unfold R4.eval R4.mul
  dsimp only
  linear_combination -(a.c1*b.c3+a.c2*b.c2+a.c3*b.c1)*E-
    (a.c2*b.c3+a.c3*b.c2)*F-a.c3*b.c3*G
theorem R4.trace(a:R4):
    (∑i:Fin 4,a.eval (root4 i)/Pprime (root4 i))=(12/35:ℂ)*a.c3:=by
  exact true_trace ![a.c0,a.c1,a.c2,a.c3]
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.R4.eval_mul
