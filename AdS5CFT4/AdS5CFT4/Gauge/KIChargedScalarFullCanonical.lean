import AdS5CFT4.Gauge.KIChargedScalarFullShape
/-! The identical original charged master operator, now recast
using the new everywhere-positive S-shape. The general
positive work theorem already proved in KIAll is reused. -/
noncomputable section
namespace AdS5CFT4.Gauge.KICharged.Full
open KICharged Real Complex Filter Set
open scoped Topology ComplexConjugate
open KIAll.General
def transformedRow(P:Parameters)(j:Branch)(q:ℂ)(u:ℝ)(U DU DDU:ℂ):ℂ:=
  (black P u^2:ℝ)*DDU+
  (black P u*blackD P u+2*black P u^2*logD P j u:ℝ)*DU-(q^2+effective P j u)*U
theorem intertwiner(P:Parameters)(hA:A P<2)(j:Branch)(q:ℂ){u:ℝ}(hu:u∈exterior)(U DU DDU:ℂ):
    originalRow P j q u ((lift P j u:ℝ)*U)
      ((lift P j u:ℝ)*(DU+(logD P j u:ℝ)*U))
      ((lift P j u:ℝ)*(DDU+2*(logD P j u:ℝ)*DU+(logD P j u^2+logDD P j u:ℝ)*U))
    = (lift P j u:ℝ)*transformedRow P j q u U DU DDU:=by
  have E:((pot P j u-black P u*(blackD P u*logD P j u+black P u*logDD P j u)-
      (black P u*logD P j u)^2:ℝ):ℂ)=effective P j u:=by exact_mod_cast actual_deformed P hA j hu
  unfold originalRow transformedRow
  push_cast at *
  linear_combination -(lift P j u:ℂ)*U*E
theorem actual_jets(P:Parameters)(hA:A P<2)(j:Branch){u:ℝ}(hu:u∈exterior)
    {U DU:ℝ→ℂ}{DDU:ℂ}(D:HasDerivAt U (DU u) u)(E:HasDerivAt DU DDU u):
    HasDerivAt (fun t=>(lift P j t:ℝ)*U t)
      ((lift P j u:ℝ)*(DU u+(logD P j u:ℝ)*U u)) u ∧
    HasDerivAt (fun t=>(lift P j t:ℝ)*(DU t+(logD P j t:ℝ)*U t))
      ((lift P j u:ℝ)*(DDU+2*(logD P j u:ℝ)*DU u+(logD P j u^2+logDD P j u:ℝ)*U u)) u:=by
  refine ⟨?_,?_⟩
  · apply ((lift_jet P hA j hu).ofReal_comp.fun_mul D).congr_deriv
    push_cast;ring
  · have L:=log_jet P hA j hu
    have V:=E.add (L.ofReal_comp.fun_mul D)
    apply ((lift_jet P hA j hu).ofReal_comp.fun_mul V).congr_deriv
    simp only [Pi.add_apply]
    change _ = _
    push_cast;ring
def Original(P:Parameters)(j:Branch)(q:ℂ)(U DU:ℝ→ℂ):Prop:=
  ∀u∈exterior, HasDerivAt U (DU u) u∧DifferentiableAt ℝ DU u∧
    originalRow P j q u ((lift P j u:ℝ)*U u)
      ((lift P j u:ℝ)*(DU u+(logD P j u:ℝ)*U u))
      ((lift P j u:ℝ)*(deriv DU u+2*(logD P j u:ℝ)*DU u+(logD P j u^2+logDD P j u:ℝ)*U u))=0
def aw(P:Parameters)(j:Branch)(u:ℝ):ℝ:=1/(black P u*weight P j u)
def bw(P:Parameters)(j:Branch)(u:ℝ):ℝ:=weight P j u/black P u
def cw(P:Parameters)(j:Branch)(u:ℝ):ℝ:=bw P j u*effective P j u
def canon(P:Parameters)(j:Branch)(U DU:ℝ→ℂ)(u:ℝ):UP:=
  (U u,(black P u*weight P j u:ℝ)*DU u)
theorem actual_canonical(P:Parameters)(hA:A P<2)(j:Branch){q:ℂ}{U DU:ℝ→ℂ}
    (O:Original P j q U DU):
    Solves (aw P j) (bw P j) (cw P j) q (canon P j U DU):=by
  intro u hu
  obtain ⟨D,F,R⟩:=O u hu
  have E:=intertwiner P hA j q hu (U u) (DU u) (deriv DU u)
  rw [R] at E
  have M:transformedRow P j q u (U u) (DU u) (deriv DU u)=0:=
    (mul_eq_zero.mp E.symm).resolve_left (ofReal_ne_zero.mpr (lift_pos P hA j hu).ne')
  have B:=black_pos P hA hu
  have W:=weight_pos P hA j hu
  have Uj:HasDerivAt U ((aw P j u:ℝ)*(canon P j U DU u).2) u:=by
    apply D.congr_deriv
    unfold aw canon
    push_cast;field_simp [ofReal_ne_zero.mpr B.ne',ofReal_ne_zero.mpr W.ne']
  have Jj:HasDerivAt (fun t=>(black P t*weight P j t:ℝ)*DU t)
      (((bw P j u:ℝ)*q^2+(cw P j u:ℝ))*U u) u:=by
    apply (((black_jet P u).fun_mul (weight_jet P hA j hu)).ofReal_comp.fun_mul F.hasDerivAt).congr_deriv
    simp only [cw,bw,transformedRow] at *
    push_cast at *
    field_simp [ofReal_ne_zero.mpr B.ne']
    linear_combination M
  exact Uj.prodMk Jj
theorem canonical_positive(P:Parameters)(hA:A P<2)(j:Branch){u:ℝ}(hu:u∈exterior):
    0<aw P j u∧0<bw P j u∧0<cw P j u:=by
  have B:=black_pos P hA hu
  have W:=weight_pos P hA j hu
  have E:=effective_positive P hA j hu
  exact ⟨one_div_pos.mpr (mul_pos B W),div_pos W B,mul_pos (div_pos W B) E⟩
#print axioms actual_jets
#print axioms actual_canonical
#print axioms canonical_positive
end AdS5CFT4.Gauge.KICharged.Full
