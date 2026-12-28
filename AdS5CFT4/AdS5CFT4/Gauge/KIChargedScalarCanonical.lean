import AdS5CFT4.Gauge.KIChargedScalarImproved
import AdS5CFT4.Gauge.KIScalarAllStatic
/-! Actual neutral-under-Cartan charged-background scalar KI
master equation and positive canonical weights. Branch chooses
one of the two actual decoupled gravitational/electric modes;
the other matter channels of IIB are not included. -/
noncomputable section
namespace AdS5CFT4.Gauge.KICharged
open Real Complex Filter Set
open scoped Topology ComplexConjugate
open KIAll.General
abbrev UP:=KIAll.UP
inductive Branch where
  | gravity
  | electric
def a(P:Parameters):Branch→ℝ
  | .gravity => P.m
  | .electric => 1
def e(P:Parameters):Branch→ℝ
  | .gravity => P.d
  | .electric => -P.t
def c(P:Parameters):Branch→ℝ
  | .gravity => P.m/4
  | .electric => 0
def pot(P:Parameters):Branch→ℝ→ℝ
  | .gravity => potentialMinus P
  | .electric => potentialPlus P
def effective(P:Parameters):Branch→ℝ→ℝ
  | .gravity => effMinus P
  | .electric => effPlus P
def shape(P:Parameters)(j:Branch):ℝ→ℝ:=H (a P j) (e P j)
def factor(P:Parameters)(j:Branch):ℝ→ℝ:=v (c P j)
def logD(P:Parameters)(j:Branch):ℝ→ℝ:=gnew (a P j) (e P j) (c P j)
def logDD(P:Parameters)(j:Branch):ℝ→ℝ:=dgnew (a P j) (e P j) (c P j)
theorem c_nn(P:Parameters)(j:Branch):0≤c P j:=by cases j <;>simp [c]; exact div_nonneg P.hm.le (by norm_num)
theorem shape_pos(P:Parameters)(hA:A P≤5/3)(j:Branch){u:ℝ}(hu:u∈exterior):0<shape P j u:=by
  cases j
  · exact minus_H_pos P u
  · exact plus_H_pos P (by linarith) hu
theorem effective_positive(P:Parameters)(hA:A P≤5/3)(j:Branch){u:ℝ}(hu:u∈exterior):
    0<effective P j u:=by
  cases j
  · exact chosen_minus_positive P hA hu
  · exact chosen_plus_positive P (by linarith) hu
theorem actual_deformed(P:Parameters)(hA:A P≤5/3)(j:Branch){u:ℝ}(hu:u∈exterior):
    pot P j u-black P u*(blackD P u*logD P j u+black P u*logDD P j u)-
      (black P u*logD P j u)^2=effective P j u:=by
  cases j
  · exact minus_improved P hu.1
  · exact plus_unchanged P hu.1 (plus_H_pos P (by linarith) hu).ne'
def lift(P:Parameters)(j:Branch)(u:ℝ):ℝ:=Real.sqrt u*factor P j u/shape P j u
def weight(P:Parameters)(j:Branch)(u:ℝ):ℝ:=u*factor P j u^2/shape P j u^2
theorem lift_pos(P:Parameters)(hA:A P≤5/3)(j:Branch){u:ℝ}(hu:u∈exterior):0<lift P j u:=
  div_pos (mul_pos (Real.sqrt_pos.mpr hu.1) (v_pos (c_nn P j) u)) (shape_pos P hA j hu)
theorem weight_pos(P:Parameters)(hA:A P≤5/3)(j:Branch){u:ℝ}(hu:u∈exterior):0<weight P j u:=
  div_pos (mul_pos hu.1 (sq_pos_of_pos (v_pos (c_nn P j) u))) (sq_pos_of_pos (shape_pos P hA j hu))
theorem lift_jet(P:Parameters)(hA:A P≤5/3)(j:Branch){u:ℝ}(hu:u∈exterior):
    HasDerivAt (lift P j) (lift P j u*logD P j u) u:=by
  have N:H (a P j) (e P j) u≠0:=(shape_pos P hA j hu).ne'
  have V:v (c P j) u≠0:=(v_pos (c_nn P j) u).ne'
  have R:Real.sqrt u≠0:=(Real.sqrt_pos.mpr hu.1).ne'
  apply (((Real.hasDerivAt_sqrt hu.1.ne').fun_mul (v_jet (c P j) u)).div
    (H_jet (a P j) (e P j) u) N).congr_deriv
  unfold lift factor shape logD gnew vv g dv
  field_simp [N,V,R,hu.1.ne']
  rw [Real.sq_sqrt hu.1.le];ring
theorem weight_jet(P:Parameters)(hA:A P≤5/3)(j:Branch){u:ℝ}(hu:u∈exterior):
    HasDerivAt (weight P j) (2*logD P j u*weight P j u) u:=by
  have N:H (a P j) (e P j) u≠0:=(shape_pos P hA j hu).ne'
  have V:v (c P j) u≠0:=(v_pos (c_nn P j) u).ne'
  apply (((hasDerivAt_id' u).fun_mul ((v_jet (c P j) u).pow 2)).div
    ((H_jet (a P j) (e P j) u).pow 2) (pow_ne_zero _ N)).congr_deriv
  simp only [Pi.pow_apply]
  unfold weight shape factor logD gnew vv g dv
  field_simp [N,V,hu.1.ne'];ring
def originalRow(P:Parameters)(j:Branch)(q:ℂ)(u:ℝ)(U DU DDU:ℂ):ℂ:=
  (black P u^2:ℝ)*DDU+(black P u*blackD P u:ℝ)*DU-(q^2+pot P j u)*U
def transformedRow(P:Parameters)(j:Branch)(q:ℂ)(u:ℝ)(U DU DDU:ℂ):ℂ:=
  (black P u^2:ℝ)*DDU+
  (black P u*blackD P u+2*black P u^2*logD P j u:ℝ)*DU-(q^2+effective P j u)*U
theorem intertwiner(P:Parameters)(hA:A P≤5/3)(j:Branch)(q:ℂ){u:ℝ}(hu:u∈exterior)(U DU DDU:ℂ):
    originalRow P j q u ((lift P j u:ℝ)*U)
      ((lift P j u:ℝ)*(DU+(logD P j u:ℝ)*U))
      ((lift P j u:ℝ)*(DDU+2*(logD P j u:ℝ)*DU+(logD P j u^2+logDD P j u:ℝ)*U))
    = (lift P j u:ℝ)*transformedRow P j q u U DU DDU:=by
  have E:((pot P j u-black P u*(blackD P u*logD P j u+black P u*logDD P j u)-
      (black P u*logD P j u)^2:ℝ):ℂ)=effective P j u:=by exact_mod_cast actual_deformed P hA j hu
  unfold originalRow transformedRow
  push_cast at *
  linear_combination -(lift P j u:ℂ)*U*E
theorem actual_jets(P:Parameters)(hA:A P≤5/3)(j:Branch){u:ℝ}(hu:u∈exterior)
    {U DU:ℝ→ℂ}{DDU:ℂ}(D:HasDerivAt U (DU u) u)(E:HasDerivAt DU DDU u):
    HasDerivAt (fun t=>(lift P j t:ℝ)*U t)
      ((lift P j u:ℝ)*(DU u+(logD P j u:ℝ)*U u)) u ∧
    HasDerivAt (fun t=>(lift P j t:ℝ)*(DU t+(logD P j t:ℝ)*U t))
      ((lift P j u:ℝ)*(DDU+2*(logD P j u:ℝ)*DU u+(logD P j u^2+logDD P j u:ℝ)*U u)) u:=by
  refine ⟨?_,?_⟩
  · apply ((lift_jet P hA j hu).ofReal_comp.fun_mul D).congr_deriv
    push_cast;ring
  · have L:=gnew_jet (c_nn P j) hu.1 (shape_pos P hA j hu).ne'
    have V:=E.add (L.ofReal_comp.fun_mul D)
    apply ((lift_jet P hA j hu).ofReal_comp.fun_mul V).congr_deriv
    simp only [Pi.add_apply]
    change _ = _
    unfold logD logDD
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
theorem actual_canonical(P:Parameters)(hA:A P≤5/3)(j:Branch){q:ℂ}{U DU:ℝ→ℂ}
    (O:Original P j q U DU):
    Solves (aw P j) (bw P j) (cw P j) q (canon P j U DU):=by
  intro u hu
  obtain ⟨D,F,R⟩:=O u hu
  have E:=intertwiner P hA j q hu (U u) (DU u) (deriv DU u)
  rw [R] at E
  have M:transformedRow P j q u (U u) (DU u) (deriv DU u)=0:=
    (mul_eq_zero.mp E.symm).resolve_left (ofReal_ne_zero.mpr (lift_pos P hA j hu).ne')
  have B:=black_pos P (by linarith) hu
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
theorem canonical_positive(P:Parameters)(hA:A P≤5/3)(j:Branch){u:ℝ}(hu:u∈exterior):
    0<aw P j u∧0<bw P j u∧0<cw P j u:=by
  have B:=black_pos P (by linarith) hu
  have W:=weight_pos P hA j hu
  have E:=effective_positive P hA j hu
  exact ⟨one_div_pos.mpr (mul_pos B W),div_pos W B,mul_pos (div_pos W B) E⟩
#print axioms actual_jets
#print axioms actual_canonical
#print axioms canonical_positive
end AdS5CFT4.Gauge.KICharged
