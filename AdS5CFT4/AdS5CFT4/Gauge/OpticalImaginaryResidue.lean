import AdS5CFT4.Gauge.OpticalBoundedEndpoint
import AdS5CFT4.Gauge.FuchsNilpotentModes
noncomputable section
namespace AdS5CFT4.Gauge.OpticalEndpoint
open Real Complex Set Filter AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][NormedSpace ℝ E][IsScalarTower ℝ ℂ E]

def phaseMap(P:End E)(c:ℂ)(t:ℝ)(v:E):E:=v+(Complex.exp (c*(Real.log t:ℂ))-1) • P v

theorem phase_map_inverse(P:End E)(Idem:∀v:E,P (P v)=P v)(c:ℂ)(t:ℝ)(v:E):phaseMap P c t (phaseMap P (-c) t v)=v:=by
  let a:=Complex.exp (c*(Real.log t:ℂ))
  let b:=Complex.exp ((-c)*(Real.log t:ℂ))
  have AB:a*b=1:=by unfold a b;rw [←Complex.exp_add,show c*(Real.log t:ℂ)+ -c*(Real.log t:ℂ)=0 by ring,Complex.exp_zero]
  change (v+(b-1) • P v)+(a-1) • P (v+(b-1) • P v)=v
  rw [map_add,map_smul,Idem]
  calc
    _=v+(a*b-1) • P v:=by module
    _=v:=by rw [AB,sub_self,zero_smul,add_zero]

theorem phase_map_norm(P:End E){c:ℂ}(hc:c.re=0)(t:ℝ)(v:E):‖phaseMap P c t v‖≤(1+2*‖P‖)*‖v‖:=by
  have A:‖Complex.exp (c*(Real.log t:ℂ))-1‖≤2:=by
    calc
      _≤‖Complex.exp (c*(Real.log t:ℂ))‖+‖(1:ℂ)‖:=norm_sub_le _ _
      _=2:=by rw [Complex.norm_exp];norm_num [Complex.mul_re,hc]
  unfold phaseMap
  calc
    _≤‖v‖+‖Complex.exp (c*(Real.log t:ℂ))-1‖*‖P v‖:=by simpa only [norm_smul] using norm_add_le v ((Complex.exp (c*(Real.log t:ℂ))-1) • P v)
    _≤‖v‖+2*(‖P‖*‖v‖):=add_le_add_right (mul_le_mul A (P.le_opNorm v) (norm_nonneg _) (by norm_num)) _
    _=_:=by ring

theorem phase_cancel_jet(P:End E)(Idem:∀v:E,P (P v)=P v)(c:ℂ){v:ℝ→E}{B:ℝ→End E}{t:ℝ}(tp:0<t)
    (J:HasDerivAt v ((c/(t:ℂ)) • P (v t)+B t (v t)) t):
    HasDerivAt (fun x=>phaseMap P (-c) x (v x)) (phaseMap P (-c) t (B t (v t))) t:=by
  let f(x:ℝ):ℂ:=Complex.exp ((-c)*(Real.log x:ℂ))
  let d:E:=(c/(t:ℂ)) • P (v t)+B t (v t)
  have F:HasDerivAt f (-(c/(t:ℂ))*f t) t:=by
    have H:=((Real.hasDerivAt_log tp.ne').ofReal_comp.const_mul (-c)).cexp
    simpa [f,div_eq_mul_inv,Complex.ofReal_inv,mul_assoc,mul_left_comm,mul_comm] using H
  have V:HasDerivAt v d t:=J
  have T:HasDerivAt (fun x=>P (v x)) (P d) t:=(P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t V
  have W:=V.add ((F.sub_const 1).smul T)
  apply W.congr_deriv
  simp only [d,map_add,map_smul,Idem]
  change _ = B t (v t)+(f t-1) • P (B t (v t))
  module
#print axioms phase_map_inverse
#print axioms phase_map_norm
#print axioms phase_cancel_jet
end AdS5CFT4.Gauge.OpticalEndpoint
