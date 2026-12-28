import AdS5CFT4.Gauge.BulkSoundEFGauge
/-! Actual real-r derivatives of the EF background rows used in
the connection variation. No horizon-lapse inverse is required. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.EF
open Complex
theorem actual_F_jet {r:ℝ}(rn:r≠0):
    HasDerivAt (fun t:ℝ=>F t) (Fd r) r:=by
  let U:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=(hasDerivAt_id' r).ofReal_comp
  have N:(r:ℂ)≠0:=ofReal_ne_zero.mpr rn
  unfold F Fd
  apply ((U.pow 2).fun_sub ((hasDerivAt_const r (1:ℂ)).fun_div (U.pow 2) (pow_ne_zero _ N))).congr_deriv
  field_simp [N]
  ring

theorem actual_Fd_jet {r:ℝ}(rn:r≠0):
    HasDerivAt (fun t:ℝ=>Fd t) (Fdd r) r:=by
  let U:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=(hasDerivAt_id' r).ofReal_comp
  have N:(r:ℂ)≠0:=ofReal_ne_zero.mpr rn
  unfold Fd Fdd
  apply ((U.const_mul 2).fun_add ((hasDerivAt_const r (2:ℂ)).fun_div (U.pow 3) (pow_ne_zero _ N))).congr_deriv
  field_simp [N]
  ring

theorem actual_metricD {r:ℝ}(rn:r≠0)(i j:Ix):
    HasDerivAt (fun t:ℝ=>metric t i j) (metricD r i j) r:=by
  have U:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=(hasDerivAt_id' r).ofReal_comp
  have S:HasDerivAt (fun t:ℝ=>(t:ℂ)^2) (2*(r:ℂ)) r:=by simpa using U.pow 2
  fin_cases i <;>fin_cases j <;>norm_num [metric,metricD] <;>
    first | exact (actual_F_jet rn).neg | exact S | exact hasDerivAt_const _ _

theorem actual_raise_jet {r:ℝ}(rn:r≠0)(i:Ix)(V:Ix→ℂ):
    HasDerivAt (fun t:ℝ=>raiseI t i V) (raiseDerivative r 1 i V) r:=by
  have U:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=(hasDerivAt_id' r).ofReal_comp
  have N:(r:ℂ)≠0:=ofReal_ne_zero.mpr rn
  have D(j:Ix):HasDerivAt (fun t:ℝ=>V j/(t:ℂ)^2) (-2*V j/(r:ℂ)^3) r:=by
    apply ((hasDerivAt_const r (V j)).fun_div (U.pow 2) (pow_ne_zero _ N)).congr_deriv
    field_simp [N]
    ring
  fin_cases i <;>norm_num [raiseI,raiseDerivative] <;>
    first | exact hasDerivAt_const _ _ | exact ((actual_F_jet rn).mul_const (V 1)).const_add (V 0) | apply D

theorem actual_Gamma_jet {r:ℝ}(rn:r≠0)(k i j:Ix):
    HasDerivAt (fun t:ℝ=>Γ t k i j) (Γd r k i j) r:=by
  let U:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=(hasDerivAt_id' r).ofReal_comp
  have N:(r:ℂ)≠0:=ofReal_ne_zero.mpr rn
  have V:=actual_F_jet rn
  have D:=actual_Fd_jet rn
  have A:HasDerivAt (fun t:ℝ=>F t*Fd t/2) ((Fd r*Fd r+F r*Fdd r)/2) r:=(V.fun_mul D).div_const 2
  have B:HasDerivAt (fun t:ℝ=> -F t*(t:ℂ)) (-Fd r*(r:ℂ)-F r) r:=by
    apply (V.neg.fun_mul U).congr_deriv
    ring
  have C:HasDerivAt (fun t:ℝ=>1/(t:ℂ)) (-1/(r:ℂ)^2) r:=by
    apply ((hasDerivAt_const r (1:ℂ)).fun_div U N).congr_deriv
    field_simp [N]
  fin_cases k <;>fin_cases i <;>fin_cases j <;>norm_num [Γ,Γd] <;>
    first | exact D.div_const 2 | exact D.neg.div_const 2 | exact A | exact B | exact C |
      exact U.neg | exact hasDerivAt_const _ _

#print axioms actual_metricD
#print axioms actual_raise_jet
#print axioms actual_Gamma_jet
end AdS5CFT4.Gauge.BulkSound.EF
