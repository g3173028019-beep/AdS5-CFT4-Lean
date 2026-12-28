import AdS5CFT4.Gauge.STULongUVHatMatter
/-! The exact compactified weighted state and all physical
constraint/acceleration readouts. Integer powers are literal
coordinate scalings, not independent boundary variables. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
def uvHatWeight(i:Fin 15):ℤ:=
  if i=1 then -6 else if i=3∨i=5∨i=7 then 2 else if i=4∨i=6∨i=8 then 3 else
  if i=10∨i=12∨i=14 then 1 else 0
def uvHatToStatic(t:ℂ)(a:State15):State15:=uvToStatic t (uvWeight t a)
theorem uv_hat_read(t:ℂ)(tn:t≠0)(a:State15)(i:Fin 15):
    uvHatToStatic t a i=t^(uvHatWeight i)*a i:=by
  fin_cases i <;>norm_num [uvHatToStatic,uvToStatic,uvWeight,uvHatWeight,zpow_neg] <;>ring
def uvHatFromStatic(t:ℂ)(a:State15):State15:=fun i=>t^(-uvHatWeight i)*a i
theorem uv_hat_left_inverse(t:ℂ)(tn:t≠0)(a:State15):
    uvHatFromStatic t (uvHatToStatic t a)=a:=by
  funext i
  rw [uvHatFromStatic,uv_hat_read t tn,←mul_assoc,←zpow_add₀ tn,neg_add_cancel,zpow_zero,one_mul]
theorem uv_hat_right_inverse(t:ℂ)(tn:t≠0)(a:State15):
    uvHatToStatic t (uvHatFromStatic t a)=a:=by
  funext i
  rw [uv_hat_read t tn,uvHatFromStatic,←mul_assoc,←zpow_add₀ tn,add_neg_cancel,zpow_zero,one_mul]
theorem uv_hat_metric_actual(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(t s k A G:ℂ)(tn:t≠0)
    (nd:conDet M B s (Complex.I*k)≠0)(a:State15)
    (ha:(uvFromStatic M B P L Lq t).α=6+t^2*A)(hg:(uvFromStatic M B P L Lq t).γ=6+t^2*G):
    let J:=uvFromStatic M B P L Lq t
    uvScaleD t (metricAtState M B P s k (uvHatToStatic t a))=
      uvHatLift t (a 1) (uvHatMetric J A G t s k a):=by
  dsimp only
  rw [uvHatToStatic,←true_uv_metric _ _ _ _ _ _ _ _ tn nd]
  exact actual_uv_hat_metric _ A G t s k a ha hg
    (mul_ne_zero (pow_ne_zero _ tn) (ofReal_ne_zero.mpr M.Apos.ne'))
    (mul_ne_zero (pow_ne_zero _ tn) (ofReal_ne_zero.mpr M.Cpos.ne'))
    (by rw [uv_det_actual _ _ _ _ _ _ _ _ tn];exact div_ne_zero nd (pow_ne_zero _ tn))
theorem uv_hat_acc_actual(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(t s k A G:ℂ)(tn:t≠0)
    (nd:conDet M B s (Complex.I*k)≠0)(a:State15)
    (ha:(uvFromStatic M B P L Lq t).α=6+t^2*A)(hg:(uvFromStatic M B P L Lq t).γ=6+t^2*G):
    let J:=uvFromStatic M B P L Lq t
    let F:=stateFields s k (uvHatToStatic t a)
    let d:=metricAtState M B P s k (uvHatToStatic t a)
    let E:=stateFields s k a
    let e:=uvHatMetric J A G t s k a
    bAccelPoint M P F d L=t^4*uvHatBAccel J t E e∧
    (∀i:N,xAccelPoint M P F d L i=t^4*uvHatXAccel J t E e i)∧
    ∀i:N,axAccelPoint M P F (Lq i) i=t^2*uvHatQAccel J t E i:=by
  dsimp only
  have H:=uv_hat_metric_actual M B P L Lq t s k A G tn nd a ha hg
  refine ⟨?_,?_,?_⟩
  · have S:=true_uv_bacc M B P L Lq t s k tn (uvWeight t a) (metricAtState M B P s k (uvHatToStatic t a))
    change uvBAccel (uvFromStatic M B P L Lq t) t (stateFields s k (uvWeight t a))
      (uvScaleD t (metricAtState M B P s k (uvHatToStatic t a)))=bAccelPoint M P (stateFields s k (uvHatToStatic t a)) _ L/t^2 at S
    rw [H,actual_uv_hat_bacc] at S
    have SS:=(div_eq_iff (pow_ne_zero 2 tn)).mp S.symm
    calc
      _ = _ :=SS
      _ = _ :=by ring
  · intro i
    have S:=true_uv_xacc M B P L Lq t s k tn (uvWeight t a) (metricAtState M B P s k (uvHatToStatic t a)) i
    change uvXAccel (uvFromStatic M B P L Lq t) t (stateFields s k (uvWeight t a))
      (uvScaleD t (metricAtState M B P s k (uvHatToStatic t a))) i=xAccelPoint M P (stateFields s k (uvHatToStatic t a)) _ L i/t^2 at S
    rw [H,actual_uv_hat_xacc] at S
    have SS:=(div_eq_iff (pow_ne_zero 2 tn)).mp S.symm
    calc
      _ = _ :=SS
      _ = _ :=by ring
  · intro i
    have S:=true_uv_qacc M B P L Lq t s k tn (uvWeight t a) i
    change uvQAccel (uvFromStatic M B P L Lq t) t (stateFields s k (uvWeight t a)) i=
      axAccelPoint M P (stateFields s k (uvHatToStatic t a)) (Lq i) i/t^2 at S
    rw [actual_uv_hat_qacc] at S
    exact ((div_eq_iff (pow_ne_zero 2 tn)).mp S.symm).trans (by ring)
#print axioms uv_hat_right_inverse
#print axioms uv_hat_acc_actual
end AdS5CFT4.Gauge.STULongDual
