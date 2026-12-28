import AdS5CFT4.Gauge.TwistedMagneticAttractor
/-! Actual scalar potential and fixed magnetic flux for the selected
Σ breathing sector of the equal-charge STU attractor. This leaf
derives the honest ordinary potential jets; the metric reduction
and originally normalized kinetic/EOM binding are separate. The
5d STU action (Benini–Bobev 1302.4451v2) has log X constraint and
positive scalar norm Σ(d log X_i)^2. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.IR
open Matrix Real Finset
open scoped BigOperators
abbrev LogX:=Fin 3→ℝ
def logs(φ χ:ℝ):LogX:=![ -φ/Real.sqrt 6-χ/Real.sqrt 2,
    -φ/Real.sqrt 6+χ/Real.sqrt 2,2*φ/Real.sqrt 6 ]
theorem logs_constraint(φ χ:ℝ):
    (∑i:Fin 3,logs φ χ i)=0:=by simp [logs,Fin.sum_univ_three];ring
theorem logs_canonical(φ χ:ℝ):
    (∑i:Fin 3,(logs φ χ i)^2)=φ^2+χ^2:=by
  norm_num [logs,Fin.sum_univ_three]
  field_simp [show Real.sqrt 6≠0 by positivity,show Real.sqrt 2≠0 by positivity]
  have E:Real.sqrt 6^2=6:=Real.sq_sqrt (by norm_num)
  have F:Real.sqrt 2^2=2:=Real.sq_sqrt (by norm_num)
  ring_nf
  rw [E,F]
  ring
def V5(L:ℝ)(x:LogX):ℝ:= -4/L^2*(∑i:Fin 3,exp (-x i))
def Bsq(L W U a:ℝ):ℝ:=(L*a/(W*exp (2*U)))^2
def V3(L W U:ℝ)(x:LogX)(a:Three):ℝ:=
    exp (-4*U)*(V5 L x+2/(W*exp (2*U))+
        (∑i:Fin 3,exp (-2*x i)*Bsq L W U (a i))/2)
theorem actual_equal_potential {L:ℝ}(hl:0<L)(U:ℝ)(x:LogX):
    V3 L (areaScale L) U x twist=
      (-4*(∑i:Fin 3,exp (-4*U-x i))+6*exp (-6*U)+
         (∑i:Fin 3,exp (-8*U-2*x i))/2)/L^2:=by
  have M(i:Fin 3):Bsq L (areaScale L) U (twist i)=exp (-4*U)/L^2:=by
    unfold Bsq areaScale twist
    rw [show -4*U= -(4*U) by ring,exp_neg,show exp (4*U)=exp (2*U)^2 by rw [pow_two,←exp_add];apply congrArg exp;ring]
    field_simp [hl.ne',exp_ne_zero] <;>ring
  unfold V3 V5
  simp_rw [M]
  unfold areaScale
  have E:exp (-4*U)*(2/(L^2/3*exp (2*U)))=6*exp (-6*U)/L^2:=by
    rw [show -6*U= -4*U+ -(2*U) by ring,exp_add,exp_neg]
    field_simp [hl.ne',exp_ne_zero];ring
  have Q:(∑i:Fin 3,exp (-4*U-x i))=exp (-4*U)*(∑i:Fin 3,exp (-x i)):=by
    simp_rw [sub_eq_add_neg,exp_add,←Finset.mul_sum]
  have R:(∑i:Fin 3,exp (-8*U-2*x i))=exp (-4*U)*(∑i:Fin 3,exp (-2*x i)*exp (-4*U)):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show -8*U-2*x i= -4*U+(-2*x i+ -4*U) by ring,exp_add,exp_add]
  rw [Q,R]
  simp_rw [←mul_div_assoc,←Finset.sum_div]
  linear_combination E
def along(L u:ℝ)(x:LogX)(t:ℝ):ℝ:=V3 L (areaScale L) (t*u) (fun i=>t*x i) twist
def lineD(L u:ℝ)(x:LogX)(t:ℝ):ℝ:=
  (-4*(∑i:Fin 3,(-4*u-x i)*exp ((-4*u-x i)*t))+
    6*(-6*u)*exp (-6*u*t)+(∑i:Fin 3,(-8*u-2*x i)*exp ((-8*u-2*x i)*t))/2)/L^2
def lineDD(L u:ℝ)(x:LogX)(t:ℝ):ℝ:=
  (-4*(∑i:Fin 3,(-4*u-x i)^2*exp ((-4*u-x i)*t))+
    6*(-6*u)^2*exp (-6*u*t)+(∑i:Fin 3,(-8*u-2*x i)^2*exp ((-8*u-2*x i)*t))/2)/L^2
theorem exp_jet(s t:ℝ):HasDerivAt (fun t=>exp (s*t)) (s*exp (s*t)) t:=by
  convert (((hasDerivAt_id' t).const_mul s).exp) using 1 <;>ring
theorem actual_along_jets {L:ℝ}(hl:0<L)(u:ℝ)(x:LogX)(t:ℝ):
    HasDerivAt (along L u x) (lineD L u x t) t∧
    HasDerivAt (lineD L u x) (lineDD L u x t) t:=by
  have E:(along L u x)=(fun t=>(-4*(∑i:Fin 3,exp ((-4*u-x i)*t))+6*exp (-6*u*t)+
      (∑i:Fin 3,exp ((-8*u-2*x i)*t))/2)/L^2):=by
    funext t
    unfold along
    rw [actual_equal_potential hl]
    simp_rw [show ∀i:Fin 3,-4*(t*u)-t*x i=(-4*u-x i)*t by intro i;ring,
      show -6*(t*u)= -6*u*t by ring,
      show ∀i:Fin 3,-8*(t*u)-2*(t*x i)=(-8*u-2*x i)*t by intro i;ring]
  rw [E]
  constructor
  · apply (((((HasDerivAt.fun_sum (u:=univ) (fun i _=>exp_jet (-4*u-x i) t)).const_mul (-4)).fun_add
      ((exp_jet (-6*u) t).const_mul 6)).fun_add
      ((HasDerivAt.fun_sum (u:=univ) (fun i _=>exp_jet (-8*u-2*x i) t)).div_const 2)).div_const (L^2)).congr_deriv
    unfold lineD;ring
  · have A(i:Fin 3):HasDerivAt (fun t=> (-4*u-x i)*exp ((-4*u-x i)*t))
        ((-4*u-x i)^2*exp ((-4*u-x i)*t)) t:=by
      apply ((exp_jet (-4*u-x i) t).const_mul (-4*u-x i)).congr_deriv;ring
    have B(i:Fin 3):HasDerivAt (fun t=>(-8*u-2*x i)*exp ((-8*u-2*x i)*t))
        ((-8*u-2*x i)^2*exp ((-8*u-2*x i)*t)) t:=by
      apply ((exp_jet (-8*u-2*x i) t).const_mul (-8*u-2*x i)).congr_deriv;ring
    have C:HasDerivAt (fun t=>6*(-6*u)*exp (-6*u*t)) (6*(-6*u)^2*exp (-6*u*t)) t:=by
      apply ((exp_jet (-6*u) t).const_mul (6*(-6*u))).congr_deriv;ring
    exact ((((HasDerivAt.fun_sum (u:=univ) (fun i _=>A i)).const_mul (-4)).fun_add C).fun_add
      ((HasDerivAt.fun_sum (u:=univ) (fun i _=>B i)).div_const 2)).div_const (L^2)
theorem actual_hessian {L:ℝ}(hl:0<L)(u:ℝ)(x:LogX)(hx:∑i:Fin 3,x i=0):
    along L u x 0= -9/(2*L^2)∧
    HasDerivAt (along L u x) 0 0∧
    HasDerivAt (lineD L u x) ((120*u^2-2*(∑i:Fin 3,(x i)^2))/L^2) 0:=by
  have E:=actual_along_jets hl u x 0
  have H:x 0+x 1+x 2=0:=by simpa [Fin.sum_univ_three] using hx
  have D:lineD L u x 0=0:=by
    unfold lineD
    norm_num [Fin.sum_univ_three,hl.ne']
    linear_combination 3*H
  have EJ:HasDerivAt (along L u x) 0 0:=by
    have F:=E.1
    rw [D] at F
    exact F
  refine ⟨?_,EJ,?_⟩
  · unfold along
    rw [actual_equal_potential hl]
    simp [Fin.sum_univ_three] <;>ring
  · apply E.2.congr_deriv
    unfold lineDD
    norm_num [Fin.sum_univ_three]
    field_simp [hl.ne']
    ring_nf
    rw [show x 2= -x 0-x 1 by linarith]
    ring
#print axioms actual_equal_potential
#print axioms actual_along_jets
#print axioms actual_hessian
end AdS5CFT4.Gauge.TwistedMagnetic.IR
