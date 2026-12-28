import AdS5CFT4.Moduli.D3ThermalProbeFree
/-! Homogeneous radial motion of one parallel D3 probe. In the regular EF
coordinates, the tangent with respect to exterior static time is
(1+u/f)∂v+u∂r. All four induced metric entries and the pullback electric
four-form are computed from the actual exterior. The change from ingoing
to static-time WZ gauge is a genuine total time derivative. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalProbe
open Real Matrix Black.Ix
open scoped BigOperators

def movingTangent(f u:ℝ)(a:W)(i:Black.Ix):ℝ:=match a,i with
  | Sum.inl _,v=>1+u/f
  | Sum.inl _,r=>u
  | Sum.inr a,x i=>if a=i then 1 else 0
  | _,_=>0

def movingGram(L H R u:ℝ):Matrix W W ℝ:=fun a b=>
  Black.sum5 (fun i=>Black.sum5 (fun j=>movingTangent (Black.lapse L H R) u a i*
    Black.metric L R (Black.lapse L H R) i j*movingTangent (Black.lapse L H R) u b j))

theorem exterior_lapse_pos {L H R:ℝ}(lp:0<L)(hp:0<H)(hr:H<R):0<Black.lapse L H R:=by
  rw [factor_eq lp (hp.trans hr)]
  exact mul_pos (by positivity [hp.trans hr]) (factor_pos hp hr)

theorem moving_gram_blocks {L H R:ℝ}(lp:0<L)(hp:0<H)(hr:H<R)(u:ℝ):
    movingGram L H R u=Matrix.fromBlocks
      ((-Black.lapse L H R+u^2/Black.lapse L H R)•(1:Matrix (Fin 1) (Fin 1) ℝ))
      0 0 ((R^2/L^2)•(1:Matrix (Fin 3) (Fin 3) ℝ)):=by
  have f:=exterior_lapse_pos lp hp hr
  ext a b
  rcases a with a|a<;>rcases b with b|b
  · fin_cases a;fin_cases b
    simp [movingGram,movingTangent,Black.sum5,Black.metric]
    field_simp [f.ne'];ring
  · fin_cases a;simp [movingGram,movingTangent,Black.sum5,Black.metric]
  · fin_cases b;simp [movingGram,movingTangent,Black.sum5,Black.metric]
  · simp [movingGram,movingTangent,Black.sum5,Black.metric,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
    split_ifs <;>simp_all [Matrix.one_apply]

def restFactor(T L H R:ℝ):ℝ:=T*R^4/L^4*w H R
def potentialOffset(T L H R:ℝ):ℝ:=T*C4 L H R
def speedFactor(L H R u:ℝ):ℝ:=sqrt (1-(u/Black.lapse L H R)^2)

theorem moving_density {L H R u:ℝ}(lp:0<L)(hp:0<H)(hr:H<R)(ht:|u|<Black.lapse L H R):
    sqrt (-(movingGram L H R u).det)=R^4/L^4*w H R*speedFactor L H R u:=by
  have rp:=hp.trans hr
  have fp:=exterior_lapse_pos lp hp hr
  have e:(u/Black.lapse L H R)^2<1:=by
    have k:=abs_lt.mp ht
    have q:|u/Black.lapse L H R|<1:=by rw [abs_div,abs_of_pos fp];exact (div_lt_one fp).mpr ht
    nlinarith [abs_nonneg (u/Black.lapse L H R),sq_abs (u/Black.lapse L H R)]
  have b:0≤blackFactor H R:=factor_nonneg hp hr.le
  have g:0≤1-(u/Black.lapse L H R)^2:=sub_nonneg.mpr e.le
  have deteq:-(movingGram L H R u).det=(R^4/L^4)^2*blackFactor H R*(1-(u/Black.lapse L H R)^2):=by
    rw [moving_gram_blocks lp hp hr,Matrix.det_fromBlocks_zero₂₁,Matrix.det_smul,
      Matrix.det_smul,Matrix.det_one,Matrix.det_one,Fintype.card_fin,Fintype.card_fin]
    have h:(-Black.lapse L H R+u^2/Black.lapse L H R)=
        -Black.lapse L H R*(1-(u/Black.lapse L H R)^2):=by field_simp [fp.ne'] <;>ring
    rw [h]
    calc _=Black.lapse L H R*(R^2/L^2)^3*(1-(u/Black.lapse L H R)^2):=by ring
      _=_:=by
        rw [show Black.lapse L H R*(R^2/L^2)^3=(R^4/L^4)^2*blackFactor H R by rw [factor_eq lp rp];ring]
  rw [deteq,sqrt_mul (mul_nonneg (sq_nonneg _) b),sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  rfl

/-- The actual radial-gauge total derivative from pulling back C4 along
v'(t)=1+r'(t)/f. -/
theorem true_WZ_gauge {L H R u:ℝ}(lp:0<L)(hp:0<H)(hr:H<R)(T:ℝ):
    T*C4 L H R*(1+u/Black.lapse L H R)=potentialOffset T L H R+T*R^2/L^2*u:=by
  have fp:=exterior_lapse_pos lp hp hr
  have rp:=hp.trans hr
  have q:C4 L H R/Black.lapse L H R=R^2/L^2:=by
    apply (div_eq_iff fp.ne').mpr
    unfold C4 Black.lapse
    field_simp [lp.ne',rp.ne'] <;>ring
  unfold potentialOffset
  calc _=T*C4 L H R+T*(C4 L H R/Black.lapse L H R)*u:=by ring
    _=_:=by rw [q];ring

theorem WZ_exact_derivative {L H R u t:ℝ}(lp:0<L)(T:ℝ)(x:ℝ→ℝ)
    (d:HasDerivAt x u t)(h:x t=R):
    HasDerivAt (fun t=>T*(x t)^3/(3*L^2)) (T*R^2/L^2*u) t:=by
  apply (((d.pow 3).const_mul T).div_const (3*L^2)).congr_deriv
  rw [h]
  ring

def originalMotion(T L H R u:ℝ):ℝ:= -T*sqrt (-(movingGram L H R u).det)+
  T*C4 L H R*(1+u/Black.lapse L H R)
def staticGaugeMotion(T L H R u:ℝ):ℝ:= -restFactor T L H R*speedFactor L H R u+potentialOffset T L H R

theorem physical_motion_action {L H R u:ℝ}(lp:0<L)(hp:0<H)(hr:H<R)(ht:|u|<Black.lapse L H R)(T:ℝ):
    originalMotion T L H R u=staticGaugeMotion T L H R u+T*R^2/L^2*u:=by
  rw [originalMotion,moving_density lp hp hr ht,true_WZ_gauge lp hp hr]
  unfold staticGaugeMotion restFactor
  ring

theorem rest_energy {L H R:ℝ}(lp:0<L)(hp:0<H)(hr:H<R)(T:ℝ):
    restFactor T L H R-potentialOffset T L H R=staticFree T L H R:=by
  rw [actual_static_free lp hp hr.le]
  unfold restFactor potentialOffset C4 w
  ring
#print axioms moving_gram_blocks
#print axioms moving_density
#print axioms physical_motion_action
end AdS5CFT4.Moduli.ThermalProbe
