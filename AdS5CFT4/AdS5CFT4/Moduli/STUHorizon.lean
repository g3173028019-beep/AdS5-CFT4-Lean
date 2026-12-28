import AdS5CFT4.Moduli.STUThermoState
/-! Actual ingoing extension of the independent three-charge static
metric. Horizon nonaffinity and spatial Gram/area do not require a
static coordinate at D=0. The physical Hawking temperature and
Bekenstein–Hawking entropy are recovered from these quantities. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real Ix Set Filter
open scoped Topology BigOperators
def rootP(Q:Charge)(r:ℝ):ℝ:=exp (log (P Q r)/6)
theorem root_pos(Q:Charge)(r:ℝ):0<rootP Q r:=exp_pos _
theorem root_six {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):rootP Q r^6=P Q r:=by
  unfold rootP
  rw [←exp_nat_mul]
  norm_num
  rw [show 6*(log (P Q r)/6)=log (P Q r) by ring,exp_log (Ppos rp qp)]
theorem root_three {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):rootP Q r^3=entropy0 Q r:=by
  unfold entropy0
  symm
  apply (sqrt_eq_iff_eq_sq (Ppos rp qp).le (by positivity [root_pos Q r])).mpr
  rw [←pow_mul,show 3*2=6 by decide,root_six rp qp]
def fEF(Q:Charge)(M L r:ℝ):ℝ:=D Q M r/(L^2*rootP Q r^4)
def cEF(Q:Charge)(r:ℝ):ℝ:=r/rootP Q r
def xEF(Q:Charge)(L r:ℝ):ℝ:=rootP Q r^2/L^2
def efMetric(f c x:ℝ):Ix→Ix→ℝ
  | t,t=> -f
  | t,r | r,t=>c
  | .x i,.x j=>if i=j then x else 0
  | _,_=>0
def efInverse(f c x:ℝ):Ix→Ix→ℝ
  | t,r | r,t=>1/c
  | r,r=>f/c^2
  | .x i,.x j=>if i=j then 1/x else 0
  | _,_=>0
theorem ef_inverse {f c x:ℝ}(hc:c≠0)(hx:x≠0)(i j:Ix):
    sum5 (fun k=>efInverse f c x i k*efMetric f c x k j)=if i=j then 1 else 0:=by
  cases i <;>cases j <;>simp [efInverse,efMetric,sum5,ite_mul,mul_ite]
  all_goals try split_ifs
  all_goals try simp_all
  all_goals field_simp [hc,hx] <;>ring
theorem true_static_factors {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r):
    exp (2*U Q M L r)=fEF Q M L r ∧
    exp (2*V Q M L r)=cEF Q r^2/fEF Q M L r ∧
    exp (2*W Q L r)=xEF Q L r:=by
  have root:=root_pos Q r
  have r4:rootP Q r^4=exp (2*log (P Q r)/3):=by unfold rootP;rw [←exp_nat_mul,Real.exp_eq_exp];norm_num <;>ring
  have r2:rootP Q r^2=exp (log (P Q r)/3):=by unfold rootP;rw [←exp_nat_mul,Real.exp_eq_exp];norm_num <;>ring
  constructor
  · unfold U fEF
    rw [show 2*(log (D Q M r)/2-log L-log (P Q r)/3)=log (D Q M r)-(2*log L+2*log (P Q r)/3) by ring,
      exp_sub,exp_add,exp_log dp,two_mul,exp_add,exp_log lp,r4,pow_two]
  · constructor
    · unfold V cEF fEF
      rw [show 2*(-log (D Q M r)/2+log L+log r+log (P Q r)/6)=
        (2*log L+2*log r+log (P Q r)/3)-log (D Q M r) by ring,exp_sub,exp_add,exp_add,two_mul,two_mul,exp_add,exp_add,
        exp_log lp,exp_log rp,exp_log dp,←r2]
      field_simp [dp.ne',lp.ne',root.ne'] <;>ring
    · unfold W xEF
      rw [show 2*(log (P Q r)/6-log L)=log (P Q r)/3-2*log L by ring,exp_sub,←r2,two_mul,exp_add,exp_log lp,pow_two]
      ring
theorem actual_ingoing_pullback {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r)(v dr:ℝ):
    -exp (2*U Q M L r)*(v-cEF Q r/fEF Q M L r*dr)^2+exp (2*V Q M L r)*dr^2 =
    -fEF Q M L r*v^2+2*cEF Q r*v*dr:=by
  have e:=true_static_factors lp rp qp dp
  rw [e.1,e.2.1]
  have f:0<fEF Q M L r:=by unfold fEF;positivity [root_pos Q r]
  field_simp [f.ne'] <;>ring
theorem horizon_f_jet {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i):
    HasDerivAt (fEF Q (horizonM Q h) L) (DD Q (horizonM Q h) h/(L^2*rootP Q h^4)) h:=by
  have d:HasDerivAt (rootP Q) (rootP Q h*h*c Q h/3) h:=by
    apply ((((P_jet hp qp).log (Ppos hp qp).ne').div_const 6).exp).congr_deriv
    unfold rootP;field_simp [(Ppos hp qp).ne'] <;>ring
  apply ((D_jet hp qp (horizonM Q h)).div ((d.pow 4).const_mul (L^2))
    (show (L^2)*rootP Q h^4≠0 by positivity [root_pos Q h])).congr_deriv
  simp only [horizon_zero hp,zero_mul,sub_zero,Pi.pow_apply]
  field_simp [lp.ne',(root_pos Q h).ne'] <;>ring
def efChristoffel(f c x:ℝ→ℝ)(r:ℝ)(k i j:Ix):ℝ:=
  sum5 (fun p=>efInverse (f r) (c r) (x r) k p/2*
    (coordD i (fun z=>efMetric (f z) (c z) (x z) p j) r+
     coordD j (fun z=>efMetric (f z) (c z) (x z) p i) r-
     coordD p (fun z=>efMetric (f z) (c z) (x z) i j) r))
theorem actual_horizon_nonaffinity {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)(k:Ix):
    efChristoffel (fEF Q (horizonM Q h) L) (cEF Q) (xEF Q L) h k t t =
      if k=t then 2*π*Temp Q L h else 0:=by
  have fz:fEF Q (horizonM Q h) L h=0:=by unfold fEF;rw [horizon_zero hp,zero_div]
  have d:deriv (fEF Q (horizonM Q h) L) h=DD Q (horizonM Q h) h/(L^2*rootP Q h^4):=
    (horizon_f_jet lp hp qp).deriv
  cases k <;>simp [efChristoffel,coordD,sum5,efInverse,efMetric,fz,d]
  unfold cEF DD Temp
  rw [←root_three hp qp]
  field_simp [lp.ne',hp.ne',pi_ne_zero,(root_pos Q h).ne'] <;>ring
theorem horizon_area {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i):
    sqrt (xEF Q L h^3)=entropy0 Q h/L^3:=by
  have ep:0<entropy0 Q h:=sqrt_pos.mpr (Ppos hp qp)
  apply (sqrt_eq_iff_eq_sq (by unfold xEF;positivity) (by positivity)).mpr
  rw [←root_three hp qp,xEF,div_pow,div_pow,←pow_mul,←pow_mul]
  norm_num
  ring
#print axioms true_static_factors
#print axioms actual_ingoing_pullback
#print axioms actual_horizon_nonaffinity
#print axioms horizon_area
end AdS5CFT4.Moduli.STU
