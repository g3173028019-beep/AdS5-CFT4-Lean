import AdS5CFT4.Moduli.D3EllipsoidCoordinates
/-! Actual first radial derivatives of all diagonal SL6 scalar
fields and the warp factor in the general confocal ellipsoid
exterior. Proper differentiation uses the lapse L r / q derived
from the ten-dimensional metric, not an imposed first-order flow. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Filter Finset
open scoped BigOperators Topology
def logQ (a:R6)(r:ℝ):ℝ:=(∑i:Fin 6,log (axis a r i))/6
def b (a:R6)(r:ℝ)(i:Fin 6):ℝ:=logQ a r-log (axis a r i)
def W (a:R6)(r:ℝ):ℝ:=∑i:Fin 6,eig a r i
def A (L:ℝ)(a:R6)(r:ℝ):ℝ:=logQ a r/2-log L
def properRate (L:ℝ)(a:R6)(r:ℝ):ℝ:=q a r/(L*r)
def properD (L:ℝ)(a:R6)(f:ℝ→ℝ)(r:ℝ):ℝ:=properRate L a r*deriv f r
def bRate (L:ℝ)(a:R6)(r:ℝ)(i:Fin 6):ℝ:=(W a r/3-2*eig a r i)/L
def ARate (L:ℝ)(a:R6)(r:ℝ):ℝ:=W a r/(6*L)
theorem q_exp (a:R6)(r:ℝ):q a r=exp (logQ a r):=rfl
theorem eig_exp {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r)(i:Fin 6):
    exp (b a r i)=eig a r i:=by
  unfold b eig;rw [exp_sub,exp_log (axis_pos an rp i),q_exp]
theorem traceless (a:R6)(r:ℝ):(∑i:Fin 6,b a r i)=0:=by
  simp [b,logQ,sum_sub_distrib];ring
theorem actual_warp {L r:ℝ}(lp:0<L)(a:R6):
    exp (2*A L a r)=q a r/L^2:=by
  unfold A
  rw [show 2*(logQ a r/2-log L)=logQ a r-2*log L by ring,exp_sub,two_mul,exp_add,exp_log lp,q_exp]
  ring
theorem axis_jet (a:R6)(r:ℝ)(i:Fin 6):
    HasDerivAt (fun x=>axis a x i) (2*r) r:=by
  unfold axis;simpa using (hasDerivAt_pow 2 r).add_const (a i)
theorem logAxis_jet {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r)(i:Fin 6):
    HasDerivAt (fun x=>log (axis a x i)) (2*r/axis a r i) r:=
  (axis_jet a r i).log (axis_pos an rp i).ne'
theorem logQ_jet {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r):
    HasDerivAt (logQ a) ((∑i:Fin 6,2*r/axis a r i)/6) r:=by
  unfold logQ
  exact (HasDerivAt.fun_sum (u:=(univ:Finset (Fin 6))) (fun i _=>logAxis_jet an rp i)).div_const 6
theorem logQ_proper {L r:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r):
    properD L a (logQ a) r=W a r/(3*L):=by
  unfold properD properRate W
  rw [(logQ_jet an rp).deriv]
  have eq:(∑i:Fin 6,2*r/axis a r i)=(2*r/q a r)*(∑i:Fin 6,eig a r i):=by
    rw [mul_sum];apply sum_congr rfl;intro i _;unfold eig
    field_simp [(q_pos a r).ne',(axis_pos an rp i).ne']
  rw [eq];field_simp [lp.ne',rp.ne',(q_pos a r).ne'] <;>ring
theorem actual_b_proper {L r:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r)(i:Fin 6):
    properD L a (fun x=>b a x i) r=bRate L a r i:=by
  have h:= (logQ_jet an rp).sub (logAxis_jet an rp i)
  change HasDerivAt (fun x=>b a x i) _ r at h
  unfold properD
  have H:=logQ_proper lp an rp
  unfold properD at H
  rw [h.deriv,mul_sub,←(logQ_jet an rp).deriv,H]
  unfold properRate bRate eig
  field_simp [lp.ne',rp.ne',(q_pos a r).ne',(axis_pos an rp i).ne'] <;>ring
theorem actual_A_proper {L r:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r):
    properD L a (A L a) r=ARate L a r:=by
  unfold A properD
  rw [(((logQ_jet an rp).div_const 2).sub_const (log L)).deriv,←(logQ_jet an rp).deriv]
  unfold ARate
  have H:=logQ_proper lp an rp
  unfold properD at H
  rw [←mul_div_assoc,H];ring
theorem eig_jet {r:ℝ}{a:R6}(an:∀i,0≤a i)(rp:0<r)(i:Fin 6):
    HasDerivAt (fun x=>eig a x i)
      (exp (b a r i)*((∑j:Fin 6,2*r/axis a r j)/6-2*r/axis a r i)) r:=by
  have h:HasDerivAt (fun x=>b a x i)
      ((∑j:Fin 6,2*r/axis a r j)/6-2*r/axis a r i) r:=(logQ_jet an rp).sub (logAxis_jet an rp i)
  apply h.exp.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds rp] with x hx
  exact (eig_exp an hx i).symm
theorem actual_eig_proper {L r:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r)(i:Fin 6):
    properD L a (fun x=>eig a x i) r=eig a r i*bRate L a r i:=by
  have h:HasDerivAt (fun x=>b a x i)
      ((∑j:Fin 6,2*r/axis a r j)/6-2*r/axis a r i) r:=(logQ_jet an rp).sub (logAxis_jet an rp i)
  unfold properD
  rw [(eig_jet an rp i).deriv,eig_exp an rp,←h.deriv]
  rw [←actual_b_proper lp an rp i]
  unfold properD;ring
theorem actual_W_proper {L r:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(rp:0<r):
    properD L a (W a) r=∑i:Fin 6,eig a r i*bRate L a r i:=by
  have h(i:Fin 6):DifferentiableAt ℝ (fun x=>eig a x i) r:=(eig_jet an rp i).differentiableAt
  unfold properD W
  rw [(HasDerivAt.fun_sum (u:=(univ:Finset (Fin 6))) (fun i _=>(h i).hasDerivAt)).deriv,mul_sum]
  apply sum_congr rfl
  intro i _
  exact actual_eig_proper lp an rp i
#print axioms traceless
#print axioms actual_warp
#print axioms actual_b_proper
#print axioms actual_A_proper
#print axioms actual_eig_proper
#print axioms actual_W_proper
end AdS5CFT4.Moduli.Ellipsoid
