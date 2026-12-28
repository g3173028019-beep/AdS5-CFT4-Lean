import AdS5CFT4.Gauge.BitThreadBallJets
/-! Actual contravariant geodesic flow, norm and densitized divergence.
The ordinary coordinate derivative is taken before summing. -/
noncomputable section
namespace AdS5CFT4.Gauge.BitThread
open Real Finset
open scoped BigOperators

def flow (L R:ℝ)(X:X4)(i:Ix):ℝ:=(X 0)^2/(L*(1+(u R X)^2)^2)*u1 R X i

def dens (L R:ℝ)(X:X4)(i:Ix):ℝ:=L^3*u1 R X i/((X 0)^2*(1+(u R X)^2)^2)

def dDens (L R:ℝ)(X:X4)(i:Ix):ℝ:=
  L^3*((u2 R X i/(X 0)^2 - (if i=0 then 2*u1 R X i/(X 0)^3 else 0))/(1+(u R X)^2)^2
    -4*u R X*(u1 R X i)^2/((X 0)^2*(1+(u R X)^2)^3))

theorem flow_gradient {L R:ℝ}(Lp:0<L)(X:X4)(i:Ix):
    flow L R X i=L/(1+(u R X)^2)^2*grad L R X i:=by
  rw [actual_grad,flow]
  field_simp [Lp.ne', show 1+(u R X)^2≠0 by positivity]

theorem density_metric {L R:ℝ}(Lp:0<L)(X:X4)(zp:0<X 0)(i:Ix):
    volume L (X 0)*flow L R X i=dens L R X i:=by
  unfold volume flow dens
  field_simp [Lp.ne',zp.ne',show 1+(u R X)^2≠0 by positivity]

theorem flow_norm_sq {L R:ℝ}(Lp:0<L)(Rp:0<R)(X:X4)(zp:0<X 0):
    normSq L (X 0) (flow L R X)=1/(1+(u R X)^2)^3:=by
  rw [actual_norm]
  simp_rw [flow,mul_pow,←Finset.mul_sum]
  have h:=grad_eikonal Lp Rp X zp
  field_simp [Lp.ne',zp.ne',show 1+(u R X)^2≠0 by positivity]
  linear_combination h

theorem capacity {L R:ℝ}(Lp:0<L)(Rp:0<R)(X:X4)(zp:0<X 0):
    normSq L (X 0) (flow L R X)≤1:=by
  rw [flow_norm_sq Lp Rp X zp,div_le_iff₀ (by positivity)]
  calc
    (1:ℝ)=1^3:=by norm_num
    _≤(1+(u R X)^2)^3:=pow_le_pow_left₀ (by positivity) (by nlinarith) 3
    _=1*(1+(u R X)^2)^3:=by ring

theorem saturated {L R:ℝ}(Lp:0<L)(Rp:0<R)(X:X4)(zp:0<X 0)
    (H:r2 X+(X 0)^2=R^2):normSq L (X 0) (flow L R X)=1:=by
  rw [flow_norm_sq Lp Rp X zp,u,H,sub_self,zero_div]
  norm_num

theorem coord_jet (X:X4)(i:Ix):
    HasDerivAt (fun s:ℝ=>Function.update X i s 0) (if i=0 then 1 else 0) (X i):=by
  by_cases h:i=0
  · subst i; simpa using hasDerivAt_id' (X 0)
  · simpa [Function.update_apply,h,Ne.symm h] using hasDerivAt_const (X i) (X 0)

theorem actual_density_jet {L R:ℝ}(Rp:0<R)(X:X4)(zp:0<X 0)(i:Ix):
    HasDerivAt (fun s=>dens L R (Function.update X i s) i) (dDens L R X i) (X i):=by
  have A:=actual_u_jet Rp X zp i
  have B:=actual_u2_jet Rp X zp i
  have C:=coord_jet X i
  have H:(1+(u R X)^2)≠0:=by positivity
  have D:= (C.fun_pow 2).mul (((A.fun_pow 2).const_add 1).fun_pow 2)
  have Dz:Function.update X i (X i)=X:=by ext j; by_cases h:j=i <;> simp [Function.update_apply,h]
  have dn: ((Function.update X i (X i)) 0)^2*(1+u R (Function.update X i (X i))^2)^2≠0:=by
    rw [Dz]; exact mul_ne_zero (pow_ne_zero _ zp.ne') (pow_ne_zero _ H)
  have J:= (B.const_mul (L^3)).div D dn
  apply J.congr_deriv
  simp only [Pi.mul_apply,Dz]
  unfold dDens
  split_ifs with hi
  · subst i; field_simp [zp.ne',H] <;>ring
  · field_simp [zp.ne',H] <;>ring

theorem actual_zero_divergence {L R:ℝ}(Lp:0<L)(Rp:0<R)(X:X4)(zp:0<X 0):
    (∑i:Ix,dDens L R X i)=0:=by
  have E:=grad_eikonal Lp Rp X zp
  have Q:=lap_identity Rp X zp
  have H:(1+(u R X)^2)≠0:=by positivity
  unfold dDens
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_sub_distrib,←Finset.sum_div]
  rw [show (∑i:Ix,if i=0 then 2*u1 R X i/(X 0)^3 else 0)=2*u1 R X 0/(X 0)^3 by simp]
  rw [←Finset.sum_div,←Finset.mul_sum]
  have Qsum:(∑i:Ix,u2 R X i)=(4*u R X+2*X 0*u1 R X 0)/(X 0)^2:=(eq_div_iff (pow_ne_zero _ zp.ne')).2 (by linarith [Q])
  have Esum:(∑i:Ix,u1 R X i^2)=(1+u R X^2)/(X 0)^2:=(eq_div_iff (pow_ne_zero _ zp.ne')).2 (by linarith [E])
  rw [Qsum,Esum]
  field_simp [zp.ne',H]
  ring

#print axioms flow_gradient
#print axioms density_metric
#print axioms flow_norm_sq
#print axioms saturated
#print axioms actual_density_jet
#print axioms actual_zero_divergence
end AdS5CFT4.Gauge.BitThread
