import AdS5CFT4.Moduli.D3EllipsoidTT
/-! Infrared tensor potential classified by the number m of zero
confocal axes (n=6−m active squared semiaxes). The exact scaled
limit is for the physical exterior geometry. No assumption of a
self-adjoint interior completion or a globally discrete spectrum. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Filter Finset Set
open scoped BigOperators Topology
def zeroAxes (a:R6):Finset (Fin 6):=univ.filter (fun i=>a i=0)
def activeAxes (a:R6):Finset (Fin 6):=univ.filter (fun i=>a i≠0)
def mCount (a:R6):ℕ:=(zeroAxes a).card
def IRcharge (a:R6):ℝ:=sqrt (∏i∈activeAxes a,a i)
def axisRatio (a:R6)(r:ℝ)(i:Fin 6):ℝ:=r^2/axis a r i
theorem active_pos {a:R6}(an:∀i,0≤a i){i:Fin 6}(hi:i∈activeAxes a):0<a i:=by
  apply lt_of_le_of_ne (an i)
  have h:a i≠0:=by simpa [activeAxes] using hi
  exact Ne.symm h
theorem IRcharge_pos {a:R6}(an:∀i,0≤a i):0<IRcharge a:=by
  unfold IRcharge
  exact sqrt_pos.2 (prod_pos (fun i hi=>active_pos an hi))
theorem axis_prod_factor (a:R6)(r:ℝ):
    (∏i:Fin 6,axis a r i)=(r^2)^mCount a*(∏i∈activeAxes a,axis a r i):=by
  have e:(∏i∈zeroAxes a,axis a r i)=(r^2)^mCount a:=by
    change (∏i∈zeroAxes a,axis a r i)=(r^2)^(zeroAxes a).card
    rw [←prod_const]
    apply prod_congr rfl;intro i hi
    have x:a i=0:=by simpa [zeroAxes] using hi
    simp [axis,x]
  have h:=prod_filter_mul_prod_filter_not (univ:Finset (Fin 6)) (fun i=>a i=0) (axis a r)
  change (∏i∈zeroAxes a,axis a r i)*(∏i∈activeAxes a,axis a r i)=(∏i:Fin 6,axis a r i) at h
  rw [←h,e]
theorem q_scaled {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r):
    q a r^3/r^mCount a=sqrt (∏i∈activeAxes a,axis a r i):=by
  have Q:sqrt (∏i:Fin 6,axis a r i)=q a r^3:=by
    rw [←q_power an rp,show q a r^6=(q a r^3)^2 by ring,sqrt_sq (pow_nonneg (q_pos a r).le 3)]
  rw [←Q,axis_prod_factor,sqrt_mul (by positivity)]
  rw [show (r^2)^mCount a=(r^mCount a)^2 by rw [←pow_mul,←pow_mul];congr 1;omega,sqrt_sq (pow_nonneg rp.le _)]
  field_simp [rp.ne',pow_ne_zero (mCount a) rp.ne']
theorem q_scaled_limit {a:R6}(an:∀i,0≤a i):
    Tendsto (fun r=>q a r^3/r^mCount a) (𝓝[>]0) (𝓝 (IRcharge a)):=by
  have h:Tendsto (fun r:ℝ=>∏i∈activeAxes a,axis a r i) (𝓝[>]0) (𝓝 (∏i∈activeAxes a,a i)):=by
    apply tendsto_finsetProd;intro i _
    have c:ContinuousAt (fun r:ℝ=>axis a r i) 0:=by unfold axis;fun_prop
    have H:Tendsto (fun r:ℝ=>axis a r i) (𝓝[>]0) (𝓝 (axis a 0 i)):=c.tendsto.mono_left nhdsWithin_le_nhds
    simpa [axis] using H
  unfold IRcharge
  apply ((continuous_sqrt.continuousAt.tendsto).comp h).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r rp
  exact (q_scaled an rp).symm
theorem axisRatio_limit {a:R6}(an:∀i,0≤a i)(i:Fin 6):
    Tendsto (fun r=>axisRatio a r i) (𝓝[>]0) (𝓝 (if a i=0 then (1:ℝ) else 0)):=by
  by_cases h:a i=0
  · rw [if_pos h]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r rp
    unfold axisRatio axis
    rw [h,add_zero,div_self (pow_ne_zero 2 (show 0<r from rp).ne')]
  · rw [if_neg h]
    have c:ContinuousAt (fun r:ℝ=>axisRatio a r i) 0:=by unfold axisRatio axis;fun_prop (disch:=simpa using h)
    have H:Tendsto (fun r:ℝ=>axisRatio a r i) (𝓝[>]0) (𝓝 (axisRatio a 0 i)):=c.tendsto.mono_left nhdsWithin_le_nhds
    simpa [axisRatio,axis] using H
theorem count_sum (a:R6):(∑i:Fin 6,if a i=0 then (1:ℝ) else 0)=(mCount a:ℝ):=by
  classical
  rw [←sum_filter]
  simp [zeroAxes,mCount]
theorem B_scaled (a:R6)(r:ℝ):r^2*Bsum a r=∑i:Fin 6,axisRatio a r i:=by
  unfold Bsum axisRatio;rw [mul_sum];apply sum_congr rfl;intro i _;ring
theorem C_scaled (a:R6)(r:ℝ):r^4*Csum a r=∑i:Fin 6,axisRatio a r i^2:=by
  unfold Csum axisRatio;rw [mul_sum];apply sum_congr rfl;intro i _;ring
theorem B_limit {a:R6}(an:∀i,0≤a i):
    Tendsto (fun r=>r^2*Bsum a r) (𝓝[>]0) (𝓝 (mCount a:ℝ)):=by
  have h:=tendsto_finsetSum (univ:Finset (Fin 6)) (fun i _=>axisRatio_limit an i)
  rw [count_sum] at h
  exact h.congr' (Eventually.of_forall (fun r=>(B_scaled a r).symm))
theorem C_limit {a:R6}(an:∀i,0≤a i):
    Tendsto (fun r=>r^4*Csum a r) (𝓝[>]0) (𝓝 (mCount a:ℝ)):=by
  have h:=tendsto_finsetSum (univ:Finset (Fin 6)) (fun i _=>(axisRatio_limit an i).pow 2)
  have e:(∑i:Fin 6,(if a i=0 then (1:ℝ) else 0)^2)=(mCount a:ℝ):=by
    rw [←count_sum];apply sum_congr rfl;intro i _;split_ifs<;>norm_num
  rw [e] at h
  exact h.congr' (Eventually.of_forall (fun r=>(C_scaled a r).symm))
def IRcoeff (L:ℝ)(a:R6):ℝ:=
    IRcharge a*((mCount a:ℝ)*(3*(mCount a:ℝ)-8))/(16*L^4)
theorem exact_IR_scaled {L:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i):
    Tendsto (fun r=>r^4*potentialTT L a r/r^mCount a) (𝓝[>]0) (𝓝 (IRcoeff L a)):=by
  have h:=((q_scaled_limit an).mul ((((B_limit an).pow 2).const_mul 3).sub ((C_limit an).const_mul 8))).div_const (16*L^4)
  have e:IRcharge a*(3*(mCount a:ℝ)^2-8*(mCount a:ℝ))/(16*L^4)=IRcoeff L a:=by unfold IRcoeff;ring
  rw [e] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r rp
  rw [actual_TT_potential lp an rp]
  ring
theorem IR_potential_two_active {L:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(h:mCount a=4):
    Tendsto (potentialTT L a) (𝓝[>]0) (𝓝 (IRcharge a/L^4)):=by
  have H:=exact_IR_scaled lp an
  have e:IRcoeff L a=IRcharge a/L^4:=by unfold IRcoeff;rw [h];norm_num;ring
  rw [e] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r rp
  rw [h];field_simp [(show 0<r from rp).ne',pow_ne_zero 4 (show 0<r from rp).ne']
theorem IR_two_active_positive {L:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i):0<IRcharge a/L^4:=by
  exact div_pos (IRcharge_pos an) (pow_pos lp _)
theorem IR_zero_or_one_active {L:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(h:4<mCount a):
    Tendsto (potentialTT L a) (𝓝[>]0) (𝓝 0):=by
  have j:Tendsto (fun r:ℝ=>r^(mCount a-4)) (𝓝[>]0) (𝓝 0):=by
    have e:0^(mCount a-4)=(0:ℝ):=zero_pow (by omega)
    simpa only [e] using ((continuous_pow (mCount a-4)).continuousAt (x:=0)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  have H:=(exact_IR_scaled lp an).mul j
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r rp
  have e:r^mCount a=r^4*r^(mCount a-4):=by rw [←pow_add,show 4+(mCount a-4)=mCount a by omega]
  change r^4*potentialTT L a r/r^mCount a*r^(mCount a-4)=_
  rw [e];field_simp [(show 0<r from rp).ne',pow_ne_zero _ (show 0<r from rp).ne']
theorem IR_at_least_three_active {L:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(h:mCount a≤3):
    Tendsto (fun r=>r^(4-mCount a)*potentialTT L a r) (𝓝[>]0) (𝓝 (IRcoeff L a)):=by
  apply (exact_IR_scaled lp an).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r rp
  have e:r^4=r^(4-mCount a)*r^mCount a:=by rw [←pow_add,show (4-mCount a)+mCount a=4 by omega]
  rw [e];field_simp [(show 0<r from rp).ne',pow_ne_zero _ (show 0<r from rp).ne']
theorem IR_three_active_positive {L:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(m:mCount a=3):0<IRcoeff L a:=by
  unfold IRcoeff;rw [m];norm_num
  positivity [IRcharge_pos an]
theorem IR_four_active_negative {L:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(m:mCount a=2):IRcoeff L a<0:=by
  have e:IRcoeff L a= -(IRcharge a*4)/(16*L^4):=by unfold IRcoeff;rw [m];norm_num <;>ring
  rw [e];exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (IRcharge_pos an) (by norm_num))) (by positivity)
theorem IR_five_active_negative {L:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(m:mCount a=1):IRcoeff L a<0:=by
  have e:IRcoeff L a= -(IRcharge a*5)/(16*L^4):=by unfold IRcoeff;rw [m];norm_num <;>ring
  rw [e];exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (IRcharge_pos an) (by norm_num))) (by positivity)
#print axioms exact_IR_scaled
#print axioms IR_potential_two_active
#print axioms IR_zero_or_one_active
#print axioms IR_at_least_three_active
end AdS5CFT4.Moduli.Ellipsoid
