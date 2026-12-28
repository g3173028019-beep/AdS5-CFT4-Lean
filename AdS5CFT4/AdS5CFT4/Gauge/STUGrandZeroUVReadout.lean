import AdS5CFT4.Gauge.STUGrandZeroUV
import AdS5CFT4.Moduli.STUElectric
/-! Independent original metric and canonical source matching
for the compactified fixed-r UV formulas, then actual limits
of the directional derivatives. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGrandZero
open Real Set Filter
open scoped Topology
namespace UV
open AdS5CFT4.Moduli.STU
theorem actual_B(K:ℝ)(x:Charge){u:ℝ}(hu:0<u)(i:Fin 3):
    AdS5CFT4.Moduli.STU.B (Q K x) (1/u) i=Hi K u x i/u^2:=by
  unfold Hi AdS5CFT4.Moduli.STU.B
  field_simp [hu.ne'] <;>ring
theorem actual_P(K:ℝ)(x:Charge){u:ℝ}(hu:0<u):
    P (Q K x) (1/u)=Hp K u x/u^6:=by
  unfold P Hp
  rw [actual_B K x hu,actual_B K x hu,actual_B K x hu]
  field_simp [hu.ne']
theorem actual_root(K:ℝ)(x:Charge){u:ℝ}(hu:0<u):
    rootP (Q K x) (1/u)=exp (log (Hp K u x)/6)/u:=by
  unfold rootP
  rw [actual_P K x hu,log_div (Hp_pos K u x).ne' (pow_ne_zero _ hu.ne'),log_pow]
  norm_num
  rw [show (log (Hp K u x)-6*log u)/6=log (Hp K u x)/6-log u by ring,exp_sub,exp_log hu]
theorem actual_root2(K:ℝ)(x:Charge){u:ℝ}(hu:0<u):
    rootP (Q K x) (1/u)^2=Xuv K u x/u^2:=by
  rw [actual_root K x hu,div_pow,←exp_nat_mul]
  unfold Xuv
  norm_num
  congr 2
  ring
theorem actual_root4(K:ℝ)(x:Charge){u:ℝ}(hu:0<u):
    rootP (Q K x) (1/u)^4=exp (2*log (Hp K u x)/3)/u^4:=by
  rw [actual_root K x hu,div_pow,←exp_nat_mul]
  norm_num;congr 2;ring
theorem actual_compact_metric(K:ℝ)(x:Charge){u:ℝ}(hu:0<u):
    u^2*xEF (Q K x) 1 (1/u)=Xuv K u x∧
      cEF (Q K x) (1/u)=Cuv K u x∧
      u^2*fEF (Q K x) (M K) 1 (1/u)=Fuv K u x:=by
  constructor
  · unfold xEF
    rw [actual_root2 K x hu,one_pow,div_one]
    field_simp [hu.ne']
  constructor
  · unfold cEF Cuv
    rw [actual_root K x hu,show -log (Hp K u x)/6= -(log (Hp K u x)/6) by ring,exp_neg]
    field_simp [hu.ne',(exp_pos (log (Hp K u x)/6)).ne']
  · unfold fEF Fuv AdS5CFT4.Moduli.STU.D
    rw [actual_root4 K x hu,actual_P K x hu,
      show -2*log (Hp K u x)/3= -(2*log (Hp K u x)/3) by ring,exp_neg]
    field_simp [hu.ne',(exp_pos (2*log (Hp K u x)/3)).ne'] <;>ring
theorem actual_scalar(K:ℝ)(x:Charge){u:ℝ}(hu:0<u)(i:Fin 3):
    lX (Q K x) i (1/u)=Suv K u x i:=by
  unfold lX Suv
  rw [actual_P K x hu,actual_B K x hu,log_div (Hp_pos K u x).ne' (pow_ne_zero _ hu.ne'),
    log_div (Hi_pos K u x i).ne' (pow_ne_zero _ hu.ne'),log_pow,log_pow]
  norm_num;ring
theorem actual_electric{K:ℝ}(hK:0<K){x:Charge}(hx:∀i,0≤x i){u:ℝ}(hu:0<u)(i:Fin 3):
    A0 (Q K x) (M K) 1 (h K x) i (1/u)=Auv K u x i:=by
  unfold A0 Auv
  rw [raw_charge hK hx]
  have E:=actual_mu hK hx i
  unfold chem j0 at E
  rw [horizon_M hK,raw_charge hK hx,one_mul] at E
  rw [←E]
  unfold w J
  rw [actual_B K x hu]
  field_simp [(Hi_pos K u x i).ne',hu.ne',
    (Bpos (h_pos hK x) (Q_nn K x) i).ne'] <;>ring
end UV
theorem Hi_cont(K:ℝ)(x:Charge)(i:Fin 3):Continuous (fun u=>Hi K u x i):=by unfold Hi;fun_prop
theorem Hp_cont(K:ℝ)(x:Charge):Continuous (fun u=>Hp K u x):=
  ((Hi_cont K x 0).mul (Hi_cont K x 1)).mul (Hi_cont K x 2)
theorem ls_cont(K:ℝ)(x z:Charge):Continuous (fun u=>ls K u x z):=by
  unfold ls
  exact (((continuous_const.div (Hi_cont K x 0) (fun u=>(Hi_pos K u x 0).ne')).add
    (continuous_const.div (Hi_cont K x 1) (fun u=>(Hi_pos K u x 1).ne'))).add
    (continuous_const.div (Hi_cont K x 2) (fun u=>(Hi_pos K u x 2).ne')))
theorem logHp_cont(K:ℝ)(x:Charge):Continuous (fun u=>log (Hp K u x)):=
  (Hp_cont K x).log (fun u=>(Hp_pos K u x).ne')
theorem Xcoef_cont(K:ℝ)(x z:Charge):Continuous (fun u=>Xcoef K u x z):=
  (((Real.continuous_exp.comp ((logHp_cont K x).div_const 3)).mul (ls_cont K x z)).div_const 3)
theorem Ccoef_cont(K:ℝ)(x z:Charge):Continuous (fun u=>Ccoef K u x z):=
  ((((Real.continuous_exp.comp ((logHp_cont K x).neg.div_const 6)).neg).mul (ls_cont K x z)).div_const 6)
theorem Fcoef_cont(K:ℝ)(x z:Charge):Continuous (fun u=>Fcoef K u x z):=by
  have H:=Hp_cont K x
  have L:=logHp_cont K x
  have S:=ls_cont K x z
  have K0:Continuous (fun u:ℝ=>M K*u^4):=by fun_prop
  exact ((Real.continuous_exp.comp ((L.const_mul (-2)).div_const 3)).mul
    (H.sub (((H.sub K0).const_mul 2).div_const 3))).mul S
theorem Scoef_cont(K:ℝ)(x z:Charge)(i:Fin 3):Continuous (fun u=>Scoef K u x z i):=
  ((ls_cont K x z).div_const 3).sub (continuous_const.div
    (Hi_cont K x i) (fun u=>(Hi_pos K u x i).ne'))
theorem Acoef_cont(K:ℝ)(x z:Charge)(i:Fin 3):Continuous (fun u=>Acoef K u x z i):=by
  have H:=Hi_cont K x i
  have Q:Continuous (fun u:ℝ=>J K x i*u^2*qDot K x z i):=by fun_prop
  exact (continuous_const.div H (fun u=>(Hi_pos K u x i).ne')).add
    (Q.div (H.pow 2) (fun u=>pow_ne_zero _ (Hi_pos K u x i).ne'))
theorem vanishing_source {f:ℝ→ℝ}(C:Continuous f):
    Tendsto (fun u=>u^2*f u) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have E:Continuous (fun u=>u^2*f u):=(continuous_id.pow 2).mul C
  simpa using E.continuousAt (x:=(0:ℝ)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem actual_gauge_VEV(K:ℝ)(x z:Charge)(i:Fin 3)(H:B x z i=0):
    Tendsto (fun u=>deriv (fun t=>Auv K u (path x z t) i) 0/u^2)
      (𝓝[>] (0:ℝ)) (𝓝 (-JDot K x z i)):=by
  have L: Acoef K 0 x z i= -JDot K x z i:=by simp [Acoef,Hi]
  have C: Tendsto (fun u=>Acoef K u x z i) (𝓝[>] (0:ℝ)) (𝓝 (-JDot K x z i)):=by
    rw [←L]
    exact (Acoef_cont K x z i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [(Auv_jet K u x z i).deriv,H,mul_zero,zero_div,zero_add]
  field_simp [show u≠0 from (show 0<u from hu).ne']
theorem actual_scalar_VEV(K:ℝ)(x z:Charge)(i:Fin 3):
    Tendsto (fun u=>deriv (fun t=>Suv K u (path x z t) i) 0/u^2)
      (𝓝[>] (0:ℝ)) (𝓝 (qDot K x z 0/3+qDot K x z 1/3+qDot K x z 2/3-qDot K x z i)):=by
  have L:Scoef K 0 x z i=qDot K x z 0/3+qDot K x z 1/3+qDot K x z 2/3-qDot K x z i:=by
    simp [Scoef,ls,Hi];ring
  have C:Tendsto (fun u=>Scoef K u x z i) (𝓝[>] (0:ℝ)) (𝓝 (Scoef K 0 x z i)):=
    (Scoef_cont K x z i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [←L]
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [(Suv_jet K u x z i).deriv]
  field_simp [show u≠0 from (show 0<u from hu).ne']
#print axioms UV.actual_compact_metric
#print axioms UV.actual_electric
#print axioms actual_gauge_VEV
#print axioms actual_scalar_VEV
end AdS5CFT4.Gauge.STUGrandZero
