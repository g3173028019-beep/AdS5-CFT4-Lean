import AdS5CFT4.Moduli.D3ProbeQuartic
noncomputable section
namespace AdS5CFT4.Moduli.VelocityExchange
open Real Matrix Finset Filter Set
open scoped BigOperators Matrix Topology
abbrev V5:=Fin 5→ℝ
def s (v:ℝ):ℝ:=sqrt (1-v^2)
lemma s_pos {v:ℝ}(hv:v^2<1):0<s v:=sqrt_pos.mpr (sub_pos.mpr hv)
lemma s_sq {v:ℝ}(hv:v^2<1):s v^2=1-v^2:=sq_sqrt (sub_nonneg.mpr hv.le)
def tang(v:ℝ):Matrix (Fin 5) (Fin 4) ℝ:=!![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1;v,0,0,0]
def ambient(h:V5)(b t:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=Matrix.of fun i j=>if i=j then (if i=0 then -1 else 1)+t*h i else if (i=0∧j=4)∨(i=4∧j=0) then t*b else 0
def induced(v:ℝ)(h:V5)(b t:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=(tang v)ᵀ*ambient h b t*tang v
def q(v:ℝ)(h:V5)(b:ℝ):ℝ:=h 0+2*v*b+v^2*h 4
lemma actual_pull(v:ℝ)(h:V5)(b t:ℝ):induced v h b t=diagonal ![-1+v^2+t*q v h b,1+t*h 1,1+t*h 2,1+t*h 3]:=by
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [induced,tang,ambient,q,Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply,Fin.sum_univ_succ] <;>ring
lemma actual_det(v:ℝ)(h:V5)(b t:ℝ):-(induced v h b t).det=(1-v^2-t*q v h b)*(1+t*h 1)*(1+t*h 2)*(1+t*h 3):=by
 rw [actual_pull,Matrix.det_diagonal]
 simp [Fin.prod_univ_succ]
 ring
/-- Moving unmagnetized flat Einstein-frame D3 source. D3 dilaton
prefactor one, symmetric metric variations only. -/
def source(T v:ℝ)(h:V5)(b t:ℝ):ℝ:= -T*sqrt (-(induced v h b t).det)
lemma actual_source_jet(T v:ℝ)(hv:v^2<1)(h:V5)(b:ℝ):
 HasDerivAt (source T v h b) (T/(2*s v)*q v h b-T*s v/2*(h 1+h 2+h 3)) 0:=by
 have A:HasDerivAt (fun t:ℝ=>1-v^2-t*q v h b) (-q v h b) 0:=by
   simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (q v h b)).const_sub (1-v^2)
 have B(i:Fin 5):HasDerivAt (fun t:ℝ=>1+t*h i) (h i) 0:=by
   simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (h i)).const_add 1
 have D:HasDerivAt (fun t:ℝ=>-(induced v h b t).det) (-q v h b+(1-v^2)*(h 1+h 2+h 3)) 0:=by
   rw [show (fun t:ℝ=>-(induced v h b t).det)=fun t=>(1-v^2-t*q v h b)*(1+t*h 1)*(1+t*h 2)*(1+t*h 3) from funext (actual_det v h b)]
   apply (((A.mul (B 1)).mul (B 2)).mul (B 3)).congr_deriv
   norm_num;ring
 have E:-(induced v h b 0).det=1-v^2:=by rw [actual_det];ring
 unfold source
 apply ((D.sqrt (by rw [E];exact (sub_pos.mpr hv).ne')).const_mul (-T)).congr_deriv
 rw [E]
 change -T*((-q v h b+(1-v^2)*(h 1+h 2+h 3))/(2*s v))=_
 rw [←s_sq hv]
 field_simp [(s_pos hv).ne'] <;>ring
def stress(v:ℝ)(i j:Fin 5):ℝ:=if i=j then ![(s v)⁻¹,-s v,-s v,-s v,v^2/s v] i else if (i=0∧j=4)∨(i=4∧j=0) then v/s v else 0
theorem physical_stress_jet(T v:ℝ)(hv:v^2<1)(h:V5)(b:ℝ):
 HasDerivAt (source T v h b) (T/2*((∑i:Fin 5,stress v i i*h i)+2*stress v 0 4*b)) 0:=by
 apply (actual_source_jet T v hv h b).congr_deriv
 norm_num [stress,q,Fin.sum_univ_succ]
 field_simp [(s_pos hv).ne'] <;>ring
def slots0(i:Fin 4):Fin 5:=⟨i.val,by omega⟩
def slots4(i:Fin 4):Fin 5:=if i=0 then 4 else slots0 i
lemma actual_WZ_pull(v:ℝ):(tang v).submatrix slots0 id=1 ∧ (tang v).submatrix slots4 id=diagonal ![v,1,1,1]:=by
 constructor <;>ext i j <;>fin_cases i <;>fin_cases j <;>norm_num [tang,slots0,slots4,Matrix.submatrix,Matrix.one_apply,Matrix.diagonal_apply]
lemma actual_RR_pull(v:ℝ):((tang v).submatrix slots0 id).det=1 ∧ ((tang v).submatrix slots4 id).det=v:=by
 rw [(actual_WZ_pull v).1,(actual_WZ_pull v).2,Matrix.det_one,Matrix.det_diagonal]
 simp [Fin.prod_univ_succ]
def eta(i:Fin 5):ℝ:=if i=0 then -1 else 1
def tr(v:ℝ):ℝ:=∑i:Fin 5,eta i*stress v i i
def pair(v:ℝ):ℝ:=∑i:Fin 5,∑j:Fin 5,eta i*eta j*stress 0 i j*stress v i j
lemma actual_trace(v:ℝ)(hv:v^2<1):tr v= -4*s v:=by
 norm_num [tr,stress,eta,Fin.sum_univ_succ]
 field_simp [(s_pos hv).ne']
 nlinarith [s_sq hv]
lemma actual_pair(v:ℝ):pair v=1/s v+3*s v:=by
 norm_num [pair,stress,eta,s,Fin.sum_univ_succ]
 ring
/-- Original harmonic graviton trace reversal 1/8 and electric C4
exchange −2 are physical standard propagator inputs. -/
def exchange(v:ℝ):ℝ:=pair v-tr 0*tr v/8-2
lemma actual_exchange(v:ℝ)(hv:v^2<1):exchange v=1/s v+s v-2:=by
 unfold exchange
 rw [actual_pair,actual_trace v hv,actual_trace 0 (by norm_num)]
 norm_num [s];ring
lemma exchange_square(v:ℝ)(hv:v^2<1):exchange v=(1-s v)^2/s v:=by
 rw [actual_exchange v hv]
 field_simp [(s_pos hv).ne'] <;>ring
lemma actual_no_force(v:ℝ)(hv:v^2<1):exchange v=0↔v=0:=by
 rw [exchange_square v hv,div_eq_zero_iff]
 simp only [(s_pos hv).ne',or_false]
 constructor
 · intro H
   have E:s v=1:=by linarith [sq_eq_zero_iff.mp H]
   have B:=s_sq hv
   rw [E] at B
   nlinarith
 · rintro rfl;norm_num [s]
lemma actual_small_v:Tendsto (fun v:ℝ=>exchange v/v^4) (𝓝[≠]0) (𝓝 (1/4)):=by
 let f:=fun v:ℝ=>1/(s v*(1+s v)^2)
 have C:ContinuousAt f 0:=by unfold f s;fun_prop (disch:=norm_num)
 have E:f 0=1/4:=by norm_num [f,s]
 rw [←E]
 apply C.continuousWithinAt.tendsto.congr'
 have n:∀ᶠ v in 𝓝 (0:ℝ),v^2<1:=(show ContinuousAt (fun v:ℝ=>v^2) 0 by fun_prop) (Iio_mem_nhds (show (0:ℝ)^2<1 by norm_num))
 filter_upwards [self_mem_nhdsWithin,n.filter_mono nhdsWithin_le_nhds] with v vn hv
 have R:(1-s v)*(1+s v)=v^2:=by nlinarith [s_sq hv]
 have P:1+s v≠0:=ne_of_gt (by linarith [s_pos hv])
 rw [exchange_square v hv,show 1-s v=v^2/(1+s v) from (eq_div_iff P).mpr R]
 unfold f
 have vv:v≠0:=vn
 field_simp [(s_pos hv).ne',vv,P] <;>ring
/-- Independent original warped DBI/WZ H variation. -/
theorem actual_probe_warp_jet(T v:ℝ)(hv:v^2<1):
 HasDerivAt (fun H=>Probe4.velLag T H v) (T*exchange v/2) 1:=by
 have A:HasDerivAt (fun H:ℝ=>T/H) (-T) 1:=by
   convert (hasDerivAt_const (1:ℝ) T).div (hasDerivAt_id' (1:ℝ)) (by norm_num) using 1 <;>simp [Pi.div_apply]
 have B:HasDerivAt (fun H:ℝ=>1-H*v^2) (-v^2) 1:=by
   simpa using ((hasDerivAt_id' (1:ℝ)).mul_const (v^2)).const_sub 1
 have D:= (B.sqrt (by simpa using (sub_pos.mpr hv).ne')).const_sub 1
 have J:HasDerivAt (fun H:ℝ=>T/H*(1-sqrt (1-H*v^2))) (T*exchange v/2) 1:=by
   apply (A.mul D).congr_deriv
   simp only [mul_one,one_mul,div_one,neg_div,neg_neg]
   rw [actual_exchange v hv]
   change -T*(1-s v)+T*(v^2/(2*s v))=_
   rw [show v^2=1-s v^2 by linarith [s_sq hv]]
   field_simp [(s_pos hv).ne'] <;>ring
 apply J.congr_of_eventuallyEq
 filter_upwards [Ioi_mem_nhds (by norm_num:0<(1:ℝ))] with H hH
 exact (Probe4.lagrangians hH T v).2
def interactionL(gs α r v:ℝ):ℝ:=((2*π)^7*gs^2*α^4/2)*(Probe4.tension3 gs α)^2*(1/(4*π^3*r^4))*exchange v
lemma absolute_match {gs α r:ℝ}(gp:0<gs)(ap:0<α)(rp:0<r)(v:ℝ):
 interactionL gs α r v=Probe4.tension3 gs α*exchange v/2*(d3Charge gs α 1/r^4):=by
 unfold interactionL Probe4.tension3 d3Charge
 push_cast
 field_simp [gp.ne',ap.ne',rp.ne',pi_ne_zero] <;>ring
#print axioms actual_pull
#print axioms actual_source_jet
#print axioms physical_stress_jet
#print axioms actual_RR_pull
#print axioms actual_exchange
#print axioms actual_no_force
#print axioms actual_small_v
#print axioms actual_probe_warp_jet
#print axioms absolute_match
end AdS5CFT4.Moduli.VelocityExchange
