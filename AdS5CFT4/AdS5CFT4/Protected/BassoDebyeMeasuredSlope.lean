import AdS5CFT4.Protected.BassoDebyeResidual
import AdS5CFT4.Protected.BassoFiniteCouplingCF
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.BassoDebye
open Real Filter
open scoped Topology
open AdS5CFT4.Protected.BassoCF (f actual_step fpos f_upper physical_read)
open AdS5CFT4.Perturbative.Basso (slopeLambda)
def v(l:ℝ)(j:ℕ):ℝ:=l^2*f j (l^2)
lemma v_row(l:ℝ)(j:ℕ):v l j=phi l j (v l (j+1)):=by unfold v phi;rw [actual_step j (sq_nonneg l),BassoCF.step,BassoCF.a] <;>ring
lemma vnn(l:ℝ)(j:ℕ):0≤v l j:=mul_nonneg (sq_nonneg l) (fpos j (sq_nonneg l)).le
lemma vup(l:ℝ)(j:ℕ):v l j≤l^2/(2*((j:ℝ)+1)):=by
 have E:=mul_le_mul_of_nonneg_left (f_upper j (sq_nonneg l)) (sq_nonneg l)
 simpa [v,BassoCF.a,div_eq_mul_inv] using E
lemma appup(l:ℝ){x:ℝ}(hx:0<x):app l x≤l^2/(2*x):=by
 have R:=rge l hx.le
 have Q:0<rad l x+x:=by linarith
 have H:h l x=l^2/(rad l x+x):=(eq_div_iff Q.ne').2 (root l x)
 calc app l x≤h l x:=sub_le_self _ (c_nonneg l x)
  _=_:=H
  _≤_:=div_le_div_of_nonneg_left (sq_nonneg l) (by positivity) (by linarith)
lemma phi_nn(l:ℝ){x u:ℝ}(hx:0<x)(hu:0≤u):0≤phi l x u:=by unfold phi;positivity
lemma step_lip(l:ℝ){x u w:ℝ}(hx:0<x)(hu:0≤u)(hw:0≤w):
 |phi l x u-phi l x w|≤l^2/(4*x^2)*|u-w|:=by
 have A:0<2*(x+1)+u:=by positivity
 have B:0<2*(x+1)+w:=by positivity
 have E:phi l x u-phi l x w=l^2*(w-u)/((2*(x+1)+u)*(2*(x+1)+w)):=by unfold phi;field_simp [A.ne',B.ne'];ring
 have M:4*x^2≤(2*(x+1)+u)*(2*(x+1)+w):=by nlinarith [mul_nonneg hx.le hu,mul_nonneg hx.le hw,mul_nonneg hu hw]
 rw [E,abs_div,abs_mul,abs_of_nonneg (sq_nonneg l),abs_of_pos (mul_pos A B),abs_sub_comm]
 calc _≤l^2*|u-w|/(4*x^2):=div_le_div_of_nonneg_left (by positivity) (by positivity) M
  _=_:=by ring
def two(l x u:ℝ):ℝ:=phi l x (phi l (x+1) u)
def den(l x u:ℝ):ℝ:=2*(x+1)*(2*(x+2)+u)+l^2
lemma two_eval(l:ℝ){x u:ℝ}(hx:0<x)(hu:0≤u):two l x u=l^2*(2*(x+2)+u)/den l x u:=by
 have A:0<2*(x+2)+u:=by positivity
 have B:0<den l x u:=by unfold den;positivity
 unfold two phi
 rw [show 2*(x+1+1)+u=2*(x+2)+u by ring]
 field_simp [A.ne',B.ne',show 2*(x+1)+l^2/(2*(x+2)+u)≠0 by positivity] <;> unfold den <;> ring
lemma den_lower(l:ℝ){x u:ℝ}(hx:0<x)(hu:0≤u):4*x^2+l^2≤den l x u:=by unfold den;nlinarith [mul_nonneg hx.le hu]
lemma two_lip(l:ℝ){x u w:ℝ}(hx:0<x)(hu:0≤u)(hw:0≤w):
 |two l x u-two l x w|≤(l^2/(4*x^2+l^2))^2*|u-w|:=by
 have P:0<4*x^2+l^2:=by positivity
 have A:=P.trans_le (den_lower l hx hu);have B:=P.trans_le (den_lower l hx hw)
 have E:two l x u-two l x w=l^4*(u-w)/(den l x u*den l x w):=by
  rw [two_eval l hx hu,two_eval l hx hw];field_simp [A.ne',B.ne'];unfold den;ring
 have M:(4*x^2+l^2)^2≤den l x u*den l x w:=by rw [pow_two];exact mul_le_mul (den_lower l hx hu) (den_lower l hx hw) P.le A.le
 rw [E,abs_div,abs_mul,abs_of_nonneg (by positivity:l^4≥0),abs_of_pos (mul_pos A B)]
 calc _≤l^4*|u-w|/(4*x^2+l^2)^2:=div_le_div_of_nonneg_left (by positivity) (by positivity) M
  _=_:=by field_simp [P.ne'] <;> ring
lemma param_sq{l b x:ℝ}(hl:0≤l)(hb:0≤b)(hx:0<x)(H:l≤b*x):l^2≤b^2*x^2:=by
 simpa [mul_pow] using pow_le_pow_left₀ hl H 2
def q(b:ℝ):ℝ:=b^2/(4+b^2)
def ratio(b:ℝ):ℝ:=(q b)^2
lemma ratio_nn(b:ℝ):0≤ratio b:=sq_nonneg _
lemma ratio_lt(b:ℝ):ratio b<1:=by
 have Q:0<4+b^2:=by positivity
 have A:0≤q b:=by unfold q;positivity
 have B:q b<1:=(div_lt_iff₀ Q).2 (by linarith)
 unfold ratio;nlinarith [mul_pos (show 0<1-q b by linarith) (show 0<1+q b by linarith)]
lemma local_ratio{l b x:ℝ}(hl:0≤l)(hb:0≤b)(hx:0<x)(H:l≤b*x):(l^2/(4*x^2+l^2))^2≤ratio b:=by
 unfold ratio q;apply pow_le_pow_left₀ (by positivity) _ 2
 apply (div_le_div_iff₀ (by positivity) (by positivity)).2
 nlinarith only [param_sq hl hb hx H]
lemma local_double_resid{l b x:ℝ}(hl:0≤l)(hb:0≤b)(hx:1≤x)(H:l≤b*x):
 |app l x-two l x (app l (x+2))|≤(2+b^2/2)/x:=by
 have X:0<x:=by linarith
 have A:=app_nonneg l (show 1≤x+1 by linarith)
 have B:=app_nonneg l (show 1≤x+2 by linarith)
 have D:=phi_nn l (show 0<x+1 by linarith) B
 have U:=exact_residual l (show 1≤x+1 by linarith)
 rw [show x+1+1=x+2 by ring] at U
 have W:l^2/(4*x^2)≤b^2/4:=(div_le_iff₀ (by positivity)).2 (by nlinarith only [param_sq hl hb X H])
 have P:2/(x+1)≤2/x:=div_le_div_of_nonneg_left (by norm_num) X (by linarith)
 have M:(l^2/(4*x^2))*(2/(x+1))≤(b^2/4)*(2/x):=mul_le_mul W P (by positivity) (by positivity)
 unfold two
 calc _≤|app l x-phi l x (app l (x+1))|+|phi l x (app l (x+1))-phi l x (phi l (x+1) (app l (x+2)))|:=abs_sub_le _ _ _
  _≤2/x+l^2/(4*x^2)*(2/(x+1)):=add_le_add (exact_residual l hx) ((step_lip l X A D).trans (mul_le_mul_of_nonneg_left U (by positivity)))
  _≤2/x+(b^2/4)*(2/x):=by linarith only [M]
  _=_:=by ring
def err(l:ℝ)(j:ℕ):ℝ:=|v l j-app l j|
lemma step_error{l b:ℝ}(hl:0≤l)(hb:0≤b){J j:ℕ}(hJ:0<J)(HJ:l≤b*J)(hj:J≤j):
 err l j≤(2+b^2/2)/J+ratio b*err l (j+2):=by
 have X:0<(j:ℝ):=by exact_mod_cast (hJ.trans_le hj)
 have X1:1≤(j:ℝ):=by exact_mod_cast (show 1≤j by omega)
 have Y:(J:ℝ)≤j:=by exact_mod_cast hj
 have L:l≤b*j:=HJ.trans (mul_le_mul_of_nonneg_left Y hb)
 have V: v l j=two l j (v l (j+2)):=by rw [v_row l j,v_row l (j+1)];unfold two;push_cast <;>rfl
 have E:err l j≤|two l j (v l (j+2))-two l j (app l ((j:ℝ)+2))|+|app l j-two l j (app l ((j:ℝ)+2))|:=by
  unfold err;rw [V,abs_sub_comm (app l j) (two l j (app l ((j:ℝ)+2)))]
  exact abs_sub_le _ _ _
 have A:=app_nonneg l (show 1≤(j:ℝ)+2 by linarith)
 have K:|two l j (v l (j+2))-two l j (app l ((j:ℝ)+2))|≤ratio b*err l (j+2):=by
  apply (two_lip l X (vnn l _) A).trans
  unfold err;push_cast
  exact mul_le_mul_of_nonneg_right (local_ratio hl hb X L) (abs_nonneg _)
 have M:(2+b^2/2)/(j:ℝ)≤(2+b^2/2)/J:=div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hJ) Y
 linarith only [E,K,(local_double_resid hl hb X1 L).trans M]
lemma err_bound(l:ℝ){J j:ℕ}(hJ:0<J)(hj:J≤j):err l j≤l^2/(2*(J:ℝ)):=by
 have X:0<(j:ℝ):=by exact_mod_cast (hJ.trans_le hj)
 have X1:1≤(j:ℝ):=by exact_mod_cast (show 1≤j by omega)
 have P:0<(J:ℝ):=by exact_mod_cast hJ
 have Y:(J:ℝ)≤j:=by exact_mod_cast hj
 have U:= (vup l j).trans (div_le_div_of_nonneg_left (sq_nonneg l) (by positivity:0<2*(J:ℝ)) (by linarith))
 have V:= (appup l X).trans (div_le_div_of_nonneg_left (sq_nonneg l) (by positivity:0<2*(J:ℝ)) (by linarith))
 unfold err;apply abs_le.2;constructor <;>linarith [vnn l j,app_nonneg l X1]
theorem uniform_corrected{l b:ℝ}(hl:0≤l)(hb:0≤b){J:ℕ}(hJ:0<J)(HJ:l≤b*J):
 err l J≤((2+b^2/2)/J)/(1-ratio b):=by
 let C:ℝ:=(2+b^2/2)/J
 let R:=ratio b
 let M:=l^2/(2*(J:ℝ))
 have R0:0≤R:=ratio_nn b
 have R1:R<1:=ratio_lt b
 have C0:0≤C:=by unfold C;positivity
 have I(m j:ℕ)(hj:J≤j):err l j≤C/(1-R)+R^m*M:=by
  induction m generalizing j with
  |zero=>simp only [pow_zero,one_mul];have B:=err_bound l hJ hj;have E:0≤C/(1-R):=div_nonneg C0 (sub_nonneg.mpr R1.le);linarith
  |succ m ih=>
   calc _≤C+R*err l (j+2):=step_error hl hb hJ HJ hj
    _≤C+R*(C/(1-R)+R^m*M):=by linarith only [mul_le_mul_of_nonneg_left (ih (j+2) (by omega)) R0]
    _=_:=by rw [pow_succ];field_simp [show 1-R≠0 by linarith] <;>ring
 have T:Tendsto (fun m:ℕ=>C/(1-R)+R^m*M) atTop (𝓝 (C/(1-R))):=by simpa using (tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one R0 R1).mul_const M))
 exact ge_of_tendsto T (Eventually.of_forall (fun m=>I m J le_rfl))
/-- Selected exact QSC small-spin slope, uniform first semiclassical correction. -/
theorem physical_correction{l b:ℝ}(hl:0<l)(hb:0≤b){J:ℕ}(hJ:0<J)(HJ:l≤b*J):
 |1+slopeLambda J (l^2)-(sqrt (1+l^2/(J:ℝ)^2)-l^2/(2*(J:ℝ)*((J:ℝ)^2+l^2)))|≤((2+b^2/2)/(1-ratio b))/(J:ℝ)^2:=by
 have P:0<(J:ℝ):=by exact_mod_cast hJ
 have H:sqrt (1+l^2/(J:ℝ)^2)=rad l J/J:=by
  rw [show (1+l^2/(J:ℝ)^2)=((J:ℝ)^2+l^2)/(J:ℝ)^2 by field_simp [P.ne'] <;>ring,Real.sqrt_div (by positivity),Real.sqrt_sq P.le];rfl
 rw [physical_read hJ (show 0<l^2 by positivity),H]
 have E:1+l^2*f J (l^2)/(J:ℝ)-(rad l J/J-l^2/(2*(J:ℝ)*((J:ℝ)^2+l^2)))=(v l J-app l J)/J:=by unfold v app h c;field_simp [P.ne',show (J:ℝ)^2+l^2≠0 by positivity];ring
 rw [E,abs_div,abs_of_pos P]
 change err l J/J≤_
 calc _≤(((2+b^2/2)/J)/(1-ratio b))/J:=div_le_div_of_nonneg_right (uniform_corrected hl.le hb hJ HJ) P.le
  _=_:=by ring
#print axioms v_row
#print axioms uniform_corrected
#print axioms physical_correction
end AdS5CFT4.Protected.BassoDebye
