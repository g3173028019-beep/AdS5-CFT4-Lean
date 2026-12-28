import AdS5CFT4.Moduli.TenS5ChiralTTGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real
noncomputable section
namespace AdS5CFT4.Moduli.SO5ChiralLiftHodge
open Real
/-- Original SO5 critical metric, T=diag(3a,a×5), 3a^6=1, g=1.
 BHS 1506.01385 Eqs3.36,5.24–26 gives inverse 15-block T∧T,
 inverse 12-block T⁻¹⊗I. Lower scalar coset offdiagonal linear
 block dressed R_ab,c by √(t_c/(t_a t_b)). -/
def D(t:ℝ):ℝ:=1+2*cos t^2
def EA(a t:ℝ):ℝ:=sqrt (sqrt (a*D t))
def EB(a t:ℝ):ℝ:=EA a t/(sqrt 3*a)
def EC(a t:ℝ):ℝ:=sin t/(sqrt a*EA a t)
lemma D_pos(t:ℝ):0<D t:=by unfold D;positivity
lemma EA_pos(a t:ℝ)(ha:0<a):0<EA a t:=by unfold EA D;positivity
lemma actual_EA4(a t:ℝ)(ha:0<a):(EA a t)^4=a*D t:=by
 have h:0≤a*D t:=(mul_pos ha (D_pos t)).le
 unfold EA;rw [show (sqrt (sqrt (a*D t)))^4=((sqrt (sqrt (a*D t)))^2)^2 by ring,Real.sq_sqrt (sqrt_nonneg _),Real.sq_sqrt h]
lemma actual_radial_scales(a t:ℝ)(ha:0<a):
 EA a t^2=sqrt (a*D t) ∧ EB a t^2=sqrt (a*D t)/(3*a^2) ∧ EC a t^2=sin t^2/(a*sqrt (a*D t)):=by
 have E:EA a t^2=sqrt (a*D t):=by unfold EA;rw [Real.sq_sqrt (sqrt_nonneg _)]
 refine ⟨E,?_,?_⟩
 · unfold EB;rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num:0≤(3:ℝ)),E]
 · unfold EC;rw [div_pow,mul_pow,Real.sq_sqrt ha.le,E]
def vol(a t:ℝ):ℝ:=EA a t^5*EB a t*EC a t^4
def wA(a t:ℝ):ℝ:=vol a t/(EA a t^2*EB a t^2*EC a t^2)
def wC(a t:ℝ):ℝ:=vol a t/(EA a t^2*EC a t^4)
def wP(a t:ℝ):ℝ:=vol a t/(EB a t^2*EC a t^4)
def wR(a t:ℝ):ℝ:=vol a t/EC a t^6
/-- Physical form-Hodge weights, standard block orientation identity supplied. -/
lemma actual_core_weights(A B C:ℝ)(ha:0<A)(hb:0<B)(hc:0<C):
 A^5*B*C^4/(A^2*B^2*C^2)=A^3*C^2/B ∧
 A^5*B*C^4/(A^2*C^4)=A^3*B ∧
 A^5*B*C^4/(B^2*C^4)=A^5/B ∧
 A^5*B*C^4/C^6=A^5*B/C^2:=by
 refine ⟨?_,?_,?_,?_⟩ <;>field_simp [ha.ne',hb.ne',hc.ne'] <;>ring
lemma actual_hodge_weights(a t:ℝ)(ha:0<a)(ht:0<sin t):
 wA a t=sqrt 3*sin t^2 ∧ wC a t=D t/sqrt 3 ∧
 wP a t=sqrt 3*a^2*D t ∧ wR a t=a^2*(D t)^2/(sqrt 3*sin t^2):=by
 have ep:=EA_pos a t ha
 have bp:0<EB a t:=by unfold EB;positivity
 have cp:0<EC a t:=by unfold EC;positivity
 have A4:=actual_EA4 a t ha
 have A8:(EA a t)^8=(a*D t)^2:=by rw [show (EA a t)^8=((EA a t)^4)^2 by ring,A4]
 have sqA:(sqrt a)^2=a:=Real.sq_sqrt ha.le
 have sq3:(sqrt (3:ℝ))^2=3:=Real.sq_sqrt (by norm_num)
 have ap:0<sqrt a:=sqrt_pos.2 ha
 have s3:0<sqrt (3:ℝ):=by positivity
 obtain ⟨u,v,w,z⟩:=actual_core_weights (EA a t) (EB a t) (EC a t) ep bp cp
 refine ⟨?_,?_,?_,?_⟩
 · unfold wA vol;rw [u];unfold EB EC;rw [div_pow,mul_pow,sqA];field_simp [ha.ne',ep.ne',s3.ne'] <;>ring
 · unfold wC vol;rw [v];unfold EB;rw [show EA a t^3*(EA a t/(sqrt 3*a))=(EA a t)^4/(sqrt 3*a) by ring,A4];field_simp [ha.ne',s3.ne'] <;>ring
 · unfold wP vol;rw [w];unfold EB;rw [show EA a t^5/(EA a t/(sqrt 3*a))=(EA a t)^4*(sqrt 3*a) by field_simp [ep.ne',ha.ne',s3.ne'] <;>ring,A4];ring
 · unfold wR vol;rw [z];unfold EB EC;rw [div_pow,mul_pow,sqA]
   rw [show EA a t^5*(EA a t/(sqrt 3*a))/(sin t^2/(a*EA a t^2))=(EA a t)^8/(sqrt 3*sin t^2) by field_simp [ep.ne',ha.ne',s3.ne',ht.ne'] <;>ring,A8];ring
def volRatio(a t:ℝ):ℝ:=EB a t*EC a t^4/sin t^4
lemma actual_detone_ratio(a t:ℝ)(ha:0<a)(ht:0<sin t)(hn:3*a^6=1):volRatio a t=((EA a t)^3)⁻¹:=by
 have Q:(sqrt 3*a^3)^2=(1:ℝ)^2:=by rw [mul_pow,Real.sq_sqrt (by norm_num:0≤(3:ℝ)),show (a^3)^2=a^6 by ring,hn];norm_num
 have q:sqrt 3*a^3=1:=(sq_eq_sq₀ (by positivity) (by norm_num)).mp Q
 have C4:(EC a t)^4=sin t^4/(a^2*EA a t^4):=by unfold EC;rw [div_pow,mul_pow,show (sqrt a)^4=a^2 by rw [show (sqrt a)^4=((sqrt a)^2)^2 by ring,Real.sq_sqrt ha.le]]
 calc volRatio a t=1/(sqrt 3*a^3)*(1/(EA a t)^3):=by unfold volRatio;rw [C4];unfold EB;field_simp [ha.ne',(EA_pos a t ha).ne',ht.ne',show sqrt (3:ℝ)≠0 by positivity] <;>ring
                _=_:=by rw [q];ring
lemma actual_BHSwarp(a t:ℝ)(ha:0<a)(ht:0<sin t)(hn:3*a^6=1):volRatio a t^(4/3:ℝ)=(a*D t)⁻¹:=by
 have ep:=EA_pos a t ha
 have E:((EA a t)^3)^(4/3:ℝ)=EA a t^4:=by rw [←Real.rpow_natCast,←Real.rpow_mul ep.le,show ((3:ℕ):ℝ)*(4/3)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
 rw [actual_detone_ratio a t ha ht hn,Real.inv_rpow (pow_nonneg ep.le _) _,E,actual_EA4 a t ha]
lemma actual_SL6_weights(a:ℝ)(ha:0<a):
 sqrt (3*a/(a*a))=sqrt 3/sqrt a ∧
 sqrt (a/((3*a)*a))=1/(sqrt 3*sqrt a) ∧ sqrt (a/(a*a))=1/sqrt a:=by
 refine ⟨?_,?_,?_⟩ <;>apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp <;>
 rw [Real.sq_sqrt (by positivity),div_pow] <;>simp only [mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt (by norm_num:0≤(3:ℝ)),one_pow] <;>field_simp [ha.ne'] <;>ring
/-- Y=(cosθ,sinθ n), Ω=e0∧A−i*5 A. u=i_n A, v=A|S4,
 ṽ=i_n(*5 A)=*4 v. Actual pullback A=s c dθ∧u+s²v,
 dy0=−s dθ and i_y A=s²u. Wedge/ambient pullback rule input. -/
def f(t:ℝ):ℝ:=sin t/sqrt 3
def g(t:ℝ):ℝ:=sqrt 3*sin t^2*cos t/D t
def h(t:ℝ):ℝ:= -sin t^3/D t
def common(a:ℝ):ℝ:=1/(a*sqrt a)
def rawF(a t:ℝ):ℝ:=(sqrt (3*a/(a*a))*sin t*cos t^2+sqrt (a/((3*a)*a))*sin t^3)/(a*D t)
def rawG(a t:ℝ):ℝ:=sqrt (3*a/(a*a))*sin t^2*cos t/(a*D t)
def rawH(a t:ℝ):ℝ:= -sqrt (a/(a*a))*sin t^3/(a*D t)
lemma actual_dressed_profiles(a t:ℝ)(ha:0<a):rawF a t=common a*f t ∧ rawG a t=common a*g t ∧ rawH a t=common a*h t:=by
 obtain ⟨W0,W1,W2⟩:=actual_SL6_weights a ha
 have p:(sqrt a)≠0:=(sqrt_pos.2 ha).ne'
 have S:(sqrt (3:ℝ))^2=3:=Real.sq_sqrt (by norm_num)
 have s3:(sqrt (3:ℝ))≠0:=by positivity
 refine ⟨?_,?_,?_⟩
 · unfold rawF common f;rw [W0,W1]
   have A:sqrt (3:ℝ)*sqrt 3=3:=Real.mul_self_sqrt (by norm_num)
   have E:(sqrt 3/sqrt a*sin t*cos t^2+1/(sqrt 3*sqrt a)*sin t^3)=sin t*(3*cos t^2+sin t^2)/(sqrt 3*sqrt a):=by field_simp [p,s3] <;>linear_combination (sin t*cos t^2)*A
   rw [E,show 3*cos t^2+sin t^2=D t by unfold D;linarith [sin_sq_add_cos_sq t]]
   field_simp [ha.ne',p,s3,(D_pos t).ne'] <;>ring
 · unfold rawG common g;rw [W0];field_simp [ha.ne',p,(D_pos t).ne'] <;>ring
 · unfold rawH common h;rw [W2];field_simp [ha.ne',p,(D_pos t).ne'] <;>ring
#print axioms actual_radial_scales
#print axioms actual_hodge_weights
#print axioms actual_BHSwarp
#print axioms actual_SL6_weights
#print axioms actual_dressed_profiles
end AdS5CFT4.Moduli.SO5ChiralLiftHodge
