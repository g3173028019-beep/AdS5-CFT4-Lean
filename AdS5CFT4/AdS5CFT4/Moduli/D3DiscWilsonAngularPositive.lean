import AdS5CFT4.Moduli.D3DiscWilsonAngularHessian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.D3DiscWilsonAngular
open Real Set MeasureTheory
open scoped Interval
/-- Actual cyclic x-momentum branch of hep-th/0612139v3 Eq4.14:
f=H^-1=u²(u²+1). -/
def f(u:ℝ):ℝ:=u^2*(u^2+1)
def turn(m u:ℝ):ℝ:=sqrt (f m)/(sqrt (f u)*sqrt (f u-f m))
lemma f_diff(m u:ℝ):f u-f m=(u^2-m^2)*(u^2+m^2+1):=by unfold f;ring
lemma f_pos {u:ℝ}(hu:0<u):0<f u:=by unfold f;positivity
lemma diff_pos {m u:ℝ}(hm:0<m)(hu:m<u):0<f u-f m:=by rw [f_diff];exact mul_pos (by nlinarith) (by positivity)
lemma turn_sq {m u:ℝ}(hm:0<m)(hu:m<u):(turn m u)^2=f m/(f u*(f u-f m)):=by
  unfold turn;rw [div_pow,mul_pow,sq_sqrt (f_pos hm).le,sq_sqrt (f_pos (hm.trans hu)).le,sq_sqrt (diff_pos hm hu).le]
theorem actual_turn_density {m u:ℝ}(hm:0<m)(hu:m<u):(S u (turn m u))^2=f u/(f u-f m):=by
  unfold S; rw [sq_sqrt (by unfold B;positivity),B,turn_sq hm hu]
  have fp:=f_pos (hm.trans hu);have dp:=diff_pos hm hu
  unfold f at *
  field_simp [fp.ne',dp.ne',show u^2+1≠0 by positivity,show u≠0 from (hm.trans hu).ne'] <;>ring
/-- Smooth auxiliary chart, not dynamic Liouville coordinate. -/
def rad(m t:ℝ):ℝ:=sqrt (m^2+tan t^2)
def ker(m t:ℝ):ℝ:=1/(sqrt (1+m^2*cos t^2)*sqrt (1+2*m^2*cos t^2))
lemma actual_sec(t:ℝ)(hc:cos t≠0):1/cos t^2=1+tan t^2:=by
  rw [Real.tan_eq_sin_div_cos];field_simp [hc] <;> nlinarith [Real.sin_sq_add_cos_sq t]
lemma actual_rad_jet {m t:ℝ}(hm:0<m)(hc:cos t≠0):HasDerivAt (rad m) (tan t/(rad m t*cos t^2)) t:=by
  apply (((((hasDerivAt_tan hc).fun_pow 2).const_add (m^2)).sqrt (by positivity))).congr_deriv
  unfold rad;norm_num;field_simp [hc,show sqrt (m^2+tan t^2)≠0 by positivity] <;>ring
theorem actual_short_chart {m t:ℝ}(hm:0<m)(ht:0<t)(hT:t<Real.pi/2):
    r (rad m t) (turn m (rad m t))*(tan t/(rad m t*cos t^2))=ker m t:=by
  let u:=rad m t
  have tp:=tan_pos_of_pos_of_lt_pi_div_two ht hT
  have cp:0<cos t:=cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hT⟩
  have us:u^2=m^2+tan t^2:=sq_sqrt (by positivity)
  have un:0≤u:=sqrt_nonneg _
  have um:m<u:=by by_contra! h; nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤m+u by positivity),sq_pos_of_pos tp]
  have up:=hm.trans um
  have s0:0<S u (turn m u):=by unfold S B;positivity
  have csec:(1+tan t^2)*cos t^2=1:=by rw [←actual_sec t cp.ne'];field_simp [cp.ne']
  have E1:(u^2+1)*cos t^2=1+m^2*cos t^2:=by rw [us];linear_combination csec
  have E2:(u^2+m^2+1)*cos t^2=1+2*m^2*cos t^2:=by rw [us];linear_combination csec
  change r u (turn m u)*(tan t/(u*cos t^2))=ker m t
  apply (sq_eq_sq₀ (by unfold r;positivity) (by unfold ker;positivity)).mp
  calc
    _=f u/(f u-f m)/(u^2+1)^2*(tan t^2/(u^2*cos t^4)):=by
      unfold r;rw [mul_pow,div_pow,actual_turn_density hm um,div_pow,mul_pow];ring
    _=1/((u^2+1)*(u^2+m^2+1)*cos t^4):=by
      rw [f_diff,show u^2-m^2=tan t^2 by rw [us];ring]
      unfold f;field_simp [up.ne',cp.ne',tp.ne',show u^2+1≠0 by positivity,show u^2+m^2+1≠0 by positivity] <;>ring
    _=_:=by
      rw [show (u^2+1)*(u^2+m^2+1)*cos t^4=((u^2+1)*cos t^2)*((u^2+m^2+1)*cos t^2) by ring,E1,E2]
      unfold ker;rw [div_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)];norm_num
theorem actual_chart_inverse {m u:ℝ}(hm:0<m)(hu:m<u):
    0<arctan (sqrt (u^2-m^2)) ∧ arctan (sqrt (u^2-m^2))<Real.pi/2 ∧
    rad m (arctan (sqrt (u^2-m^2)))=u:=by
  have d:0<u^2-m^2:=by nlinarith
  refine ⟨Real.arctan_pos.mpr (sqrt_pos.mpr d),Real.arctan_lt_pi_div_two _,?_⟩
  unfold rad;rw [tan_arctan,sq_sqrt d.le,show m^2+(u^2-m^2)=u^2 by ring,sqrt_sq (hm.trans hu).le]
lemma ker_cont(m:ℝ):Continuous (ker m):=by
  have c1:Continuous (fun t:ℝ=>sqrt (1+m^2*cos t^2)):=by fun_prop
  have c2:Continuous (fun t:ℝ=>sqrt (1+2*m^2*cos t^2)):=by fun_prop
  have c0:Continuous (fun _ :ℝ=>(1:ℝ)):=continuous_const
  have nz(t:ℝ):sqrt (1+m^2*cos t^2)*sqrt (1+2*m^2*cos t^2)≠0:=by positivity
  exact c0.div (c1.mul c2) nz
lemma ker_le(m t:ℝ):ker m t≤1:=by
  have h:1≤sqrt (1+m^2*cos t^2):=by simpa only [sqrt_one] using sqrt_le_sqrt (show (1:ℝ)≤1+m^2*cos t^2 from le_add_of_nonneg_right (by positivity))
  have h2:1≤sqrt (1+2*m^2*cos t^2):=by simpa only [sqrt_one] using sqrt_le_sqrt (show (1:ℝ)≤1+2*m^2*cos t^2 from le_add_of_nonneg_right (by positivity))
  have den:0<sqrt (1+m^2*cos t^2)*sqrt (1+2*m^2*cos t^2):=by positivity
  change 1/(sqrt (1+m^2*cos t^2)*sqrt (1+2*m^2*cos t^2))≤1
  exact (div_le_iff₀ den).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h2)])
def Z(m:ℝ):ℝ:=∫t in (0:ℝ)..Real.pi/2,ker m t
theorem actual_short_length {m:ℝ}(hm:0<m):0<Z m ∧ Z m<Real.pi/2:=by
  have hp:0<Real.pi/2:=by positivity
  have C0:ContinuousOn (ker m) (Icc 0 (Real.pi/2)):=(ker_cont m).continuousOn
  unfold Z
  constructor
  · have H:(∫t in (0:ℝ)..Real.pi/2,(0:ℝ))<∫t in (0:ℝ)..Real.pi/2,ker m t:=by
      apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hp continuousOn_const C0
      · intro t ht;unfold ker;positivity
      · exact ⟨0,⟨le_rfl,hp.le⟩,by unfold ker;positivity⟩
    simpa using H
  · have H:(∫t in (0:ℝ)..Real.pi/2,ker m t)<∫t in (0:ℝ)..Real.pi/2,(1:ℝ):=by
      apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hp C0 continuousOn_const
      · intro t ht;exact ker_le m t
      · refine ⟨0,⟨le_rfl,hp.le⟩,?_⟩
        have hs:1/(sqrt (1+m^2)*sqrt (1+2*m^2))<1:=by
          have h:1<sqrt (1+m^2):=by simpa only [sqrt_one] using sqrt_lt_sqrt (by norm_num:0≤(1:ℝ)) (show (1:ℝ)<1+m^2 by nlinarith)
          have h2:1<sqrt (1+2*m^2):=by simpa only [sqrt_one] using sqrt_lt_sqrt (by norm_num:0≤(1:ℝ)) (show (1:ℝ)<1+2*m^2 by nlinarith)
          have den:0<sqrt (1+m^2)*sqrt (1+2*m^2):=by positivity
          exact (div_lt_iff₀ den).2 (by nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr h2)])
        simpa only [ker,cos_zero,one_pow,mul_one] using hs
    simpa using H
theorem actual_pullback(u x a b:ℝ)(hu:0<u):
    (p u x*(r u x*b)^2-r u x*a^2)/r u x=b^2-a^2 ∧ 0<q u x/r u x:=by
  obtain ⟨hp,hr,hq,H⟩:=actual_weights u x hu
  constructor
  · calc
      _=p u x*r u x*b^2-a^2:=by field_simp [hr.ne'] <;>ring
      _=_:=by rw [H];ring
  · positivity
/-- Exact completed square for any k>1 with kT<π/2, smooth even DN
or odd DD; UV fixed endpoint. -/
def edge(k:ℝ)(phi:ℝ→ℝ)(t:ℝ):ℝ:=k*tan (k*t)*phi t^2
def edgeD(k:ℝ)(phi dphi:ℝ→ℝ)(t:ℝ):ℝ:=k^2/cos (k*t)^2*phi t^2+2*k*tan (k*t)*phi t*dphi t
def sqTerm(k:ℝ)(phi dphi:ℝ→ℝ)(t:ℝ):ℝ:=(dphi t+k*tan (k*t)*phi t)^2
lemma edge_jet {k t:ℝ}{phi dphi:ℝ→ℝ}(h:HasDerivAt phi (dphi t) t)(hc:cos (k*t)≠0):
    HasDerivAt (edge k phi) (edgeD k phi dphi t) t:=by
  have j0:HasDerivAt (fun s:ℝ=>k*s) k t:=by simpa only [mul_one] using (hasDerivAt_id' t).const_mul k
  have J:HasDerivAt (fun s:ℝ=>tan (k*s)) ((1/cos (k*t)^2)*k) t:=(hasDerivAt_tan hc).comp t j0
  apply ((J.const_mul k).mul (h.fun_pow 2)).congr_deriv
  unfold edgeD;norm_num <;>ring
lemma square_identity(k t:ℝ)(phi dphi:ℝ→ℝ)(hc:cos (k*t)≠0):
    dphi t^2-phi t^2=sqTerm k phi dphi t-edgeD k phi dphi t+(k^2-1)*phi t^2:=by
  unfold sqTerm edgeD
  rw [show k^2/cos (k*t)^2=k^2*(1/cos (k*t)^2) by ring,actual_sec _ hc]
  ring
theorem actual_quadratic_lower {k T:ℝ}(hk:0<k)(hT:0<T)(hsmall:k*T<Real.pi/2)
    (phi dphi:ℝ→ℝ)(hp:ContinuousOn phi (Icc 0 T))(hd:ContinuousOn dphi (Icc 0 T))
    (jet:∀t∈Icc 0 T,HasDerivAt phi (dphi t) t)(uv:phi T=0):
    (k^2-1)*(∫t in (0:ℝ)..T,phi t^2)≤∫t in (0:ℝ)..T,dphi t^2-phi t^2:=by
  have C0(t:ℝ)(ht:t∈Icc 0 T):cos (k*t)≠0:=(cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos,mul_nonneg hk.le ht.1],(mul_le_mul_of_nonneg_left ht.2 hk.le).trans_lt hsmall⟩).ne'
  have htan:ContinuousOn (fun t=>tan (k*t)) (Icc 0 T):=continuousOn_tan.comp (by fun_prop) (fun t ht=>C0 t ht)
  have cCos:ContinuousOn (fun t:ℝ=>cos (k*t)^2) (Icc 0 T):=by fun_prop
  have cK:ContinuousOn (fun _ :ℝ=> k^2) (Icc 0 T):=continuousOn_const
  have hn(t:ℝ)(ht:t∈Icc 0 T):cos (k*t)^2≠0:=pow_ne_zero 2 (C0 t ht)
  have hsec:ContinuousOn (fun t=>k^2/cos (k*t)^2) (Icc 0 T):=cK.div cCos hn
  have hE:ContinuousOn (edge k phi) (Icc 0 T):=(htan.const_mul k).mul (hp.pow 2)
  have hD:ContinuousOn (edgeD k phi dphi) (Icc 0 T):=(hsec.mul (hp.pow 2)).add (((htan.const_mul (2*k)).mul hp).mul hd)
  have hG:ContinuousOn (sqTerm k phi dphi) (Icc 0 T):=(hd.add ((htan.const_mul k).mul hp)).pow 2
  have hP:IntervalIntegrable (fun t=>(k^2-1)*phi t^2) volume 0 T:=((hp.pow 2).const_mul (k^2-1)).intervalIntegrable_of_Icc hT.le
  have E:(∫t in (0:ℝ)..T,edgeD k phi dphi t)=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hE (fun t ht=>edge_jet (jet t (Ioo_subset_Icc_self ht)) (C0 t (Ioo_subset_Icc_self ht))) (hD.intervalIntegrable_of_Icc hT.le)]
    simp [edge,uv]
  have I:(∫t in (0:ℝ)..T,dphi t^2-phi t^2)=∫t in (0:ℝ)..T,sqTerm k phi dphi t-edgeD k phi dphi t+(k^2-1)*phi t^2:=by
    apply intervalIntegral.integral_congr_Ioo_of_le hT.le
    intro t ht;exact square_identity k t phi dphi (C0 t (Ioo_subset_Icc_self ht))
  have hgI:IntervalIntegrable (fun t=>sqTerm k phi dphi t-edgeD k phi dphi t) volume 0 T:=(hG.sub hD).intervalIntegrable_of_Icc hT.le
  have J:(∫t in (0:ℝ)..T,sqTerm k phi dphi t-edgeD k phi dphi t+(k^2-1)*phi t^2)=(∫t in (0:ℝ)..T,sqTerm k phi dphi t-edgeD k phi dphi t)+(∫t in (0:ℝ)..T,(k^2-1)*phi t^2):=intervalIntegral.integral_add hgI hP
  have J2:(∫t in (0:ℝ)..T,sqTerm k phi dphi t-edgeD k phi dphi t)=(∫t in (0:ℝ)..T,sqTerm k phi dphi t)-(∫t in (0:ℝ)..T,edgeD k phi dphi t):=intervalIntegral.integral_sub (hG.intervalIntegrable_of_Icc hT.le) (hD.intervalIntegrable_of_Icc hT.le)
  rw [I,J,J2,E,sub_zero,intervalIntegral.integral_const_mul]
  have H:0≤∫t in (0:ℝ)..T,sqTerm k phi dphi t:=intervalIntegral.integral_nonneg hT.le (fun t ht=>sq_nonneg _)
  linarith
/-- Regular selected angular eigenmode energy identity is standard
Sturm–Liouville integration by parts with original UV fixed and regular turning boundary. -/
theorem actual_regular_mode_positive {m omega2 norm:ℝ}(hm:0<m)(hN:0<norm)
    (phi dphi:ℝ→ℝ)(hp:ContinuousOn phi (Icc 0 (Z m)))(hd:ContinuousOn dphi (Icc 0 (Z m)))
    (jet:∀t∈Icc 0 (Z m),HasDerivAt phi (dphi t) t)(uv:phi (Z m)=0)
    (nonzero:∃t∈Icc 0 (Z m),phi t≠0)
    (energy:omega2*norm=(∫t in (0:ℝ)..Z m,dphi t^2-phi t^2)):0<omega2:=by
  obtain ⟨T0,T1⟩:=actual_short_length hm
  let k:ℝ:=(Real.pi/(2*Z m)+1)/2
  have K1:1<k:=by
    have h:1<Real.pi/(2*Z m):=(lt_div_iff₀ (by positivity)).2 (by linarith)
    unfold k;linarith
  have E:k*Z m=(Real.pi/2+Z m)/2:=by unfold k;field_simp [T0.ne'] <;>ring
  have small:k*Z m<Real.pi/2:=by rw [E];linarith
  have Q:=actual_quadratic_lower (show 0<k by linarith) T0 small phi dphi hp hd jet uv
  have pos:(0:ℝ)<∫t in (0:ℝ)..Z m,phi t^2:=by
    have H:(∫t in (0:ℝ)..Z m,(0:ℝ))<∫t in (0:ℝ)..Z m,phi t^2:=by
      apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt T0 continuousOn_const (hp.pow 2)
      · intro t ht;exact sq_nonneg _
      · obtain ⟨t,ht,hz⟩:=nonzero;exact ⟨t,ht,sq_pos_of_ne_zero hz⟩
    simpa using H
  have positive:0<(k^2-1)*(∫t in (0:ℝ)..Z m,phi t^2):=mul_pos (by nlinarith) pos
  rw [←energy] at Q
  by_contra! H
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg H hN.le)) (positive.trans_le Q)
#print axioms actual_turn_density
#print axioms actual_rad_jet
#print axioms actual_short_chart
#print axioms actual_chart_inverse
#print axioms actual_short_length
#print axioms actual_pullback
#print axioms actual_quadratic_lower
#print axioms actual_regular_mode_positive
end AdS5CFT4.Moduli.D3DiscWilsonAngular
