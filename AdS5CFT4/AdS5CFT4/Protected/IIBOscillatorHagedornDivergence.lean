import AdS5CFT4.Protected.IIBOscillatorHagedornPhysical
noncomputable section
namespace AdS5CFT4.Protected.IIBOscillatorHagedorn
open Real Filter Set
open scoped Topology
lemma bound_from_closed(C:ChiralCount)(b:ℝ)(H:Summable (closed C b))(n:ℕ):
 C.a n≤(1+∑'j,closed C b j)*exp ((b/2)*sqrt (n:ℝ)):=by
 let x:=C.a n*exp (-(b/2)*sqrt (n:ℝ))
 have J:x^2=closed C b n:=by unfold x closed;rw [mul_pow,←exp_nat_mul];congr 2;push_cast;ring
 have E:=H.le_tsum n (fun j _=>closed_nonneg C b j)
 have K:x≤1+∑'j,closed C b j:=by nlinarith [sq_nonneg (x-1/2),E,J]
 have L:=mul_le_mul_of_nonneg_right K (exp_pos ((b/2)*sqrt (n:ℝ))).le
 unfold x at L;rw [mul_assoc,←exp_add,show -(b/2)*sqrt (n:ℝ)+(b/2)*sqrt (n:ℝ)=0 by ring,exp_zero,mul_one] at L
 exact L
lemma square_bound(r t d:ℝ)(ht:0<t)(hd:d<1)(n:ℕ):
 r*sqrt (n:ℝ)-t*(n:ℝ)≤r^2/(4*(1-d)*t)-d*t*(n:ℝ):=by
 have P:0<4*(1-d)*t:=by positivity
 have X:(sqrt (n:ℝ))^2=n:=sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
 have J: (2*(1-d)*t*sqrt (n:ℝ)-r)^2=4*(1-d)^2*t^2*(n:ℝ)-4*(1-d)*t*r*sqrt (n:ℝ)+r^2:=by
  rw [show (2*(1-d)*t*sqrt (n:ℝ)-r)^2=(2*(1-d)*t)^2*(sqrt (n:ℝ))^2-2*(2*(1-d)*t*sqrt (n:ℝ))*r+r^2 by ring,X];ring
 have K: (r*sqrt (n:ℝ)-(1-d)*t*(n:ℝ))*(4*(1-d)*t)≤r^2:=by
  linarith only [show 0≤4*(1-d)^2*t^2*(n:ℝ)-4*(1-d)*t*r*sqrt (n:ℝ)+r^2 by rw [←J];positivity,show (r*sqrt (n:ℝ)-(1-d)*t*(n:ℝ))*(4*(1-d)*t)=4*(1-d)*t*r*sqrt (n:ℝ)-4*(1-d)^2*t^2*(n:ℝ) by ring]
 have E:=(le_div_iff₀ P).2 K
 linarith [show r*sqrt (n:ℝ)-(1-d)*t*(n:ℝ)=r*sqrt (n:ℝ)-t*(n:ℝ)+d*t*(n:ℝ) by ring]

lemma log_upper(C:ChiralCount)(K r d t:ℝ)(hK:0<K)(hD:0<d)(hd:d<1)(ht:0<t)
 (H:∀n,C.a n≤K*exp (r*sqrt (n:ℝ))):
 logZ t≤log K+r^2/(4*(1-d)*t)-log (1-exp (-d*t)):=by
 have D:0<1-exp (-d*t):=sub_pos.mpr (exp_lt_one_iff.2 (by linarith [mul_pos hD ht]))
 let E:=r^2/(4*(1-d)*t)
 have S:=((hasSum_geometric_of_lt_one (exp_pos (-d*t)).le (sub_pos.mp D)).mul_left (K*exp E))
 have B(n:ℕ):C.a n*exp (-t*(n:ℝ))≤K*exp E*(exp (-d*t))^n:=by
  calc _≤K*exp (r*sqrt (n:ℝ))*exp (-t*(n:ℝ)):=mul_le_mul_of_nonneg_right (H n) (exp_pos _).le
       _=K*exp (r*sqrt (n:ℝ)-t*(n:ℝ)):=by rw [mul_assoc,←exp_add];ring_nf
       _≤K*exp (E-d*t*(n:ℝ)):=mul_le_mul_of_nonneg_left (exp_le_exp.2 (square_bound r t d ht hd n)) hK.le
       _=_:=by rw [←Real.exp_nat_mul,show E-d*t*(n:ℝ)=E+(n:ℝ)*(-d*t) by ring,exp_add] <;>ring
 have Z:exp (logZ t)≤K*exp E*(1-exp (-d*t))⁻¹:=by
  rw [←(C.trace t ht).tsum_eq,←S.tsum_eq]
  exact (C.trace t ht).summable.tsum_le_tsum B S.summable
 have L:=Real.log_le_log (exp_pos (logZ t)) Z
 rw [log_exp,log_mul (mul_pos hK (exp_pos _)).ne' (inv_pos.2 D).ne',log_mul hK.ne' (exp_ne_zero _),log_exp,log_inv] at L
 simpa [E,sub_eq_add_neg] using L
lemma denominator_lower(d t:ℝ)(hd:0<d)(ht:0<t)(hdt:d*t≤1):d*t/2≤1-exp (-d*t):=by
 have X:0<d*t:=mul_pos hd ht
 have E:0<1+d*t:=by linarith
 have J:exp (-d*t)≤(1+d*t)⁻¹:=by
  rw [show -d*t= -(d*t) by ring,exp_neg]
  exact (inv_le_inv₀ (exp_pos _) E).2 (by simpa only [add_comm] using add_one_le_exp (d*t))
 calc d*t/2≤d*t/(1+d*t):=by apply (div_le_div_iff₀ (by norm_num) E).2;nlinarith [mul_le_mul_of_nonneg_left hdt X.le]
      _=1-(1+d*t)⁻¹:=by field_simp [E.ne'];ring
      _≤_:=by linarith
lemma log_scaling_limit(d:ℝ)(hd:0<d):Tendsto (fun t:ℝ=>t*log (d*t/2)) (𝓝[>] 0) (𝓝 0):=by
 have T:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
 have L:Tendsto (fun t:ℝ=>t*log t) (𝓝[>] 0) (𝓝 0):=by simpa [Real.rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
 have J:=(T.mul_const (log (d/2))).add L
 simp only [zero_mul,zero_add] at J
 apply J.congr'
 filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
 rw [show d*t/2=(d/2)*t by ring,log_mul (by positivity: d/2≠0) (show t≠0 from ne_of_gt ht)];ring

#print axioms log_upper
#print axioms denominator_lower
#print axioms log_scaling_limit
end AdS5CFT4.Protected.IIBOscillatorHagedorn
