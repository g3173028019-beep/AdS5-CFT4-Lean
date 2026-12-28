import AdS5CFT4.Protected.GlobalScalarCubicExchangeContact
noncomputable section
namespace AdS5CFT4.Protected.GlobalResonantCubic
open Real MeasureTheory
open AdS5CFT4.Moduli.Global (area3 unit3_area)
open AdS5CFT4.Protected.GlobalQuartic
open AdS5CFT4.Protected.GlobalCubicExchange (read2 stateBasis normalAAB true_cubic_transition)
open scoped Interval
def overlap(L a b:ℝ):ℝ:=area3.real Set.univ*(∫x in (0:ℝ)..1,
 AdS5CFT4.Moduli.GlobalKG.volume L x*normalizedMode L a x^2*normalizedMode L b x)
lemma normPos{L a:ℝ}(hL:0<L)(ha:2≤a):0<normFactor L a:=by
 rw [actual_norm_factor hL ha]
 positivity [show 0<a-1 by linarith]
lemma original_density{L a b x:ℝ}(hL:0<L)(ha:3≤a)(hb:2≤b)(hx:0<x)(h1:x<1):
 AdS5CFT4.Moduli.GlobalKG.volume L x*normalizedMode L a x^2*normalizedMode L b x=
 (L^5/2*normFactor L a*sqrt (normFactor L b))*(x*(1-x)^(a+b/2-3)):=by
 have Q:0<1-x:=sub_pos.mpr h1
 have S:((1-x)^(a/2))^2=(1-x)^a:=by rw [←rpow_natCast ((1-x)^(a/2)) 2,←rpow_mul Q.le]; congr 1; norm_num
 have R:(1-x)^(a+b/2-3)=((1-x)^a*(1-x)^(b/2))/(1-x)^3:=by
   rw [rpow_sub Q,rpow_add Q]
   exact congrArg (fun t:ℝ=>((1-x)^a*(1-x)^(b/2))/t) (rpow_natCast (1-x) 3)
 unfold normalizedMode AdS5CFT4.Moduli.GlobalKG.volume
 rw [literal_ground_power (by linarith:2≤a),literal_ground_power hb,mul_pow,sq_sqrt (normPos hL (by linarith:2≤a)).le,S,R]
 field_simp [Q.ne'] <;>ring
theorem actual_overlap{L a b:ℝ}(hL:0<L)(ha:3≤a)(hb:2≤b):
 overlap L a b=π^2*L^5*normFactor L a*sqrt (normFactor L b)/((a+b/2-2)*(a+b/2-1)):=by
 have E:(∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.volume L x*normalizedMode L a x^2*normalizedMode L b x)=
  (L^5/2*normFactor L a*sqrt (normFactor L b))*(∫x in (0:ℝ)..1,x*(1-x)^(a+b/2-3)):=by
   rw [←intervalIntegral.integral_const_mul]
   apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
   intro x hx;exact original_density hL ha hb hx.1 hx.2
 have H:=ground_beta (Δ:=(a+b/2)/2) (by linarith)
 rw [show 2*((a+b/2)/2)-3=a+b/2-3 by ring,show 2*((a+b/2)/2)-2=a+b/2-2 by ring,
  show 2*((a+b/2)/2)-1=a+b/2-1 by ring] at H
 rw [overlap,E,H,unit3_area]
 field_simp [show a+b/2-2≠0 by linarith,show a+b/2-1≠0 by linarith] <;>ring
def V(L a b g:ℝ):ℝ:=g/2*read2 0 1 (normalAAB (stateBasis 2 0))*overlap L a b
theorem actual_transition(L a b g:ℝ):sqrt 2*V L a b g=g*overlap L a b:=by
 rw [V,true_cubic_transition]
 have H:sqrt (2:ℝ)*sqrt 2=2:=by rw [←pow_two,sq_sqrt (by norm_num)]
 calc _=g/2*(sqrt 2*sqrt 2)*overlap L a b:=by ring
      _=_:=by rw [H];ring
theorem nonzero_resonant_square{L a g:ℝ}(hL:0<L)(ha:3≤a):
 (V L a (2*a) g)^2=g^2*L/(64*π^2*(2*a-1)):=by
 rw [V,true_cubic_transition,actual_overlap hL ha (by linarith:2≤2*a)]
 simp only [mul_pow,div_pow]
 rw [sq_sqrt (by norm_num:0≤(2:ℝ)),sq_sqrt (normPos hL (by linarith:2≤2*a)).le,
  actual_norm_factor hL (by linarith:2≤a),actual_norm_factor hL (by linarith:2≤2*a)]
 rw [show a+2*a/2-2=2*a-2 by ring,show a+2*a/2-1=2*a-1 by ring]
 have A : 2*a-1 ≠ 0 := by linarith
 have B : 2*a-2 ≠ 0 := by linarith
 field_simp [hL.ne', pi_ne_zero, A, B, show a-1 ≠ 0 by linarith, show -1+a ≠ 0 by linarith] <;>ring
#print axioms original_density
#print axioms actual_overlap
#print axioms actual_transition
#print axioms nonzero_resonant_square
end AdS5CFT4.Protected.GlobalResonantCubic
