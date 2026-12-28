import AdS5CFT4.Gauge.BosonStarGeometry
import AdS5CFT4.Protected.GlobalCoulombUnequal
noncomputable section
namespace AdS5CFT4.Protected.GlobalGravityUnequal
open Real MeasureTheory
open AdS5CFT4.Protected.GlobalCoulomb
open AdS5CFT4.Gauge.BosonStar (temp rad sphere)
open scoped Interval
theorem actual_einstein_rows(m mr d1 d2 F2 r:ℝ)(hr:r≠0):
 let f:=1+r^2-m/r^2
 let f1:=2*r-mr/r^2+2*m/r^3
 (temp f f1 F2 d1 d2 r-rad f f1 F2 d1 d2 r-3*sphere f f1 d1 r)/2-6= -3*mr/(2*r^3) ∧
 rad f f1 F2 d1 d2 r-temp f f1 F2 d1 d2 r= -3*f*d1/r:=by
 dsimp
 constructor <;> simp only [rad,temp,sphere] <;> field_simp [hr] <;>ring
lemma actual_ground_stress(a r p:ℝ)(f:ℝ)(hf:f=1+r^2)(hp:f≠0):
 ((a^2/f)+f*(a*r/f)^2+a*(a-4))*p=2*a*(a-2)*p ∧
 ((a^2/f)+f*(a*r/f)^2-a*(a-4))*p=4*a*p:=by
 subst f
 constructor <;> field_simp [hp] <;>ring
def weight(n:ℕ):ℝ:=n+3
def amp(n:ℕ):ℝ:=(weight n-1)/angularArea
def mass(κ:ℝ)(n:ℕ)(x:ℝ):ℝ:=2*κ*weight n/(3*angularArea)*flux n x
def redshift(κ:ℝ)(n:ℕ)(x:ℝ):ℝ:=κ*weight n*amp n/3*(1-x)^(n+3)
theorem mass_jet(κ:ℝ)(n:ℕ)(x:ℝ):HasDerivAt (mass κ n) (2*κ*weight n/(3*angularArea)*rho n x) x:=by exact (actual_flux_derivative n x).const_mul _
theorem redshift_jet(κ:ℝ)(n:ℕ)(x:ℝ):HasDerivAt (redshift κ n) (-(κ*(weight n)^2*amp n/3)*(1-x)^(n+2)) x:=by
 have D:HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;> first | rfl | norm_num
 convert ((D.pow (n+3)).const_mul (κ*weight n*amp n/3)) using 1
 · funext t;rfl
 · simp only [weight,Nat.cast_add,Nat.cast_ofNat,show n+3-1=n+2 by omega];ring
theorem mass_endpoints(κ:ℝ)(n:ℕ):mass κ n 0=0∧mass κ n 1=2*κ*weight n/(3*angularArea)∧redshift κ n 1=0:=by
 simp [mass,redshift,flux,Nat.succ_ne_zero,show n+3≠0 by omega]
theorem rayleigh_contract(b μ d P x:ℝ)(hx:0<x)(h1:x<1):
 let f:ℝ:=1/(1-x)
 let D:ℝ:= -μ*(1-x)/x
 let p1:=2*angularArea*x^2*(D-f*d)
 let w1:=angularArea*x/(2*(1-x)^3)*(d/f-D/f^2)
 let u1:= -angularArea*x/(2*(1-x)^3)*b*(b-4)*d
 p1*(b^2/(4*(1-x)^2)*P)+u1*P-b^2*w1*P=
 -angularArea*b^2*μ*P/(2*(1-x))-angularArea*b*(b-2)*x*d*P/(1-x)^3:=by
 dsimp
 field_simp [hx.ne',show 1-x≠0 by linarith] <;>ring
lemma measure_mass(n m:ℕ): (∫x in (0:ℝ)..1,(1-x)^(m+2)*flux n x)=((n:ℝ)+1)*(n+2)/(((m:ℝ)+3)*(n+m+4)*(n+m+5)):=by
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>crossAux_deriv (m+2) n x) (by apply Continuous.intervalIntegrable;unfold flux;fun_prop)]
 unfold crossAux
 simp only [sub_self,zero_pow (by omega:m+2+1≠0),zero_pow (by omega:m+2+n+2≠0),zero_pow (by omega:m+2+n+3≠0),mul_zero,zero_div,neg_zero,zero_sub,sub_zero,one_pow,mul_one]
 push_cast
 field_simp [show (m:ℝ)+3≠0 by positivity,show (m:ℝ)+2+1≠0 by positivity,show (m:ℝ)+2+n+2≠0 by positivity,show (m:ℝ)+2+n+3≠0 by positivity,show (n:ℝ)+m+4≠0 by positivity,show (n:ℝ)+m+5≠0 by positivity] <;>ring
lemma beta_nat(j:ℕ): (∫x in (0:ℝ)..1,x*(1-x)^j)=1/(((j:ℝ)+1)*(j+2)):=by
 let P:ℝ→ℝ:=fun x=> -((1-x)^(j+1))/((j:ℝ)+1)+(1-x)^(j+2)/((j:ℝ)+2)
 have D(x:ℝ):HasDerivAt P (x*(1-x)^j) x:=by
   have H:HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;> first | rfl | norm_num
   convert (((H.pow (j+1)).neg.div_const ((j:ℝ)+1)).add ((H.pow (j+2)).div_const ((j:ℝ)+2))) using 1
   simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,show j+2-1=j+1 by omega,Nat.add_sub_cancel,neg_mul,mul_neg,one_mul,neg_neg]
   rw [pow_succ (1-x) j]
   field_simp [show (j:ℝ)+1≠0 by positivity,show (j:ℝ)+2≠0 by positivity] <;>ring
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>D x) (by apply Continuous.intervalIntegrable;fun_prop)]
 simp only [P,sub_self,zero_pow (by omega:j+1≠0),zero_pow (by omega:j+2≠0),zero_div,neg_zero,zero_add,sub_zero,one_pow]
 field_simp [show (j:ℝ)+1≠0 by positivity,show (j:ℝ)+2≠0 by positivity] <;>ring
def massTerm(κ:ℝ)(n m:ℕ):ℝ:= -angularArea*(weight m)^2*amp m/2*(∫x in (0:ℝ)..1,mass κ n x*(1-x)^(m+2))
def lapseTerm(κ:ℝ)(n m:ℕ):ℝ:= -angularArea*weight m*(weight m-2)*amp m*(∫x in (0:ℝ)..1,x*redshift κ n x*(1-x)^m)
def binding(κ:ℝ)(n m:ℕ):ℝ:=massTerm κ n m+lapseTerm κ n m
theorem actual_binding(κ:ℝ)(n m:ℕ):binding κ n m= -κ/(3*angularArea)*(weight n*weight m*(weight n-1)*(weight m-1)*(weight n+weight m-4))/((weight n+weight m-2)*(weight n+weight m-1)):=by
 have J:(∫x in (0:ℝ)..1,mass κ n x*(1-x)^(m+2))=2*κ*weight n/(3*angularArea)*(∫x in (0:ℝ)..1,(1-x)^(m+2)*flux n x):=by
   rw [←intervalIntegral.integral_const_mul]
   apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
   intro x _;unfold mass;ring
 have K:(∫x in (0:ℝ)..1,x*redshift κ n x*(1-x)^m)=κ*weight n*amp n/3*(∫x in (0:ℝ)..1,x*(1-x)^(n+m+3)):=by
   rw [←intervalIntegral.integral_const_mul]
   apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
   intro x _;unfold redshift
   dsimp only
   rw [show n+m+3=n+3+m by omega,pow_add];ring
 rw [binding,massTerm,lapseTerm,J,K,measure_mass,beta_nat]
 unfold amp weight
 push_cast
 have H:0<(n:ℝ)+m+4:=by positivity
 have J0:0<(n:ℝ)+m+5:=by positivity
 have K0:0<(n:ℝ)+3+((m:ℝ)+3)-2:=by linarith [show 0≤(n:ℝ) by positivity,show 0≤(m:ℝ) by positivity]
 have K1:0<(n:ℝ)+3+((m:ℝ)+3)-1:=by linarith [show 0≤(n:ℝ) by positivity,show 0≤(m:ℝ) by positivity]
 field_simp [area_pos.ne',show (m:ℝ)+3≠0 by positivity,H.ne',J0.ne',K0.ne',K1.ne'] <;>ring
theorem reciprocal_binding(κ:ℝ)(n m:ℕ):binding κ n m=binding κ m n:=by
 rw [actual_binding,actual_binding]
 ring
#print axioms actual_einstein_rows
#print axioms mass_jet
#print axioms rayleigh_contract
#print axioms actual_binding
#print axioms reciprocal_binding
end AdS5CFT4.Protected.GlobalGravityUnequal
