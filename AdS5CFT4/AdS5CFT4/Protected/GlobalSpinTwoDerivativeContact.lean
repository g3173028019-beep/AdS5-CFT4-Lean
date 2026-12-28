import AdS5CFT4.Protected.GlobalContactFockAnnihilation
import AdS5CFT4.Protected.IndependentLightGaussianQuadratic
import AdS5CFT4.Moduli.GlobalKGNorm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
noncomputable section
namespace AdS5CFT4.Protected.GlobalSpinTwoContact
open AdS5CFT4.Protected.GlobalContactSpin AdS5CFT4.Protected
open Real Complex Finset MvPolynomial MeasureTheory
open scoped Classical ComplexConjugate Interval
abbrev B:=P (Fin 3)
def a2:ℂ:=Real.sqrt 2
def a3:ℂ:=Real.sqrt 3
lemma sq2:a2^2=2:=by unfold a2;exact_mod_cast Real.sq_sqrt (by norm_num:0≤(2:ℝ))
lemma sq3:a3^2=3:=by unfold a3;exact_mod_cast Real.sq_sqrt (by norm_num:0≤(3:ℝ))
lemma a3nz:a3≠0:=by intro h;have H:=sq3;rw [h] at H;norm_num at H
/-- Canonically normalized leading-twist spin-two BF polynomial. -/
def Q:B:=C (1/a3)*X 0*X 2-C (1/2:ℂ)*X 1*X 1
lemma annih_sub(f:Fin 3→ℂ)(p q:B):annih f (p-q)=annih f p-annih f q:=by simp [annih,map_sub,mul_sub,sum_sub_distrib]
lemma double_jet(f g:Fin 3→ℂ)(i j:Fin 3)(c:ℂ):
 annih f (annih g (C c*X i*X j))=C (c*(g i*f j+g j*f i)):=by
 simp only [annih_add,annih_mul,annih_C,annih_X,zero_mul,mul_zero,zero_add,add_zero]
 simp only [←map_mul,←map_add];congr 1;ring
def modeJet(F w Fd wd:ℂ):Fin 3→ℂ:=![Fd,a2*(Fd*w+F*wd),a3*(Fd*w^2+2*F*w*wd)]
theorem mode1_jet(F w:ℝ→ℂ)(x:ℝ)(Fd wd:ℂ)(hf:HasDerivAt F Fd x)(hw:HasDerivAt w wd x):
 HasDerivAt (fun t=>a2*F t*w t) (modeJet (F x) (w x) Fd wd 1) x:=by convert (hf.mul hw).const_mul a2 using 1 <;>(try funext t) <;>simp [modeJet] <;> (first | trivial | exact Or.inl trivial | (ring <;> simp))
theorem mode2_jet(F w:ℝ→ℂ)(x:ℝ)(Fd wd:ℂ)(hf:HasDerivAt F Fd x)(hw:HasDerivAt w wd x):
 HasDerivAt (fun t=>a3*F t*(w t)^2) (modeJet (F x) (w x) Fd wd 2) x:=by convert (hf.mul (hw.pow 2)).const_mul a3 using 1 <;>(try funext t) <;>simp [modeJet] <;> (first | trivial | exact Or.inl trivial | (ring <;> simp))
theorem actual_two_annihilator(F w Fd Fe wd we:ℂ):annih (modeJet F w Fd wd) (annih (modeJet F w Fe we) Q)=C (-2*F^2*wd*we):=by
 unfold Q;rw [annih_sub,annih_sub,double_jet,double_jet,←map_sub]
 congr 1
 norm_num [modeJet]
 calc _=(1/a3*a3)*(Fe*(Fd*w^2+2*F*w*wd)+(Fe*w^2+2*F*w*we)*Fd)-a2^2*(Fe*w+F*we)*(Fd*w+F*wd):=by ring
      _=_:=by rw [one_div,inv_mul_cancel₀ a3nz,sq2];ring
lemma gpair(i j k l:Fin 3):Gaussian.inner ((X i:B)*X j) (X k*X l)=
 (if i=k∧j=l then 1 else 0)+(if i=l∧j=k then 1 else 0):=by
 unfold Gaussian.inner
 simpa [map_mul] using (IndependentLight.quadratic_entry_pair i j k l).2
lemma gsL(c:ℂ)(p q:B):Gaussian.inner (C c*p) q=conj c*Gaussian.inner p q:=by
 unfold Gaussian.inner
 have E(v:Fin 3→ℂ):conj (eval v (C c*p))*eval v q=conj c*(conj (eval v p)*eval v q):=by simp [map_mul];ring
 simp_rw [E,integral_const_mul]
lemma gsR(c:ℂ)(p q:B):Gaussian.inner p (C c*q)=c*Gaussian.inner p q:=by
 unfold Gaussian.inner
 have E(v:Fin 3→ℂ):conj (eval v p)*eval v (C c*q)=c*(conj (eval v p)*eval v q):=by simp [map_mul];ring
 simp_rw [E,integral_const_mul]
lemma gsubL(p q r:B):Gaussian.inner (p-q) r=Gaussian.inner p r-Gaussian.inner q r:=by unfold Gaussian.inner;simp_rw [map_sub,sub_mul];exact integral_sub (Gaussian.integrable_pair p r) (Gaussian.integrable_pair q r)
lemma gsubR(p q r:B):Gaussian.inner p (q-r)=Gaussian.inner p q-Gaussian.inner p r:=by unfold Gaussian.inner;simp_rw [map_sub,mul_sub];exact integral_sub (Gaussian.integrable_pair p q) (Gaussian.integrable_pair p r)
theorem actual_Qnorm:Gaussian.inner Q Q=5/6:=by
 unfold Q;simp only [mul_assoc,gsubL,gsubR,gsL,gsR,gpair]
 have H:conj a3=a3:=by unfold a3;simp
 norm_num [map_div₀,H,map_ofNat]
 field_simp [a3nz] <;>ring_nf <;>rw [sq3] <;>ring

/-- Original round Hopf metric, atlas coverage is geometric input. -/
def sphereG(y:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=Matrix.diagonal ![1/(4*y*(1-y)),y,1-y]
theorem sphere_density(y:ℝ)(hy:0<y)(hy1:y<1):sqrt (sphereG y).det=1/2:=by
 have E:(sphereG y).det=1/4:=by rw [sphereG,Matrix.det_diagonal];norm_num [Fin.prod_univ_succ];field_simp [hy.ne',show 1-y≠0 by linarith] <;>ring
 rw [E];norm_num
def invG(L x y:ℝ)(i:Fin 5):ℝ:=![-(1-x)/L^2,4*x*(1-x)^2/L^2,4*y*(1-y)*(1-x)/(L^2*x),(1-x)/(L^2*x*y),(1-x)/(L^2*x*(1-y))] i
def phase(t u:ℝ):ℂ:=Complex.exp (((u-t:ℝ):ℂ)*Complex.I)
def W(t x y u:ℝ):ℂ:=((sqrt x:ℝ):ℂ)*(sqrt y:ℂ)*phase t u
lemma Wtime(t x y u:ℝ):HasDerivAt (fun T=>W T x y u) (-Complex.I*W t x y u) t:=by
 unfold W phase
 have H:=(((hasDerivAt_id t).const_sub u).ofReal_comp.mul_const Complex.I).cexp
 convert H.const_mul ((sqrt x:ℂ)*sqrt y) using 1 <;>(try funext T) <;>simp <;>ring
lemma Wphi(t x y u:ℝ):HasDerivAt (fun U=>W t x y U) (Complex.I*W t x y u) u:=by
 unfold W phase
 have H:=(((hasDerivAt_id u).sub_const t).ofReal_comp.mul_const Complex.I).cexp
 convert H.const_mul ((sqrt x:ℂ)*sqrt y) using 1 <;>(try funext U) <;>simp <;>ring
lemma Wx(t x y u:ℝ)(hx:0<x):HasDerivAt (fun X=>W t X y u) (W t x y u/(2*(x:ℂ))) x:=by
 unfold W
 have H:=((Real.hasDerivAt_sqrt hx.ne').ofReal_comp.mul_const (sqrt y:ℂ)).mul_const (phase t u)
 convert H using 1
 push_cast
 have S:(sqrt x:ℂ)^2=(x:ℂ):=by exact_mod_cast Real.sq_sqrt hx.le
 have N:(sqrt x:ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hx).ne'
 field_simp [N,show (x:ℂ)≠0 by exact_mod_cast hx.ne'] <;> ring_nf <;> rw [S] <;> ring
lemma Wy(t x y u:ℝ)(hy:0<y):HasDerivAt (fun Y=>W t x Y u) (W t x y u/(2*(y:ℂ))) y:=by
 have H:=Wx t y x u hy
 convert H using 1 <;>(try funext Y) <;>unfold W <;>ring
lemma Wnorm(t x y u:ℝ)(hx:0<x)(hy:0<y):Complex.normSq (W t x y u)=x*y:=by
 unfold W phase
 rw [Complex.normSq_eq_norm_sq]
 simp [norm_mul,Complex.norm_real,abs_of_nonneg (Real.sqrt_nonneg x),abs_of_nonneg (Real.sqrt_nonneg y),Complex.norm_exp_mul_I,mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
def coeff(x y:ℝ):Fin 5→ℂ:=![-Complex.I,1/(2*(x:ℂ)),1/(2*(y:ℂ)),Complex.I,0]
def jet(x y:ℝ)(w:ℂ)(i:Fin 5):ℂ:=coeff x y i*w
theorem null_grad(L x y:ℝ)(hL:0<L)(hx:0<x)(hy:0<y)(hy1:y<1)(w:ℂ):
 (∑i:Fin 5,(invG L x y i:ℂ)*jet x y w i^2)=0:=by
 norm_num [invG,jet,coeff,Fin.sum_univ_succ,Complex.I_sq]
 push_cast
 field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne',show (x:ℂ)≠0 by exact_mod_cast hx.ne',show (y:ℂ)≠0 by exact_mod_cast hy.ne'] <;> ring_nf <;> rw [Complex.I_sq] <;> ring
theorem hermitian_grad(L x y:ℝ)(hL:0<L)(hx:0<x)(hy:0<y)(hy1:y<1)(w:ℂ)(hw:Complex.normSq w=x*y):
 (∑i:Fin 5,invG L x y i*Complex.normSq (jet x y w i))=2*(1-x)*(1-x*y)/L^2:=by
 norm_num [invG,jet,coeff,Fin.sum_univ_succ,map_mul,map_div₀,Complex.normSq_ofReal,hw]
 field_simp [hL.ne',hx.ne',hy.ne'] <;>ring
/-- Six normal-ordered creator placements: two trace/trace and four
cross contractions. Canonical creation-adjoint and first-order Legendre
interaction identification are explicit physical inputs. -/
def D(F:ℂ)(J:Fin 5→ℂ)(a b:Fin 5):ℂ:= -2*F^2*J a*J b
def traceD(G:Fin 5→ℝ)(F:ℂ)(J:Fin 5→ℂ):ℂ:=∑a:Fin 5,(G a:ℂ)*D F J a a
def normD(G:Fin 5→ℝ)(F:ℂ)(J:Fin 5→ℂ):ℝ:=∑a:Fin 5,∑b:Fin 5,G a*G b*Complex.normSq (D F J a b)
def localRead(G:Fin 5→ℝ)(F:ℂ)(J:Fin 5→ℂ):ℝ:=2*Complex.normSq (traceD G F J)+4*normD G F J
lemma traceD_read(G:Fin 5→ℝ)(F:ℂ)(J:Fin 5→ℂ):traceD G F J=(-2*F^2)*(∑a:Fin 5,(G a:ℂ)*J a^2):=by
 unfold traceD D;rw [mul_sum];apply sum_congr rfl;intro a _;ring
lemma normD_read(G:Fin 5→ℝ)(F:ℂ)(J:Fin 5→ℂ):normD G F J=4*Complex.normSq F^2*(∑a:Fin 5,G a*Complex.normSq (J a))^2:=by
 unfold normD D
 have H:Complex.normSq (-2:ℂ)=4:=by norm_num [Complex.normSq_apply]
 simp_rw [map_mul,map_pow,H]
 rw [pow_two (∑a:Fin 5,G a*Complex.normSq (J a)),sum_mul]
 simp_rw [mul_sum]
 apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;ring
theorem local_measured(L x y:ℝ)(hL:0<L)(hx:0<x)(hy:0<y)(hy1:y<1)(f w:ℂ)(hw:Complex.normSq w=x*y):
 localRead (invG L x y) f (jet x y w)=64*Complex.normSq f^2*(1-x)^2/L^4*(1-x*y)^2:=by
 unfold localRead;rw [traceD_read,null_grad L x y hL hx hy hy1,mul_zero,map_zero,mul_zero,zero_add,normD_read,hermitian_grad L x y hL hx hy hy1 w hw]
 ring
def base2(L x:ℝ):ℝ:=(1-x)^2/(2*π^2*L^3)
def measuredKG(L:ℝ)(j:ℕ):ℝ:=2*((j:ℝ)+2)*(2*π^2)*((j:ℝ)+1)*(∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.KGweight L x*base2 L x*x^j)*(∫y in (0:ℝ)..1,y^j)
theorem physical_KG(L:ℝ)(hL:0<L)(j:ℕ):measuredKG L j=1:=by
 have E:(∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.KGweight L x*base2 L x*x^j)=(1/(4*π^2))*(∫x in (0:ℝ)..1,x^(j+1)):=by
   rw [←intervalIntegral.integral_const_mul]
   apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one;intro x hx
   unfold AdS5CFT4.Moduli.GlobalKG.KGweight base2
   rw [pow_succ]
   field_simp [hL.ne',pi_pos.ne',show 1-x≠0 by linarith [hx.2] ] <;> simp [pow_succ] <;> ring
 unfold measuredKG;rw [E,integral_pow,integral_pow]
 norm_num [Nat.cast_add,Nat.cast_one]
 field_simp [pi_pos.ne',show (j:ℝ)+1≠0 by positivity,show (j:ℝ)+2≠0 by positivity] <;>ring
lemma y_integral(x:ℝ):(∫y in (0:ℝ)..1,(1-x*y)^2)=1-x+x^2/3:=by
 let F:=fun y:ℝ=>y-x*y^2+x^2*y^3/3
 have H(y:ℝ):HasDerivAt F ((1-x*y)^2) y:=by
   have D:=(((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).const_mul x)).add ((hasDerivAt_pow 3 y).const_mul (x^2/3)))
   convert D using 1 <;> (try funext t) <;> simp [F,Pi.add_apply,Pi.sub_apply] <;> ring
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _=>H r) (by apply Continuous.intervalIntegrable;fun_prop)]
 unfold F;ring
lemma x_integral:(∫x in (0:ℝ)..1,x*(1-x)^3*(1-x+x^2/3))=1/28:=by
 let F:=fun x:ℝ=>x^2/2-4*x^3/3+19*x^4/12-x^5+x^6/3-x^7/21
 have H(x:ℝ):HasDerivAt F (x*(1-x)^3*(1-x+x^2/3)) x:=by
   have D:=((((((hasDerivAt_pow 2 x).const_mul (1/2)).sub ((hasDerivAt_pow 3 x).const_mul (4/3))).add ((hasDerivAt_pow 4 x).const_mul (19/12))).sub (hasDerivAt_pow 5 x)).add ((hasDerivAt_pow 6 x).const_mul (1/3))).sub ((hasDerivAt_pow 7 x).const_mul (1/21))
   convert D using 1 <;> (try funext t) <;> simp [F,Pi.add_apply,Pi.sub_apply] <;> ring
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _=>H r) (by apply Continuous.intervalIntegrable;fun_prop)]
 norm_num [F]
def originalContact(L:ℝ):ℝ:=2*π^2*(∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.volume L x*(64*(base2 L x)^2*(1-x)^2/L^4)*(∫y in (0:ℝ)..1,(1-x*y)^2))
theorem measured_contact(L:ℝ)(hL:0<L):originalContact L=4/(7*π^2*L^5):=by
 unfold originalContact;simp_rw [y_integral]
 have E:(∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.volume L x*(64*(base2 L x)^2*(1-x)^2/L^4)*(1-x+x^2/3))=
    (8/(π^4*L^5))*(∫x in (0:ℝ)..1,x*(1-x)^3*(1-x+x^2/3)):=by
   rw [←intervalIntegral.integral_const_mul]
   apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one;intro x hx
   unfold AdS5CFT4.Moduli.GlobalKG.volume base2
   field_simp [hL.ne',pi_pos.ne',show 1-x≠0 by linarith [hx.2] ] <;> simp [pow_succ] <;> ring
 rw [E,x_integral];field_simp [hL.ne',pi_pos.ne'] <;>ring
theorem spin_two_energy(L:ℝ)(hL:0<L)(g:ℝ):g/24*originalContact L/(Gaussian.inner Q Q).re=g/(35*π^2*L^5):=by
 rw [actual_Qnorm,measured_contact L hL];norm_num;field_simp [hL.ne',pi_pos.ne'] <;>ring
#print axioms actual_two_annihilator
#print axioms actual_Qnorm
#print axioms physical_KG
#print axioms local_measured
#print axioms measured_contact
#print axioms spin_two_energy
end AdS5CFT4.Protected.GlobalSpinTwoContact
