import AdS5CFT4.Gauge.SO6MatrixAction
import Mathlib.Analysis.SpecialFunctions.Sqrt
noncomputable section
namespace AdS5CFT4.Protected.ChargedBFStar
open Matrix Finset Real
open scoped Classical
abbrev M:=AdS5CFT4.Gauge.SO6.Mat
local notation "quad" => AdS5CFT4.Gauge.SO6.quadratic
def v(a b c:ℝ):Fin 6→ℝ:=![a,b,c,c,c,c]
def diagT(a b c:ℝ):M:=diagonal (v a b c)
def J:M:=fun i j=>if i=0∧j=1 then -1 else if i=1∧j=0 then 1 else 0
def P(a b c d z w:ℝ):M:=diagonal ![a*(d+z),b*(d-z),-c*d/2,-c*d/2,-c*d/2,-c*d/2]+(w/2) • (J*diagT a b c-diagT a b c*J)
lemma diagonal_quad(t:Fin 6→ℝ)(B:M)(hn:∀ i,t i≠0):quad (diagonal t) B=∑i:Fin 6,∑j:Fin 6,(t i)⁻¹*B i j*((t j)⁻¹*B j i):=by
 unfold AdS5CFT4.Gauge.SO6.quadratic
 have I:Ring.inverse t=t⁻¹:=by
   let u:(Fin 6→ℝ)ˣ:=⟨t,t⁻¹,by funext i;simpa using mul_inv_cancel₀ (hn i),by funext i;simpa using inv_mul_cancel₀ (hn i)⟩
   exact Ring.inverse_unit u
 rw [Matrix.inv_diagonal,I]
 rw [show diagonal t⁻¹*B*diagonal t⁻¹*B=(diagonal t⁻¹*B)*(diagonal t⁻¹*B) by noncomm_ring]
 unfold Matrix.trace Matrix.diag
 apply sum_congr rfl;intro i _;rw [Matrix.mul_apply];simp [Matrix.diagonal_mul]
lemma P_entry(a b c d z w:ℝ)(i j:Fin 6):P a b c d z w i j=(diagonal ![a*(d+z),b*(d-z),-c*d/2,-c*d/2,-c*d/2,-c*d/2]:M) i j+(w/2)*(v a b c j-v a b c i)*J i j:=by
 simp only [P,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,diagT,Matrix.diagonal_mul,Matrix.mul_diagonal];ring
theorem raw_scalar(a b c d z w:ℝ)(ha:a≠0)(hb:b≠0)(hc:c≠0):quad (diagT a b c) (P a b c d z w)=3*d^2+2*z^2+((a-b)^2/(a*b))*w^2/2:=by
 rw [diagT,diagonal_quad _ _ (by intro i;fin_cases i <;>simp [v,ha,hb,hc])];simp_rw [P_entry]
 norm_num [Fin.sum_univ_six,v,J,Matrix.diagonal_apply]
 field_simp [ha,hb,hc] <;>ring
theorem raw_gauge(a b c:ℝ)(ha:a≠0)(hb:b≠0)(hc:c≠0):quad (diagT a b c) J= -2/(a*b):=by
 rw [diagT,diagonal_quad _ _ (by intro i;fin_cases i <;>simp [v,ha,hb,hc])];norm_num [Fin.sum_univ_six,v,J,div_eq_mul_inv,_root_.mul_inv_rev] <;>ring
theorem raw_potential(a b c:ℝ):AdS5CFT4.Gauge.SO6.potential 1 (diagT a b c)=(a-b)^2/2-4*c*(a+b)-4*c^2:=by
 simp [AdS5CFT4.Gauge.SO6.potential,diagT,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Fin.sum_univ_six,v,Pi.mul_apply];ring
def S(p:ℝ):ℝ:=sqrt (1+p^2)
def A(u p:ℝ):ℝ:=exp u*(S p+p)
def B(u p:ℝ):ℝ:=exp u*(S p-p)
def scaleC(u:ℝ):ℝ:=exp (-u/2)
def T(u p:ℝ):M:=diagT (A u p) (B u p) (scaleC u)
lemma Ssq(p:ℝ):S p^2=1+p^2:=Real.sq_sqrt (by positivity)
lemma Spos(p:ℝ):0<S p:=Real.sqrt_pos.2 (by positivity)
lemma AB(u p:ℝ):A u p*B u p=exp u^2:=by
 calc _=exp u^2*(S p^2-p^2):=by unfold A B;ring
      _=_:=by rw [Ssq];ring
lemma ab_ne(u p:ℝ):A u p≠0∧B u p≠0:=by
 have E:A u p*B u p≠0:=by rw [AB];positivity
 exact ⟨left_ne_zero_of_mul E,right_ne_zero_of_mul E⟩
lemma ratio(u p:ℝ):(A u p-B u p)^2/(A u p*B u p)=4*p^2:=by
 rw [AB];unfold A B;field_simp [Real.exp_ne_zero] <;>ring
lemma ec(u:ℝ):exp (2*u)=exp u^2:=by rw [show 2*u=u+u by ring,exp_add];ring
lemma cc(u:ℝ):scaleC u^2=exp (-u):=by unfold scaleC;rw [pow_two,←exp_add];congr 1;ring
lemma cx(u p:ℝ):scaleC u*(A u p+B u p)=2*exp (u/2)*S p:=by unfold A B scaleC;rw [show exp (-u/2)*(exp u*(S p+p)+exp u*(S p-p))=2*(exp (-u/2)*exp u)*S p by ring,←exp_add,show -u/2+u=u/2 by ring]
theorem det_one(u p:ℝ):(T u p).det=1:=by
 unfold T diagT;rw [Matrix.det_diagonal,Fin.prod_univ_six];change A u p*B u p*scaleC u*scaleC u*scaleC u*scaleC u=1
 rw [AB,show exp u^2*scaleC u*scaleC u*scaleC u*scaleC u=exp u^2*(scaleC u^2)^2 by ring,cc]
 calc _=(exp u*exp (-u))*(exp u*exp (-u)):=by ring
      _=1:=by rw [←exp_add,add_neg_cancel,exp_zero,one_mul]
def pot(u p:ℝ):ℝ:=2*exp (2*u)*p^2-8*exp (u/2)*S p-4*exp (-u)
theorem true_potential(u p:ℝ):AdS5CFT4.Gauge.SO6.potential 1 (T u p)=pot u p:=by
 rw [T,raw_potential,show A u p-B u p=2*exp u*p by unfold A B;ring,show 4*scaleC u*(A u p+B u p)=4*(scaleC u*(A u p+B u p)) by ring,cx,cc,pot,ec];ring
theorem true_kinetic(u p du dp w:ℝ):AdS5CFT4.Gauge.SO6.scalarDensity (T u p) (P (A u p) (B u p) (scaleC u) du (dp/S p) w)= -3*du^2/4-dp^2/(2*(1+p^2))-p^2*w^2/2:=by
 rcases ab_ne u p with ⟨ha,hb⟩
 rw [AdS5CFT4.Gauge.SO6.scalarDensity,T,raw_scalar _ _ _ _ _ _ ha hb (by unfold scaleC;positivity),ratio]
 rw [div_pow,Ssq];field_simp [show 1+p^2≠0 by positivity] <;>ring
theorem true_gauge(u p:ℝ):AdS5CFT4.Gauge.SO6.gaugeDensity (T u p) J= -exp (-2*u)/4:=by
 rcases ab_ne u p with ⟨ha,hb⟩
 rw [AdS5CFT4.Gauge.SO6.gaugeDensity,T,raw_gauge _ _ _ ha hb (by unfold scaleC;positivity),AB,show -2*u= -(2*u) by ring,exp_neg,ec];ring
lemma S_jet(p:ℝ):HasDerivAt S (p/S p) p:=by
 have H:HasDerivAt (fun x:ℝ=>1+x^2) (2*p) p:=by simpa using (((hasDerivAt_id' p).pow 2).const_add 1)
 convert (Real.hasDerivAt_sqrt (show 1+p^2≠0 by positivity)).comp p H using 1
 · rfl
 · unfold S;field_simp [show sqrt (1+p^2)≠0 from (Spos p).ne'] <;>ring
lemma A_p(u p:ℝ):HasDerivAt (A u) (A u p/S p) p:=by
 convert ((S_jet p).add (hasDerivAt_id' p)).const_mul (exp u) using 1
 · funext x;unfold A;simp [Pi.add_apply,Function.comp_def]
 · unfold A;field_simp [(Spos p).ne'] <;>ring
lemma B_p(u p:ℝ):HasDerivAt (B u) (-B u p/S p) p:=by
 convert ((S_jet p).sub (hasDerivAt_id' p)).const_mul (exp u) using 1
 · funext x;unfold B;simp [Pi.sub_apply,Function.comp_def]
 · unfold B;field_simp [(Spos p).ne'] <;>ring
theorem pot_p(u p:ℝ):HasDerivAt (pot u) (p*(4*exp (2*u)-8*exp (u/2)/S p)) p:=by
 convert ((((hasDerivAt_id' p).pow 2).const_mul (2*exp (2*u))).sub ((S_jet p).const_mul (8*exp (u/2)))).sub_const (4*exp (-u)) using 1
 · rfl
 · ring
#print axioms raw_scalar
#print axioms raw_potential
#print axioms det_one
#print axioms true_kinetic
#print axioms true_gauge
#print axioms pot_p
end AdS5CFT4.Protected.ChargedBFStar
