import AdS5CFT4.Moduli.TenS5ChiralNonroundKinetic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
namespace AdS5CFT4.Moduli.ChiralNonroundMixed
open Real
/-- T=diag(e^{2w}×3,e^{−2w}×3), determinant one; regular join
S²×S² angle y=(c n_A,s n_B), c²+s²=1. Fixed angular point. -/
def da(w:ℝ):ℝ:=exp w
def db(w:ℝ):ℝ:=exp (-w)
def D(w c s:ℝ):ℝ:=da w^2*c^2+db w^2*s^2
def r(w c s:ℝ):ℝ:=da w^2*c^2/D w c s
def q(w c s ell:ℝ):ℝ:=ell*(2*r w c s-1)
lemma actual_detone(w:ℝ):da w*db w=1:=by unfold da db;rw [←exp_add,add_neg_cancel,exp_zero]
lemma D_pos(w c s:ℝ)(hc:0<c)(hs:0<s):0<D w c s:=by unfold D da db;positivity
lemma actual_other_weight(w c s:ℝ)(hc:0<c)(hs:0<s):db w^2*s^2/D w c s=1-r w c s:=by unfold r;field_simp [(D_pos w c s hc hs).ne'];unfold D;ring
lemma wjet(w ell:ℝ):HasDerivAt (fun t:ℝ=>w+t*ell) ell 0:=by
 convert ((hasDerivAt_id' (0:ℝ)).mul_const ell).const_add w using 1 <;>simp <;>ring
lemma actual_Djet(w c s ell:ℝ):HasDerivAt (fun t:ℝ=>D (w+t*ell) c s) (2*ell*(da w^2*c^2-db w^2*s^2)) 0:=by
 have H:=((((wjet w ell).exp).fun_pow 2).mul_const (c^2)).add (((((wjet w ell).neg).exp).fun_pow 2).mul_const (s^2))
 apply H.congr_deriv;norm_num [da,db] <;>ring
lemma actual_D_relative(w c s ell:ℝ)(hc:0<c)(hs:0<s):2*ell*(da w^2*c^2-db w^2*s^2)/D w c s=2*q w c s ell:=by
 unfold q r;have E:=D_pos w c s hc hs;field_simp [E.ne'];unfold D;ring
lemma actual_logDjet(w c s ell:ℝ)(hc:0<c)(hs:0<s):
 HasDerivAt (fun t:ℝ=>log (D (w+t*ell) c s)) (2*q w c s ell) 0:=by
 have nz:D (w+0*ell) c s≠0:=by simpa using (D_pos w c s hc hs).ne'
 apply ((actual_Djet w c s ell).log nz).congr_deriv
 simpa using actual_D_relative w c s ell hc hs
/-- Actual original internal metric θ,A,S²_B scales; external scale
√Δ. In θ direction metric =Δ^-1/2(s²e^-2w+c²e^2w)=√Δ. -/
def gTheta(w c s:ℝ):ℝ:=(s^2/da w^2+c^2/db w^2)/sqrt (D w c s)
def gA(w c s:ℝ):ℝ:=c^2*db w^2/sqrt (D w c s)
def gB(w c s:ℝ):ℝ:=s^2*da w^2/sqrt (D w c s)
lemma actual_invA(w:ℝ):da w^2=1/db w^2:=by
 apply (eq_div_iff (by unfold db;positivity)).2
 rw [←mul_pow,actual_detone];norm_num
lemma actual_invB(w:ℝ):db w^2=1/da w^2:=by
 apply (eq_div_iff (by unfold da;positivity)).2
 rw [←mul_pow,mul_comm (db w) (da w),actual_detone];norm_num
lemma actual_theta(w c s:ℝ)(hc:0<c)(hs:0<s):gTheta w c s=sqrt (D w c s):=by
 have E1:s^2/da w^2=s^2*db w^2:=by
  calc _=s^2*(1/da w^2):=by ring
       _=_:=by rw [←actual_invB]
 have E2:c^2/db w^2=c^2*da w^2:=by
  calc _=c^2*(1/db w^2):=by ring
       _=_:=by rw [←actual_invA]
 have E:s^2/da w^2+c^2/db w^2=D w c s:=by rw [E1,E2];unfold D;ring
 unfold gTheta;rw [E];exact Real.div_sqrt
def logTheta(w c s:ℝ):ℝ:=log (D w c s)/2
def logA(w c s:ℝ):ℝ:=2*log c-2*w-logTheta w c s
def logB(w c s:ℝ):ℝ:=2*log s+2*w-logTheta w c s
lemma actual_logjets(w c s ell:ℝ)(hc:0<c)(hs:0<s):
 HasDerivAt (fun t:ℝ=>logTheta (w+t*ell) c s) (q w c s ell) 0 ∧
 HasDerivAt (fun t:ℝ=>logA (w+t*ell) c s) (-2*ell-q w c s ell) 0 ∧
 HasDerivAt (fun t:ℝ=>logB (w+t*ell) c s) (2*ell-q w c s ell) 0:=by
 have T:HasDerivAt (fun t:ℝ=>logTheta (w+t*ell) c s) (q w c s ell) 0:=by unfold logTheta;apply ((actual_logDjet w c s ell hc hs).div_const 2).congr_deriv;ring
 refine ⟨T,?_,?_⟩
 · unfold logA;apply ((((wjet w ell).const_mul 2).const_sub (2*log c)).sub T).congr_deriv;ring
 · unfold logB;apply ((((wjet w ell).const_mul 2).const_add (2*log s)).sub T).congr_deriv;ring
/-- Actual lower-block BHS weight on each of the two constant
ambient volume3-forms; restriction of ι_y to S² cap gives c³ or s³. -/
def radA(w c s:ℝ):ℝ:=c^3*db w/D w c s
def radB(w c s:ℝ):ℝ:=s^3*da w/D w c s
lemma actual_radjets(w c s ell:ℝ)(hc:0<c)(hs:0<s):
 HasDerivAt (fun t:ℝ=>radA (w+t*ell) c s) ((-ell-2*q w c s ell)*radA w c s) 0 ∧
 HasDerivAt (fun t:ℝ=>radB (w+t*ell) c s) ((ell-2*q w c s ell)*radB w c s) 0:=by
 have P:=D_pos w c s hc hs
 have nz:D (w+0*ell) c s≠0:=by simpa using P.ne'
 have J:=actual_Djet w c s ell
 have R0:2*ell*(da w^2*c^2-db w^2*s^2)=2*q w c s ell*D w c s:=(div_eq_iff P.ne').mp (actual_D_relative w c s ell hc hs)
 constructor
 · unfold radA
   apply (((((wjet w ell).neg).exp).const_mul (c^3)).div J nz).congr_deriv
   simp only [Pi.neg_apply,zero_mul,add_zero]
   change (c^3*(db w*(-ell))*D w c s-c^3*db w*(2*ell*(da w^2*c^2-db w^2*s^2)))/(D w c s)^2=(-ell-2*q w c s ell)*(c^3*db w/D w c s)
   rw [R0];field_simp [P.ne'] <;> ring
 · unfold radB
   apply ((((wjet w ell).exp).const_mul (s^3)).div J nz).congr_deriv
   simp only [zero_mul,add_zero]
   change (s^3*(da w*ell)*D w c s-s^3*da w*(2*ell*(da w^2*c^2-db w^2*s^2)))/(D w c s)^2=(ell-2*q w c s ell)*(s^3*da w/D w c s)
   rw [R0];field_simp [P.ne'] <;> ring
lemma actual_Cjets(w c s ell x dx:ℝ)(hc:0<c)(hs:0<s):
 HasDerivAt (fun t:ℝ=>(x+t*dx)*radA (w+t*ell) c s) (radA w c s*(dx+x*(-ell-2*q w c s ell))) 0 ∧
 HasDerivAt (fun t:ℝ=>(x+t*dx)*radB (w+t*ell) c s) (radB w c s*(dx+x*(ell-2*q w c s ell))) 0:=by
 obtain ⟨A,B⟩:=actual_radjets w c s ell hc hs
 constructor
 · apply ((wjet x dx).mul A).congr_deriv;norm_num <;>ring
 · apply ((wjet x dx).mul B).congr_deriv;norm_num <;>ring
lemma actual_weights(w c s:ℝ)(hc:0<c)(hs:0<s):radA w c s^2/gA w c s^2=r w c s ∧ radB w c s^2/gB w c s^2=1-r w c s:=by
 have P:=D_pos w c s hc hs
 have ap:0<da w:=exp_pos _
 have bp:0<db w:=exp_pos _
 have e:sqrt (D w c s)≠0:=(sqrt_pos.2 P).ne'
 constructor
 · unfold radA gA r
   calc _=c^2/(db w^2*D w c s):=by rw [div_pow,div_pow,mul_pow,mul_pow,sq_sqrt P.le];field_simp [P.ne',hc.ne',bp.ne'] <;>ring
        _=_:=by rw [actual_invA];ring
 · rw [←actual_other_weight w c s hc hs];unfold radB gB
   calc _=s^2/(da w^2*D w c s):=by rw [div_pow,div_pow,mul_pow,mul_pow,sq_sqrt P.le];field_simp [P.ne',hs.ne',ap.ne'] <;>ring
        _=_:=by rw [actual_invB];ring
#print axioms actual_Djet
#print axioms actual_logDjet
#print axioms actual_theta
#print axioms actual_logjets
#print axioms actual_radjets
#print axioms actual_Cjets
#print axioms actual_weights
end AdS5CFT4.Moduli.ChiralNonroundMixed
