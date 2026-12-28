import AdS5CFT4.Moduli.RGGPPZPotential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! n=2 Coulomb branch domain-wall scalar sector (hep-th/0009156
eqs.22ff, hep-th/0302019 sec.4.1). Canonical φ=√6 log x
where x³=v. Independent proper distance and warp/field derivatives,
rather than reading a first-order flow as an assumed solution. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk.CB
open Real Filter Set
open scoped Topology
def U(L φ:ℝ):ℝ:= -4/L*exp (-φ/sqrt 6)-2/L*exp (2*φ/sqrt 6)
def U1(L φ:ℝ):ℝ:=4/(L*sqrt 6)*(exp (-φ/sqrt 6)-exp (2*φ/sqrt 6))
def U2(L φ:ℝ):ℝ:= -2/(3*L)*(exp (-φ/sqrt 6)+2*exp (2*φ/sqrt 6))
def V(L φ:ℝ):ℝ:=U1 L φ^2/2-U L φ^2/3
def V1(L φ:ℝ):ℝ:=U1 L φ*U2 L φ-2/3*(U L φ*U1 L φ)
theorem U_jet {L:ℝ}(lp:0<L)(φ:ℝ):HasDerivAt (U L) (U1 L φ) φ:=by
  have s:0<sqrt (6:ℝ):=by positivity
  unfold U
  apply (((((hasDerivAt_id φ).neg.div_const (sqrt 6)).exp).const_mul (-4/L)).fun_sub
    ((((hasDerivAt_id φ).const_mul 2).div_const (sqrt 6)).exp.const_mul (2/L))).congr_deriv
  unfold U1;simp only [Pi.neg_apply,id_eq];field_simp [s.ne',lp.ne'] <;>ring
theorem U1_jet {L:ℝ}(lp:0<L)(φ:ℝ):HasDerivAt (U1 L) (U2 L φ) φ:=by
  have s:0<sqrt (6:ℝ):=by positivity
  have sq:(sqrt (6:ℝ))^2=6:=by norm_num
  apply (((((hasDerivAt_id φ).neg.div_const (sqrt 6)).exp).sub
    (((hasDerivAt_id φ).const_mul 2).div_const (sqrt 6)).exp).const_mul (4/(L*sqrt 6))).congr_deriv
  unfold U2;simp only [Pi.neg_apply,id_eq];field_simp [s.ne',lp.ne']
  ring_nf;rw [sq];ring
theorem V_jet {L:ℝ}(lp:0<L)(φ:ℝ):HasDerivAt (V L) (V1 L φ) φ:=by
  apply ((((U1_jet lp φ).pow 2).div_const 2).sub (((U_jet lp φ).pow 2).div_const 3)).congr_deriv
  unfold V1;ring
theorem V_BF {L:ℝ}(lp:0<L):HasDerivAt (V1 L) (-4/L^2) 0:=by
  have diff:DifferentiableAt ℝ (U2 L) 0:=by unfold U2;fun_prop
  unfold V1
  apply ((((U1_jet lp 0).mul diff.hasDerivAt).sub
    (((U_jet lp 0).mul (U1_jet lp 0)).const_mul (2/3)))).congr_deriv
  simp [U,U1,U2];ring
def φ(x:ℝ):ℝ:=sqrt 6*log x
def warp(L a x:ℝ):ℝ:=log (a/L)+log x-log (1-x^3)/2
def rate(L x:ℝ):ℝ:=2*(1-x^3)/(3*L)
def DA(L x:ℝ):ℝ:=(2/x+x^2)/(3*L)
def P(L x:ℝ):ℝ:=sqrt 6*rate L x/x
def proper(L x:ℝ):ℝ:=L/2*(-log (1-x)+log (1+x+x^2)/2+
    sqrt 3*(arctan ((2*x+1)/sqrt 3)-arctan (1/sqrt 3)))
theorem rate_pos {L x:ℝ}(lp:0<L)(xp:0<x)(xl:x<1):0<rate L x:=by
  unfold rate;have h:x^3<1:=by exact_mod_cast (pow_lt_pow_left₀ xl xp.le (by decide:3≠0))
  positivity
theorem proper_jet {L x:ℝ}(lp:0<L)(xp:0≤x)(xl:x<1):
    HasDerivAt (proper L) (3*L/(2*(1-x^3))) x:=by
  have d:0<1-x:=by linarith
  have q:0<1+x+x^2:=by positivity
  have s:0<sqrt (3:ℝ):=by positivity
  have sq:(sqrt (3:ℝ))^2=3:=by norm_num
  have r:0<1-x^3:=by nlinarith [pow_lt_pow_left₀ xl xp (by decide:3≠0)]
  have a:=(((hasDerivAt_id x).const_sub 1).log d.ne').neg
  have b:HasDerivAt (fun t=>1+t+t^2) (1+2*x) x:=by
    apply (((hasDerivAt_id x).const_add 1).add ((hasDerivAt_id x).pow 2)).congr_deriv;simp <;>ring
  have c:=((((hasDerivAt_id x).const_mul 2).add_const 1).div_const (sqrt 3)).arctan
  apply (((a.add ((b.log q.ne').div_const 2)).add ((c.sub_const (arctan (1/sqrt 3))).const_mul (sqrt 3))).const_mul (L/2)).congr_deriv
  simp only [id_eq]
  have nz:0<1+((2*x+1)/sqrt 3)^2:=by positivity
  field_simp [d.ne',q.ne',s.ne',r.ne',nz.ne']
  ring_nf;rw [sq];ring
theorem proper_rate {L x:ℝ}(lp:0<L)(xp:0<x)(xl:x<1):
    (deriv (proper L) x)*rate L x=1:=by
  rw [(proper_jet lp xp.le xl).deriv];unfold rate
  have e:1-x^3≠0:=by have h:=pow_lt_pow_left₀ xl xp.le (by decide:3≠0);nlinarith
  field_simp [lp.ne',e] <;>ring
theorem φ_jet {x:ℝ}(xp:0<x):HasDerivAt φ (sqrt 6/x) x:=by
  apply (((hasDerivAt_id x).log xp.ne').const_mul (sqrt 6)).congr_deriv
  simp only [id_eq];ring
theorem warp_jet {L a x:ℝ}(xp:0<x)(xl:x<1):
    HasDerivAt (warp L a) (1/x+3*x^2/(2*(1-x^3))) x:=by
  have e:0<1-x^3:=by have h:=pow_lt_pow_left₀ xl xp.le (by decide:3≠0);nlinarith
  apply (((((hasDerivAt_id x).log xp.ne').const_add (log (a/L))).sub
    (((((hasDerivAt_id x).pow 3).const_sub 1).log e.ne').div_const 2))).congr_deriv
  simp only [id_eq,Pi.pow_apply];field_simp [xp.ne',e.ne'] <;>ring
theorem first_order {L a x:ℝ}(lp:0<L)(xp:0<x)(xl:x<1):
    (deriv (warp L a) x)*rate L x=DA L x ∧
    (deriv φ x)*rate L x=P L x ∧
    DA L x= -U L (φ x)/6 ∧ P L x=U1 L (φ x):=by
  have s:0<sqrt (6:ℝ):=by positivity
  have sq:(sqrt (6:ℝ))^2=6:=by norm_num
  have e:1-x^3≠0:=by have h:=pow_lt_pow_left₀ xl xp.le (by decide:3≠0);nlinarith
  have er:φ x/sqrt 6=log x:=by unfold φ;field_simp [s.ne']
  have ex:exp (-φ x/sqrt 6)=1/x:=by rw [neg_div,er,exp_neg,exp_log xp,one_div]
  have ex2:exp (2*φ x/sqrt 6)=x^2:=by rw [mul_div_assoc,er,two_mul,exp_add,exp_log xp,pow_two]
  rw [(warp_jet xp xl).deriv,(φ_jet xp).deriv]
  unfold DA P U U1 rate;rw [ex,ex2]
  refine ⟨?_,?_,?_,?_⟩
  · field_simp [lp.ne',xp.ne',e] <;>ring
  · ring
  · ring
  · field_simp [lp.ne',xp.ne',s.ne'];ring_nf;rw [sq];ring
theorem second_A {L x:ℝ}(lp:0<L)(xp:0<x)(xl:x<1):
    deriv (DA L) x*rate L x= -(P L x)^2/6:=by
  have d:HasDerivAt (DA L) ((-2/x^2+2*x)/(3*L)) x:=by
    apply ((((hasDerivAt_const x (2:ℝ)).div (hasDerivAt_id x) xp.ne').add ((hasDerivAt_id x).pow 2)).div_const (3*L)).congr_deriv
    simp only [id_eq];field_simp [lp.ne',xp.ne'] <;>ring
  rw [d.deriv]
  unfold P rate;field_simp [lp.ne',xp.ne']
  have sq:(sqrt (6:ℝ))^2=6:=by norm_num
  ring_nf;rw [sq];ring
theorem scalar_second {L x:ℝ}(lp:0<L)(xp:0<x)(xl:x<1):
    deriv (P L) x*rate L x=U2 L (φ x)*P L x:=by
  have s:0<sqrt (6:ℝ):=by positivity
  have er:φ x/sqrt 6=log x:=by unfold φ;field_simp [s.ne']
  have ex:exp (-φ x/sqrt 6)=1/x:=by rw [neg_div,er,exp_neg,exp_log xp,one_div]
  have ex2:exp (2*φ x/sqrt 6)=x^2:=by rw [mul_div_assoc,er,two_mul,exp_add,exp_log xp,pow_two]
  have d:HasDerivAt (P L) ((sqrt 6*2/(3*L))*(-1/x^2-2*x)) x:=by
    unfold P rate
    apply ((((((hasDerivAt_id x).pow 3).const_sub 1).const_mul 2).div_const (3*L)).const_mul (sqrt 6) |>.div (hasDerivAt_id x) xp.ne').congr_deriv
    simp only [id_eq,Pi.pow_apply];field_simp [lp.ne',xp.ne'] <;>ring
  rw [d.deriv];unfold U2 P rate;rw [ex,ex2];field_simp [lp.ne',xp.ne'] <;>ring
#print axioms V_BF
#print axioms proper_rate
#print axioms first_order
#print axioms second_A
#print axioms scalar_second
end AdS5CFT4.Moduli.RGWall.Disk.CB
