import AdS5CFT4.Moduli.TenS5GaugeMixedCSAllSupport
import AdS5CFT4.Moduli.TenS5GaugeMixedCSWeighted
noncomputable section
namespace AdS5CFT4.Moduli.GaugeMixedCSAllPhysical
open Matrix Finset Real AdS5CFT4.Gauge.KKNonAbelian
open GaugeMixedCSAllSupport GaugeMixedCSWeighted ChiralUniversalMixedHodge
open scoped Matrix BigOperators
lemma actual_pf_symm(A B:Mat):pfMatrix A B=pfMatrix B A:=by
 ext i j
 unfold pfMatrix pfaffianMixed
 rw [sum_comm]
 apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _
 rw [pair_swap (cartAxis q.1) (cartAxis q.2) (cartAxis p.1) (cartAxis p.2)]
 ring
def read(F:X→X→Mat)(p:P):Mat:=F (pairAt p).1 (pairAt p).2
def beta(D:Mat)(F:X→X→Mat)(E:Matrix I E5 ℝ)(p:P):Two:=fun i j=>GaugeKineticEinstein.projected (D*D) (read F p) E i j
/-- The original CS4 from weighted F5 Bianchi, with actual Lorentzian
five-dimensional Hodge sign from earlier all-support certificate. -/
def CSslot(F:X→X→Mat)(μ:E5):Mat:=if μ=0 then CS4 F 1 2 3 4 else if μ=1 then CS4 F 0 2 3 4 else if μ=2 then CS4 F 0 1 3 4 else if μ=3 then CS4 F 0 1 2 4 else CS4 F 0 1 2 3
def CSstar(F:X→X→Mat)(μ:E5):Mat:=(sgn μ:ℝ)•CSslot F μ
def value(F:X→X→Mat)(u v:Vec)(p q:P):ℝ:=matPair (pfMatrix (read F p) (read F q)) u v
lemma actual_value_symm(F:X→X→Mat)(u v:Vec)(p q:P):value F u v p q=value F u v q p:=by unfold value;rw [actual_pf_symm]
lemma matPair_neg_local(A:Mat)(u v:Vec):matPair (-A) u v= -matPair A u v:=by
 simpa using matPair_smul (-1) A u v
lemma actual_CSstar_read(F:X→X→Mat)(u v:Vec)(μ:E5):triple μ (value F u v)=matPair (CSstar F μ) u v:=by
 fin_cases μ <;>norm_num [triple,value,read,pairAt,aa,ab,ba,bb,ca,cb,sgn,CSstar,CSslot,CS4,matPair_smul,matPair_add,matPair_sub,matPair_neg_local] <;> ring
/-- Original complete external-curvature F² mixed source, for arbitrary
skew gauge curvature pairs and fixed local nonround T=D². The previous
physical two-form/frame determinant input is supplied at each ordered
pair. This is not a general all-field nonlinear truncation statement. -/
theorem actual_all_CS(D:Mat)(F:X→X→Mat)(hd:D.det=1)(y:Vec)(E:Matrix I E5 ℝ)(μ m:E5)
 {a L:ℝ}(ap:0<a)(ha:a^2=qWarp (D*D) y)
 (angular:∀p q:P,star4wedge (beta D F E p) (beta D F E q) m=weightedStar D (read F p) (read F q) a y (E.col m)):
 L*allStress (L/sqrt a) (beta D F E) μ m=L^3/(2*qWarp (D*D) y)*matPair (CSstar F μ) (E.col m) (action (D*D) y):=by
 rw [actual_stress_sum]
 let f:=value F (E.col m) (action (D*D) y)
 let c:=L^3/(2*qWarp (D*D) y)
 have J(p q:P):L*GaugeMixedCSStress.rawStress (L/sqrt a) (beta D F E p) (beta D F E q) m=c*f p q:=by
   exact actual_RR_CS D (read F p) (read F q) hd y E m ap ha (angular p q)
 calc
   _=(1/2)*(∑p:P,∑q:P,(csSign μ p q:ℝ)*(L*GaugeMixedCSStress.rawStress (L/sqrt a) (beta D F E p) (beta D F E q) m)):=by
       simp only [mul_sum];apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _;ring
   _=c*((1/2)*(∑p:P,∑q:P,(csSign μ p q:ℝ)*f p q)):=by
       simp_rw [J,mul_sum];apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _;ring
   _=_:=by rw [actual_CS_sum μ f (actual_value_symm F _ _),actual_CSstar_read F (E.col m) (action (D*D) y) μ];unfold c;ring
#print axioms actual_pf_symm
#print axioms actual_CSstar_read
#print axioms actual_all_CS
end AdS5CFT4.Moduli.GaugeMixedCSAllPhysical
