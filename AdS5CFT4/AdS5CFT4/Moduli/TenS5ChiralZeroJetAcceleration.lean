import AdS5CFT4.Moduli.TenS5ChiralNonroundGeneralJet
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
noncomputable section
namespace AdS5CFT4.Moduli.ChiralZeroJetAcceleration
open Real Finset AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralNonroundGeneralJet
open AdS5CFT4.Moduli.ChiralNonroundKinetic (ThreeR)
open scoped BigOperators ContDiff
def clock(x:ℝ):ℝ:=x^2/2
lemma actual_clockJet(x:ℝ):HasDerivAt clock x x:=by
 have I:HasDerivAt (fun t:ℝ=>t) 1 x:=hasDerivAt_id' x
 unfold clock;apply ((I.fun_pow 2).div_const 2).congr_deriv;norm_num <;>ring
/-- At clock 0, dφ/dx=0 and d²φ/dx²=f′(0) for genuinely C² f.
Composition is a controlled selected local normal acceleration. -/
theorem actual_acceleration(f:ℝ→ℝ)(hf:ContDiff ℝ 2 f):
 deriv (fun t=>deriv (fun x=>f (clock x)) t) 0=deriv f 0:=by
 have D:Differentiable ℝ f:=hf.differentiable (by norm_num)
 have E:(fun t=>deriv (fun x=>f (clock x)) t)=(fun t=>deriv f (clock t)*t):=by
   funext t;exact (((D (clock t)).hasDerivAt).comp t (actual_clockJet t)).deriv
 rw [E]
 have DD:Differentiable ℝ (deriv f):=by unfold deriv;fun_prop
 have J:DifferentiableAt ℝ (fun x=>deriv f (clock x)) 0:=by
   exact (DD (clock 0)).comp 0 (actual_clockJet 0).differentiableAt
 have K:=J.hasDerivAt.fun_mul (hasDerivAt_id' (0:ℝ))
 rw [K.deriv];simp [clock]
/-- Exact actual smooth BHS lower C2 data over regular diagonal path.
All first derivative factorization already verified in GeneralJet. -/
lemma actual_smooth_form(F G:ThreeR)(d s y:Vec)(hd:∀i,0<d i)(regular:∀t,Δpath d s y t≠0)(i j:Axis):
 ContDiff ℝ 2 (fun t=>cPath F G d s y t i j):=by
 have A:ContDiff ℝ 2 (fun t=>numer F G d s y t i j):=by unfold numer zPath dPath;apply ContDiff.sum;intro c _;fun_prop
 have B:ContDiff ℝ 2 (Δpath d s y):=by unfold Δpath zPath dPath;apply ContDiff.sum;intro c _;fun_prop
 have DC (k:Axis):ContDiff ℝ 2 (fun t=>dPath d s t k):=by unfold dPath;fun_prop
 have J:ContDiff ℝ 2 (fun t=>den d s y t i j):=by unfold den;exact (B.mul (DC i)).mul (DC j)
 unfold cPath;exact A.div J (fun t=>mul_ne_zero (mul_ne_zero (regular t) (actual_positive d s hd t i).ne') (actual_positive d s hd t j).ne')
/-- True C2 acceleration at zero first derivative, normalized by
physical a d_i d_j. Arbitrary real α or β form, A fixed and B=0. -/
theorem actual_chiral_acc(F:ThreeR)(d s y n:Vec)(hd:∀i,0<d i)(regular:∀t,Δpath d s y t≠0){a:ℝ}(ap:0<a)(ha:a^2=Δ0 d y)(z:∀i,z0 d y i=a*n i)(i j:Axis):
 a*d i*d j*deriv (fun t=>deriv (fun x=>cPath F (fun _ _ _=>0) d s y (clock x) i j) t) 0=
 response F (fun _ _ _=>0) s n (q d s y) i j:=by
 rw [actual_acceleration (fun t=>cPath F (fun _ _ _=>0) d s y t i j) (actual_smooth_form _ _ d s y hd regular i j)]
 exact actual_normalized_jet F _ d s y n (fun i=>(hd i).ne') ap.ne' ha z i j
/-- Physical T_ii=d_i(x)^2 under the same actual clock acceleration;
selected □T at spacelike normal coordinate gives 2 s_i t_i. -/
theorem actual_Tacc(d s:Vec)(i:Axis):
 deriv (fun t=>deriv (fun x=>(dPath d s (clock x) i)^2) t) 0=2*s i*(d i)^2:=by
 have smooth:ContDiff ℝ 2 (fun t=>(dPath d s t i)^2):=by unfold dPath;fun_prop
 rw [actual_acceleration _ smooth]
 have H:HasDerivAt (fun t=>(dPath d s t i)^2) (2*s i*(d i)^2) 0:=by
   apply ((actual_djet d s i).fun_pow 2).congr_deriv;rw [actual_d0];norm_num <;>ring
 exact H.deriv
#print axioms actual_clockJet
#print axioms actual_acceleration
#print axioms actual_smooth_form
#print axioms actual_chiral_acc
#print axioms actual_Tacc
end AdS5CFT4.Moduli.ChiralZeroJetAcceleration
