import Mathlib
noncomputable section
namespace AdS5CFT4.Moduli.CoulombStringReflection
open Matrix Complex
open scoped Matrix
abbrev B2:=Matrix (Fin 2) (Fin 2) ℂ
abbrev B4:=Matrix (Fin 2⊕Fin 2) (Fin 2⊕Fin 2) ℂ
abbrev X4:=Fin 4→ℂ
def dot (x v:X4):ℂ:= -(x 0*v 0)+x 1*v 1+x 2*v 2+x 3*v 3
def sc (c:ℂ):B2:=c • (1:B2)
def A (x:X4):B2:=!![x 0+x 3,x 1-I*x 2;x 1+I*x 2,x 0-x 3]
def B (x:X4):B2:=!![-x 0+x 3,x 1-I*x 2;x 1+I*x 2,-x 0-x 3]
def slash (x:X4):B4:=fromBlocks 0 (A x) (B x) 0
lemma BA (x:X4):B x*A x=sc (dot x x):=by
 ext i j;fin_cases i <;>fin_cases j <;>simp [A,B,sc,dot,mul_apply,one_apply,Fin.sum_univ_two] <;>ring_nf <;>simp [I_sq] <;>ring
lemma crossR (x v:X4):B x*A v+B v*A x=sc (2*dot x v):=by
 ext i j;fin_cases i <;>fin_cases j <;>simp [A,B,sc,dot,mul_apply,one_apply,Fin.sum_univ_two] <;>ring_nf <;>simp [I_sq] <;>ring

def ep:B2:=!![0,-1;1,0]
lemma ep_sq:ep*ep= -1:=by ext i j;fin_cases i <;>fin_cases j <;>norm_num [ep,mul_apply,one_apply,Fin.sum_univ_two]
lemma ep_A (x:X4):ep*(A x)ᵀ*ep=B x:=by
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> norm_num [ep,A,B,Function.swap] <;> ring
lemma ep_B (x:X4):ep*(B x)ᵀ*ep=A x:=by
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> norm_num [ep,A,B,Function.swap] <;> ring

def charge:B4:=fromBlocks ep 0 0 (-ep)
def chargeInv:B4:=fromBlocks (-ep) 0 0 ep
def sharp (M:B4):B4:=charge*Mᵀ*chargeInv
lemma CI_K:chargeInv*charge=1:=by simp [charge,chargeInv,fromBlocks_multiply,fromBlocks_one,ep_sq]
lemma K_CI:charge*chargeInv=1:=by simp [charge,chargeInv,fromBlocks_multiply,fromBlocks_one,ep_sq]
lemma sharp_one:sharp 1=1:=by simp [sharp,K_CI]
lemma sharp_mul (M N:B4):sharp (M*N)=sharp N*sharp M:=by
 unfold sharp
 rw [transpose_mul]
 calc
  _=charge * (Nᵀ * (chargeInv*charge) * Mᵀ) * chargeInv:=by rw [CI_K,mul_one] <;> simp only [mul_assoc]
  _=_:=by simp only [mul_assoc]
lemma sharp_off (c d:ℂ)(x:X4):sharp (fromBlocks 0 (c • A x) (d • B x) 0)=fromBlocks 0 (d • A x) (c • B x) 0:=by
 unfold sharp charge chargeInv
 rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
 simp only [transpose_zero,mul_zero,zero_mul,zero_add,add_zero,transpose_smul,smul_mul_assoc,mul_smul_comm]
 simp only [neg_mul,mul_neg,neg_neg,ep_A,ep_B,smul_zero]

def e (x:X4):B4:=fromBlocks 1 (-A x) 0 1
def ei (x:X4):B4:=fromBlocks 1 (A x) 0 1
lemma e_ei (x:X4):e x*ei x=1:=by simp [e,ei,fromBlocks_multiply,fromBlocks_one]
lemma ei_e (x:X4):ei x*e x=1:=by simp [e,ei,fromBlocks_multiply,fromBlocks_one]
lemma sharp_e (x:X4):sharp (e x)=fromBlocks 1 0 (-B x) 1:=by
 simp [sharp,e,charge,chargeInv,fromBlocks_transpose,fromBlocks_multiply,ep_sq,ep_A]
lemma sharp_cancel (x:X4):sharp (ei x)*sharp (e x)=1:=by rw [←sharp_mul,e_ei,sharp_one]

def U0 (z ξ:ℂ):B4:=fromBlocks 1 0 0 (sc (-(ξ^2*z^2)))
def U (x:X4)(z ξ:ℂ):B4:=fromBlocks 1 (-A x) (-B x) (sc (dot x x-ξ^2*z^2))
def dU (x v:X4):B4:=fromBlocks 0 (-A v) (-B v) (sc (2*dot x v))
lemma U_fact (x:X4)(z ξ:ℂ):sharp (e x)*U0 z ξ*e x=U x z ξ:=by
 rw [sharp_e]
 simp [e,U0,U,fromBlocks_multiply,BA,sc,←add_smul,sub_eq_add_neg]
 module

def D0:B4:=fromBlocks (sc (1/2)) 0 0 (sc (-(1/2)))
def diagZ (z:ℂ):B4:=fromBlocks (sc z) 0 0 1
def time0 (z:ℂ)(v:X4):B4:=fromBlocks 0 (z^2 • A v) (B v) 0
def timeN (x v:X4)(z:ℂ):B4:=ei x*time0 z v*e x
def spaceN (x:X4):B4:=ei x*D0*e x
lemma slash_scaling {z:ℂ}(zn:z≠0)(v:X4):
 z • (diagZ z*slash v*diagZ z⁻¹)=time0 z v:=by
 simp [diagZ,slash,time0,sc,fromBlocks_multiply,fromBlocks_smul,smul_mul_assoc,mul_smul_comm,smul_smul,zn,pow_two,mul_comm]
/-- g'= (1+P·x)diag(zI,I), scalar multiple of the physical coset representative. Multiplication by z equals 2z² times j_tau, since moving K_tau=slash(v)/(2z). -/
theorem actual_time_current {z:ℂ}(zn:z≠0)(x v:X4):
 z • ((ei x*diagZ z)*slash v*(diagZ z⁻¹*e x))=timeN x v z:=by
 calc
  _=ei x*(z • (diagZ z*slash v*diagZ z⁻¹))*e x:=by simp only [smul_mul_assoc,mul_smul_comm,mul_assoc]
  _=_:=by rw [slash_scaling zn];rfl
lemma D_scaling {z:ℂ}(zn:z≠0):diagZ z*D0*diagZ z⁻¹=D0:=by
 simp [diagZ,D0,sc,fromBlocks_multiply,smul_mul_assoc,mul_smul_comm,smul_smul,zn,mul_comm,mul_left_comm,mul_assoc]
theorem actual_space_current {z:ℂ}(zn:z≠0)(x:X4):
 (ei x*diagZ z)*D0*(diagZ z⁻¹*e x)=spaceN x:=by
 unfold spaceN
 rw [show (ei x*diagZ z)*D0*(diagZ z⁻¹*e x)=ei x*(diagZ z*D0*diagZ z⁻¹)*e x by noncomm_ring,D_scaling zn]

lemma pull_left (x:X4)(C T:B4):
 sharp (ei x*C*e x)*(sharp (e x)*T*e x)=sharp (e x)*(sharp C*T)*e x:=by
 rw [sharp_mul,sharp_mul]
 calc
  _=sharp (e x)*sharp C*(sharp (ei x)*sharp (e x))*T*e x:=by noncomm_ring
  _=_:=by rw [sharp_cancel,mul_one];noncomm_ring
lemma pull_right (x:X4)(C T:B4):
 (sharp (e x)*T*e x)*(ei x*C*e x)=sharp (e x)*(T*C)*e x:=by
 calc
  _=sharp (e x)*T*(e x*ei x)*C*e x:=by noncomm_ring
  _=_:=by rw [e_ei,mul_one];noncomm_ring
lemma sharp_D:sharp D0=D0:=by
 simp [sharp,D0,sc,charge,chargeInv,fromBlocks_transpose,fromBlocks_multiply,transpose_smul,smul_mul_assoc,mul_smul_comm,smul_smul,ep_sq]
lemma D_comm (z ξ:ℂ):D0*U0 z ξ=U0 z ξ*D0:=by
 simp [D0,U0,sc,fromBlocks_multiply,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]
theorem actual_space_reflection (x:X4)(z ξ:ℂ):sharp (spaceN x)*U x z ξ=U x z ξ*spaceN x:=by
 rw [←U_fact];unfold spaceN
 rw [pull_left,pull_right,sharp_D,D_comm]
lemma time0_sharp (z:ℂ)(v:X4):sharp (time0 z v)=fromBlocks 0 (A v) (z^2 • B v) 0:=by
 simpa [time0] using sharp_off (z^2) 1 v
lemma time_core (z ξ:ℂ)(v:X4):
 sharp (time0 z v)*U0 z ξ+U0 z ξ*time0 z v=((1-ξ^2)*z^2) • slash v:=by
 rw [time0_sharp]
 simp [time0,U0,sc,slash,fromBlocks_multiply,fromBlocks_add,fromBlocks_smul,smul_mul_assoc,mul_smul_comm,smul_smul,←add_smul]
 constructor <;> module
lemma transport (x v:X4):sharp (e x)*slash v*e x= -dU x v:=by
 rw [sharp_e]
 simp [e,slash,dU,sc,fromBlocks_multiply,fromBlocks_neg,sub_eq_add_neg]
 congr 1
 rw [←neg_add,add_comm (B v*A x),crossR,sc]
theorem actual_time_reflection (x v:X4)(z ξ:ℂ):
 sharp (timeN x v z)*U x z ξ+U x z ξ*timeN x v z=(z^2*(ξ^2-1)) • dU x v:=by
 rw [←U_fact];unfold timeN
 rw [pull_left,pull_right]
 calc
  _=sharp (e x)*(sharp (time0 z v)*U0 z ξ+U0 z ξ*time0 z v)*e x:=by noncomm_ring
  _=_:=by rw [time_core,mul_smul_comm,smul_mul_assoc,transport];module

lemma dot_jet (x:ℝ→X4){v:X4}{t:ℝ}(J:HasDerivAt x v t):HasDerivAt (fun s=>dot (x s) (x s)) (2*dot (x t) v) t:=by
 have J0:=hasDerivAt_pi.mp J 0;have J1:=hasDerivAt_pi.mp J 1;have J2:=hasDerivAt_pi.mp J 2;have J3:=hasDerivAt_pi.mp J 3
 have H:=(((J0.mul J0).neg.add (J1.mul J1)).add (J2.mul J2)).add (J3.mul J3)
 apply H.congr_deriv
 unfold dot;ring
lemma A_jet (x:ℝ→X4){v:X4}{t:ℝ}(J:HasDerivAt x v t):HasDerivAt (fun s=>A (x s)) (A v) t:=by
 have J0:=hasDerivAt_pi.mp J 0;have J1:=hasDerivAt_pi.mp J 1;have J2:=hasDerivAt_pi.mp J 2;have J3:=hasDerivAt_pi.mp J 3
 apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
 fin_cases i <;>fin_cases j
 · convert J0.add J3 using 1 <;> first | (funext t; simp [A,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]) | (simp [A])
 · convert J1.sub (J2.const_mul I) using 1 <;> first | (funext t; simp [A,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]) | (simp [A])
 · convert J1.add (J2.const_mul I) using 1 <;> first | (funext t; simp [A,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]) | (simp [A])
 · convert J0.sub J3 using 1 <;> first | (funext t; simp [A,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]) | (simp [A])
lemma B_jet (x:ℝ→X4){v:X4}{t:ℝ}(J:HasDerivAt x v t):HasDerivAt (fun s=>B (x s)) (B v) t:=by
 have J0:=hasDerivAt_pi.mp J 0;have J1:=hasDerivAt_pi.mp J 1;have J2:=hasDerivAt_pi.mp J 2;have J3:=hasDerivAt_pi.mp J 3
 apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
 fin_cases i <;>fin_cases j
 · convert J0.neg.add J3 using 1 <;> first | (funext t; simp [B,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]) | (simp [B])
 · convert J1.sub (J2.const_mul I) using 1 <;> first | (funext t; simp [B,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]) | (simp [B])
 · convert J1.add (J2.const_mul I) using 1 <;> first | (funext t; simp [B,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]) | (simp [B])
 · convert J0.neg.sub J3 using 1 <;> first | (funext t; simp [B,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]) | (simp [B])
theorem actual_reflection_jet (x:ℝ→X4){v:X4}{t:ℝ}(J:HasDerivAt x v t)(z ξ:ℂ):HasDerivAt (fun s=>U (x s) z ξ) (dU (x t) v) t:=by
 apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
 rcases i with i|i <;>rcases j with j|j
 · simpa [U,dU] using (hasDerivAt_const t ((1:B2) i j))
 · convert (hasDerivAt_pi.mp (hasDerivAt_pi.mp (A_jet x J) i) j).neg using 1 <;> first | (funext u;simp [U,Pi.neg_apply]) | (simp [U,dU])
 · convert (hasDerivAt_pi.mp (hasDerivAt_pi.mp (B_jet x J) i) j).neg using 1 <;> first | (funext u;simp [U,Pi.neg_apply]) | (simp [U,dU])
 · simpa [U,dU,sc] using ((dot_jet x J).sub_const (ξ^2*z^2)).mul_const ((1:B2) i j)
 
theorem bad_flat_sign (d T S:B4)(h:d=(2:ℂ) • (T*S-S*T)):
 (2:ℂ) • d+((2:ℂ) • T)*((2:ℂ) • S)-((2:ℂ) • S)*((2:ℂ) • T)=(8:ℂ) • (T*S-S*T):=by
 rw [h];simp only [smul_mul_assoc,mul_smul_comm,smul_smul];module
theorem correct_flat_sign (d T S:B4)(h:d=(2:ℂ) • (T*S-S*T)):
 (-2:ℂ) • d+((-2:ℂ) • T)*((-2:ℂ) • S)-((-2:ℂ) • S)*((-2:ℂ) • T)=0:=by
 rw [h];simp only [smul_mul_assoc,mul_smul_comm,smul_smul];module
#print axioms BA
#print axioms actual_time_current
#print axioms actual_space_reflection
#print axioms actual_time_reflection
#print axioms actual_reflection_jet
#print axioms bad_flat_sign
#print axioms correct_flat_sign
end AdS5CFT4.Moduli.CoulombStringReflection
