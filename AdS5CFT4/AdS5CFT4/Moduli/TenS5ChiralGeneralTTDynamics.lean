import AdS5CFT4.Moduli.TenS5ChiralGeneralTTRead
noncomputable section
namespace AdS5CFT4.Moduli.ChiralGeneralTT
open Finset AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram
open AdS5CFT4.Moduli.ChiralHermitianScalarSource (rA rB)
open AdS5CFT4.Moduli.ChiralHermitianHessian (rawS)
open AdS5CFT4.Moduli.ChiralTTBackreaction (tf)
open scoped BigOperators
lemma alpha_data_path(A B:AData)(t:ℝ)(a b c:Axis):alpha (A+t•B) a b c=alpha A a b c+t*alpha B a b c:=by unfold alpha;simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>ring
lemma beta_data_path(A B:AData)(t:ℝ)(a b c:Axis):beta (A+t•B) a b c=beta A a b c+t*beta B a b c:=by unfold beta;simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>ring
lemma actual_data_r(A B:AData)(y:Vec)(t:ℝ)(i k:Axis):
 rA (A+t•B) y i k=rA A y i k+t*rA B y i k ∧
 rB (A+t•B) y i k=rB A y i k+t*rB B y i k:=by
 constructor
 · unfold rA;simp_rw [alpha_data_path]
   have E (a:Axis):y a*(alpha A a i k+t*alpha B a i k)=y a*alpha A a i k+t*(y a*alpha B a i k):=by ring
   simp_rw [E,sum_add_distrib,←mul_sum]
 · unfold rB;simp_rw [beta_data_path]
   have E (a:Axis):y a*(beta A a i k+t*beta B a i k)=y a*beta A a i k+t*(y a*beta B a i k):=by ring
   simp_rw [E,sum_add_distrib,←mul_sum]
def magPair(A B:AData):ℝ:=(masks.map fun m=>A m*B m).sum
lemma actual_mag_path(A B:AData)(t:ℝ):mag2 (A+t•B)=mag2 A+2*t*magPair A B+t^2*mag2 B:=by
 unfold mag2 magPair;norm_num [masks,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>ring
def dataBilin(A B:AData)(y:Vec)(i j:Axis):ℝ:=∑k:Axis,(rA A y i k*rA B y j k+rB A y i k*rB B y j k)
def dataPolar(A B:AData)(y:Vec)(i j:Axis):ℝ:=dataBilin A B y i j+dataBilin B A y i j
lemma actual_data_Spath(A B:AData)(y:Vec)(i j:Axis)(t:ℝ):rawS (A+t•B) y i j=rawS A y i j+t*dataPolar A B y i j+t^2*rawS B y i j:=by
 unfold rawS dataPolar dataBilin
 simp_rw [(actual_data_r A B y t _ _).1,(actual_data_r A B y t _ _).2]
 have E (k:Axis):(rA A y i k+t*rA B y i k)*(rA A y j k+t*rA B y j k)+(rB A y i k+t*rB B y i k)*(rB A y j k+t*rB B y j k)=
 (rA A y i k*rA A y j k+rB A y i k*rB A y j k)+t*(rA A y i k*rA B y j k+rB A y i k*rB B y j k)+t*(rA B y i k*rA A y j k+rB B y i k*rB A y j k)+t^2*(rA B y i k*rA B y j k+rB B y i k*rB B y j k):=by ring
 simp_rw [E,sum_add_distrib,←mul_sum];simp_rw [sum_add_distrib];ring
def HTpolar(A B:AData)(y:Vec)(i j:Axis):ℝ:=dataPolar A B y i j-4*magPair A B/5*P y i j
def alongData(A B:AData)(y:Vec)(i j:Axis)(t:ℝ):ℝ:=HT (A+t•B) y i j
lemma actual_HTpath(A B:AData)(y:Vec)(i j:Axis)(t:ℝ):alongData A B y i j t=HT A y i j+t*HTpolar A B y i j+t^2*HT B y i j:=by
 unfold alongData HT HTpolar;rw [actual_data_Spath,actual_mag_path];ring
lemma actual_data_jet(A B:AData)(y:Vec)(i j:Axis)(t:ℝ):HasDerivAt (alongData A B y i j) (HTpolar A B y i j+2*t*HT B y i j) t:=by
 have H:=((((hasDerivAt_id' t).mul_const (HTpolar A B y i j)).const_add (HT A y i j)).add ((hasDerivAt_pow 2 t).mul_const (HT B y i j)))
 convert H using 1
 · funext s;rw [actual_HTpath];simp <;>ring
 · simp <;>ring
lemma actual_data_second(A B:AData)(y:Vec)(i j:Axis)(t:ℝ):deriv (fun s=>deriv (alongData A B y i j) s) t=2*HT B y i j:=by
 have E:(fun s=>deriv (alongData A B y i j) s)=fun s:ℝ=>2*s*HT B y i j+HTpolar A B y i j:=by funext s;rw [(actual_data_jet A B y i j s).deriv];ring
 rw [E]
 have H:=((((hasDerivAt_id' t).const_mul 2).mul_const (HT B y i j)).const_add (HTpolar A B y i j)).deriv
 convert H using 1 <;>simp
lemma actual_data_scale(A:AData)(y:Vec)(t:ℝ)(i k:Axis):rA (t•A) y i k=t*rA A y i k ∧ rB (t•A) y i k=t*rB A y i k:=by
 have R:rA (0:AData) y i k=0:=by simp [rA,alpha]
 have S:rB (0:AData) y i k=0:=by simp [rB,beta]
 simpa [R,S] using actual_data_r (0:AData) A y t i k
lemma actual_mag_mass(A:AData):magPair A ((-3:ℝ)•A)= -3*mag2 A:=by unfold magPair mag2;norm_num [masks,Pi.smul_apply,smul_eq_mul] <;>ring
lemma actual_polar_mass(A:AData)(y:Vec)(i j:Axis):HTpolar A ((-3:ℝ)•A) y i j= -6*HT A y i j:=by
 have F:dataBilin A ((-3:ℝ)•A) y i j= -3*rawS A y i j:=by
  unfold dataBilin rawS;simp_rw [(actual_data_scale A y (-3) _ _).1,(actual_data_scale A y (-3) _ _).2];rw [mul_sum];apply sum_congr rfl;intro k _;ring
 have G:dataBilin ((-3:ℝ)•A) A y i j= -3*rawS A y i j:=by
  unfold dataBilin rawS;simp_rw [(actual_data_scale A y (-3) _ _).1,(actual_data_scale A y (-3) _ _).2];rw [mul_sum];apply sum_congr rfl;intro k _;ring
 unfold HTpolar dataPolar HT;rw [F,G,actual_mag_mass];ring
/-- Physical external covariant product rule at point, original
chiral mass □A=−3A. Contract true coefficient-space Hessian with
external signature sig and first derivative B. -/
def boxHT(A:AData)(B:Fin 5→AData)(sig:Fin 5→ℝ)(y:Vec)(i j:Axis):ℝ:=HTpolar A ((-3:ℝ)•A) y i j+∑u:Fin 5,sig u*deriv (fun t=>deriv (alongData A (B u) y i j) t) 0
lemma actual_boxHT(A:AData)(B:Fin 5→AData)(sig:Fin 5→ℝ)(y:Vec)(i j:Axis):boxHT A B sig y i j= -6*HT A y i j+2*dHT B sig y i j:=by
 unfold boxHT dHT;rw [actual_polar_mass];simp_rw [actual_data_second]
 have E (u:Fin 5):sig u*(2*HT (B u) y i j)=2*(sig u*HT (B u) y i j):=by ring
 simp_rw [E,←mul_sum]
/-- Original linear TT Einstein-minus-F5 row from actual k2 TT
metric equation: (12h−□h)/2, radius1, standard geometric EOM
coefficient supplied by previous InternalTTMass. Entire arbitrary
chiral Hermitian TT backreaction, at quadratic order only. -/
def boxCov(A:AData)(B:Fin 5→AData)(sig:Fin 5→ℝ)(y:Vec)(i j:Axis):ℝ:= -boxHT A B sig y i j/2
theorem actual_general_E6_TT(A:AData)(B:Fin 5→AData)(sig:Fin 5→ℝ)(warp tr:ℝ)(y:Vec)(hy:(∑a:Axis,y a^2)=1)(i j:Axis):
 (12*covTT A warp y i j-boxCov A B sig y i j)/2=tf y (matterRaw A B sig tr y) i j:=by
 unfold boxCov;rw [actual_covTT A warp y hy,actual_boxHT,actual_matterTT A B sig tr y hy];ring
#print axioms actual_mag_path
#print axioms actual_HTpath
#print axioms actual_data_jet
#print axioms actual_data_second
#print axioms actual_boxHT
#print axioms actual_general_E6_TT
end AdS5CFT4.Moduli.ChiralGeneralTT
