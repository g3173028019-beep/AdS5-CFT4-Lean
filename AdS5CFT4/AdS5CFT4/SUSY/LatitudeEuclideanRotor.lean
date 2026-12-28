import AdS5CFT4.SUSY.LatitudeEuclideanGenerators
/-! Exact finite form and inverse of the selected Euclidean
Killing spinor transports in the two σ₂ eigencomponents. The
full coordinate KSE background is the classical input (A.2–A.3);
here all rotor and Clifford sandwich identities are established
rather than treating matrix exponentials as abstract commuting
objects. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Latitude

def rot(a b:ℂ)(G:M32):M32:=a • (1:M32)+b • G
lemma rot_mul(a b c d:ℂ)(G:M32):
 rot a b G*rot c d G=(a*c) • (1:M32)+(a*d+b*c) • G+(b*d) • (G*G):=by
 unfold rot
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one]
 module
lemma rot_sandwich(a b:ℂ)(G J:M32):
 rot a b G*J*rot a b G=(a*a) • J+(a*b) • (G*J+J*G)+(b*b) • (G*J*G):=by
 unfold rot
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one]
 module
lemma rot_inverse(a b ε:ℂ)(G:M32)(h:G*G=ε • 1)(h0:a*a-ε*(b*b)=1):
 rot a b G*rot a (-b) G=1:=by
 rw [rot_mul,h,smul_smul,show a*(-b)+b*a=0 by ring,zero_smul,add_zero,←add_smul]
 have E:a*a+b*(-b)*ε=1:=by linear_combination h0
 rw [E,one_smul]
lemma rot_anti(a b ε:ℂ)(G J:M32)(h:G*G=ε • 1)(hJ:G*J= -(J*G))(h0:a*a-ε*(b*b)=1):
 rot a b G*J*rot a b G=J:=by
 rw [rot_sandwich]
 have E:G*J*G= -(ε • J):=by
  rw [hJ,neg_mul,mul_assoc,h,mul_smul_comm,mul_one]
 rw [E,hJ,neg_add_cancel,smul_zero,add_zero,smul_neg,smul_smul,←sub_eq_add_neg,←sub_smul]
 have F:a*a-b*b*ε=1:=by linear_combination h0
 rw [F,one_smul]
lemma rot_comm(a b ε:ℂ)(G J:M32)(h:G*G=ε • 1)(hJ:G*J=J*G):
 rot a b G*J*rot a b G=(a*a+ε*(b*b)) • J+(2*a*b) • (G*J):=by
 rw [rot_sandwich]
 have E:G*J*G=ε • J:=by rw [hJ,mul_assoc,h,mul_smul_comm,mul_one]
 rw [E,smul_smul,←hJ]
 module
lemma rot_commute(a b c d:ℂ)(G J:M32)(h:G*J=J*G):
 rot a b G*rot c d J=rot c d J*rot a b G:=by
 unfold rot
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one,h]
 module

def Rrot(x:ℝ):M32:=rot (Real.cosh (x/2):ℂ) (Real.sinh (x/2):ℂ) KR
def Trot(x:ℝ):M32:=rot (Real.cos (x/2):ℂ) (Real.sin (x/2):ℂ) KS
lemma R_identity(x:ℝ):
 (Real.cosh (x/2):ℂ)*(Real.cosh (x/2):ℂ)-(Real.sinh (x/2):ℂ)*(Real.sinh (x/2):ℂ)=1:=by
 exact_mod_cast (show Real.cosh (x/2)*Real.cosh (x/2)-Real.sinh (x/2)*Real.sinh (x/2)=1 by
  simpa [pow_two] using Real.cosh_sq_sub_sinh_sq (x/2))
lemma T_identity(x:ℝ):
 (Real.cos (x/2):ℂ)*(Real.cos (x/2):ℂ)+(Real.sin (x/2):ℂ)*(Real.sin (x/2):ℂ)=1:=by
 exact_mod_cast (show Real.cos (x/2)*Real.cos (x/2)+Real.sin (x/2)*Real.sin (x/2)=1 by
  simpa [pow_two,add_comm] using Real.sin_sq_add_cos_sq (x/2))
lemma R_neg(x:ℝ):Rrot (-x)=rot (Real.cosh (x/2):ℂ) (-(Real.sinh (x/2):ℂ)) KR:=by
 simp [Rrot,neg_div]
lemma T_neg(x:ℝ):Trot (-x)=rot (Real.cos (x/2):ℂ) (-(Real.sin (x/2):ℂ)) KS:=by
 simp [Trot,neg_div]
lemma R_inverse(x:ℝ):Rrot x*Rrot (-x)=1:=by
 rw [R_neg,Rrot]
 apply rot_inverse _ _ 1 _ (by rw [KR_sq,one_smul])
 simpa using R_identity x
lemma T_inverse(x:ℝ):Trot x*Trot (-x)=1:=by
 rw [T_neg,Trot]
 apply rot_inverse _ _ (-1) _ (by rw [KS_sq,neg_one_smul])
 simpa using T_identity x
lemma R_T_commute(x y:ℝ):Rrot x*Trot y=Trot y*Rrot x:=rot_commute _ _ _ _ _ _ KR_KS

lemma R_sandwich_anti(x:ℝ)(J:M32)(h:KR*J= -(J*KR)):Rrot x*J*Rrot x=J:=by
 unfold Rrot
 apply rot_anti _ _ 1 _ _ (by rw [KR_sq,one_smul]) h
 simpa using R_identity x
lemma T_sandwich_anti(x:ℝ)(J:M32)(h:KS*J= -(J*KS)):Trot x*J*Trot x=J:=by
 unfold Trot
 apply rot_anti _ _ (-1) _ _ (by rw [KS_sq,neg_one_smul]) h
 simpa using T_identity x

lemma R_half_cosh(x:ℝ):
 (Real.cosh (x/2):ℂ)*(Real.cosh (x/2):ℂ)+(Real.sinh (x/2):ℂ)*(Real.sinh (x/2):ℂ)=Real.cosh x:=by
 exact_mod_cast (show Real.cosh (x/2)*Real.cosh (x/2)+Real.sinh (x/2)*Real.sinh (x/2)=Real.cosh x by
  rw [show x=x/2+x/2 by ring,Real.cosh_add] <;> ring)
lemma R_half_sinh(x:ℝ):2*(Real.cosh (x/2):ℂ)*(Real.sinh (x/2):ℂ)=Real.sinh x:=by
 exact_mod_cast (show 2*Real.cosh (x/2)*Real.sinh (x/2)=Real.sinh x by
  nth_rw 3 [show x=x/2+x/2 by ring]
  rw [Real.sinh_add];ring)
lemma T_half_cos(x:ℝ):
 (Real.cos (x/2):ℂ)*(Real.cos (x/2):ℂ)-(Real.sin (x/2):ℂ)*(Real.sin (x/2):ℂ)=Real.cos x:=by
 exact_mod_cast (show Real.cos (x/2)*Real.cos (x/2)-Real.sin (x/2)*Real.sin (x/2)=Real.cos x by
  rw [←Real.cos_add];congr 1;ring)
lemma T_half_sin(x:ℝ):2*(Real.cos (x/2):ℂ)*(Real.sin (x/2):ℂ)=Real.sin x:=by
 exact_mod_cast (show 2*Real.cos (x/2)*Real.sin (x/2)=Real.sin x by
  nth_rw 3 [show x=x/2+x/2 by ring]
  rw [Real.sin_add];ring)
lemma R_sandwich_comm(x:ℝ)(J:M32)(h:KR*J=J*KR):
 Rrot x*J*Rrot x=(Real.cosh x:ℂ) • J+(Real.sinh x:ℂ) • (KR*J):=by
 rw [Rrot,rot_comm _ _ 1 _ _ (by rw [KR_sq,one_smul]) h,one_mul,R_half_cosh,R_half_sinh]
lemma T_sandwich_comm(x:ℝ)(J:M32)(h:KS*J=J*KS):
 Trot x*J*Trot x=(Real.cos x:ℂ) • J+(Real.sin x:ℂ) • (KS*J):=by
 rw [Trot,rot_comm _ _ (-1) _ _ (by rw [KS_sq,neg_one_smul]) h,neg_mul,one_mul,←sub_eq_add_neg,T_half_cos,T_half_sin]

def ETransport(ρ θ:ℝ):M32:=Rrot ρ*Trot θ
theorem E_inverse(ρ θ:ℝ):ETransport ρ θ*ETransport (-ρ) (-θ)=1:=by
 unfold ETransport
 rw [show (Rrot ρ*Trot θ)*(Rrot (-ρ)*Trot (-θ))=Rrot ρ*(Trot θ*Rrot (-ρ))*Trot (-θ) by noncomm_ring,
  ←R_T_commute,show Rrot ρ*(Rrot (-ρ)*Trot θ)*Trot (-θ)=
   (Rrot ρ*Rrot (-ρ))*(Trot θ*Trot (-θ)) by noncomm_ring,R_inverse,T_inverse,mul_one]
#print axioms E_inverse
#print axioms R_sandwich_comm
#print axioms T_sandwich_comm
end AdS5CFT4.SUSY.IIBSpin.Latitude
