import AdS5CFT4.SUSY.CylinderQuaternionSpin
/-! The real spin lift is not merely a quaternion-shaped
matrix: its conjugation on actual Clifford vectors gives
the adjoint rotation between the two measured tangent frames. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Cylinder
open Matrix Quaternion
open AdS4CFT3.OneLoop.Frame
open scoped Quaternion
def pureSlash(q:H):M32:=(q.imI:ℂ) • sp 0+(q.imJ:ℂ) • sp 1+(q.imK:ℂ) • sp 2
lemma Jvol(i:Fin 3):J i*vol=sp i:=by
 unfold J
 rw [neg_mul,mul_assoc,vol_sq,mul_neg,mul_one,neg_neg]
lemma qLift_slash(q:H):qLift q*vol=(q.re:ℂ) • vol+pureSlash q:=by
 unfold qLift pureSlash
 simp only [add_mul,smul_mul_assoc,one_mul,Jvol]
 abel
lemma adjoint_pure(q:H)(i:Fin 3):(star q*axis i*q).re=0:=by
 have E:star (axis i)= -(axis i):=by fin_cases i <;>ext <;>simp [axis]
 have K:star (star q*axis i*q)= -(star q*axis i*q):=by
  rw [star_mul,star_mul,star_star,E,neg_mul,mul_neg,mul_assoc]
 have F:=congrArg (fun x:H=>x.re) K
 simp only [Quaternion.re_star,Quaternion.re_neg] at F
 linarith
theorem qLift_inverse{q:H}(hq:‖q‖=1):qLift (star q)*qLift q=1:=by
 rw [←actual_spin_quaternion,Quaternion.star_mul_self,Quaternion.normSq_eq_norm_mul_self,hq,one_mul]
 exact qLift_one
theorem actual_frame_rotation{q:H}(hq:‖q‖=1)(i:Fin 3):
 q*(star q*axis i*q)=AdS5CFT4.SUSY.Cylinder.rightFrame i q:=by
 unfold AdS5CFT4.SUSY.Cylinder.rightFrame
 rw [←mul_assoc q,←mul_assoc q,Quaternion.self_mul_star,
 Quaternion.normSq_eq_norm_mul_self,hq,one_mul]
 simp
theorem actual_clifford_rotation(q:H)(i:Fin 3):
 qLift (star q)*sp i*qLift q=pureSlash (star q*axis i*q):=by
 calc
  _=(qLift (star q)*qLift (axis i))*(vol*qLift q):=by rw [←Jvol i,←qLift_axis i];noncomm_ring
  _=qLift (star q*axis i*q)*vol:=by
   rw [←actual_spin_quaternion,←qLift_vol q,←mul_assoc,←actual_spin_quaternion]
  _=_:=by rw [qLift_slash,adjoint_pure,Complex.ofReal_zero,zero_smul,zero_add]
#print axioms qLift_inverse
#print axioms actual_frame_rotation
#print axioms actual_clifford_rotation
end AdS5CFT4.SUSY.IIBSpin.Cylinder
