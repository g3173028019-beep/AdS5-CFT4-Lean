import AdS5CFT4.Protected.MixedKKHarmonicSlot
import AdS5CFT4.Protected.S5HighestWeight
import AdS5CFT4.Protected.PenroseAngularNorm
/-! The selected first complex transverse excitation is a genuine
ambient harmonic, with first-plane charge J but total angular degree
J+1. This is the half-BPS light KK branch, not the minimally coupled
dilaton (which has a different mass and conformal dimension). -/
noncomputable section
namespace AdS5CFT4.Protected.PenroseSphere
open RoundFive KK.Polarization MixedExchange MvPolynomial Finset
open AdS4CFT3.AngularCasimir
open Complex

def zPol:Six:=![1,I,0,0,0,0]
def wPol:Six:=![0,0,1,I,0,0]
lemma z_null:scalar zPol zPol=0:=by norm_num [scalar,zPol,Fin.sum_univ_succ,Complex.I_mul_I]
lemma wz_zero:scalar wPol zPol=0:=by norm_num [scalar,zPol,wPol,Fin.sum_univ_succ]
def firstPoly(k:ℕ):P:=lin wPol*lin zPol^k
theorem harmonic_first(k:ℕ):lap (firstPoly k)=0:=by
 rw [firstPoly,lap_mul,lap_lin,linpow_lap _ _ z_null,cross_linpow,wz_zero,map_zero]
 simp

theorem homogeneous_first(k:ℕ):(firstPoly k).IsHomogeneous (k+1):=by
 have Z:(lin zPol^k).IsHomogeneous k:=by simpa using (lin_hom zPol).pow k
 have X: (firstPoly k).IsHomogeneous (1+k):=(lin_hom wPol).mul Z
 simpa [Nat.add_comm] using X

theorem angular_first(k:ℕ):
 sphereCasimir (firstPoly k)=((k+1:ℕ):P)*((k+1:ℕ)+4:P)*firstPoly k:=by
 have Q:flatLaplacian (firstPoly k)=0:=by unfold flatLaplacian;rw [←dlap,harmonic_first]
 rw [sphereCasimir_harmonic_homogeneous _ _ Q (homogeneous_first k)]
 simp only [Fintype.card_fin]
 push_cast;ring

lemma z_coord(x:S):scalar zPol (real6 x)=x.val 0:=by
 apply Complex.ext <;>simp [scalar,zPol,real6,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]
lemma w_coord(x:S):scalar wPol (real6 x)=x.val 1:=by
 apply Complex.ext <;>simp [scalar,wPol,real6,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]

theorem original_wave(k:ℕ)(x:S):
 eval (real6 x) (firstPoly k)=wave k 1 0 x.val:=by
 rw [firstPoly,map_mul,map_pow,read_lin,read_lin,z_coord,w_coord]
 simp [wave,mul_comm]

lemma z_read:lin zPol=X 0+C I*X 1:=by simp [lin,zPol,Fin.sum_univ_succ]
lemma first_plane_z:planeRotation (0:Axis) (1:Axis) (lin zPol)=C I*lin zPol:=by
 rw [planeRotation,dlin,dlin,z_read]
 have E:(C I:P)*C I=C (-1:ℂ):=by rw [←map_mul,Complex.I_mul_I]
 simp only [zPol,Matrix.cons_val_zero,Matrix.cons_val_one,map_one,mul_one,mul_add,←mul_assoc,E,map_neg,neg_one_mul]
 ring
lemma first_plane_w:planeRotation (0:Axis) (1:Axis) (lin wPol)=0:=by
 simp [planeRotation,dlin,wPol]

theorem first_plane_charge(k:ℕ):
 planeRotation (0:Axis) (1:Axis) (firstPoly k)=C ((k:ℂ)*I)*firstPoly k:=by
 unfold firstPoly
 rw [planeRotation,pderiv_mul,pderiv_mul,pderiv_pow,pderiv_pow,dlin,dlin,dlin,dlin]
 simp only [show wPol (0:Axis)=0 from rfl,show wPol (1:Axis)=0 from rfl,
   show zPol (0:Axis)=1 from rfl,show zPol (1:Axis)=I from rfl,map_zero,map_one,zero_mul,zero_add,mul_one,map_mul]
 cases k with
 | zero=>simp
 | succ j=>
   rw [Nat.succ_sub_one,pow_succ (lin zPol) j]
   have E:=first_plane_z
   unfold planeRotation at E
   rw [dlin,dlin] at E
   simp only [show zPol (0:Axis)=1 from rfl,show zPol (1:Axis)=I from rfl,map_one,mul_one] at E
   push_cast
   simp only [map_add,map_one,map_natCast]
   linear_combination (norm:=ring_nf) (lin wPol)*lin zPol^j*((j:P)+1)*E

#print axioms harmonic_first
#print axioms angular_first
#print axioms original_wave
#print axioms first_plane_charge
end AdS5CFT4.Protected.PenroseSphere
