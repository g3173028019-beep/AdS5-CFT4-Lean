import AdS5CFT4.SUSY.BoundaryFreeFermionWick
import AdS5CFT4.SUSY.BoundaryFreeMajoranaFactor
/-! Normal stress of the original massless kinetic field, from the
adjoint and ordinary Dirac equations. The two crossed Gaussian
contractions of the antisymmetrized stress give half the AB−AA
difference: the other two contractions equal these by trace
cyclicity. The real-Gaussian Wick half factor from the original
MW bilinear is kept distinct from the chiral and boundary gates. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.BoundaryFree
open IIBSpin
theorem normal_stress_onshell (L R:Fin 4→ℂ)
 (hl:∑i:Fin 4,L i=0)(hr:∑i:Fin 4,R i=0):
 (L 3-R 3)/2= -(∑i:Fin 3,(L i.castSucc-R i.castSucc))/2:=by
 rw [Fin.sum_univ_castSucc] at hl hr
 rw [Finset.sum_sub_distrib]
 have hl':L 3= -(∑i:Fin 3,L i.castSucc):=by
  change (∑i:Fin 3,L i.castSucc)+L 3=0 at hl
  linear_combination hl
 have hr':R 3= -(∑i:Fin 3,R i.castSucc):=by
  change (∑i:Fin 3,R i.castSucc)+R 3=0 at hr
  linear_combination hr
 rw [hl',hr'];ring
def AA(r:ℝ):ℂ:=∑i:Fin 3,∑j:Fin 3,Matrix.trace
 (gamma3 i*fBD (axis r) i*gamma3 j*fBD (axis r) j)
def AB(r:ℝ):ℂ:=∑i:Fin 3,∑j:Fin 3,Matrix.trace
 (gamma3 i*fBDD (axis r) i j*gamma3 j*fB (axis r))
theorem actual_AA(r:ℝ)(h:r≠0):AA r=(fScale r 4)^2*8:=by
 unfold AA
 rw [←actual_AA_sum]
 simp only [actual_fBD_axis r h,AAterm,mul_smul_comm,smul_mul_assoc,smul_smul,Matrix.trace_smul,smul_eq_mul]
 simp only [Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 ring
theorem actual_AB(r:ℝ)(h:r≠0):AB r=fScale r 5*fScale r 3*32:=by
 unfold AB
 rw [←actual_AB_sum]
 simp only [actual_fBDD_axis r h,actual_fB_axis r h,ABterm,mul_smul_comm,smul_mul_assoc,smul_smul,Matrix.trace_smul,smul_eq_mul]
 simp only [Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 ring
def complexDisplacement(r:ℝ):ℂ:=(AB r-AA r)/2
theorem actual_complex_stress(r:ℝ)(h:r≠0):complexDisplacement r=12/(Real.pi:ℂ)^4/(r:ℂ)^8:=by
 unfold complexDisplacement
 rw [actual_AB r h,actual_AA r h]
 have hr:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr h
 have hp:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
 unfold fScale c4
 push_cast
 field_simp [hr,hp]
 ring
def realDisplacement(r:ℝ):ℂ:=complexDisplacement r/2
theorem actual_real_stress(r:ℝ)(h:r≠0):realDisplacement r=6/(Real.pi:ℂ)^4/(r:ℂ)^8:=by
 rw [realDisplacement,actual_complex_stress r h];ring
#print axioms normal_stress_onshell
#print axioms actual_complex_stress
#print axioms actual_real_stress
end AdS5CFT4.SUSY.BoundaryFree
