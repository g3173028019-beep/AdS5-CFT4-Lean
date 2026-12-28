import AdS5CFT4.Protected.HopfCPCurvature
import AdS5CFT4.Protected.ContactParameters

/-! Actual CP² Kähler top-form density in the affine chart
and its measured R⁴ integral. Here J=dA/2 is independently
identified with the true horizontal Hopf-induced metric.
The CP² complementary CP¹ carries no four-dimensional volume;
the chart integral is the geometric top-form period in this
usual atlas interpretation, not a global manifold construction. -/
noncomputable section
namespace AdS5CFT4.Protected.HopfT
open Real MeasureTheory Finset
open AdS5CFT4.Protected.Witten (E)
open AdS5CFT4.Protected.Witten.Contact (centered)
open scoped BigOperators

def basisU(i:Fin 4):U:=fun j=>if j=i then 1 else 0
def Fslot(u:U)(i j:Fin 4):ℝ:=curvature u (basisU i) (basisU j)
def kahlerVolume(u:U):ℝ:=
    (Fslot u 0 1*Fslot u 2 3-Fslot u 0 2*Fslot u 1 3+Fslot u 0 3*Fslot u 1 2)/4
lemma F01(u:U):Fslot u 0 1=2*(1+u 2^2+u 3^2)/(S u)^2:=by
  unfold Fslot curvature connectionVariation basisU
  simp [d4,J4,Fin.sum_univ_succ]
  field_simp [(S_pos u).ne'];unfold S d4;simp [Fin.sum_univ_succ];ring
lemma F23(u:U):Fslot u 2 3=2*(1+u 0^2+u 1^2)/(S u)^2:=by
  unfold Fslot curvature connectionVariation basisU
  simp [d4,J4,Fin.sum_univ_succ]
  field_simp [(S_pos u).ne'];unfold S d4;simp [Fin.sum_univ_succ];ring
lemma F02(u:U):Fslot u 0 2=2*(u 0*u 3-u 2*u 1)/(S u)^2:=by
  unfold Fslot curvature connectionVariation basisU
  simp [d4,J4,Fin.sum_univ_succ];ring
lemma F13(u:U):Fslot u 1 3=2*(u 0*u 3-u 2*u 1)/(S u)^2:=by
  unfold Fslot curvature connectionVariation basisU
  simp [d4,J4,Fin.sum_univ_succ];ring
lemma F03(u:U):Fslot u 0 3= -2*(u 0*u 2+u 1*u 3)/(S u)^2:=by
  unfold Fslot curvature connectionVariation basisU
  simp [d4,J4,Fin.sum_univ_succ];ring
lemma F12(u:U):Fslot u 1 2=2*(u 0*u 2+u 1*u 3)/(S u)^2:=by
  unfold Fslot curvature connectionVariation basisU
  simp [d4,J4,Fin.sum_univ_succ];ring

theorem actual_kahler_wedge(u:U):kahlerVolume u=(S u)⁻¹^3:=by
  rw [kahlerVolume,F01,F23,F02,F13,F03,F12]
  field_simp [(S_pos u).ne']
  unfold S d4;simp [Fin.sum_univ_succ];ring

def chartCoords(x:E 4):U:=fun i=>x i
lemma chart_norm(x:E 4):S (chartCoords x)=dist x 0^2+1:=by
  rw [dist_zero_right,EuclideanSpace.real_norm_sq_eq]
  unfold S d4 chartCoords
  simp [pow_two];ring
lemma volume_chart(x:E 4):kahlerVolume (chartCoords x)=(dist x 0^2+1)^(-3:ℝ):=by
  rw [actual_kahler_wedge,chart_norm,Real.rpow_neg (by positivity),show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,inv_pow]
def cp2Volume:ℝ:=∫x:E 4,kahlerVolume (chartCoords x)
theorem actual_cp2_volume:cp2Volume=π^2/2:=by
  unfold cp2Volume;simp_rw [volume_chart]
  rw [centered (n:=4) (d:=3) (M:=1) (by norm_num) (0:E 4),one_rpow,one_mul]
  rw [AdS5CFT4.Protected.Witten.kernelMass_gamma 4 (by norm_num)]
  norm_num [Real.Gamma_one,Real.Gamma_nat_eq_factorial]

theorem actual_cp2_volume_L1:Integrable (fun x:E 4=>kahlerVolume (chartCoords x)):=by
  apply Integrable.of_integral_ne_zero
  change cp2Volume≠0
  rw [actual_cp2_volume];positivity

def hopfVolume:ℝ:=∫ψ in (0:ℝ)..2*π, cp2Volume
theorem actual_hopf_volume:hopfVolume=π^3:=by
  unfold hopfVolume;rw [actual_cp2_volume];simp;ring
#print axioms actual_kahler_wedge
#print axioms actual_cp2_volume
#print axioms actual_hopf_volume
end AdS5CFT4.Protected.HopfT
