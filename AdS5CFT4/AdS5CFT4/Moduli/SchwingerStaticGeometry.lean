import AdS5CFT4.Moduli.SchwingerStaticTail
/-! Actual finite-probe endpoint separation and measured bare Nambu–
Goto static mass; reuse original rectangular contour induced geometry.
No infinitely-heavy-quark boundary subtraction in the physical readout. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerStatic
open Real Set Filter MeasureTheory
open AdS5CFT4.Localization.VacuumStripMath
open Matrix
open scoped Topology Interval

def width(z0 Z:ℝ):ℝ:=2*Z*tail (z0/Z)
def staticEnergy(T L z0 Z:ℝ):ℝ:=2*T*L^2*(sqrt (1-(z0/Z)^4)/z0-tail (z0/Z)/Z)
def branchL(Z z:ℝ):ℝ:= -Z*widthConstant+Z*profile (z/Z)
def branchR(Z z:ℝ):ℝ:= -branchL Z z
def staticTangent(p:ℝ):Matrix (Fin 2) (Fin 3) ℝ:=!![0,p,1;1,0,0]
def staticGram(z p:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=(1/z^2)•(staticTangent p*(staticTangent p)ᵀ)
def actualStaticArea(z p:ℝ):ℝ:=sqrt (staticGram z p).det
theorem actual_static_gram(z p:ℝ):staticGram z p=pullbackMetric z p:=by
  have H:staticTangent p*(staticTangent p)ᵀ=!![1+p^2,0;0,1]:=by
    ext i j
    fin_cases i<;>fin_cases j<;>norm_num [staticTangent,Matrix.mul_apply,Fin.sum_univ_succ]<;>ring
  unfold staticGram
  rw [H]
  ext i j
  fin_cases i<;>fin_cases j<;>norm_num [pullbackMetric]<;>ring
theorem actual_static_density(z p:ℝ):actualStaticArea z p=areaDensity z p:=by
  unfold actualStaticArea areaDensity;rw [actual_static_gram]
def measuredEnergy(T L z0 Z:ℝ):ℝ:=T*L^2*(
  (∫z in z0..Z,actualStaticArea z (deriv (branchL Z) z))+
  (∫z in z0..Z,actualStaticArea z (deriv (branchR Z) z)))
theorem probe_ratio {z0 Z:ℝ}(zp:0<z0)(zz:z0<Z):z0/Z∈Ioo (0:ℝ) 1:=
  ⟨div_pos zp (zp.trans zz),(div_lt_one (zp.trans zz)).mpr zz⟩
theorem actual_branch_endpoints {z0 Z:ℝ}(zp:0<z0)(zz:z0<Z):
    branchL Z z0= -(width z0 Z)/2 ∧ branchR Z z0=width z0 Z/2 ∧
    branchL Z Z=0 ∧ branchR Z Z=0:=by
  have Zp:=zp.trans zz
  unfold branchR branchL width tail
  rw [div_self Zp.ne',profile_endpoints.2]
  constructor
  · ring
  constructor
  · ring
  constructor <;>ring
theorem true_branch_slopes {Z z:ℝ}(hz:z∈Ioo (0:ℝ) Z):
    HasDerivAt (branchL Z) (turnSlope (z/Z)) z ∧
    HasDerivAt (branchR Z) (-turnSlope (z/Z)) z:=
  by
    have Zp:=hz.1.trans hz.2
    have h: z/Z∈Ioo (0:ℝ) 1:=⟨div_pos hz.1 Zp,(div_lt_one Zp).mpr hz.2⟩
    have d:HasDerivAt (branchL Z) (turnSlope (z/Z)) z:=by
      have e:=(profile_derivative h).comp z ((hasDerivAt_id' z).div_const Z)
      apply ((e.const_mul Z).const_add (-Z*widthConstant)).congr_deriv
      field_simp [Zp.ne']
    exact ⟨d,d.neg⟩
theorem measured_rawBranch {z0 Z:ℝ}(zp:0<z0)(zz:z0<Z):
    (∫z in z0..Z,areaDensity z (turnSlope (z/Z)))=capCost (z0/Z)/Z:=by
  have Zp:=zp.trans zz
  have q:=probe_ratio zp zz
  have e:=physicalCut_scaling Zp ⟨zp,zz⟩ turnSlope
  unfold physicalCut cutBranch at e
  have raw:(∫t in z0/Z..1,areaDensity t (turnSlope t))=capCost (z0/Z):=by
    rw [←bare_turn_actual q]
    simp only [intervalIntegral.integral_of_le q.2.le,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    exact induced_area (q.1.trans ht.1) _
  rw [raw] at e
  field_simp [zp.ne',Zp.ne'] at e ⊢
  apply (mul_left_cancel₀ zp.ne')
  linear_combination e
theorem measured_actualEnergy {z0 Z:ℝ}(zp:0<z0)(zz:z0<Z)(T L:ℝ):
    measuredEnergy T L z0 Z=staticEnergy T L z0 Z:=by
  have hL: (∫z in z0..Z,actualStaticArea z (deriv (branchL Z) z))=∫z in z0..Z,areaDensity z (turnSlope (z/Z)):=by
    simp only [intervalIntegral.integral_of_le zz.le,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    have ht:z∈Ioo (0:ℝ) Z:=⟨zp.trans hz.1,hz.2⟩
    change actualStaticArea z (deriv (branchL Z) z)=areaDensity z (turnSlope (z/Z))
    rw [(true_branch_slopes ht).1.deriv,actual_static_density]
  have hR: (∫z in z0..Z,actualStaticArea z (deriv (branchR Z) z))=∫z in z0..Z,areaDensity z (turnSlope (z/Z)):=by
    simp only [intervalIntegral.integral_of_le zz.le,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    have ht:z∈Ioo (0:ℝ) Z:=⟨zp.trans hz.1,hz.2⟩
    change actualStaticArea z (deriv (branchR Z) z)=areaDensity z (turnSlope (z/Z))
    rw [(true_branch_slopes ht).2.deriv,actual_static_density,induced_area ht.1,induced_area ht.1,neg_sq]
  unfold measuredEnergy staticEnergy
  rw [hL,hR,measured_rawBranch zp zz]
  unfold capCost
  field_simp [zp.ne',(zp.trans zz).ne'];ring
#print axioms actual_branch_endpoints
#print axioms measured_actualEnergy
end AdS5CFT4.Moduli.SchwingerStatic
