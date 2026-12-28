import AdS5CFT4.SUSY.SurfaceD3Sheet
import AdS5CFT4.Localization.SurfaceProbe
/-! Direct geometry bridge to the previously checked actual
SurfaceProbe.point and SurfaceProbe.vel, with only the parallel
time direction continued to Lorentzian signature. No duplicate
DBI/WZ integral. The actual gamma pullback from these velocities
is compared to the already computed normalized κ volume. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY
open AdS5CFT4.Localization.SurfaceProbe

def lorentzMetric(y:ℝ)(h k:Fin 7→ℝ):ℝ:=metric y h k-2*h 0*k 0/y^2
theorem lorentz_induced(u φ0:ℝ)(v h k:Fin 4→ℝ)(Z:v 2≠0):
 lorentzMetric (point u φ0 v 4) (vel u φ0 v h) (vel u φ0 v k)=
 cosh u^2*((-h 0*k 0+h 1*k 1+h 2*k 2)/(v 2)^2+h 3*k 3):=by
 unfold lorentzMetric
 rw [induced u φ0 v h k Z]
 simp only [point,vel,Matrix.cons_val]
 have C:cosh u≠0:=(Real.cosh_pos u).ne'
 field_simp [Z,C]
 ring
def axis4(i:Fin 4):Fin 4→ℝ:=fun j=>if j=i then 1 else 0
theorem actual_metric(u φ0:ℝ)(v:Fin 4→ℝ)(Z:v 2≠0):
 (fun i j=>lorentzMetric (point u φ0 v 4) (vel u φ0 v (axis4 i)) (vel u φ0 v (axis4 j)):Matrix (Fin 4) (Fin 4) ℝ)=
 surfaceMetric u (v 2):=by
 ext i j
 rw [lorentz_induced u φ0 v _ _ Z]
 fin_cases i <;>fin_cases j <;>simp [axis4,surfaceMetric,pow_two] <;>ring
def pulledGamma(u φ0:ℝ)(v h:Fin 4→ℝ):M32:=
 let z:=point u φ0 v 4
 let k:=vel u φ0 v h
 ((k 0/z:ℝ):ℂ) • GALower 0+
 ((k 1/z:ℝ):ℂ) • GALower 1+
 ((k 2/z:ℝ):ℂ) • GALower 2+
 ((k 3/z:ℝ):ℂ) • GALower 3+
 ((k 4/z:ℝ):ℂ) • GALower rid-
 (h 3:ℂ) • oddS (sphereTangent φ0 (v 3))
lemma oddA_add_general(A B:M):oddA (A+B)=oddA A+oddA B:=by
 simp [oddA,Matrix.fromBlocks_add,aK_add]
lemma oddA_smul_general(c:ℂ)(A:M):oddA (c • A)=c • oddA A:=by
 simp [oddA,Matrix.fromBlocks_smul,aK_smul]
lemma pull_an(ψ:ℝ):oddA (an ψ)=(cos ψ:ℂ) • GALower 2+(sin ψ:ℂ) • GALower 3:=by
 rw [an,oddA_add_general,oddA_smul_general,oddA_smul_general,GALower_odd,GALower_odd]
lemma pull_am(ψ:ℝ):oddA (am ψ)=(-(sin ψ:ℂ)) • GALower 2+(cos ψ:ℂ) • GALower 3:=by
 rw [am,oddA_add_general,oddA_smul_general,oddA_smul_general,GALower_odd,GALower_odd]
lemma pull0(u φ0:ℝ)(v:Fin 4→ℝ):
 pulledGamma u φ0 v (axis4 0)=((cosh u/v 2:ℝ):ℂ) • GALower 0:=by
 simp [pulledGamma,point,vel,axis4,div_div_eq_mul_div,one_div_div,one_mul]
lemma pull1(u φ0:ℝ)(v:Fin 4→ℝ):
 pulledGamma u φ0 v (axis4 1)=((cosh u/v 2:ℝ):ℂ) • GALower 1:=by
 simp [pulledGamma,point,vel,axis4,div_div_eq_mul_div,one_div_div,one_mul]
lemma pull2(u φ0:ℝ)(v:Fin 4→ℝ)(Z:v 2≠0):
 pulledGamma u φ0 v (axis4 2)=((1/v 2:ℝ):ℂ) • oddA (rGamma+(sinh u:ℂ) • an (v 3)):=by
 have C:(Complex.cosh (u:ℂ))≠0:=by
  rw [←Complex.ofReal_cosh];exact_mod_cast (Real.cosh_pos u).ne'
 have ZC:(v 2:ℂ)≠0:=by exact_mod_cast Z
 have E(a:ℂ):(Complex.sinh (u:ℂ)/Complex.cosh (u:ℂ)*a)/((v 2:ℂ)/Complex.cosh (u:ℂ))=
  Complex.sinh (u:ℂ)*a/(v 2:ℂ):=by field_simp [ZC,C]
 have F:(Complex.cosh (u:ℂ))⁻¹/((v 2:ℂ)/Complex.cosh (u:ℂ))=(v 2:ℂ)⁻¹:=by field_simp [ZC,C]
 simp only [pulledGamma,point,vel,axis4,Matrix.cons_val]
 norm_num
 rw [E,E,F,oddA_add_general,oddA_smul_general,pull_an,←lower_radial]
 simp only [GALower_odd]
 simp only [smul_add,smul_smul,Complex.ofReal_cos,Complex.ofReal_sin]
 module
lemma pull3(u φ0:ℝ)(v:Fin 4→ℝ)(Z:v 2≠0):
 pulledGamma u φ0 v (axis4 3)=(sinh u:ℂ) • oddA (am (v 3))-oddS (sphereTangent φ0 (v 3)):=by
 have C:(Complex.cosh (u:ℂ))≠0:=by
  rw [←Complex.ofReal_cosh];exact_mod_cast (Real.cosh_pos u).ne'
 have ZC:(v 2:ℂ)≠0:=by exact_mod_cast Z
 have E(a:ℂ):(Complex.sinh (u:ℂ)/Complex.cosh (u:ℂ)*((v 2:ℂ)*a))/((v 2:ℂ)/Complex.cosh (u:ℂ))=
  Complex.sinh (u:ℂ)*a:=by field_simp [ZC,C]
 simp only [pulledGamma,point,vel,axis4,Matrix.cons_val]
 norm_num
 rw [neg_div,E,E,pull_am,smul_add,smul_smul]
 simp only [Complex.ofReal_cos,Complex.ofReal_sin]
 module
theorem actual_gamma_volume(u φ0:ℝ)(v:Fin 4→ℝ)(Z:v 2≠0):
 pulledGamma u φ0 v (axis4 0)*pulledGamma u φ0 v (axis4 1)*
 pulledGamma u φ0 v (axis4 2)*pulledGamma u φ0 v (axis4 3)=
 surfaceVolume u (v 2) (v 3) (sphereTangent φ0 (v 3)):=by
 rw [pull0,pull1,pull2 _ _ _ Z,pull3 _ _ _ Z,surfaceVolume]
#print axioms actual_metric
#print axioms actual_gamma_volume
end AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY
