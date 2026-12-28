import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Flat Euclidean circular annulus between two separated D3 probes.
The target-space profile and both tangent rows are actual coordinate
jets. The real electric boundary term is the specified continuation
of i∮A_E, with opposite orientations on the two end circles. -/
noncomputable section
open Real Matrix MeasureTheory
open scoped BigOperators Interval
namespace AdS5CFT4.Moduli.ElectricAnnulus
abbrev V:=Fin 3→ℝ
def embedding(ρ:ℝ→ℝ)(y θ:ℝ):V:=![ρ y*cos θ,ρ y*sin θ,y]
def radialTangent(p θ:ℝ):V:=![p*cos θ,p*sin θ,1]
def angularTangent(ρ θ:ℝ):V:=![-ρ*sin θ,ρ*cos θ,0]
def dot(u v:V):ℝ:=∑i,u i*v i
def gram(ρ p θ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
 !![dot (radialTangent p θ) (radialTangent p θ),dot (radialTangent p θ) (angularTangent ρ θ);
    dot (angularTangent ρ θ) (radialTangent p θ),dot (angularTangent ρ θ) (angularTangent ρ θ)]
theorem radial_jet(ρ:ℝ→ℝ)(y θ p:ℝ)(h:HasDerivAt ρ p y)(i:Fin 3):
 HasDerivAt (fun s=>embedding ρ s θ i) (radialTangent p θ i) y:=by
 fin_cases i
 · exact h.mul_const (cos θ)
 · exact h.mul_const (sin θ)
 · exact hasDerivAt_id y
theorem angular_jet(ρ:ℝ→ℝ)(y θ:ℝ)(i:Fin 3):
 HasDerivAt (fun s=>embedding ρ y s i) (angularTangent (ρ y) θ i) θ:=by
 fin_cases i
 · convert (Real.hasDerivAt_cos θ).const_mul (ρ y) using 1 <;>simp [embedding,angularTangent,mul_neg,neg_mul]
 · exact (Real.hasDerivAt_sin θ).const_mul (ρ y)
 · simpa [embedding,angularTangent] using hasDerivAt_const θ y
lemma true_radial_dot(p θ:ℝ):dot (radialTangent p θ) (radialTangent p θ)=1+p^2:=by
 simp [dot,radialTangent,Fin.sum_univ_succ]
 linear_combination p^2*Real.sin_sq_add_cos_sq θ
lemma true_angular_dot(ρ θ:ℝ):dot (angularTangent ρ θ) (angularTangent ρ θ)=ρ^2:=by
 simp [dot,angularTangent,Fin.sum_univ_succ]
 linear_combination ρ^2*Real.sin_sq_add_cos_sq θ
lemma true_cross_dot(ρ p θ:ℝ):dot (radialTangent p θ) (angularTangent ρ θ)=0:=by
 simp [dot,radialTangent,angularTangent,Fin.sum_univ_succ];ring
lemma dot_symm(u v:V):dot u v=dot v u:=by unfold dot;simp_rw [mul_comm]
theorem actual_gram_det(ρ p θ:ℝ):(gram ρ p θ).det=(1+p^2)*ρ^2:=by
 unfold gram
 rw [Matrix.det_fin_two_of,true_radial_dot,true_angular_dot,true_cross_dot,dot_symm (angularTangent ρ θ),true_cross_dot]
 ring
def areaDensity(ρ p:ℝ):ℝ:=ρ*sqrt (1+p^2)
theorem actual_density{ρ:ℝ}(hρ:0≤ρ)(p θ:ℝ):sqrt ((gram ρ p θ).det)=areaDensity ρ p:=by
 rw [actual_gram_det,sqrt_mul (by positivity),sqrt_sq hρ,areaDensity,mul_comm]
theorem actual_angle_area{ρ:ℝ}(hρ:0≤ρ)(p:ℝ):
 (∫θ:ℝ in 0..2*π,sqrt ((gram ρ p θ).det))=2*π*areaDensity ρ p:=by
 simp [actual_density hρ,intervalIntegral.integral_const,smul_eq_mul]
def boundaryOneForm(E ρ θ:ℝ):ℝ:=
 E/2*(embedding (fun _=>ρ) 0 θ 0*angularTangent ρ θ 1-
       embedding (fun _=>ρ) 0 θ 1*angularTangent ρ θ 0)
theorem actual_boundary_density(E ρ θ:ℝ):boundaryOneForm E ρ θ=E*ρ^2/2:=by
 simp [boundaryOneForm,embedding,angularTangent]
 linear_combination E*ρ^2/2*Real.sin_sq_add_cos_sq θ
theorem actual_boundary_circle(E ρ:ℝ):
 (∫θ:ℝ in 0..2*π,boundaryOneForm E ρ θ)=π*E*ρ^2:=by
 simp [actual_boundary_density,intervalIntegral.integral_const,smul_eq_mul];ring
#print axioms radial_jet
#print axioms angular_jet
#print axioms actual_angle_area
#print axioms actual_boundary_circle
end AdS5CFT4.Moduli.ElectricAnnulus
