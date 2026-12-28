import Mathlib
/-! # Gukov--Witten surface probe: induced geometry from actual embedding derivatives
The flat defect is x₂=x₃=0; the D3 is neither an F1 nor a point giant.
Keep its turning in the internal equator, φ=φ₀−ψ, as well as its motion
in the external two-plane. Setting the former to a constant would give
a different induced circle and a different action. -/
open Real Filter Matrix
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfaceProbe
def point (u θ : ℝ) (v:Fin 4→ℝ) : Fin 7→ℝ :=
  ![v 0,v 1,v 2*(sinh u/cosh u)*cos (v 3),v 2*(sinh u/cosh u)*sin (v 3),
    v 2/cosh u,cos (θ-v 3),sin (θ-v 3)]
def vel (u θ :ℝ) (v h:Fin 4→ℝ) : Fin 7→ℝ:=
  ![h 0,h 1,(sinh u/cosh u)*(h 2*cos (v 3)-v 2*sin (v 3)*h 3),
    (sinh u/cosh u)*(h 2*sin (v 3)+v 2*cos (v 3)*h 3),h 2/cosh u,
    sin (θ-v 3)*h 3,-cos (θ-v 3)*h 3]
theorem tangent (u θ:ℝ) (v h:Fin 4→ℝ) (i:Fin 7):
    HasDerivAt (fun t:ℝ ↦point u θ (fun j ↦v j+t*h j) i) (vel u θ v h i) 0 := by
  have H (j:Fin 4): HasDerivAt (fun t:ℝ ↦v j+t*h j) (h j) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (h j)).const_add (v j))
  have C:HasDerivAt (fun t:ℝ ↦θ-(v 3+t*h 3)) (-h 3) 0:=by simpa only [zero_sub] using (hasDerivAt_const (𝕜:=ℝ) 0 θ).fun_sub (H 3)
  fin_cases i
  · exact H 0
  · exact H 1
  · convert (((H 2).mul_const (sinh u/cosh u)).fun_mul (H 3).cos) using 1 <;>simp [point,vel] <;>ring
  · convert (((H 2).mul_const (sinh u/cosh u)).fun_mul (H 3).sin) using 1 <;>simp [point,vel] <;>ring
  · exact (H 2).div_const _
  · convert C.cos using 1 <;>simp [point,vel] <;>ring
  · convert C.sin using 1 <;>simp [point,vel] <;>ring
def metric (y:ℝ) (k l:Fin 7→ℝ):=
  (k 0*l 0+k 1*l 1+k 2*l 2+k 3*l 3+k 4*l 4)/y^2+k 5*l 5+k 6*l 6
theorem induced (u θ:ℝ) (v h k:Fin 4→ℝ) (Z:v 2≠0):
    metric (point u θ v 4) (vel u θ v h) (vel u θ v k)=
      cosh u^2*((h 0*k 0+h 1*k 1+h 2*k 2)/(v 2)^2+h 3*k 3) := by
  have ex (a b c d t:ℝ):
      (a*cos t-b*sin t)*(c*cos t-d*sin t)+(a*sin t+b*cos t)*(c*sin t+d*cos t)=a*c+b*d := by
    linear_combination (a*c+b*d)*sin_sq_add_cos_sq t
  have rot (a b t:ℝ):(sin t*a)*(sin t*b)+(-cos t*a)*(-cos t*b)=a*b := by
    linear_combination (a*b)*sin_sq_add_cos_sq t
  simp only [metric,point,vel,Matrix.cons_val]
  rw [show _+_+((sinh u/cosh u)*_)*((sinh u/cosh u)*_)+((sinh u/cosh u)*_)*((sinh u/cosh u)*_)=
    h 0*k 0+h 1*k 1+(sinh u/cosh u)^2*((h 2*cos (v 3)-(v 2*h 3)*sin (v 3))*(k 2*cos (v 3)-(v 2*k 3)*sin (v 3))+
    (h 2*sin (v 3)+(v 2*h 3)*cos (v 3))*(k 2*sin (v 3)+(v 2*k 3)*cos (v 3))) by ring,ex,add_assoc _ (_*_) (_*_),rot]
  generalize e:cosh u=C at *;generalize e':sinh u=S at *
  have T:=cosh_sq_sub_sinh_sq u;rw [e,e'] at T
  have C0:C≠0:=e ▸ (cosh_pos u).ne'
  field_simp [Z,C0];linear_combination (h 2*k 2+(v 2)^2*h 3*k 3)*(-T)
#print axioms tangent
#print axioms induced
end AdS5CFT4.Localization.SurfaceProbe


