import AdS5CFT4.Localization.SurfaceProbe
/-! Nonzero-residue Gukov--Witten D3 bending. Fix the internal winding
ψ=-φ and external polar cone X=κ z(cosφ,sinφ). Arbitrary two Cartesian
perturbations U(v) are allowed (not just the zero Fourier mode). The
actual embedding derivative is calculated before using a moving
orthonormal frame on the external two-plane. -/
noncomputable section
open Real Matrix
namespace AdS5CFT4.Localization.SurfaceBending
def point(κ ε:ℝ)(U:(Fin 4→ℝ)→Fin 2→ℝ)(v:Fin 4→ℝ):Fin 7→ℝ:=
  ![v 0,v 1,κ*v 2*cos (v 3)+ε*U v 0,κ*v 2*sin (v 3)+ε*U v 1,
    v 2,cos (v 3),-sin (v 3)]
def vel(κ ε:ℝ)(u:Fin 2→ℝ)(v h:Fin 4→ℝ):Fin 7→ℝ:=
  ![h 0,h 1,κ*(h 2*cos (v 3)-v 2*sin (v 3)*h 3)+ε*u 0,
    κ*(h 2*sin (v 3)+v 2*cos (v 3)*h 3)+ε*u 1,h 2,
    -sin (v 3)*h 3,-cos (v 3)*h 3]
theorem tangent(κ ε:ℝ)(U:(Fin 4→ℝ)→Fin 2→ℝ)(v h:Fin 4→ℝ)(u:Fin 2→ℝ)
    (D:∀i,HasDerivAt (fun t:ℝ↦U (fun j↦v j+t*h j) i) (u i) 0)(i:Fin 7):
    HasDerivAt (fun t:ℝ↦point κ ε U (fun j↦v j+t*h j) i) (vel κ ε u v h i) 0:=by
  have H(j:Fin 4):HasDerivAt (fun t:ℝ↦v j+t*h j) (h j) 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (h j)).const_add (v j))
  fin_cases i
  · exact H 0
  · exact H 1
  · convert ((((H 2).const_mul κ).fun_mul (H 3).cos).fun_add ((D 0).const_mul ε)) using 1 <;>
      simp [point,vel] <;> ring
  · convert ((((H 2).const_mul κ).fun_mul (H 3).sin).fun_add ((D 1).const_mul ε)) using 1 <;>
      simp [point,vel] <;> ring
  · exact H 2
  · convert (H 3).cos using 1 <;>simp [point,vel] <;>ring
  · convert (H 3).sin.neg using 1 <;>simp [point,vel,Pi.neg_apply] <;>try (funext t; change -sin _ = -sin _) <;>ring
def rotate (φ:ℝ)(u:Fin 2→ℝ):Fin 2→ℝ:=
  ![cos φ*u 0+sin φ*u 1,-sin φ*u 0+cos φ*u 1]
theorem rotate_dot(φ:ℝ)(u v:Fin 2→ℝ):
    rotate φ u 0*rotate φ v 0+rotate φ u 1*rotate φ v 1=u 0*v 0+u 1*v 1:=by
  simp [rotate]
  linear_combination (u 0*v 0+u 1*v 1)*sin_sq_add_cos_sq φ
theorem rotate_det(φ:ℝ)(u v:Fin 2→ℝ):
    rotate φ u 0*rotate φ v 1-rotate φ u 1*rotate φ v 0=u 0*v 1-u 1*v 0:=by
  simp [rotate]
  linear_combination (u 0*v 1-u 1*v 0)*sin_sq_add_cos_sq φ
def scale(z:ℝ)(i:Fin 4):ℝ:=if i=3 then 1 else z
def frame(z:ℝ)(i:Fin 4):Fin 4→ℝ:=fun j↦if i=j then scale z i else 0
def fluct(z φ:ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ):Matrix (Fin 2) (Fin 4) ℝ:=
  fun a i↦scale z i/z*rotate φ (fun b↦P b i) a
def jac(κ ε:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):Matrix (Fin 2) (Fin 4) ℝ:=
  fun a i↦(if (a=0 ∧ i=2)∨(a=1 ∧ i=3) then κ else 0)+ε*p a i
def gram(κ ε:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  1+(jac κ ε p)ᵀ*jac κ ε p
def rawGrad(κ ε:ℝ)(v:Fin 4→ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ)(i:Fin 4):Fin 7→ℝ:=
  vel κ ε (fun a↦scale (v 2) i*P a i) v (frame (v 2) i)
theorem rotate_jac (κ ε:ℝ)(v:Fin 4→ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ)(Z:v 2≠0)
    (i:Fin 4)(a:Fin 2):
    rotate (v 3) (fun b:Fin 2↦rawGrad κ ε v P i (if b=0 then 2 else 3)/(v 2)) a=
    jac κ ε (fluct (v 2) (v 3) P) a i:=by
  fin_cases a <;> fin_cases i <;>
    simp [rawGrad,vel,frame,scale,rotate,fluct,jac] <;>
    field_simp [Z] <;>
    ring_nf <;>
    first | linear_combination κ * sin_sq_add_cos_sq (v 3) | linear_combination (κ * v 2) * sin_sq_add_cos_sq (v 3) | ring
#print axioms tangent
#print axioms rotate_dot
#print axioms rotate_jac
end AdS5CFT4.Localization.SurfaceBending
