import AdS5CFT4.Localization.WallAngularJet
import AdS5CFT4.Localization.WallAngularCubicJet
/-! The physical SU(3) Cartan directions are e_i−1/3, not full-space
unprojected source derivatives. Degree-two source dependence of the
actual three-root Vandermonde is evaluated before taking any jet. -/
noncomputable section
open Complex Finset Real
open scoped RealInnerProductSpace
namespace AdS5CFT4.Localization.WallAngular
open WallCartan WallHyper WallRootLimit WallGaussianPair WallHemisphere

def dir(i:Fin 3):C 3:=⟨WithLp.toLp 2 (fun j:Fin 3↦(if i=j then 1 else 0)-1/3),by
  change (∑j:Fin 3,((if i=j then (1:ℝ) else 0)-1/3))=0
  fin_cases i <;> norm_num [Fin.sum_univ_three]⟩
theorem dir_coord(i j:Fin 3):coord (dir i) j=(if i=j then 1 else 0)-1/3:=rfl
theorem add_coord(m:C 3)(i j:Fin 3)(t:ℝ):coord (m+t•dir i) j=coord m j+t*coord (dir i) j:=rfl
theorem dir_inner(i:Fin 3)(x:C 3):inner ℝ (dir i) x=coord x i:=by
  have T:=tracefree x
  change (inner ℝ (dir i).val x.val)=_
  rw [PiLp.inner_apply]
  change (∑j:Fin 3,coord x j*coord (dir i) j)=_
  simp only [dir_coord,Fin.sum_univ_three] at *
  fin_cases i <;> norm_num at * <;> linarith
theorem dir_norm(i:Fin 3):‖dir i‖^2=2/3:=by
  change ‖(dir i).val‖^2=_
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑j:Fin 3,coord (dir i) j^2)=_
  fin_cases i <;>norm_num [dir_coord,Fin.sum_univ_three]

def A3(a b c:ℂ):ℂ:=(b-a)*(c-a)*(c-b)
def B3(a b c:ℂ)(i:Fin 3):ℂ:=![-(b+c-2*a)*(c-b),(a+c-2*b)*(c-a),(b-a)*(2*c-a-b)] i
def C3(a b c:ℂ)(i:Fin 3):ℂ:=![c-b,-(c-a),b-a] i
theorem base_poly(m:C 3):poly m=A3 (coord m 0) (coord m 1) (coord m 2):=by
  rw [poly_det,Matrix.det_fin_three]
  simp [Matrix.vandermonde_apply,A3]
  ring
theorem shifted_poly (m:C 3)(i:Fin 3)(t:ℝ):
    poly (m+t•dir i)=p0 (poly m) (B3 (coord m 0) (coord m 1) (coord m 2) i)
      (C3 (coord m 0) (coord m 1) (coord m 2) i) t:=by
  rw [base_poly (m+t•dir i),base_poly m]
  simp only [add_coord,dir_coord,A3,B3,C3,p0]
  fin_cases i <;>norm_num <;>push_cast <;>ring

def d3(s:ℂ)(m:C 3)(i:Fin 3):ℂ:=-(q:ℂ)/s*coord m i
def e3(s:ℂ):ℂ:=-(π:ℂ)/s*(2/3)
theorem shifted_packet (s:ℂ)(m:C 3)(i:Fin 3)(t:ℝ):
    packet s⁻¹ (m+t•dir i)=W s⁻¹ m*
      g0 (poly m) (B3 (coord m 0) (coord m 1) (coord m 2) i)
      (C3 (coord m 0) (coord m 1) (coord m 2) i) (d3 s m i) (e3 s) t:=by
  unfold packet;rw [square,shifted_poly,dir_inner,dir_norm]
  unfold g0 E d3 e3
  rw [mul_assoc (W s⁻¹ m),←Complex.exp_add]
  have J:-(π:ℂ)*s⁻¹*(t:ℂ)^2*↑(2/3:ℝ)+(-(q:ℂ)/s)*(t:ℂ)*↑(coord m i)=
      -(q:ℂ)/s*↑(coord m i)*t+(-(π:ℂ)/s*(2/3))*(t:ℂ)^2:=by push_cast;ring
  rw [J];ring

theorem cubic_cancel(a b c h e:ℂ)(Z:a+b+c=0):
    (∑i:Fin 3,g3 (A3 a b c) (B3 a b c i) (C3 a b c i) (h*(![a,b,c] i)) e 0)=
      A3 a b c*h^3*(a^3+b^3+c^3):=by
  simp [Fin.sum_univ_three,g3_zero,A3,B3,C3]
  linear_combination (norm:=ring_nf) (6*e*h*(b-a)*(c-a)*(c-b)+6*h^2*(b-a)*(c-a)*(c-b))*Z

#print axioms shifted_packet
#print axioms cubic_cancel
end AdS5CFT4.Localization.WallAngular
