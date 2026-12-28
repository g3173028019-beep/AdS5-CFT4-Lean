import AdS5CFT4.Moduli.CoulombTwoChargeDictionary
import AdS5CFT4.Moduli.D3StringJunctionEnergy
/-! The real endpoints of a force-calibrated junction generate the
two Cartan central vectors by the Einstein-frame normalized real and
imaginary string charge periods. The translation term cancels by
charge conservation. The remaining weighted planar Gram is actual,
not an arbitrary chosen embedding of central charges. -/
noncomputable section
namespace AdS5CFT4.Moduli.JunctionCentral
open Junction SUSY.IIBSpin TwoCharge StaticForce Matrix Finset
open scoped BigOperators RealInnerProductSpace

def m00{I:Type*}[Fintype I](f:I→ℂ)(ell:I→ℝ):ℝ:=∑ i,ell i*(f i).re^2
def m01{I:Type*}[Fintype I](f:I→ℂ)(ell:I→ℝ):ℝ:=∑ i,ell i*(f i).re*(f i).im
def m11{I:Type*}[Fintype I](f:I→ℂ)(ell:I→ℝ):ℝ:=∑ i,ell i*(f i).im^2

def moment{I:Type*}[Fintype I](T:ℝ)(w:I→ℝ)(a:I→D3Transverse):RealSix:=
  WithLp.ofLp (T•(∑ i,w i•a i))

theorem centered_moment {I:Type*}[Fintype I](j:Plane)(f:I→ℂ)(ell:I→ℝ)(J:D3Transverse)
    (T:ℝ)(w:I→ℝ)(hw:∑i,w i=0):
    moment T w (rayEnds (fun i=>j (f i)) J ell)=
      WithLp.ofLp (T•j (∑i,(w i*ell i)•f i)):=by
  unfold moment rayEnds
  simp_rw [smul_add,smul_smul,sum_add_distrib,←sum_smul,hw,zero_smul,zero_add]
  simp_rw [←map_smul,←map_sum]
  rw [map_smul]

theorem re_sum {I:Type*}[Fintype I](f:I→ℂ):(∑i,f i).re=∑i,(f i).re:=
  map_sum Complex.reLm f univ
theorem im_sum {I:Type*}[Fintype I](f:I→ℂ):(∑i,f i).im=∑i,(f i).im:=
  map_sum Complex.imLm f univ

theorem real_moment {I:Type*}[Fintype I](f:I→ℂ)(ell:I→ℝ):
    (∑i,((f i).re*ell i)•f i)=⟨m00 f ell,m01 f ell⟩:=by
  apply Complex.ext <;> simp only [re_sum,im_sum,Complex.real_smul,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    zero_add,m00,m01]
  all_goals apply sum_congr rfl;intro i _;ring

theorem imag_moment {I:Type*}[Fintype I](f:I→ℂ)(ell:I→ℝ):
    (∑i,((f i).im*ell i)•f i)=⟨m01 f ell,m11 f ell⟩:=by
  apply Complex.ext <;> simp only [re_sum,im_sum,Complex.real_smul,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    zero_add,m01,m11]
  all_goals apply sum_congr rfl;intro i _;ring

theorem ray_central_vectors {I:Type*}[Fintype I](j:Plane)(f:I→ℂ)(ell:I→ℝ)(J:D3Transverse)
    (T:ℝ)(hf:∑i,f i=0):
    moment T (fun i=>(f i).re) (rayEnds (fun i=>j (f i)) J ell)=
      WithLp.ofLp (T•j ⟨m00 f ell,m01 f ell⟩) ∧
    moment T (fun i=>(f i).im) (rayEnds (fun i=>j (f i)) J ell)=
      WithLp.ofLp (T•j ⟨m01 f ell,m11 f ell⟩):=by
  have R:∑i,(f i).re=0:=by rw [←re_sum,hf,Complex.zero_re]
  have S:∑i,(f i).im=0:=by rw [←im_sum,hf,Complex.zero_im]
  rw [centered_moment j f ell J T _ R,centered_moment j f ell J T _ S,real_moment,imag_moment]
  exact ⟨rfl,rfl⟩

theorem coordinate_dot(x y:D3Transverse):
    dot (WithLp.ofLp x) (WithLp.ofLp y)=inner ℝ x y:=by
  rw [PiLp.inner_apply]
  simp [dot,Real.inner_apply,mul_comm]

theorem plane_norm_sq(j:Plane)(T a b:ℝ):
    massSq (WithLp.ofLp (T•j (⟨a,b⟩:ℂ)))=T^2*(a^2+b^2):=by
  unfold massSq
  rw [←EuclideanSpace.real_norm_sq_eq,norm_smul,j.norm_map,Real.norm_eq_abs,mul_pow,sq_abs,
    ←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem plane_dot(j:Plane)(T a b c d:ℝ):
    dot (WithLp.ofLp (T•j (⟨a,b⟩:ℂ))) (WithLp.ofLp (T•j (⟨c,d⟩:ℂ)))=
      T^2*(a*c+b*d):=by
  rw [coordinate_dot,real_inner_smul_left,real_inner_smul_right,j.inner_map_map]
  simp [Complex.inner,Complex.mul_re]
  ring

#print axioms ray_central_vectors
#print axioms plane_norm_sq
#print axioms plane_dot
end AdS5CFT4.Moduli.JunctionCentral
