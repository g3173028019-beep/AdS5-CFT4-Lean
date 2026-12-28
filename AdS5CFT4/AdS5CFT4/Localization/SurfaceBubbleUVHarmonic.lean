import AdS5CFT4.Localization.SurfaceBubbleUVFinite
import Mathlib.Analysis.Complex.Trigonometric
/-! Actual quadrupole and octupole are decomposed into the
SO(4)-invariant charged polynomial harmonics of Appendix A.7
of Drukker–Gomis–Matsuura (0805.4199). The physical KK and
renormalized one-point identifications are a separate input. -/
noncomputable section
open Finset Real Complex
namespace AdS5CFT4.Localization.SurfaceBubbleUV
variable {ι:Type*}[Fintype ι]

def zz(x y:ℝ):ℂ:=⟨x,y⟩
def zbar(vx vy:ℝ):ℂ:=zz vx (-vy)

theorem q2_local(a X Y vx vy c:ℝ)(U:vx^2+vy^2+c^2=1):
    q2 a (bdot vx vy X Y) (radial X Y) c-q2 1 0 0 c=
      2*(2-3*c^2)*(radial X Y+(1-a^2)/2)+
        6*((zbar vx vy)^2*(zz X Y)^2).re:=by
  unfold q2 v h bdot radial zbar zz
  simp only [pow_two,Complex.mul_re,Complex.mul_im]
  linear_combination 6*(X^2+Y^2)*U

theorem q3_local(a X Y vx vy c:ℝ)(U:vx^2+vy^2+c^2=1):
    q3 a (bdot vx vy X Y) (radial X Y) c+6*bdot vx vy X Y=
      12*(1-2*c^2)*bdot vx vy X Y*(radial X Y-a^2+1/2)+
        8*((zbar vx vy)^3*(zz X Y)^3).re:=by
  unfold q3 v h bdot radial zbar zz
  simp only [show (3:ℕ)=2+1 by norm_num,pow_succ,pow_one,pow_zero,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im]
  linear_combination 24*(vx*X+vy*Y)*(X^2+Y^2)*U

def coeff20(a X Y:ι → ℝ):ℝ:=∑i,(a i)^2*(radial (X i) (Y i)+(1-(a i)^2)/2)
def coeff22(a X Y:ι → ℝ):ℂ:=∑i,(((a i)^2:ℝ):ℂ)*(zz (X i) (Y i))^2
def coeff31(a X Y:ι → ℝ):ℂ:=
    ∑i,(((a i)^2*(radial (X i) (Y i)-(a i)^2+1/2):ℝ):ℂ)*zz (X i) (Y i)
def coeff33(a X Y:ι → ℝ):ℂ:=∑i,(((a i)^2:ℝ):ℂ)*(zz (X i) (Y i))^3

theorem moment2_modes(a X Y:ι → ℝ)(vx vy c:ℝ)(U:vx^2+vy^2+c^2=1)(M:∑i,(a i)^2=1):
    moment2 a X Y vx vy c=
      2*(2-3*c^2)*coeff20 a X Y+6*((zbar vx vy)^2*coeff22 a X Y).re:=by
  unfold moment2 coeff20 coeff22
  simp_rw [mul_sum,Complex.re_sum,mul_sum]
  rw [show q2 1 0 0 c=(∑i,(a i)^2)*q2 1 0 0 c by rw [M,one_mul],sum_mul,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←mul_sub,q2_local (a i) (X i) (Y i) vx vy c U]
  rw [show (zbar vx vy)^2*((((a i)^2:ℝ):ℂ)*(zz (X i) (Y i))^2)=
      (((a i)^2:ℝ):ℂ)*((zbar vx vy)^2*(zz (X i) (Y i))^2) by ring] -- normalize below
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem bdot_re(vx vy X Y:ℝ): (zbar vx vy*zz X Y).re=bdot vx vy X Y:=by
  simp [zbar,zz,bdot,Complex.mul_re] <;> ring

theorem moment3_modes(a X Y:ι → ℝ)(vx vy c:ℝ)(U:vx^2+vy^2+c^2=1)
    (GX:∑i,(a i)^2*X i=0)(GY:∑i,(a i)^2*Y i=0):
    moment3 a X Y vx vy c=
      12*(1-2*c^2)*(zbar vx vy*coeff31 a X Y).re+8*((zbar vx vy)^3*coeff33 a X Y).re:=by
  unfold moment3 coeff31 coeff33
  rw [show q3 1 0 0 c=0 by simp [q3,v,h],sub_zero]
  rw [show (∑i,(a i)^2*q3 (a i) (bdot vx vy (X i) (Y i)) (radial (X i) (Y i)) c)=
    ∑i,(a i)^2*(q3 (a i) (bdot vx vy (X i) (Y i)) (radial (X i) (Y i)) c+6*bdot vx vy (X i) (Y i)) by
      simp only [mul_add,sum_add_distrib]
      have E(i:ι):(a i)^2*(6*bdot vx vy (X i) (Y i))=6*((a i)^2*bdot vx vy (X i) (Y i)):=by ring
      simp_rw [E,←mul_sum,dipole_zero a X Y vx vy GX GY,mul_zero,add_zero]]
  simp_rw [mul_sum,Complex.re_sum,mul_sum]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [q3_local (a i) (X i) (Y i) vx vy c U]
  rw [show zbar vx vy*((((a i)^2*(radial (X i) (Y i)-(a i)^2+1/2):ℝ):ℂ)*zz (X i) (Y i))=
      (((a i)^2*(radial (X i) (Y i)-(a i)^2+1/2):ℝ):ℂ)*(zbar vx vy*zz (X i) (Y i)) by ring] -- normalize below
  rw [show (zbar vx vy)^3*((((a i)^2:ℝ):ℂ)*(zz (X i) (Y i))^3)=
      (((a i)^2:ℝ):ℂ)*((zbar vx vy)^3*(zz (X i) (Y i))^3) by ring]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zz,zbar,bdot]

  ring

#print axioms q2_local
#print axioms q3_local
#print axioms moment2_modes
#print axioms moment3_modes
end AdS5CFT4.Localization.SurfaceBubbleUV
