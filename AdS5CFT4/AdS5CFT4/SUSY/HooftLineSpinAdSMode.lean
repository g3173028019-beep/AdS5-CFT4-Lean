import AdS5CFT4.SUSY.HooftLineSpinRadial
/-! Physical radial factor −Γ_r(angular+Yukawa) on the actual
selected Jacobi mode squares to (j+½)². Its two spectral
combinations give the larger and smaller radial powers. This
uses actual differential jets already checked above; it is
not a diagonal constant matrix imposed on an unknown mode. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.HooftSpin
open Dyon AdS5CFT4.SUSY.HooftLine
def mRad(p k:ℤ)(n:ℕ):ℝ:=j (p-1) k n+1/2
lemma mRad_pos(p k:ℤ)(n:ℕ):0<mRad p k n:=by
 unfold mRad j shell
 positivity
def radData(p k:ℤ)(n:ℕ)(v:V32)(u:ℝ):V32:=
 -(X*ᵥ(angData p k n v u+yuk p (modeData p k n v u)))
def radDerivative(p k:ℤ)(n:ℕ)(v:V32)(u:ℝ):V32:=
 -(X*ᵥ(angDerivative p k n v u+yuk p (modeDerivative p k n v u)))
theorem actual_rad_data(p k:ℤ)(n:ℕ)(v:V32)(u:ℝ)
 (e:spinCh*ᵥv=(-1:ℂ) • v):
 radData p k n v u=radFactor p ((k:ℝ)+1/2) u (modeData p k n v u) (modeDerivative p k n v u):=by
 rw [radData,radFactor,actual_ang_data p k n v u e]
theorem actual_rad_mode_square(p k:ℤ)(n:ℕ)(v:V32){u:ℝ}(h:0<u)(q:u<1)
 (e:spinCh*ᵥv=(-1:ℂ) • v):
 radFactor p ((k:ℝ)+1/2) u (radData p k n v u) (radDerivative p k n v u)=
 ((mRad p k n^2:ℝ):ℂ) • modeData p k n v u:=by
 rw [radData,radDerivative,actual_rad_factor_square,actual_combined_mass_mode p k n v h q e]
 simp only [Complex.ofReal_neg,neg_smul,neg_neg,mRad]
lemma rad_add(p m u:ℝ)(v d w dw:V32):
 radFactor p m u (v+w) (d+dw)=radFactor p m u v d+radFactor p m u w dw:=by
 change -(X*ᵥ(ang p m u (v+w) (d+dw)+yuk p (v+w)))=
  -(X*ᵥ(ang p m u v d+yuk p v)) + -(X*ᵥ(ang p m u w dw+yuk p w))
 simp only [ang_add,yu_add,Matrix.mulVec_add,neg_add]
 abel
lemma rad_smul(p m u:ℝ)(c:ℂ)(v d:V32):
 radFactor p m u (c • v) (c • d)=c • radFactor p m u v d:=by
 have Y0:yuk p (c • v)=c • yuk p v:=by
  unfold yuk
  rw [Matrix.mulVec_smul,smul_smul,smul_smul,mul_comm]
 change -(X*ᵥ(ang p m u (c • v) (c • d)+yuk p (c • v)))=
  c • (-(X*ᵥ(ang p m u v d+yuk p v)))
 rw [ang_smul,Y0,←smul_add,Matrix.mulVec_smul,smul_neg]
def eigenData(p k:ℤ)(n:ℕ)(s:ℝ)(v:V32)(u:ℝ):V32:=
 modeData p k n v u+((s/mRad p k n:ℝ):ℂ) • radData p k n v u
def eigenDerivative(p k:ℤ)(n:ℕ)(s:ℝ)(v:V32)(u:ℝ):V32:=
 modeDerivative p k n v u+((s/mRad p k n:ℝ):ℂ) • radDerivative p k n v u
theorem actual_rad_eigen(p k:ℤ)(n:ℕ)(v:V32){u:ℝ}(h:0<u)(q:u<1)(s:ℝ)(S:s^2=1)
 (e:spinCh*ᵥv=(-1:ℂ) • v):
 radFactor p ((k:ℝ)+1/2) u (eigenData p k n s v u) (eigenDerivative p k n s v u)=
 ((s*mRad p k n:ℝ):ℂ) • eigenData p k n s v u:=by
 unfold eigenData eigenDerivative
 rw [rad_add,rad_smul,←actual_rad_data p k n v u e,actual_rad_mode_square p k n v h q e]
 simp only [smul_add,smul_smul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow]
 have nz:(mRad p k n:ℂ)≠0:=by exact_mod_cast (mRad_pos p k n).ne'
 have hs:(s:ℂ)^2=1:=by exact_mod_cast S
 have E:(s:ℂ)/(mRad p k n:ℂ)*(mRad p k n:ℂ)^2=(s:ℂ)*(mRad p k n:ℂ):=by field_simp [nz]
 have F:(s:ℂ)*(mRad p k n:ℂ)*((s:ℂ)/(mRad p k n:ℂ))=1:=by
  field_simp [nz]
  linear_combination hs
 rw [E,F,one_smul,add_comm]
theorem actual_eigen_sum(p k:ℤ)(n:ℕ)(v:V32)(u:ℝ):
 eigenData p k n 1 v u+eigenData p k n (-1) v u=(2:ℂ) • modeData p k n v u:=by
 simp only [eigenData,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,neg_div,neg_smul]
 module
theorem standard_response(p k:ℤ)(n:ℕ):
 max (1/2-mRad p k n) (1/2+mRad p k n)=j (p-1) k n+1:=by
 rw [max_eq_right (by linarith [mRad_pos p k n])]
 unfold mRad;ring
#print axioms actual_rad_data
#print axioms actual_rad_mode_square
#print axioms actual_rad_eigen
#print axioms actual_eigen_sum
#print axioms standard_response
end AdS5CFT4.SUSY.IIBSpin.HooftSpin
