import AdS5CFT4.Localization.LatitudeDisk
/-! # The actual DGRT latitude string for a finite-distance spherical primary
Giombi–Pestun arXiv:0906.1572 Eq.5.28. In ξ=tanhσ the external
hemisphere has fixed latitude height h=sechσ₀, radius c=tanhσ₀;
the internal equator uses q=(c+ξ)/(1+cξ) and the opposite azimuth.
We derive actual coordinate derivatives and their flat conformal
energy densities, including the AdS radial derivative. This is
distinct from the earlier bare circular far-field vertex.
-/
open Real Set
noncomputable section
namespace AdS5CFT4.Localization.LatitudeLocalWorldsheet
open LatitudeDisk
def root(z:ℝ):ℝ:=sqrt (1-z^2)
def extPoint(c h z t:ℝ):Fin 5→ℝ:=
  ![c*root z*cos t,c*root z*sin t,h,0,c*z]
def extSigma(c z t:ℝ):Fin 5→ℝ:=
  ![-c*z*root z*cos t,-c*z*root z*sin t,0,0,c*(1-z^2)]
def extTau(c z t:ℝ):Fin 5→ℝ:=
  ![-c*root z*sin t,c*root z*cos t,0,0,0]
def intPoint(c z t:ℝ):Fin 3→ℝ:=
  ![-root (q c z)*cos t,-root (q c z)*sin t,q c z]
def intSigma(c z t:ℝ):Fin 3→ℝ:=
  ![q c z*root (q c z)*cos t,q c z*root (q c z)*sin t,1-(q c z)^2]
def intTau(c z t:ℝ):Fin 3→ℝ:=
  ![root (q c z)*sin t,-root (q c z)*cos t,0]
theorem root_pos {z:ℝ}(Z:z∈Ioo (0:ℝ) 1):0<root z:=by
  unfold root
  apply sqrt_pos.2
  nlinarith [mul_pos (sub_pos.mpr Z.2) (show 0<1+z by linarith [Z.1])]
theorem root_sq {z:ℝ}(Z:z∈Ioo (0:ℝ) 1):(root z)^2=1-z^2:=sq_sqrt (by nlinarith [mul_pos (sub_pos.mpr Z.2) (show 0<1+z by linarith [Z.1])])
theorem root_D {z:ℝ}(Z:z∈Ioo (0:ℝ) 1):HasDerivAt root (-z/root z) z:=by
  have P:0<1-z^2:=by nlinarith [mul_pos (sub_pos.mpr Z.2) (show 0<1+z by linarith [Z.1])]
  apply ((((hasDerivAt_id' z).pow 2).const_sub 1).sqrt P.ne').congr_deriv
  unfold root
  simp only [Pi.pow_apply,id_eq]
  field_simp [(sqrt_pos.2 P).ne'] <;>ring

theorem q_positive {c z:ℝ}(C:c∈Ioo (0:ℝ) 1)(Z:z∈Ioo (0:ℝ) 1):
    q c z∈Ioo (0:ℝ) 1:=by
  have P:0<1+c*z:=by positivity [C.1,Z.1]
  constructor
  · exact div_pos (add_pos C.1 Z.1) P
  · apply (div_lt_one P).2
    nlinarith only [mul_pos (sub_pos.mpr C.2) (sub_pos.mpr Z.2)]

theorem ext_z_deriv(c h t:ℝ){z:ℝ}(Z:z∈Ioo (0:ℝ) 1)(i:Fin 5):
    (1-z^2)*deriv (fun v ↦extPoint c h v t i) z=extSigma c z t i:=by
  have S:=root_pos Z
  have Q:=root_sq Z
  fin_cases i
  · have D:HasDerivAt (fun v ↦extPoint c h v t 0) (c*(-z/root z)*cos t) z:=
      ((root_D Z).const_mul c).mul_const _
    change (1-z^2)*deriv (fun v ↦extPoint c h v t 0) z=extSigma c z t 0
    rw [D.deriv]
    simp [extSigma]
    field_simp [S.ne']
    linear_combination c*z*cos t*Q
  · have D:HasDerivAt (fun v ↦extPoint c h v t 1) (c*(-z/root z)*sin t) z:=
      ((root_D Z).const_mul c).mul_const _
    change (1-z^2)*deriv (fun v ↦extPoint c h v t 1) z=extSigma c z t 1
    rw [D.deriv]
    simp [extSigma]
    field_simp [S.ne']
    linear_combination c*z*sin t*Q
  · simp [extPoint,extSigma]
  · simp [extPoint,extSigma]
  · have D:HasDerivAt (fun v ↦extPoint c h v t 4) c z:=by simpa [extPoint] using (hasDerivAt_id' z).const_mul c
    change (1-z^2)*deriv (fun v ↦extPoint c h v t 4) z=extSigma c z t 4
    rw [D.deriv]
    simp [extSigma]
    ring

theorem ext_t_deriv(c h z t:ℝ)(i:Fin 5):
    HasDerivAt (fun v ↦extPoint c h z v i) (extTau c z t i) t:=by
  fin_cases i
  · convert ((hasDerivAt_cos t).const_mul (c*root z)) using 1 <;>simp [extPoint,extTau] <;>ring
  · exact (hasDerivAt_sin t).const_mul _
  · exact hasDerivAt_const t h
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t (c*z)

theorem int_z_deriv {c z:ℝ}(C:c∈Ioo (0:ℝ) 1)(Z:z∈Ioo (0:ℝ) 1)(t:ℝ)(i:Fin 3):
    (1-z^2)*deriv (fun v ↦intPoint c v t i) z=intSigma c z t i:=by
  have D0:0<1+c*z:=by positivity [C.1,Z.1]
  have Q:=q_positive C Z
  have S:=root_pos Q
  have E:k c z*(1-z^2)=1-(q c z)^2:=(round c z D0.ne').symm
  have R:=root_sq Q
  have T:HasDerivAt (fun x ↦root (q c x)) (-(q c z)/root (q c z)*k c z) z:=
    (root_D Q).comp z (q_der D0.ne')
  fin_cases i
  · have D:HasDerivAt (fun v ↦intPoint c v t 0)
      (-(-(q c z)/root (q c z)*k c z)*cos t) z:=T.neg.mul_const _
    change (1-z^2)*deriv (fun v ↦intPoint c v t 0) z=intSigma c z t 0
    rw [D.deriv]
    simp [intSigma]
    field_simp [S.ne']
    linear_combination q c z*cos t*(E-R)
  · have D:HasDerivAt (fun v ↦intPoint c v t 1)
      (-(-(q c z)/root (q c z)*k c z)*sin t) z:=T.neg.mul_const _
    change (1-z^2)*deriv (fun v ↦intPoint c v t 1) z=intSigma c z t 1
    rw [D.deriv]
    simp [intSigma]
    field_simp [S.ne']
    linear_combination q c z*sin t*(E-R)
  · have D:HasDerivAt (fun v ↦intPoint c v t 2) (k c z) z:=q_der D0.ne'
    change (1-z^2)*deriv (fun v ↦intPoint c v t 2) z=intSigma c z t 2
    rw [D.deriv]
    simp [intSigma]
    linarith only [E]

theorem int_t_deriv(c z t:ℝ)(i:Fin 3):
    HasDerivAt (fun v ↦intPoint c z v i) (intTau c z t i) t:=by
  fin_cases i
  · convert ((hasDerivAt_cos t).const_mul (-root (q c z))) using 1 <;>simp [intPoint,intTau] <;>ring
  · convert ((hasDerivAt_sin t).const_mul (-root (q c z))) using 1 <;>simp [intPoint,intTau] <;>ring
  · exact hasDerivAt_const t (q c z)

def extEnergy(c z t:ℝ):ℝ:=∑i,((extSigma c z t i)^2+(extTau c z t i)^2)
def intEnergy(c z t:ℝ):ℝ:=∑i,((intSigma c z t i)^2+(intTau c z t i)^2)

theorem ext_energy {z:ℝ}(Z:z∈Ioo (0:ℝ) 1)(c t:ℝ):
    extEnergy c z t=2*c^2*(1-z^2):=by
  unfold extEnergy
  simp [extSigma,extTau,Fin.sum_univ_succ]
  simp only [mul_pow,neg_sq,root_sq Z]
  linear_combination (c^2*(1-z^2)*(z^2+1))*(sin_sq_add_cos_sq t)

theorem int_energy {c z:ℝ}(C:c∈Ioo (0:ℝ) 1)(Z:z∈Ioo (0:ℝ) 1)(t:ℝ):
    intEnergy c z t=2*(1-(q c z)^2):=by
  have Q:=q_positive C Z
  unfold intEnergy
  simp [intSigma,intTau,Fin.sum_univ_succ]
  simp only [mul_pow,neg_sq,root_sq Q]
  linear_combination ((1-(q c z)^2)*((q c z)^2+1))*(sin_sq_add_cos_sq t)

theorem ext_denominator {c h z:ℝ}(C:c^2+h^2=1)(Z:z∈Ioo (0:ℝ) 1)(t e:ℝ)(E:e^2=1):
    (∑i:Fin 5,(extPoint c h z t i-(![0,0,e,0,0]:Fin 5→ℝ) i)^2)=2*(1-e*h):=by
  simp [extPoint,Fin.sum_univ_succ]
  simp only [mul_pow,root_sq Z]
  linear_combination c^2*(1-z^2)*(sin_sq_add_cos_sq t)+C+E

#print axioms ext_z_deriv
#print axioms int_z_deriv
#print axioms ext_energy
#print axioms int_energy
#print axioms ext_denominator
end AdS5CFT4.Localization.LatitudeLocalWorldsheet
