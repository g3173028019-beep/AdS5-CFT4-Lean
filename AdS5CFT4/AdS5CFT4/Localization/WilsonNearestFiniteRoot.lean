import AdS5CFT4.Localization.WilsonResponseDisk
import AdS5CFT4.Localization.WilsonPlanarNegative
/-! The actual nearest negative coupling zero from the true
associated-Laguerre root set. Normalize by four because the
planar signed parameter is u=λ/4. -/
noncomputable section
open Real Complex Polynomial Finset
namespace AdS5CFT4.Localization.WilsonZeros

theorem min_root_exists(n:ℕ)(N:0<n):∃r∈rootSet n,∀z∈rootSet n,sPole n r ≤ sPole n z:=by
  have H:(rootSet n).Nonempty:=card_pos.mp (by rw [rootSet_card];exact N)
  exact exists_min_image (rootSet n) (sPole n) H

def minRoot(n:ℕ):ℂ:=if H:0<n then Classical.choose (min_root_exists n H) else 0
def radiusU(n:ℕ):ℝ:=sPole n (minRoot n)/4

theorem minRoot_spec(n:ℕ)(N:0<n):
    minRoot n∈rootSet n ∧ ∀z∈rootSet n,sPole n (minRoot n) ≤ sPole n z:=by
  unfold minRoot
  rw [dif_pos N]
  exact Classical.choose_spec (min_root_exists n N)

theorem radiusU_pos(n:ℕ)(N:0<n):0<radiusU n:=by
  unfold radiusU
  exact div_pos (sPole_pos n (minRoot_spec n N).1) (by norm_num)

theorem root_scaled_iff(n:ℕ)(u:ℝ):
    scaledPolynomial (n+1) (-u)=0↔value n ((scale n:ℂ)*((-4*u:ℝ):ℂ))=0:=by
  have E:scale n*(-4*u)= -u/((n:ℝ)+1):=by unfold scale;field_simp <;> ring
  rw [←Complex.ofReal_mul,E,value_real,eval_associated,Complex.ofReal_eq_zero]
  unfold scaledPolynomial
  push_cast
  exact div_eq_zero_iff.trans (or_iff_left (by positivity : (n:ℝ)+1 ≠ 0))

theorem radiusU_actual_root(n:ℕ)(N:0<n):
    scaledPolynomial (n+1) (-radiusU n)=0:=by
  apply (root_scaled_iff n _).2
  have R: minRoot n∈rootSet n:=(minRoot_spec n N).1
  have E:=root_scale_eq n R
  have J:(scale n:ℂ)*((-4*radiusU n:ℝ):ℂ)=minRoot n:=by
    unfold radiusU
    push_cast
    rw [show (-4:ℂ)*((sPole n (minRoot n):ℂ)/4)=-(sPole n (minRoot n):ℂ) by ring, mul_neg,E,neg_neg]
  rw [J]
  exact (mem_roots (cp_ne n)).mp R

theorem radiusU_min(n:ℕ)(N:0<n){u:ℝ}(H:scaledPolynomial (n+1) (-u)=0):
    radiusU n≤u:=by
  let r:ℂ:=(scale n:ℂ)*((-4*u:ℝ):ℂ)
  have Z:r∈rootSet n:=(mem_roots (cp_ne n)).mpr ((root_scaled_iff n u).mp H)
  have T: sPole n r=4*u:=by
    unfold sPole r
    rw [Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    field_simp [(scale_pos n).ne']
    <;> ring
  have M: sPole n (minRoot n)≤4*u:=T ▸ (minRoot_spec n N).2 r Z
  unfold radiusU
  linarith

theorem scaled_zero(n:ℕ):scaledPolynomial (n+1) 0=1:=by
  unfold scaledPolynomial
  simp only [zero_div]
  rw [associatedAtNeg,sum_eq_single 0]
  · simp [show (n:ℝ)+1≠0 by positivity]
  · intro k K D
    simp [zero_pow D]
  · simp

#print axioms radiusU_actual_root
#print axioms radiusU_min
end AdS5CFT4.Localization.WilsonZeros
