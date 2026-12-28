import AdS5CFT4.Gauge.ThermalDilatinoProfile
/-! Actual regular Lorentzian ingoing frame from the static
near-horizon spin frame. In EF coordinates, e^t+e^r=√f dv,
e^t−e^r=√f dv−2 dr/√f. The boost with t=f^{1/4} has the
correct inverse hyperbolic coframe weights t⁻²,t² and regular
ingoing orthonormal E^t=(1+f)dv/2−dr,E^r=(1−f)dv/2+dr.
Spin lift is checked by literal 5d Clifford projectors. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalDilatino
open Matrix Complex AdS5CFT4.SUSY.SchurKK
open RNDirac (gamma)

def B:Mat:=gamma 0*gamma 4
def bp:Mat:=(1/2:ℂ) • ((1:Mat)+B)
def bm:Mat:=(1/2:ℂ) • ((1:Mat)-B)
theorem radial_sq:gamma 0*gamma 0=1:=by rw [RNDirac.gamma_square];norm_num [RNDirac.eta]
theorem time_sq:gamma 4*gamma 4= -(1:Mat):=by rw [RNDirac.gamma_square];norm_num [RNDirac.eta]
theorem B_sq:B*B=1:=by
  unfold B
  calc (gamma 0*gamma 4)*(gamma 0*gamma 4)=gamma 0*(gamma 4*gamma 0)*gamma 4:=by noncomm_ring
       _=gamma 0*(-(gamma 0*gamma 4))*gamma 4:=by rw [RNDirac.gamma_anti (by decide:(4:RNDirac.Ix)≠0)]
       _= -(gamma 0*gamma 0)*(gamma 4*gamma 4):=by noncomm_ring
       _=1:=by rw [radial_sq,time_sq];simp
theorem projector_sum:bp+bm=1:=by unfold bp bm;module
theorem projector_products:
    bp*bp=bp ∧ bm*bm=bm ∧ bp*bm=0 ∧ bm*bp=0:=by
  unfold bp bm
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,add_mul,mul_add,sub_mul,mul_sub,B_sq,one_mul,mul_one]
  refine ⟨?_,?_,?_,?_⟩ <;>module

def boost(t:ℂ):Mat:=t⁻¹ • bp+t • bm
def boostInv(t:ℂ):Mat:=t • bp+t⁻¹ • bm
theorem boost_inverse {t:ℂ}(ht:t≠0):
    boost t*boostInv t=1 ∧ boostInv t*boost t=1:=by
  obtain ⟨A,C,D,E⟩:=projector_products
  unfold boost boostInv
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,A,C,D,E,smul_zero,zero_add,add_zero,
    inv_mul_cancel₀ ht,mul_inv_cancel₀ ht,one_smul,projector_sum]
  simp [projector_sum,add_comm]

theorem B_radial:B*gamma 0= -(gamma 0*B) ∧ gamma 0*B=gamma 4:=by
  constructor
  · unfold B
    rw [mul_assoc, RNDirac.gamma_anti (by decide:(4:RNDirac.Ix)≠0)]
    noncomm_ring
  · unfold B;rw [←mul_assoc,radial_sq,one_mul]
theorem B_time:B*gamma 4= -(gamma 4*B) ∧ gamma 4*B=gamma 0:=by
  have A:gamma 4*gamma 0= -(gamma 0*gamma 4):=RNDirac.gamma_anti (by decide)
  have D:gamma 4*B=gamma 0:=by
    unfold B;rw [←mul_assoc,A,neg_mul,mul_assoc,time_sq,mul_neg,mul_one,neg_neg]
  refine ⟨?_,D⟩
  rw [D];unfold B;rw [mul_assoc,time_sq,mul_neg,mul_one]
theorem flip_projectors (G:Mat)(anti:B*G= -(G*B)):
    bp*G=G*bm ∧ bm*G=G*bp:=by
  unfold bp bm
  simp only [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,anti,sub_neg_eq_add]
  simp [sub_eq_add_neg]
theorem boost_flip (G:Mat)(anti:B*G= -(G*B))(t:ℂ):
    boost t*G=G*boostInv t:=by
  obtain ⟨A,C⟩:=flip_projectors G anti
  unfold boost boostInv
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,A,C]
  abel

theorem boost_square_inv (t:ℂ):
    boostInv t*boostInv t=t^2 • bp+t⁻¹^2 • bm:=by
  obtain ⟨A,C,D,E⟩:=projector_products
  unfold boostInv
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,A,C,D,E,smul_zero,zero_add,add_zero,pow_two]

theorem actual_spin_lift (G J:Mat)(anti:B*G= -(G*B))(related:G*B=J)(t:ℂ):
    boost t*G*boostInv t=((t^2+t⁻¹^2)/2) • G+((t^2-t⁻¹^2)/2) • J:=by
  rw [boost_flip G anti t,mul_assoc,boost_square_inv]
  unfold bp bm
  simp only [mul_add,mul_smul_comm,mul_sub,mul_one,related,smul_add,smul_sub,smul_smul]
  module

/-- Literal null coframe transformation at arbitrary vector (dv,dr);
this is the regular EF pair, not the singular diagonal Schwarzschild
coframe at the horizon. -/
theorem regular_coframe {f:ℝ}(hf:0<f)(v r:ℝ):
    (Real.sqrt f)⁻¹*(Real.sqrt f*v-r/Real.sqrt f+r/Real.sqrt f)=v ∧
    Real.sqrt f*(Real.sqrt f*v-r/Real.sqrt f-r/Real.sqrt f)=f*v-2*r:=by
  have S:0<Real.sqrt f:=Real.sqrt_pos.mpr hf
  constructor
  · field_simp [S.ne'] <;>ring
  · have E:=Real.sq_sqrt hf.le
    field_simp [S.ne']
    rw [E]
    ring
theorem EF_pair_regular (f v r:ℝ):
    -(((1+f)/2)*v-r)^2+(((1-f)/2)*v+r)^2= -f*v^2+2*v*r:=by ring
#print axioms B_sq
#print axioms projector_products
#print axioms boost_inverse
#print axioms actual_spin_lift
#print axioms regular_coframe
end AdS5CFT4.Gauge.ThermalDilatino
