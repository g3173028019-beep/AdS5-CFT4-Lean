import AdS5CFT4.Moduli.D3SymmetricThermalEuler
/-! UV test of the genuine selected finite-temperature profile
r=κ z+c z⁵, with no other normalizable deformation inserted.
Factor the exact shape EL through s=z⁴, and compute its regular
leading jets before taking any singular z→0 limit. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3SymmetricThermal
open Real Filter Set
open scoped Topology ContDiff

def uvR(k c s:ℝ):ℝ:=k+c*s
def uvW(k c s:ℝ):ℝ:=k+5*c*s
def uvA(k c s:ℝ):ℝ:=sqrt (uvR k c s^4+k^2)
def uvF(k c s:ℝ):ℝ:=sqrt (1+(1-s)*uvW k c s^2)
def uvP(k c s:ℝ):ℝ:=uvA k c s*(1-s)*uvW k c s/uvF k c s-(1-s)*uvR k c s^2
def uvG(k c s:ℝ):ℝ:=2*uvR k c s^3*uvF k c s/uvA k c s-2*(1-s)*uvR k c s*uvW k c s

theorem uvA_zero{k:ℝ}(hk:0<k)(c:ℝ):uvA k c 0=k*sqrt (1+k^2):=by
  unfold uvA uvR
  simp only [mul_zero,add_zero]
  rw [show k^4+k^2=k^2*(1+k^2) by ring,sqrt_mul (sq_nonneg k),sqrt_sq hk.le]
theorem uvF_zero(k c:ℝ):uvF k c 0=sqrt (1+k^2):=by
  simp [uvF,uvW]
theorem uvR_deriv(k c s:ℝ):HasDerivAt (uvR k c) c s:=by
  unfold uvR
  simpa using ((hasDerivAt_id' s).const_mul c).const_add k
theorem uvW_deriv(k c s:ℝ):HasDerivAt (uvW k c) (5*c) s:=by
  unfold uvW
  simpa using ((hasDerivAt_id' s).const_mul (5*c)).const_add k
theorem uvA_deriv_zero{k:ℝ}(hk:0<k)(c:ℝ):
    HasDerivAt (uvA k c) (2*k^2*c/sqrt (1+k^2)) 0:=by
  have P:0<uvR k c 0^4+k^2:=by positivity
  have D:=(((uvR_deriv k c 0).pow 4).add_const (k^2)).sqrt P.ne'
  unfold uvA
  apply D.congr_deriv
  simp only [Pi.pow_apply,uvR,mul_zero,add_zero]
  rw [show sqrt (k^4+k^2)=k*sqrt (1+k^2) from by simpa [uvA,uvR] using uvA_zero hk c]
  field_simp [hk.ne',(sqrt_pos.mpr (by positivity:0<1+k^2)).ne']
  <;>ring

theorem uvF_deriv_zero(k c:ℝ):
    HasDerivAt (uvF k c) ((10*k*c-k^2)/(2*sqrt (1+k^2))) 0:=by
  have P:0<1+(1-(0:ℝ))*uvW k c 0^2:=by simp [uvW];positivity
  have D:=((((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id' 0)).mul
    ((uvW_deriv k c 0).pow 2)).const_add 1).sqrt P.ne'
  unfold uvF
  apply D.congr_deriv
  simp [uvW]
  <;>ring
theorem uv_regular_jets{k:ℝ}(hk:0<k)(c:ℝ):
    uvP k c 0=0 ∧ uvG k c 0=0 ∧
    HasDerivAt (uvP k c) (k*(6*c+k^3)/(2*(1+k^2))) 0 ∧
    HasDerivAt (uvG k c) (k*(-6*c+k^3+2*k)/(1+k^2)) 0:=by
  have Q:0<sqrt (1+k^2):=sqrt_pos.mpr (by positivity)
  have Q2:=sq_sqrt (by positivity:0≤1+k^2)
  have A:=uvA_deriv_zero hk c
  have F:=uvF_deriv_zero k c
  have R:=uvR_deriv k c 0
  have W:=uvW_deriv k c 0
  have M:HasDerivAt (fun s:ℝ=>1-s) (-1) 0:=by
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id' 0) using 1 <;> norm_num
  have AV:=uvA_zero hk c
  have FV:=uvF_zero k c
  constructor
  · unfold uvP
    rw [AV,FV]
    simp [uvR,uvW,Q.ne']
    <;>field_simp [Q.ne'] <;> ring
  constructor
  · unfold uvG
    rw [AV,FV]
    simp [uvR,uvW,Q.ne',hk.ne']
    <;>field_simp [Q.ne',hk.ne'] <;>ring
  constructor
  · have D:=(((A.mul M).mul W).div F (by rw [FV];exact Q.ne')).sub (M.mul (R.pow 2))
    unfold uvP
    apply D.congr_deriv
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.div_apply,AV,FV,uvR,uvW,mul_zero,add_zero,sub_zero]
    field_simp [Q.ne',show 1+k^2≠0 by positivity]
    simp only [Q2,show (sqrt (1+k^2))^3=sqrt (1+k^2)*(1+k^2) by rw [pow_succ,Q2];ring]
    <;>ring
  · have D:=((((R.pow 3).const_mul 2).mul F).div A (by rw [AV];positivity)).sub (((M.mul R).mul W).const_mul 2)
    unfold uvG
    convert D using 1
    · funext s
      simp only [Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply];ring
    · simp only [Pi.mul_apply,Pi.pow_apply,Pi.div_apply,AV,FV,uvR,uvW,mul_zero,add_zero,sub_zero]
      field_simp [Q.ne',hk.ne',show 1+k^2≠0 by positivity]
      simp only [Q2,show (sqrt (1+k^2))^3=sqrt (1+k^2)*(1+k^2) by rw [pow_succ,Q2];ring]
      <;>ring

theorem uv_shape_factor{k z:ℝ}(hz:0<z)(k0 c:ℝ):
    shapeAmp z (z*uvR k0 c (z^4)) k0=z^2*uvA k0 c (z^4) ∧
    shapeSpeed z (uvW k0 c (z^4))=uvF k0 c (z^4):=by
  constructor
  · unfold shapeAmp uvA
    rw [show (z*uvR k0 c (z^4))^4+k0^2*z^4=z^4*(uvR k0 c (z^4)^4+k0^2) by ring,
      sqrt_mul (by positivity),show sqrt (z^4)=z^2 by rw [show z^4=(z^2)^2 by ring,sqrt_sq (sq_nonneg z)]]
  · rfl

theorem uv_actual_PG{z:ℝ}(hz:0<z)(k c:ℝ):
    momentum z (z*uvR k c (z^4)) (uvW k c (z^4)) k=uvP k c (z^4)/z^2 ∧
    force z (z*uvR k c (z^4)) (uvW k c (z^4)) k=uvG k c (z^4)/z^3:=by
  have F:=uv_shape_factor (k:=k) hz k c
  constructor
  · unfold momentum
    rw [F.1,F.2]
    unfold uvP rr f Localization.ThermalString.black
    rw [show z^4*uvF k c (z^4)=(z^2)*(z^2*uvF k c (z^4)) by ring]
    -- Divisions also coincide in a degenerate square-root branch.
    by_cases Z:uvF k c (z^4)=0
    · simp [Z] <;>field_simp [hz.ne'] <;>ring
    · field_simp [hz.ne',Z] <;>ring
  · unfold force
    rw [F.1,F.2]
    unfold uvG rr
    by_cases Z:uvA k c (z^4)=0
    · simp [Z] <;>field_simp [hz.ne'] <;>ring
    · field_simp [hz.ne',Z] <;>ring

#print axioms uv_regular_jets
#print axioms uv_actual_PG
end AdS5CFT4.Moduli.D3SymmetricThermal
