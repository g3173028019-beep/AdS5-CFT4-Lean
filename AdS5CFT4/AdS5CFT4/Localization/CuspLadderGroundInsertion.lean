import AdS5CFT4.Localization.CuspLadderGroundMass
/-! Inverse-cosh fourth moment with the explicit zero-angle kernel. See arXiv:1203.1019. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.LadderFinite
open AdS5CFT4.Perturbative.CuspLadder

lemma pzero(x:ℝ):shape 0 x=1/(16*cosh (x/2)^2):=by
  unfold shape
  rw [zeroAngle_rung,sub_zero]

lemma insertion_shift(v x:ℝ):ground v x^2/cosh (x/2)^4=ground (v+2) x^2:=by
  rw [←show v+1+1=v+2 by ring,shifted_sq,shifted_sq,div_div]
  ring

def waveInsert(v c:ℝ):ℝ:=(∫x,(1/(c*cosh (x/2)^2))^2*ground v x^2)/waveMass v

theorem actual_wave_moment(v c:ℝ)(V:0 < v)(C:c≠0):
    waveInsert v c=(2*v*(2*v+2))/(c^2*(2*v+1)*(2*v+3)):=by
  have E:∀ x:ℝ,(1/(c*cosh (x/2)^2))^2*ground v x^2=(1/c^2)*ground (v+2) x^2:=by
    intro x
    rw [←insertion_shift]
    field_simp [C,(cosh_pos (x/2)).ne']
  unfold waveInsert
  simp_rw [E,integral_const_mul]
  change ((1/c^2)*waveMass (v+2))/waveMass v=_
  rw [mul_div_assoc,actual_two_shift v V]
  field_simp [C,show 2*v+1≠0 by linarith,show 2*v+3≠0 by linarith]
  <;>ring

def meanP0Sq(v:ℝ):ℝ:=(∫x,shape 0 x^2*ground v x^2)/waveMass v
theorem actual_p0_sq(v:ℝ)(V:0 < v):
    meanP0Sq v=(v*(v+1))/(64*(2*v+1)*(2*v+3)):=by
  unfold meanP0Sq
  simp_rw [pzero]
  change waveInsert v 16=_
  rw [actual_wave_moment v 16 V (by norm_num)]
  field_simp [show 2*v+1≠0 by linarith,show 2*v+3≠0 by linarith]
  <;>ring

theorem insertion_vs_kernel(v:ℝ)(V:0 < v):
    waveInsert v 2=4*waveInsert v 4 ∧
    waveInsert v 4=(v*(v+1))/(4*(2*v+1)*(2*v+3)):=by
  rw [actual_wave_moment v 2 V (by norm_num),actual_wave_moment v 4 V (by norm_num)]
  constructor <;> field_simp [show 2*v+1≠0 by linarith,show 2*v+3≠0 by linarith] <;>ring

#print axioms actual_p0_sq
#print axioms insertion_vs_kernel
end AdS5CFT4.Localization.LadderFinite
