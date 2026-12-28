import AdS5CFT4.Moduli.CoulombDecayPhaseSpace
/-! Genuine massive scalar-pair phase space of a neutral quadratic
operator. Use the already measured original invariant two-particle
bin and actual energy derivative, rather than postulating sqrt
threshold. The conversion from Wightman Fourier convention 2πρ(s)
to KL density is the conventional explicit external normalization. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open Real Set Filter
open scoped Topology
def threshold(m s:ℝ):ℝ:=if 4*m^2<s then sqrt (1-4*m^2/s)/(16*π^2) else 0
def momentum(m s:ℝ):ℝ:=sqrt (s/4-m^2)
lemma momentum_pos{m s:ℝ}(above:4*m^2<s):0<momentum m s:=sqrt_pos.mpr (by linarith)
lemma momentum_sq{m s:ℝ}(above:4*m^2<s):
 momentum m s^2=s/4-m^2:=Real.sq_sqrt (by linarith)
lemma actual_two_energy{m s:ℝ}(above:4*m^2<s):
 StaticForce.totalEnergy m m (momentum m s)=sqrt s:=by
 have S:0<s:=by nlinarith [sq_nonneg m]
 unfold StaticForce.totalEnergy StaticForce.energy
 rw [momentum_sq above]
 have E:m^2+(s/4-m^2)=s/4:=by ring
 rw [E,Real.sqrt_div' _ (by norm_num:0≤(4:ℝ))]
 norm_num
lemma velocity_threshold{m s:ℝ}(above:4*m^2<s):
 2*momentum m s/sqrt s=sqrt (1-4*m^2/s):=by
 have S:0<s:=by nlinarith [sq_nonneg m]
 have H:0<sqrt s:=sqrt_pos.mpr S
 have Q:0≤2*momentum m s/sqrt s:=by positivity [momentum_pos above]
 have E:(2*momentum m s/sqrt s)^2=1-4*m^2/s:=by
  rw [div_pow,mul_pow,momentum_sq above,Real.sq_sqrt S.le]
  field_simp [S.ne']
  <;>ring
 rw [←E,Real.sqrt_sq Q]
theorem actual_measured_threshold{m s:ℝ}(mp:0<m)(above:4*m^2<s):
 StaticForce.density m m (momentum m s)/(2*π)=threshold m s:=by
 rw [StaticForce.actual_density mp mp (momentum_pos above),actual_two_energy above,threshold,if_pos above,
     ←velocity_threshold above]
 have S:0<s:=by nlinarith [sq_nonneg m]
 field_simp [pi_ne_zero,(sqrt_pos.mpr S).ne']
 <;>ring
theorem actual_above_threshold_support{m s:ℝ}(above:4*m^2<s):0<threshold m s:=by
 rw [threshold,if_pos above,←velocity_threshold above]
 have S:0<s:=by nlinarith [sq_nonneg m]
 exact div_pos (div_pos (mul_pos (by norm_num) (momentum_pos above)) (sqrt_pos.mpr S))
   (mul_pos (by norm_num) (sq_pos_of_pos pi_pos))
theorem exact_below_threshold{m s:ℝ}(below:s≤4*m^2):threshold m s=0:=by simp [threshold,not_lt.mpr below]
#print axioms actual_measured_threshold
#print axioms actual_above_threshold_support
end AdS5CFT4.Moduli.CoulombThreshold
