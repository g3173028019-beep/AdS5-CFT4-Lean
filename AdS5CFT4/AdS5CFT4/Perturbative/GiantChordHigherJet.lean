import AdS5CFT4.Perturbative.GiantChordDictionary
import AdS5CFT4.Perturbative.GiantCuntzTwoLoopForm

/-! Independent higher weak-coordinate jets of the actual previously
derived classical rotating chord energy. Rather than assume a
Taylor series, rationalize the exact radical twice or three times.
The comparison is in the shared physical tension convention, not
an all-loop extrapolation from the classical energy. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantChord
open Real Filter Set
open scoped Topology

def radic(Q A t:ℝ):ℝ:=sqrt (Q^2+t*A)

theorem second_exact(Q A t:ℝ)(Q0:0<Q)(A0:0≤A)(T:0≤t):
    radic Q A t-Q-t*A/(2*Q)= -(t^2*A^2)/(2*Q*(radic Q A t+Q)^2):=by
  let y:=radic Q A t
  have Y:y^2=Q^2+t*A:=sq_sqrt (by positivity)
  have N:0<y+Q:=add_pos_of_nonneg_of_pos (sqrt_nonneg _) Q0
  have H:y-Q=t*A/(y+Q):=by
    apply (eq_div_iff N.ne').2
    nlinarith only [Y]
  change y-Q-t*A/(2*Q)= -(t^2*A^2)/(2*Q*(y+Q)^2)
  rw [H]
  calc
    _=t*A*(Q-y)/(2*Q*(y+Q)):=by field_simp [Q0.ne',N.ne'] <;>ring
    _= _:=by rw [show Q-y= -(t*A/(y+Q)) by linarith only [H]];field_simp [Q0.ne',N.ne'] <;>ring

theorem third_exact(Q A t:ℝ)(Q0:0<Q)(A0:0≤A)(T:0≤t):
    radic Q A t-Q-t*A/(2*Q)+t^2*A^2/(8*Q^3)=
      t^3*A^3*(radic Q A t+3*Q)/(8*Q^3*(radic Q A t+Q)^3):=by
  let y:=radic Q A t
  have Y:y^2=Q^2+t*A:=sq_sqrt (by positivity)
  have N:0<y+Q:=add_pos_of_nonneg_of_pos (sqrt_nonneg _) Q0
  have H:(y-Q)*(y+Q)=t*A:=by nlinarith only [Y]
  rw [second_exact Q A t Q0 A0 T]
  change -(t^2*A^2)/(2*Q*(y+Q)^2)+t^2*A^2/(8*Q^3)=_
  change _=t^3*A^3*(y+3*Q)/(8*Q^3*(y+Q)^3)
  calc
    _=t^2*A^2*(y-Q)*(y+3*Q)/(8*Q^3*(y+Q)^2):=by field_simp [Q0.ne',N.ne'] <;>ring
    _=t^2*A^2*((y-Q)*(y+Q))*(y+3*Q)/(8*Q^3*(y+Q)^3):=by field_simp [Q0.ne',N.ne'] <;>ring
    _=_:=by rw [H] <;>ring

theorem radic_zero(Q A:ℝ)(Q0:0<Q):radic Q A 0=Q:=by simp [radic,sqrt_sq Q0.le]

theorem second_jet(Q A:ℝ)(Q0:0<Q)(A0:0≤A):
    Tendsto (fun t=>(radic Q A t-Q-t*A/(2*Q))/t^2) (𝓝[>] 0)
      (𝓝 (-(A^2)/(8*Q^3))):=by
  have C:Continuous (radic Q A):=by unfold radic;fun_prop
  have Y:Tendsto (radic Q A) (𝓝[>] (0:ℝ)) (𝓝 Q):=by
    have V:Tendsto (radic Q A) (𝓝[>] (0:ℝ)) (𝓝 (radic Q A 0)):=C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [radic_zero Q A Q0] at V
  have T:Tendsto (fun t=> -(A^2)/(2*Q*(radic Q A t+Q)^2)) (𝓝[>] (0:ℝ))
      (𝓝 (-(A^2)/(2*Q*(Q+Q)^2))):=
    tendsto_const_nhds.div ((Y.add_const Q).pow 2 |>.const_mul (2*Q)) (by positivity)
  have E:-(A^2)/(2*Q*(Q+Q)^2)= -(A^2)/(8*Q^3):=by ring
  rw [E] at T
  apply T.congr' 
  filter_upwards [self_mem_nhdsWithin] with t H
  have P:0<t:=H
  rw [second_exact Q A t Q0 A0 P.le]
  field_simp [P.ne']

theorem third_jet(Q A:ℝ)(Q0:0<Q)(A0:0≤A):
    Tendsto (fun t=>(radic Q A t-Q-t*A/(2*Q)+t^2*A^2/(8*Q^3))/t^3)
      (𝓝[>] 0) (𝓝 (A^3/(16*Q^5))):=by
  have C:Continuous (radic Q A):=by unfold radic;fun_prop
  have Y:Tendsto (radic Q A) (𝓝[>] (0:ℝ)) (𝓝 Q):=by
    have V:Tendsto (radic Q A) (𝓝[>] (0:ℝ)) (𝓝 (radic Q A 0)):=C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [radic_zero Q A Q0] at V
  have T:Tendsto (fun t=>A^3*(radic Q A t+3*Q)/(8*Q^3*(radic Q A t+Q)^3)) (𝓝[>] (0:ℝ))
      (𝓝 (A^3*(Q+3*Q)/(8*Q^3*(Q+Q)^3))):=
    ((Y.add_const (3*Q)).const_mul (A^3)).div (((Y.add_const Q).pow 3).const_mul (8*Q^3)) (by positivity)
  have E:A^3*(Q+3*Q)/(8*Q^3*(Q+Q)^3)=A^3/(16*Q^5):=by
    field_simp [Q0.ne'];ring
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with t H
  have P:0<t:=H
  rw [third_exact Q A t Q0 A0 P.le]
  field_simp [P.ne']

theorem scaled_actual_chord(ξ η:ℂ)(Q t:ℝ):
    chordEnergy ξ η Q (4*π^2*t)=radic Q (‖η-ξ‖^2) t:=by
  unfold chordEnergy radic
  congr 1
  field_simp [pi_ne_zero]

/-- Match the measured two-loop Cuntz expectation to the actual
second coefficient of the independently derived rotating chord. -/
theorem actual_two_loop_match {ξ η:ℂ}(X:‖ξ‖<1)(Y:‖η‖<1)(k:ℕ):
    Tendsto (fun t=>(chordEnergy ξ η ((k:ℝ)+1) (4*π^2*t)-((k:ℝ)+1)-
      t*‖η-ξ‖^2/(2*((k:ℝ)+1)))/t^2) (𝓝[>] 0)
      (𝓝 (GiantCuntz.twoLoop (4*π^2) ξ η (GiantCuntz.groundState ξ η k))):=by
  simp_rw [scaled_actual_chord]
  rw [GiantCuntz.two_loop_energy_coefficient X Y k]
  have T:=second_jet ((k:ℝ)+1) (‖η-ξ‖^2) (by positivity) (by positivity)
  convert T using 1 <;> field_simp [Real.pi_ne_zero,show (k:ℝ)+1≠0 by positivity] <;> ring

#print axioms second_jet
#print axioms third_jet
#print axioms actual_two_loop_match
end AdS5CFT4.Perturbative.GiantChord
