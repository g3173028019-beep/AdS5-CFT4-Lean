import AdS5CFT4.Perturbative.GKPBubbleTimelike
import AdS5CFT4.Perturbative.GKPBubbleAnalytic

/-! The selected heavy AdS_3 worldsheet boson self-energy of
Giombi-Ricci-Roiban-Tseytlin (1011.2755v3 Eq.3.19).
The gauge-fixed GS graph numerator and regulated finite
tadpole combination are explicit physical inputs.
Independently measured bubble masters determine the
on-shell limit and the actual square-root term from the
fermion graph; no higher-loop stability claim. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKPBubble
open Real Set Filter
open scoped Topology

def invariant(e:ℝ):ℝ:=e^2-4

def boson44Coeff(k z:ℝ):ℝ:=2/z^2*(z+4)^2*(z-2*k^2)^2
def boson22Coeff(k z:ℝ):ℝ:=(z+4)^2+64*(k^4/z^2-k^2/z)
def fermionCoeff(k z:ℝ):ℝ:= -4*k^2/z^2*(z^2+4*k^2)
def tadpoleCoeff(z:ℝ):ℝ:=(z+4)*(3*log 2/(2*π))

def selfEnergy(k e:ℝ):ℝ:=
  let z:=invariant e
  boson44Coeff k z*parameterBubble 4 4 z+
  boson22Coeff k z*parameterBubble 2 2 z+
  fermionCoeff k z*(z+4)*parameterBubble 1 1 z+tadpoleCoeff z

theorem equal_mass_regular_limit {m:ℝ}(M:1 < m):
    Tendsto (fun e:ℝ=>parameterBubble m m (invariant e))
      (𝓝[>] 0) (𝓝 (parameterBubble m m (-4))):=by
  have M0:0 < m:=by linarith
  have Z:((-4:ℝ):ℂ)∈halfPlane m:=by change -4*m < (-4:ℝ);linarith
  have A:ContinuousAt (cBubble m) ((-4:ℝ):ℂ):=(cBubble_holomorphic M0 _ Z).continuousAt
  have B:Continuous (fun e:ℝ=>((invariant e:ℝ):ℂ)):=by unfold invariant;fun_prop
  have U:Tendsto (fun e:ℝ=>((invariant e:ℝ):ℂ)) (𝓝[>] 0) (𝓝 ((-4:ℝ):ℂ)):=by
    simpa [invariant] using (B.tendsto 0).mono_left nhdsWithin_le_nhds
  have H:(fun e:ℝ=>(cBubble m ((invariant e:ℝ):ℂ)).re)=fun e=>parameterBubble m m (invariant e):=by
    funext e;rw [real_parameter];rfl
  have K:=(Complex.continuous_re.tendsto (cBubble m ((-4:ℝ):ℂ))).comp (A.tendsto.comp U)
  change Tendsto (fun e:ℝ=>(cBubble m ((invariant e:ℝ):ℂ)).re) _ _ at K
  rw [H,real_parameter] at K
  exact K

set_option maxHeartbeats 500000 in
theorem coefficient_limits(k:ℝ):
    Tendsto (fun e=>boson44Coeff k (invariant e)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun e=>boson22Coeff k (invariant e)) (𝓝[>] 0) (𝓝 (4*k^4+16*k^2)) ∧
    Tendsto (fun e=>fermionCoeff k (invariant e)) (𝓝[>] 0) (𝓝 (-(k^2*(k^2+4)))) ∧
    Tendsto (fun e=>tadpoleCoeff (invariant e)) (𝓝[>] 0) (𝓝 0):=by
  have U:Tendsto invariant (𝓝[>] 0) (𝓝 (-4)):=by
    have C:Continuous invariant:=by unfold invariant;fun_prop
    simpa [invariant] using (C.tendsto 0).mono_left nhdsWithin_le_nhds
  have A:ContinuousAt (boson44Coeff k) (-4):=by
    unfold boson44Coeff;fun_prop (disch:=norm_num)
  have B:ContinuousAt (boson22Coeff k) (-4):=by
    unfold boson22Coeff;fun_prop (disch:=norm_num)
  have C:ContinuousAt (fermionCoeff k) (-4):=by
    unfold fermionCoeff;fun_prop (disch:=norm_num)
  have D:Continuous tadpoleCoeff:=by unfold tadpoleCoeff;fun_prop
  have V:boson22Coeff k (-4)=4*k^4+16*k^2:=by unfold boson22Coeff;norm_num <;>ring
  have W:fermionCoeff k (-4)= -(k^2*(k^2+4)):=by unfold fermionCoeff;norm_num <;>ring
  have X:boson44Coeff k (-4)=0:=by
    unfold boson44Coeff
    rw [show (-4:ℝ)+4=0 by ring]
    simp only [zero_pow (by decide:2≠0),mul_zero,zero_mul]
  have Y:tadpoleCoeff (-4)=0:=by
    unfold tadpoleCoeff
    rw [show (-4:ℝ)+4=0 by ring,zero_mul]
  refine ⟨?_,?_,?_,?_⟩
  · have K:=A.tendsto.comp U
    rw [X] at K
    exact K
  · rw [←V];exact B.tendsto.comp U
  · rw [←W];exact C.tendsto.comp U
  · have K:=(D.tendsto (-4:ℝ)).comp U
    rw [Y] at K
    exact K

theorem actual_fermion_branch(k:ℝ):
    Tendsto (fun e:ℝ=>fermionCoeff k (invariant e)*(e*threshold e))
      (𝓝[>] 0) (𝓝 (-(k^2*(k^2+4))/4)):=by
  have H:=(coefficient_limits k).2.2.1.mul threshold_sqrt_pole
  change Tendsto (fun e:ℝ=>fermionCoeff k (invariant e)*(e*threshold e)) _ _ at H
  rw [show -(k^2*(k^2+4))/4=(-(k^2*(k^2+4)))*(1/4) by ring]
  exact H

theorem actual_on_shell(k:ℝ):
    Tendsto (selfEnergy k) (𝓝[>] 0) (𝓝 (k^2*(k^2+4)/4)):=by
  obtain ⟨A,B,C,D⟩:=coefficient_limits k
  have F:=C.mul threshold_cubic_softening
  have K:=((A.mul (equal_mass_regular_limit (by norm_num:1 < (4:ℝ)))).add
    (B.mul (equal_mass_regular_limit (by norm_num:1 < (2:ℝ))))).add F |>.add D
  rw [two_massive_boson_values.1,two_massive_boson_values.2] at K
  simp only [zero_mul,mul_zero,zero_add,add_zero] at K
  have V:(4*k^4+16*k^2)*(1/16)=k^2*(k^2+4)/4:=by ring
  rw [V] at K
  apply K.congr'
  exact Eventually.of_forall fun e=>by
    simp only [Pi.add_apply,Pi.mul_apply,selfEnergy,threshold]
    rw [show invariant e+4=e^2 by unfold invariant;ring]
    unfold invariant
    ring

/-- Coefficient of the one-loop shift, not an all-order
pole existence statement. In the source normalization the
inverse-propagator equation gives z+4=(2π/√λ)F at this order. -/
def shellShift(T k:ℝ):ℝ:=2*π/T*(k^2*(k^2+4)/4)

theorem shell_below_tree_threshold {T k:ℝ}(P:0< T)(K:k≠0):
    shellShift T k=π/(2*T)*k^2*(k^2+4) ∧ 0<shellShift T k:=by
  unfold shellShift
  constructor
  · ring
  · exact mul_pos (div_pos (mul_pos (by norm_num) pi_pos) P)
      (div_pos (mul_pos (sq_pos_of_ne_zero K) (by positivity)) (by norm_num))

#print axioms actual_fermion_branch
#print axioms actual_on_shell
#print axioms shell_below_tree_threshold
end AdS5CFT4.Perturbative.GKPBubble
