import AdS5CFT4.Moduli.CoulombComptonVertices
/-! Selected real massive scalar lab scattering at rest. The photon
recoil energy, final massive mass shell, transverse polarization
basis and actual tree amplitude are all checked. This is not a
postulated soft theorem or a massive-vector Compton result. -/
noncomputable section
namespace AdS5CFT4.Moduli.ScalarPhoton
open Real Finset
open scoped BigOperators

def atRest(M:ℝ):V4:=![M,0,0,0]
def incomingPhoton(ω:ℝ):V4:=![ω,0,0,ω]
def outgoingPhoton(ω θ:ℝ):V4:=![ω,ω*sin θ,0,ω*cos θ]
def recoil(M ω θ:ℝ):ℝ:=M*ω/(M+ω*(1-cos θ))
def finalW(M ω θ:ℝ):V4:=atRest M+incomingPhoton ω-outgoingPhoton (recoil M ω θ) θ

theorem recoil_positive {M ω:ℝ}(Mp:0<M)(wp:0<ω)(θ:ℝ):
    0<recoil M ω θ:=by
  unfold recoil
  exact div_pos (mul_pos Mp wp) (add_pos_of_pos_of_nonneg Mp (mul_nonneg wp.le (sub_nonneg.mpr (cos_le_one θ))))

theorem physical_recoil {M ω:ℝ}(Mp:0<M)(wp:0<ω)(θ:ℝ):
    M*(ω-recoil M ω θ)=ω*recoil M ω θ*(1-cos θ):=by
  have h:0<M+ω*(1-cos θ):=add_pos_of_pos_of_nonneg Mp (mul_nonneg wp.le (sub_nonneg.mpr (cos_le_one θ)))
  unfold recoil
  field_simp [h.ne'] <;>ring

theorem dot_rest(M:ℝ):mdot (atRest M) (atRest M)= -M^2:=by simp [mdot,eta,atRest,Fin.sum_univ_four];ring
theorem dot_in_null(ω:ℝ):mdot (incomingPhoton ω) (incomingPhoton ω)=0:=by
  simp [mdot,eta,incomingPhoton,Fin.sum_univ_four]
theorem dot_out_null(ω θ:ℝ):mdot (outgoingPhoton ω θ) (outgoingPhoton ω θ)=0:=by
  simp [mdot,eta,outgoingPhoton,Fin.sum_univ_four]
  linear_combination ω^2*sin_sq_add_cos_sq θ
theorem dot_rest_in(M ω:ℝ):mdot (atRest M) (incomingPhoton ω)= -M*ω:=by
  simp [mdot,eta,atRest,incomingPhoton,Fin.sum_univ_four]
theorem dot_rest_out(M ω θ:ℝ):mdot (atRest M) (outgoingPhoton ω θ)= -M*ω:=by
  simp [mdot,eta,atRest,outgoingPhoton,Fin.sum_univ_four]
theorem dot_photons(ω ω' θ:ℝ):mdot (incomingPhoton ω) (outgoingPhoton ω' θ)= -ω*ω'*(1-cos θ):=by
  simp [mdot,eta,incomingPhoton,outgoingPhoton,Fin.sum_univ_four];ring

theorem actual_lab_kinematics {M ω:ℝ}(Mp:0<M)(wp:0<ω)(θ:ℝ):
    PhysicalCompton M (atRest M) (finalW M ω θ) (incomingPhoton ω)
      (outgoingPhoton (recoil M ω θ) θ):=by
  have rp:=recoil_positive Mp wp θ
  have conserved:atRest M+incomingPhoton ω=
      finalW M ω θ+outgoingPhoton (recoil M ω θ) θ:=by unfold finalW;abel
  refine ⟨dot_rest M,?_,dot_in_null ω,dot_out_null _ θ,conserved,?_,?_⟩
  · unfold finalW
    simp only [dot_sub_left,dot_sub_right,dot_add_left,dot_add_right,dot_rest,dot_in_null,
      dot_out_null,dot_rest_in,dot_rest_out,dot_photons,
      dot_symm (incomingPhoton ω) (atRest M),dot_symm (outgoingPhoton (recoil M ω θ) θ) (atRest M),
      dot_symm (outgoingPhoton (recoil M ω θ) θ) (incomingPhoton ω)]
    linear_combination -2*(physical_recoil Mp wp θ)
  · have h:sDen M (atRest M) (incomingPhoton ω)= -2*M*ω:=by
      unfold sDen
      simp only [dot_add_left,dot_add_right,dot_rest,dot_in_null,dot_rest_in,
        dot_symm (incomingPhoton ω) (atRest M)];ring
    rw [h];positivity
  · have h:uDen M (atRest M) (outgoingPhoton (recoil M ω θ) θ)=2*M*recoil M ω θ:=by
      unfold uDen
      simp only [dot_sub_left,dot_sub_right,dot_rest,dot_out_null,dot_rest_out,
        dot_symm (outgoingPhoton (recoil M ω θ) θ) (atRest M)];ring
    rw [h];positivity

def inX:V4:=![0,1,0,0]
def inY:V4:=![0,0,1,0]
def outTheta(θ:ℝ):V4:=![0,cos θ,0,-sin θ]
def outY:V4:=![0,0,1,0]

theorem transverse_in(ω:ℝ):
    mdot (incomingPhoton ω) inX=0 ∧ mdot (incomingPhoton ω) inY=0:=by
  simp [mdot,eta,incomingPhoton,inX,inY,Fin.sum_univ_four]

theorem transverse_out(ω θ:ℝ):
    mdot (outgoingPhoton ω θ) (outTheta θ)=0 ∧ mdot (outgoingPhoton ω θ) outY=0:=by
  simp [mdot,eta,outgoingPhoton,outTheta,outY,Fin.sum_univ_four]
  ring

theorem lab_contact_only {M ω θ:ℝ}(e:ℝ)(ε ε':V4)
    (p0:ε 0=0)(p0':ε' 0=0)(t:mdot (incomingPhoton ω) ε=0)
    (t':mdot (outgoingPhoton (recoil M ω θ) θ) ε'=0):
    comptonAmplitude e M (atRest M) (finalW M ω θ) (incomingPhoton ω)
      (outgoingPhoton (recoil M ω θ) θ) ε ε'=2*e^2*mdot ε ε':=by
  have P:mdot (atRest M) ε=0:=by simp [mdot,eta,atRest,Fin.sum_univ_four,p0]
  have Q:mdot (atRest M) ε'=0:=by simp [mdot,eta,atRest,Fin.sum_univ_four,p0']
  unfold comptonAmplitude
  rw [show mdot (atRest M+atRest M+incomingPhoton ω) ε=0 by simp [dot_add_left,P,t],
    show mdot (atRest M+atRest M-outgoingPhoton (recoil M ω θ) θ) ε'=0 by simp [dot_sub_left,dot_add_left,Q,t']]
  ring

def labAmp(e M ω θ:ℝ)(ε ε':V4):ℝ:=
    comptonAmplitude e M (atRest M) (finalW M ω θ) (incomingPhoton ω)
      (outgoingPhoton (recoil M ω θ) θ) ε ε'

theorem actual_polar_amplitudes(e M ω θ:ℝ):
    labAmp e M ω θ inX (outTheta θ)=2*e^2*cos θ ∧
    labAmp e M ω θ inX outY=0 ∧ labAmp e M ω θ inY (outTheta θ)=0 ∧
    labAmp e M ω θ inY outY=2*e^2:=by
  have I:=transverse_in ω
  have O:=transverse_out (recoil M ω θ) θ
  simp only [labAmp,lab_contact_only e inX (outTheta θ) rfl rfl I.1 O.1,
    lab_contact_only e inX outY rfl rfl I.1 O.2,
    lab_contact_only e inY (outTheta θ) rfl rfl I.2 O.1,
    lab_contact_only e inY outY rfl rfl I.2 O.2]
  simp [mdot,eta,inX,inY,outTheta,outY,Fin.sum_univ_four]

def polarAverage(e M ω θ:ℝ):ℝ:=
  ((labAmp e M ω θ inX (outTheta θ))^2+(labAmp e M ω θ inX outY)^2+
    (labAmp e M ω θ inY (outTheta θ))^2+(labAmp e M ω θ inY outY)^2)/2

theorem actual_average(e M ω θ:ℝ):
    polarAverage e M ω θ=2*e^4*(1+(cos θ)^2):=by
  have V:=actual_polar_amplitudes e M ω θ
  unfold polarAverage
  rw [V.1,V.2.1,V.2.2.1,V.2.2.2]
  ring
#print axioms actual_lab_kinematics
#print axioms lab_contact_only
#print axioms actual_average
end AdS5CFT4.Moduli.ScalarPhoton
