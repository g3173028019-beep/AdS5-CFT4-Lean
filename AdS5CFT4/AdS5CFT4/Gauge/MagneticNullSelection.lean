import AdS5CFT4.Gauge.MagneticNullRegularity

/-! Physical readout of the exact null-polarization obstruction. The
dual normalized null-frame vector is
e_+=(∂u-h∂v/2)/sqrt(P), so the measured Ricci focusing component is
(R_uu−h R_uv+h² R_vv/4)/P. It is not a scalar polynomial invariant.
With the actual original three-field Einstein–Maxwell equations,
bounded focusing at the magnetic IR end forces equal electric
Cartans. No full classification beyond this homogeneous null family. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticNull
open Real Filter
open scoped Topology

def nullRicci (Q:Fields) (t:ℝ):ℝ:=
  (Ricci Q t u u-Q.h t*Ricci Q t u v+(Q.h t)^2/4*Ricci Q t v v)/Q.p t

theorem actual_null_contraction (Q:Fields) (t:ℝ):
    nullRicci Q t= -nullD (Q.A t) (Q.V t) (Q.d t) (Q.dd t)/2:=by
  unfold nullRicci u v
  simp_rw [actual_Ricci,actual_slice]
  norm_num [ricSlice]
  field_simp [(Q.hp t).ne']
  ring

/-- The actual original Einstein stress determines the normalized
null Ricci component from all three electric fields independently. -/
theorem true_null_focusing (Q:Fields) (L Bc:ℝ) (E:Three) (t:ℝ)
    (e:Einstein3 Q L Bc E t):
    nullRicci Q t=normE E/(2*Q.p t):=by
  rw [actual_null_contraction]
  have n:Q.p t*nullD (Q.A t) (Q.V t) (Q.d t) (Q.dd t)+normE E=0:=
    ((original_three_Einstein Q L Bc E t).mp e).2
  field_simp [(Q.hp t).ne']
  linarith

theorem actual_equal_charge_selection (Q:Fields) {L Bc W A:ℝ}
    (hBc:0<Bc) (hW:0<W) (hA:0<A)
    (p0:∀t,Q.p t=P0 A t) (w0:∀t,Q.w t=W)
    (E:Fin 3→ℝ→ℝ) (dE:∀t i,DifferentiableAt ℝ (E i) t)
    (eom:∀t,Einstein3 Q L Bc (fun i=>E i t) t ∧ Maxwell3 Q Bc E t)
    (bounded:∃C:ℝ,∀ᶠt in atBot,nullRicci Q t≤C)
    (t:ℝ) (i:Fin 3):
    E i t=average E 0*exp (2*(Bc/W)*t):=by
  have pEq:polarEq (Bc/W) E:=(true_polar_equiv Q Bc W w0 hW E dE).mp
    (fun t=>(eom t).2)
  obtain ⟨C,H⟩:=bounded
  have F(t:ℝ):frameNorm A E t=2*nullRicci Q t:=by
    rw [true_null_focusing Q L Bc (fun i=>E i t) t (eom t).1,p0]
    unfold frameNorm
    ring
  have Q0:(fun i=>plane E i 0)=0:=
    bounded_IR_forces_singlet (div_pos hBc hW) hA pEq
      ⟨2*C,H.mono fun t ht=>by rw [F];linarith⟩
  rw [complete_polarization pEq t i,congrFun Q0 i]
  simp

#print axioms actual_null_contraction
#print axioms true_null_focusing
#print axioms actual_equal_charge_selection
end AdS5CFT4.Gauge.MagneticNull
