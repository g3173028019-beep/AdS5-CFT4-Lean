import AdS5CFT4.Gauge.ThermalGravitinoTransverse
/-! The actual transverse vector-spinor polarization Ψ₂=ξ,
Ψ₃=−γ₃γ₂ξ. Its gamma trace, true commutation with the radial,
time and longitudinal Clifford matrices, and the projector are
checked instead of treating the two transverse spinor components
as two independent supercurrents. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalGravitino
open Matrix Complex Finset AdS5CFT4.SUSY.SchurKK
open RNDirac (Ix gamma)
open scoped BigOperators

def P:Mat:=-(gamma 3*gamma 2)
def polar(v:V):VectorSpin:=fun a=>if a=2 then v else if a=3 then P*ᵥv else 0
lemma P_trace_cancel(v:V):gamma 2*ᵥv+gamma 3*ᵥ(P*ᵥv)=0:=by
  have H:gamma 3*P= -gamma 2:=by
    unfold P
    rw [mul_neg,←mul_assoc,RNDirac.gamma_square]
    norm_num [RNDirac.eta]
  rw [Matrix.mulVec_mulVec,H,Matrix.neg_mulVec,add_neg_cancel]
theorem polar_selected(v:V):selected (polar v):=by
  unfold selected
  refine ⟨by simp [polar],by simp [polar],by simp [polar],?_⟩
  simpa [trace,polar,Fin.sum_univ_five] using P_trace_cancel v

lemma P_comm {a:Ix}(h2:a≠2)(h3:a≠3):gamma a*P=P*gamma a:=by
  unfold P
  rw [mul_neg,neg_mul,←mul_assoc,RNDirac.gamma_anti h3,neg_mul,mul_assoc,
    RNDirac.gamma_anti h2,mul_neg,neg_neg,mul_assoc]
lemma P_radial:gamma 0*P=P*gamma 0:=P_comm (by decide) (by decide)
lemma P_time:gamma 4*P=P*gamma 4:=P_comm (by decide) (by decide)
lemma P_longitudinal:gamma 1*P=P*gamma 1:=P_comm (by decide) (by decide)
theorem rawRadial_polar_comm {L f r:ℝ}(hl:0<L)(hf:0<f)(hr:0<r)(D m:ℝ)(v d:V):
    ThermalDilatino.rawRadial L f r D m (P*ᵥv) (P*ᵥd)=
      P*ᵥThermalDilatino.rawRadial L f r D m v d:=by
  rw [ThermalDilatino.actual_radial_operator hl hf hr,ThermalDilatino.actual_radial_operator hl hf hr]
  have H(x:V):gamma 0*ᵥ(P*ᵥx)=P*ᵥ(gamma 0*ᵥx):=by
    rw [Matrix.mulVec_mulVec,P_radial,←Matrix.mulVec_mulVec]
  simp only [H,Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_smul]
theorem polar_radial {L f r:ℝ}(hl:0<L)(hf:0<f)(hr:0<r)(D m:ℝ)(v d:V)(a:Ix):
    ThermalDilatino.rawRadial L f r D m (polar v a) (polar d a)=
      polar (ThermalDilatino.rawRadial L f r D m v d) a:=by
  unfold polar
  split_ifs
  · rfl
  · exact rawRadial_polar_comm hl hf hr D m v d
  · simp [ThermalDilatino.rawRadial]
#print axioms polar_selected
#print axioms P_comm
#print axioms polar_radial
end AdS5CFT4.Gauge.ThermalGravitino
