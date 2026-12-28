import AdS5CFT4.Perturbative.BassoFoldedCharges
import AdS5CFT4.Perturbative.GKPLongSpin
/-! Actual long folded string with nonzero S5 rotation, not a
formal extrapolation from J=0 or the short string. Reuse the
already measured global conformal chart and Noether charges.
Express both physical frequencies as ratios to the genuine
radial periodicity κ₀. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.WithJ
open Real MeasureTheory Filter Set
open scoped Topology

theorem B_normalization(q:ℝ):q^3*B q=2/π*I2 q:=by
  unfold B mean I2
  let f:=fun θ:ℝ=>sin θ^2/(c q θ)
  have H:Continuous f:=(Real.continuous_sin.pow 2).div (cont_c q) (fun x=>(c_pos _ _).ne')
  have V:=fourfold f H (fun x=>by simp [f,c_shift,sin_add_pi]) (fun x=>by simp [f,c_reflect,sin_pi_sub])
  change q^3*((2*π)⁻¹*∫θ in (0:ℝ)..2*π,f θ)=2/π*quarter (fun θ=>q*(r q θ)^2/c q θ)
  rw [V]
  have E:(fun θ:ℝ=>q*(r q θ)^2/c q θ)=(fun θ=>q^3*f θ):=by
    funext θ;unfold f r;ring
  rw [E]
  unfold quarter
  rw [intervalIntegral.integral_const_mul]
  ring

def kRatio(ν q:ℝ):ℝ:=K ν q/kappa q
def wRatio(ν q:ℝ):ℝ:=W ν q/kappa q

theorem kRatio_pos(ν:ℝ){q:ℝ}(Q:0<q):0<kRatio ν q:=by
  unfold kRatio
  apply div_pos _ (kappa_pos Q)
  unfold K
  exact sqrt_pos.mpr (by positivity [Apos Q])

theorem wRatio_pos(ν:ℝ){q:ℝ}(Q:0<q):0<wRatio ν q:=by
  unfold wRatio W
  exact div_pos (sqrt_pos.mpr (by positivity [Apos Q])) (kappa_pos Q)

theorem kRatio_sq(ν:ℝ){q:ℝ}(Q:0<q):kRatio ν q^2=1+(ν/kappa q)^2:=by
  unfold kRatio
  rw [div_pow,boost_t]
  field_simp [(kappa_pos Q).ne'] <;> ring

theorem wRatio_sq(ν:ℝ){q:ℝ}(Q:0<q):wRatio ν q^2=1+(ν/kappa q)^2+1/q^2:=by
  unfold wRatio
  rw [div_pow,boost_w ν Q,omega_sq]
  field_simp [(kappa_pos Q).ne',Q.ne']
  ring

theorem kRatio_eq(ν:ℝ){q:ℝ}(Q:0<q):kRatio ν q=√(1+(ν/kappa q)^2):=by
  rw [←kRatio_sq ν Q,sqrt_sq (kRatio_pos ν Q).le]

theorem wRatio_eq(ν:ℝ){q:ℝ}(Q:0<q):wRatio ν q=√(1+(ν/kappa q)^2+1/q^2):=by
  rw [←wRatio_sq ν Q,sqrt_sq (wRatio_pos ν Q).le]

theorem measured_long_charges(T ν:ℝ){q:ℝ}(Q:0<q)(t:ℝ):
    energyN T ν q t=(2*T/π)*kRatio ν q*(I0 q+I2 q) ∧
    spinN T ν q t=(2*T/π)*wRatio ν q*I2 q ∧ chargeN T ν q t=T*ν:=by
  obtain ⟨E,S,J⟩:=measured_three T ν Q t
  have C: kappa q*(q^2*B q/A q)=2/π*I2 q:=by
    rw [A_normalization]
    calc
      _=q^3*B q:=by field_simp [(Apos Q).ne'] <;> ring
      _=_:=B_normalization q
  have D:kappa q=2/π*I0 q:=rfl
  have A:K ν q=kRatio ν q*kappa q:=by unfold kRatio;field_simp [(kappa_pos Q).ne']
  have B':W ν q=wRatio ν q*kappa q:=by unfold wRatio;field_simp [(kappa_pos Q).ne']
  refine ⟨?_,?_,J⟩
  · rw [E,A]
    calc
      _=T*kRatio ν q*(kappa q+kappa q*(q^2*B q/WithJ.A q)):=by ring
      _=_:=by rw [C,D];ring
  · rw [S,B']
    calc
      _=T*wRatio ν q*(kappa q*(q^2*B q/WithJ.A q)):=by ring
      _=_:=by rw [C];ring

#print axioms measured_long_charges
end AdS5CFT4.Perturbative.GKP.WithJ
