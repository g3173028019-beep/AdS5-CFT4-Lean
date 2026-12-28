import AdS5CFT4.Localization.MassCurvature

/-! # Uniform weak-coupling remainder for the fourth Barnes mass insertion
The elementary rational remainder has a positive numerator at every
eigenvalue, not just inside the radius of a local power series. -/
open Real Set Filter
noncomputable section
namespace AdS5CFT4.SUSY.SphereFourth
open AdS5CFT4.Localization.MassKernel AdS5CFT4.Localization.MassCurvature

def remainder (t:ℝ):=(35+56*t+39*t^2+10*t^3)/(1+t)^4

theorem remainder_band {t:ℝ}(p:0≤t):0≤remainder t ∧ remainder t≤35 := by
  unfold remainder
  refine ⟨by positivity, (div_le_iff₀ (by positivity:0<(1+t)^4)).mpr ?_⟩
  nlinarith only [p,sq_nonneg t,show 0≤t^3 by positivity,show 0≤t^4 by positivity]

theorem mode_jet (j:ℕ)(x:ℝ):
    b2 j x=12*(1/p j^3)-120*x^2*(1/p j^5)+(12*x^4*(1/p j^7))*remainder (x^2/(p j)^2) := by
  let n:=p j
  have P:0<n:=p_pos j
  have D:0<n^2+x^2:=by positivity
  have E:0<1+x^2/n^2:=by positivity
  change 12*n*(n^4-6*n^2*x^2+x^4)/(n^2+x^2)^4=12*(1/n^3)-120*x^2*(1/n^5)+
      (12*x^4*(1/n^7))*remainder (x^2/n^2)
  unfold remainder;field_simp [P.ne',D.ne',E.ne'];ring

theorem mode_band (j:ℕ)(x:ℝ):12*(1/p j^3)-120*x^2*(1/p j^5)≤b2 j x ∧
    b2 j x≤12*(1/p j^3)-120*x^2*(1/p j^5)+420*x^4*(1/p j^7) := by
  have P:=p_pos j
  have H:=remainder_band (show 0≤x^2/(p j)^2 by positivity)
  have C:0≤12*x^4*(1/(p j)^7):=by positivity
  rw [mode_jet];constructor
  · exact le_add_of_nonneg_right (mul_nonneg C H.1)
  · linarith only [mul_le_mul_of_nonneg_left H.2 C]

theorem fourth_band (x:ℝ):12*moment 3-120*x^2*moment 5≤K2 x ∧
    K2 x≤12*moment 3-120*x^2*moment 5+420*x^4*moment 7 := by
  have t:=((sum_moment (by decide:1<3)).hasSum.mul_left (12:ℝ)).sub
    ((sum_moment (by decide:1<5)).hasSum.mul_left (120*x^2))
  have v:=t.add ((sum_moment (by decide:1<7)).hasSum.mul_left (420*x^4))
  have B (j:ℕ):‖b2 j x‖≤36*(1/(p j)^3):=(bound2 j x).trans_eq (by ring)
  have h:Summable (fun j↦b2 j x):=(Summable.of_nonneg_of_le (fun j↦norm_nonneg _) B ((sum_moment (by decide:1<3)).mul_left 36)).of_norm
  exact ⟨hasSum_le (fun j↦(mode_band j x).1) t h.hasSum,hasSum_le (fun j↦(mode_band j x).2) h.hasSum v⟩

@[simp] theorem K2_zero:K2 0=12*moment 3:=by have h:=fourth_band 0;norm_num at h;exact le_antisymm h.2 h.1

#print axioms fourth_band
end AdS5CFT4.SUSY.SphereFourth
