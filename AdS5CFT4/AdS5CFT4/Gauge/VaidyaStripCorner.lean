import AdS5CFT4.Gauge.VaidyaStripVariation
/-! Physical null-shell strip refraction at a shared transverse
and radial position. Both segments spacelike and the v parameter
is oriented continuously. Canonical momentum matching, when derived
from the split action in the next module, is equivalent to true
slope refraction; time momentum acquires exactly the mass jump. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya.Strip
open Real AdS5CFT4.Gauge.Vaidya
theorem pref_pos {L m r u w:ℝ} (hl:0<L) (hr:0<r) (Q:0<q L m r u w):
    0<pref L m r u w:=by unfold pref A;positivity [sqrt_pos.mpr Q]
def refractedR (L m₀ m₁ r w:ℝ):ℝ:=w-(m₁-m₀)/(2*L^2*r^2)
theorem lapse_jump {L r:ℝ} (hl:0<L) (hr:0<r) (m₀ m₁:ℝ):
    f L m₁ r-f L m₀ r=-(m₁-m₀)/(L^2*r^2):=by
  unfold f
  field_simp [hl.ne',hr.ne'] <;>ring
theorem q_refract {L r:ℝ} (hl:0<L) (hr:0<r) (m₀ m₁ u w:ℝ):
    q L m₁ r u (refractedR L m₀ m₁ r w)=q L m₀ r u w:=by
  unfold q refractedR
  have E:=lapse_jump hl hr m₀ m₁
  rw [show (m₁-m₀)/(2*L^2*r^2)=(m₁-m₀)/(L^2*r^2)/2 by ring]
  linear_combination -E
theorem corner_refraction_iff {L r m₀ m₁ u₀ w₀ u₁ w₁:ℝ} (hl:0<L) (hr:0<r)
    (Q₀:0<q L m₀ r u₀ w₀) (Q₁:0<q L m₁ r u₁ w₁):
    (pX L m₁ r u₁ w₁=pX L m₀ r u₀ w₀ ∧
     pR L m₁ r u₁ w₁=pR L m₀ r u₀ w₀) ↔
    u₁=u₀ ∧ w₁=refractedR L m₀ m₁ r w₀:=by
  constructor
  · rintro ⟨X,R⟩
    unfold pR at R
    have P:=pref_pos hl hr Q₀
    have A0:0<A L r:=by unfold A;positivity
    have U:u₁=u₀:=by
      unfold pX at X
      rw [R] at X
      exact mul_left_cancel₀ (mul_ne_zero P.ne' A0.ne') X
    have Z:sqrt (q L m₁ r u₁ w₁)=sqrt (q L m₀ r u₀ w₀):=by
      unfold pref at R
      have a:=sqrt_pos.mpr Q₁
      have b:=sqrt_pos.mpr Q₀
      have E:= (div_eq_div_iff a.ne' b.ne').mp R
      exact (mul_left_cancel₀ A0.ne' E).symm
    have V:q L m₁ r u₁ w₁=q L m₀ r u₀ w₀:=by
      have K:=congrArg (fun t:ℝ=>t^2) Z
      simpa only [sq_sqrt Q₁.le,sq_sqrt Q₀.le] using K
    refine ⟨U,?_⟩
    rw [U] at V
    unfold q at V
    unfold refractedR
    rw [show (m₁-m₀)/(2*L^2*r^2)=(m₁-m₀)/(L^2*r^2)/2 by ring]
    have E:=lapse_jump hl hr m₀ m₁
    linear_combination (1/2:ℝ)*V+(1/2:ℝ)*E
  · rintro ⟨rfl,rfl⟩
    unfold pX pR pref
    rw [q_refract hl hr]
    exact ⟨rfl,rfl⟩
theorem shell_time_momentum_jump {L r m₀ m₁ u₀ w₀ u₁ w₁:ℝ} (hl:0<L) (hr:0<r)
    (Q₀:0<q L m₀ r u₀ w₀) (Q₁:0<q L m₁ r u₁ w₁)
    (X:pX L m₁ r u₁ w₁=pX L m₀ r u₀ w₀) (R:pR L m₁ r u₁ w₁=pR L m₀ r u₀ w₀):
    pV L m₁ r u₁ w₁-pV L m₀ r u₀ w₀=forceM L m₀ r u₀ w₀*(m₁-m₀):=by
  obtain ⟨U,W⟩:=(corner_refraction_iff hl hr Q₀ Q₁).mp ⟨X,R⟩
  unfold pV pR at *
  rw [R,W]
  have J:(-f L m₁ r+refractedR L m₀ m₁ r w₀)-(-f L m₀ r+w₀)=(m₁-m₀)/(2*L^2*r^2):=by
    unfold refractedR
    rw [show (m₁-m₀)/(2*L^2*r^2)=(m₁-m₀)/(L^2*r^2)/2 by ring]
    have E:=lapse_jump hl hr m₀ m₁
    linear_combination -E
  calc _=pref L m₀ r u₀ w₀*((-f L m₁ r+refractedR L m₀ m₁ r w₀)-(-f L m₀ r+w₀)):=by ring
       _=_:=by
         rw [J];unfold forceM pref A
         field_simp [hl.ne',hr.ne',(sqrt_pos.mpr Q₀).ne'] <;>ring
theorem nonnegative_shell_shift {L r m₀ m₁ u w:ℝ} (hl:0<L) (hr:0<r)
    (Q:0<q L m₀ r u w) (M:m₀<m₁):
    refractedR L m₀ m₁ r w<w ∧
    0<pV L m₁ r u (refractedR L m₀ m₁ r w)-pV L m₀ r u w:=by
  have Q1:0<q L m₁ r u (refractedR L m₀ m₁ r w):=by rw [q_refract hl hr];exact Q
  have Z:=(corner_refraction_iff hl hr Q Q1).mpr ⟨rfl,rfl⟩
  rw [shell_time_momentum_jump hl hr Q Q1 Z.1 Z.2]
  constructor
  · unfold refractedR
    exact sub_lt_self _ (by positivity [sub_pos.mpr M])
  · exact mul_pos (positive_mass_force hl Q) (sub_pos.mpr M)
#print axioms corner_refraction_iff
#print axioms shell_time_momentum_jump
end AdS5CFT4.Gauge.Vaidya.Strip
