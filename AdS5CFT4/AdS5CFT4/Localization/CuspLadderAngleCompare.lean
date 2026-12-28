import AdS5CFT4.Localization.CuspLadderExactGround
/-! Exact finite-effective-coupling comparison for the genuine scalar
ladder Schrödinger form at every allowed Euclidean angle. Two literal
Pöschl–Teller reference wells bound the form, including their proved
full-line variational bottom; not merely the classical peak. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.LadderFinite
open AdS5CFT4.Perturbative.CuspLadder

lemma shape_explicit(φ x:ℝ):shape φ x=1/(8*(cosh x+cos φ)):=by
  unfold shape kernel
  simp

lemma shape_cos_order{φ ψ:ℝ}(P:-1 < cos φ)(Q:-1 < cos ψ)(C:cos ψ ≤ cos φ)(x:ℝ):
    shape φ x ≤ shape ψ x:=by
  rw [shape_explicit,shape_explicit]
  apply one_div_le_one_div_of_le
  · have H:=one_le_cosh x
    linarith
  · linarith

def scaleAngle(φ:ℝ):ℝ:=2/(1+cos φ)
lemma scale_pos{φ:ℝ}(P:-1 < cos φ):0  <  scaleAngle φ:=by
  unfold scaleAngle
  exact div_pos (by norm_num) (by linarith)

lemma shape_scaled_upper{φ:ℝ}(P:-1 < cos φ)(x:ℝ):
    shape φ x ≤ scaleAngle φ*shape 0 x:=by
  rw [shape_explicit,shape_explicit,scaleAngle,cos_zero]
  have U:0 < 1+cos φ:=by linarith
  have V:0 < cosh x+cos φ:=by linarith [one_le_cosh x]
  have W:0 < cosh x+1:=by linarith [one_le_cosh x]
  have H:(1+cos φ)*(cosh x+1) ≤ 2*(cosh x+cos φ):=by
    have E:=mul_nonneg (sub_nonneg.mpr (cos_le_one φ)) (sub_nonneg.mpr (one_le_cosh x))
    nlinarith only [E]
  have E:(2/(1+cos φ))*(1/(8*(cosh x+1)))=2/(8*(1+cos φ)*(cosh x+1)):=by field_simp [U.ne',W.ne']  <;> ring
  rw [E]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [H]

lemma potential_compare{φ ψ:ℝ}(P:-1 < cos φ)(Q:-1 < cos ψ)(c:ℝ)
    (C:∀x,shape φ x ≤ c*shape ψ x)(F:Trial):
    potential φ F ≤ c*potential ψ F:=by
  unfold potential
  rw [←mul_div_assoc,←integral_const_mul]
  apply div_le_div_of_nonneg_right _ F.norm_pos.le
  have E:Integrable (fun x=>c*(shape ψ x*F.f x^2)):=(actual_potential_L1 Q F).const_mul _
  apply integral_mono (actual_potential_L1 P F) E
  intro x
  exact (mul_le_mul_of_nonneg_right (C x) (sq_nonneg _)).trans_eq (by ring)

lemma ground_compare {κ κ' φ ψ:ℝ}(K:0  <  κ)(K':0  <  κ')
    (P:-1 < cos φ)(Q:-1 < cos ψ)(H:∀F:Trial,rayleigh κ φ F ≤ rayleigh κ' ψ F):
    groundEnergy κ φ ≤ groundEnergy κ' ψ:=by
  unfold groundEnergy
  have N : (Set.range (rayleigh κ' ψ)).Nonempty := ⟨rayleigh κ' ψ (zeroTrial κ K),zeroTrial κ K,rfl⟩
  apply le_csInf N
  rintro _ ⟨F,rfl⟩
  exact (ground_upper K.le P F).trans (H F)

theorem actual_angle_order{κ φ ψ:ℝ}(K:0  <  κ)(P:-1 < cos φ)(Q:-1 < cos ψ)(C:cos ψ ≤ cos φ):
    groundEnergy κ ψ ≤ groundEnergy κ φ:=by
  apply ground_compare K K Q P
  intro F
  have H:=potential_compare P Q 1 (fun x=>by rw [one_mul];exact shape_cos_order P Q C x) F
  rw [one_mul] at H
  unfold rayleigh
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left H K.le) _

theorem actual_finite_angle_bound{κ φ:ℝ}(K:0  <  κ)(P:-1 < cos φ):
    -(nu (κ*scaleAngle φ))^2/4 ≤ groundEnergy κ φ ∧ groundEnergy κ φ ≤  -(nu κ)^2/4:=by
  have Q:-1 < cos (0:ℝ):=by simp
  have C:0  <  scaleAngle φ:=scale_pos P
  have U:groundEnergy (κ*scaleAngle φ) 0 ≤ groundEnergy κ φ:=by
    apply ground_compare (mul_pos K C) K Q P
    intro F
    have H:=mul_le_mul_of_nonneg_left (potential_compare P Q _ (shape_scaled_upper P) F) K.le
    unfold rayleigh
    rw [← mul_assoc] at H
    linarith only [H]
  rw [actual_zero_energy _ (mul_pos K C)] at U
  have V:=actual_angle_order K Q P (by simpa using cos_le_one φ)
  rw [actual_zero_energy κ K] at V
  exact ⟨U,V⟩

theorem actual_finite_exponent_bound{κ φ:ℝ}(K:0  <  κ)(P:-1 < cos φ):
    nu κ ≤ 2*sqrt (-groundEnergy κ φ) ∧ 2*sqrt (-groundEnergy κ φ) ≤ nu (κ*scaleAngle φ):=by
  have H:=actual_finite_angle_bound K P
  have U:=sqrt_le_sqrt (neg_le_neg H.2)
  have V:=sqrt_le_sqrt (neg_le_neg H.1)
  have N1:0  <  nu κ:=nu_pos κ K
  have N2:0  <  nu (κ*scaleAngle φ):=nu_pos _ (mul_pos K (scale_pos P))
  have E (v:ℝ)(V:0  ≤  v):sqrt (v^2/4)=v/2:=by rw [show v^2/4=(v/2)^2 by ring,sqrt_sq (by positivity)]
  rw [neg_div,neg_neg,E _ N1.le] at U
  rw [neg_div,neg_neg,E _ N2.le] at V
  exact ⟨by linarith,by linarith⟩

#print axioms actual_finite_angle_bound
#print axioms actual_finite_exponent_bound
end AdS5CFT4.Localization.LadderFinite
