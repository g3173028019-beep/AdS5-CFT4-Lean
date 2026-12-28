import AdS5CFT4.Localization.CuspLadderGlobalForm
/-! Exact genuine full-line zero-angle Rayleigh spectrum bottom, not
just a candidate wave solving the differential equation. The original
positive decaying Pöschl–Teller wave is an actual admissible L² trial
with its normalizable derivative; all other admissible trials obey
the full-line factorization inequality. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.LadderFinite
open AdS5CFT4.Perturbative.CuspLadder

lemma shape_scale(κ φ x:ℝ):kernel κ φ (x,0)=κ*shape φ x:=by
  unfold shape kernel
  ring

lemma form_density(κ:ℝ)(K:0 ≤ κ)(F:Trial)(x:ℝ):
    (F.v x+q (nu κ) x*F.f x)^2=
    F.v x^2-κ*shape 0 x*F.f x^2+(nu κ)^2/4*F.f x^2+boundaryD F (nu κ) x:=by
  have E:=potential_factor κ x K
  rw [shape_scale] at E
  unfold boundaryD
  linear_combination (F.f x)^2*E

theorem full_form(κ:ℝ)(K:0 < κ)(F:Trial):
    (∫x,(F.v x+q (nu κ) x*F.f x)^2)=(rayleigh κ 0 F+(nu κ)^2/4)*trialNorm F:=by
  have P:-1<cos (0:ℝ):=by simp
  have I:Integrable (fun x=>κ*shape 0 x*F.f x^2):=by
    simpa only [mul_assoc] using (actual_potential_L1 P F).const_mul κ
  have J:=F.norm_L1.const_mul ((nu κ)^2/4)
  have L:=boundary_int F (nu_pos κ K).le
  have E1:=integral_add ((F.kinetic_L1.sub I).add J) L
  have E2:=integral_add (F.kinetic_L1.sub I) J
  have E3:=integral_sub F.kinetic_L1 I
  simp only [Pi.add_apply,Pi.sub_apply] at E1 E2 E3
  simp_rw [form_density κ K.le F,E1,E2,E3,boundary_mass_zero F (nu_pos κ K).le,mul_assoc κ,integral_const_mul,add_zero]
  unfold rayleigh kinetic potential trialNorm
  field_simp [F.norm_pos.ne']
  <;>ring

lemma full_form_lower(κ:ℝ)(K:0 < κ)(F:Trial):
    -(nu κ)^2/4≤rayleigh κ 0 F:=by
  have H:0≤∫x,(F.v x+q (nu κ) x*F.f x)^2:=integral_nonneg (fun x=>sq_nonneg _)
  rw [full_form κ K F] at H
  have P:0 < trialNorm F:=F.norm_pos
  have E:=nonneg_of_mul_nonneg_left H P
  linarith

lemma ground_grad_integrable(v:ℝ)(V:0 < v):
    Integrable (fun x:ℝ=>(ground1 v x)^2):=by
  have Q:=ground_integrable v V
  have C:Continuous (ground1 v):=by unfold ground1;exact (q_cont v).neg.mul (ground_cont v)
  apply (Q.const_mul ((v/2)^2)).mono' (C.pow 2).aestronglyMeasurable
  exact ae_of_all _ (fun x=>by
    change |(ground1 v x)^2| ≤ (v/2)^2*(ground v x)^2
    rw [abs_of_nonneg (sq_nonneg _),ground1,mul_pow,neg_sq,←sq_abs (q v x)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (q_abs_bound V.le x) 2) (sq_nonneg _))

lemma ground_norm_pos(v:ℝ)(V:0 < v):0<∫x,(ground v x)^2:=by
  apply (integral_pos_iff_support_of_nonneg (fun x=>sq_nonneg (ground v x)) (ground_integrable v V)).mpr
  have E:Function.support (fun x:ℝ=>(ground v x)^2)=univ:=by
    ext x
    simp [Function.support,(ground_positive v x).ne']
  rw [E]
  rw [Real.volume_univ]
  exact by simp

def zeroTrial(κ:ℝ)(K:0 < κ):Trial where
  f:=ground (nu κ)
  v:=ground1 (nu κ)
  jet:=ground_deriv (nu κ)
  norm_L1:=ground_integrable _ (nu_pos κ K)
  kinetic_L1:=ground_grad_integrable _ (nu_pos κ K)
  norm_pos:=ground_norm_pos _ (nu_pos κ K)

theorem actual_zero_trial(κ:ℝ)(K:0 < κ):rayleigh κ 0 (zeroTrial κ K)= -(nu κ)^2/4:=by
  have E:=full_form κ K (zeroTrial κ K)
  have Z:(∫x,((zeroTrial κ K).v x+q (nu κ) x*(zeroTrial κ K).f x)^2)=0:=by
    have T (x:ℝ):((zeroTrial κ K).v x+q (nu κ) x*(zeroTrial κ K).f x)^2=0:=by
      change (-(q (nu κ) x)*ground (nu κ) x+q (nu κ) x*ground (nu κ) x)^2=0
      ring
    simp_rw [T,integral_zero]
  rw [Z] at E
  have H:trialNorm (zeroTrial κ K)≠0:=(zeroTrial κ K).norm_pos.ne'
  have L:=(mul_eq_zero.mp E.symm).resolve_right H
  linarith

theorem actual_zero_energy(κ:ℝ)(K:0 < κ):
    groundEnergy κ 0= -(nu κ)^2/4:=by
  have P:-1<cos (0:ℝ):=by simp
  apply le_antisymm
  · exact (ground_upper K.le P (zeroTrial κ K)).trans_eq (actual_zero_trial κ K)
  · unfold groundEnergy
    have N : (Set.range (rayleigh κ 0)).Nonempty := ⟨rayleigh κ 0 (zeroTrial κ K),⟨zeroTrial κ K,rfl⟩⟩
    apply le_csInf N
    rintro _ ⟨F,rfl⟩
    exact full_form_lower κ K F

#print axioms full_form
#print axioms actual_zero_energy
end AdS5CFT4.Localization.LadderFinite
