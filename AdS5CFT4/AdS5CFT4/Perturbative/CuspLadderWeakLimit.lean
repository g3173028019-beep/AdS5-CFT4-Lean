import AdS5CFT4.Perturbative.CuspLadderWeakLower
import AdS5CFT4.Perturbative.CuspLadderWeakTrial

/-! The true weak attractive-potential limit, with a scaled smooth
trial and a matching lower bound on every admissible function.
At fixed 0<φ<π the exponent Ω=2√(−E) has exact weak slope
∫pφ = φ/(4 sinφ), independently matching the original ray integral.
The physical identification remains the scalar-ladder double-scaling
spectral/Volterra input, not the complete generalized cusp. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem softScaled_at_zero(y:ℝ):
    Tendsto (fun a:ℝ=>softScaled a y) (𝓝[>] 0) (𝓝 (exp (-2*|y|))) :=by
  have C:Continuous (fun a:ℝ=>softScaled a y):=by unfold softScaled;fun_prop
  have T:=C.continuousAt (x:=0) |>.tendsto
  simpa [softScaled,sqrt_sq_eq_abs] using T.mono_left nhdsWithin_le_nhds

theorem softGrad_at_zero{y:ℝ}(Y:y≠0):
    Tendsto (fun a:ℝ=>softGradScaled a y) (𝓝[>] 0) (𝓝 (exp (-2*|y|))) :=by
  have E:0^2+y^2≠0:=by simp [Y]
  have C:Tendsto (fun a:ℝ=>y^2/(a^2+y^2)) (𝓝[>] 0) (𝓝 1):=by
    have J:ContinuousAt (fun a:ℝ=>a^2+y^2) 0:=(continuousAt_id.pow 2).add continuousAt_const
    have H:ContinuousAt (fun a:ℝ=>y^2/(a^2+y^2)) 0:=
      continuousAt_const.div J E
    simpa [Y] using H.tendsto.mono_left nhdsWithin_le_nhds
  simpa [softGradScaled] using C.mul (softScaled_at_zero y)

theorem softMass_limit:
    Tendsto softMass (𝓝[>] 0) (𝓝 1):=by
  have I:Integrable (fun y:ℝ=>exp (-2*|y|)):=(exp_abs_L1_mass (a:=2) (by norm_num)).1
  have H:=tendsto_integral_filter_of_dominated_convergence
    (F:=fun a:ℝ=>softScaled a) (f:=fun y:ℝ=>exp (-2*|y|)) (fun y=>exp (-2*|y|))
    (Eventually.of_forall (fun a=>(softMass_L1 a).aestronglyMeasurable))
    (Eventually.of_forall (fun a=>ae_of_all _ (fun y=>by rw [Real.norm_of_nonneg (softScaled_bounds a y).1];exact (softScaled_bounds a y).2)))
    I (ae_of_all _ softScaled_at_zero)
  rw [(exp_abs_L1_mass (a:=2) (by norm_num)).2] at H
  norm_num at H
  exact H

theorem softGrad_limit:
    Tendsto softGradMass (𝓝[>] 0) (𝓝 1):=by
  have I:Integrable (fun y:ℝ=>exp (-2*|y|)):=(exp_abs_L1_mass (a:=2) (by norm_num)).1
  have H:=tendsto_integral_filter_of_dominated_convergence
    (F:=fun a:ℝ=>softGradScaled a) (f:=fun y:ℝ=>exp (-2*|y|)) (fun y=>exp (-2*|y|))
    (Eventually.of_forall (fun a=>(softGrad_L1 a).aestronglyMeasurable))
    (Eventually.of_forall (fun a=>ae_of_all _ (fun y=>by rw [Real.norm_of_nonneg (softGrad_bounds a y).1];exact (softGrad_bounds a y).2)))
    I (by
      have N:∀ᵐ y:ℝ∂volume,y≠0:=by rw [ae_iff];simp
      filter_upwards [N] with y Y
      exact softGrad_at_zero Y)
  rw [(exp_abs_L1_mass (a:=2) (by norm_num)).2] at H
  norm_num at H
  exact H

theorem softPot_limit{φ:ℝ}(P:0<φ)(Q:φ<π):
    Tendsto (softPotMass φ) (𝓝[>] 0) (𝓝 (shapeMass φ)):=by
  have C:=EuclideanCusp.cos_lower φ P Q
  have I:Integrable (shape φ):=(shape_L1_mass P Q).1
  apply tendsto_integral_filter_of_dominated_convergence (fun x=>shape φ x)
  · exact Eventually.of_forall (fun a=>((shape_cont C).mul (by unfold softExp;fun_prop)).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with a A
    apply ae_of_all;intro x
    have E:0<a:=A
    have B:0≤ softExp a x ∧ softExp a x≤1:=by
      unfold softExp
      exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sqrt_nonneg _))⟩
    rw [Real.norm_of_nonneg (mul_nonneg (shape_bound C x).1 (sq_nonneg _))]
    exact mul_le_of_le_one_right (shape_bound C x).1 (by nlinarith [B.1,B.2])
  · exact I
  · apply ae_of_all
    intro x
    have F:Continuous (fun a:ℝ=>shape φ x*(softExp a x)^2):=by unfold softExp;fun_prop
    simpa [softExp] using (F.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds

theorem softWeakScale{φ:ℝ}(P:0<φ)(Q:φ<π):
    Tendsto (fun κ:ℝ=>κ*shapeMass φ/2) (𝓝[>] 0) (𝓝[>] 0):=by
  have J:Continuous (fun κ:ℝ=>κ*shapeMass φ/2):=by fun_prop
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using (J.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with κ K
  change 0<κ*shapeMass φ/2
  exact div_pos (mul_pos K (shapeMass_pos P Q)) (by norm_num : 0<(2:ℝ))

theorem actual_weak_ground{φ:ℝ}(P:0<φ)(Q:φ<π):
    Tendsto (fun κ:ℝ=>groundEnergy κ φ/κ^2) (𝓝[>] 0) (𝓝 (-(shapeMass φ)^2/4)):=by
  let M:=shapeMass φ
  let a:=fun κ:ℝ=>κ*M/2
  let V:=fun κ:ℝ=>M^2/4*softGradMass (a κ)/softMass (a κ)-M/2*softPotMass φ (a κ)/softMass (a κ)
  have S:=softWeakScale P Q
  have N:=softMass_limit.comp S
  have G:=softGrad_limit.comp S
  have E:=(softPot_limit P Q).comp S
  have L:Tendsto V (𝓝[>] 0) (𝓝 (-(M^2)/4)):=by
    have T:=((G.const_mul (M^2/4)).div N one_ne_zero).sub ((E.const_mul (M/2)).div N one_ne_zero)
    convert T using 1
    · simp [V,a,M,Function.comp_def]
    · congr 1;unfold M;ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds L
  · filter_upwards [self_mem_nhdsWithin] with κ K
    have K0:0<κ:=K
    exact (le_div_iff₀ (sq_pos_of_pos K0)).mpr
      ((by unfold M;ring : (-(M^2)/4)*κ^2=-(κ*shapeMass φ)^2/4).le.trans (ground_weak_lower K0.le P Q (softTrial (a:=1) (by norm_num))))
  · filter_upwards [self_mem_nhdsWithin] with κ K
    have K0:0<κ:=K
    have A:0<a κ:=div_pos (mul_pos K0 (shapeMass_pos P Q)) (by norm_num)
    have Z:=ground_upper K0.le (EuclideanCusp.cos_lower φ P Q) (softTrial A)
    rw [softTrial_rayleigh A] at Z
    exact ((div_le_div_iff_of_pos_right (sq_pos_of_pos K0)).mpr Z).trans_eq (by unfold V a;field_simp [K0.ne',(softMass_pos _).ne'];ring)

theorem actual_weak_cusp_exponent{φ:ℝ}(P:0<φ)(Q:φ<π):
    Tendsto (fun κ:ℝ=>2*sqrt (-groundEnergy κ φ)/κ) (𝓝[>] 0) (𝓝 (φ/(4*sin φ))):=by
  let M:=shapeMass φ
  have S:0<M:=shapeMass_pos P Q
  have T: Tendsto (fun κ:ℝ=>2*sqrt (-(groundEnergy κ φ/κ^2))) (𝓝[>] 0) (𝓝 M):=by
    have L:=((continuous_sqrt.tendsto _).comp (actual_weak_ground P Q).neg).const_mul (2:ℝ)
    convert L using 1
    · rfl
    · congr 1
      rw [show -(-(shapeMass φ)^2/4)=(M/2)^2 by unfold M;ring,sqrt_sq (by positivity)]
      ring
  rw [show φ/(4*sin φ)=M from (shape_L1_mass P Q).2.symm]
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with κ K
  rw [←neg_div,sqrt_div' _ (sq_nonneg _),sqrt_sq K.le]
  ring

#print axioms actual_weak_ground
#print axioms actual_weak_cusp_exponent
end AdS5CFT4.Perturbative.CuspLadder
