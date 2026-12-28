import AdS5CFT4.Localization.CuspLadderBirmanState
import AdS5CFT4.Localization.CuspLadderBirmanUniqueRoot
import AdS5CFT4.Localization.CuspLadderGlobalForm
/-! A ground-state transform for the original whole-line Trial form.
The positive Fredholm state has bounded logarithmic derivative and
Riccati jet. Actual weighted boundary derivatives integrate to zero
at both infinities on the original square-integrable trial class,
so the computed energy is a genuine attained global infimum. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderBirman
open AdS5CFT4.Perturbative.CuspLadder
open AdS5CFT4.Localization.LadderFinite (trial_square_zero_top trial_square_zero_bot)

def formBoundary{κ φ a:ℝ}(S:PositiveState κ φ a)(T:Trial)(x:ℝ):ℝ:=
  logSlope S x*T.f x^2

def formBoundaryD{κ φ a:ℝ}(S:PositiveState κ φ a)(T:Trial)(x:ℝ):ℝ:=
  riccati S x*T.f x^2+2*logSlope S x*(T.f x*T.v x)

lemma form_boundary_jet{κ φ a:ℝ}(S:PositiveState κ φ a)(T:Trial)(x:ℝ):
    HasDerivAt (formBoundary S T) (formBoundaryD S T x) x:=by
  unfold formBoundary formBoundaryD
  convert (log_slope_jet S x).mul ((T.jet x).pow 2) using 1
  simp only [Pi.pow_apply]
  ring

lemma riccati_cont{κ φ a:ℝ}(P:-1 < cos φ)(S:PositiveState κ φ a):
    Continuous (riccati S):=by
  have C:Continuous (logSlope S):=continuous_iff_continuousAt.mpr (fun x=>(log_slope_jet S x).continuousAt)
  unfold riccati
  exact ((C.pow 2).sub continuous_const).add ((shape_cont P).const_mul _)

lemma form_boundary_integrable{κ φ a:ℝ}(K:0<κ)(P:-1 < cos φ)(A:0<a)
    (S:PositiveState κ φ a)(T:Trial):Integrable (formBoundaryD S T):=by
  have F:Continuous T.f:=continuous_iff_continuousAt.mpr (fun x=>(T.jet x).continuousAt)
  have O:Continuous (logSlope S):=continuous_iff_continuousAt.mpr (fun x=>(log_slope_jet S x).continuousAt)
  have M:0 ≤ a^2+κ*peak φ:=by
    have W:=peak_pos P
    positivity
  have Q:Integrable (fun x=>riccati S x*T.f x^2):=by
    apply (T.norm_L1.const_mul (a^2+κ*peak φ)).mono'
      (((riccati_cont P S).mul (F.pow 2)).aestronglyMeasurable)
    apply ae_of_all
    intro x
    change |riccati S x*T.f x^2|≤(a^2+κ*peak φ)*T.f x^2
    rw [abs_mul,abs_of_nonneg (sq_nonneg (T.f x))]
    exact mul_le_mul_of_nonneg_right (riccati_bound K P A S x) (sq_nonneg _)
  have I:=trial_cross_L1 T
  have J:Integrable (fun x=>2*logSlope S x*(T.f x*T.v x)):=by
    apply (I.abs.const_mul (2*a)).mono'
      (((O.const_mul 2).aestronglyMeasurable).mul I.aestronglyMeasurable)
    apply ae_of_all
    intro x
    change |2*logSlope S x*(T.f x*T.v x)|≤2*a*|T.f x*T.v x|
    rw [abs_mul (2*logSlope S x),abs_mul (2:ℝ),abs_of_pos (by norm_num:0<(2:ℝ))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_slope_bound A S x) (by norm_num)) (abs_nonneg _)
  exact Q.add J

lemma form_boundary_zero{κ φ a:ℝ}(A:0<a)(S:PositiveState κ φ a)(T:Trial){l:Filter ℝ}
    (H:Tendsto (fun x=>T.f x^2) l (𝓝 0)):Tendsto (formBoundary S T) l (𝓝 0):=by
  apply squeeze_zero_norm' _ (by simpa using H.const_mul a)
  apply Eventually.of_forall
  intro x
  rw [formBoundary,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (T.f x))]
  exact mul_le_mul_of_nonneg_right (log_slope_bound A S x) (sq_nonneg _)

theorem actual_boundary_mass{κ φ a:ℝ}(K:0<κ)(P:-1 < cos φ)(A:0<a)
    (S:PositiveState κ φ a)(T:Trial):(∫x,formBoundaryD S T x)=0:=by
  have I:=form_boundary_integrable K P A S T
  have L:(∫x in Iic 0,formBoundaryD S T x)=formBoundary S T 0:=by
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _=>form_boundary_jet S T x)
      I.integrableOn (form_boundary_zero A S T (trial_square_zero_bot T)),sub_zero]
  have R:(∫x in Ioi 0,formBoundaryD S T x)= -formBoundary S T 0:=by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>form_boundary_jet S T x)
      I.integrableOn (form_boundary_zero A S T (trial_square_zero_top T)),zero_sub]
  rw [←setIntegral_univ,←Iic_union_Ioi (a:=(0:ℝ)),setIntegral_union (Iic_disjoint_Ioi le_rfl)
    measurableSet_Ioi I.integrableOn I.integrableOn,L,R,add_neg_cancel]

lemma ground_density{κ φ a:ℝ}(S:PositiveState κ φ a)(T:Trial)(x:ℝ):
    (T.v x+logSlope S x*T.f x)^2=
    T.v x^2-κ*shape φ x*T.f x^2+a^2*T.f x^2+formBoundaryD S T x:=by
  unfold formBoundaryD riccati
  ring

theorem actual_ground_form{κ φ a:ℝ}(K:0<κ)(P:-1 < cos φ)(A:0<a)
    (S:PositiveState κ φ a)(T:Trial):
    (∫x,(T.v x+logSlope S x*T.f x)^2)=(rayleigh κ φ T+a^2)*trialNorm T:=by
  have I:Integrable (fun x=>κ*shape φ x*T.f x^2):=by
    simpa only [mul_assoc] using (actual_potential_L1 P T).const_mul κ
  have J:=T.norm_L1.const_mul (a^2)
  have L:=form_boundary_integrable K P A S T
  have E1:=integral_add ((T.kinetic_L1.sub I).add J) L
  have E2:=integral_add (T.kinetic_L1.sub I) J
  have E3:=integral_sub T.kinetic_L1 I
  simp only [Pi.add_apply,Pi.sub_apply] at E1 E2 E3
  simp_rw [ground_density S T,E1,E2,E3,actual_boundary_mass K P A S T,
    mul_assoc κ,integral_const_mul,add_zero]
  unfold rayleigh kinetic potential trialNorm
  field_simp [T.norm_pos.ne'] <;>ring

lemma actual_ground_lower{κ φ a:ℝ}(K:0<κ)(P:-1 < cos φ)(A:0<a)
    (S:PositiveState κ φ a)(T:Trial):-a^2≤rayleigh κ φ T:=by
  have H:0 ≤ ∫x,(T.v x+logSlope S x*T.f x)^2:=integral_nonneg (fun _=>sq_nonneg _)
  rw [actual_ground_form K P A S T] at H
  have J:=nonneg_of_mul_nonneg_left H T.norm_pos
  linarith

theorem actual_state_energy{κ φ a:ℝ}(K:0<κ)(P:-1 < cos φ)(A:0<a)
    (S:PositiveState κ φ a):rayleigh κ φ S.trial=-a^2:=by
  have H:=actual_ground_form K P A S S.trial
  have E(x:ℝ):(S.trial.v x+logSlope S x*S.trial.f x)^2=0:=by
    unfold logSlope
    field_simp [(S.positive x).ne'] <;>ring
  simp_rw [E,integral_zero] at H
  have T:trialNorm S.trial≠0:=S.trial.norm_pos.ne'
  have J:rayleigh κ φ S.trial+a^2=0:=(mul_eq_zero.mp H.symm).resolve_right T
  linarith

theorem generic_angle_ground{κ φ:ℝ}(K:0<κ)(P:0<φ)(Q:φ<π):
    ∃a:ℝ,0<a ∧ a≤κ*shapeMass φ/2 ∧ physicalNorm φ P Q a=2*a/(κ*shapeMass φ) ∧ ∃S:PositiveState κ φ a,
      groundEnergy κ φ= -a^2 ∧ rayleigh κ φ S.trial=groundEnergy κ φ:=by
  rcases physical_positive_state K P Q with ⟨a,A,B,N,⟨S⟩⟩
  have C:=physical_cos P Q
  have E:rayleigh κ φ S.trial= -a^2:=actual_state_energy K C A S
  have L:groundEnergy κ φ≤ -a^2:=(ground_upper K.le C S.trial).trans_eq E
  have U:-a^2≤groundEnergy κ φ:=by
    unfold groundEnergy
    have W:(Set.range (rayleigh κ φ)).Nonempty:=⟨rayleigh κ φ S.trial,S.trial,rfl⟩
    apply le_csInf W
    rintro _ ⟨T,rfl⟩
    exact actual_ground_lower K C A S T
  have R:=le_antisymm L U
  exact ⟨a,A,B,N,S,R,E.trans R.symm⟩

theorem physical_unique_root_energy{κ φ:ℝ}(K:0<κ)(P:0<φ)(Q:φ<π)
    {a:ℝ}(A:0<a)(H:physicalNorm φ P Q a=2*a/(κ*shapeMass φ)):
    groundEnergy κ φ= -a^2:=by
  rcases generic_angle_ground K P Q with ⟨b,B,D,N,S,E,F⟩
  letI:=shape_prob_mass P Q
  have C:0<κ*shapeMass φ:=mul_pos K (shapeMass_pos P Q)
  rcases unique_positive_crossing (shapeProb φ) _ C with ⟨r,R,U⟩
  have X:a=r:=U a ⟨A,H⟩
  have Y:b=r:=U b ⟨B,N⟩
  rw [E,Y,X]

#print axioms physical_unique_root_energy
#print axioms actual_ground_form
#print axioms generic_angle_ground
end AdS5CFT4.Localization.LadderBirman
