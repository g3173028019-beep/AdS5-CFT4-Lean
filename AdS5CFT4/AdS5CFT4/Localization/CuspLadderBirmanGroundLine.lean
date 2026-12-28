import AdS5CFT4.Localization.CuspLadderBirmanGroundForm
/-! Actual generic-angle ground simplicity on the original
full differentiable L² Trial class, not only analytic eigenwaves.
The measured zero ground-transform deficit forces the true
quotient derivative to vanish a.e.; local FTC gives the
pointwise one-dimensional ground line. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderBirman
open Perturbative.CuspLadder

def residual{κ φ a:ℝ}(S:PositiveState κ φ a)(T:Trial)(x:ℝ):ℝ:=T.v x+logSlope S x*T.f x

lemma residual_L1_sq{κ φ a:ℝ}(K:0<κ)(P:-1<Real.cos φ)(A:0<a)
    (S:PositiveState κ φ a)(T:Trial):Integrable (fun x=>residual S T x^2):=by
  have I:Integrable (fun x=>κ*shape φ x*T.f x^2):=by simpa only [mul_assoc] using (actual_potential_L1 P T).const_mul κ
  have J:=T.norm_L1.const_mul (a^2)
  have L:=form_boundary_integrable K P A S T
  unfold residual
  simp_rw [ground_density S T]
  exact ((T.kinetic_L1.sub I).add J).add L

lemma residual_ae_zero{κ φ a:ℝ}(K:0<κ)(P:-1<Real.cos φ)(A:0<a)
    (S:PositiveState κ φ a)(T:Trial)(E:rayleigh κ φ T= -a^2):residual S T=ᵐ[volume] 0:=by
  have H:=actual_ground_form K P A S T
  change (∫x,residual S T x^2)=_ at H
  rw [E,neg_add_cancel,zero_mul] at H
  have Z: (fun x=>residual S T x^2)=ᵐ[volume] (0:ℝ→ℝ):=
    (integral_eq_zero_iff_of_nonneg (fun x=>sq_nonneg _) (residual_L1_sq K P A S T)).mp H
  filter_upwards [Z] with x X
  exact sq_eq_zero_iff.mp (show residual S T x^2=0 from X)

def quotient{κ φ a:ℝ}(S:PositiveState κ φ a)(T:Trial)(x:ℝ):ℝ:=T.f x/S.trial.f x
def quotientD{κ φ a:ℝ}(S:PositiveState κ φ a)(T:Trial)(x:ℝ):ℝ:=residual S T x/S.trial.f x

lemma quotient_jet{κ φ a:ℝ}(S:PositiveState κ φ a)(T:Trial)(x:ℝ):
    HasDerivAt (quotient S T) (quotientD S T x) x:=by
  have J:HasDerivAt (quotient S T) _ x:=(T.jet x).div (S.trial.jet x) (S.positive x).ne'
  apply J.congr_deriv
  unfold quotientD residual logSlope
  field_simp [(S.positive x).ne']
  ring

theorem actual_ground_line{κ φ a:ℝ}(K:0<κ)(P:-1<Real.cos φ)(A:0<a)
    (S:PositiveState κ φ a)(T:Trial)(E:rayleigh κ φ T= -a^2):
    ∀x,T.f x=(T.f 0/S.trial.f 0)*S.trial.f x:=by
  have Z:=residual_ae_zero K P A S T E
  have H:quotientD S T=ᵐ[volume] 0:=by
    filter_upwards [Z] with x X
    unfold quotientD
    change residual S T x=0 at X
    rw [X,zero_div]
    simp only [Pi.zero_apply,intervalIntegral.integral_zero]
  have I:Integrable (quotientD S T):=(integrable_zero ℝ ℝ volume).congr H.symm
  intro x
  have F:(∫y in (0:ℝ)..x,quotientD S T y)=quotient S T x-quotient S T 0:=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _=>quotient_jet S T y) I.intervalIntegrable
  have J:(∫y in (0:ℝ)..x,quotientD S T y)=0:=by
    rw [intervalIntegral.integral_congr_ae (H.mono (fun y Y _=>Y))]
    simp only [Pi.zero_apply,intervalIntegral.integral_zero]
  rw [J] at F
  have U:quotient S T x=quotient S T 0:=sub_eq_zero.mp F.symm
  unfold quotient at U
  exact (div_eq_iff (S.positive x).ne').mp U

theorem generic_ground_simple{κ φ:ℝ}(K:0<κ)(P:0<φ)(Q:φ<π):
    ∃S:Trial,rayleigh κ φ S=groundEnergy κ φ ∧ (∀x,0<S.f x) ∧
      ∀T:Trial,rayleigh κ φ T=groundEnergy κ φ→∃c:ℝ,c≠0 ∧ ∀x,T.f x=c*S.f x:=by
  rcases generic_angle_ground K P Q with ⟨a,A,B,N,S,E,F⟩
  refine ⟨S.trial,F,S.positive,?_⟩
  intro T H
  rw [E] at H
  have J:=actual_ground_line K (physical_cos P Q) A S T H
  refine ⟨T.f 0/S.trial.f 0,?_,J⟩
  intro Z
  have V:∀x,T.f x=0:=by intro x;rw [J,Z,zero_mul]
  have M:=T.norm_pos
  simp only [V,zero_pow (by norm_num:2≠0),integral_zero,lt_irrefl] at M

#print axioms actual_ground_line
#print axioms generic_ground_simple
end AdS5CFT4.Localization.LadderBirman
