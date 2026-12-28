import AdS5CFT4.Moduli.RadialAnnulusBesselProfile
import AdS5CFT4.Moduli.RadialAnnulusGeneralGlue
import AdS5CFT4.Moduli.RadialAnnulusPhysical
/-! The physical BF scalar (m²L²=−4) at any real Euclidean
tangential momentum. True finite two-wall existence from
positive compact integral + independent unit Wronskian.
The selected IIB 20-prime scalar mass is the physical input
already checked elsewhere; no interacting KK truncation claim. -/
noncomputable section
namespace AdS5CFT4.Moduli.RadialAnnulus
open Real Matrix Set
open scoped Interval BigOperators Matrix

def bfPositive(q:ℝ)(qp:0≤q):PositiveSolution 0 q:=by
  let F:PositiveSolution 0 ((sqrt q)^2):=
    {toSolution:=besselSolution (sqrt q),pos:=bessel_profile_positive (sqrt q)}
  simpa only [Real.sq_sqrt qp] using F

theorem momentum_nonnegative(p:TangentMomentum):0≤momentumSq p:=by
  unfold momentumSq
  positivity

def actualBFannulus(p:TangentMomentum)(a b A B:ℝ):Solution 0 (momentumSq p):=
  interpolate (bfPositive (momentumSq p) (momentum_nonnegative p)) a b A B

theorem actual_BF_wall_values {a b:ℝ}(ab:a<b)(p:TangentMomentum)(U V:ℝ):
    let F:=actualBFannulus p a b (U/(exp a)^2) (V/(exp b)^2)
    originalField F.toProfile (exp a)=U ∧ originalField F.toProfile (exp b)=V:=by
  let R:=bfPositive (momentumSq p) (momentum_nonnegative p)
  obtain ⟨ha,hb⟩:=true_interpolating_endpoints R ab (U/(exp a)^2) (V/(exp b)^2)
  dsimp
  unfold originalField actualBFannulus
  rw [Real.log_exp,Real.log_exp]
  change exp a^2*(interpolate R a b (U/(exp a)^2) (V/(exp b)^2)).val a=U ∧
      exp b^2*(interpolate R a b (U/(exp a)^2) (V/(exp b)^2)).val b=V
  rw [ha,hb]
  constructor <;>field_simp [Real.exp_ne_zero]

theorem actual_BF_radial_EL {L z:ℝ}(Lp:0<L)(zp:0<z)(p:TangentMomentum)(a b A B:ℝ):
    let F:=actualBFannulus p a b A B
    deriv (fun u=>canonicalMomentum L u F.toProfile) z=
      L^3/z^3*(momentumSq p+(-4/L^2)*L^2/z^2)*originalField F.toProfile z:=by
  dsimp only
  apply exact_original_EL Lp zp
  field_simp [Lp.ne'] <;>ring

theorem actual_BF_matrix_action {L a b:ℝ}(Lp:0<L)(ab:a<b)(p:TangentMomentum)(A B θ:ℝ):
    let F:=actualBFannulus p a b A B
    let R:=bfPositive (momentumSq p) (momentum_nonnegative p)
    (∫z in exp a..exp b,oldDensity L (-4/L^2) p z (originalField F.toProfile z) (originalGrad F.toProfile z) θ)-
      L^3*(B^2-A^2)=L^3/2*(![A,B] ⬝ᵥ (generalDtN R a b *ᵥ ![A,B])):=by
  let R:=bfPositive (momentumSq p) (momentum_nonnegative p)
  let F:=actualBFannulus p a b A B
  change (∫z in exp a..exp b,oldDensity L (-4/L^2) p z (originalField F.toProfile z) (originalGrad F.toProfile z) θ)-
    L^3*(B^2-A^2)=_
  have eq(z:ℝ)(hz:z∈Ioo (exp a) (exp b)):
      oldDensity L (-4/L^2) p z (originalField F.toProfile z) (originalGrad F.toProfile z) θ=
      radialDensity L (-4/L^2) (momentumSq p) z (originalField F.toProfile z) (originalGrad F.toProfile z):=
    actual_radial_density Lp ((exp_pos a).trans hz.1) _ _ _ _ _
  rw [intervalIntegral.integral_congr_Ioo_of_le (Real.exp_le_exp.mpr ab.le) eq]
  have H:(0:ℝ)^2=4+(-4/L^2)*L^2:=by field_simp [Lp.ne'] <;>ring
  have w:=true_subtracted_action Lp H (momentumSq p) a b F.toProfile
  obtain ⟨ha,hb⟩:=true_interpolating_endpoints R ab A B
  change _=L^3/2*(![A,B] ⬝ᵥ (generalDtN R a b *ᵥ ![A,B]))
  change F.val a=A at ha
  change F.val b=B at hb
  change (∫z in exp a..exp b,radialDensity L (-4/L^2) (momentumSq p) z (originalField F.toProfile z) (originalGrad F.toProfile z))-
      L^3*(F.val b^2-F.val a^2)=_ at w
  rw [ha,hb] at w
  rw [w]
  exact congrArg (fun x:ℝ=>L^3/2*x) (actual_matrix_energy R ab A B)

theorem actual_BF_nonzero_positive {a b:ℝ}(ab:a<b)(p:TangentMomentum)(pq:0<momentumSq p)(A B:ℝ)
    (nz:A≠0 ∨ B≠0):
    0<subtractedAction 0 (momentumSq p) a b (actualBFannulus p a b A B).toProfile:=by
  let R:=bfPositive (momentumSq p) (momentum_nonnegative p)
  let F:=actualBFannulus p a b A B
  obtain ⟨ha,hb⟩:=true_interpolating_endpoints R ab A B
  change F.val a=A at ha
  change F.val b=B at hb
  change 0<∫s in a..b,flatDensity 0 (momentumSq p) F.toProfile s
  apply intervalIntegral.integral_pos ab (density_cont 0 (momentumSq p) F.toProfile).continuousOn
  · intro s _
    unfold flatDensity potential
    positivity
  · have H(s:ℝ)(hn:F.val s≠0):0<flatDensity 0 (momentumSq p) F.toProfile s:=by
      unfold flatDensity potential
      have hp:0<(F.toProfile.val s)^2:=sq_pos_of_ne_zero hn
      positivity
    rcases nz with hA|hB
    · refine ⟨a,⟨le_rfl,ab.le⟩,H a ?_⟩
      rwa [ha]
    · refine ⟨b,⟨ab.le,le_rfl⟩,H b ?_⟩
      rwa [hb]

#print axioms actual_BF_wall_values
#print axioms actual_BF_radial_EL
#print axioms actual_BF_matrix_action
#print axioms actual_BF_nonzero_positive
end AdS5CFT4.Moduli.RadialAnnulus
