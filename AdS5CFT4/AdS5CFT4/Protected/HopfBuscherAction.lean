import AdS5CFT4.Protected.HopfCPMetric

/-! Abelian Hopf worldsheet dualization directly at the
classical auxiliary-field action. Let α=α′>0, L>0. Overall
1/(2π) factor suppressed. A_t,A_σ are actual pullback of CP²
connection. The independent circle one-form velocities v_t,v_σ
and Lagrange multiplier tildeψ implement local gauging.
The multiplier orientation is chosen for B′=α A∧dtildeψ.
RR transformation, measure/dilaton and global winding sector
are separate inputs/endpoints, not a theorem of quantum duality. -/
noncomputable section
namespace AdS5CFT4.Protected.HopfT
open Real
open AdS5CFT4.Moduli.EqualR (dot)

def originalSigma(L α:ℝ)(u vt vs:U)(p q:ℝ):ℝ:=
    L^2/(2*α)*(dot (hopfJet u vt p) (hopfJet u vt p)-dot (hopfJet u vs q) (hopfJet u vs q))
-- `dot` above is the exact original induced round metric.
def gaugedSigma(L α:ℝ)(u vt vs:U)(p q P Q:ℝ):ℝ:=
    originalSigma L α u vt vs p q+P*q-Q*p
def solvedT(L α:ℝ)(u vt:U)(Q:ℝ):ℝ:=α/L^2*Q-connection u vt
def solvedS(L α:ℝ)(u vs:U)(P:ℝ):ℝ:=α/L^2*P-connection u vs
lemma originalMetric(L α:ℝ)(u vt vs:U)(p q:ℝ):
    originalSigma L α u vt vs p q=L^2/(2*α)*((p+connection u vt)^2-(q+connection u vs)^2+fs u vt vt-fs u vs vs):=by
  have A:=actual_hopf_metric 0 u vt vt p p
  have B:=actual_hopf_metric 0 u vs vs q q
  simp [rotate] at A B
  unfold originalSigma
  rw [A,B];ring
lemma gaugedMetric(L α:ℝ)(u vt vs:U)(p q P Q:ℝ):
    gaugedSigma L α u vt vs p q P Q=L^2/(2*α)*((p+connection u vt)^2-(q+connection u vs)^2+fs u vt vt-fs u vs vs)+P*q-Q*p:=by
  rw [gaugedSigma,originalMetric]
lemma true_variationT(L α:ℝ)(hα:α≠0)(u vt vs:U)(p q P Q:ℝ):
    HasDerivAt (fun t:ℝ=>gaugedSigma L α u vt vs t q P Q) (L^2/α*(p+connection u vt)-Q) p:=by
  simp_rw [gaugedMetric]
  have H:HasDerivAt (fun t:ℝ=>t+connection u vt) 1 p:=by simpa using (hasDerivAt_id p).add_const (connection u vt)
  have K:=(((H.pow 2).sub_const ((q+connection u vs)^2)).add_const (fs u vt vt)).sub_const (fs u vs vs)
  convert ((K.const_mul (L^2/(2*α))).add_const (P*q)).sub ((hasDerivAt_id p).const_mul Q) using 1
  · funext t; simp [Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
  · field_simp [hα];ring
lemma true_variationS(L α:ℝ)(hα:α≠0)(u vt vs:U)(p q P Q:ℝ):
    HasDerivAt (fun t:ℝ=>gaugedSigma L α u vt vs p t P Q) (-L^2/α*(q+connection u vs)+P) q:=by
  simp_rw [gaugedMetric]
  have H:HasDerivAt (fun t:ℝ=>t+connection u vs) 1 q:=by simpa using (hasDerivAt_id q).add_const (connection u vs)
  have K:=(((H.pow 2).const_sub ((p+connection u vt)^2)).add_const (fs u vt vt)).sub_const (fs u vs vs)
  convert ((K.const_mul (L^2/(2*α))).add ((hasDerivAt_id q).const_mul P)).sub_const (Q*p) using 1
  · funext t; simp [Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
  · field_simp [hα];ring

theorem stationary_auxiliary(L α:ℝ)(hL:0<L)(hα:0<α)(u vt vs:U)(p q P Q:ℝ):
    (deriv (fun t:ℝ=>gaugedSigma L α u vt vs t q P Q) p=0 ∧
    deriv (fun t:ℝ=>gaugedSigma L α u vt vs p t P Q) q=0)↔
    p=solvedT L α u vt Q ∧ q=solvedS L α u vs P:=by
  rw [(true_variationT L α hα.ne' u vt vs p q P Q).deriv,(true_variationS L α hα.ne' u vt vs p q P Q).deriv]
  unfold solvedT solvedS
  constructor
  · rintro ⟨H,K⟩
    constructor
    · field_simp [hα.ne'] at H;field_simp [hL.ne'];linarith
    · field_simp [hα.ne'] at K;field_simp [hL.ne'];linarith
  · rintro ⟨rfl,rfl⟩
    constructor <;> field_simp [hL.ne',hα.ne'] <;> ring

def dualSigma(L α:ℝ)(u vt vs:U)(P Q:ℝ):ℝ:=
    L^2/(2*α)*(fs u vt vt-fs u vs vs)+α/(2*L^2)*(P^2-Q^2)+connection u vt*Q-connection u vs*P
theorem actual_auxiliary_elimination(L α:ℝ)(hL:0<L)(hα:0<α)(u vt vs:U)(P Q:ℝ):
    gaugedSigma L α u vt vs (solvedT L α u vt Q) (solvedS L α u vs P) P Q=dualSigma L α u vt vs P Q:=by
  rw [gaugedMetric];unfold solvedT solvedS dualSigma
  field_simp [hL.ne',hα.ne'];ring

def dualMetric(L α:ℝ)(u v z:U)(ω ν:ℝ):ℝ:=L^2*fs u v z+α^2/L^2*ω*ν
def dualB(α:ℝ)(u v z:U)(ω ν:ℝ):ℝ:=α*(connection u v*ν-connection u z*ω)
theorem true_Buscher_readout(L α:ℝ)(hL:0<L)(hα:0<α)(u vt vs:U)(P Q:ℝ):
    dualSigma L α u vt vs P Q=(dualMetric L α u vt vt P P-dualMetric L α u vs vs Q Q)/(2*α)+
      dualB α u vt vs P Q/α:=by
  unfold dualSigma dualMetric dualB;field_simp [hL.ne',hα.ne'];ring
theorem dual_circle_norm(L α:ℝ)(hL:0<L)(hα:0<α)(u:U):
    dualMetric L α u 0 0 1 1=(α/L)^2:=by
  unfold dualMetric fs d4; simp;field_simp [hL.ne'] <;> ring
#print axioms stationary_auxiliary
#print axioms actual_auxiliary_elimination
#print axioms true_Buscher_readout
#print axioms dual_circle_norm
end AdS5CFT4.Protected.HopfT
