import AdS5CFT4.Gauge.StrainBulk
/-! The actual time derivatives of the external metric and stress
complete the covariant geometric work Ward. In contrast to dilaton
coupling forcing, the metric source changes the connection, so
covariant conservation yields viscous heating despite zero volume
expansion. -/
noncomputable section
namespace AdS5CFT4.Gauge.Strain
open Real AdS5CFT4.Gauge AdS5CFT4.Moduli
open scoped BigOperators
theorem actual_metric_partial {β:ℝ→ℝ}{t d:ℝ}(D:HasDerivAt β d t)(k i j:Ix):
    deriv (fun s=>met (β (if k=0 then s else t)) i j) t=metricD (β t) d k i j:=by
  fin_cases k <;>fin_cases i <;>fin_cases j <;>norm_num [met,metricD,deriv_const]
  all_goals first | exact (actual_space_jets D _).deriv | rfl
def actualDivergence(β d E P η:ℝ→ℝ)(t:ℝ)(j:Ix):ℝ:=
    ∑i:Ix,deriv (fun s=>stress (β (if i=0 then s else t)) (d (if i=0 then s else t))
      (E (if i=0 then s else t)) (P (if i=0 then s else t)) (η (if i=0 then s else t)) i j) t+
      ∑i:Ix,∑k:Ix,
      (conn (β t) (d t) i i k*stress (β t) (d t) (E t) (P t) (η t) k j+
        conn (β t) (d t) j i k*stress (β t) (d t) (E t) (P t) (η t) i k)
theorem actual_covariant_ward {β d E P η:ℝ→ℝ}{t Ed:ℝ}(D:HasDerivAt E Ed t):
    (∀j:Ix,actualDivergence β d E P η t j=0) ↔ Ed=η t*(d t)^2:=by
  have H(j:Ix):actualDivergence β d E P η t j=divergence (β t) (d t) (E t) (P t) (η t) Ed j:=by
    unfold actualDivergence divergence
    fin_cases j <;>norm_num [Fin.sum_univ_succ,stress,deriv_const,D.deriv]
  simp_rw [H]
  exact actual_work_identity _ _ _ _ _ _
theorem actual_strain_heat {H G t d:ℝ}(hp:0<H)(gp:0<G){path:ℝ→ℝ}{h:ℝ}
    (P:path t=H)(D:HasDerivAt path h t)
    {β βdot:ℝ→ℝ}(B:HasDerivAt β d t)(Dβ:βdot t=d)
    (ward:∀j:Ix,actualDivergence β βdot (fun s=>DilatonRamp.energy (path s) G) (fun s=>DilatonRamp.energy (path s) G/3)
      (fun s=>HotShear.viscosity 1 (path s) G) t j=0):
    h=d^2/12 ∧
      deriv (fun s=>DilatonRamp.entropy (path s) G) t=HotShear.viscosity 1 H G*d^2/Black.hawkingT 1 H:=by
  have Q:HasDerivAt (fun s=>DilatonRamp.energy (path s) G) (12*H^3*h/(16*π*G)) t:=by
    unfold DilatonRamp.energy
    convert ((D.fun_pow 4).const_mul 3).div_const (16*π*G) using 1
    rw [P];ring
  have W:12*H^3*h/(16*π*G)=HotShear.viscosity 1 (path t) G*(βdot t)^2:=(actual_covariant_ward Q).mp ward
  rw [P,Dβ,←DilatonRamp.injection_matches_Kubo hp gp d] at W
  have R:deriv (fun s=>DilatonRamp.energy (path s) G) t=DilatonRamp.injection H G d:=by rw [Q.deriv,W]
  exact ⟨(DilatonRamp.actual_heat_balance hp gp P D d).mp R,by
    rw [(DilatonRamp.actual_driven_first_law hp gp P D d R).1,DilatonRamp.injection_matches_Kubo hp gp]⟩
#print axioms actual_metric_partial
#print axioms actual_strain_heat
end AdS5CFT4.Gauge.Strain
