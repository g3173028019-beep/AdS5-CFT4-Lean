import AdS5CFT4.Gauge.FLRWBrownYork
/-! Actual boundary energy conservation for the curved FLRW CFT
stress, rather than imposing a continuity equation. Use the
original divergence of a mixed-index tensor and verify all four
components. The a-type anomaly is the real correction to the
trace; it is not a thermal trace anomaly of a flat CFT. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.IIBLinear
open AdS5CFT4.Gauge.IIBLinear.GL.Static (mixedDivergence diagField diagPart true_diagonal_divergence)

def stressDiag(ρ p:ℝ→ℝ)(x:X4)(i:Ix4):ℝ:=if i=0 then -ρ (x 0) else p (x 0)

theorem stress_diag_part(ρ p:ℝ→ℝ)(x:X4){dr dp:ℝ}
    (dρ:HasDerivAt ρ dr (x 0))(dP:HasDerivAt p dp (x 0))(i b:Ix4):
    diagPart (stressDiag ρ p) x b i=if b=0 then (if i=0 then -dr else dp) else 0:=by
  unfold diagPart stressDiag
  by_cases h:b=0
  · subst b
    simp only [shift,if_true]
    by_cases k:i=0
    · simp only [k,if_true]
      have A:HasDerivAt ρ dr (x 0+0):=by simpa using dρ
      exact ((A.comp_const_add (x 0) 0).neg).deriv
    · simp only [k,if_false]
      have A:HasDerivAt p dp (x 0+0):=by simpa using dP
      exact (A.comp_const_add (x 0) 0).deriv
  · simp [h,shift,Ne.symm h]

theorem actual_FRW_stress_divergence {a ρ p:ℝ→ℝ}{x:X4}{v dr dp:ℝ}(ap:a (x 0)≠0)
    (da:HasDerivAt a v (x 0))(dρ:HasDerivAt ρ dr (x 0))(dP:HasDerivAt p dp (x 0))(b:Ix4):
    mixedDivergence (frwMetric a) (diagField (stressDiag ρ p)) x b=
      if b=0 then -(dr+3*v/a (x 0)*(ρ (x 0)+p (x 0))) else 0:=by
  have hn(k:Ix4):frwDiag a x k≠0:=by by_cases h:k=0 <;>simp [frwDiag,h,ap]
  unfold frwMetric
  rw [true_diagonal_divergence _ _ _ hn]
  rw [stress_diag_part ρ p x dρ dP]
  simp_rw [actual_diag_part a x da]
  fin_cases b <;>norm_num [Fin.sum_univ_succ,frwDiag,stressDiag] <;>
    field_simp [ap] <;>ring

theorem actual_energy_time_jet {L G:ℝ}{a v:ℝ→ℝ}{t w:ℝ}(gn:G≠0)(ap:a t≠0)
    (da:HasDerivAt a (v t) t)(dv:HasDerivAt v w t):
    HasDerivAt (fun t=>energy L G (a t) (v t))
      (3*L^3*v t^3*(w*a t-(v t)^2)/(16*π*G*(a t)^5)) t:=by
  unfold energy
  have D:=((dv.pow 4).const_mul (3*L^3)).fun_div
    ((da.pow 4).const_mul (64*π*G))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) pi_ne_zero) gn) (pow_ne_zero _ ap))
  apply D.congr_deriv
  simp only [Pi.pow_apply]
  field_simp [gn,ap,pi_ne_zero]
  ring

theorem actual_CFT_conservation {L G:ℝ}{a v w:ℝ→ℝ}{t dp:ℝ}(gn:G≠0)(ap:a t≠0)
    (da:HasDerivAt a (v t) t)(dv:HasDerivAt v (w t) t)
    (dP:HasDerivAt (fun y=>pressure L G (a y) (v y) (w y)) dp t)(x:X4)(ht:x 0=t)(b:Ix4):
    mixedDivergence (frwMetric a)
      (diagField (stressDiag (fun y=>energy L G (a y) (v y)) (fun y=>pressure L G (a y) (v y) (w y)))) x b=0:=by
  have D:=actual_energy_time_jet (L:=L) gn ap da dv
  rw [←ht] at ap da dv dP D
  rw [actual_FRW_stress_divergence ap da D dP]
  unfold energy pressure
  split_ifs
  · field_simp [gn,ap,pi_ne_zero]
    ring
  · rfl

theorem exact_trace_anomaly(L v w:ℝ){G a:ℝ}(gn:G≠0)(an:a≠0):
    -energy L G a v+3*pressure L G a v w= -3*L^3*v^2*w/(16*π*G*a^3):=by
  unfold energy pressure
  field_simp [gn,an,pi_ne_zero]
  ring
  
#print axioms actual_FRW_stress_divergence
#print axioms actual_energy_time_jet
#print axioms actual_CFT_conservation
#print axioms exact_trace_anomaly
end AdS5CFT4.Gauge.FLRW
