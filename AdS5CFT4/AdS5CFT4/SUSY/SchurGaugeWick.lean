import AdS5CFT4.SUSY.SchurStressWick
import AdS5CFT4.Gauge.AnomalyLedger
/-! Finite-rank Schur datum: gauge central terms cancel before BRST
reduction, and physical adjoint rank is imported from the independently
proved rank-nullity computation in 4d. The equality c₂d=-12 c₄d is
checked against the separately specified 4d anomaly Ward normalization,
not used to set the free-field Wick coefficient. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset Matrix
open AdS5CFT4.Gauge.Anomaly
def colorPair {D:ℕ}(pair:M2)(i j:Fin 2)(a b:Fin D):ℝ:=if a=b then pair i j else 0
def gaugeWick {D:ℕ}(pair:M2)(odd:Bool)(R S:Matrix (Fin D) (Fin D) ℝ):ℝ:=
 ∑a,∑b,∑c,∑d,R a b*S c d*
   ((if odd then -1 else 1)*colorPair pair 0 0 a c*colorPair pair 1 1 b d+
    colorPair pair 0 1 a d*colorPair pair 1 0 b c)
theorem actual_gauge_trace {D:ℕ}(pair:M2)(odd:Bool)(h00:pair 0 0=0)(h11:pair 1 1=0)
    (R S:Matrix (Fin D) (Fin D) ℝ):
 gaugeWick pair odd R S=(pair 0 1*pair 1 0)*Matrix.trace (R*S):=by
  unfold gaugeWick Matrix.trace
  have H(a b:Fin D):
      (∑c,∑d,R a b*S c d*
       ((if odd then -1 else 1)*colorPair pair 0 0 a c*colorPair pair 1 1 b d+
        colorPair pair 0 1 a d*colorPair pair 1 0 b c))
      =R a b*S b a*(pair 0 1*pair 1 0):=by
    have Q(c d:Fin D):R a b*S c d*
       ((if odd then -1 else 1)*colorPair pair 0 0 a c*colorPair pair 1 1 b d+
        colorPair pair 0 1 a d*colorPair pair 1 0 b c)=
       if b=c then (if a=d then R a b*S c d*(pair 0 1*pair 1 0) else 0) else 0:=by
      by_cases hc:b=c <;>by_cases hd:a=d <;>simp [colorPair,h00,h11,hc,hd]
    simp_rw [Q]
    have J(c:Fin D):(∑d:Fin D,if b=c then (if a=d then R a b*S c d*(pair 0 1*pair 1 0) else 0) else 0)=
        if b=c then R a b*S c a*(pair 0 1*pair 1 0) else 0:=by
      by_cases h:b=c <;>simp [h,sum_ite_eq]
    simp_rw [J];simp
  calc _=(∑a:Fin D,∑b:Fin D,R a b*S b a*(pair 0 1*pair 1 0)):=by
         apply sum_congr rfl;intro a _
         apply sum_congr rfl;intro b _;exact H a b
       _=(pair 0 1*pair 1 0)*(∑a:Fin D,∑b:Fin D,R a b*S b a):=by
         rw [mul_sum];apply sum_congr rfl;intro a _
         rw [mul_sum];apply sum_congr rfl;intro b _;ring
       _=_:=by congr 1
theorem central_gauge_cancel {D:ℕ}(R S:Matrix (Fin D) (Fin D) ℝ):
 gaugeWick eps false R S= -Matrix.trace (R*S) ∧
 gaugeWick geps true R S=Matrix.trace (R*S) ∧
 gaugeWick eps false R S+gaugeWick geps true R S=0:=by
  rw [actual_gauge_trace eps false (by norm_num [eps]) (by norm_num [eps]),
      actual_gauge_trace geps true (by norm_num [geps]) (by norm_num [geps])]
  norm_num [eps,geps]
theorem finite_colour (N:ℕ)(H:0<N):
 virasoroCentral (adjointDim N)= -3*((N:ℝ)^2-1) ∧
 doubleWick (D:=adjointDim N) .E .F= -((N:ℝ)^2-1)/2 ∧
 virasoroCentral (adjointDim N)=6*doubleWick (D:=adjointDim N) .E .F ∧
 virasoroCentral (adjointDim N)= -12*(fromR_C (adjointDim N):ℝ):=by
  have D:(adjointDim N:ℝ)+1=(N:ℝ)^2:=by exact_mod_cast actual_adjoint_rank N H
  have C:(fromR_C (adjointDim N):ℝ)=((N:ℝ)^2-1)/4:=by exact_mod_cast (exact_su_colour_factor N H).2
  rw [actual_central,(root_level (adjointDim N)).1,C]
  constructor;· linarith
  constructor;· linarith
  constructor;· ring
  linarith
#print axioms central_gauge_cancel
#print axioms finite_colour
end AdS5CFT4.SUSY.Schur
