import AdS5CFT4.Gauge.KasnerBoundary
/-! Genuine full contraction of the Lorentz-sign curvature squared
from the diagonal sectional operator. The Kasner contribution is a
sum of positive squares even though the metric is Lorentzian. -/
noncomputable section
namespace AdS5CFT4.Gauge.Kasner
open Real Finset
open scoped BigOperators
def kretsch(q ρ:ℝ)(Ps:Fin 3→ℝ):ℝ:=
  ∑a:I,∑b:I,∑c:I,∑d:I,sign a*sign b*sign c*sign d*(lowered q ρ Ps a b c d)^2
theorem section_norm (q ρ:ℝ)(Ps:Fin 3→ℝ)(a b:I):
    (∑c:I,∑d:I,sign a*sign b*sign c*sign d*(lowered q ρ Ps a b c d)^2)=
      2*(sectional q ρ Ps a b)^2:=by
  simp_rw [actual_full_curvature]
  by_cases H:a=b
  · subst b;simp [diagCurv,sectional]
  · have W(a:I):sign a^4=1:=by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,sign_sq,one_pow]
    have E:∀ c d:I,sign a*sign b*sign c*sign d*(diagCurv q ρ Ps a b c d)^2=
        (if a=c ∧ b=d then (sectional q ρ Ps a b)^2 else 0)+
        (if a=d ∧ b=c then (sectional q ρ Ps a b)^2 else 0):=by
      intro c d
      by_cases A:a=c∧b=d
      · obtain ⟨ha,hb⟩:=A
        subst c;subst d
        simp [diagCurv,H,Ne.symm H]
        ring_nf
        rw [W a,W b]
        ring
      · by_cases B:a=d∧b=c
        · obtain ⟨ha,hb⟩:=B
          subst d;subst c
          simp [diagCurv,H,Ne.symm H]
          ring_nf
          rw [W a,W b]
          ring
        · simp [diagCurv,A,B]
    simp_rw [E,Finset.sum_add_distrib,ite_and]
    simp
    ring
theorem actual_contraction(q ρ:ℝ)(Ps:Fin 3→ℝ):
    kretsch q ρ Ps=2*∑a:I,∑b:I,(sectional q ρ Ps a b)^2:=by
  unfold kretsch
  simp_rw [section_norm,←Finset.mul_sum]
def kasnerSquare(p:Fin 3→ℝ):ℝ:=
  4*((p 0*(p 0-1))^2+(p 1*(p 1-1))^2+(p 2*(p 2-1))^2+
    (p 0*p 1)^2+(p 0*p 2)^2+(p 1*p 2)^2)
theorem kasner_sq_nonneg(p:Fin 3→ℝ):0≤kasnerSquare p:=by unfold kasnerSquare;positivity
theorem exact_kretsch {p:Fin 3→ℝ}(h:Condition p)(q ρ:ℝ):
    kretsch q ρ (fun i=>p i*ρ)=40*q^4+ρ^4*kasnerSquare p:=by
  rw [actual_contraction]
  unfold kasnerSquare
  norm_num [Fintype.sum_option,Fin.sum_univ_three,sectional,extra]
  have A:=h.1
  have B:=h.2
  norm_num [Fin.sum_univ_three] at A B
  have C:2*(p 0*p 1+p 0*p 2+p 1*p 2)=0:=by
    calc
      _=(p 0+p 1+p 2)^2-(p 0^2+p 1^2+p 2^2):=by ring
      _=0:=by rw [A,B];ring
  linear_combination -8*q^2*ρ^2*(B-A)-4*q^2*ρ^2*C
theorem original_bulk_K {L t z:ℝ}(lp:0<L)(tp:0<t)(zp:0<z){p:Fin 3→ℝ}(h:Condition p):
    (∑a:I,∑b:I,∑c:I,∑d:I,sign a*sign b*sign c*sign d*(physicalCurv L p t z a b c d)^2)=
      40/L^4+(z/L)^4*kasnerSquare p/t^4:=by
  simp_rw [original_curvature lp tp zp]
  change kretsch (q L) (rho L t z) (P L p t z)=_
  unfold P
  rw [exact_kretsch h]
  unfold q rho
  field_simp [lp.ne',tp.ne'] <;>ring
theorem original_boundary_K {t:ℝ}(tp:0<t){p:Fin 3→ℝ}(h:Condition p):
    (∑a:I,∑b:I,∑c:I,∑d:I,sign a*sign b*sign c*sign d*(boundaryCurv p t a b c d)^2)=
      kasnerSquare p/t^4:=by
  simp_rw [original_boundary_curvature tp]
  change kretsch 0 (1/t) (bP p t)=_
  have P:bP p t=(fun i=>p i*(1/t)):=by funext i;unfold bP;ring
  rw [P,exact_kretsch h]
  ring
theorem nonflat_positive {p:Fin 3→ℝ}(h:∃i,p i*(p i-1)≠0):
    0<kasnerSquare p:=by
  obtain ⟨i,H⟩:=h
  unfold kasnerSquare
  fin_cases i
  · have P:0<(p 0*(p 0-1))^2:=sq_pos_of_ne_zero H
    positivity
  · have P:0<(p 1*(p 1-1))^2:=sq_pos_of_ne_zero H
    positivity
  · have P:0<(p 2*(p 2-1))^2:=sq_pos_of_ne_zero H
    positivity
#print axioms actual_contraction
#print axioms original_bulk_K
#print axioms original_boundary_K
end AdS5CFT4.Gauge.Kasner
