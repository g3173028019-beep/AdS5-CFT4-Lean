import AdS5CFT4.Gauge.JPLeadingEinstein
/-! Actual Lorentz-sign contraction of the full diagonal Riemann
operator. Its transverse (x1,x2) sectional square cannot be hidden
by negative Lorentz terms; the frozen metric has only sectional
components and all their full contractions are positive. -/
noncomputable section
namespace AdS5CFT4.Gauge.JP
open Real Finset Filter Set
open scoped BigOperators Topology
def kretsch(q dq:Rates):ℝ:=∑a:I,∑b:I,∑c:I,∑d:I,sign a*sign b*sign c*sign d*(diagCurv q dq a b c d)^2
theorem sign_four(a:I):sign a^4=1:=by
  have E:sign a^2=1:=by rw [pow_two,sign_sq]
  rw [show (4:ℕ)=2*2 by decide,pow_mul,E,one_pow]
theorem section_norm(q dq:Rates)(a b:I):
    (∑c:I,∑d:I,sign a*sign b*sign c*sign d*(diagCurv q dq a b c d)^2)=2*(sectionK q dq a b)^2:=by
  by_cases H:a=b
  · subst b
    cases a <;>simp [diagCurv,sectionK,AdS5CFT4.Localization.BlackStringCartan.sectionK,
      AdS5CFT4.Localization.BlackStringCartan.diagonal]
  · have E:∀c d:I,sign a*sign b*sign c*sign d*(diagCurv q dq a b c d)^2=
        (if a=c ∧ b=d then (sectionK q dq a b)^2 else 0)+
        (if a=d ∧ b=c then (sectionK q dq a b)^2 else 0):=by
      intro c d
      by_cases A:a=c∧b=d
      · obtain ⟨ha,hb⟩:=A
        subst c;subst d
        simp [diagCurv,AdS5CFT4.Localization.BlackStringCartan.diagonal,H,Ne.symm H]
        ring_nf
        rw [sign_four a,sign_four b]
        ring
      · by_cases B:a=d∧b=c
        · obtain ⟨ha,hb⟩:=B
          subst d;subst c
          simp [diagCurv,AdS5CFT4.Localization.BlackStringCartan.diagonal,H,Ne.symm H]
          ring_nf
          rw [sign_four a,sign_four b]
          ring
        · simp [diagCurv,AdS5CFT4.Localization.BlackStringCartan.diagonal,A,B]
    simp_rw [E,Finset.sum_add_distrib,ite_and]
    simp
    ring
theorem actual_contraction(q dq:Rates):kretsch q dq=2*(∑a:I,∑b:I,(sectionK q dq a b)^2):=by
  unfold kretsch
  simp_rw [section_norm,←Finset.mul_sum]
def physicalInvariant(s x:ℝ):ℝ:=
  ∑a:I,∑b:I,∑c:I,∑d:I,sign a*sign b*sign c*sign d*(actualRiemann s x a b c d)^2
theorem physical_squares {s x:ℝ}(xp:0<x)(x1:x<1):
    physicalInvariant s x=2*(∑a:I,∑b:I,(sectionK (H s x) (DH s x) a b)^2):=by
  unfold physicalInvariant
  simp_rw [metric_riemann xp x1]
  exact actual_contraction _ _
theorem transverse_lower {s x:ℝ}(xp:0<x)(x1:x<1):
    2*(H s x 2)^4≤physicalInvariant s x:=by
  rw [physical_squares xp x1]
  have S:(H s x 2)^4=(sectionK (H s x) (DH s x) (some (2:Fin 4)) (some (3:Fin 4)))^2:=by
    have E:H s x 2=H s x 3:=by rfl
    unfold sectionK AdS5CFT4.Localization.BlackStringCartan.sectionK
    norm_num
    rw [←E]
    ring
  rw [S]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let K:I→I→ℝ:=fun a b=>(sectionK (H s x) (DH s x) a b)^2
  change K (some 2) (some 3)≤∑a:I,∑b:I,K a b
  have X:K (some 2) (some 3)≤∑b:I,K (some 2) b:=
    Finset.single_le_sum (f:=fun b:I=>K (some 2) b) (fun j _=>sq_nonneg _) (mem_univ (some 3:I))
  have Y:(∑b:I,K (some 2) b)≤∑a:I,∑b:I,K a b:=
    Finset.single_le_sum (f:=fun a:I=>∑b:I,K a b) (fun a _=>Finset.sum_nonneg (fun j _=>sq_nonneg _)) (mem_univ (some 2:I))
  exact X.trans Y

#print axioms physical_squares
#print axioms transverse_lower
end AdS5CFT4.Gauge.JP
