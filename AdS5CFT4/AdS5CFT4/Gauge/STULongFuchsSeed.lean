import AdS5CFT4.Gauge.STULongFuchsNonresonance
import AdS5CFT4.Gauge.STULongFuchsBGForces
/-! Actual six independent regular horizon values. The physical
background scalar equations are used in the third metric
constraint; this cancellation ensures that the normalized
static tt amplitude U has U(0)=0, as required for regular EF
metric reconstruction. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset Matrix
open scoped BigOperators
def seedMatter(ν:ℂ)(a:Fin 6→ℂ):State15:=
  ![0,0,0,a 0,ν*a 0,a 1,ν*a 1,a 2,ν*a 2,a 3,ν*a 3,
    a 4,ν*a 4,a 5,ν*a 5]
def seedB(J:HorCoeff)(a:Fin 6→ℂ):ℂ:=12*J.Bp*a 0+J.xp 0*a 1+J.xp 1*a 2+J.xp 2*(-a 1-a 2)
def seedQ(J:HorCoeff)(a:Fin 6→ℂ):ℂ:=J.Y0 0*J.q 0*a 3+J.Y0 1*J.q 1*a 4+J.Y0 2*J.q 2*a 5
def seedV(J:HorCoeff)(s ν:ℂ)(a:Fin 6→ℂ):ℂ:= -J.A*ν*seedQ J a/(s*(ν+1))
def seedW(J:HorCoeff)(s p ν:ℂ)(a:Fin 6→ℂ):ℂ:=
  (p*ν*seedV J s ν a/J.C-s*seedB J a)/(s*(ν+1/2))
def horizonSeed(J:HorCoeff)(s p ν:ℂ)(a:Fin 6→ℂ):State15:=
  ![0,seedV J s ν a,seedW J s p ν a,a 0,ν*a 0,a 1,ν*a 1,a 2,ν*a 2,
    a 3,ν*a 3,a 4,ν*a 4,a 5,ν*a 5]
theorem seed_values(J:HorCoeff)(s p ν:ℂ)(a:Fin 6→ℂ)(i:Fin 6):
    horizonSeed J s p ν a (valIndex i)=a i∧horizonSeed J s p ν a (velIndex i)=ν*a i:=by
  fin_cases i <;>norm_num [horizonSeed,valIndex,velIndex]
theorem horMatter_seed(J:HorCoeff)(s k ν:ℂ)(a:Fin 6→ℂ)
    (BG:J.Bp=J.D*horBgBForce J)(XG:∀i:N,J.xp i=J.D*horBgXForce J i):
    horMatterAtH J (stateFields s k (horizonSeed J s (Complex.I*k) ν a))=
      ![s*seedB J a,ν*seedQ J a,2*(ν-1)*seedB J a-2*J.D*(Complex.I*k)*seedQ J a/J.C]:=by
  funext i
  fin_cases i
  · norm_num [horMatterAtH,stateFields,horizonSeed,seedB,Fin.sum_univ_three]
    ring
  · norm_num [horMatterAtH,stateFields,horizonSeed,seedQ,Fin.sum_univ_three]
    ring
  · have X0:=XG 0;have X1:=XG 1;have X2:=XG 2
    norm_num [horBgBForce,horBgXForce,projectC,Fin.sum_univ_three] at BG X0 X1 X2
    norm_num [horMatterAtH,horUForce,horQForce,stateFields,horizonSeed,seedB,seedQ,mom,Fin.sum_univ_three]
    linear_combination 24*a 0*BG+2*a 1*X0+2*a 2*X1+2*(-a 1-a 2)*X2
theorem seed_metric_solution(J:HorCoeff)(s p ν:ℂ)(a:Fin 6→ℂ)
    (na:J.A≠0)(nc:J.C≠0)(ns:s≠0)(n1:ν+1≠0)(nh:ν+1/2≠0)(F:J.D*s^2/J.A=ν^2):
    shiftMetric J s p ν *ᵥ metVec (horizonSeed J s p ν a)=
      ![s*seedB J a,ν*seedQ J a,2*(ν-1)*seedB J a-2*J.D*p*seedQ J a/J.C]:=by
  have nh2:1+ν*2≠0:=by intro H;apply nh;linear_combination H/2
  have RR:J.D*s^2=ν^2*J.A:=(div_eq_iff na).mp F
  funext i;fin_cases i
  · norm_num [shiftMetric,Matrix.mulVec,dotProduct,metVec,horizonSeed,seedV,seedW,Fin.sum_univ_three]
    field_simp [na,nc,ns,n1,nh,nh2] <;>ring_nf <;>field_simp [nh2] <;>ring
  · norm_num [shiftMetric,Matrix.mulVec,dotProduct,metVec,horizonSeed,seedV,seedW,Fin.sum_univ_three]
    field_simp [na,nc,ns,n1,nh,nh2] <;>ring_nf <;>field_simp [nh2] <;>ring
  · norm_num [shiftMetric,Matrix.mulVec,dotProduct,metVec,horizonSeed,seedV,seedW,Fin.sum_univ_three]
    -- Use the exact physical indicial relation before the algebraic solve.
    have S:J.D=ν^2*J.A/s^2:=(eq_div_iff (pow_ne_zero 2 ns)).mpr RR
    -- D also appears in the independently defined forces only via
    -- fixed seedB/seedQ (they use Bp,xp,q,Y0); keep them opaque.
    generalize seedB J a=B0
    generalize seedQ J a=Q0
    rw [S]
    field_simp [na,nc,ns,n1,nh,nh2] <;>ring_nf <;>field_simp [nh2] <;>ring
theorem horizon_seed_solves(J:HorCoeff)(s k ν:ℂ)(a:Fin 6→ℂ)
    (na:J.A≠0)(nc:J.C≠0)(nd:horDet J s (Complex.I*k)≠0)(ns:s≠0)(n1:ν+1≠0)(nh:ν+1/2≠0)
    (E:J.α=1)(EL:J.ell=1)(EQ:∀i:N,J.ellq i=1)(F:J.D*s^2/J.A=ν^2)
    (BG:J.Bp=J.D*horBgBForce J)(XG:∀i:N,J.xp i=J.D*horBgXForce J i):
    horRHS J 0 s k ν (horizonSeed J s (Complex.I*k) ν a)=0:=by
  let z:=horizonSeed J s (Complex.I*k) ν a
  have M:=seed_metric_solution J s (Complex.I*k) ν a na nc ns n1 nh F
  rw [←horMatter_seed J s k ν a BG XG] at M
  have R:horRHS J 0 s k ν z 0=0∧horRHS J 0 s k ν z 1=0∧horRHS J 0 s k ν z 2=0:=by
    have H:=(hor_metric_eigen_iff J s k ν 0 z na nc nd E).mpr (by simpa only [add_zero] using M)
    simpa using H
  have P(i:Fin 6):horRHS J 0 s k ν z (valIndex i)=0∧horRHS J 0 s k ν z (velIndex i)=0:=by
    have H:=indicial_matter_pair J s k ν EL EQ F z i
    have Q:=seed_values J s (Complex.I*k) ν a i
    change z (valIndex i)=a i∧z (velIndex i)=ν*a i at Q
    rw [Q.1,Q.2] at H
    exact ⟨H.1.trans (by ring),H.2.trans (by ring)⟩
  funext i;fin_cases i
  · exact R.1
  · exact R.2.1
  · exact R.2.2
  · exact (P 0).1
  · exact (P 0).2
  · exact (P 1).1
  · exact (P 1).2
  · exact (P 2).1
  · exact (P 2).2
  · exact (P 3).1
  · exact (P 3).2
  · exact (P 4).1
  · exact (P 4).2
  · exact (P 5).1
  · exact (P 5).2
#print axioms horMatter_seed
#print axioms horizon_seed_solves
end AdS5CFT4.Gauge.STULongDual
