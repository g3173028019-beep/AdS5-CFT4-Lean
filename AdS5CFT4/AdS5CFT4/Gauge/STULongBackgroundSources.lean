import AdS5CFT4.Gauge.STULongReducedBackground
import AdS5CFT4.Gauge.STULongRadialKernels
import AdS5CFT4.Moduli.STUScalarEquations
/-! Physical background source and scalar equations in the
same rational longitudinal frame. No need to assume the reduced
Einstein background residual vanishes in linear Bianchi closure. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
theorem totalU_actual{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    totalU (actualMatter Q M r)=4*bsum Q r/pPoly Q r:=by
  unfold totalU actualMatter
  dsimp only
  simp_rw [(actual_weights_rational Q rp qp _).2]
  unfold uRat bsum
  norm_num [Fin.sum_univ_three] <;>ring
theorem q_square_actual{Q:Charge}{M r:ℝ}(mp:0≤M)(qp:∀i,0≤Q i)(i:N):
    (actualMatter Q M r).q i^2=4*M*Q i:=by
  dsimp [actualMatter]
  rw [mul_pow,sq_sqrt (mul_nonneg mp (qp i))];norm_num <;>ring
theorem chargeSquare_actual{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(mp:0≤M):
    axionChargeSquare (actualMatter Q M r)=2*M*qs Q r:=by
  have E (i:N):Y (actualMatter Q M r).B ((actualMatter Q M r).x i) *(actualMatter Q M r).q i^2/2
       =2*M*(Q i*(w Q r i)^2):=by
    rw [q_square_actual mp qp i]
    change Y (bRat Q r) (xRat Q r i)*(4*M*Q i)/2=_
    rw [(actual_weights_rational Q rp qp i).1]
    unfold yRat w;ring
  unfold axionChargeSquare qs
  simp_rw [E]
  simp only [Fin.sum_univ_three];ring
theorem kinetic_actual(Q:Charge)(M r:ℝ):
    6*(actualMatter Q M r).Bp^2+(∑i:N,(actualMatter Q M r).xp i^2)/2=2*r^2*c2 Q r:=by
  dsimp [actualMatter]
  norm_num [Fin.sum_univ_three]
  rw [scalar_trace]
  unfold WD;ring
theorem base_src_rr_full(G:Base)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert):
    radStress G W P V0 0 1 1=6*P.Bp^2+(∑i:N,P.xp i^2)/2-G.D*totalU P:=by
  rw [radStress,actual_coord_stress]
  norm_num [radialBg,radialPert,er,eZ,totalU,staticG,Fin.sum_univ_three] <;>ring
def physicalBaseRational(Q:Charge)(M r:ℝ)(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r):Base:=
  rationalBase Q M r rp qp ap
theorem actual_reduced_background_diagonal{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r)(mp:0≤M)(W:Pert)(V0:RadialMatterPert):
    let G:=rationalBase Q M r rp qp ap
    let B:=physicalBGJet Q M r
    let P:=actualMatter Q M r
    baseRic G B 0 0=radStress G W P V0 0 0 0∧
    baseRic G B 1 1=radStress G W P V0 0 1 1∧
    baseRic G B 2 2=radStress G W P V0 0 2 2:=by
  dsimp only
  rw [actual_base_Rtt,actual_base_Rrr,actual_base_Rzz,rational_Rtt Q rp qp ap,rational_Rrr Q rp qp ap,rational_Rzz Q rp qp ap,
    base_src_tt,base_src_rr_full,base_src_zz,totalU_actual rp qp,kinetic_actual,chargeSquare_actual rp qp mp]
  dsimp [rationalBase,dRat]
  refine ⟨?_,?_,?_⟩ <;>field_simp [ap.ne',(Ppos rp qp).ne'] <;>ring
theorem actual_reduced_background_offdiag(G:Base)(B:BgJet)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert)(a c:N)(hn:a≠c):
    baseRic G B a c=radStress G W P V0 0 a c:=by
  fin_cases a <;>fin_cases c <;>norm_num at hn
  all_goals
    rw [radStress,actual_coord_stress]
    norm_num [radialBg,radialPert,er,eZ,staticG]
    simp [baseRic,ric3,secondChristoffel,christoffel,bgFirst,bgSecond,er,diag3,staticJ,Fin.sum_univ_three]
theorem actual_reduced_background_zero{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r)(mp:0≤M)(W:Pert)(V0:RadialMatterPert)(a c:N):
    baseRic (rationalBase Q M r rp qp ap) (physicalBGJet Q M r) a c=
    radStress (rationalBase Q M r rp qp ap) W (actualMatter Q M r) V0 0 a c:=by
  by_cases H:a=c
  · subst c
    have E:=actual_reduced_background_diagonal rp qp ap mp W V0
    fin_cases a
    · exact E.1
    · exact E.2.1
    · exact E.2.2
  · exact actual_reduced_background_offdiag _ _ _ _ _ _ _ H
#print axioms actual_reduced_background_zero
end AdS5CFT4.Gauge.STULongDual
