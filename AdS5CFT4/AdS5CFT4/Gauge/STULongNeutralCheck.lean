import AdS5CFT4.Gauge.STULongUVGlobalPhysical
/-! Actual neutral specialization of the original coupled
operator at s=2,k=4,h=L=1, solely for a concrete nondegenerate
test frequency. We do not infer unequal-charge nondegeneracy
from this specialization without parameter control. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
def nBlack(t:ℂ):ℂ:=1-t^4
def nDen(t:ℂ):ℂ:=15-4*t^4
def nAlpha(t:ℂ):ℂ:=6+4*t^4/nBlack t
def nJ(t:ℂ):HorCoeff where
  A:=nBlack t
  C:=1
  D:=1/nBlack t
  α:=nAlpha t
  γ:=6
  Bp:=1
  xp:=fun _=>0
  q:=fun _=>0
  Y0:=fun _=>1
  U0:=fun _=>4
  ell:=nAlpha t-1
  ellq:=fun _=>nAlpha t-5
theorem neutral_horizon_mass:horizonM (0:Charge) 1=1:=by
  norm_num [horizonM,P,Moduli.STU.B,Fin.prod_univ_three]
theorem neutral_uv_coeff(t:ℝ)(F:nBlack (t:ℂ)≠0):physicalUV (0:Charge) 1 t=nJ (t:ℂ):=by
  unfold physicalUV nJ
  simp only [aUV,pUV,bUV,Pi.zero_apply,zero_mul,zero_add,add_zero,one_mul,zero_sub,cUV,pairUV,
    αUV,γUV,nBlack,nAlpha,Real.sqrt_zero]
  norm_num
  push_cast
  have FN:(1-(t:ℂ)^4)≠0:=F
  constructor
  · field_simp [FN] <;>ring
  · funext i
    field_simp [FN] <;>ring
def nMetric(t:ℂ)(a:State15):TripleC:=
  uvHatMetric (nJ t) (4*t^2/nBlack t) 0 t 2 4 a
def nRHS(t:ℂ)(a:State15):State15:=uvHatWithD (nJ t) t 2 4 a (nMetric t a)
theorem neutral_uv_rhs(t:ℝ)(F:nBlack (t:ℂ)≠0)(a:State15):
    physicalUVRHS (0:Charge) 1 2 4 t a=nRHS (t:ℂ) a:=by
  unfold physicalUVRHS nRHS nMetric
  rw [neutral_horizon_mass,neutral_uv_coeff t F,uv_hat_with_d_read]
  have A:(aHatUV (0:Charge) 1 t:ℂ)=4*(t:ℂ)^2/nBlack (t:ℂ):=by
    simp [aHatUV,qSum,qPair,qTriple,aUV,pUV,bUV,nBlack]
    <;>push_cast <;>ring
  have G:(gHatUV (0:Charge) t:ℂ)=0:=by simp [gHatUV,qSum,qPair,qTriple]
  rw [A,G]
theorem neutral_black_pos{t:ℝ}(tp:0<t)(tl:t<1):0<1-t^4:=by
  have T:t^4<t^0:=pow_lt_pow_right_of_lt_one₀ tp tl (by norm_num)
  simpa using T
theorem neutral_den_pos{t:ℝ}(tp:0<t)(tl:t<1):0<15-4*t^4:=by nlinarith [neutral_black_pos tp tl]
theorem neutral_notzero{t:ℝ}(tp:0<t)(tl:t<1):nBlack (t:ℂ)≠0∧nDen (t:ℂ)≠0:=by
  constructor
  · unfold nBlack;exact_mod_cast (neutral_black_pos tp tl).ne'
  · unfold nDen;exact_mod_cast (neutral_den_pos tp tl).ne'
theorem neutral_uv_ode(u:ℝ→State15)
    (J:∀r:ℝ,1<r→HasDerivAt u (physSlope (0:Charge) 1 (fun i=>le_rfl) 2 4 (r,u r)) r):
    ∀t∈Set.Ioo (0:ℝ) 1,HasDerivAt (uvPhysicalState u)
      ((t⁻¹:ℝ) • nRHS (t:ℂ) (uvPhysicalState u t)) t:=by
  intro t ht
  have hp:(0:ℝ)<1:=by norm_num
  have qp:∀i:N,0≤(0:Charge) i:=fun _=>le_rfl
  have temp:0<2+STUTensor.s1 (0:Charge) 1-STUTensor.s3 (0:Charge) 1:=by
    norm_num [STUTensor.s1,STUTensor.s3,STUTensor.a]
  have hs:(0:ℝ)<(2:ℂ).re:=by norm_num
  have hk:(4:ℝ)≠0:=by norm_num
  have T:1<1/t:=(lt_one_div hp ht.1).mpr (by simpa using ht.2)
  have E:=actual_global_uv_ode hp qp temp hs hk u J t ⟨ht.1,by simpa using ht.2⟩
  rw [actual_uv_operator_ext hp ht.1 T qp temp hs hk] at E
  have H:physicalUVRHS (0:Charge) 1 2 ((4:ℝ):ℂ) t (uvPhysicalState u t)=nRHS (t:ℂ) (uvPhysicalState u t):=by
    simpa using neutral_uv_rhs t (neutral_notzero ht.1 ht.2).1 (uvPhysicalState u t)
  rw [H] at E
  exact E
#print axioms neutral_uv_rhs
#print axioms neutral_uv_ode
end AdS5CFT4.Gauge.STULongDual
