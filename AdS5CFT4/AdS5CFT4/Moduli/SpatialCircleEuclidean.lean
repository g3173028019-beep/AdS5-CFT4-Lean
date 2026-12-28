import AdS5CFT4.Moduli.SpatialCircleCigar
/-! The two competing neutral Euclidean fillings have the same local
metric but a different contractible cycle. Local Euclidean Einstein
equation verified independently using common signed diagonal-cigar
curvature formula, not obtained by asserting a Lorentzian sign flip
leaves arbitrary curvature unchanged. A genuine derivative and
coordinate Ricci contraction under this specified ansatz. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle
open Real Set Filter Matrix
open scoped Topology BigOperators
open AdS5CFT4.SUSY.SpatialSoliton (Ix rd δ Γ DΓ Ric baseR flatR)

def eDiag(L H r:ℝ)(i:Ix):ℝ:=DiagonalRadial.cigarG 1 L r (F L H r) i
def eD(L H r:ℝ)(i:Ix):ℝ:=DiagonalRadial.cigarD 1 L r (F L H r) (FD L H r) i
def eDD(L H r:ℝ)(i:Ix):ℝ:=DiagonalRadial.cigarDD 1 L r (F L H r) (FD L H r) (FDD L H r) i

theorem euclid_lorentz_sign (L H r:ℝ)(i:Ix):
    eDiag L H r i=(if i=0 then -metricDiag L H r i else metricDiag L H r i) ∧
    eD L H r i=(if i=0 then -metricD L H r i else metricD L H r i) ∧
    eDD L H r i=(if i=0 then -metricDD L H r i else metricDD L H r i):=by
  fin_cases i <;>
    simp [eDiag,eD,eDD,metricDiag,metricD,metricDD,DiagonalRadial.cigarG,
      DiagonalRadial.cigarD,DiagonalRadial.cigarDD,
      AdS5CFT4.SUSY.SpatialSoliton.gDiag,AdS5CFT4.SUSY.SpatialSoliton.dgDiag,
      AdS5CFT4.SUSY.SpatialSoliton.ddgDiag] <;> ring <;> simp

theorem actual_euclid_first {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(i:Ix):
    HasDerivAt (fun t:ℝ=>eDiag L H t i) (eD L H r i) r:=by
  simp_rw [(euclid_lorentz_sign L H _ i).1,(euclid_lorentz_sign L H r i).2.1]
  split_ifs
  · exact (actual_metric_first lp hp hr i).neg
  · exact actual_metric_first lp hp hr i

theorem actual_euclid_second {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(i:Ix):
    HasDerivAt (fun t:ℝ=>eD L H t i) (eDD L H r i) r:=by
  simp_rw [(euclid_lorentz_sign L H _ i).2.1,(euclid_lorentz_sign L H r i).2.2]
  split_ifs
  · exact (actual_metric_second lp hp hr i).neg
  · exact actual_metric_second lp hp hr i

theorem eDiag_nonzero {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(i:Ix):eDiag L H r i≠0:=
  DiagonalRadial.cigarG_nonzero one_ne_zero lp (hp.trans hr) (lapse_pos lp hp hr) i

theorem actual_euclid_connection {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(a b c:Ix):
    HasDerivAt (fun t:ℝ=>Γ (eDiag L H t) (eD L H t) a b c)
      (DΓ (eDiag L H r) (eD L H r) (eDD L H r) a b c) r:=by
  have Da:=actual_euclid_second lp hp hr a
  have Db:=actual_euclid_second lp hp hr b
  have Dg:=actual_euclid_first lp hp hr a
  have gn:=eDiag_nonzero lp hp hr a
  have h:=(((Da.const_mul (δ a c*δ b rd)).add (Da.const_mul (δ a b*δ c rd))).sub
    (Db.const_mul (δ b c*δ a rd))).div (Dg.const_mul 2)
    (mul_ne_zero (by norm_num) gn)
  convert h using 1
  · funext t;rfl
  · unfold DΓ
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    field_simp [gn] <;>ring

def eRicci(L H r:ℝ)(i j:Ix):ℝ:=Ric (eDiag L H r) (eD L H r) (eDD L H r) i j

def eMetric(L H r:ℝ):Matrix Ix Ix ℝ:=Matrix.diagonal (eDiag L H r)

def eInverse(L H r:ℝ):Matrix Ix Ix ℝ:=Matrix.diagonal (fun i=>(eDiag L H r i)⁻¹)

theorem euclid_inverse {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r):
    eInverse L H r*eMetric L H r=1:=by
  rw [eInverse,eMetric,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h:i=j
  · subst j; simp [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,eDiag_nonzero lp hp hr]
  · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

theorem euclid_Einstein {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(i j:Ix):
    eRicci L H r i j=(-4/L^2)*eMetric L H r i j:=by
  unfold eRicci
  unfold eDiag eD eDD
  rw [DiagonalRadial.cigar_read one_ne_zero lp (hp.trans hr) (lapse_pos lp hp hr)]
  by_cases e:i=j
  · subst j
    simp only [if_true,eMetric,Matrix.diagonal_apply_eq,eDiag]
    rw [base_coefficient lp (hp.trans hr),flat_coefficient lp (hp.trans hr)]
    simp <;> ring
  · simp [e,eMetric,Matrix.diagonal_apply_ne _ e]

def eScalar(L H r:ℝ):ℝ:=∑i:Ix,∑j:Ix,eInverse L H r i j*eRicci L H r j i

theorem euclid_scalar {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r):
    eScalar L H r= -20/L^2:=by
  unfold eScalar
  simp_rw [euclid_Einstein lp hp hr,eInverse,eMetric,Matrix.diagonal_apply]
  simp only [mul_ite,ite_mul,zero_mul,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_pos]
  have h (i:Ix):(eDiag L H r i)⁻¹*(-4/L^2*eDiag L H r i)= -4/L^2:=by
    field_simp [eDiag_nonzero lp hp hr i] <;> ring
  simp [h]
  ring

theorem actual_volume {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r):
    sqrt (eMetric L H r).det=(r/L)^3:=by
  have fp:=lapse_pos lp hp hr
  rw [eMetric,det_diagonal]
  norm_num [Fin.prod_univ_succ,eDiag,DiagonalRadial.cigarG]
  have h:r^2/L^2*(r^2/L^2*(r^2/L^2*(F L H r*(F L H r)⁻¹)))=((r/L)^3)^2:=by
    field_simp [fp.ne'] <;> ring
  rw [h,Real.sqrt_sq (pow_nonneg (div_nonneg (hp.trans hr).le lp.le) _)]

#print axioms actual_euclid_connection
#print axioms euclid_Einstein
#print axioms euclid_scalar
#print axioms actual_volume
end AdS5CFT4.Moduli.SpatialCircle
