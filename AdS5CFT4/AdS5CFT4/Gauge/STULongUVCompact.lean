import AdS5CFT4.Gauge.STULongRadialKernels
import AdS5CFT4.Gauge.STULongConstraintPositive
import AdS5CFT4.Gauge.STULongRationalJets
/-! True UV compactification of the physical unequal-charge
longitudinal ODE coefficients, inverse radius t=1/r. Polynomial
identities exhibit the actual indicial terms before any boundary
series is postulated. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU
def bUV(Q:Charge)(t:ℝ)(i:N):ℝ:=1+Q i*t^2
def pUV(Q:Charge)(t:ℝ):ℝ:=bUV Q t 0*bUV Q t 1*bUV Q t 2
def aUV(Q:Charge)(M t:ℝ):ℝ:=pUV Q t-M*t^4
def pairUV(Q:Charge)(t:ℝ):ℝ:=bUV Q t 0*bUV Q t 1+bUV Q t 0*bUV Q t 2+bUV Q t 1*bUV Q t 2
def cUV(Q:Charge)(t:ℝ):ℝ:=1/bUV Q t 0+1/bUV Q t 1+1/bUV Q t 2
theorem actual_bUV(Q:Charge){r:ℝ}(rp:0<r)(i:N):bPoly Q r i=r^2*bUV Q (1/r) i:=by
  unfold bPoly Moduli.STU.B bUV
  field_simp [rp.ne'] <;>ring
theorem actual_pUV(Q:Charge){r:ℝ}(rp:0<r):pPoly Q r=r^6*pUV Q (1/r):=by
  change bPoly Q r 0*bPoly Q r 1*bPoly Q r 2=r^6*pUV Q (1/r)
  rw [actual_bUV Q rp 0,actual_bUV Q rp 1,actual_bUV Q rp 2];unfold pUV;ring
theorem actual_aUV(Q:Charge)(M:ℝ){r:ℝ}(rp:0<r):aPoly Q M r=r^6*aUV Q M (1/r):=by
  unfold aPoly Moduli.STU.D aUV
  rw [show Moduli.STU.P Q r=pPoly Q r by rfl,actual_pUV Q rp]
  field_simp [rp.ne'] <;>ring
theorem actual_scaled_metric(Q:Charge){M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r):
    let t:=1/r
    aPoly Q M r/r^6=aUV Q M t∧pPoly Q r/r^6=pUV Q t∧
    dRat Q M r/r^2=pUV Q t/aUV Q M t∧rhoRat Q r/r^7=pUV Q t:=by
  have A:=actual_aUV Q M rp
  have C:=actual_pUV Q rp
  have apUV:0<aUV Q M (1/r):=by rw [A] at ap;exact pos_of_mul_pos_right ap (by positivity)
  dsimp only
  rw [A,C]
  refine ⟨?_,?_,?_,?_⟩
  · field_simp [rp.ne']
  · field_simp [rp.ne']
  · unfold dRat;rw [A,C];field_simp [rp.ne',apUV.ne'] <;>ring
  · unfold rhoRat;rw [C];field_simp [rp.ne'] <;>ring
theorem physical_uv_forces(Q:Charge){M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r)(i:N):
    let t:=1/r
    r^2*dRat Q M r*uRat Q r i=4*bUV Q t i/aUV Q M t∧
    r^2*dRat Q M r*(yRat Q r i/pPoly Q r)=t^6/(aUV Q M t*(bUV Q t i)^2):=by
  have A:=actual_aUV Q M rp
  have C:=actual_pUV Q rp
  have D:=actual_bUV Q rp i
  have apUV:0<aUV Q M (1/r):=by rw [A] at ap;exact pos_of_mul_pos_right ap (by positivity)
  have bpUV:0<bUV Q (1/r) i:=by
    have B:=Bpos rp qp i
    change 0<bPoly Q r i at B
    rw [D] at B
    exact pos_of_mul_pos_right B (sq_nonneg _)
  have ppUV:0<pUV Q (1/r):=by
    have P:=Ppos rp qp
    change 0<pPoly Q r at P
    rw [C] at P
    exact pos_of_mul_pos_right P (by positivity)
  dsimp only
  unfold dRat uRat yRat
  rw [A,C,D]
  refine ⟨?_,?_⟩ <;>field_simp [rp.ne',apUV.ne',bpUV.ne',ppUV.ne'] <;>ring
theorem actual_uv_log_kernel(Q:Charge){M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r):
    r*matterLogD Q M r=2*(pairUV Q (1/r)-M*(1/r)^4)/aUV Q M (1/r)-1:=by
  have N:0<aUV Q M (1/r):=by
    rw [actual_aUV Q M rp] at ap;exact pos_of_mul_pos_right ap (by positivity)
  unfold matterLogD DD
  -- Use the actual polynomial identity P*c, not a leading expansion.
  have E:=pair_coeff rp qp
  change Moduli.STU.P Q r*c Q r=bPoly Q r 0*bPoly Q r 1+bPoly Q r 0*bPoly Q r 2+bPoly Q r 1*bPoly Q r 2 at E
  rw [E,actual_aUV Q M rp,actual_bUV Q rp 0,actual_bUV Q rp 1,actual_bUV Q rp 2]
  unfold pairUV
  field_simp [rp.ne',N.ne'] <;>ring
theorem uv_indicial_limits(Q:Charge)(M:ℝ)(i:N):
    (4*bUV Q 0 i/aUV Q M 0)=4∧
    (0:ℝ)^6/(aUV Q M 0*(bUV Q 0 i)^2)=0∧
    2*(pairUV Q 0-M*0^4)/aUV Q M 0-1=5:=by norm_num [bUV,pUV,aUV,pairUV]
#print axioms actual_scaled_metric
#print axioms physical_uv_forces
#print axioms actual_uv_log_kernel
#print axioms uv_indicial_limits
end AdS5CFT4.Gauge.STULongDual
