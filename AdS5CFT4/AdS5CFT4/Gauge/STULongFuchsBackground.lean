import AdS5CFT4.Gauge.STULongFuchsMatter
/-! Physical polynomial factorization at the true simple STU
horizon and nonsingular Fuchs coefficients on both sides of
the horizon as real analytic functions.  The horizon factor is
not an auxiliary freely specified lapse. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
def qSum(Q:Charge):ℝ:=Q 0+Q 1+Q 2
def qPair(Q:Charge):ℝ:=Q 0*Q 1+Q 0*Q 2+Q 1*Q 2
def horizonA(Q:Charge)(h r:ℝ):ℝ:=
  (r+h)*(r^4+r^2*h^2+h^4+qSum Q*(r^2+h^2)+qPair Q-horizonM Q h)
theorem horizon_factor(Q:Charge){h:ℝ}(hp:0<h)(r:ℝ):
    aPoly Q (horizonM Q h) r=(r-h)*horizonA Q h r:=by
  unfold horizonA aPoly Moduli.STU.D horizonM Moduli.STU.P Moduli.STU.B qSum qPair
  field_simp [hp.ne'] <;>ring
theorem horizonA_value{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):
    horizonA Q h h=DD Q (horizonM Q h) h:=by
  unfold horizonA DD
  rw [pair_coeff hp qp]
  unfold bPoly Moduli.STU.B qPair qSum
  ring
theorem horizonA_pos{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):0<horizonA Q h h:=by
  rw [horizonA_value hp qp]
  have H:pPoly Q h*c Q h-horizonM Q h=h^4*(2+STUTensor.s1 Q h-STUTensor.s3 Q h):=by
    rw [pair_coeff hp qp]
    unfold bPoly horizonM Moduli.STU.P Moduli.STU.B STUTensor.s1 STUTensor.s3 STUTensor.a
    field_simp [hp.ne'] <;>ring
  unfold DD
  rw [H]
  positivity
def physicalHor(Q:Charge)(h r:ℝ):HorCoeff where
  A:=horizonA Q h r
  C:=pPoly Q r
  D:=(r^2*pPoly Q r/horizonA Q h r:ℝ)
  α:=(DD Q (horizonM Q h) r/horizonA Q h r:ℝ)
  γ:=(PD Q r/pPoly Q r:ℝ)
  Bp:=WD Q r
  xp:=fun i=>XD Q i r
  q:=fun i=> -2*(sqrt (horizonM Q h*Q i):ℝ)
  Y0:=fun i=>yRat Q r i
  U0:=fun i=>uRat Q r i
  ell:=(DD Q (horizonM Q h) r/horizonA Q h r-(r-h)/r:ℝ)
  ellq:=fun i=>(DD Q (horizonM Q h) r/horizonA Q h r-(r-h)/r-4*r*(r-h)/bPoly Q r i:ℝ)
theorem actual_hor_bg{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    let M:=horizonM Q h
    let ap:=physical_ap hp hr qp temp
    horFromStatic (rationalBase Q M r (hp.trans hr) qp ap)
      (physicalBGJet Q M r) (actualMatter Q M r) (matterLogD Q M r)
      (fun i=>axionLogD Q M i r) ((r-h:ℝ):ℂ)=physicalHor Q h r:=by
  dsimp only
  have rp:0<r:=hp.trans hr
  have x0:r-h≠0:=(sub_pos.mpr hr).ne'
  have A0:0<horizonA Q h r:=by
    have E:=physical_ap hp hr qp temp
    rw [horizon_factor Q hp r] at E
    exact pos_of_mul_pos_right E (sub_pos.mpr hr).le
  have A:=horizon_factor Q hp r
  unfold horFromStatic physicalHor
  dsimp [rationalBase,physicalBGJet,actualMatter,radialAlpha,radialGamma,dRat,matterLogD,axionLogD]
  have B (i:N):Y (bRat Q r) (xRat Q r i)=yRat Q r i:=(actual_weights_rational Q rp qp i).1
  have U0 (i:N):STULongDual.U 1 (bRat Q r) (xRat Q r i)=uRat Q r i:=(actual_weights_rational Q rp qp i).2
  simp_rw [B,U0,A]
  have xc:((r:ℂ)-(h:ℂ))≠0:=by exact_mod_cast x0
  congr 1 <;>try rfl
  all_goals try funext i
  all_goals push_cast
  all_goals first
    | field_simp [xc,ofReal_ne_zero.mpr A0.ne',ofReal_ne_zero.mpr rp.ne'] <;>ring
    | field_simp [xc,ofReal_ne_zero.mpr A0.ne',ofReal_ne_zero.mpr rp.ne',ofReal_ne_zero.mpr (Bpos rp qp i).ne'] <;>ring
def horNu(Q:Charge)(h:ℝ)(s:ℂ):ℂ:=s*((h*sqrt (pPoly Q h)/horizonA Q h h:ℝ):ℂ)
theorem horNu_temp{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ):
    horNu Q h s=s/((4*π*Temp Q 1 h:ℝ):ℂ):=by
  have ap:=horizonA_pos hp qp temp
  have P:=Ppos hp qp
  have E:horizonA Q h h=4*π*Temp Q 1 h*h*sqrt (pPoly Q h):=by
    rw [horizonA_value hp qp]
    unfold DD Temp entropy0
    field_simp [pi_ne_zero,(sqrt_pos.mpr P).ne'] <;>ring
  have TP:0<Temp Q 1 h:=by
    rw [E] at ap
    have H:=pos_of_mul_pos_left ap (sqrt_nonneg _)
    have G:=pos_of_mul_pos_left H hp.le
    exact pos_of_mul_pos_right G (by positivity : 0≤4*π)
  unfold horNu
  rw [E]
  push_cast
  field_simp [ofReal_ne_zero.mpr hp.ne',ofReal_ne_zero.mpr (sqrt_pos.mpr P).ne',ofReal_ne_zero.mpr TP.ne',ofReal_ne_zero.mpr pi_ne_zero] <;>ring
theorem horNu_positive{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re):0<(horNu Q h s).re:=by
  unfold horNu
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  positivity [Ppos hp qp,horizonA_pos hp qp temp]
theorem horizon_coefficients{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ):
    let J:=physicalHor Q h h
    J.α=1∧J.ell=1∧(∀i:N,J.ellq i=1)∧J.D*s^2/J.A=(horNu Q h s)^2:=by
  have A:=horizonA_pos hp qp temp
  have P:=Ppos hp qp
  dsimp [physicalHor,horNu]
  rw [←horizonA_value hp qp]
  push_cast
  refine ⟨?_,?_,?_,?_⟩
  · simp [A.ne']
  · simp [A.ne']
  · intro i;simp [A.ne']
  · have S:(sqrt (pPoly Q h):ℂ)^2=(pPoly Q h:ℂ):=by exact_mod_cast sq_sqrt P.le
    field_simp [ofReal_ne_zero.mpr A.ne']
    rw [S]
    ring
#print axioms horizon_factor
#print axioms actual_hor_bg
#print axioms horNu_positive
#print axioms horizon_coefficients
end AdS5CFT4.Gauge.STULongDual
