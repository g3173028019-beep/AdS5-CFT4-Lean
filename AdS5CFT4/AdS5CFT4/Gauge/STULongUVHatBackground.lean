import AdS5CFT4.Gauge.STULongUVHatState
import AdS5CFT4.Gauge.STULongUVCompact
import AdS5CFT4.Gauge.STULongFuchsBackground
/-! Actual physical UV coefficients, analytic rational functions
of t=1/r. The two apparently singular t^-2 quotients in the
subleading metric derivative are exactly polynomial quotients. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU
def qTriple(Q:Charge):ℝ:=Q 0*Q 1*Q 2
def αUV(Q:Charge)(M t:ℝ):ℝ:=2*(pairUV Q t-M*t^4)/aUV Q M t
def γUV(Q:Charge)(t:ℝ):ℝ:=2*pairUV Q t/pUV Q t
def aHatUV(Q:Charge)(M t:ℝ):ℝ:=(-2*qSum Q+4*(M-qPair Q)*t^2-6*qTriple Q*t^4)/aUV Q M t
def gHatUV(Q:Charge)(t:ℝ):ℝ:=(-2*qSum Q-4*qPair Q*t^2-6*qTriple Q*t^4)/pUV Q t
theorem uv_alpha_hat(Q:Charge)(M t:ℝ)(A:aUV Q M t≠0):
    αUV Q M t=6+t^2*aHatUV Q M t:=by
  unfold αUV aHatUV
  field_simp [A]
  unfold aUV pUV pairUV bUV qSum qPair qTriple
  ring
theorem uv_gamma_hat(Q:Charge)(t:ℝ)(C:pUV Q t≠0):
    γUV Q t=6+t^2*gHatUV Q t:=by
  unfold γUV gHatUV
  field_simp [C]
  unfold pUV pairUV bUV qSum qPair qTriple
  ring
def physicalUV(Q:Charge)(M t:ℝ):HorCoeff where
  A:=aUV Q M t
  C:=pUV Q t
  D:=(pUV Q t/aUV Q M t:ℝ)
  α:=αUV Q M t
  γ:=γUV Q t
  Bp:=(cUV Q t/3:ℝ)
  xp:=fun i=>(2*(cUV Q t/3-1/bUV Q t i):ℝ)
  q:=fun i=> -2*(sqrt (M*Q i):ℝ)
  Y0:=fun i=>(1/(bUV Q t i)^2:ℝ)
  U0:=fun i=>(4*bUV Q t i/pUV Q t:ℝ)
  ell:=(αUV Q M t-1:ℝ)
  ellq:=fun i=>(αUV Q M t-1-4/bUV Q t i:ℝ)
theorem actual_uv_w(Q:Charge){r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:N):
    r^2*w Q r i=1/bUV Q (1/r) i:=by
  unfold w
  rw [show Moduli.STU.B Q r i=bPoly Q r i by rfl,actual_bUV Q rp i]
  have B:bUV Q (1/r) i≠0:=by unfold bUV;have H:=qp i;positivity
  field_simp [rp.ne',B]
theorem actual_uv_c(Q:Charge){r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    r^2*c Q r=cUV Q (1/r):=by
  unfold c cUV
  rw [mul_add,mul_add,actual_uv_w Q rp qp 0,actual_uv_w Q rp qp 1,actual_uv_w Q rp qp 2]
theorem actual_uv_gamma(Q:Charge){r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    r*(PD Q r/pPoly Q r)=γUV Q (1/r):=by
  have PN:=Ppos rp qp
  have T:=actual_uv_c Q rp qp
  unfold PD
  have E:r*(2*r*pPoly Q r*c Q r/pPoly Q r)=2*(r^2*c Q r):=by field_simp [PN.ne'] <;>ring
  rw [E,T]
  unfold γUV cUV pUV pairUV
  have B(i:N):bUV Q (1/r) i≠0:=by unfold bUV;have H:=qp i;positivity
  simp only [one_div] at B
  field_simp [B 0,B 1,B 2] <;>ring
theorem actual_physical_uv_coeffs{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r):
    uvFromStatic (rationalBase Q M r rp qp ap) (physicalBGJet Q M r) (actualMatter Q M r)
      (matterLogD Q M r) (fun i=>axionLogD Q M i r) ((1/r:ℝ):ℂ)=physicalUV Q M (1/r):=by
  have A:=actual_aUV Q M rp
  have C:=actual_pUV Q rp
  have AP:aUV Q M (1/r)≠0:=by
    intro E;rw [A,E,mul_zero] at ap;exact lt_irrefl 0 ap
  have CP:pUV Q (1/r)≠0:=by
    have E:=Ppos rp qp
    intro H;rw [show Moduli.STU.P Q r=pPoly Q r by rfl,C,H,mul_zero] at E;exact lt_irrefl 0 E
  have B(i:N):Y (bRat Q r) (xRat Q r i)=yRat Q r i:=(actual_weights_rational Q rp qp i).1
  have U0(i:N):STULongDual.U 1 (bRat Q r) (xRat Q r i)=uRat Q r i:=(actual_weights_rational Q rp qp i).2
  have L:=actual_uv_log_kernel Q rp qp ap
  change r*matterLogD Q M r=αUV Q M (1/r)-1 at L
  have G:=actual_uv_gamma Q rp qp
  have CC:=actual_uv_c Q rp qp
  have W:=actual_uv_w Q rp qp
  have b0(i:N):bUV Q (1/r) i≠0:=by unfold bUV;have H:=qp i;positivity
  unfold uvFromStatic physicalUV
  dsimp [rationalBase,physicalBGJet,actualMatter,radialAlpha,radialGamma]
  simp_rw [B,U0]
  congr 1 <;>try rfl
  · rw [A];push_cast;field_simp [ofReal_ne_zero.mpr rp.ne']
  · rw [C];push_cast;field_simp [ofReal_ne_zero.mpr rp.ne']
  · unfold dRat;rw [A,C];push_cast;field_simp [ofReal_ne_zero.mpr rp.ne',ofReal_ne_zero.mpr AP]
  · have H:r*(DD Q M r/aPoly Q M r)=αUV Q M (1/r):=by unfold matterLogD at L;field_simp [rp.ne'] at L ⊢;linarith
    exact_mod_cast (by rw [←H];field_simp [rp.ne'] <;>ring: (DD Q M r/aPoly Q M r)/(1/r)=αUV Q M (1/r))
  · exact_mod_cast (by rw [←G];field_simp [rp.ne'] <;>ring:(PD Q r/pPoly Q r)/(1/r)=γUV Q (1/r))
  · unfold WD;rw [←CC];push_cast;field_simp [ofReal_ne_zero.mpr rp.ne'] <;>ring
  · funext i;unfold XD;rw [←CC,←W i];push_cast;field_simp [ofReal_ne_zero.mpr rp.ne'] <;>ring
  · funext i;push_cast;ring
  · funext i;unfold yRat;rw [actual_bUV Q rp i];push_cast
    field_simp [ofReal_ne_zero.mpr rp.ne',ofReal_ne_zero.mpr (b0 i)] <;>ring
  · funext i;unfold uRat;rw [actual_bUV Q rp i,C];push_cast
    field_simp [ofReal_ne_zero.mpr rp.ne',ofReal_ne_zero.mpr CP] <;>ring
  · rw [←L];push_cast;field_simp [ofReal_ne_zero.mpr rp.ne'] <;>ring
  · funext i;unfold axionLogD;rw [←L,actual_bUV Q rp i];push_cast
    field_simp [ofReal_ne_zero.mpr rp.ne',ofReal_ne_zero.mpr (b0 i)] <;>ring
#print axioms uv_alpha_hat
#print axioms actual_physical_uv_coeffs
end AdS5CFT4.Gauge.STULongDual
