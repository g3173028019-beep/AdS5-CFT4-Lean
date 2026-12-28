import AdS5CFT4.Gauge.TwistedMagneticAttractor
/-! The actual 5d STU BPS equations on the selected constant scalars
X^I=1, X_I=1/3. Conventions from Benini–Bobev arXiv:1302.4451v2
(3.20), (F.2), after extracting an overall L² from the metric.
The spinor projector/reduction to these BPS equations is a physical
input, explicitly not a new derivation of all gravitino variations. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic
open Real
open scoped BigOperators
def warpF (L l r:ℝ):ℝ:=log (l/L)-log r
def warpG (L W:ℝ):ℝ:=log (sqrt W/L)
theorem warp_jet (L l:ℝ){r:ℝ}(hr:0<r):
    HasDerivAt (warpF L l) (-1/r) r:=by
  convert ((hasDerivAt_log hr.ne').const_sub (log (l/L))) using 1 <;>
    first | exact rfl | ring

theorem true_warps {L l W r:ℝ}(hL:0<L)(hl:0<l)(hw:0<W)(hr:0<r):
    exp (warpF L l r)=l/(L*r) ∧ exp (-2*warpG L W)=L^2/W:=by
  constructor
  · rw [warpF,exp_sub,exp_log (div_pos hl hL),exp_log hr];ring
  · have P:0<sqrt W/L:=by positivity
    rw [warpG,show -2*log (sqrt W/L)= -(log (sqrt W/L)+log (sqrt W/L)) by ring,
      exp_neg,exp_add,exp_log P,←sq,div_pow,Real.sq_sqrt hw.le]
    field_simp [hL.ne',hw.ne'] <;>ring

def bpsG (L l W r:ℝ)(a:Three):ℝ:=
    deriv (fun _ :ℝ=>warpG L W) r+
    exp (warpF L l r)*(∑i:Fin 3,(1:ℝ))/3-
    exp (warpF L l r)*exp (-2*warpG L W)*(∑i:Fin 3,a i/3)
def bpsF (L l W r:ℝ)(a:Three):ℝ:=
    deriv (warpF L l) r+
    exp (warpF L l r)*(∑i:Fin 3,(1:ℝ))/3+
    exp (warpF L l r)*exp (-2*warpG L W)*(∑i:Fin 3,a i/3)/2
def bpsPhi1 (L l W r:ℝ)(a:Three):ℝ:=
    deriv (fun _ :ℝ=>(0:ℝ)) r+
    sqrt 6*exp (warpF L l r)*(1+1-2:ℝ)/3+
    sqrt 6*exp (warpF L l r)*exp (-2*warpG L W)*(a 0/3+a 1/3-2*a 2/3)/2
def bpsPhi2 (L l W r:ℝ)(a:Three):ℝ:=
    deriv (fun _ :ℝ=>(0:ℝ)) r+
    sqrt 2*exp (warpF L l r)*(1-1:ℝ)+
    3*sqrt 2*exp (warpF L l r)*exp (-2*warpG L W)*(a 0/3-a 1/3)/2
def bpsTopological (a:Three):ℝ:=(∑i:Fin 3,a i)-1
def BPS (L l W r:ℝ)(a:Three):Prop:=
    bpsG L l W r a=0 ∧ bpsF L l W r a=0 ∧
    bpsPhi1 L l W r a=0 ∧ bpsPhi2 L l W r a=0 ∧ bpsTopological a=0

theorem actual_bps_rows {L l W r:ℝ}(hL:0<L)(hl:0<l)(hw:0<W)(hr:0<r):
    bpsG L l W r twist=l/(L*r)*(1-L^2/(3*W)) ∧
    bpsF L l W r twist= -1/r+l/(L*r)*(1+L^2/(6*W)) ∧
    bpsPhi1 L l W r twist=0 ∧ bpsPhi2 L l W r twist=0 ∧ bpsTopological twist=0:=by
  obtain ⟨A,B⟩:=true_warps hL hl hw hr
  have B':exp (-(warpG L W*2))=L^2/W:=by convert B using 1 <;>ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold bpsG;rw [A,B];simp [twist];ring
  · unfold bpsF;rw [A,B,(warp_jet L l hr).deriv];simp [twist];ring
  · norm_num [bpsPhi1,twist] <;>ring
  · simp [bpsPhi2,twist]
  · norm_num [bpsTopological,twist]

theorem actual_bps_classified {L l W r:ℝ}(hL:0<L)(hl:0<l)(hw:0<W)(hr:0<r):
    BPS L l W r twist ↔ l=ell L ∧ W=areaScale L:=by
  obtain ⟨A,B,C,D,E⟩:=actual_bps_rows hL hl hw hr
  rw [BPS,A,B,C,D,E]
  simp only [and_true,eq_self]
  constructor
  · rintro ⟨J,K⟩
    have J0:= (mul_eq_zero.mp J).resolve_left (div_ne_zero hl.ne' (mul_ne_zero hL.ne' hr.ne'))
    have W0:W=L^2/3:=by field_simp [hw.ne'] at J0;linarith
    rw [W0] at K
    unfold ell areaScale
    refine ⟨?_,W0⟩
    field_simp [hr.ne',hL.ne'] at K
    nlinarith
  · rintro ⟨rfl,rfl⟩
    unfold ell areaScale
    constructor <;>field_simp [hL.ne',hr.ne'] <;>ring

theorem actual_bps_and_einstein {L l W r y:ℝ}(hL:0<L)(hl:0<l)(hw:0<W)(hr:0<r)(hy:0<y):
    BPS L l W r twist ↔ Einstein L l 0 W r y twist:=by
  rw [actual_bps_classified hL hl hw hr,classified hL hl hw hr hy]

#print axioms true_warps
#print axioms actual_bps_rows
#print axioms actual_bps_classified
#print axioms actual_bps_and_einstein
end AdS5CFT4.Gauge.TwistedMagnetic
