import AdS5CFT4.Gauge.STULongEFCurrent
import AdS5CFT4.Gauge.STULongRationalBackground
/-! Actual original EF longitudinal axion coefficients in
rational STU geometry, valid down to the genuine positive-T
horizon. K vanishes simply there and K'/H=4πT in the same
original Hawking clock. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real AdS5CFT4.Moduli.STU
def efH(Q:Charge)(i:N)(r:ℝ):ℝ:=sqrt (pPoly Q r)/(bPoly Q r i)^2
def efW(Q:Charge)(i:N)(r:ℝ):ℝ:=r/(bPoly Q r i)^2
def efK(Q:Charge)(M:ℝ)(i:N)(r:ℝ):ℝ:=aPoly Q M r/(r*(bPoly Q r i)^2)
theorem physical_EF_kernels{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:N):
    let R:=rootP Q r
    let c0:=cEF Q r
    let f:=fEF Q M 1 r
    let ρY:=baseVolume R c0*Y (bRat Q r) (xRat Q r i)
    ρY*invK R c0=efH Q i r∧ρY*invF R c0 f=efK Q M i r∧ρY*invZ R=efW Q i r:=by
  dsimp only
  rw [(actual_weights_rational Q rp qp i).1]
  unfold baseVolume invK invF invZ cEF fEF yRat efH efW efK
  have R:=root_pos Q r
  have B:=Bpos rp qp i
  have E:=root_three rp qp
  unfold entropy0 at E
  refine ⟨?_,?_,?_⟩
  · field_simp [R.ne',rp.ne',B.ne'] <;>exact E
  · field_simp [R.ne',rp.ne',B.ne'] <;>ring
  · field_simp [R.ne',rp.ne',B.ne'] <;>ring
theorem efH_pos{Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:N):
    0<efH Q i r:=by unfold efH;positivity [sqrt_pos.mpr (Ppos rp qp),Bpos rp qp i]
theorem efK_zero{Q:Charge}{h:ℝ}(hp:0<h)(i:N):efK Q (horizonM Q h) i h=0:=by
  unfold efK aPoly;rw [horizon_zero hp,zero_div]
theorem efK_jet_horizon{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:N):
    HasDerivAt (efK Q (horizonM Q h) i) (4*π*Temp Q 1 h*efH Q i h) h:=by
  have E:HasDerivAt (fun r=>r*bPoly Q r i^2) (bPoly Q h i^2+h*(4*h*bPoly Q h i)) h:=by
    convert ((hasDerivAt_id h).fun_mul ((B_jet Q h i).pow 2)) using 1 <;> simp [id_eq,Pi.pow_apply,bPoly] <;>ring <;>simp
  unfold efK
  apply ((D_jet hp qp (horizonM Q h)).div E (by exact (mul_pos hp (sq_pos_of_pos (Bpos hp qp i))).ne')).congr_deriv
  rw [horizon_zero hp]
  unfold DD Temp efH entropy0
  norm_num
  field_simp [hp.ne',(Bpos hp qp i).ne',pi_ne_zero,(sqrt_pos.mpr (Ppos hp qp)).ne'] <;>ring
theorem efH_jet{Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:N):
    HasDerivAt (efH Q i) (efH Q i r*(r*c Q r-4*r/bPoly Q r i)) r:=by
  unfold efH
  apply (((P_jet rp qp).sqrt (Ppos rp qp).ne').div ((B_jet Q r i).pow 2)
    (pow_ne_zero _ (Bpos rp qp i).ne')).congr_deriv
  have P:sqrt (pPoly Q r)≠0:=(sqrt_pos.mpr (Ppos rp qp)).ne'
  have H:sqrt (Moduli.STU.P Q r)^2=Moduli.STU.P Q r:=sq_sqrt (Ppos rp qp).le
  norm_num [Pi.pow_apply]
  field_simp [P,(Bpos rp qp i).ne']
  rw [H] <;>ring
#print axioms physical_EF_kernels
#print axioms efK_jet_horizon
#print axioms efH_jet
end AdS5CFT4.Gauge.STULongDual
