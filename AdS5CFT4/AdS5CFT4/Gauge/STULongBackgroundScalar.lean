import AdS5CFT4.Gauge.STULongBackgroundSources
/-! True background breathing and Cartan scalar Laplacians in
the reduced metric. Original STU polynomial identities are
reused in their appropriate 5D coefficients; the new 3D radial
density and dual axion normalization are checked independently. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
def reducedBFlux(Q:Charge)(M r:ℝ):ℝ:=matterKernel Q M r*WD Q r
def reducedXFlux(Q:Charge)(M:ℝ)(i:N)(r:ℝ):ℝ:=matterKernel Q M r*XD Q i r
def reducedBbgLap(Q:Charge)(M r:ℝ):ℝ:=deriv (reducedBFlux Q M) r/rhoRat Q r
def reducedXbgLap(Q:Charge)(M r:ℝ)(i:N):ℝ:=deriv (reducedXFlux Q M i) r/rhoRat Q r
theorem true_Bbg_lap{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r):
    reducedBbgLap Q M r=(matterKernel Q M r/rhoRat Q r)*
      (WDD Q r+matterLogD Q M r*WD Q r):=by
  unfold reducedBbgLap reducedBFlux
  rw [((actual_matter_kernel_jet rp qp ap).fun_mul (WD_jet rp qp)).deriv]
  ring
theorem true_Xbg_lap{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r)(i:N):
    reducedXbgLap Q M r i=(matterKernel Q M r/rhoRat Q r)*
      (XDD Q i r+matterLogD Q M r*XD Q i r):=by
  unfold reducedXbgLap reducedXFlux
  rw [((actual_matter_kernel_jet rp qp ap).fun_mul (XD_jet rp qp i)).deriv]
  ring
theorem true_reduced_Bbg_eq{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r)(mp:0≤M):
    reducedBbgLap Q M r=totalU (actualMatter Q M r)/3-axionChargeSquare (actualMatter Q M r)/(3*pPoly Q r):=by
  rw [true_Bbg_lap rp qp ap,totalU_actual rp qp,chargeSquare_actual rp qp mp]
  unfold matterKernel rhoRat WDD WD matterLogD DD
  calc
    _=2/(3*pPoly Q r)*(pPoly Q r*(c Q r^2-c2 Q r)-M*(c Q r-r^2*c2 Q r)):=by
      field_simp [rp.ne',ap.ne',(Ppos rp qp).ne']
      unfold aPoly Moduli.STU.D;ring
    _=_:=by rw [bsum_identity rp qp,qs_identity rp qp];ring
theorem logD_from_5d(Q:Charge){M r:ℝ}(rp:0<r):
    matterLogD Q M r=UD Q M r-VD Q M r+3*WD Q r:=by
  unfold matterLogD UD VD WD Z
  ring
def physSigForce(Q:Charge)(M r:ℝ)(i:N):ℝ:=
  Y (actualMatter Q M r).B ((actualMatter Q M r).x i)*(actualMatter Q M r).q i^2/pPoly Q r+
    STULongDual.U 1 (actualMatter Q M r).B ((actualMatter Q M r).x i)
theorem actual_sigForce{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(mp:0≤M)(i:N):
    physSigForce Q M r i=4/pPoly Q r*(M*(Q i*w Q r i^2)+B Q r i):=by
  unfold physSigForce
  rw [q_square_actual mp qp i]
  change Y (bRat Q r) (xRat Q r i)*(4*M*Q i)/pPoly Q r+STULongDual.U 1 (bRat Q r) (xRat Q r i)=_
  rw [(actual_weights_rational Q rp qp i).1,(actual_weights_rational Q rp qp i).2]
  unfold uRat yRat w bPoly;ring
theorem actual_reduced_Xbg_eq{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r)(mp:0≤M)(i:N):
    reducedXbgLap Q M r i=
      physSigForce Q M r i-(∑j:N,physSigForce Q M r j)/3:=by
  rw [true_Xbg_lap rp qp ap i,logD_from_5d Q rp]
  rw [show XDD Q i r+(UD Q M r-VD Q M r+3*WD Q r)*XD Q i r=
      4*r^2/aPoly Q M r*(M*(Q i*w Q r i^2-qs Q r/3)+(B Q r i-bsum Q r/3)) from scalar_radial_source rp qp ap i]
  simp_rw [actual_sigForce rp qp mp]
  unfold matterKernel rhoRat qs bsum
  simp only [Fin.sum_univ_three]
  field_simp [rp.ne',ap.ne',(Ppos rp qp).ne'] <;>ring
#print axioms true_reduced_Bbg_eq
#print axioms actual_reduced_Xbg_eq
end AdS5CFT4.Gauge.STULongDual
