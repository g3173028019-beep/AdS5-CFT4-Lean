import AdS5CFT4.Gauge.STULongRationalJets
/-! Exact original radial divergence coefficients and their
ordinary jets. In these rational variables the six coupled
matter equations directly yield second radial accelerations. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real AdS5CFT4.Moduli.STU
def matterKernel(Q:Charge)(M r:ℝ):ℝ:=aPoly Q M r/r
def axionKernel(Q:Charge)(M:ℝ)(i:N)(r:ℝ):ℝ:=aPoly Q M r/(r*bPoly Q r i^2)
def matterLogD(Q:Charge)(M r:ℝ):ℝ:=DD Q M r/aPoly Q M r-1/r
def axionLogD(Q:Charge)(M:ℝ)(i:N)(r:ℝ):ℝ:=matterLogD Q M r-4*r/bPoly Q r i
theorem actual_matter_kernel_jet{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r):
    HasDerivAt (matterKernel Q M) (matterKernel Q M r*matterLogD Q M r) r:=by
  unfold matterKernel matterLogD
  apply ((D_jet rp qp M).div (hasDerivAt_id r) rp.ne').congr_deriv
  simp only [id_eq]
  field_simp [rp.ne',ap.ne'] <;>ring
theorem actual_axion_kernel_jet{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r)(i:N):
    HasDerivAt (axionKernel Q M i) (axionKernel Q M i r*axionLogD Q M i r) r:=by
  unfold axionKernel axionLogD matterLogD
  have E:HasDerivAt (fun t=>t*bPoly Q t i^2) (bPoly Q r i^2+r*(4*r*bPoly Q r i)) r:=by
    convert ((hasDerivAt_id r).fun_mul ((B_jet Q r i).pow 2)) using 1 <;> simp [id_eq,Pi.pow_apply,bPoly] <;>ring <;>simp
  apply ((D_jet rp qp M).div E (by exact (mul_pos rp (sq_pos_of_pos (Bpos rp qp i))).ne')).congr_deriv
  field_simp [rp.ne',ap.ne',(Bpos rp qp i).ne'] <;>ring
theorem matter_kernel_positive{Q:Charge}{M r:ℝ}(rp:0<r)(ap:0<aPoly Q M r):
    0<matterKernel Q M r:=div_pos ap rp
theorem axion_kernel_positive{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r)(i:N):
    0<axionKernel Q M i r:=by unfold axionKernel;positivity [Bpos rp qp i]
#print axioms actual_matter_kernel_jet
#print axioms actual_axion_kernel_jet
end AdS5CFT4.Gauge.STULongDual
