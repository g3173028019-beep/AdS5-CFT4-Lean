import AdS5CFT4.Moduli.TenS5WarpedTTConnection
noncomputable section
open Real Matrix Finset
namespace AdS5CFT4.Moduli.TenS5WarpedTT
/-- The actual mixed-Christoffel contribution to R_{ikjl}, after
lowering i by external metric w eta in its normal chart. -/
def warpCurv(w:ℝ)(a:V)(i k j l:D):ℝ:=w*sig i*
 (∑m:D,(gammaMix (a m) i j*gammaUp w (a m) l k-
           gammaMix (a m) i l*gammaUp w (a m) j k))
lemma curv_zero_row(w:ℝ)(a:V){i k j l:D}(hij:i≠j)(hkj:k≠j):warpCurv w a i k j l=0:=by
 simp [warpCurv,gammaMix,gammaUp,eta,hij,Ne.symm hkj]
lemma curv_zero_col(w:ℝ)(a:V){i k j l:D}(hij:i≠j)(hli:l≠i):warpCurv w a i k j l=0:=by
 simp [warpCurv,gammaMix,hij,Ne.symm hli]
lemma curv_corner(w:ℝ)(a:V){i j:D}(hij:i≠j):
 warpCurv w a i j j i=w^2*sig i*sig j*warpSq a:=by
 calc
  _=w*sig i*(∑m:D,(w*sig j)*(a m)^2):=by
    unfold warpCurv
    congr 1
    apply Finset.sum_congr rfl
    intro m _;simp [gammaMix,gammaUp,eta,hij] <;>ring
  _=_:=by rw [←Finset.mul_sum,warpSq];ring
/-- Both external TT indices raised by actual inverse warped metric. -/
def raised(w Y:ℝ)(t:T)(k l:D):ℝ:=sig k*sig l/w*Y*t k l
def curvContract(w Y:ℝ)(a:V)(t:T)(i j:D):ℝ:=
 ∑k:D,∑l:D,warpCurv w a i k j l*raised w Y t k l

theorem actual_curv_contract {w:ℝ}(hw:0<w)(Y:ℝ)(a:V)(t:T)(sym:∀i j,t i j=t j i){i j:D}(hij:i≠j):
 curvContract w Y a t i j=w*Y*t i j*warpSq a:=by
 unfold curvContract
 rw [Finset.sum_eq_single j]
 · rw [Finset.sum_eq_single i]
   · rw [curv_corner w a hij,raised,sym j i]
     calc
      _=(sig i)^2*(sig j)^2*w*Y*t i j*warpSq a:=by field_simp [hw.ne'] <;>ring
      _=_:=by rw [sig_sq,sig_sq];ring
   · intro l _ hl;rw [curv_zero_col w a hij hl,zero_mul]
   · simp
 · intro k _ hk;simp_rw [curv_zero_row w a hij hk,zero_mul];simp
 · simp

theorem actual_warp_cancellation {w:ℝ}(hw:0<w)(Y:ℝ)(a dy:V)(t:T)(sym:∀i j,t i j=t j i){i j:D}(hij:i≠j):
 extCorrection w Y a dy t i j+2*curvContract w Y a t i j=5*w*t i j*(∑m:D,a m*dy m):=by
 rw [actual_external_correction hw,actual_curv_contract hw Y a t sym hij]
 ring
/-- Actual selected metric shear on two distinct spacelike external
axes (other three axes unperturbed). The original oriented F5
is held fixed; selfdual volume-factor variation vanishes. -/
def shearBlock(s Am:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![1,s*Am;s*Am,1]
def detFactor(s Am:ℝ):ℝ:=(shearBlock s Am).det
lemma actual_shear_det(s Am:ℝ):detFactor s Am=1-s^2*Am^2:=by rw [detFactor,shearBlock,det_fin_two_of];ring
theorem actual_det_jet(Am:ℝ):HasDerivAt (fun s=>detFactor s Am) 0 0:=by
 simp_rw [actual_shear_det]
 convert (hasDerivAt_const (0:ℝ) 1).sub ((hasDerivAt_pow 2 (0:ℝ)).mul_const (Am^2)) using 1 <;>norm_num

theorem actual_volume_jet(Am:ℝ):HasDerivAt (fun s=>sqrt (detFactor s Am)) 0 0:=by
 convert (actual_det_jet Am).sqrt (by rw [actual_shear_det];norm_num) using 1 <;>simp [actual_shear_det]
/-- Standard top-form contraction identity in the external block:
RHS shear is -C g_ij(s)/detFactor(s). This accounts for fixed F5
components versus the perturbed metric, not a fixed coordinate stress. -/
def RRsource(C w Am s:ℝ):ℝ:= -C*w*s*Am/detFactor s Am

theorem actual_source_jet(C w Am:ℝ):HasDerivAt (RRsource C w Am) (-C*w*Am) 0:=by
 have H:=((hasDerivAt_id' (0:ℝ)).const_mul (-C*w*Am)).div (actual_det_jet Am)
    (by rw [actual_shear_det];norm_num)
 convert H using 1
 · funext s;unfold RRsource;change -C*w*s*Am/detFactor s Am=(-C*w*Am*s)/detFactor s Am;ring
 · simp [actual_shear_det]
/-- Original TT linearized Ricci convention: -(Box+2Riemann)/2
plus the two half-Ricci contractions. On shell R_ext=-C G_ext.
Actual F5 derivative removes this last Ricci term. -/
theorem RR_linear_residual(C w Am Box Riem:ℝ):
 -(Box+2*Riem)/2-C*w*Am-deriv (RRsource C w Am) 0= -(Box+2*Riem)/2:=by
 rw [(actual_source_jet C w Am).deriv];ring
def fullRow(w Y box curv lapY:ℝ)(a dy:V)(t:T)(i j:D):ℝ:=
 Y*box+w*t i j*lapY+extCorrection w Y a dy t i j+2*(Y*curv+curvContract w Y a t i j)
theorem actual_full_row {w:ℝ}(hw:0<w)(Y box curv lapY:ℝ)(a dy:V)(t:T)(sym:∀i j,t i j=t j i){i j:D}(hij:i≠j):
 fullRow w Y box curv lapY a dy t i j=Y*(box+2*curv)+w*t i j*(lapY+5*∑m:D,a m*dy m):=by
 unfold fullRow
 have H:=actual_warp_cancellation hw Y a dy t sym hij
 linarith only [H]
theorem actual_scalar_to_TT {w:ℝ}(hw:0<w)(Y box curv lapY m:ℝ)(a dy:V)(t:T)(sym:∀i j,t i j=t j i){i j:D}(hij:i≠j)
 (external:box+2*curv=m*t i j)(internal:w*(lapY+5*∑k:D,a k*dy k)= -m*Y):
 fullRow w Y box curv lapY a dy t i j=0:=by
 rw [actual_full_row hw Y box curv lapY a dy t sym hij,external]
 linear_combination (t i j)*internal
#print axioms actual_curv_contract
#print axioms actual_warp_cancellation
#print axioms actual_volume_jet
#print axioms actual_source_jet
#print axioms RR_linear_residual
#print axioms actual_scalar_to_TT
end AdS5CFT4.Moduli.TenS5WarpedTT
