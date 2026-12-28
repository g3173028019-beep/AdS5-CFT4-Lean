import Mathlib
noncomputable section
open Matrix Finset
namespace AdS5CFT4.Moduli.TenS5WarpedTT
abbrev D:=Fin 5
abbrev V:=D→ℝ
abbrev T:=Matrix D D ℝ
def sig(i:D):ℝ:=if i=0 then -1 else 1
def eta(i j:D):ℝ:=if i=j then sig i else 0
lemma sig_sq(i:D):(sig i)^2=1:=by unfold sig;split_ifs <;>norm_num
-- True mixed Γ^a_{ij} and Γ^i_{aj} in independent normal charts.
def gammaUp(w a:ℝ)(i j:D):ℝ:= -w*a*eta i j
def gammaMix(a:ℝ)(i j:D):ℝ:=if i=j then a else 0
/-- H_ij=w Y t_ij; original derivative of w=e^{2A} yields 2wa.
Both external covariant indices, not just derivative of scalar amplitude. -/
def covInt(w a Y dY:ℝ)(t:T)(i j:D):ℝ:=
 (2*w*a*Y+w*dY)*t i j-
 (∑k:D,gammaMix a k i*(w*Y*t k j))-(∑k:D,gammaMix a k j*(w*Y*t i k))
def covLeft(w a Y:ℝ)(t:T)(r j:D):ℝ:= -(∑k:D,gammaMix a k r*(w*Y*t k j))
theorem actual_covInternal(w a Y dY:ℝ)(t:T)(i j:D):covInt w a Y dY t i j=w*dY*t i j:=by
 simp [covInt,gammaMix,ite_mul,Finset.sum_ite_eq',Finset.sum_ite_eq] <;>ring
theorem actual_covMixed(w a Y:ℝ)(t:T)(r j:D):covLeft w a Y t r j= -a*w*Y*t r j:=by
 simp [covLeft,gammaMix,ite_mul,Finset.sum_ite_eq',Finset.sum_ite_eq] <;>ring
/-- Second ∇ on derivative index σ, before any external trace. -/
def derivIndex(w Y:ℝ)(a dy:V)(t:T)(r i j:D):ℝ:=
 -(∑k:D,gammaUp w (a k) r r*covInt w (a k) Y (dy k) t i j)
def tensorIndex(w Y:ℝ)(a:V)(t:T)(r i j:D):ℝ:=
 -(∑k:D,gammaUp w (a k) r i*covLeft w (a k) Y t r j)
def warpSq(a:V):ℝ:=∑k:D,(a k)^2
theorem actual_deriv_row {w:ℝ}(hw:0<w)(Y:ℝ)(a dy:V)(t:T)(r i j:D):
 sig r/w*derivIndex w Y a dy t r i j=w*t i j*∑k:D,a k*dy k:=by
 unfold derivIndex
 simp_rw [actual_covInternal,gammaUp,eta]
 rw [←Finset.sum_neg_distrib,Finset.mul_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro k _
 by_cases hr:r=0 <;> simp [sig,hr] <;>field_simp [hw.ne'] <;>ring

theorem actual_deriv_trace {w:ℝ}(hw:0<w)(Y:ℝ)(a dy:V)(t:T)(i j:D):
 (∑r:D,sig r/w*derivIndex w Y a dy t r i j)=5*w*t i j*∑k:D,a k*dy k:=by
 simp_rw [actual_deriv_row hw]
 norm_num <;>ring

theorem actual_tensor_trace {w:ℝ}(hw:0<w)(Y:ℝ)(a:V)(t:T)(i j:D):
 (∑r:D,sig r/w*tensorIndex w Y a t r i j) = -w*Y*t i j*warpSq a:=by
 rw [Finset.sum_eq_single i]
 · unfold tensorIndex warpSq
   simp_rw [actual_covMixed,gammaUp,eta]
   rw [←Finset.sum_neg_distrib,Finset.mul_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro k _
   by_cases hr:i=0 <;>simp [sig,hr] <;>field_simp [hw.ne'] <;>ring
 · intro r _ hr
   simp [tensorIndex,gammaUp,eta,hr]
 · simp
/-- The second external tensor slot is obtained by transposing the
actual original H, not multiplying a scalar-mode contribution by two. -/
def extCorrection(w Y:ℝ)(a dy:V)(t:T)(i j:D):ℝ:=
 (∑r:D,sig r/w*derivIndex w Y a dy t r i j)+
 (∑r:D,sig r/w*tensorIndex w Y a t r i j)+
 (∑r:D,sig r/w*tensorIndex w Y a tᵀ r j i)
theorem actual_external_correction {w:ℝ}(hw:0<w)(Y:ℝ)(a dy:V)(t:T)(i j:D):
 extCorrection w Y a dy t i j=5*w*t i j*(∑k:D,a k*dy k)-2*w*Y*t i j*warpSq a:=by
 rw [extCorrection,actual_deriv_trace hw,actual_tensor_trace hw,actual_tensor_trace hw]
 simp only [Matrix.transpose_apply]
 ring
#print axioms actual_covInternal
#print axioms actual_covMixed
#print axioms actual_external_correction
end AdS5CFT4.Moduli.TenS5WarpedTT
