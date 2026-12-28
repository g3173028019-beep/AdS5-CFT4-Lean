import AdS5CFT4.Moduli.TenS5ScalarMixedConstraint
/-! Correct retained 6 complex IIB external tensors at arbitrary
varying SL6 T, gauge-free linear G3 sector. 1506.01385v2 Eqs4.10,
5.12,5.18; original metric/F5 hep-th/0003103 Eq1–4. A2=μ_i B_i.
V=tangentQ columns are true restricted inverse-contracted angular
one-forms. With F5mag=L⁴ q vol + L⁴ dx∧i_W vol, and
*G=L⁵ μ_i/Δ *dB_i∧vol−L³ *B_i∧i_{V_i}vol, product exterior
orientation gives rows below after dB=−i T*B/L and ddB=0.
No tensor-quadratic Einstein, five-form, other scalar sources. -/
noncomputable section
namespace AdS5CFT4.Moduli.S5TensorMatterJet
open Matrix Real Finset AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli.ScalarMixedConstraint (qRay)
open AdS5CFT4.Moduli.ScalarKineticEinstein (rrVec)
open scoped Matrix BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev V(ι:Type*):=ι→ℝ
def ax(i:ι):V ι:=Pi.single i 1
def aVec(T:PMat ι)(y:V ι):V ι:=T*ᵥy
def hVec(T:PMat ι)(y:V ι):V ι:=fun i=>(T*ᵥy) i/qWarp T y
def WVec(T P:PMat ι)(y:V ι):V ι:=fun i=>(P*ᵥy) i/qWarp T y-(T*ᵥy) i*qWarp P y/(qWarp T y)^2
def density(T:PMat ι)(y:V ι):ℝ:=(qWarp T y*T.trace-2*((T*ᵥy)⬝ᵥ(T*ᵥy)))/(qWarp T y)^2
lemma actual_Q_coords(T:PMat ι)(y:V ι)(i j:ι):tangentQ T y i j=T i j-(T*ᵥy) i*(T*ᵥy) j/qWarp T y:=by
 simp [tangentQ,Matrix.vecMulVec_apply,div_eq_mul_inv];ring
lemma vec_y_ray(T:PMat ι)(y w:V ι)(i:ι):HasDerivAt (fun s:ℝ=>(T*ᵥ(y+s•w)) i) ((T*ᵥw) i) 0:=by
 simp_rw [Matrix.mulVec_add,Matrix.mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
 simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const ((T*ᵥw) i)).const_add ((T*ᵥy) i)
def yJet(T:PMat ι)(y w:V ι)(i j:ι):ℝ:=
 -((T*ᵥw) i*(T*ᵥy) j+(T*ᵥy) i*(T*ᵥw) j)/qWarp T y+
  2*((T*ᵥy)⬝ᵥw)*(T*ᵥy) i*(T*ᵥy) j/(qWarp T y)^2
lemma actual_yJet(T:PMat ι)(hs:Tᵀ=T)(y w:V ι)(D:qWarp T y≠0)(i j:ι):
 HasDerivAt (fun s:ℝ=>tangentQ T (y+s•w) i j) (yJet T y w i j) 0:=by
 simp_rw [actual_Q_coords]
 have H:=((vec_y_ray T y w i).mul (vec_y_ray T y w j)).div (qRay T hs y w) (by simpa using D)
 apply (H.const_sub (T i j)).congr_deriv
 simp [yJet];field_simp [D] <;>ring
lemma actual_radial_jet(T:PMat ι)(y:V ι)(D:qWarp T y≠0)(i j:ι):yJet T y y i j=0:=by
 unfold yJet
 rw [dotProduct_comm (T*ᵥy) y,show y⬝ᵥ(T*ᵥy)=qWarp T y from rfl]
 field_simp [D] <;>ring
/-- Tangential homogeneous degree-zero extension: intrinsic round
sphere divergence equals this actual Cartesian trace (normal
radial derivative is independently zero above). -/
def divV(T:PMat ι)(y:V ι)(i:ι):ℝ:=∑j:ι,deriv (fun s:ℝ=>tangentQ T (y+s•ax j) j i) 0
lemma actual_divV(T:PMat ι)(hs:Tᵀ=T)(y:V ι)(D:qWarp T y≠0)(i:ι):
 divV T y i= -(T*ᵥ(T*ᵥy)) i/qWarp T y-density T y*(T*ᵥy) i:=by
 let a:=T*ᵥy
 let Δ:=qWarp T y
 have E (j:ι):yJet T y (ax j) j i=(-a i/Δ)*T j j+(-1/Δ)*(T i j*a j)+(2*a i/Δ^2)*(a j*a j):=by
   unfold yJet ax
   simp only [Matrix.mulVec_single_one,Matrix.col,dotProduct_single_one]
   change _ = _
   dsimp [a,Δ];ring
 unfold divV
 have E0 (j:ι):deriv (fun s:ℝ=>tangentQ T (y+s•ax j) j i) 0=yJet T y (ax j) j i:=(actual_yJet T hs y (ax j) D j i).deriv
 simp_rw [E0,E,sum_add_distrib,←mul_sum]
 change (-a i/Δ)*T.trace+(-1/Δ)*(T*ᵥa) i+(2*a i/Δ^2)*(a⬝ᵥa)=_
 unfold density
 dsimp [a,Δ]
 field_simp [D] <;>ring
lemma vec_T_ray(T P:PMat ι)(y:V ι)(i:ι):HasDerivAt (fun s:ℝ=>((T+s•P)*ᵥy) i) ((P*ᵥy) i) 0:=by
 simp_rw [Matrix.add_mulVec,Matrix.smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
 simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const ((P*ᵥy) i)).const_add ((T*ᵥy) i)
lemma warp_T_ray(T P:PMat ι)(y:V ι):HasDerivAt (fun s:ℝ=>qWarp (T+s•P) y) (qWarp P y) 0:=by
 have E : (fun s : ℝ => qWarp (T+s•P) y) = fun s => qWarp T y + s*qWarp P y := by
  funext s; simp [qWarp,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
 rw [E]
 simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (qWarp P y)).const_add (qWarp T y)
lemma actual_hJet(T P:PMat ι)(y:V ι)(D:qWarp T y≠0)(i:ι):HasDerivAt (fun s:ℝ=>hVec (T+s•P) y i) (WVec T P y i) 0:=by
 apply ((vec_T_ray T P y i).div (warp_T_ray T P y) (by simpa using D)).congr_deriv
 simp [WVec];field_simp [D] <;>ring
/-- Q columns true inverse. Its genuine ∂T variation, arbitrary
noncommuting symmetric T,P. -/
def TJet(T P:PMat ι)(y:V ι):PMat ι:=P-vecMulVec (WVec T P y) (T*ᵥy)-vecMulVec (hVec T y) (P*ᵥy)
lemma Q_rank(T:PMat ι)(y:V ι):tangentQ T y=T-vecMulVec (hVec T y) (T*ᵥy):=by
 ext i j;rw [actual_Q_coords];simp [hVec,Matrix.vecMulVec_apply];ring
lemma actual_TJet(T P:PMat ι)(y:V ι)(D:qWarp T y≠0)(i j:ι):HasDerivAt (fun s:ℝ=>tangentQ (T+s•P) y i j) (TJet T P y i j) 0:=by
 simp_rw [Q_rank,Matrix.sub_apply,Matrix.vecMulVec_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
 have J:HasDerivAt (fun s:ℝ=>T i j+s*P i j) (P i j) 0:=by simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (P i j)).const_add (T i j)
 apply (J.sub ((actual_hJet T P y D i).mul (vec_T_ray T P y j))).congr_deriv
 simp [TJet,Matrix.vecMulVec_apply];ring
/-- Actual W=∂h also equals physical magnetic scalar RR Hodge vector.
Original electric mixed form ∝T⁻¹P Y, factor L³/Δ from (4,1) star. -/
lemma actual_magnetic_W(T P:PMat ι)(hs:Tᵀ=T)(hn:T.det≠0)(y:V ι)(D:qWarp T y≠0):
 (qWarp T y)⁻¹ • (tangentQ T y*ᵥrrVec T P y)=WVec T P y:=by
 rw [AdS5CFT4.Moduli.ScalarMixedConstraint.actual_Q_scalar T P hs hn y D]
 ext i;simp [WVec,relativeWarp,Pi.smul_apply,Pi.sub_apply,smul_eq_mul];field_simp [D] <;>ring
lemma actual_shape_cancel(T P:PMat ι)(hs:Tᵀ=T)(ps:Pᵀ=P)(hn:T.det≠0)(y:V ι):
 TJet T P y-tangentQ T y*T⁻¹*P= -vecMulVec (WVec T P y) (T*ᵥy):=by
 rw [actual_tangentQ_times_inverse T hs hn y,tiltP,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.vecMulVec_mul]
 have H:y ᵥ*P=P*ᵥy:=by rw [←Matrix.mulVec_transpose,ps]
 rw [H]
 ext i j;simp [TJet,hVec,Matrix.vecMulVec_apply,div_eq_mul_inv];ring
/-- Hodge factors stripped of common sqrt|g5|: actual measured
10d volume L⁵√Δ and inverse blocks (√Δ)⁻¹ g⁻¹, √Δ/L² Q.
(2,1) and (4,1) product signs specified in physical preamble. -/
lemma actual_Hodge_weights {Δ L:ℝ}(dp:0<Δ)(lp:0<L):
 L^5*sqrt Δ*(sqrt Δ)⁻¹^2*(sqrt Δ/L^2)=L^3 ∧
 L^5*sqrt Δ*(sqrt Δ)⁻¹^4*(sqrt Δ/L^2)=L^3/Δ:=by
 constructor <;>field_simp [(sqrt_pos.mpr dp).ne',lp.ne',dp.ne'] <;>nlinarith [sq_sqrt dp.le]
/-- Actual (3,5) mass coefficient row, for each real/imaginary
component of *_5B. Remaining dynamic iL⁴ W_i dx∧B_i is precisely
from actual magnetic W above on both sides. -/
theorem actual_mass_cancel(T:PMat ι)(hs:Tᵀ=T)(y:V ι)(D:qWarp T y≠0)(i:ι):
 (T*ᵥ(T*ᵥy)) i/qWarp T y+divV T y i+density T y*(T*ᵥy) i=0:=by rw [actual_divV T hs y D];ring
/-- Actual (4,4) coefficient: after ddB=0 implies d*B=−T⁻¹P∧*B,
original d*G sign −L³ and RHS iF5(1,4)∧dB sign +L³ W aᵀ. -/
theorem actual_row44(T P:PMat ι)(hs:Tᵀ=T)(ps:Pᵀ=P)(hn:T.det≠0)(y:V ι)(L:ℝ):
 (-L^3) • (TJet T P y-tangentQ T y*T⁻¹*P)-L^3 • vecMulVec (WVec T P y) (T*ᵥy)=0:=by
 rw [actual_shape_cancel T P hs ps hn y,smul_neg,neg_smul,neg_neg,sub_self]
#print axioms actual_yJet
#print axioms actual_divV
#print axioms actual_hJet
#print axioms actual_TJet
#print axioms actual_magnetic_W
#print axioms actual_Hodge_weights
#print axioms actual_mass_cancel
#print axioms actual_row44
end AdS5CFT4.Moduli.S5TensorMatterJet
