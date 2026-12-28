import AdS5CFT4.Moduli.TenS5GaugeBianchiWeighted
import AdS5CFT4.Moduli.TenS5TensorBianchiSource
/-! An obstruction to retaining *only* the SL6 metric/F5 and external
C2=Y_i B_i together with arbitrary gauge curvature. Actual covariant
D²Y=F_B Y, F_B=dA_B+A_B² (dimensionless connection). At Y=e5,
T=diag(t_i)>0, det=1, take F_B=f dx¹∧dx² J01 and external complex
B=b dx¹∧dx² e2. The physical retained first-order equations are
DB=−i T*_5B/L. Then G_(3,0)=Y_i DB_i=0 at this point. Bianchi/exterior
product splitting: *G has only (2,5),(3,4); its (5,3) derivative
consists solely of vertical curvature insertions D²Y (arbitrary
linear coefficients below, includes all signs). RHS i F5∧G has
(3,2)∧(2,1) plus (2,3)∧(3,0), with the latter zero. Original
hep-th/0003103 Eq3 F5(3,2)=−L³/2 (T⁻¹*F_B*T⁻¹)_ij∧DY_i∧DY_j.
1506.01385v2 Eq5.18 C2. This is restricted ansatz obstruction,
not failure of maximal E6 consistent truncation; omitted internal
C2/other modes or changed uplift may solve the mixed equation. -/
noncomputable section
namespace AdS5CFT4.Moduli.TensorGaugeObstruction
open Matrix Finset Real AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli.ScalarBianchiEuler (gaugeWeight)
open AdS5CFT4.Protected.KK.ThreeForm (Idx Slot sort5 signA)
open scoped Matrix BigOperators
def F01(f:ℝ):Mat:=fun i j=>if i=0 ∧ j=1 then f else if i=1 ∧ j=0 then -f else 0
lemma actual_F_skew(f:ℝ):skew (F01 f):=by
 intro i j;fin_cases i <;>fin_cases j <;>simp [F01]
lemma axis_single(j:I):cartAxis j=Pi.single j 1:=by funext i;simp [cartAxis,Pi.single_apply]
lemma actual_FY(f:ℝ):action (F01 f) (cartAxis 5)=0:=by
 unfold action;rw [axis_single,Matrix.mulVec_single_one]
 ext i;norm_num [Matrix.col,F01]
def Fext(f:ℝ)(μ ν:X):Mat:=if μ=1 ∧ ν=2 then F01 f else if μ=2 ∧ ν=1 then -F01 f else 0
lemma actual_curvature_annihilate(f:ℝ)(μ ν:X):action (Fext f μ ν) (cartAxis 5)=0:=by
 unfold Fext;split_ifs
 · exact actual_FY f
 · change (-F01 f)*ᵥcartAxis 5=0;rw [Matrix.neg_mulVec,show F01 f*ᵥcartAxis 5=0 from actual_FY f,neg_zero]
 · simp [action]
/-- In the actual (5,3) exterior derivative the only terms are these
curvature contractions. Each coefficient is linear in the inserted
vertical vector by multilinearity of the original angular form. -/
def curvRow(f:ℝ)(C:X→X→Vec→ₗ[ℝ] ℂ):ℂ:=∑μ:X,∑ν:X,C μ ν (action (Fext f μ ν) (cartAxis 5))
lemma actual_curv_zero(f:ℝ)(C:X→X→Vec→ₗ[ℝ] ℂ):curvRow f C=0:=by simp [curvRow,actual_curvature_annihilate]
lemma actual_diag_inv(t:Vec)(hp:∀i,0<t i):(diagonal t)⁻¹=diagonal (fun i=>(t i)⁻¹):=by
 apply Matrix.inv_eq_right_inv;rw [Matrix.diagonal_mul_diagonal]
 have E:(fun i:I=>t i*(t i)⁻¹)=fun _=>1:=by funext i;exact mul_inv_cancel₀ (hp i).ne'
 change diagonal (fun i=>t i*(t i)⁻¹)=1;rw [E];simp
lemma actual_weighted_entry(t:Vec)(hp:∀i,0<t i)(f:ℝ)(i j:I):
 gaugeWeight (diagonal t) (F01 f) i j=(t i)⁻¹*F01 f i j*(t j)⁻¹:=by
 unfold gaugeWeight;rw [actual_diag_inv t hp,Matrix.mul_diagonal,Matrix.diagonal_mul]
lemma actual_weighted_skew(t:Vec)(hp:∀i,0<t i)(f:ℝ):skew (gaugeWeight (diagonal t) (F01 f)):=by
 intro i j;rw [actual_weighted_entry t hp,actual_weighted_entry t hp,actual_F_skew f i j];ring
lemma actual_electric_axis(L:ℝ)(t:Vec)(hp:∀i,0<t i)(f:ℝ):
 electric4 L (gaugeWeight (diagonal t) (F01 f)) (cartAxis 0) (cartAxis 1)= -L^3*f/(t 0*t 1):=by
 rw [actual_electric_four_projection L _ (actual_weighted_skew t hp f),matPair_cart,actual_weighted_entry t hp]
 norm_num [F01,div_eq_mul_inv];ring
/-- Y·TB at the chosen point (independent Hodge coefficient of the
physical first-order equation). -/
def pureFlavor(t:Vec)(b:ℝ):ℝ:=dot (cartAxis 5) (action (diagonal t) (b•cartAxis 2))
lemma actual_pure_zero(t:Vec)(b:ℝ):pureFlavor t b=0:=by
 simp [pureFlavor,dot,action,Matrix.mulVec_diagonal,cartAxis,Pi.smul_apply,smul_eq_mul,mul_ite,ite_mul]
/-- Angular 2∧1 wedge in the actual F5(3,2)∧G(2,1) term. -/
def wedge3(L:ℝ)(M:Mat)(b:ℝ)(u v w:Vec):ℝ:=
 electric4 L M u v*(b*w 2)-electric4 L M u w*(b*v 2)+electric4 L M v w*(b*u 2)
lemma actual_wedge_axis(L:ℝ)(t:Vec)(hp:∀i,0<t i)(f b:ℝ):
 wedge3 L (gaugeWeight (diagonal t) (F01 f)) b (cartAxis 0) (cartAxis 1) (cartAxis 2)= -L^3*f*b/(t 0*t 1):=by
 unfold wedge3
 have A:cartAxis 2 2=1:=by simp [cartAxis]
 have B:cartAxis 1 2=0:=by norm_num [cartAxis]
 have C:cartAxis 0 2=0:=by norm_num [cartAxis]
 rw [A,B,C,actual_electric_axis L t hp]
 ring
def extPair:Slot:={1,2}
/-- (*dx1∧dx2)∧(dx1∧dx2) equals the positive external
volume form, true orientation in the original Lorentz frame. -/
lemma actual_ext_sign:sort5 extPairᶜ extPair*signA extPair=1:=by decide
/-- m multiplies the other (2,3)∧(3,0) magnetic term (including
its wedge/Hodge factor); no value for m is assumed. -/
def rhs53(L:ℝ)(t:Vec)(f b:ℝ)(m:ℂ):ℂ:=
 Complex.I*((sort5 extPairᶜ extPair*signA extPair:ℤ):ℂ)*(wedge3 L (gaugeWeight (diagonal t) (F01 f)) b (cartAxis 0) (cartAxis 1) (cartAxis 2):ℂ)+m*((-Complex.I/(L:ℂ))*(pureFlavor t b:ℂ))
theorem actual_rhs53(L:ℝ)(t:Vec)(hp:∀i,0<t i)(f b:ℝ)(m:ℂ):
 rhs53 L t f b m= -Complex.I*((L^3*f*b/(t 0*t 1):ℝ):ℂ):=by
 rw [rhs53,actual_ext_sign,actual_wedge_axis L t hp,actual_pure_zero]
 push_cast;ring
theorem actual_obstruction {L:ℝ}(lp:0<L)(t:Vec)(hp:∀i,0<t i)(_det:∏i,t i=1)
 (f b:ℝ)(hf:f≠0)(hb:b≠0)(C:X→X→Vec→ₗ[ℝ] ℂ)(m:ℂ):
 curvRow f C≠rhs53 L t f b m:=by
 rw [actual_curv_zero,actual_rhs53 L t hp]
 have N:L^3*f*b/(t 0*t 1)≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ lp.ne') hf) hb) (mul_ne_zero (hp 0).ne' (hp 1).ne')
 exact Ne.symm (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by exact_mod_cast N))
#print axioms actual_FY
#print axioms actual_curv_zero
#print axioms actual_electric_axis
#print axioms actual_pure_zero
#print axioms actual_rhs53
#print axioms actual_obstruction
end AdS5CFT4.Moduli.TensorGaugeObstruction
