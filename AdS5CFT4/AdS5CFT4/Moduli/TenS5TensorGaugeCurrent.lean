import AdS5CFT4.Moduli.TenS5GaugeBianchiWeighted
/-! Actual tensor source of selected IIB dF5=H3∧F3 (4,2), with
B_NS=Y_i U_i, C2=Y_i V_i, ordinary covariant angular basis. Only
(2,1)∧(2,1) contributes; crossing one vertical past two external
indices has positive sign. The independent first-order action
(V_i∧DU_i−U_i∧DV_i)/(2L) together with tensor mass term
−T_ij(U_i∧*U_j+V_i∧*V_j)/(2L²) has DU=T*V/L,DV=−T*U/L.
Previous actual nonround F5 LHS is supplied; no neglected additional
E6 modes assumed absent. 1506.01385v2 Eq4.11,4.15,5.18. -/
noncomputable section
namespace AdS5CFT4.Moduli.TensorGaugeCurrent
open Matrix Finset Real AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli.GaugeBianchiWeighted
open scoped Matrix BigOperators
abbrev Two:=X→X→ℝ
/-- Original 2∧2 wedge evaluated on four ordered vectors. -/
def wedge4(A B:Two)(a b c d:X):ℝ:=
 A a b*B c d-A a c*B b d+A a d*B b c+A b c*B a d-A b d*B a c+A c d*B a b
lemma wedge_sym(A B:Two)(a b c d:X):wedge4 A B a b c d=wedge4 B A a b c d:=by unfold wedge4;ring
def current(U V:I→Two)(a b c d:X):Mat:=fun i j=>wedge4 (U i) (V j) a b c d-wedge4 (U j) (V i) a b c d
lemma current_skew(U V:I→Two)(a b c d:X):skew (current U V a b c d):=by intro i j;unfold current;ring
def raw42(U V:I→Two)(a b c d:X)(w z:Vec):ℝ:=∑i:I,∑j:I,wedge4 (U i) (V j) a b c d*(w i*z j-w j*z i)
theorem actual_source(U V:I→Two)(a b c d:X)(w z:Vec):raw42 U V a b c d w z=matPair (current U V a b c d) w z:=by
 unfold raw42;rw [matPair_sum];unfold current
 simp_rw [mul_sub,sub_mul,sum_sub_distrib]
 congr 1;rw [sum_comm]
/-- Actual projected sourced residual, in units used by previous
verified nonround Yang–Mills reduction. -/
theorem actual_sourced_gauge {L:ℝ}(lp:0<L)(T Z C:Mat)(hz:skew Z)(F:X→X→Mat)(hf:∀a b,skew (F a b))
 (a b c d:X)(U V:I→Two)(y w z:Vec)(D:dot y (action T y)≠0)(hy:unit y)(hw:tangent y w)(hz':tangent y z):
 full4T L T Z C F a b c d y w z-raw42 U V a b c d w z=
 -matPair ((L^3)•YMrow L Z C F a b c d+current U V a b c d) w z:=by
 rw [actual_nonround_gauge_projection lp T Z C hz F hf a b c d y w z D hy hw hz',actual_source,matPair_add,matPair_smul];ring
/-- The actual tangential projection loses no skew current components. -/
theorem actual_gauge_iff {L:ℝ}(lp:0<L)(T Z C:Mat)(hz:skew Z)(F:X→X→Mat)(hf:∀a b,skew (F a b))
 (a b c d:X)(U V:I→Two)(D:∀y,unit y→dot y (action T y)≠0):
 (∀y w z:Vec,unit y→tangent y w→tangent y z→full4T L T Z C F a b c d y w z-raw42 U V a b c d w z=0) ↔
 (L^3)•YMrow L Z C F a b c d+current U V a b c d=0:=by
 rw [←all_angular_pairs_zero_iff]
 constructor
 · intro H y w z hy hw hz'
   have E:=H y w z hy hw hz'
   rw [actual_sourced_gauge lp T Z C hz F hf a b c d U V y w z (D y hy) hy hw hz'] at E
   exact neg_eq_zero.mp E
 · intro H y w z hy hw hz'
   rw [actual_sourced_gauge lp T Z C hz F hf a b c d U V y w z (D y hy) hy hw hz',H y w z hy hw hz',neg_zero]
/-- Physical pair generator δA_A(p,q) = s, δA_A(q,p)=−s in the
remaining external direction orthogonal to a,b,c,d; δA_B=δA_A/L.
This literally lists its four signed A U V terms in the original
first-order action. base includes the derivative terms independent of s. -/
def topPath(L base:ℝ)(U V:I→Two)(a b c d:X)(p q:I)(s:ℝ):ℝ:=
 base+(s/L)*(wedge4 (V p) (U q) a b c d-wedge4 (V q) (U p) a b c d-wedge4 (U p) (V q) a b c d+wedge4 (U q) (V p) a b c d)/(2*L)
lemma actual_topPath {L:ℝ}(lp:0<L)(base:ℝ)(U V:I→Two)(a b c d:X)(p q:I):
 topPath L base U V a b c d p q=fun s=>base+s*(-current U V a b c d p q/L^2):=by
 funext s;unfold topPath current
 rw [wedge_sym (V p) (U q),wedge_sym (V q) (U p)]
 field_simp [lp.ne'] <;>ring
/-- Actual five-dimensional gauge variation for an independent
antisymmetric pair; no extra factor of two from ordered labels. -/
theorem actual_topVariation {L:ℝ}(lp:0<L)(base:ℝ)(U V:I→Two)(a b c d:X)(p q:I):
 HasDerivAt (topPath L base U V a b c d p q) (-current U V a b c d p q/L^2) 0:=by
 rw [actual_topPath lp base U V a b c d p q]
 simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (-current U V a b c d p q/L^2)).const_add base
/-- Same source in the physical gauge units A_A=L A_B. -/
theorem actual_units {L:ℝ}(lp:0<L)(E S:Mat):
 (L^3)•E+S=0↔L•E= -(L^2)⁻¹•S:=by
 constructor
 · intro H;ext i j
   have A:=congrFun (congrFun H i) j
   simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at A
   simp only [Matrix.smul_apply,smul_eq_mul,Matrix.neg_apply]
   field_simp [lp.ne'] <;>linear_combination A
 · intro H;ext i j
   have A:=congrFun (congrFun H i) j
   simp only [Matrix.smul_apply,smul_eq_mul,Matrix.neg_apply] at A
   simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
   field_simp [lp.ne'] at A
   linear_combination A
#print axioms actual_source
#print axioms actual_sourced_gauge
#print axioms actual_gauge_iff
#print axioms actual_topVariation
#print axioms actual_units
end AdS5CFT4.Moduli.TensorGaugeCurrent
