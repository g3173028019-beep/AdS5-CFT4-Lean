import AdS5CFT4.Gauge.KKNonAbelianAngularHodge
/-! Selected actual IIB magnetic five-form Bianchi component, two
horizontal and four vertical legs. The full gauged angular
volume exterior derivative contributes +i_{FY}ω₅. The genuine
internal d(*_{S5}(dY^i∧dY^j))=4 i_{Kij}ω₅ and full SO6 skew
generator resolution show the exact cancellation in 4ω₅−F∧ω₃
at these six legs. No full mixed Hodge five-form or remaining
(4H,2V) Maxwell/CS equations inferred. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

def cartAxis(i:I):Vec:=fun j=>if j=i then 1 else 0
theorem cart_axis_dot(y:Vec)(i:I):dot y (cartAxis i)=y i:=by
  unfold dot cartAxis
  simp [mul_ite,Finset.sum_ite_eq']
theorem actual_cart_generator(y:Vec)(i j a:I):
    generator (cartAxis i) (cartAxis j) y a=y i*(if a=j then 1 else 0)-y j*(if a=i then 1 else 0):=by
  unfold generator
  rw [cart_axis_dot,cart_axis_dot]
  simp [cartAxis,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem actual_skew_generator_resolution(F:Mat)(hf:skew F)(y:Vec):
    (∑i:I,∑j:I,(F j i/2)•generator (cartAxis i) (cartAxis j) y)=action F y:=by
  funext a
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,actual_cart_generator]
  have E(i j:I):F j i/2*(y i*(if a=j then 1 else 0)-y j*(if a=i then 1 else 0))=
      (if j=a then F a i/2*y i else 0)-(if i=a then F j a/2*y j else 0):=by
    by_cases h:j=a <;> by_cases k:i=a <;> simp_all [eq_comm] <;>ring
  simp_rw [E,Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_comm (f:=fun i j=>if i=a then F j a/2*y j else 0)]
  simp
  have P(i:I):F i a/2*y i= -(F a i/2*y i):=by rw [hf i a];ring
  simp_rw [P,Finset.sum_neg_distrib,sub_neg_eq_add]
  unfold action Matrix.mulVec dotProduct
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def omegaLinear(y a b c d:Vec):Vec→ₗ[ℝ] ℝ where
  toFun w:=omega5 y w a b c d
  map_add' u v:=det_second_add y u v a b c d
  map_smul' s u:=det_second_smul y u a b c d s

theorem actual_summed_dOmega(F:Mat)(hf:skew F)(y a b c d:Vec)(hy:unit y)
    (ha:tangent y a)(hb:tangent y b)(hc:tangent y c)(hd:tangent y d):
    (∑i:I,∑j:I,F j i/2*dOmega3 (cartAxis i) (cartAxis j) y a b c d)=
      4*omega5 y (action F y) a b c d:=by
  simp_rw [actual_dOmega3_Hodge y (cartAxis _) (cartAxis _) a b c d hy ha hb hc hd]
  have J:=congrArg (omegaLinear y a b c d) (actual_skew_generator_resolution F hf y)
  simp only [map_sum,map_smul,smul_eq_mul] at J
  change (∑i:I,∑j:I,F j i/2*omega5 y (generator (cartAxis i) (cartAxis j) y) a b c d)=
    omega5 y (action F y) a b c d at J
  rw [←J]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem omega5_second_zero(y h a b c:Vec):omega5 y h 0 a b c=0:=by
  unfold omega5
  apply det6_zero_row _ (2:I)
  simp

/-- Pair-bracket part of the actual exterior derivative of the
angular volume in six vector slots. All fifteen pair signs and
remaining arguments are retained. The derivative-of-evaluation
terms vanish in the HHVVVV component, because deleting one
argument leaves at least one horizontal argument (DY=0). -/
def exteriorBracket(y:Vec)(w:I→Vec)(K:I→I→Vec):ℝ:=
    -omega5 y (K 0 1) (w 2) (w 3) (w 4) (w 5)+
      omega5 y (K 0 2) (w 1) (w 3) (w 4) (w 5)-
      omega5 y (K 0 3) (w 1) (w 2) (w 4) (w 5)+
      omega5 y (K 0 4) (w 1) (w 2) (w 3) (w 5)-
      omega5 y (K 0 5) (w 1) (w 2) (w 3) (w 4)-
      omega5 y (K 1 2) (w 0) (w 3) (w 4) (w 5)+
      omega5 y (K 1 3) (w 0) (w 2) (w 4) (w 5)-
      omega5 y (K 1 4) (w 0) (w 2) (w 3) (w 5)+
      omega5 y (K 1 5) (w 0) (w 2) (w 3) (w 4)-
      omega5 y (K 2 3) (w 0) (w 1) (w 4) (w 5)+
      omega5 y (K 2 4) (w 0) (w 1) (w 3) (w 5)-
      omega5 y (K 2 5) (w 0) (w 1) (w 3) (w 4)-
      omega5 y (K 3 4) (w 0) (w 1) (w 2) (w 5)+
      omega5 y (K 3 5) (w 0) (w 1) (w 2) (w 4)-
      omega5 y (K 4 5) (w 0) (w 1) (w 2) (w 3)

theorem actual_HHVVVV_exterior(y a b c d:Vec)(K:I→I→Vec):
    exteriorBracket y ![0,0,a,b,c,d] K= -omega5 y (K 0 1) a b c d:=by
  unfold exteriorBracket
  simp [omega5_second_zero]

theorem actual_HH_angular_volume {B:Base→Conn}{D:X→Conn}{x:Base}(j:xJet B D x)
    (y a b c d:Vec)(μ ν:X)(K:I→I→Vec)(hk:K 0 1=liftedBracket B x y μ ν):
    exteriorBracket y ![0,0,a,b,c,d] K=omega5 y (action (curvature (B x) D μ ν) y) a b c d:=by
  rw [actual_HHVVVV_exterior,hk]
  have E:liftedBracket B x y μ ν= -action (curvature (B x) D μ ν) y:=by
    funext i
    exact actual_nonabelian_bracket j y μ ν i
  rw [E]
  unfold omega5
  rw [←neg_one_smul ℝ (action (curvature (B x) D μ ν) y),det_second_smul]
  ring

theorem actual_magnetic_Bianchi_slice {B:Base→Conn}{D:X→Conn}{x:Base}(j:xJet B D x)
    (y a b c d:Vec)(μ ν:X)(K:I→I→Vec)(hk:K 0 1=liftedBracket B x y μ ν)
    (hy:unit y)(ha:tangent y a)(hb:tangent y b)(hc:tangent y c)(hd:tangent y d)
    (hs:∀μ,skew (B x μ))(hsd:∀μ ν,skew (D μ ν)):
    4*exteriorBracket y ![0,0,a,b,c,d] K-
      (∑i:I,∑j:I,curvature (B x) D μ ν j i/2*dOmega3 (cartAxis i) (cartAxis j) y a b c d)=0:=by
  rw [actual_HH_angular_volume j y a b c d μ ν K hk,
      actual_summed_dOmega _ (curvature_skew (B x) D hs hsd μ ν) y a b c d hy ha hb hc hd]
  ring
#print axioms actual_skew_generator_resolution
#print axioms actual_summed_dOmega
#print axioms actual_HH_angular_volume
#print axioms actual_magnetic_Bianchi_slice
end AdS5CFT4.Gauge.KKNonAbelian
