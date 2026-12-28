import AdS5CFT4.Gauge.KKNonAbelianFiveFormSlice
noncomputable section
namespace AdS5CFT4.Moduli.S5GeneralizedFluxFrame
open Matrix AdS5CFT4.Gauge.KKNonAbelian
open scoped Matrix
 
def residual4(e z:ℝ)(y u v a b c d:Vec):ℝ:=e*4*omega5 y (generator u v y) a b c d-z*dOmega3 u v y a b c d
lemma actual_residual(e z:ℝ)(y u v a b c d:Vec)(hy:unit y)(ha:tangent y a)(hb:tangent y b)(hc:tangent y c)(hd:tangent y d):
 residual4 e z y u v a b c d=(e-z)*4*omega5 y (generator u v y) a b c d:=by
 unfold residual4
 rw [actual_dOmega3_Hodge y u v a b c d hy ha hb hc hd];ring
lemma actual_consistent_three(e:ℝ)(y u v a b c d:Vec)(hy:unit y)(ha:tangent y a)(hb:tangent y b)(hc:tangent y c)(hd:tangent y d):
 residual4 e e y u v a b c d=0:=by rw [actual_residual e e y u v a b c d hy ha hb hc hd];ring
 
def residual5(e z:ℝ)(y u v p a b c d f:Vec):ℝ:=
 residual4 e z y u v b c d f*dot p a-residual4 e z y u v a c d f*dot p b+
 residual4 e z y u v a b d f*dot p c-residual4 e z y u v a b c f*dot p d+
 residual4 e z y u v a b c d*dot p f
lemma actual_consistent_five(e:ℝ)(y u v p a b c d f:Vec)(hy:unit y)(ha:tangent y a)(hb:tangent y b)(hc:tangent y c)(hd:tangent y d)(hf:tangent y f):
 residual5 e e y u v p a b c d f=0:=by
 unfold residual5
 rw [actual_consistent_three e y u v b c d f hy hb hc hd hf,actual_consistent_three e y u v a c d f hy ha hc hd hf,actual_consistent_three e y u v a b d f hy ha hb hd hf,actual_consistent_three e y u v a b c f hy ha hb hc hf,actual_consistent_three e y u v a b c d hy ha hb hc hd];ring
 
def dRho(p y a b:Vec):ℝ:=deriv (fun t:ℝ=>dot p b+0*dot y (t•a)) 0-deriv (fun t:ℝ=>dot p a+0*dot y (t•b)) 0
lemma actual_doublet_closed(p y a b:Vec):dRho p y a b=0:=by simp [dRho]
lemma det_cart_basis:det6 ![cartAxis 0,cartAxis 1,cartAxis 2,cartAxis 3,cartAxis 4,cartAxis 5]=1:=by
 have E:(![cartAxis 0,cartAxis 1,cartAxis 2,cartAxis 3,cartAxis 4,cartAxis 5]:I→Vec)=fun i=>cartAxis i:=by funext i;fin_cases i <;>rfl
 rw [E,det6]
 have M:Matrix.of (fun i:I=>cartAxis i)=1:=by ext i j;simp [cartAxis,Matrix.one_apply,eq_comm]
 rw [M,Matrix.det_one]
lemma cart_unit(i:I):unit (cartAxis i):=by unfold unit;rw [cart_axis_dot];simp [cartAxis]
lemma cart_tangent(i j:I)(h:i≠j):tangent (cartAxis i) (cartAxis j):=by unfold tangent;rw [cart_axis_dot];simp [cartAxis,Ne.symm h]
/- Related conventions in arXiv:1401.3360v1. -/
theorem three_frame_residual:residual4 (-1) 1 (cartAxis 0) (cartAxis 0) (cartAxis 1) (cartAxis 2) (cartAxis 3) (cartAxis 4) (cartAxis 5)= -8:=by
 rw [actual_residual _ _ _ _ _ _ _ _ _ (cart_unit 0) (cart_tangent 0 2 (by decide)) (cart_tangent 0 3 (by decide)) (cart_tangent 0 4 (by decide)) (cart_tangent 0 5 (by decide))]
 have G:generator (cartAxis 0) (cartAxis 1) (cartAxis 0)=cartAxis 1:=by
  unfold generator;rw [cart_axis_dot,cart_axis_dot];norm_num [cartAxis]  
 rw [G];unfold omega5;rw [det_cart_basis];norm_num
#print axioms actual_residual
#print axioms actual_consistent_three
#print axioms actual_consistent_five
#print axioms actual_doublet_closed
#print axioms three_frame_residual
end AdS5CFT4.Moduli.S5GeneralizedFluxFrame
