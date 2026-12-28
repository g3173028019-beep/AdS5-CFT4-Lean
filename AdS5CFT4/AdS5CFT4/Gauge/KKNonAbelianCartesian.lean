import AdS5CFT4.Gauge.KKNonAbelianElectricForm
/-! Generic Cartesian testing of a real matrix at unit sphere
points and their tangent planes, independent of determinant
or Pfaffian expressions. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

theorem cart_unit(i:I):unit (cartAxis i):=by
  unfold unit
  rw [cart_axis_dot]
  simp [cartAxis]
theorem cart_tangent(i j:I)(h:i≠j):tangent (cartAxis i) (cartAxis j):=by
  unfold tangent
  rw [cart_axis_dot]
  simp [cartAxis,Ne.symm h]
theorem matPair_cart(Z:Mat)(i j:I):matPair Z (cartAxis i) (cartAxis j)=Z i j:=by
  unfold matPair
  rw [dot_comm,cart_axis_dot]
  simp [action,Matrix.mulVec,dotProduct,cartAxis,mul_ite,Finset.sum_ite_eq']

def spare(i j:I):I:=if i=0 ∨ j=0 then if i=1 ∨ j=1 then 2 else 1 else 0
theorem spare_distinct(i j:I):spare i j≠i ∧ spare i j≠j:=by
  fin_cases i <;>fin_cases j <;> decide

theorem all_angular_pairs_zero_iff(M:Mat):
    (∀y a b:Vec,unit y→tangent y a→tangent y b→matPair M a b=0)↔M=0:=by
  constructor
  · intro H
    ext i j
    let k:=spare i j
    have S:=spare_distinct i j
    have J:=H (cartAxis k) (cartAxis i) (cartAxis j) (cart_unit k)
      (cart_tangent k i S.1) (cart_tangent k j S.2)
    rw [matPair_cart] at J
    exact J
  · intro H y a b hy ha hb
    rw [H]
    simp [matPair,action,dot]

theorem generic_unit_source_conversion{L:ℝ}(hL:L≠0)(Z C:Mat):
    Z+L•C=0 ↔ L•Z= -(L^2)•C:=by
  constructor
  · intro H
    have H1:=congrArg (fun M:Mat=>L•M) H
    simpa only [smul_add,smul_smul,pow_two,smul_zero,add_eq_zero_iff_eq_neg,neg_smul] using H1
  · intro H
    ext i j
    have J:=congrFun (congrFun H i) j
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.neg_apply] at J
    change Z i j+L*C i j=0
    apply (mul_left_cancel₀ hL)
    linear_combination J
#print axioms all_angular_pairs_zero_iff
#print axioms generic_unit_source_conversion
end AdS5CFT4.Gauge.KKNonAbelian
