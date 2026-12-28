import AdS5CFT4.Protected.Mixed22ppProtectedTwist

/-! Conditional quantum Ward reconstruction with the explicit
finite-rank SPO free twisted boundary just computed from measured
Gaussian coefficients. For a candidate of degree at most two in
both R roots that has exactly this supplied protected boundary,
the remaining fiber is a single polarization-independent scalar
times the universal Ward prefactor. The supposition of coupling-
independent protected boundary data is kept as a physical premise;
nothing here claims nonrenormalization or fixes the dynamical scalar. -/
noncomputable section
open Polynomial
open scoped Polynomial.Bivariate
namespace AdS5CFT4.Protected.OneBridge
open AdS5CFT4.SUSY.MixedWard

def wardPref22p(z w a b:ℂ):ℂ:=(1-z*a)*(1-w*a)*(1-z*b)*(1-w*b)

theorem measured_ward_reconstruction(N p:ℕ){z w:ℂ}(hz:z≠0)(hw:w≠0)(hz1:z≠1)(hw1:w≠1)(hne:z≠w)
 (P:ℂ[X][Y])(hd:bidegLE P 2)
 (H:Boundary P z⁻¹ w⁻¹ (twistPoly N p w) (twistPoly N p z)):
 ∃! c:ℂ,∀a b:ℂ,P.evalEval a b=(spoFiber N p z w).evalEval a b+wardPref22p z w a b*c:=by
 let D:=P-spoFiber N p z w
 have B:=actual_four_boundaries N p hz hw hz1 hw1
 have H0:∀x:ℂ,D.evalEval x z⁻¹=0∧D.evalEval x w⁻¹=0∧D.evalEval z⁻¹ x=0∧D.evalEval w⁻¹ x=0:=by
  intro x
  obtain ⟨H1,H2,H3,H4⟩:=H x
  obtain ⟨B1,B2,B3,B4⟩:=B x
  simp only [D,evalEval_sub,H1,H2,H3,H4,B1,B2,B3,B4,sub_self,and_self]
 have deg:bidegLE D 2:=by
  have E:=free_fiber_degree N p z w
  refine ⟨?_,?_⟩
  · unfold D
    exact (natDegree_sub_le _ _).trans (max_le hd.1 E.1)
  · unfold D
    rw [map_sub]
    exact (natDegree_sub_le _ _).trans (max_le hd.2 E.2)
 obtain ⟨Q,E,U⟩:=four_factor (fun h=>hne (inv_injective h)) (pointwise_four D z⁻¹ w⁻¹ H0)
 obtain ⟨c,K⟩:=quotient_degree_two E deg
 have M:P=spoFiber N p z w+wardProduct z⁻¹ w⁻¹*CC c:=by
  have H1:P-spoFiber N p z w=wardProduct z⁻¹ w⁻¹*CC c:=by rw [←K];exact E
  rw [sub_eq_iff_eq_add.mp H1,add_comm]
 have E1(a b:ℂ):P.evalEval a b=(spoFiber N p z w).evalEval a b+wardPref22p z w a b*(c/(z*w)^2):=by
  rw [M,evalEval_add,evalEval_mul,evalEval_CC]
  unfold wardPref22p
  rw [normalized_pref hz hw]
  field_simp [hz,hw] <;>ring
 refine ⟨c/(z*w)^2,E1,?_⟩
 intro d hd'
 have A:=hd' 0 0
 have Cc:=E1 0 0
 unfold wardPref22p at A Cc
 norm_num at A Cc
 linear_combination Cc-A

#print axioms measured_ward_reconstruction
end AdS5CFT4.Protected.OneBridge
