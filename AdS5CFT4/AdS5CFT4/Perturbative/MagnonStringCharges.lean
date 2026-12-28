import AdS5CFT4.Perturbative.MagnonStringExterior
/-! # The original constituent quantum numbers fuse exactly.
Define each fundamental charge using its actual pair of exterior roots,
with the negative root of j equal to the positive root of j+1. The
marker and every conserved charge telescope along the whole string.
Within this analytic kinematic construction the bound-state energy is
not separately imposed as an independent short-representation formula. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonString
open Complex Finset QSC.SmallSpin
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
def marker(g v:ℝ)(Q j:ℕ):ℂ:=xLink g v Q j / xLink g v Q (j+1)
def physCharge(g:ℝ)(z w:ℂ):ℂ:=(g:ℂ)/I*(z+z⁻¹-(w+w⁻¹))
def physEnergy(g:ℝ)(z w:ℂ):ℂ:=(g:ℂ)/I*(z-z⁻¹-(w-w⁻¹))
def highCharge(r:ℕ)(z w:ℂ):ℂ:=I/((r+1:ℕ):ℂ)*(z⁻¹^(r+1)-w⁻¹^(r+1))
theorem constituent_unit(g v:ℝ)(Q j:ℕ)(G:0<g)(V:2*g<v):
    physCharge g (xLink g v Q j) (xLink g v Q (j+1))=1:=by
  have E:(g:ℂ)*(xLink g v Q j+(xLink g v Q j)⁻¹-
      (xLink g v Q (j+1)+(xLink g v Q (j+1))⁻¹))=I:=by
    rw [mul_sub,←uniformU,←uniformU,(link_spec g v Q j G V).2,
      (link_spec g v Q (j+1) G V).2,string_spacing]
  unfold physCharge
  rw [div_mul_eq_mul_div,E,div_self I_ne_zero]
theorem marker_telescopes(g v:ℝ)(Q:ℕ)(G:0<g)(V:2*g<v):
    (∏ j∈range Q,marker g v Q j)=xLink g v Q 0/xLink g v Q Q:=by
  have H(k:ℕ): (∏ j∈range k,marker g v Q j)=xLink g v Q 0/xLink g v Q k:=by
    induction k with
    | zero=>simp [link_ne g v Q 0 G V]
    | succ k ih=>
      rw [prod_range_succ,ih,marker]
      field_simp [link_ne g v Q k G V,link_ne g v Q (k+1) G V]
  exact H Q
theorem highCharge_telescopes(g v:ℝ)(Q r:ℕ):
    (∑ j∈range Q, highCharge r (xLink g v Q j) (xLink g v Q (j+1)))=
      highCharge r (xLink g v Q 0) (xLink g v Q Q):=by
  unfold highCharge
  rw [←mul_sum,sum_range_sub']
theorem charge_telescopes(g v:ℝ)(Q:ℕ)(G:0<g)(V:2*g<v):
    physCharge g (xLink g v Q 0) (xLink g v Q Q)=(Q:ℂ):=by
  have A:(∑ j∈range Q,physCharge g (xLink g v Q j) (xLink g v Q (j+1)))=
      physCharge g (xLink g v Q 0) (xLink g v Q Q):=by
    unfold physCharge
    rw [←mul_sum,sum_range_sub']
  rw [←A]
  simp [constituent_unit g v Q _ G V]
theorem energy_telescopes(g v:ℝ)(Q:ℕ):
    (∑ j∈range Q, physEnergy g (xLink g v Q j) (xLink g v Q (j+1)))=
      physEnergy g (xLink g v Q 0) (xLink g v Q Q):=by
  unfold physEnergy
  rw [←mul_sum,sum_range_sub']
theorem conjugate_quantum_numbers(g:ℝ)(z:ℂ):
    physCharge g z (conj z)=((2*g*(z.im+(z⁻¹).im):ℝ):ℂ) ∧
    physEnergy g z (conj z)=((2*g*(z.im-(z⁻¹).im):ℝ):ℂ):=by
  have E:(z+z⁻¹)-(conj z+(conj z)⁻¹)=I*((2*(z.im+(z⁻¹).im):ℝ):ℂ):=by
    rw [←map_inv₀]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  have F:(z-z⁻¹)-(conj z-(conj z)⁻¹)=I*((2*(z.im-(z⁻¹).im):ℝ):ℂ):=by
    rw [←map_inv₀]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;>ring
  unfold physCharge physEnergy
  rw [E,F]
  constructor <;> push_cast <;> field_simp [I_ne_zero] <;> ring
theorem actual_end_charge(g v:ℝ)(Q:ℕ)(G:0<g)(V:2*g<v):
    (Q:ℝ)=2*g*((xLink g v Q 0).im+((xLink g v Q 0)⁻¹).im):=by
  have E:=charge_telescopes g v Q G V
  rw [physical_end_conj g v Q G V,(conjugate_quantum_numbers g (xLink g v Q 0)).1] at E
  exact_mod_cast E.symm
theorem actual_marker_unit(g v:ℝ)(Q:ℕ)(G:0<g)(V:2*g<v):
    ‖∏ j∈range Q,marker g v Q j‖=1:=by
  rw [marker_telescopes g v Q G V,physical_end_conj g v Q G V,norm_div,norm_conj]
  exact div_self (ne_of_gt (lt_trans zero_lt_one (link_spec g v Q 0 G V).1))
end AdS5CFT4.Perturbative.MagnonString
#print axioms AdS5CFT4.Perturbative.MagnonString.highCharge_telescopes
#print axioms AdS5CFT4.Perturbative.MagnonString.actual_end_charge
