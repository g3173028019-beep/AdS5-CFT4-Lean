import AdS5CFT4.Localization.LensPrimitiveColorBasis
import AdS5CFT4.Localization.LensModePhase
/-! Actual lens angular projection for the entire primitive color
basis. In a nontrivial sector the sole neutral identity is removed
by the true traceless coefficient. The character sum over temporal
color phases vanishes unless the PE winding is a multiple of N.
This is an exact one-letter color/mode trace, not the full lens
elliptic product or an all-sector index equality. -/
open Complex Finset
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.LensPrimitive
open LensHolonomy CircleWilsonHolonomy

lemma lensPhase_power(r h b:ℕ):
    lensPhase r h^b=lensPhase r (↑(h*b):ℤ):=by
  unfold lensPhase phase shift
  rw [←Complex.exp_natCast_mul]
  push_cast
  congr 1
  ring

def residue{d:ℕ}(r h:ℕ)(j:Fin d):ℕ:=(h*j.val)%r
theorem residue_phase{d r:ℕ}(R:0<r)(h:ℕ)(j:Fin d):
    lensPhase r (residue r h j)=(lensPhase r (h:ℤ))^j.val:=by
  rw [lensPhase_power,exact_phase R,Int.natCast_modEq_iff]
  exact (Nat.mod_modEq _ _).symm
theorem projected_derivative{d r:ℕ}(R:0<r)(h:ℕ)(p:Fin d×Fin d)(a b:ℕ):
    lensPhase r ((a:ℤ)-b)=(lensPhase r (h:ℤ))^p.2.val↔
      ((residue r h p.2:ℕ):ℤ)≡(a:ℤ)-b [ZMOD (r:ℤ)]:=by
  rw [←residue_phase R,actual_mode_phase R]
theorem projected_sum{d r:ℕ}(R:0<r)(h:ℕ)(j:Fin d)
    {p q:ℝ}(P:0<p)(P1:p<1)(Q:0<q)(Q1:q<1):
    modeSum r (residue r h j) p q=(p^(residue r h j)/(1-p^r)+q^(r-residue r h j)/(1-q^r))/(1-p*q):=
  mode_sum_true (Nat.mod_lt (h*j.val) R) P P1 Q Q1

lemma temporal_sum(d w:ℕ){q:ℂ}(Q:IsPrimitiveRoot q d):
    (∑i:Fin d,((q⁻¹)^i.val)^w)=if d∣w then (d:ℂ) else 0:=by
  have E(i:Fin d):((q⁻¹)^i.val)^w=((q⁻¹)^w)^i.val:=by rw [←pow_mul,←pow_mul,mul_comm i.val]
  simp_rw [E]
  rw [Fin.sum_univ_eq_sum_range]
  by_cases H:d∣w
  · rw [if_pos H,(Q.inv.pow_eq_one_iff_dvd w).2 H]
    simp
  · rw [if_neg H,geom_sum_eq (fun P↦H ((Q.inv.pow_eq_one_iff_dvd w).1 P))]
    rw [←pow_mul,mul_comm w,(pow_mul (q⁻¹) d w),Q.inv.pow_eq_one,one_pow,sub_self,zero_div]

def adjointWinding(n w:ℕ)(q:ℂ)(F:Fin (n+1)→ℂ):ℂ:=
  (∑p:Fin (n+1)×Fin (n+1),((q⁻¹)^p.1.val)^w*F p.2)-F 0
theorem actual_winding(n w:ℕ){q:ℂ}(Q:IsPrimitiveRoot q (n+1))(F:Fin (n+1)→ℂ):
    adjointWinding n w q F=
      (if (n+1)∣w then ((n+1:ℕ):ℂ)*(∑j,F j) else 0)-F 0:=by
  unfold adjointWinding
  rw [Fintype.sum_prod_type]
  simp_rw [←mul_sum]
  rw [←sum_mul,temporal_sum _ _ Q]
  split <;>simp_all
theorem nonmultiple_cancellation(n w:ℕ){q:ℂ}(Q:IsPrimitiveRoot q (n+1))
    (W:¬(n+1)∣w)(F:Fin (n+1)→ℂ):adjointWinding n w q F= - F 0:=by
  rw [actual_winding n w Q,if_neg W,zero_sub]
theorem multiple_retention(n w:ℕ){q:ℂ}(Q:IsPrimitiveRoot q (n+1))
    (W:(n+1)∣w)(F:Fin (n+1)→ℂ):
    adjointWinding n w q F=((n+1:ℕ):ℂ)*(∑j,F j)-F 0:=by
  rw [actual_winding n w Q,if_pos W]
def scalarDerivativeWinding(n r h w:ℕ)(q:ℂ)(x y:ℝ):ℂ:=
  adjointWinding n w q (fun j↦(modeSum r (residue r h j) (x^w) (y^w):ℂ))
theorem scalar_nonmultiple(n r h w:ℕ){q:ℂ}(Q:IsPrimitiveRoot q (n+1))
    (W:¬(n+1)∣w)(x y:ℝ):
    scalarDerivativeWinding n r h w q x y= -(modeSum r 0 (x^w) (y^w):ℂ):=by
  rw [scalarDerivativeWinding,nonmultiple_cancellation n w Q W]
  simp [residue]
#print axioms projected_derivative
#print axioms projected_sum
#print axioms actual_winding
#print axioms scalar_nonmultiple
end AdS5CFT4.Localization.LensPrimitive
