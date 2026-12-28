import AdS5CFT4.Localization.RectangleMidpointUpperReality
import AdS5CFT4.Localization.RectangleMidpointBinding
/-! The independent real collision-safe representation is the entire
original conditional complex mixed-rectangle color sum, not just its
real part. Both simple residue and moving-width derivative are real
only after the complete color sum. -/
noncomputable section
open Complex Real Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.RectangleMidpoint
open RectangleRank
theorem full_orbit_real{N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q)(a:Fin N→ℝ)(H:Function.Injective a):
    (∑i:Fin N,residueRank p q a i).im=0:=by
  have A:=width_pos P Q
  have F:(∑i:Fin N,residueRank p q a i)=
      coeff p q*complexUpperSum (width p q) (strength p q) a+
      (corr p q/(2*(strength p q:ℂ)))*(∑i:Fin N,upperJet (width p q) (strength p q) a i):=by
    unfold complexUpperSum
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro i _
    rw [←algebraic_binding P Q a H i]
    rfl
  have C:(coeff p q).im=0:=by unfold coeff;simp [Complex.div_im,pow_two,Complex.mul_re,Complex.mul_im]
  have D:(corr p q/(2*(strength p q:ℂ))).im=0:=by unfold corr strength;simp [Complex.div_im,pow_two,Complex.mul_re,Complex.mul_im]
  rw [F,Complex.add_im,Complex.mul_im,Complex.mul_im,C,D,complexUpper_real A _ _ H,complexJet_real A _ _ H]
  ring

theorem full_orbit_readout{N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q)(a:Fin N→ℝ)(H:Function.Injective a):
    (∑i:Fin N,residueRank p q a i)=(smoothReadout p q a:ℂ):=by
  apply Complex.ext
  · simpa only [Complex.ofReal_re] using (true_conditional_orbit P Q a H).symm
  · simpa only [Complex.ofReal_im] using full_orbit_real P Q a H
#print axioms full_orbit_readout
end AdS5CFT4.Localization.RectangleMidpoint
