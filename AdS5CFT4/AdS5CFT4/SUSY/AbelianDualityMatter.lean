import AdS5CFT4.SUSY.AbelianDualitySuperphase
import AdS5CFT4.SUSY.Lorentz
/-! Actual canonical scalar and Weyl-fermion kinetic
normalization in the free abelian N=4 multiplet. The same
real four-dimensional Pauli slash as the checked massless
supertranslations is used. Constant modular square-root
phase preserves the normalized fermion kinetic pairing.
The actual exterior Fock component norm is preserved.
No interacting Yukawa phase invariance asserted. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.AbelianDual
open AdS5CFT4.SUSY
def scalarKinetic(y:ℝ)(p:FourMomentum)(S:Fin 6→ℝ):ℝ:=
 -y*p.square/2*(∑i:Fin 6,(S i)^2)
theorem actual_scalar_canonical(y:ℝ)(h:0<y)(p:FourMomentum)(S:Fin 6→ℝ):
 scalarKinetic 1 p (sqrt y • S)=scalarKinetic y p S:=by
 unfold scalarKinetic
 simp only [Pi.smul_apply,smul_eq_mul,mul_pow,sq_sqrt h.le,Finset.mul_sum]
 ring
def weylPair(p:FourMomentum)(u v:Weyl):ℂ:=
 ∑i:Fin 2,∑j:Fin 2,star (u i)*pauli p i j*v j
def weylKinetic(y:ℝ)(p:FourMomentum)(u:Weyl):ℂ:=(y:ℂ)*weylPair p u u
lemma unit_phase_product(v:ℂ)(h:‖v‖=1):star v*v=1:=by
 rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,h]
 norm_num
theorem actual_weyl_scale(c:ℂ)(p:FourMomentum)(u v:Weyl):
 weylPair p (c • u) (c • v)=(star c*c)*weylPair p u v:=by
 unfold weylPair
 simp only [Pi.smul_apply,smul_eq_mul,star_mul,Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 ring
theorem actual_weyl_canonical(y:ℝ)(h:0<y)(p:FourMomentum)(u:Weyl):
 weylKinetic 1 p ((sqrt y:ℂ) • u)=weylKinetic y p u:=by
 unfold weylKinetic
 rw [actual_weyl_scale]
 simp only [Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,Real.mul_self_sqrt h.le,Complex.ofReal_one,one_mul]
theorem actual_weyl_phase(c:ℂ)(h:‖c‖=1)(p:FourMomentum)(u v:Weyl):
 weylPair p (c • u) (c • v)=weylPair p u v:=by
 rw [actual_weyl_scale,unit_phase_product _ h,one_mul]
def exteriorNorm(Ψ:Multiplet):ℝ:=∑s:Finset (Fin 4),Complex.normSq (AnalyticWard.coeff Ψ s)
lemma actual_multiplet_coeff(v:ℂ)(Ψ:Multiplet)(s:Finset (Fin 4)):
 AnalyticWard.coeff (multipletPhase v Ψ) s=
 (v^2*(v⁻¹)^s.card)*AnalyticWard.coeff Ψ s:=by
 unfold multipletPhase
 have H:∀c:ℂ,∀f:Multiplet,AnalyticWard.coeff (c • f) s=c*AnalyticWard.coeff f s:=by
  intro c f;unfold AnalyticWard.coeff
  rw [map_smul]
  rfl
 rw [H,AnalyticWard.phase_coeff,AnalyticWard.phaseWeight]
 simp;ring
theorem actual_exterior_norm(v:ℂ)(h:‖v‖=1)(Ψ:Multiplet):
 exteriorNorm (multipletPhase v Ψ)=exteriorNorm Ψ:=by
 unfold exteriorNorm
 apply Finset.sum_congr rfl;intro s _
 rw [actual_multiplet_coeff]
 simp only [Complex.normSq_eq_norm_sq,norm_mul,norm_pow,norm_inv,h,inv_one,one_pow,one_mul]
#print axioms actual_scalar_canonical
#print axioms actual_weyl_canonical
#print axioms actual_weyl_phase
#print axioms actual_exterior_norm
end AdS5CFT4.SUSY.AbelianDual
