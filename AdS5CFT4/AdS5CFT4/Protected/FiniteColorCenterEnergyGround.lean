import AdS5CFT4.Protected.FiniteColorCenterChargeMaps
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open AdS5CFT4.Perturbative.HolomorphicFterm (H Hmap)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left)
open scoped Classical BigOperators
variable {F:Type*}[Fintype F][LinearOrder F]{N n:ℕ}
def centerLowLinear(N:ℕ)(g:F):PolyF F N→ₗ[ℂ]PolyF F N where
 toFun:=HoloTrace.cLow g
 map_add' x y:=HoloTrace.cLow_add g x y
 map_smul' c x:=by
   change HoloTrace.cLow g (c•x)=c•HoloTrace.cLow g x
   simp [MvPolynomial.smul_eq_C_mul,HoloTrace.cLow_mul,HoloTrace.cLow_C]
def centerLowFamily(N:ℕ)(A:Finset F):PolyF F N→ₗ[ℂ](A→PolyF F N) where
 toFun x g:=centerLowLinear N g.val x
 map_add' x y:=by funext g;exact (centerLowLinear N g.val).map_add x y
 map_smul' c x:=by funext g;exact (centerLowLinear N g.val).map_smul c x
lemma center_family_zero(A:Finset F)(x:PolyF F N):centerLowFamily N A x=0↔∀g∈A,HoloTrace.cLow g x=0:=by
 constructor
 · intro E g hg;exact congrFun E ⟨g,hg⟩
 · intro E;funext g;exact E g.val g.property
def literalEnergyGround(N:ℕ)(f:Fin n→F)(e:ℝ)(A:Finset F):Submodule ℂ (PolyF F N):=
 literalTraceSpan N f ⊓ (LinearMap.ker (Hmap-(e:ℂ) • LinearMap.id) ⊓ LinearMap.ker (centerLowFamily N A))
lemma literal_energy_ground_mem(f:Fin n→F)(e:ℝ)(A:Finset F)(x:PolyF F N):
 x∈literalEnergyGround N f e A↔x∈literalTraceSpan N f∧H x=(e:ℂ)•x∧∀g∈A,HoloTrace.cLow g x=0:=by
 simp only [literalEnergyGround,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero,center_family_zero]
 <;> rfl
instance literalTraceSpan_finite(N:ℕ)(f:Fin n→F):FiniteDimensional ℂ (literalTraceSpan N f):=inferInstance
instance literalEnergyGround_finite(N:ℕ)(f:Fin n→F)(e:ℝ)(A:Finset F):FiniteDimensional ℂ (literalEnergyGround N f e A):=by
 let h:literalEnergyGround N f e A≤literalTraceSpan N f:=inf_le_left
 exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)
lemma actual_cLow_comm(g h:F)(x:PolyF F N):HoloTrace.cLow g (HoloTrace.cLow h x)=HoloTrace.cLow h (HoloTrace.cLow g x):=by
 unfold HoloTrace.cLow
 simp only [map_sum]
 conv_rhs=>rw [sum_comm]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 exact pderiv_comm _ _ x
theorem actual_all_center_ground_iff(hN:0<N)(x:PolyF F N):HoloTrace.center N x=x↔∀g:F,HoloTrace.cLow g x=0:=by
 constructor
 · intro J g;rw [←J];exact HoloTrace.actual_center_ground hN.ne' g x
 · intro J
   let D:=x-HoloTrace.center N x
   have L (g:F):HoloTrace.cLow g D=0:=by unfold D;rw [HoloTrace.cLow_sub,J g,HoloTrace.actual_center_ground hN.ne',sub_self]
   have M:D∈HoloTrace.traceIdeal:=Ideal.Quotient.eq.mp (HoloTrace.mk_center x).symm
   obtain ⟨c,hc⟩:∃c:F→PolyF F N,∑g:F,c g*HoloTrace.obs [g]=D:=by simpa [HoloTrace.traceIdeal,smul_eq_mul] using Ideal.mem_span_range_iff_exists_fun.mp M
   have Z:Gaussian.inner D D=0:=by
     conv_lhs=>arg 1;rw [←hc]
     rw [inner_sum_left];apply sum_eq_zero;intro g _
     rw [mul_comm,HoloTrace.actual_trace_adjoint g,L g]
     simp [Gaussian.inner_coeff]
   exact (sub_eq_zero.mp ((Gaussian.inner_self_zero_iff _).mp Z)).symm
#print axioms literal_energy_ground_mem
#print axioms actual_cLow_comm
#print axioms actual_all_center_ground_iff
end AdS5CFT4.Protected.MultiFlavorJM
