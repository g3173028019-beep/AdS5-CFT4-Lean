import AdS5CFT4.Protected.HKLLFinitePacket

/-! Exact KG norm of genuine finite positive-frequency packets
on a common finite radial Dirichlet wall. All cross terms are
integrated before using the actual radial orthogonality theorem.
No claim of the infinite-volume Fourier delta measure. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open Real Complex Set Finset MeasureTheory
open scoped BigOperators Classical ComplexConjugate
variable {ι:Type*}[Fintype ι]
def bareNorm(d:ℝ)(a:FourierMode)(R:ℝ):ℝ:=∫z in 0..R,pairWeight d a a z
lemma continuous_cross(L d:ℝ)(hd:3<d)(a:ι→FourierMode)(c:ι→ℂ)(i j:ι)(t R:ℝ)(hR:0<R):
    ContinuousOn (fun z:ℝ=>(L:ℂ)^3*packetPair a c i j t*(pairWeight d (a i) (a j) z:ℂ)) (uIcc 0 R):=by
  rw [uIcc_of_le hR.le]
  exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
    ((pair_continuous_UV d hd (a i) (a j)).mono fun z hz=>hz.1))
theorem packet_actual_integral(L d:ℝ)(hL:0<L)(hd:3<d)(a:ι→FourierMode)(c:ι→ℂ)(t R:ℝ)(hR:0<R):
    (∫z in 0..R,packetDensity L d a c z t)=
      ∑i,∑j,(L:ℂ)^3*packetPair a c i j t*((∫z in 0..R,pairWeight d (a i) (a j) z):ℂ):=by
  have E:(∫z in 0..R,packetDensity L d a c z t)=
      ∫z in 0..R,∑i,∑j,(L:ℂ)^3*packetPair a c i j t*(pairWeight d (a i) (a j) z:ℂ):=by
    rw [intervalIntegral.integral_of_le hR.le,intervalIntegral.integral_of_le hR.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    exact packet_density_expand L d hL hd a c z t hz.1
  rw [E,intervalIntegral.integral_finsetSum (fun i _=>
    (continuousOn_finsetSum _ fun j _=>continuous_cross L d hd a c i j t R hR).intervalIntegrable)]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _=>(continuous_cross L d hd a c i j t R hR).intervalIntegrable)]
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]
theorem packet_diagonal_norm(L d:ℝ)(hL:0<L)(hd:3<d)(a:ι→FourierMode)(c:ι→ℂ)(t R:ℝ)(hR:0<R)
    (hq:Function.Injective (fun i=> (a i).q))(HW:∀i,realMode d (a i) R=0):
    (∫z in 0..R,packetDensity L d a c z t)=
      ((∑i,2*(a i).omega*L^3*‖c i‖^2*bareNorm d (a i) R:ℝ):ℂ):=by
  rw [packet_actual_integral L d hL hd a c t R hR]
  push_cast
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single i]
  · rw [intervalIntegral.integral_ofReal,diagonal_pair,bareNorm]
    push_cast;ring
  · intro j hj hne
    rw [intervalIntegral.integral_ofReal,true_hard_wall_orthogonal d hd (a i) (a j) R hR
      (fun E=>hne (hq E).symm) (HW i) (HW j),ofReal_zero,mul_zero]
  · exact fun H=>(H hi).elim
theorem packet_positive_norm(L d:ℝ)(hL:0<L)(hd:3<d)(a:ι→FourierMode)(c:ι→ℂ)(t R:ℝ)(hR:0<R)
    (hq:Function.Injective (fun i=> (a i).q))(HW:∀i,realMode d (a i) R=0)
    (hω:∀i,0<(a i).omega)(hc:∃i,c i≠0):
    0<(∫z in 0..R,packetDensity L d a c z t).re:=by
  rw [packet_diagonal_norm L d hL hd a c t R hR hq HW,Complex.ofReal_re]
  obtain ⟨i,hi⟩:=hc
  have N(j:ι):0<bareNorm d (a j) R:=true_radial_norm_positive d hd (a j) R hR
  have E(j:ι):0≤2*(a j).omega*L^3*‖c j‖^2*bareNorm d (a j) R:=by
    have := hω j;have :=N j;positivity
  apply lt_of_lt_of_le _ (Finset.single_le_sum (fun j _=>E j) (mem_univ i))
  exact mul_pos (mul_pos (by have :=hω i;positivity) (sq_pos_of_pos (norm_pos_iff.mpr hi))) (N i)
#print axioms packet_actual_integral
#print axioms packet_diagonal_norm
#print axioms packet_positive_norm
end AdS5CFT4.Protected.HKLL
