import AdS5CFT4.Protected.FiniteColorPlanarSchurBound
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset
open AdS5CFT4.SUSY.FullMixed (PN Label Mix gram H scalarPairDensity scalarCoeffAct scalarCoeffCap actual_scalar_coeffAct_bound actual_scalar_packet_H gram_smul_left gram_smul_right)
open scoped Classical ComplexConjugate BigOperators
variable {K N m:ℕ}
def canonicalScalarPlanar(N:ℕ)(a:Fin (m+2)→Label K 0)(v:PN (m+2)→ℂ):Mix K 0 N:=scalarFockPacket N a (scalarCoeffAct true (orbitAverage a v))
theorem actual_canonical_planar_independent(hN:0<N)(hr:rowRatio N (m+2)<2)(a:Fin (m+2)→Label K 0)(v w:PN (m+2)→ℂ)(E:scalarFockPacket N a v=scalarFockPacket N a w):canonicalScalarPlanar N a v=canonicalScalarPlanar N a w:=by
 have H:scalarFockPacket N a (orbitAverage a v)=scalarFockPacket N a (orbitAverage a w):=by rw [actual_scalar_fock_average,actual_scalar_fock_average,E]
 have I:=actual_unique_invariant_packet hN hr a (orbitAverage a v) (orbitAverage a w) (actual_average_invariant a v) (actual_average_invariant a w) H
 unfold canonicalScalarPlanar;rw [I]
theorem actual_physical_coeff_residual(hN:0<N)(hr:rowRatio N (m+2)<2)(a:Fin (m+2)→Label K 0)(v:PN (m+2)→ℂ)(I:orbitInvariant a v):
 physicalOrbitNormSq N a (scalarCoeffAct false v)≤(rowRatio N (m+2)/(2-rowRatio N (m+2)))*scalarCoeffCap m^2*physicalOrbitNormSq N a v:=by
 let r:=rowRatio N (m+2)
 let B:=scalarCoeffCap m
 let c:ℝ:=Fintype.card (Stab a)
 have hp:0<2-r:=sub_pos.mpr hr
 have hR:0≤r:=by unfold r rowRatio;positivity
 have hc:0≤c:=by unfold c;positivity
 have hn:0<(N:ℝ)^(m+2):=by positivity
 have L:=(actual_physical_orbit_bounds hN a v).1
 rw [planarOrbitSq,actual_average_fixed a v I] at L
 change (2-r)*(c*eNormSq v)≤physicalOrbitNormSq N a v/(N:ℝ)^(m+2) at L
 have U:=(actual_physical_orbit_bounds hN a (scalarCoeffAct false v)).2
 change physicalOrbitNormSq N a (scalarCoeffAct false v)/(N:ℝ)^(m+2)≤r*(c*eNormSq (orbitAverage a (scalarCoeffAct false v))) at U
 have V:eNormSq (orbitAverage a (scalarCoeffAct false v))≤B^2*eNormSq v:=(actual_orbit_average_contraction a (scalarCoeffAct false v)).trans (actual_scalar_coeffAct_bound false v)
 have U':= (div_le_iff₀ hn).mp (U.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left V hc) hR))
 have L':=(le_div_iff₀ hn).mp L
 change physicalOrbitNormSq N a (scalarCoeffAct false v)≤(r/(2-r))*B^2*physicalOrbitNormSq N a v
 calc _≤r*(c*(B^2*eNormSq v))*(N:ℝ)^(m+2):=U'
      _=(r/(2-r))*B^2*((2-r)*(c*eNormSq v)*(N:ℝ)^(m+2)):=by field_simp [hp.ne'] <;>ring
      _≤_:=mul_le_mul_of_nonneg_left L' (mul_nonneg (div_nonneg hR hp.le) (sq_nonneg B))
def scalarPlanarResidual(N:ℕ)(a:Fin (m+2)→Label K 0)(v:PN (m+2)→ℂ):Mix K 0 N:=H (scalarPairDensity K) (scalarFockPacket N a v)-canonicalScalarPlanar N a v
theorem actual_physical_planar_bound(hN:0<N)(hr:rowRatio N (m+2)<2)(a:Fin (m+2)→Label K 0)(v:PN (m+2)→ℂ):
 (gram (scalarPlanarResidual N a v) (scalarPlanarResidual N a v)).re≤(rowRatio N (m+2)/(2-rowRatio N (m+2)))*(scalarCoeffCap m/(N:ℝ))^2*physicalOrbitNormSq N a v:=by
 let w:=orbitAverage a v
 have E:scalarPlanarResidual N a v=(N:ℂ)⁻¹ • scalarFockPacket N a (scalarCoeffAct false w):=by
   unfold scalarPlanarResidual canonicalScalarPlanar
   rw [←actual_scalar_fock_average N a v,actual_scalar_packet_H hN]
   change scalarFockPacket N a (scalarCoeffAct true w)+(N:ℂ)⁻¹ • scalarFockPacket N a (scalarCoeffAct false w)-scalarFockPacket N a (scalarCoeffAct true w)=_
   abel
 rw [E,gram_smul_left,gram_smul_right]
 have Z:star ((N:ℂ)⁻¹)=(N:ℂ)⁻¹:=by
   change (starRingEnd ℂ) ((N:ℂ)⁻¹)=_
   rw [map_inv₀,map_natCast]
 rw [Z,←mul_assoc]
 have C:(N:ℂ)⁻¹*(N:ℂ)⁻¹=((((N:ℝ)⁻¹)^2:ℝ):ℂ):=by rw [Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_natCast,pow_two]
 rw [C,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
 change ((N:ℝ)⁻¹)^2*physicalOrbitNormSq N a (scalarCoeffAct false w)≤_
 have B:=actual_physical_coeff_residual hN hr a w (actual_average_invariant a v)
 have F:physicalOrbitNormSq N a w=physicalOrbitNormSq N a v:=by
   unfold w physicalOrbitNormSq;rw [actual_scalar_fock_average]
 calc _≤((N:ℝ)⁻¹)^2*((rowRatio N (m+2)/(2-rowRatio N (m+2)))*scalarCoeffCap m^2*physicalOrbitNormSq N a w):=mul_le_mul_of_nonneg_left B (sq_nonneg _)
      _=_:=by rw [F];ring
#print axioms actual_canonical_planar_independent
#print axioms actual_physical_coeff_residual
#print axioms actual_physical_planar_bound
end AdS5CFT4.Protected.MultiFlavorJM
