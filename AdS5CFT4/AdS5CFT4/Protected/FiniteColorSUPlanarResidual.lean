import AdS5CFT4.Protected.FiniteColorScalarCenterCommute
import AdS5CFT4.Protected.FiniteColorScalarMarginalLog
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open AdS5CFT4.SUSY.FullMixed (Label H scalarPairDensity scalarCoeffCap scalarCoeffAct gram)
open scoped Classical BigOperators
variable {K N m:ℕ}
def scalarURead(N:ℕ)(a:Fin (m+2)→Label K 0)(v:P (m+2)→ℂ):ScalarPoly K N:=scalarBargmannRead K N (scalarFockPacket N a v)
def scalarSUInput(N:ℕ)(a:Fin (m+2)→Label K 0)(v:P (m+2)→ℂ):ScalarPoly K N:=HoloTrace.center N (scalarURead N a v)
def scalarSUReadH(N:ℕ)(A:ScalarPoly K N):ScalarPoly K N:=((2:ℂ)/(N:ℂ)) • AdS5CFT4.Perturbative.HolomorphicFterm.H A
def scalarSUPlanarProxy(N:ℕ)(a:Fin (m+2)→Label K 0)(v:P (m+2)→ℂ):ScalarPoly K N:=HoloTrace.center N (scalarBargmannRead K N (canonicalScalarPlanar N a v))
def scalarReadNormSq(A:ScalarPoly K N):ℝ:=(Gaussian.inner A A).re
theorem actual_su_planar_proxy_independent(hN:0<N)(hr:rowRatio N (m+2)<2)(a:Fin (m+2)→Label K 0)(v w:P (m+2)→ℂ)(X:scalarURead N a v=scalarURead N a w):
 scalarSUPlanarProxy N a v=scalarSUPlanarProxy N a w:=by
 unfold scalarSUPlanarProxy
 rw [actual_canonical_planar_independent hN hr a v w (actual_scalar_read_packet_eq a v w X)]
theorem actual_su_readH_invariant(hN:0<N)(A:ScalarPoly K N):
 HoloTrace.center N (scalarSUReadH N A)=scalarSUReadH N (HoloTrace.center N A):=by
 unfold scalarSUReadH
 rw [map_smul,←actual_center_Hhol_commute hN]
theorem actual_su_projected_residual(hN:0<N)(hr:rowRatio N (m+2)<2)(a:Fin (m+2)→Label K 0)(w:P (m+2)→ℂ)(W:HoloTrace.center N (scalarURead N a w)=scalarURead N a w):
 scalarReadNormSq (scalarSUReadH N (scalarURead N a w)-scalarSUPlanarProxy N a w)≤
 (rowRatio N (m+2)/(2-rowRatio N (m+2)))*(scalarCoeffCap m/(N:ℝ))^2*scalarReadNormSq (scalarURead N a w):=by
 let R:=scalarPlanarResidual N a w
 have D:scalarSUReadH N (scalarURead N a w)-scalarSUPlanarProxy N a w=HoloTrace.center N (scalarBargmannRead K N R):=by
   unfold scalarSUReadH scalarSUPlanarProxy R scalarPlanarResidual
   rw [map_sub,actual_scalar_H_bargmann hN,map_sub,map_smul,←actual_center_Hhol_commute hN]
   have W':HoloTrace.center N (scalarBargmannRead K N (scalarFockPacket N a w))=scalarBargmannRead K N (scalarFockPacket N a w):=W
   rw [W'];rfl
 have Y:R∈ScalarPhysicalSpan N a:=by
   unfold R scalarPlanarResidual
   apply (ScalarPhysicalSpan N a).sub_mem
   · exact actual_scalar_span_invariant hN a _ ⟨w,rfl⟩
   · exact ⟨scalarCoeffAct true (orbitAverage a w),rfl⟩
 let z:ScalarPhysicalSpan N a:=⟨R,Y⟩
 have Q:Gaussian.inner (scalarBargmannRead K N R) (scalarBargmannRead K N R)=gram R R:=actual_scalar_span_bargmann_gram z z
 rw [D]
 unfold scalarReadNormSq
 calc _≤(Gaussian.inner (scalarBargmannRead K N R) (scalarBargmannRead K N R)).re:=actual_center_norm_contraction hN _
      _=(gram R R).re:=by rw [Q]
      _≤(rowRatio N (m+2)/(2-rowRatio N (m+2)))*(scalarCoeffCap m/(N:ℝ))^2*physicalOrbitNormSq N a w:=actual_physical_planar_bound hN hr a w
      _=_:=by unfold physicalOrbitNormSq scalarURead;rw [actual_scalar_bargmann_gram]
theorem actual_su_source_planar_bound(hN:0<N)(hr:rowRatio N (m+2)<2)(a:Fin (m+2)→Label K 0)(v:P (m+2)→ℂ):
 ∃w:P (m+2)→ℂ,scalarSUInput N a v=scalarURead N a w∧
 scalarReadNormSq (scalarSUReadH N (scalarSUInput N a v)-scalarSUPlanarProxy N a w)≤
 (rowRatio N (m+2)/(2-rowRatio N (m+2)))*(scalarCoeffCap m/(N:ℝ))^2*scalarReadNormSq (scalarSUInput N a v):=by
 obtain ⟨w,W⟩:=actual_scalar_centered_source hN a v
 change scalarSUInput N a v=scalarURead N a w at W
 have I:HoloTrace.center N (scalarURead N a w)=scalarURead N a w:=by rw [←W];unfold scalarSUInput;exact actual_Holo_center_idem hN _
 refine ⟨w,W,?_⟩
 rw [W];exact actual_su_projected_residual hN hr a w I
#print axioms actual_su_planar_proxy_independent
#print axioms actual_su_readH_invariant
#print axioms actual_su_projected_residual
#print axioms actual_su_source_planar_bound
end AdS5CFT4.Protected.MultiFlavorJM
