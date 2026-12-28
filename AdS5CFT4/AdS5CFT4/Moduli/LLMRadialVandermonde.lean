import AdS5CFT4.Moduli.LLMFullEdgeStrength
import AdS5CFT4.Moduli.LLMSeparatedBands
import AdS5CFT4.Localization.MatrixVectorField
/-! Common algebra only: transport the collision-safe polynomial
Vandermonde identity from a real localization coordinate ring to the
complexified Cartan ring. No localization measure is transported.
Harmonicity of the filled Vandermonde is inferred from its *actual*
downward strength zero and positivity of the fermion Gaussian. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Radial
open Matrix MvPolynomial Finset Edge Ginibre
open AdS5CFT4.Localization
open AdS4CFT3.D4FluxActualSchurQuotient (sea numerator)
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open scoped BigOperators

def cMap {N:ℕ}:MatrixStein.Poly N→+*P N:=MvPolynomial.map Complex.ofRealHom
def v {N:ℕ}(k:ℕ)(q:P N):P N:=∑j:Fin N,(X j)^k*pderiv j q
def joinCartan(N k:ℕ):P N:=cMap (MatrixVectorField.A N k)
theorem delta_map(N:ℕ):cMap (MatrixStein.delta N)=sea N:=by
  have e:sea N=(Matrix.vandermonde (fun i:Fin N↦(X i:P N))).det:=by
    rw [sea,numerator,←Matrix.det_transpose];rfl
  rw [e,Matrix.det_vandermonde];simp [MatrixStein.delta,cMap]
theorem v_map {N:ℕ}(q:MatrixStein.Poly N)(k:ℕ):cMap (MatrixVectorField.V k q)=v k (cMap q):=by
  simp [cMap,v,MatrixVectorField.V,pderiv_map]
theorem T_map (N k:ℕ):cMap (MatrixVectorField.T N k)=monomialTrace N k:=by
  simp [cMap,MatrixVectorField.T,monomialTrace]
theorem sea_drift(N k:ℕ):v k (sea N)=sea N*joinCartan N k:=by
  rw [←delta_map,←v_map,MatrixVectorField.v_delta,map_mul];rfl
theorem split_pair(N k:ℕ):
    (∑j∈range k,monomialTrace N j*monomialTrace N (k-1-j))=
      2*joinCartan N k+(k:P N)*monomialTrace N (k-1):=by
  have e:=congrArg (cMap (N:=N)) (MatrixVectorField.split_pairs N k)
  simpa only [map_sum,map_add,map_mul,map_ofNat,map_natCast,T_map,joinCartan] using e

theorem sea_lower(N:ℕ):annihilator N 2 (sea N)=0:=by
  let m:GNO N:=⟨fun _↦0,monotone_const⟩
  have f:(fill m).val=fun i:Fin N↦i.val:=by funext i;simp [fill,m]
  have vac:univ.image (fill m).val=range N:=by
    rw [f];ext i;constructor
    · rintro h;obtain ⟨j,_,rfl⟩:=mem_image.mp h;exact mem_range.mpr j.isLt
    · intro h;exact mem_image.mpr ⟨⟨i,mem_range.mp h⟩,mem_univ _,rfl⟩
  have h:=complete_down m (d:=2) (by decide)
  dsimp only at h;rw [vac,f] at h
  have z:minusStrength (range N) 2=0:=by simpa using disk_down N 2
  rw [z,Complex.ofReal_zero,mul_zero] at h
  rw [lower_fun];exact (AdS5CFT4.Protected.Gaussian.inner_self_zero_iff _).mp h
theorem sea_lap(N:ℕ):∑j:Fin N,pderiv j (pderiv j (sea N))=0:=by
  simpa only [annihilator,LinearMap.sum_apply,part_fun,Function.iterate_succ_apply',Function.iterate_zero_apply] using sea_lower N
#print axioms split_pair
#print axioms sea_lap
end AdS5CFT4.Moduli.LLM.Radial
