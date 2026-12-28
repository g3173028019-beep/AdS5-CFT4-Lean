import AdS5CFT4.Moduli.LLMFluxWhiteHole
import AdS5CFT4.Moduli.LLMSchurGeometry

/-! Rectangular N-row Young state: the black band and the white central
hole have *different* magnetic periods. One counts N occupied levels,
the other K holes. The U(N) gauge-invariant polynomial on the Cartan
is a determinant power, as an identity even at coincident eigenvalues. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualSingleFlavorFixedSector (Labels)
open AdS4CFT3.D4FluxActualSchurQuotient
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open AdS5CFT4.Protected.TraceSector (schurBasis restrictEquiv)
open MvPolynomial Real Filter MeasureTheory Set
open scoped BigOperators Topology
def rect(N K:ℕ):GNO N:=⟨fun _↦K,monotone_const⟩
theorem rect_boxes(N K:ℕ):boxes (rect N K)=N*K:=by simp [boxes,rect]
def rectLabel(N K:ℕ):Labels N (N*K):=⟨rect N K,rect_boxes N K⟩
theorem rect_schur(N K:ℕ):schur (fill (rect N K)).val=(∏j:Fin N,(X j:P N))^K:=by
  symm;apply schur_unique
  rw [←Finset.prod_pow,sea,numerator,numerator,mul_comm]
  rw [←Matrix.det_mul_row (fun j:Fin N↦(X j:P N)^K)]
  congr 1;apply Matrix.ext;intro i j;change (X j:P N)^K*X j^i.val=X j^(K+i.val);rw [pow_add]

private theorem fixed_basis_value {N J:ℕ}(m:Labels N J):
    ((AdS4CFT3.D4FluxActualSingleFlavorFixedSector.fixedBasis (N:=N) (k:=1) (J:=J) 0 m).val)=
    AdS4CFT3.D4FluxActualSchurFermiDictionary.state 1 0 m.val:=by
  unfold AdS4CFT3.D4FluxActualSingleFlavorFixedSector.fixedBasis
  have coeCast {V : Type} [AddCommGroup V] [Module ℂ V] {ι:Type}
      {S T:Submodule ℂ V}(h:S=T)(b:Module.Basis ι ℂ S)(i:ι):
      (((h ▸ b : Module.Basis ι ℂ T) i):V)=(b i:V):=by cases h;rfl
  exact (coeCast (AdS4CFT3.D4FluxActualSingleFlavorFixedSector.exact_sector (N:=N) (k:=1) (J:=J) 0)
    (Module.Basis.span (AdS4CFT3.D4FluxActualSingleFlavorFixedSector.independent_fixed (N:=N) (k:=1) (J:=J) 0)) m).trans
    (Module.Basis.coe_span_apply _ _)

theorem literal_cartan_det (N K:ℕ):
    ((restrictEquiv N (N*K) (schurBasis N (N*K) (rectLabel N K))).val)=(∏j:Fin N,(X j:P N))^K:=by
  let m:=rectLabel N K
  let T:=AdS4CFT3.M2ActualProtectedSchurRank.symmetricFlavorEquiv N (N*K) 0
  let p:=restrictEquiv N (N*K) (schurBasis N (N*K) m)
  have e:T p=AdS4CFT3.D4FluxActualSingleFlavorFixedSector.fixedBasis (N:=N) (k:=1) (J:=N*K) 0 m:=by
    change ((restrictEquiv N (N*K)).trans T) (schurBasis N (N*K) m)=_
    unfold schurBasis;rw [Module.Basis.map_apply,LinearEquiv.apply_symm_apply]
  have d:=congrArg Subtype.val e
  change dress 1 (0:Fin 4) p.val=_ at d
  rw [fixed_basis_value] at d
  change dress 1 (0:Fin 4) p.val=dress 1 0 (schur (fill (rect N K)).val) at d
  exact (AdS4CFT3.D4FluxActualSingleFlavorDressingImage.dress_injective 1 0 d).trans (rect_schur N K)

theorem occupied_band {δ:ℝ}(hd:0<δ)(K N:ℕ):
    occupied δ (fill (rect N K))=annulus (edge δ K) (edge δ (K+N)):=by
  have tiling(x:ℝ)(n:ℕ):
      (∃i:ℕ,i<n ∧ edge δ (K+i)≤x ∧ x<edge δ (K+i+1)) ↔
      edge δ K≤x ∧ x<edge δ (K+n):=by
    induction n with
    | zero=>simp
    | succ n ih=>
      constructor
      · rintro ⟨i,si,lo,hi⟩
        exact ⟨(edge_le hd (by omega:K≤K+i)).trans lo, hi.trans_le (edge_le hd (by omega))⟩
      · rintro ⟨lo,hi⟩;by_cases u:x<edge δ (K+n)
        · obtain ⟨i,si,l,h⟩:=ih.mpr ⟨lo,u⟩;exact ⟨i,by omega,l,h⟩
        · exact ⟨n,by omega,le_of_not_gt u,hi⟩
  ext z;change (z∈⋃i:Fin N,cell δ (K+i.val)) ↔ _
  simp only [mem_iUnion,annulus,mem_setOf_eq,cell];rw [←tiling ‖z‖ N]
  constructor
  · rintro ⟨i,lo,hi⟩;exact ⟨i,i.isLt,lo,hi⟩
  · rintro ⟨i,h,lo,hi⟩;exact ⟨⟨i,h⟩,lo,hi⟩

theorem rectangular_periods {gs α:ℝ}(hg:0<gs)(hs:0<α){K N:ℕ}(hk:0<K)(hn:0<N):
    let δ:=2*π*gs*α^2
    let a:=edge δ K
    let b:=edge δ (K+N)
    occupied δ (fill (rect N K))=annulus a b ∧
    Tendsto (fivePeriod gs a b) (𝓝[>] 0) (𝓝 ((2*π)^4*α^2*N)) ∧
    Tendsto (holeFivePeriod gs a b) (𝓝[>] 0) (𝓝 ((2*π)^4*α^2*K)) ∧
    (∫z in occupied δ (fill (rect N K)),‖z‖^2/(2*δ))/(2*π*δ)-(N:ℝ)^2/2=N*K:=by
  let δ:=2*π*gs*α^2
  have hd:0<δ:=by unfold δ;positivity
  have lo:0<edge δ K:=by unfold edge;positivity
  have gap:edge δ K<edge δ (K+N):=by unfold edge;apply Real.sqrt_lt_sqrt (by positivity);gcongr;omega
  refine ⟨occupied_band hd K N,physical_level_band hg hs hk hn,?_,?_⟩
  · have h:=(hole_period lo gap gs).1
    rw [edge_sq hd] at h;convert h using 2;dsimp [δ];field_simp;ring
  · rw [(tableau_geometry hd (rect N K)).2,rect_boxes];simp
#print axioms literal_cartan_det
#print axioms occupied_band
#print axioms rectangular_periods
end AdS5CFT4.Moduli.LLM.Flux
