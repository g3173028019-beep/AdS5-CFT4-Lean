import AdS5CFT4.Moduli.LLMDeterminantState
import AdS4CFT3.D4FluxActualSchurCrossingParity
/-! Every half-BPS Young diagram has an actual N²-entry polynomial
representative in the U(N) trace quotient. Reuse the earlier project's
general bialternant sorting and Pauli machinery with the identity
coordinate embedding; neither its ABJM measure nor its charge/dimension
normalizations are used. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Edge
open Matrix MvPolynomial Finset
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualSchurQuotient
open AdS4CFT3.D4FluxActualDressedAlternantPieri (raise powerSum)
open AdS4CFT3.D4FluxActualSchurSignedPowerTransition
open AdS4CFT3.D4FluxActualSchurCrossingParity (landing exact_reordering_parity)
open AdS4CFT3.D4FluxActualSingleFlavorFixedSector (Labels fixedBasis)
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalOperator MatrixPoly)
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (Mat readMatrix actual_operator_similarity)
open AdS4CFT3.M2ActualProtectedDiagonalTraceSpace (diagonalRestrict eval_diagonalRestrict diagMap)
open AdS5CFT4.Protected.TraceSector

theorem actual_cartan {N J:ℕ}(m:Labels N J):
    (restrictEquiv N J (schurBasis N J m)).val=schur (fill m.val).val:=by
  let T:=AdS4CFT3.M2ActualProtectedSchurRank.symmetricFlavorEquiv N J 0
  let p:=restrictEquiv N J (schurBasis N J m)
  have e:T p=fixedBasis (N:=N) (k:=1) (J:=J) 0 m:=by
    change ((restrictEquiv N J).trans T) (schurBasis N J m)=_
    unfold schurBasis;rw [Module.Basis.map_apply,LinearEquiv.apply_symm_apply]
  have mv:=congrArg Subtype.val e
  change dress 1 (0:Fin 4) p.val=_ at mv
  have coeCast {V:Type} [AddCommGroup V] [Module ℂ V] {ι:Type} {S U:Submodule ℂ V}
      (h:S=U)(b:Module.Basis ι ℂ S)(i:ι):(((h ▸ b:Module.Basis ι ℂ U) i):V)=(b i:V):=by cases h;rfl
  have basis:((fixedBasis (N:=N) (k:=1) (J:=J) 0 m).val)=AdS4CFT3.D4FluxActualSchurFermiDictionary.state 1 0 m.val:=by
    unfold fixedBasis;rw [coeCast,Module.Basis.coe_span_apply]
  rw [basis] at mv
  exact AdS4CFT3.D4FluxActualSingleFlavorDressingImage.dress_injective 1 0 mv
def reprezent {N:ℕ}(m:GNO N):Coefficients (boxes m):=Classical.choose
  ((LinearMap.ker (literalMap N (boxes m))).mkQ_surjective (schurBasis N (boxes m) ⟨m,rfl⟩))
def field {N:ℕ}(m:GNO N):MatrixPoly N:=literalOperator (N:=N) (reprezent m)
theorem restriction {N:ℕ}(m:GNO N):diagonalRestrict (field m)=schur (fill m).val:=by
  have c:Submodule.Quotient.mk (reprezent m)=(schurBasis N (boxes m) ⟨m,rfl⟩:Sector N (boxes m)):=Classical.choose_spec ((LinearMap.ker (literalMap N (boxes m))).mkQ_surjective (schurBasis N (boxes m) ⟨m,rfl⟩))
  have v:=actual_cartan (N:=N) (J:=boxes m) ⟨m,rfl⟩
  rw [←c,restrict_mk] at v;exact v
theorem actual_state {N:ℕ}(m:GNO N)(v:Fin N→ℂ):
    eval (readMatrix (Matrix.diagonal v)) (field m)=eval v (schur (fill m).val):=by rw [←eval_diagonalRestrict,restriction]
def monomialTrace(N d:ℕ):P N:=∑j:Fin N,(X j:P N)^d
theorem sign_action {N:ℕ}(m:GNO N)(d:ℕ):
    monomialTrace N d*schur (fill m).val=
      ∑i:Fin N,if h:Valid m d i then C ((-1:ℂ)^((landing (fill m) i d).val-i.val))*
        schur (fill (shiftedMagnetic m d i h)).val else 0:=by
  classical
  apply AdS4CFT3.D4FluxActualSingleFlavorDressingImage.dress_injective 1 0
  rw [map_mul,map_sum]
  have p:dress (N:=N) 1 0 (monomialTrace N d)=powerSum (N:=N) 1 0 d:=by simp [monomialTrace,powerSum,dress]
  rw [p]
  change powerSum (N:=N) 1 0 d * AdS4CFT3.D4FluxActualSchurFermiDictionary.state 1 0 m=_
  rw [actual_signed_transition]
  apply sum_congr rfl;intro i _
  by_cases h:Valid m d i
  · simp [h,exact_reordering_parity m i d h,dress,AdS4CFT3.D4FluxActualSchurFermiDictionary.state,dressedSchur]
  · simp [h]
#print axioms restriction
#print axioms sign_action
end AdS5CFT4.Moduli.LLM.Edge
