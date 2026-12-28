import AdS5CFT4.Moduli.LLMWindingAnnihilator
/-! The inclusive response of the original 4d complex-adjoint free
matrix state in both trace directions, for arbitrary Young shape and
winding. The downward side uses the adjoint on all N² entries, not a
projected or implicitly complete list of final states. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Radial
open Matrix MvPolynomial Finset Edge Ginibre AdS5CFT4.Protected
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualSchurQuotient (sea numerator)
open TraceSplit (tr)
theorem transfer_lower(N k:ℕ)(p:Letters):∃q:Letters,
    matrixLower k (M N p)=M N q ∧ lower (k+1) (T N p)=T N q:=by
  induction k generalizing p with
  | zero=>
    refine ⟨J 0 p,mD N p,?_⟩
    simpa only [lower,v,pow_zero,one_mul,Nat.zero_add,Function.iterate_one] using tD N p
  | succ k ih=>
    obtain ⟨a,ma,ea⟩:=actual_lowering N p
    obtain ⟨b,mb,eb⟩:=ih a
    obtain ⟨c,mc',ec'⟩:=ih p
    obtain ⟨d,md,ed⟩:=actual_lowering N c
    refine ⟨C (k+1:ℂ)⁻¹*(b-d),?_,?_⟩
    · rw [matrixLower,step,ma,mb,mc',md,map_mul,mc,map_sub]
    · rw [lower_rec,step,ea,eb,ec',ed,tsca,tsub]

theorem matrix_up_down {N:ℕ}(m:GNO N)(k:ℕ):
    let F:=field m
    let s:=univ.image (fill m).val
    let A:=tr N (k+1)*F
    let D:=matrixLower k F
    Gaussian.inner A A=Gaussian.inner F F*((plusStrength s (k+1):ℝ):ℂ) ∧
    Gaussian.inner D D=Gaussian.inner F F*((minusStrength s (k+1):ℝ):ℂ):=by
  dsimp only
  obtain ⟨p,mp,ep⟩:=young_lift m
  change T N p=numerator (fill m).val at ep
  obtain ⟨q,mq,eq⟩:=transfer_lower N k p
  have u:=measured_isometry N (p*X (k+1)) (p*X (k+1))
  have d:=measured_isometry N q q
  rw [←mq,mp,←eq,ep,vac_metric] at d
  rw [map_mul,matrix_letter,mp,mul_comm (field m),tletter,ep,vac_metric] at u
  have orig:=weighted_gram m m
  rw [if_pos rfl] at orig
  have pu:=complete_up m (d:=k+1) (by omega)
  have pd:=complete_down m (d:=k+1) (by omega)
  dsimp only at pu pd
  constructor
  · apply mul_right_cancel₀ (vac_nz N);rw [u,pu,mul_right_comm _ _ (metric (ground N):ℂ),orig]
  · apply mul_right_cancel₀ (vac_nz N);rw [d,pd,mul_right_comm _ _ (metric (ground N):ℂ),orig]
#print axioms transfer_lower
#print axioms matrix_up_down
end AdS5CFT4.Moduli.LLM.Radial
