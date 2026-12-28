import AdS5CFT4.Gauge.STULongNeutralMatterEnds
/-! All five actual neutral matter modes have vanishing work
at both physical endpoints when their original sources vanish.
The positive Sturm identities force all five fields to vanish. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology ComplexConjugate
def nWeightR(t:ℝ):ℝ:=t*(1-t^4)
def nElPotR(t:ℝ):ℝ:=t*(4/(1-t^4)+16)
def nBFPotR(t:ℝ):ℝ:=4*t^3+nElPotR t
theorem nWeightR_pos{t:ℝ}(ht:t∈Ioo (0:ℝ) 1):0<nWeightR t:=mul_pos ht.1 (neutral_black_pos ht.1 ht.2)
theorem nElPotR_pos{t:ℝ}(ht:t∈Ioo (0:ℝ) 1):0<nElPotR t:=by
  have tp:=ht.1;have F:=neutral_black_pos ht.1 ht.2
  unfold nElPotR;positivity
theorem nBFPotR_pos{t:ℝ}(ht:t∈Ioo (0:ℝ) 1):0<nBFPotR t:=by
  have tp:=ht.1;have E:=nElPotR_pos ht
  unfold nBFPotR;positivity
theorem actual_nWeightR(t:ℝ):nWeight (t:ℂ)=(nWeightR t:ℂ):=by simp [nWeight,nWeightR,nBlack]
theorem actual_nElPotR(t:ℝ):nElPot (t:ℂ)=(nElPotR t:ℂ):=by simp [nElPot,nElPotR,nBlack]
theorem actual_nBFPotR(t:ℝ):nBFPot (t:ℂ)=(nBFPotR t:ℂ):=by simp [nBFPot,nBFPotR,actual_nElPotR]
theorem neutral_bf_zero{u y:ℝ→State15}{δ:ℝ}(dp:0<δ)(Y:AnalyticAt ℝ y 0)
    (M:EqOn u (frobState (0:Charge) 1 2 y) (Ioo 1 (1+δ)))
    (J:∀t∈Ioo (0:ℝ) 1,HasDerivAt (uvPhysicalState u)
      ((t⁻¹:ℝ) • nRHS (t:ℂ) (uvPhysicalState u t)) t)
    {src:UVSources}{resp:UVResponses}
    (S:Tendsto (fun t=>uvSourceRead (uvPhysicalState u t)) (𝓝[>] (0:ℝ)) (𝓝 src))
    (R:Tendsto (uvFiniteResponse (uvPhysicalState u) src) (𝓝[>] (0:ℝ)) (𝓝 resp))
    (Z:physicalSource 2 (I*4) src=0)(i:Fin 2):
    ∀t∈Ioo (0:ℝ) 1,uvPhysicalState u t (nBFVal i)=0:=by
  have V0:=neutral_bf_uv_val R Z i
  have Q0:=neutral_bf_uv_flux S Z i
  have W0:=actual_sturm_work_limit V0 Q0
  have H:weight (nBFVal i)=0:=by fin_cases i <;>rfl
  have V1:=neutral_weight_nonneg_limit dp Y M _ (Or.inl H)
  have Q1:=neutral_bf_hor_flux dp Y M i
  have W1:=actual_sturm_work_limit V1 Q1
  apply neutral_positive_sturm_unique (W:=nWeightR) (V:=nBFPotR)
  · intro t ht
    simpa only [actual_nWeightR,actual_nBFPotR] using actual_neutral_bf_sturm ht (J t ht) i
  · exact fun _ ht=>nWeightR_pos ht
  · exact fun _ ht=>nBFPotR_pos ht
  · simpa using W0
  · simpa using W1
theorem neutral_el_zero{u y:ℝ→State15}{δ:ℝ}(dp:0<δ)(Y:AnalyticAt ℝ y 0)
    (M:EqOn u (frobState (0:Charge) 1 2 y) (Ioo 1 (1+δ)))
    (J:∀t∈Ioo (0:ℝ) 1,HasDerivAt (uvPhysicalState u)
      ((t⁻¹:ℝ) • nRHS (t:ℂ) (uvPhysicalState u t)) t)
    {src:UVSources}{resp:UVResponses}
    (S:Tendsto (fun t=>uvSourceRead (uvPhysicalState u t)) (𝓝[>] (0:ℝ)) (𝓝 src))
    (R:Tendsto (uvFiniteResponse (uvPhysicalState u) src) (𝓝[>] (0:ℝ)) (𝓝 resp))
    (Z:physicalSource 2 (I*4) src=0)(i:N):
    ∀t∈Ioo (0:ℝ) 1,uvPhysicalState u t (nElVal i)=0:=by
  have V0:=neutral_el_uv_val R Z i
  have Q0:=neutral_el_uv_flux S Z i
  have W0:=actual_sturm_work_limit V0 Q0
  have H:weight (nElVal i)=0:=by fin_cases i <;>rfl
  have V1:=neutral_weight_nonneg_limit dp Y M _ (Or.inl H)
  have Q1:=neutral_el_hor_flux dp Y M i
  have W1:=actual_sturm_work_limit V1 Q1
  apply neutral_positive_sturm_unique (W:=nWeightR) (V:=nElPotR)
  · intro t ht
    simpa only [actual_nWeightR,actual_nElPotR] using actual_neutral_el_sturm ht (J t ht) i
  · exact fun _ ht=>nWeightR_pos ht
  · exact fun _ ht=>nElPotR_pos ht
  · simpa using W0
  · simpa using W1
#print axioms neutral_bf_zero
#print axioms neutral_el_zero
end AdS5CFT4.Gauge.STULongDual
