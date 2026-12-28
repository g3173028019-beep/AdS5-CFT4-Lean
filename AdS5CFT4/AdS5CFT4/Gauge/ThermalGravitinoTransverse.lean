import AdS5CFT4.Gauge.ThermalGravitinoConnection
/-! Original thermal transverse spin-3/2 sector: momentum along
x¹, physical vector only in x²,x³ and gamma trace zero. Unlike a
spinor-only ansatz, compute the original divergence and the
vector-index contribution to the full Dirac contraction. These
vanish from the true coupled covariant equations, not by omitting
the time or radial vector rows. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalGravitino
open Matrix Complex Finset AdS5CFT4.SUSY.SchurKK
open RNDirac (Ix gamma)
open ThermalDilatino (inverseViel spinConnection originalConnection scale rawRadial)
open scoped BigOperators

def selected(ψ:VectorSpin):Prop:=ψ 0=0 ∧ ψ 1=0 ∧ ψ 4=0 ∧ trace ψ=0
lemma trace_pair {ψ:VectorSpin}(h:selected ψ):gamma 2*ᵥψ 2+gamma 3*ᵥψ 3=0:=by
  obtain ⟨h0,h1,h4,ht⟩:=h
  simpa [trace,Fin.sum_univ_five,h0,h1,h4] using ht

def fourierJet(ω k:ℝ)(ψ d:VectorSpin)(a b:Ix):V:=
    if a=0 then d b else if a=1 then (Complex.I*(k:ℂ)) • ψ b
    else if a=4 then (-Complex.I*(ω:ℂ)) • ψ b else 0
theorem actual_fourier_trace(ω k:ℝ){ψ d:VectorSpin}(hp:selected ψ)(hd:selected d)(a:Ix):
    trace (fourierJet ω k ψ d a)=0:=by
  unfold fourierJet trace
  by_cases h:a=0
  · simp [h,show (∑b:Ix,gamma b*ᵥd b)=trace d from rfl,hd.2.2.2]
  · simp only [h,ite_false]
    by_cases h1:a=1
    · simp_rw [if_pos h1,Matrix.mulVec_smul,←smul_sum]
      rw [show (∑b:Ix,gamma b*ᵥψ b)=trace ψ from rfl,hp.2.2.2,smul_zero]
    · simp only [h1,ite_false]
      by_cases h4:a=4
      · simp_rw [if_pos h4,Matrix.mulVec_smul,←smul_sum]
        rw [show (∑b:Ix,gamma b*ᵥψ b)=trace ψ from rfl,hp.2.2.2,smul_zero]
      · simp [h4]

lemma anti_radial_pair {ψ:VectorSpin}(hp:selected ψ):
    (gamma 2*gamma 0)*ᵥψ 2+(gamma 3*gamma 0)*ᵥψ 3=0:=by
  rw [RNDirac.gamma_anti (by decide:(2:Ix)≠0),RNDirac.gamma_anti (by decide:(3:Ix)≠0),
    Matrix.neg_mulVec,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,
    ←neg_add,←Matrix.mulVec_add,trace_pair hp,Matrix.mulVec_zero,neg_zero]

theorem actual_covariant_divergence(L f r D ω k:ℝ){ψ d:VectorSpin}
    (hp:selected ψ)(hd:selected d):
    covDiv (physicalJet L f r D (fourierJet ω k ψ d) ψ)=0:=by
  obtain ⟨h0,h1,h4,ht⟩:=hp
  obtain ⟨d0,d1,d4,dt⟩:=hd
  have T:=anti_radial_pair (show selected ψ from ⟨h0,h1,h4,ht⟩)
  have A:spinConnection L f D 2=((ThermalDilatino.coefficient L f D 2:ℂ)/2) • (gamma 2*gamma 0):=
    spinConnection_simple _ _ _ _ (by decide)
  have B:spinConnection L f D 3=((ThermalDilatino.coefficient L f D 3:ℂ)/2) • (gamma 3*gamma 0):=
    spinConnection_simple _ _ _ _ (by decide)
  unfold covDiv physicalJet coordinateJet
  norm_num [Fin.sum_univ_five,fourierJet,vector_connection_exact,h0,h1,h4,d0,Matrix.mulVec_zero,
    RNDirac.eta,A,B,ThermalDilatino.coefficient,inverseViel,scale,smul_smul,Matrix.smul_mulVec]
  rw [←smul_add,T,smul_zero]

lemma actual_vector_slash(L f r D:ℝ){ψ:VectorSpin}(hp:selected ψ)(b:Ix):
    (∑a:Ix,(inverseViel L f r a a:ℂ) • (gamma a*ᵥvectorConnection L f D a b ψ))=0:=by
  obtain ⟨h0,h1,h4,ht⟩:=hp
  have T:=trace_pair (show selected ψ from ⟨h0,h1,h4,ht⟩)
  fin_cases b <;>
    norm_num [vector_connection_exact,Fin.sum_univ_five,h0,h1,h4,
      RNDirac.eta,ThermalDilatino.coefficient,inverseViel,scale,Matrix.mulVec_smul,smul_smul,
      Matrix.mulVec_neg,Matrix.mulVec_zero,smul_neg]
  have Q:(Real.sqrt f/L:ℝ) • (gamma 2*ᵥψ 2)+(Real.sqrt f/L:ℝ) • (gamma 3*ᵥψ 3)=0:=by
    rw [←smul_add,T,smul_zero]
  rw [←neg_add,←smul_add,Q,smul_zero,neg_zero]

theorem actual_vector_dirac(L f r D ω k:ℝ){ψ d:VectorSpin}
    (hp:selected ψ)(b:Ix):
    diracVector (physicalJet L f r D (fourierJet ω k ψ d) ψ) b=
      ((inverseViel L f r 0 0:ℂ) • (gamma 0*ᵥd b))+
      ((Complex.I*(k:ℂ)*(inverseViel L f r 1 1:ℂ)) • (gamma 1*ᵥψ b))+
      ((-Complex.I*(ω:ℂ)*(inverseViel L f r 4 4:ℂ)) • (gamma 4*ᵥψ b))+
      originalConnection L f r D*ᵥψ b:=by
  unfold diracVector physicalJet coordinateJet
  simp_rw [Matrix.mulVec_smul,Matrix.mulVec_add,smul_add,sum_add_distrib]
  rw [actual_vector_slash L f r D hp b,add_zero]
  have spinEq:(∑a:Ix,(inverseViel L f r a a:ℂ) •
      (gamma a*ᵥspinConnection L f D a*ᵥψ b))=originalConnection L f r D*ᵥψ b:=by
    unfold originalConnection
    simp_rw [Matrix.mulVec_mulVec,←Matrix.smul_mulVec,←Matrix.sum_mulVec]
  rw [spinEq]
  norm_num [Fin.sum_univ_five,fourierJet,Matrix.mulVec_smul,Matrix.mulVec_zero,Matrix.mulVec_neg,smul_neg,smul_smul]
  module

theorem true_original_transverse(L f r D ω k m:ℝ){ψ d:VectorSpin}
    (hp:selected ψ)(hd:selected d)(b:Ix):
    originalRS (m:ℂ) b ψ (physicalJet L f r D (fourierJet ω k ψ d) ψ)=
      (RNDirac.eta b:ℂ) • (
        rawRadial L f r D m (ψ b) (d b)+
        ((Complex.I*(k:ℂ)*(inverseViel L f r 1 1:ℂ)) • (gamma 1*ᵥψ b))+
        ((-Complex.I*(ω:ℂ)*(inverseViel L f r 4 4:ℂ)) • (gamma 4*ᵥψ b))) :=by
  rw [actual_RS_reduction _ _ _ _ hp.2.2.2
    (actual_trace_compatibility _ _ _ _ _ _ hp.2.2.2 (actual_fourier_trace ω k hp hd))
    (actual_covariant_divergence L f r D ω k hp hd)]
  rw [actual_vector_dirac _ _ _ _ _ _ hp]
  unfold rawRadial
  simp only [Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec]
  module
#print axioms actual_fourier_trace
#print axioms actual_covariant_divergence
#print axioms actual_vector_slash
#print axioms true_original_transverse
end AdS5CFT4.Gauge.ThermalGravitino
