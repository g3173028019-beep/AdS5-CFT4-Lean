import AdS5CFT4.Protected.GiantLightPairCrossPacket
/-! The true correlated Gaussian HHLL packet has three terms.
After unit variance t²+s²=1 their sum is a polynomial in the
square of the cross contraction t, with the full finite-rank
heavy-state annihilation norm retained. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.LightPair
open Finset MvPolynomial Exterior MeasureTheory
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.TraceSplit (tr lap)
open AdS5CFT4.Protected.GiantHHL.Color (inner_scale_left inner_scale_right fNorm)
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma creator_sum(F:Polys N){J:ℕ}(h:F.IsHomogeneous J):
 (∑e:Edge N,Gaussian.inner (X e*F) (X e*F))=((N:ℂ)^2+J)*Gaussian.inner F F:=by
 have E:(∑e:Edge N,X e*pderiv e F)=C (J:ℂ)*F:=by
   simpa [nsmul_eq_mul] using h.sum_X_mul_pderiv
 have H(e:Edge N):pderiv e (X e*F)=F+X e*pderiv e F:=by
   rw [pderiv_mul,pderiv_X];simp [Pi.single_apply]
 simp_rw [actual_adjoint,H,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right]
 rw [sum_add_distrib,←inner_sum_right univ F (fun e:Edge N=>X e*pderiv e F),E,inner_scale_right]
 simp [Fintype.card_prod,pow_two]
 ring

def diagonalWeight(N:ℕ):Pieces N→ℂ
 | none=>1
 | some none=>2*(N:ℂ)^2
 | some (some _)=>1

lemma packet_diagonal(F:Polys N)(t s:ℝ):
 (∫x,conj (actualCorrelated F t s x)*actualCorrelated F t s x ∂pairLaw N)=
 ∑i:Pieces N,Gaussian.inner (leftPacket F t s i) (leftPacket F t s i)*diagonalWeight N i:=by
 simp_rw [true_correlated_packet]
 rw [true_packet_measure]
 simp_rw [right_gram]
 apply sum_congr rfl;intro i _
 rw [sum_eq_single i]
 · rw [if_pos rfl]
   rfl
 · intro j _ h;simp [Ne.symm h]
 · simp

theorem actual_correlated_measure(F:Polys N)(t s:ℝ){J:ℕ}(h:F.IsHomogeneous J):
 (∫x,conj (actualCorrelated F t s x)*actualCorrelated F t s x ∂pairLaw N)=
 (t:ℂ)^4*Gaussian.inner (tr N 2*F) (tr N 2*F)+
 4*(t:ℂ)^2*(s:ℂ)^2*((N:ℂ)^2+J)*Gaussian.inner F F+
 (s:ℂ)^4*(2*(N:ℂ)^2)*Gaussian.inner F F:=by
 rw [packet_diagonal,Fintype.sum_option]
 simp only [Fintype.sum_option,leftPacket,diagonalWeight,one_mul,mul_one]
 simp_rw [inner_scale_left,inner_scale_right]
 simp only [map_pow,map_mul,map_ofNat,Complex.conj_ofReal]
 have K:(∑e:Edge N,2*(t:ℂ)*s*(2*(t:ℂ)*s*Gaussian.inner (X e*F) (X e*F)))=
   4*(t:ℂ)^2*(s:ℂ)^2*((N:ℂ)^2+J)*Gaussian.inner F F:=by
   simp_rw [←mul_assoc]
   rw [←mul_sum,creator_sum F h]
   ring
 rw [K]
 ring

theorem actual_unit_covariance(F:Polys N)(t s:ℝ){J:ℕ}(h:F.IsHomogeneous J)(hu:t^2+s^2=1):
 (∫x,conj (actualCorrelated F t s x)*actualCorrelated F t s x ∂pairLaw N)=
 (2*(N:ℂ)^2+4*(J:ℂ)*(t:ℂ)^2)*Gaussian.inner F F+
 (t:ℂ)^4*Gaussian.inner (lap F) (lap F):=by
 rw [actual_correlated_measure F t s h,measured_pair F h]
 have S:(s:ℂ)^2=1-(t:ℂ)^2:=by exact_mod_cast (show s^2=1-t^2 by linarith)
 rw [show (s:ℂ)^4=((s:ℂ)^2)^2 by ring,S]
 ring

theorem all_column_crossed{N J:ℕ}(hJ:J≤N)(t s:ℝ)(hu:t^2+s^2=1):
 (∫x,conj (actualCorrelated (column N J) t s x)*actualCorrelated (column N J) t s x ∂pairLaw N)=
 (2*(N:ℂ)^2+4*(J:ℂ)*(t:ℂ)^2+
   (if 2≤J then ((N-J+1:ℕ):ℂ)*((N-J+2:ℕ):ℂ) else 0)*(t:ℂ)^4)*fNorm N J:=by
 rw [actual_unit_covariance _ t s (GiantHHL.column_degree N J) hu,column_norm]
 change (2*(N:ℂ)^2+4*(J:ℂ)*(t:ℂ)^2)*fNorm N J+_ = _
 by_cases h2:2≤J
 · obtain ⟨k,rfl⟩:∃k,J=k+2:=⟨J-2,by omega⟩
   rw [cut_norm,if_pos (by omega)]
   have A:N-(k+1)=N-(k+2)+1:=by omega
   have B:N-k=N-(k+2)+2:=by omega
   rw [cutCoeff,A,B,Nat.cast_mul];ring
 · rw [small_hom_lower _ (GiantHHL.column_degree N J) (by omega),if_neg h2]
   simp [Gaussian.inner_coeff]

#print axioms actual_unit_covariance
#print axioms all_column_crossed
end AdS5CFT4.Protected.GiantHHL.LightPair
