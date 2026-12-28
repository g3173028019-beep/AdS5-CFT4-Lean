import AdS5CFT4.Protected.S5FinitePacketOrthogonal
import AdS5CFT4.Protected.TenGreenZonalTrace

/-! Actual localized angular point packets from the finite-N primitive
CFT Hilbert layers J=2,...,K (K≤N). Every source mode is the genuine
finite-rank normalized monic SPO polynomial, and every angular
coefficient is the measured S5 zonal projector. Their physical Gaussian
inner reads the actual cutoff angular reproducing kernel. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Packet
open MvPolynomial Finset RoundFive KK.Polarization MixedExchange RoundFive.GeneralMoment
open TenGreen.Zonal
open scoped Classical ComplexConjugate

def pointCoeff(k:ℕ):ℂ:=(((k+2:ℕ):ℂ)+2)/(2*(Real.pi:ℂ)^3)
def pointH(k:ℕ)(s:S):S5Spectral.Harmonic k:=
 ⟨⟨C (pointCoeff k)*solid (real6 s) (k+2),(solid_hom _ _).C_mul _⟩,by
   apply Subtype.ext
   change lap (C (pointCoeff k)*solid (real6 s) (k+2))=0
   rw [show C (pointCoeff k)*solid (real6 s) (k+2)=pointCoeff k • solid (real6 s) (k+2) by rw [smul_eq_C_mul],map_smul,solid_harm,smul_zero]⟩

lemma point_read(k:ℕ)(s t:S):eval (real6 t) (pointH k s).val.val=projector s t (k+2):=by
 simp [pointH,pointCoeff,projector]

def pointOp(N k:ℕ)(s:S):Poly (Axis×(Fin N×Fin N)):=actualSPO N k (pointH k s)

theorem actual_point_overlap{N k:ℕ}(hk:k+2≤N)(s t:S):Gaussian.inner (pointOp N k s) (pointOp N k t)=projector t s (k+2):=by
 unfold pointOp;rw [finite_rank_harmonic_isometry hk]
 simp_rw [point_read]
 have H:=projector_all_degrees s (k+2) (k+2) (pointH k t).val.val (pointH k t).val.property
 have Q:lap (pointH k t).val.val=0:=congrArg Subtype.val (pointH k t).property
 specialize H Q
 simpa [point_read] using H

theorem whole_point_overlap{N i j:ℕ}(s t:S)(hi:i+2≤N)(hj:j+2≤N):
 Gaussian.inner (pointOp N i s) (pointOp N j t)=if i=j then projector t s (i+2) else 0:=by
 split
 · rename_i e;subst j;rw [actual_point_overlap hi]
 · rename_i e;exact distinct_actualSPO N i j e _ _

def packet(N K:ℕ)(r:ℝ)(s:S):Poly (Axis×(Fin N×Fin N)):=∑k∈range K,C ((r:ℂ)^(k+2))*pointOp N k s

theorem exact_cutoff_packet{N K:ℕ}(hk:K+1≤N)(r:ℝ)(s t:S):
 Gaussian.inner (packet N K r s) (packet N K r t)=∑k∈range K,((r^2:ℝ):ℂ)^(k+2)*projector t s (k+2):=by
 unfold packet
 simp_rw [Perturbative.BargmannTransport.inner_sum_left,Perturbative.BargmannTransport.inner_sum_right,
 WickReal.Frame.inner_scalarL,WickReal.Frame.inner_scalarR,map_pow,Complex.conj_ofReal]
 apply sum_congr rfl;intro i hi
 have hi':i+2≤N:=by have:=mem_range.mp hi;omega
 have E(j:ℕ)(hj:j∈range K):Gaussian.inner (pointOp N i s) (pointOp N j t)=if i=j then projector t s (i+2) else 0:=whole_point_overlap s t hi' (by have:=mem_range.mp hj;omega)
 have H(j:ℕ)(hj:j∈range K):((r:ℂ)^(i+2))*((r:ℂ)^(j+2))*Gaussian.inner (pointOp N i s) (pointOp N j t)=
 if j=i then ((r^2:ℝ):ℂ)^(i+2)*projector t s (i+2) else 0:=by
  rw [E j hj]
  by_cases h:j=i
  · subst j;simp [←mul_pow,pow_two]
  · simp [h,Ne.symm h]
 calc _=∑j∈range K,if j=i then ((r^2:ℝ):ℂ)^(i+2)*projector t s (i+2) else 0:=by apply sum_congr rfl;intro j hj;simpa [mul_assoc] using H j hj
      _=_:=by
        rw [sum_eq_single i]
        · simp
        · intro j hj hne;simp [hne]
        · intro H;exact (H hi).elim

theorem physical_diagonal{N k:ℕ}(hk:k+2≤N)(s:S):
 Gaussian.inner (pointOp N k s) (pointOp N k s)=(Module.finrank ℂ (S5Spectral.Harmonic k):ℂ)/(Real.pi:ℂ)^3:=by rw [actual_point_overlap hk,matches_harmonic_rank]

#print axioms actual_point_overlap
#print axioms exact_cutoff_packet
end AdS5CFT4.Protected.S5Packet
