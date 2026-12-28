import AdS5CFT4.SUSY.SL21FiniteWeighted
/-! Transport the measured Gram to the actual finite-color
vertex. There is no requirement that raw trace words be
independent at finite N. The statement concerns the selected
mode cutoff; restricting to the physical one-odd sector makes
it the mixed scalar/fermionic Gram. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL21Finite
open AdS5CFT4.SUSY.SL2Finite (Poly Coord V mono vertex_entries V_Hermitian sum2_read bra_smul ket_smul)
open AdS5CFT4.Protected.Gaussian (inner self_pos)
open AdS5CFT4.Perturbative.BargmannTransport
set_option backward.isDefEq.respectTransparency false
lemma rescale_smul{N:ℕ}(a:ℂ)(P:Poly 4 N):rescale N (a • P)=a • rescale N P:=by
 simp only [MvPolynomial.smul_eq_C_mul,map_mul,rescaleC]
lemma rescaleV{N:ℕ}(a b c d:Fin 4)(P:Poly 4 N):
 rescale N (V a b c d P)=
 (scaleFactor a*scaleFactor b/(scaleFactor c*scaleFactor d)) • V a b c d (rescale N P):=by
 rw [vertex_entries,vertex_entries]
 simp only [map_sum,rescale_smul,scale_mono,Finset.smul_sum,smul_smul,mul_comm]
def normH{N:ℕ}(P:Poly 4 N):Poly 4 N:=
 (-(1/(2*(N:ℂ)))) •
 ∑a:Fin 4×Fin 4,∑c:Fin 4×Fin 4,normalizedSpin a.1 a.2 c.1 c.2 • V a.1 a.2 c.1 c.2 P
theorem rescaleH{N:ℕ}(P:Poly 4 N):rescale N (H P)=normH (rescale N P):=by
 unfold H normH
 simp only [map_sum,rescale_smul,rescaleV,smul_smul,normalizedSpin]
 rw [sum2_read]
 simp_rw [sum2_read (ι:=Fin 4)]
 apply congrArg (fun P:Poly 4 N=> (-(1/(2*(N:ℂ)))) • P)
 apply Finset.sum_congr rfl;intro a _
 apply Finset.sum_congr rfl;intro b _
 apply Finset.sum_congr rfl;intro c _
 apply Finset.sum_congr rfl;intro d _
 congr 1;ring
set_option backward.isDefEq.respectTransparency true in
theorem normalized_Hermitian{N:ℕ}(P Q:Poly 4 N):inner (normH P) Q=inner P (normH Q):=by
 rw [normH,normH,bra_smul,ket_smul]
 have C0:(starRingEnd ℂ) (-(1/(2*(N:ℂ))))= -(1/(2*(N:ℂ))):=by simp [map_ofNat]
 rw [C0]
 apply congrArg (fun r:ℂ=> (-(1/(2*(N:ℂ))))*r)
 simp_rw [inner_sum_left,inner_sum_right,bra_smul,ket_smul,normalized_spin_real,V_Hermitian]
 rw [Finset.sum_comm]
 simp only [normalized_spin_sym]
def physicalGram{N:ℕ}(P Q:Poly 4 N):ℂ:=inner (rescale N P) (rescale N Q)
theorem physical_Hermitian{N:ℕ}(P Q:Poly 4 N):
 physicalGram (H P) Q=physicalGram P (H Q):=by
 unfold physicalGram
 rw [rescaleH,rescaleH]
 exact normalized_Hermitian _ _
def invScale(N:ℕ):Poly 4 N→+*Poly 4 N:=
 eval₂Hom C (fun i=>C ((scaleFactor i.1)⁻¹)*X i)
theorem rescale_leftInverse(N:ℕ)(P:Poly 4 N):invScale N (rescale N P)=P:=by
 induction P using MvPolynomial.induction_on with
 | C a => simp [invScale,rescaleC]
 | add f g hf hg => simp [hf,hg]
 | mul_X f i hf =>
  rw [map_mul,map_mul,hf,rescaleX]
  have A:invScale N (C (scaleFactor i.1))=C (scaleFactor i.1):=by simp [invScale]
  have B:invScale N (X i)=C ((scaleFactor i.1)⁻¹)*X i:=by simp [invScale]
  rw [map_mul,A,B]
  have E:C (scaleFactor i.1)*C ((scaleFactor i.1)⁻¹)=(1:Poly 4 N):=by
   rw [←map_mul,mul_inv_cancel₀ (sf_ne _),map_one]
  linear_combination (f*X i)*E
theorem physical_pos{N:ℕ}(P:Poly 4 N)(hp:P≠0):0<(physicalGram P P).re:=by
 apply self_pos
 intro H
 apply hp
 rw [←rescale_leftInverse N P,H,map_zero]
theorem physical_eigen_real{N:ℕ}{P:Poly 4 N}{x:ℂ}(hp:P≠0)
 (h:H P=x • P):x.im=0:=by
 have G:=physical_Hermitian P P
 rw [h] at G
 simp only [physicalGram,rescale_smul,bra_smul,ket_smul] at G
 have e:inner (rescale N P) (rescale N P)≠0:=by
  intro Z
  have A:=physical_pos P hp
  change 0<(inner (rescale N P) (rescale N P)).re at A
  rw [Z] at A
  norm_num at A
 have S:(starRingEnd ℂ) x=x:=mul_right_cancel₀ e G
 have I:=congrArg Complex.im S
 change -x.im=x.im at I
 linarith
#print axioms rescaleH
#print axioms physical_Hermitian
#print axioms physical_pos
#print axioms physical_eigen_real
end AdS5CFT4.SUSY.SL21Finite
