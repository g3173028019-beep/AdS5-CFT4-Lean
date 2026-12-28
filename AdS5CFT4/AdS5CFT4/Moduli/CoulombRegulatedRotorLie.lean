import AdS5CFT4.Moduli.CoulombRegulatedRotorTrace
import AdS5CFT4.Moduli.CoulombRegulatedDiracSquare
/-! Actual spin Lie brackets. Both original vector and Weyl bilinears
represent exactly the same orthogonal Lie algebra; the normalization
of the spin insertions is fixed, not chosen to force cancellation. -/
noncomputable section
open Matrix BigOperators AdS5CFT4.SUSY.IIBSpin
namespace AdS5CFT4.Moduli.RegulatedW
def mcomm {σ:Type*}[Fintype σ](A B:Matrix σ σ ℂ):Matrix σ σ ℂ:=A*B-B*A
def fullJ(i j:I10):M32:=(1/4:ℂ) • (fullPair i j-fullPair j i)
lemma gamma_cliff_delta(i j:I10):
 euGamma i*euGamma j+euGamma j*euGamma i=(2*δ i j) • (1:M32):=by
 have H:=gamma_pair_sum i j
 change euGamma i*euGamma j+euGamma j*euGamma i=_ at H
 rw [H]
 by_cases h:i=j <;>simp [δ,h]
lemma pair_gamma_bracket(i j k:I10):
 mcomm (fullPair i j) (euGamma k)=(2*δ j k) • euGamma i-(2*δ i k) • euGamma j:=by
 unfold mcomm fullPair
 calc
  _=euGamma i*(euGamma j*euGamma k+euGamma k*euGamma j)-
       (euGamma i*euGamma k+euGamma k*euGamma i)*euGamma j:=by noncomm_ring
  _=_:=by rw [gamma_cliff_delta,gamma_cliff_delta,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
lemma fullJ_gamma(i j k:I10):
 mcomm (fullJ i j) (euGamma k)=δ j k • euGamma i-δ i k • euGamma j:=by
 unfold fullJ
 have E:mcomm ((1/4:ℂ) • (fullPair i j-fullPair j i)) (euGamma k)=
  (1/4:ℂ) • (mcomm (fullPair i j) (euGamma k)-mcomm (fullPair j i) (euGamma k)):=by
  unfold mcomm
  simp only [smul_mul_assoc,mul_smul_comm,mul_sub,sub_mul,smul_sub]
  module
 rw [E,pair_gamma_bracket,pair_gamma_bracket]
 module
lemma comm_pair_rule(A:M32)(k l:I10):
 mcomm A (fullPair k l)=mcomm A (euGamma k)*euGamma l+euGamma k*mcomm A (euGamma l):=by
 unfold mcomm fullPair
 noncomm_ring
lemma fullJ_lie(i j k l:I10):
 mcomm (fullJ i j) (fullJ k l)=
 δ j k • fullJ i l-δ i k • fullJ j l-δ j l • fullJ i k+δ i l • fullJ j k:=by
 have E:mcomm (fullJ i j) (fullJ k l)=
  (1/4:ℂ) • (mcomm (fullJ i j) (fullPair k l)-mcomm (fullJ i j) (fullPair l k)):=by
  change mcomm (fullJ i j) ((1/4:ℂ) • (fullPair k l-fullPair l k))=_
  unfold mcomm
  simp only [smul_mul_assoc,mul_smul_comm,mul_sub,sub_mul,smul_sub]
  module
 rw [E,comm_pair_rule,comm_pair_rule]
 simp only [fullJ_gamma]
 unfold fullJ fullPair
 simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_sub,smul_smul]
 module
lemma fullJ_even(i j:I10):Even (fullJ i j):=even_smul _ (even_sub (even_pair i j) (even_pair j i))
lemma top_fullJ(i j:I10):(fullJ i j).toBlocks₁₁=jF i j:=rfl
lemma top_add(A B:M32):(A+B).toBlocks₁₁=A.toBlocks₁₁+B.toBlocks₁₁:=rfl
theorem fermion_lie(i j k l:I10):
 mcomm (jF i j) (jF k l)=
 δ j k • jF i l-δ i k • jF j l-δ j l • jF i k+δ i l • jF j k:=by
 have E:=congrArg Matrix.toBlocks₁₁ (fullJ_lie i j k l)
 unfold mcomm at E ⊢
 rw [top_sub,top_mul_of_left (fullJ_even i j),top_mul_of_left (fullJ_even k l)] at E
 simp only [top_add,top_sub,top_smul,top_fullJ] at E
 exact E
lemma unit_product(i j k l:I10):eV i j*eV k l=δ j k • eV i l:=by
 unfold eV δ
 by_cases h:j=k
 · subst k
   simp [Matrix.single_mul_single_same]
 · simp [h,Matrix.single_mul_single_of_ne]
theorem vector_lie(i j k l:I10):
 mcomm (jV i j) (jV k l)=
 δ j k • jV i l-δ i k • jV j l-δ j l • jV i k+δ i l • jV j k:=by
 unfold mcomm jV
 simp only [sub_mul,mul_sub,unit_product,smul_sub,δ_comm]
 module
#print axioms fermion_lie
#print axioms vector_lie
end AdS5CFT4.Moduli.RegulatedW
