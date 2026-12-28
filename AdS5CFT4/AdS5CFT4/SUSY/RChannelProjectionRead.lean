import AdS5CFT4.SUSY.RChannelOrthogonalProjection

/-! Actual normalized integral extracts every coefficient
from any supplied finite expansion by the physical R
harmonic polynomials; no completeness of a general
interacting spectrum is assumed. -/
noncomputable section
open Polynomial MeasureTheory BigOperators
namespace AdS5CFT4.SUSY.RChannel
abbrev Label:=ℕ×ℕ
def normFactor(n m:ℕ):ℝ:=(2*(n:ℝ)+3)*(2*(m:ℝ)+1)/2
def projection(n m:ℕ)(F:ℝ→ℝ→ℝ):ℝ:=
 normFactor n m*(∫ a in (0:ℝ)..1,∫ b in (0:ℝ)..1,(a-b)^2*realHarm n m a b*F a b)

lemma continuous_legv(n:ℕ):Continuous (legv n):=(realLeg n).continuous
lemma weighted_product(n m p q:ℕ)(a b:ℝ):
 (a-b)^2*realHarm n m a b*realHarm p q a b=realDet n m a b*realDet p q a b:=by
 rw [←weighted_real,←weighted_real];ring
lemma inner_continuous(n m p q:ℕ)(a c:ℝ):
 Continuous (fun b=>c*((a-b)^2*realHarm n m a b*realHarm p q a b)):=by
 simp_rw [weighted_product,realDet]
 apply continuous_const.mul
 apply Continuous.mul <;>
   apply Continuous.sub <;>
   exact continuous_const.mul (continuous_legv _)
lemma outer_continuous(n m p q:ℕ)(c:ℝ):
 Continuous (fun a=>c*(∫ b in (0:ℝ)..1,(a-b)^2*realHarm n m a b*realHarm p q a b)):=by
 simp_rw [inner_actual,inner_expanded]
 apply continuous_const.mul
 exact (((((continuous_legv _).mul (continuous_legv _)).mul continuous_const).sub
    (((continuous_legv _).mul (continuous_legv _)).mul continuous_const)).sub
    (((continuous_legv _).mul (continuous_legv _)).mul continuous_const)).add
    (((continuous_legv _).mul (continuous_legv _)).mul continuous_const)

def finiteExpansion(S:Finset Label)(c:Label→ℝ):ℝ→ℝ→ℝ:=
 fun a b=>∑ i∈S,c i*realHarm i.1 i.2 a b

lemma projection_linear(n m:ℕ)(S:Finset Label)(c:Label→ℝ):
 projection n m (finiteExpansion S c)=
 normFactor n m*∑ i∈S,c i*weightedGram n m i.1 i.2:=by
 unfold projection finiteExpansion
 have E(a:ℝ):
  (fun b=>(a-b)^2*realHarm n m a b*(∑i∈S,c i*realHarm i.1 i.2 a b))=
  (fun b=>∑i∈S,c i*((a-b)^2*realHarm n m a b*realHarm i.1 i.2 a b)):=by
   funext b
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl;intro i _
   ring
 have F(a:ℝ):
   (∫ b in (0:ℝ)..1,(a-b)^2*realHarm n m a b*(∑ i∈S,c i*realHarm i.1 i.2 a b))=
   ∑ i∈S,c i*(∫ b in (0:ℝ)..1,(a-b)^2*realHarm n m a b*realHarm i.1 i.2 a b):=by
   change (∫ b in (0:ℝ)..1,(fun b=>(a-b)^2*realHarm n m a b*(∑ i∈S,c i*realHarm i.1 i.2 a b)) b)=_
   rw [E a]
   rw [intervalIntegral.integral_finsetSum (fun i _=>(inner_continuous n m i.1 i.2 a (c i)).intervalIntegrable _ _)]
   simp_rw [intervalIntegral.integral_const_mul]
 simp only [F]
 rw [intervalIntegral.integral_finsetSum (fun i _=>(outer_continuous n m i.1 i.2 (c i)).intervalIntegrable _ _)]
 simp only [intervalIntegral.integral_const_mul,weightedGram]

theorem actual_projection(n m:ℕ)(hm:m≤n)(S:Finset Label)(c:Label→ℝ)
 (h:∀ i ∈ S, i.2 ≤ i.1):
 projection n m (finiteExpansion S c)=if (n,m)∈S then c (n,m) else 0:=by
 rw [projection_linear]
 have H(i:Label)(hi:i∈S):c i*weightedGram n m i.1 i.2=
  if i=(n,m) then c i*(2/((2*(n:ℝ)+3)*(2*(m:ℝ)+1))) else 0:=by
  rw [harmonic_orthonormal _ _ _ _ hm (h i hi)]
  by_cases E:i=(n,m)
  · subst i;simp
  · have D:¬(n=i.1∧m=i.2):=fun hd=>E (Prod.ext hd.1.symm hd.2.symm)
    simp [E,D]
 rw [Finset.sum_congr rfl H]
 by_cases A:(n,m)∈S
 · rw [if_pos A,Finset.sum_eq_single_of_mem (n,m) A (fun i _ hi=>by simp [hi])]
   simp only [ite_true]
   unfold normFactor
   have B:(2*(n:ℝ)+3)≠0:=by positivity
   have C:(2*(m:ℝ)+1)≠0:=by positivity
   field_simp [B,C] <;>ring
 · rw [if_neg A]
   have F:∑i∈S,(if i=(n,m) then c i*(2/((2*(n:ℝ)+3)*(2*(m:ℝ)+1))) else 0)=0:=by
    apply Finset.sum_eq_zero;intro i hi
    have D:i≠(n,m):=fun d=>A (d ▸ hi)
    simp [D]
   rw [F,mul_zero]
#print axioms actual_projection
end AdS5CFT4.SUSY.RChannel
