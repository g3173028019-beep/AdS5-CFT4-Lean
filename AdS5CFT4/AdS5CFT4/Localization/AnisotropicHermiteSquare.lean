import AdS5CFT4.Localization.AnisotropicHermitePositiveGram
/-! Exact positive squared-Hermite expression for the full anisotropic
Wilson Cartan measurement. The signs of the two Slater permutations
combine into ONE real square for each common Hermite occupation list.
The finite-degree factor is therefore coefficientwise nonnegative,
not just positive at real t. -/
noncomputable section
open Real Finset Polynomial
namespace AdS5CFT4.Localization.AnisotropicWilson

abbrev Occupation(N:ℕ):=Fin N→Fin N
def fermiDegree(N:ℕ):ℕ:=∑i:Fin N,i.val
def gapDegree{N:ℕ}(a:Occupation N):ℕ:=fermiDegree N-∑i:Fin N,(a i).val
def factor{N:ℕ}(a:Occupation N):ℝ:=∏i:Fin N,((a i).val.factorial:ℝ)
def mark{N:ℕ}(h:cartan N)(a:Occupation N)(p:Equiv.Perm (Fin N)):ℝ:=
  eps p*∏i:Fin N,H (p i) (a i) (h i)
def amp{N:ℕ}(h:cartan N)(a:Occupation N):ℝ:=∑p:Equiv.Perm (Fin N),mark h a p

lemma mark_scale{N:ℕ}(h:cartan N)(a:Occupation N)(p:Equiv.Perm (Fin N))(t:ℝ):
    mark (scaled h t) a p=mark h a p*t^(gapDegree a):=by
  by_cases K:∀i:Fin N,(a i).val≤(p i).val
  · have E(i:Fin N):H (p i) (a i) (scaled h t i)=H (p i) (a i) (h i)*t^((p i).val-(a i).val):=by unfold H scaled;rw [mul_pow];ring
    have J:(∑i:Fin N,(p i).val)=fermiDegree N:=Equiv.sum_comp p (fun i:Fin N↦i.val)
    unfold mark gapDegree
    simp_rw [E,prod_mul_distrib,prod_pow_eq_pow_sum,sum_tsub_distrib _ (fun i _↦K i),J]
    ring
  · push_neg at K
    obtain ⟨i,I⟩:=K
    have H0(s:cartan N):H (p i) (a i) (s i)=0:=by simp [H,Nat.choose_eq_zero_of_lt I]
    have Z(s:cartan N):mark s a p=0:=by unfold mark;rw [prod_eq_zero (mem_univ i) (H0 s),mul_zero]
    rw [Z,Z,zero_mul]
lemma amp_scale{N:ℕ}(h:cartan N)(a:Occupation N)(t:ℝ):amp (scaled h t) a=amp h a*t^(gapDegree a):=by
  unfold amp
  simp_rw [mark_scale,←sum_mul]
lemma expanded{N:ℕ}(h:cartan N):
    sourceIntegral h=exp (lengthSq h/2)*∑a:Occupation N,factor a*(amp h a)^2:=by
  rw [sourceIntegral_hermite_formula]
  have R(p q:Equiv.Perm (Fin N))(i:Fin N):hermiteGram (p i) (q i) (h i)=exp ((h i)^2/2)*∑k:Fin N,contraction (p i) (q i) k (h i):=contraction_pad (p i).isLt _
  simp_rw [R]
  -- expose the original independent Gaussian completions
  have C:(∏i:Fin N,exp ((h i)^2/2))=exp (lengthSq h/2):=by
    rw [←exp_sum,lengthSq,sum_div]
  simp_rw [prod_mul_distrib,C,Fintype.prod_sum]
  have E(p q:Equiv.Perm (Fin N)):
      eps p*eps q*(exp (lengthSq h/2)*∑a:Occupation N,∏i:Fin N,contraction (p i) (q i) (a i) (h i))=
        exp (lengthSq h/2)*∑a:Occupation N,factor a*(mark h a p*mark h a q):=by
    rw [←mul_assoc,mul_comm (eps p*eps q),mul_assoc,mul_sum]
    congr 1
    apply sum_congr rfl;intro a _
    unfold contraction mark factor
    simp_rw [prod_mul_distrib]
    ring
  simp_rw [E,←mul_sum]
  congr 1
  calc
    (∑p:Equiv.Perm (Fin N),∑q:Equiv.Perm (Fin N),∑a:Occupation N,factor a*(mark h a p*mark h a q))=
        ∑p:Equiv.Perm (Fin N),∑a:Occupation N,∑q:Equiv.Perm (Fin N),factor a*(mark h a p*mark h a q):=by
      apply sum_congr rfl;intro p _;rw [sum_comm]
    _=∑a:Occupation N,∑p:Equiv.Perm (Fin N),∑q:Equiv.Perm (Fin N),factor a*(mark h a p*mark h a q):=sum_comm
    _=∑a:Occupation N,factor a*(amp h a)^2:=by
      apply sum_congr rfl;intro a _
      unfold amp
      rw [pow_two,sum_mul,mul_sum]
      apply sum_congr rfl;intro p _
      simp only [mul_sum]

def positivePoly{N:ℕ}(h:cartan N):ℝ[X]:=
    ∑a:Occupation N,monomial (gapDegree a) (factor a*(amp h a)^2)
theorem coeff_nonneg{N:ℕ}(h:cartan N)(j:ℕ):0≤(positivePoly h).coeff j:=by
  unfold positivePoly
  rw [finsetSum_coeff]
  apply sum_nonneg
  intro a _
  rw [coeff_monomial,Finsupp.single_apply]
  unfold factor
  split_ifs <;> positivity
theorem source_positive_coeff{N:ℕ}(h:cartan N)(t:ℝ):
    sourceIntegral (scaled h t)=exp (t^2*lengthSq h/2)*(positivePoly h).eval (t^2):=by
  rw [expanded,positivePoly,eval_finsetSum]
  have E:lengthSq (scaled h t)=t^2*lengthSq h:=by
    unfold lengthSq scaled
    simp_rw [mul_pow,←mul_sum]
  rw [E]
  congr 1
  apply sum_congr rfl;intro a _
  rw [amp_scale,eval_monomial,mul_pow,←pow_mul]
  rw [show gapDegree a*2=2*gapDegree a by omega,pow_mul]
  ring
theorem constant_positive{N:ℕ}(h:cartan N):0<(positivePoly h).coeff 0:=by
  rw [coeff_zero_eq_eval_zero]
  have E:=source_positive_coeff h 0
  simp only [zero_pow (by decide:2≠0),zero_mul,zero_div,exp_zero,one_mul] at E
  have C:scaled h 0=0:=by funext i;simp [scaled]
  rw [C,←partition] at E
  rw [←E];exact partition_pos _
#print axioms expanded
#print axioms coeff_nonneg
#print axioms source_positive_coeff
#print axioms constant_positive
end AdS5CFT4.Localization.AnisotropicWilson
