import AdS5CFT4.Perturbative.BargmannTransport
import AdS5CFT4.Perturbative.HolomorphicFtermVertex

/-! Exact measured three-distinct-flavor cubic color Gram for the
Konishi classical superpotential descendant. Every color entry is
an original independent unit complex Gaussian; no planar
sewing or Lie-Casimir norm assumption. The tracefree center
projection is checked separately. -/
noncomputable section
namespace AdS5CFT4.Protected.KonishiN1
open AdS5CFT4.Protected.Gaussian (inner inner_coeff multiplicity)
open AdS5CFT4.Perturbative.BargmannTransport MvPolynomial Matrix Finset
open scoped BigOperators Classical
abbrev Edge(N:ℕ):=Fin N×Fin N
abbrev Color(N:ℕ):=Fin N×Fin N×Fin N
abbrev Poly(N:ℕ):=AdS5CFT4.Perturbative.HolomorphicFterm.Poly (Fin 3) (Fin N)
def word {N:ℕ}(a b c:Edge N):Poly N:=X (0,a)*(X (1,b)*(X (2,c)*1))
lemma triple_word_gram {N:ℕ}(a b c A B C:Edge N):
    inner (word a b c) (word A B C)=if a=A∧b=B∧c=C then 1 else 0:=by
  unfold word
  rw [actual_adjoint,actual_adjoint,actual_adjoint]
  by_cases H:a=A <;>by_cases I:b=B <;>by_cases J:c=C
  all_goals simp [pderiv_mul,pderiv_X,Pi.single_apply,Prod.ext_iff,H,I,J,inner_coeff,AdS5CFT4.Protected.Gaussian.multiplicity]
def forward{N:ℕ}(u:Color N):Poly N:=word (u.1,u.2.1) (u.2.1,u.2.2) (u.2.2,u.1)
def reverse{N:ℕ}(u:Color N):Poly N:=word (u.1,u.2.1) (u.2.2,u.1) (u.2.1,u.2.2)
def cycle{N:ℕ}(u:Color N):Prop:=u.1=u.2.1∧u.2.1=u.2.2
lemma sameFF{N:ℕ}(u v:Color N):inner (forward u) (forward v)=if u=v then 1 else 0:=by
  unfold forward;rw [triple_word_gram]
  congr 1
  simp only [Prod.ext_iff]
  apply propext;tauto
lemma sameRR{N:ℕ}(u v:Color N):inner (reverse u) (reverse v)=if u=v then 1 else 0:=by
  unfold reverse;rw [triple_word_gram]
  congr 1
  simp only [Prod.ext_iff]
  apply propext;tauto
lemma mixedFR{N:ℕ}(u v:Color N):inner (forward u) (reverse v)=if u=v∧cycle u then 1 else 0:=by
  unfold forward reverse cycle;rw [triple_word_gram]
  congr 1
  simp only [Prod.ext_iff]
  apply propext
  constructor <;>intro h <;>obtain ⟨i,j,k⟩:=u <;>obtain ⟨l,m,n⟩:=v <;>simp at h ⊢ <;>grind
def Ftrace(N:ℕ):Poly N:=∑u:Color N,forward u
def Rtrace(N:ℕ):Poly N:=∑u:Color N,reverse u
lemma diagonal_sum(N:ℕ):(∑u:Color N,∑v:Color N,if u=v then (1:ℂ) else 0)=(N:ℂ)^3:=by
  simp [Fintype.card_prod];ring
lemma all_equal_sum(N:ℕ):(∑u:Color N,if cycle u then (1:ℂ) else 0)=(N:ℂ):=by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have H(i j:Fin N):(∑k:Fin N,if cycle (i,j,k) then (1:ℂ) else 0)=(if i=j then 1 else 0):=by
    by_cases E:i=j <;>simp [cycle,E]
  simp_rw [H]
  simp
lemma measured_FF(N:ℕ):inner (Ftrace N) (Ftrace N)=(N:ℂ)^3:=by
  rw [Ftrace,inner_sum_left]
  simp_rw [inner_sum_right,sameFF]
  exact diagonal_sum N
lemma measured_RR(N:ℕ):inner (Rtrace N) (Rtrace N)=(N:ℂ)^3:=by
  rw [Rtrace,inner_sum_left]
  simp_rw [inner_sum_right,sameRR]
  exact diagonal_sum N
lemma measured_FR(N:ℕ):inner (Ftrace N) (Rtrace N)=(N:ℂ):=by
  rw [Ftrace,Rtrace,inner_sum_left]
  simp_rw [inner_sum_right,mixedFR]
  have H(u:Color N):(∑v:Color N,if u=v∧cycle u then (1:ℂ) else 0)=if cycle u then 1 else 0:=by
    by_cases E:cycle u <;>simp [E]
  simp_rw [H]
  exact all_equal_sum N
def cubic(N:ℕ):Poly N:=Ftrace N-Rtrace N
theorem true_cubic_gram(N:ℕ):inner (cubic N) (cubic N)=2*(N:ℂ)*((N:ℂ)^2-1):=by
  have E:inner (Rtrace N) (Ftrace N)=(N:ℂ):=by rw [←inner_conj,measured_FR];simp
  rw [cubic,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,measured_FF,measured_RR,measured_FR,E]
  ring
#print axioms triple_word_gram
#print axioms measured_FR
#print axioms true_cubic_gram
end AdS5CFT4.Protected.KonishiN1
