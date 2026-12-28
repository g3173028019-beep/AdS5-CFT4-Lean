import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
/-! # Actual finite magnetic-flux sum for the K3 hyperbolic-lattice input
A hyperbolic pair is two binary coordinates with quadratic sign
(−1)^(ab) and Fourier bilinear sign (−1)^(ad+bc).
For K3 one specifies the even unimodular intersection lattice modulo
two as eleven of these pairs (hep-th/9408074, around Eq.4.15).
The product, the actual sum over all 4^g functions, and its finite
Fourier transform are calculated for any g, not by fitting a three
by three matrix of sector weights.
-/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.VafaWittenFlux
abbrev Pair:=Bool×Bool
abbrev Flux(g:ℕ):=Fin g→Pair
def zpair:Pair:=(false,false)
def zeroFlux(g:ℕ):Flux g:=fun _ ↦zpair
def qpair(a:Pair):ℤ:=if a.1 && a.2 then -1 else 1
def phase(a b:Pair):ℤ:=if Bool.xor (a.1 && b.2) (a.2 && b.1) then -1 else 1
def q {g:ℕ}(v:Flux g):ℤ:=∏i,qpair (v i)
def chi {g:ℕ}(v u:Flux g):ℤ:=∏i,phase (v i) (u i)
theorem qp_square(a:Pair):qpair a*qpair a=1:=by
  rcases a with ⟨a,b⟩;cases a <;> cases b <;> decide
theorem q_square {g:ℕ}(v:Flux g):q v*q v=1:=by
  unfold q;rw [←prod_mul_distrib]
  simp_rw [qp_square];simp
theorem q_zero(g:ℕ):q (zeroFlux g)=1:=by simp [q,zeroFlux,qpair,zpair]
theorem chi_zpair(a:Pair):phase a zpair=1:=by rcases a with ⟨a,b⟩;cases a <;>cases b <;>decide
theorem chi_zero {g:ℕ}(v:Flux g):chi v (zeroFlux g)=1:=by simp [chi,zeroFlux,chi_zpair]
theorem plain_pair(a:Pair):(∑b:Pair,phase a b)=if a=zpair then 4 else 0:=by
  rcases a with ⟨a,b⟩;cases a <;>cases b <;>decide
theorem twisted_pair(a:Pair):(∑b:Pair,phase a b*qpair b)=2*qpair a:=by
  rcases a with ⟨a,b⟩;cases a <;>cases b <;>decide
theorem orthogonal_pair(a c:Pair):(∑b:Pair,phase a b*phase b c)=if a=c then 4 else 0:=by
  rcases a with ⟨a,b⟩;rcases c with ⟨c,d⟩
  cases a <;>cases b <;>cases c <;>cases d <;>decide
theorem factor(g:ℕ)(f:Fin g→Pair→ℤ):(∑v:Flux g,∏i,f i (v i))=∏i,∑b:Pair,f i b:=by
  classical
  simpa using (sum_prod_piFinset (ι:=Fin g) (univ:Finset Pair) f)
theorem plain {g:ℕ}(v:Flux g):(∑u:Flux g,chi v u)=if v=zeroFlux g then 4^g else 0:=by
  unfold chi;rw [factor];simp_rw [plain_pair]
  by_cases E:v=zeroFlux g
  · subst v;simp [zeroFlux]
  · rw [if_neg E]
    have H:∃i,v i≠zpair:=by
      by_contra! H;apply E;funext i;exact H i
    rcases H with ⟨i,H⟩
    apply prod_eq_zero (mem_univ i)
    simp [H]
theorem twisted {g:ℕ}(v:Flux g):(∑u:Flux g,chi v u*q u)=2^g*q v:=by
  unfold chi q
  simp_rw [←prod_mul_distrib]
  rw [factor g (fun i b ↦phase (v i) b*qpair b)]
  simp_rw [twisted_pair]
  rw [prod_mul_distrib];simp
theorem orthogonal {g:ℕ}(v u:Flux g):(∑t:Flux g,chi v t*chi t u)=if v=u then 4^g else 0:=by
  unfold chi
  simp_rw [←prod_mul_distrib]
  rw [factor g (fun i b ↦phase (v i) b*phase b (u i))];simp_rw [orthogonal_pair]
  by_cases E:v=u
  · subst u;simp
  · rw [if_neg E]
    have H:∃i,v i≠u i:=by by_contra! H;exact E (funext H)
    rcases H with ⟨i,H⟩
    apply prod_eq_zero (mem_univ i)
    simp [H]
theorem zero_left {g:ℕ}(v:Flux g):chi (zeroFlux g) v=1:=by
  unfold chi;apply prod_eq_one;intro i I
  change phase zpair (v i)=1
  rcases v i with ⟨a,b⟩;cases a <;>cases b <;>decide
theorem quadratic_sum(g:ℕ):(∑v:Flux g,q v)=2^g:=by simpa [zero_left,q_zero] using twisted (zeroFlux g)
theorem all_count(g:ℕ):Fintype.card (Flux g)=4^g:=by simp [Fintype.card_pi]
theorem q_cases {g:ℕ}(v:Flux g):q v=1∨q v = -1:=by
  have E:=q_square v
  have Z:(q v-1)*(q v+1)=0:=by nlinarith only [E]
  rcases mul_eq_zero.mp Z with H|H
  · left;omega
  · right;omega
def evenCount(g:ℕ):ℕ:=((univ:Finset (Flux g)).filter (fun v ↦q v=1)).card
def oddCount(g:ℕ):ℕ:=((univ:Finset (Flux g)).filter (fun v ↦q v = -1)).card
theorem count_total(g:ℕ):evenCount g+oddCount g=4^g:=by
  unfold evenCount oddCount
  rw [←all_count]
  have E:(univ:Finset (Flux g)).filter (fun v ↦q v = -1)=(univ:Finset (Flux g)).filter (fun v ↦¬q v=1):=by
    ext v;simp only [mem_filter,mem_univ,true_and]
    rcases q_cases v with H|H <;>simp [H]
  rw [E,card_filter_add_card_filter_not]
  simp
theorem count_sign(g:ℕ):(evenCount g:ℤ)-oddCount g=2^g:=by
  have H:=quadratic_sum g
  have E(v:Flux g):q v=(if q v=1 then 1 else 0)-(if q v = -1 then 1 else 0):=by
    rcases q_cases v with H|H <;>simp [H]
  have U:(∑v:Flux g,q v)=(∑v:Flux g,((if q v=1 then (1:ℤ) else 0)-(if q v= -1 then 1 else 0))):=sum_congr rfl (fun v _ ↦E v)
  rw [sum_sub_distrib] at U
  have A:(∑v:Flux g,if q v=1 then (1:ℤ) else 0)=(evenCount g:ℤ):=by unfold evenCount;rw [←sum_filter];simp
  have B:(∑v:Flux g,if q v= -1 then (1:ℤ) else 0)=(oddCount g:ℤ):=by unfold oddCount;rw [←sum_filter];simp
  rw [A,B,H] at U
  exact U.symm
theorem count_k3:evenCount 11=2098176 ∧ oddCount 11=2096128:=by
  have A:=count_total 11
  have B:=count_sign 11
  norm_num at A B
  omega
#print axioms count_k3
#print axioms plain
#print axioms twisted
#print axioms orthogonal
end AdS5CFT4.Localization.VafaWittenFlux
