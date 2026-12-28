import AdS5CFT4.Localization.DefectFiniteLoop
import AdS5CFT4.Localization.LaguerreWilson
/-! The exact addition identity needed for the arbitrary finite-rank
positive Wilson area-source measure. Prove the shifted finite
Vandermonde convolution independently and assemble the polynomial
sum; no guessed positive Gram or only numerical low-rank check. -/
noncomputable section
open Real Finset Polynomial
open scoped BigOperators
namespace AdS5CFT4.Localization.DefectLaguerreAddition
open AdS5CFT4.Localization

theorem hockey(n i:ℕ):(∑ m∈range (n+1),m.choose i)=(n+1).choose (i+1):=by
  induction n with
  | zero =>
    cases i with
    | zero => simp
    | succ i => simp [Nat.choose_eq_zero_of_lt (show (1:ℕ) < i+1+1 by omega)]
  | succ n ih =>
    rw [sum_range_succ,ih]
    simpa only [add_comm] using (Nat.choose_succ_succ' (n+1) i).symm

theorem shiftedVandermonde(n i j:ℕ):
    (∑ m∈range (n+1),m.choose i*(n-m).choose j)=(n+1).choose (i+j+1):=by
  induction n generalizing i j with
  | zero =>
    cases i <;> cases j <;> simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    cases j with
    | zero => simpa using hockey (n+1) i
    | succ j =>
      rw [sum_range_succ]
      simp only [Nat.sub_self,Nat.choose_zero_succ,mul_zero,add_zero]
      have E(m:ℕ)(M:m∈range (n+1)):(n+1-m).choose (j+1)=(n-m).choose j+(n-m).choose (j+1):=by
        have M':=mem_range_succ_iff.mp M
        rw [show n+1-m=(n-m)+1 by omega,Nat.choose_succ_succ]
      rw [show (∑m∈range (n+1),m.choose i*(n+1-m).choose (j+1))=
        ∑m∈range (n+1),m.choose i*((n-m).choose j+(n-m).choose (j+1)) by
          apply sum_congr rfl;intro m M;rw [E m M]]
      simp_rw [mul_add]
      rw [sum_add_distrib,ih,ih,show i+(j+1)+1=(i+j+1)+1 by omega]
      exact (Nat.choose_succ_succ' (n+1) (i+j+1)).symm

def L(n:ℕ)(z:ℝ):ℝ:=(laguerre n).eval (-z)
theorem L_pad{m N:ℕ}(M:m<N)(z:ℝ):L m z=∑i∈range N,(m.choose i:ℝ)*z^i/i.factorial:=by
  rw [L,laguerre_negative]
  apply sum_subset (range_mono (by omega))
  intro i I H
  have E:m < i:=by simp only [mem_range] at I H;omega
  rw [Nat.choose_eq_zero_of_lt E];simp

def pairTerm(N i j:ℕ)(u v:ℝ):ℝ:=(N.choose (i+j+1):ℝ)*(u^i/i.factorial)*(v^j/j.factorial)
theorem product_sum(n:ℕ)(u v:ℝ):
    (∑m∈range (n+1),L m u*L (n-m) v)=∑i∈range (n+1),∑j∈range (n+1),pairTerm (n+1) i j u v:=by
  have E(m:ℕ)(M:m∈range (n+1)):L m u*L (n-m) v=
      ∑i∈range (n+1),∑j∈range (n+1),((m.choose i:ℝ)*((n-m).choose j:ℝ))*(u^i/i.factorial)*(v^j/j.factorial):=by
    rw [L_pad (N:=n+1) (mem_range.mp M),L_pad (N:=n+1) (by omega),sum_mul]
    simp_rw [mul_sum]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _;ring
  rw [show (∑m∈range (n+1),L m u*L (n-m) v)=∑m∈range (n+1),∑i∈range (n+1),∑j∈range (n+1),
      ((m.choose i:ℝ)*((n-m).choose j:ℝ))*(u^i/i.factorial)*(v^j/j.factorial) by
        apply sum_congr rfl;exact E]
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  rw [←sum_mul,←sum_mul]
  unfold pairTerm
  have H:(∑m∈range (n+1),((m.choose i:ℝ)*((n-m).choose j:ℝ)))=((n+1).choose (i+j+1):ℝ):=by
    exact_mod_cast shiftedVandermonde n i j
  rw [H]

theorem binomial_row(N r:ℕ)(u v:ℝ):
    (N.choose (r+1):ℝ)*(u+v)^r/r.factorial=
      ∑i∈range (r+1),pairTerm N i (r-i) u v:=by
  rw [add_pow,Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl;intro i I
  have M:i≤r:=mem_range_succ_iff.mp I
  have H:((r.choose i:ℝ)*(i.factorial:ℝ)*((r-i).factorial:ℝ))=(r.factorial:ℝ):=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial M
  unfold pairTerm
  rw [show i+(r-i)+1=r+1 by omega]
  field_simp [show (r.factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero r,
    show (i.factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero i,
    show ((r-i).factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero (r-i)]
  linear_combination ((N.choose (r+1):ℝ)*u^i*v^(r-i))*H

theorem triangular_sum(N:ℕ)(u v:ℝ):
    (∑r∈range N,∑i∈range (r+1),pairTerm N i (r-i) u v)=
      ∑i∈range N,∑j∈range N,pairTerm N i j u v:=by
  rw [sum_sigma',←sum_product (range N) (range N) (fun p:ℕ×ℕ↦pairTerm N p.1 p.2 u v)]
  let S:Finset (ℕ×ℕ):=(range N ×ˢ range N).filter (fun p↦p.1+p.2<N)
  have H:(∑p∈S,pairTerm N p.1 p.2 u v)=∑p∈range N ×ˢ range N,pairTerm N p.1 p.2 u v:=by
    apply sum_subset (filter_subset _ _)
    intro p P Q
    have E:N≤p.1+p.2:=by simpa [S,P] using Q
    unfold pairTerm
    rw [Nat.choose_eq_zero_of_lt (by omega : N<p.1+p.2+1)]
    simp
  rw [←H]
  apply sum_bij (fun p _↦(p.2,p.1-p.2))
  · intro p P
    simp only [mem_sigma,mem_range] at P
    simp [S,mem_product]
    omega
  · intro p P q Q E
    simp only [mem_sigma,mem_range] at P Q
    have H1:=congrArg Prod.fst E
    have H2:=congrArg Prod.snd E
    apply Sigma.ext <;> simp_all <;> omega
  · intro p P
    have A:p.1<N∧p.2<N∧p.1+p.2<N:=by simpa [S,mem_product,mem_range,and_assoc] using P
    refine ⟨⟨p.1+p.2,p.1⟩,?_,?_⟩
    · simp [mem_sigma,mem_range];omega
    · simp
  · intro p P;rfl

theorem addition(n:ℕ)(u v:ℝ):
    associatedAtNeg (n+1) (u+v)=∑m∈range (n+1),L m u*L (n-m) v:=by
  unfold associatedAtNeg
  simp_rw [binomial_row]
  rw [triangular_sum,product_sum]
#print axioms shiftedVandermonde
#print axioms addition
end AdS5CFT4.Localization.DefectLaguerreAddition
