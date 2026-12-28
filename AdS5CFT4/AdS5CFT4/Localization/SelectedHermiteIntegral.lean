import AdS5CFT4.Localization.LaguerreWilson
/-! # Actual Gaussian Slater integral for an arbitrary injective orbital set
The ordinary U(N) model uses consecutive indices. The B/C/D
orientifold model occupies every even or odd index instead. Generalize
the existing finite Fubini/orthogonality proof to an arbitrary
injective map of occupied orbitals, with the genuine original Slater
determinant and normalized one-point exponential integral. In
particular this does not postulate a density matrix or independence
of eigenvalues. The one-source diagonal argument remains valid for
ANY injective map, not just 0..N−1.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Polynomial Finset Matrix
open scoped BigOperators Matrix
namespace AdS5CFT4.Localization.SelectedHermiteIntegral

def slater{N:ℕ}(ν:Fin N→ℕ)(x:cartan N):Matrix (Fin N) (Fin N) ℝ:=
  fun i j↦(hermiteR (ν j)).eval (x i)
def weight{N:ℕ}(ν:Fin N→ℕ)(x:cartan N):ℝ:=(slater ν x).det^2
def sourceW{N:ℕ}(ν:Fin N→ℕ)(h x:cartan N):ℝ:=
  weight ν x*∏i,Real.exp (h i*x i)
def sourceI{N:ℕ}(ν:Fin N→ℕ)(h:cartan N):ℝ:=
  ∫x,sourceW ν h x ∂gaussianCartan N
def part{N:ℕ}(ν:Fin N→ℕ):ℝ:=sourceI ν 0
def norms{N:ℕ}(ν:Fin N→ℕ):ℝ:=∏i:Fin N,((ν i).factorial:ℝ)
theorem norms_positive{N:ℕ}(ν:Fin N→ℕ):0<norms ν:=by
  apply prod_pos;intro i _;exact_mod_cast Nat.factorial_pos (ν i)
private theorem det_expand{N:ℕ}(ν:Fin N→ℕ)(x:cartan N):
    (slater ν x).det=∑p:Equiv.Perm (Fin N),eps p*∏i,(hermiteR (ν (p i))).eval (x i):=by
  rw [←Matrix.det_transpose,Matrix.det_apply']
  rfl
private def term{N:ℕ}(ν:Fin N→ℕ)(p q:Equiv.Perm (Fin N))(h x:cartan N):ℝ:=
  eps p*eps q*∏i,((hermiteR (ν (p i))).eval (x i)*(hermiteR (ν (q i))).eval (x i)*Real.exp (h i*x i))
private theorem term_int{N:ℕ}(ν:Fin N→ℕ)(p q:Equiv.Perm (Fin N))(h:cartan N):
    Integrable (term ν p q h) (gaussianCartan N):=by
  unfold term
  apply Integrable.const_mul
  apply Integrable.fintype_prod (f:=fun i:Fin N↦fun z:ℝ↦
    (hermiteR (ν (p i))).eval z*(hermiteR (ν (q i))).eval z*Real.exp (h i*z))
  intro i
  simpa only [eval_mul] using integrable_gaussianPoly (hermiteR (ν (p i))*hermiteR (ν (q i))) (h i)
private theorem expand{N:ℕ}(ν:Fin N→ℕ)(h x:cartan N):
    sourceW ν h x=∑p:Equiv.Perm (Fin N),∑q:Equiv.Perm (Fin N),term ν p q h x:=by
  unfold sourceW weight term
  rw [pow_two,det_expand]
  simp_rw [sum_mul,mul_sum]
  apply sum_congr rfl;intro p _
  rw [sum_mul]
  apply sum_congr rfl;intro q _
  simp [prod_mul_distrib]
  ring
theorem source_integrable{N:ℕ}(ν:Fin N→ℕ)(h:cartan N):
    Integrable (sourceW ν h) (gaussianCartan N):=by
  rw [show sourceW ν h=(fun x↦∑p:Equiv.Perm (Fin N),∑q:Equiv.Perm (Fin N),term ν p q h x) by funext x;exact expand ν h x]
  exact integrable_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦term_int ν p q h))
theorem true_source_formula{N:ℕ}(ν:Fin N→ℕ)(h:cartan N):
    sourceI ν h=∑p:Equiv.Perm (Fin N),∑q:Equiv.Perm (Fin N),eps p*eps q*
      ∏i,hermiteGram (ν (p i)) (ν (q i)) (h i):=by
  unfold sourceI
  simp_rw [expand]
  rw [integral_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦term_int ν p q h))]
  apply sum_congr rfl;intro p _
  rw [integral_finsetSum _ (fun q _↦term_int ν p q h)]
  apply sum_congr rfl;intro q _
  unfold term
  rw [integral_const_mul]
  congr 1
  simpa only [hermiteGram,gaussianPoly,eval_mul] using
    (integral_fin_nat_prod_eq_prod (μ:=fun _:Fin N↦stdGaussian) (fun i:Fin N↦fun x:ℝ↦
     (hermiteR (ν (p i))).eval x*(hermiteR (ν (q i))).eval x*Real.exp (h i*x)))

private theorem eps_sq{N:ℕ}(p:Equiv.Perm (Fin N)):eps p*eps p=1:=by
  exact_mod_cast Int.isUnit_mul_self p.sign.isUnit
private theorem norm_perm{N:ℕ}(ν:Fin N→ℕ)(p:Equiv.Perm (Fin N)):
    (∏i,((ν (p i)).factorial:ℝ))=norms ν:=
  Equiv.prod_comp p (fun i↦((ν i).factorial:ℝ))
private theorem disagree{N:ℕ}(p q:Equiv.Perm (Fin N))(H:p≠q):
    ∃i,p i≠q i:=by by_contra! E;exact H (Equiv.ext E)
private theorem disagree_away{N:ℕ}(p q:Equiv.Perm (Fin N))(H:p≠q)(j:Fin N):
    ∃i,i≠j ∧p i≠q i:=by
  by_contra! E
  apply H
  apply Equiv.ext;intro i
  by_cases I:i=j
  · subst i
    by_contra X
    let k:=p.symm (q j)
    have K:k≠j:=by
      intro H
      have F:p k=q j:=p.apply_symm_apply _
      rw [H] at F
      exact X F
    have F:q k=q j:=by rw [←E k K];exact p.apply_symm_apply _
    exact K (q.injective F)
  · exact E i I
theorem part_exact{N:ℕ}(ν:Fin N→ℕ)(V:Function.Injective ν):
    part ν=(N.factorial:ℝ)*norms ν:=by
  rw [part,true_source_formula]
  have R(p:Equiv.Perm (Fin N)):(∑q:Equiv.Perm (Fin N),eps p*eps q*
    ∏i,hermiteGram (ν (p i)) (ν (q i)) ((0:cartan N) i))=norms ν:=by
    rw [sum_eq_single p]
    · simp [hermiteGram_zero_source,eps_sq,norm_perm]
    · intro q _ Q
      obtain ⟨i,I⟩:=disagree p q Q.symm
      have Z:(∏i,hermiteGram (ν (p i)) (ν (q i)) ((0:cartan N) i))=0:=by
        apply prod_eq_zero (mem_univ i)
        have A:ν (p i)≠ν (q i):=fun H↦I (V H)
        simp [hermiteGram_zero_source,A]
      rw [Z,mul_zero]
    · simp
  have Q(p:Equiv.Perm (Fin N)):(∑q:Equiv.Perm (Fin N),eps p*eps q*∏i,hermiteGram (ν (p i)) (ν (q i)) 0)=norms ν:=by simpa only [Pi.zero_apply] using R p
  simp only [Pi.zero_apply,Q,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
theorem part_positive{N:ℕ}(ν:Fin N→ℕ)(V:Function.Injective ν):0<part ν:=by
  rw [part_exact ν V]
  exact mul_pos (by exact_mod_cast Nat.factorial_pos N) (norms_positive ν)

private theorem diag_source{N:ℕ}(ν:Fin N→ℕ)(p:Equiv.Perm (Fin N))(j:Fin N)(t:ℝ):
    (∏i,hermiteGram (ν (p i)) (ν (p i)) (singleSource j t i))=
      orbital (ν (p j)) t*norms ν:=by
  rw [←norm_perm ν p]
  rw [←mul_prod_erase univ (fun i↦hermiteGram (ν (p i)) (ν (p i)) (singleSource j t i)) (mem_univ j),
    ←mul_prod_erase univ (fun i↦((ν (p i)).factorial:ℝ)) (mem_univ j)]
  have H:(∏i∈univ.erase j,hermiteGram (ν (p i)) (ν (p i)) (singleSource j t i))=
      ∏i∈univ.erase j,((ν (p i)).factorial:ℝ):=by
    apply prod_congr rfl;intro i I
    simp [singleSource,ne_of_mem_erase I,hermiteGram_zero_source]
  rw [H,←mul_assoc,orbital,div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero (ν (p j)))]
  simp [singleSource]

theorem source_single{N:ℕ}(ν:Fin N→ℕ)(V:Function.Injective ν)(j:Fin N)(t:ℝ):
    sourceI ν (singleSource j t)=∑p:Equiv.Perm (Fin N),orbital (ν (p j)) t*norms ν:=by
  rw [true_source_formula]
  apply sum_congr rfl;intro p _
  rw [sum_eq_single p]
  · rw [eps_sq,one_mul,diag_source]
  · intro q _ Q
    obtain ⟨i,I,J⟩:=disagree_away p q Q.symm j
    have Z:(∏i,hermiteGram (ν (p i)) (ν (q i)) (singleSource j t i))=0:=by
      apply prod_eq_zero (mem_univ i)
      have A:ν (p i)≠ν (q i):=fun H↦J (V H)
      simp [singleSource,I,hermiteGram_zero_source,A]
    rw [Z,mul_zero]
  · simp

def expMean{N:ℕ}(ν:Fin N→ℕ)(t:ℝ):ℝ:=
  (∑j:Fin N,sourceI ν (singleSource j t))/(N*part ν)
theorem expMean_trace{N:ℕ}(ν:Fin N→ℕ)(V:Function.Injective ν)(N0:0<N)(t:ℝ):
    expMean ν t=(∑i:Fin N,orbital (ν i) t)/N:=by
  unfold expMean
  simp_rw [source_single ν V]
  rw [sum_comm,part_exact ν V]
  have R(p:Equiv.Perm (Fin N)):(∑j,orbital (ν (p j)) t*norms ν)=
    (∑i:Fin N,orbital (ν i) t)*norms ν:=by
    rw [←sum_mul,Equiv.sum_comp p (fun i↦orbital (ν i) t)]
  simp_rw [R]
  simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  have NZ:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  field_simp [NZ,(norms_positive ν).ne',Nat.factorial_ne_zero]
  <;>ring

theorem actual_source_exp{N:ℕ}(ν:Fin N→ℕ)(j:Fin N)(t:ℝ)(x:cartan N):
    sourceW ν (singleSource j t) x=weight ν x*Real.exp (t*x j):=by
  unfold sourceW singleSource
  congr 1
  rw [prod_eq_single j]
  · simp
  · intro i _ I;simp [I]
  · simp
def coshMean{N:ℕ}(ν:Fin N→ℕ)(t:ℝ):ℝ:=
  (∑j:Fin N,∫x,weight ν x*Real.cosh (t*x j) ∂gaussianCartan N)/(N*part ν)
theorem measured_cosh_eq_exp{N:ℕ}(ν:Fin N→ℕ)(V:Function.Injective ν)(N0:0<N)(t:ℝ):
    coshMean ν t=expMean ν t:=by
  have even:expMean ν (-t)=expMean ν t:=by
    rw [expMean_trace ν V N0,expMean_trace ν V N0]
    simp_rw [orbital_laguerre,neg_sq]
  have E(j:Fin N):
    (∫x,weight ν x*Real.cosh (t*x j) ∂gaussianCartan N)=
      (sourceI ν (singleSource j t)+sourceI ν (singleSource j (-t)))/2:=by
    simp_rw [Real.cosh_eq,←neg_mul]
    have L:=source_integrable ν (singleSource j t)
    have M:=source_integrable ν (singleSource j (-t))
    rw [show sourceW ν (singleSource j t)=(fun x↦weight ν x*Real.exp (t*x j)) by funext x;exact actual_source_exp ν j t x] at L
    rw [show sourceW ν (singleSource j (-t))=(fun x↦weight ν x*Real.exp ((-t)*x j)) by funext x;exact actual_source_exp ν j (-t) x] at M
    simp_rw [←mul_div_assoc, mul_add]
    rw [integral_div,integral_add L M]
    unfold sourceI
    simp_rw [actual_source_exp]
  unfold coshMean
  simp_rw [E,←sum_div,sum_add_distrib]
  calc _ = (expMean ν t+expMean ν (-t))/2 := by unfold expMean;ring
       _ = _ := by rw [even];ring
#print axioms true_source_formula
#print axioms part_exact
#print axioms expMean_trace
#print axioms measured_cosh_eq_exp
end AdS5CFT4.Localization.SelectedHermiteIntegral
