import AdS5CFT4.Localization.JointHermiteChart
import AdS5CFT4.Localization.WilsonExchange
/-! # Genuine Hermite pair marginal with JOINT tests
For arbitrary positive rank ≥2 and any integrable joint test on
two distinct marks, expand the actual squared Vandermonde in
Hermite Slater rows. The unmarked coordinates integrate exactly
to Kronecker factors. Only the direct and exchange permutation
survive, with the opposite sign of the exchange. No product of
separable source exponentials is used for this joint result.
The short permutation-support proof specializes the previously
checked WilsonExchange argument to arbitrary rest coordinates.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset Matrix Polynomial
open scoped Matrix
namespace AdS5CFT4.Localization.JointHermite
open WilsonMultiplicative WilsonExchange

def orbitalPair{N:ℕ}(a b:Fin N)(x:ℝ):ℝ:=hfun a x*hfun b x/(a.val.factorial:ℝ)
def jointAdmissible(N:ℕ)(f:ℝ×ℝ→ℝ):Prop:=
  ∀a b c d:Fin N,Integrable (fun p:ℝ×ℝ↦f p*orbitalPair a b p.1*orbitalPair c d p.2)
    (stdGaussian.prod stdGaussian)
def jointGram{N:ℕ}(f:ℝ×ℝ→ℝ)(a b c d:Fin N):ℝ:=
  ∫p:ℝ×ℝ,f p*orbitalPair a b p.1*orbitalPair c d p.2 ∂stdGaussian.prod stdGaussian
theorem orbital_integrable{N:ℕ}(a b:Fin N):Integrable (orbitalPair a b) stdGaussian:=by
  have H:=integrable_gaussianPoly (hermiteR a.val*hermiteR b.val) 0
  unfold orbitalPair hfun
  simpa [Polynomial.eval_mul] using H.div_const (a.val.factorial:ℝ)
theorem orbital_integral{N:ℕ}(a b:Fin N):
    (∫x,orbitalPair a b x ∂stdGaussian)=if a=b then 1 else 0:=by
  have J:=occupied_zero N a b
  unfold orbitalPair
  rw [integral_div]
  rw [show (∫x,hfun a x*hfun b x ∂stdGaussian)=hermiteGram a b 0 by
      simp [hfun,hermiteGram,gaussianPoly,Polynomial.eval_mul]]
  rw [←ExteriorWilson.occupied_apply]
  exact J

theorem actual_det{N:ℕ}(x:cartan N):(Matrix.vandermonde x).det=
    ∑p:Equiv.Perm (Fin N),eps p*∏i,hfun (p i) (x i):=by
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x (fun j:Fin N↦hermiteR j.val)
    (fun j↦hermiteR_natDegree j.val) (fun j↦hermiteR_monic j.val),
    ←Matrix.det_transpose,Matrix.det_apply']
  rfl
theorem weight_expand{N:ℕ}(x:cartan N):weylWeight x=normProduct N*
    ∑p:Equiv.Perm (Fin N),∑q:Equiv.Perm (Fin N),eps p*eps q*∏i,orbitalPair (p i) (q i) (x i):=by
  rw [weylWeight,pow_two,actual_det]
  simp_rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  have H:=Equiv.prod_comp p (fun i:Fin N↦(i.val.factorial:ℝ))
  change (∏i,((p i).val.factorial:ℝ))=normProduct N at H
  unfold orbitalPair
  rw [prod_div_distrib,H,prod_mul_distrib]
  field_simp [(normProduct_pos N).ne']
  <;>ring

def sector{N:ℕ}(f:ℝ×ℝ→ℝ)(j k:Fin N)(p q:Equiv.Perm (Fin N))(x:cartan N):ℝ:=
  eps p*eps q*(f (x j,x k)*∏i,orbitalPair (p i) (q i) (x i))
theorem sector_integrable(n:ℕ)(f:ℝ×ℝ→ℝ)(F:jointAdmissible (n+2) f)(j:Fin (n+2))(l:Fin (n+1))
    (p q:Equiv.Perm (Fin (n+2))):
    Integrable (sector f j (j.succAbove l) p q) (gaussianCartan (n+2)):=by
  unfold sector
  exact (joined_integrable n j l f (fun i↦orbitalPair (p i) (q i)) (F _ _ _ _)
    (fun i↦orbital_integrable _ _)).const_mul _
def rowTerm(n:ℕ)(f:ℝ×ℝ→ℝ)(j:Fin (n+2))(l:Fin (n+1))(p q:Equiv.Perm (Fin (n+2))):ℝ:=
  eps p*eps q*jointGram f (p j) (q j) (p (j.succAbove l)) (q (j.succAbove l))*
    ∏i:Fin n,(if p (j.succAbove (l.succAbove i))=q (j.succAbove (l.succAbove i)) then 1 else 0)
theorem sector_integral(n:ℕ)(f:ℝ×ℝ→ℝ)(j:Fin (n+2))(l:Fin (n+1))(p q:Equiv.Perm (Fin (n+2))):
    (∫x,sector f j (j.succAbove l) p q x ∂gaussianCartan (n+2))=rowTerm n f j l p q:=by
  unfold sector rowTerm jointGram
  rw [integral_const_mul,joined_integral]
  simp only [orbital_integral]
  ring
private theorem two_support {N : ℕ} {j k : Fin N} (hjk : j≠k) (p q : Equiv.Perm (Fin N))
    (outside : ∀ i,i≠j → i≠k → q i=p i) : q=p ∨ q=swapPartner p j k := by
  have two (i : Fin N) (hi : i=j ∨ i=k) : q i=p j ∨ q i=p k := by
    let b := p.symm (q i)
    have h : p b=q i := p.apply_symm_apply _
    by_cases h₁ : b=j
    · exact Or.inl (h.symm.trans (congrArg p h₁))
    by_cases h₂ : b=k
    · exact Or.inr (h.symm.trans (congrArg p h₂))
    have hb : b=i := q.injective ((outside b h₁ h₂).trans h)
    rcases hi with rfl|rfl <;> contradiction
  rcases two j (Or.inl rfl) with hj|hj
  · left;apply Equiv.ext;intro i
    rcases eq_or_ne i j with rfl|hnj
    · exact hj
    rcases eq_or_ne i k with hi|hnk
    · subst i;rcases two k (Or.inr rfl) with h|h
      · exact (hjk (q.injective (hj.trans h.symm))).elim
      · exact h
    · exact outside i hnj hnk
  · right;apply Equiv.ext;intro i
    simp only [swapPartner,Equiv.Perm.mul_apply]
    rcases eq_or_ne i j with rfl|hnj
    · simpa using hj
    rcases eq_or_ne i k with hi|hnk
    · subst i;rcases two k (Or.inr rfl) with h|h
      · simpa using h
      · exact (hjk (q.injective (hj.trans h.symm))).elim
    · rw [Equiv.swap_apply_of_ne_of_ne hnj hnk];exact outside i hnj hnk

theorem row_vanish(n:ℕ)(f:ℝ×ℝ→ℝ)(j:Fin (n+2))(l:Fin (n+1))(p q:Equiv.Perm (Fin (n+2)))
    (P:q≠p)(Q:q≠swapPartner p j (j.succAbove l)):
    rowTerm n f j l p q=0:=by
  have A:∃i:Fin (n+2),i≠j∧i≠j.succAbove l∧q i≠p i:=by
    by_contra! H
    exact (two_support (Fin.ne_succAbove _ _) p q H).elim P Q
  obtain ⟨i,J,K,H⟩:=A
  obtain ⟨r,E⟩:=rest_cover (rfl : j.succAbove l=j.succAbove l) J K
  unfold rowTerm
  rw [prod_eq_zero (mem_univ r) (by rw [E,if_neg (Ne.symm H)]),mul_zero]

def directExchange{N:ℕ}(f:ℝ×ℝ→ℝ)(a b:Fin N):ℝ:=
  jointGram f a a b b-jointGram f a b b a
theorem row_sum(n:ℕ)(f:ℝ×ℝ→ℝ)(j:Fin (n+2))(l:Fin (n+1))(p:Equiv.Perm (Fin (n+2))):
    (∑q:Equiv.Perm (Fin (n+2)),rowTerm n f j l p q)=directExchange f (p j) (p (j.succAbove l)):=by
  let k:=j.succAbove l
  have jk:j≠k:=Fin.ne_succAbove j l
  have N:p≠swapPartner p j k:=by
    intro H
    have E:=congrArg (fun q:Equiv.Perm (Fin (n+2))↦q j) H
    exact jk (p.injective (by simpa [swapPartner] using E))
  change (∑q:Equiv.Perm (Fin (n+2)),rowTerm n f j l p q)=directExchange f (p j) (p k)
  rw [←sum_subset (s₁:=({p,swapPartner p j k}:Finset _)) (s₂:=univ) (subset_univ _) (by
      intro q _ Q
      simp only [mem_insert,mem_singleton,not_or] at Q
      exact row_vanish n f j l p q Q.1 Q.2),sum_pair N]
  have S:eps p*eps p=1:=by exact_mod_cast Int.isUnit_mul_self p.sign.isUnit
  have E:eps (swapPartner p j k)= -eps p:=by simp [eps,swapPartner,Equiv.Perm.sign_swap jk]
  have R(i:Fin n):(swapPartner p j k) (j.succAbove (l.succAbove i))=p (j.succAbove (l.succAbove i)):=by
    unfold swapPartner
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne _ _) (by
      intro H
      have eq:l.succAbove i=l:=(Fin.succAbove_right_inj).mp H
      exact Fin.succAbove_ne l i eq)]
  unfold rowTerm directExchange
  change eps p*eps p*jointGram f (p j) (p j) (p k) (p k)*_+
      eps p*eps (swapPartner p j k)*jointGram f (p j) ((swapPartner p j k) j)
        (p k) ((swapPartner p j k) k)*_ = _
  simp only [S,E,mul_neg,one_mul,R,↓reduceIte,prod_const_one]
  simp [swapPartner,jk,sub_eq_add_neg]
#print axioms weight_expand
#print axioms sector_integral
#print axioms row_sum
end AdS5CFT4.Localization.JointHermite
