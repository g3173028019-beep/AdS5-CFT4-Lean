import AdS5CFT4.SUSY.MixedWardFactor

/-! The physical sigma, tau polynomials are the elementary
symmetric combinations of the two true R roots. A degree-L
triangular tensor polynomial has actual bidegree at most L;
the residual Ward quotient is symmetric with two degrees
at most L-2. This includes 22pp for all p≥2, where it is a
single polarization-independent coefficient. -/
noncomputable section
open Polynomial BigOperators
open scoped Polynomial.Bivariate
namespace AdS5CFT4.SUSY.MixedWard
variable {K:Type*}[Field K]
def sigPoly:K[X][Y]:=C X*X
def tauPoly:K[X][Y]:=(1-C X)*(1-X)
lemma sig_eval(a b:K):(sigPoly:K[X][Y]).evalEval a b=a*b:=by
 simp [sigPoly,evalEval]
 ring
lemma tau_eval(a b:K):(tauPoly:K[X][Y]).evalEval a b=(1-a)*(1-b):=by
 simp [tauPoly,evalEval]
lemma sig_sym:Bivariate.swap (sigPoly:K[X][Y])=sigPoly:=by
 unfold sigPoly
 rw [map_mul,Bivariate.swap_X,Bivariate.swap_Y]
 exact mul_comm _ _
lemma tau_sym:Bivariate.swap (tauPoly:K[X][Y])=tauPoly:=by
 simp [tauPoly,Bivariate.swap_X,Bivariate.swap_Y,mul_comm]
lemma sig_degree:(sigPoly:K[X][Y]).natDegree≤1:=by
 unfold sigPoly
 exact (natDegree_mul_le).trans (by simp)
lemma tau_degree:(tauPoly:K[X][Y]).natDegree≤1:=by
 unfold tauPoly
 have A:(1-C (X:K[X]):K[X][Y]).natDegree≤0:=(natDegree_sub_le _ _).trans (by simp)
 have B:(1-(X:K[X][Y])).natDegree≤1:=(natDegree_sub_le _ _).trans (by simp)
 exact natDegree_mul_le.trans (by simpa using add_le_add A B)

def triangular(N:ℕ)(f:Fin (N+1)→Fin (N+1)→K):K[X][Y]:=
 ∑i:Fin (N+1),∑j:Fin (N+1),if i.val+j.val≤N then
   CC (f i j)*sigPoly^i.val*tauPoly^j.val else 0
lemma triangular_sym(N:ℕ)(f:Fin (N+1)→Fin (N+1)→K):
 Bivariate.swap (triangular N f)=triangular N f:=by
 unfold triangular
 simp only [map_sum]
 apply Finset.sum_congr rfl;intro i hi
 apply Finset.sum_congr rfl;intro j hj
 by_cases H:i.val+j.val≤N <;>simp [H,map_mul,map_pow,Bivariate.swap_C_C,sig_sym,tau_sym]
theorem triangular_degree(N:ℕ)(f:Fin (N+1)→Fin (N+1)→K):bidegLE (triangular N f) N:=by
 unfold bidegLE
 rw [triangular_sym]
 suffices h:(triangular N f).natDegree≤N from ⟨h,h⟩
 unfold triangular
 apply natDegree_sum_le_of_forall_le
 intro i hi
 apply natDegree_sum_le_of_forall_le
 intro j hj
 by_cases H:i.val+j.val≤N
 · rw [if_pos H]
   have A:((sigPoly:K[X][Y])^i.val).natDegree≤ i.val:=by
    simpa using natDegree_pow_le_of_le i.val (sig_degree (K:=K))
   have B:((tauPoly:K[X][Y])^j.val).natDegree≤ j.val:=by
    simpa using natDegree_pow_le_of_le j.val (tau_degree (K:=K))
   have C:((CC (f i j):K[X][Y])*sigPoly^i.val).natDegree≤ i.val:=by
    exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact A)
   exact natDegree_mul_le.trans ((add_le_add C B).trans H)
 · simp [H]


theorem root_product_eval(a b x y:K):
 (wardProduct a b).evalEval x y=(x-a)*(x-b)*(y-a)*(y-b):=by
 simp [wardProduct,outer,inner,root2,evalEval]
 ring

theorem normalized_pref {z w:K}(hz:z≠0)(hw:w≠0)(a b:K):
 (1-z*a)*(1-w*a)*(1-z*b)*(1-w*b)=
 (z*w)^2*(wardProduct z⁻¹ w⁻¹).evalEval a b:=by
 rw [root_product_eval]
 field_simp [hz,hw]
 ring

/-- Any supplied paired-weight triangular polynomial difference of
two Ward solutions with matching twisted data has precisely the
universal factor. No assumption of a polynomial quotient in
tau and sigma is needed for this necessary result. -/
theorem triangular_ward [Infinite K](N:ℕ)(hn:2≤N)
 (f:Fin (N+1)→Fin (N+1)→K){z w:K}(hz:z≠0)(hw:w≠0)(zne:z≠w)
 (H:∀x:K,(triangular N f).evalEval x z⁻¹=0∧(triangular N f).evalEval x w⁻¹=0∧
  (triangular N f).evalEval z⁻¹ x=0∧(triangular N f).evalEval w⁻¹ x=0):
 ∃! Q:K[X][Y],triangular N f=wardProduct z⁻¹ w⁻¹*Q ∧
  bidegLE Q (N-2)∧Bivariate.swap Q=Q:=by
 obtain ⟨Q,E,HQ⟩:=four_factor (fun h=>zne (inv_injective h)) (pointwise_four _ _ _ H)
 refine ⟨Q,⟨E,quotient_bideg hn E (triangular_degree N f),quotient_symmetric E (triangular_sym N f)⟩,?_⟩
 intro Q' H';exact HQ Q' H'.1

/-- The single dynamical coefficient in every 22pp fiber, assuming
the actual difference satisfies the four supplied twist identities. -/
theorem mixed22pp_ward [Infinite K](f:Fin 3→Fin 3→K){z w:K}(hz:z≠0)(hw:w≠0)(zne:z≠w)
 (H:∀x:K,(triangular 2 f).evalEval x z⁻¹=0∧(triangular 2 f).evalEval x w⁻¹=0∧
  (triangular 2 f).evalEval z⁻¹ x=0∧(triangular 2 f).evalEval w⁻¹ x=0):
 ∃! F:K,∀a b:K,(triangular 2 f).evalEval a b=
  (1-z*a)*(1-w*a)*(1-z*b)*(1-w*b)*F:=by
 obtain ⟨Q,E,HQ⟩:=triangular_ward 2 (by decide) f hz hw zne H
 obtain ⟨c,R⟩:=quotient_degree_two E.1 (triangular_degree 2 f)
 refine ⟨c/(z*w)^2,?_,?_⟩
 · intro a b
   rw [E.1,R,evalEval_mul,evalEval_CC,normalized_pref hz hw]
   field_simp [hz,hw] <;>ring
 · intro F hF
   have A:=hF 0 0
   have B:∀a b:K,(triangular 2 f).evalEval a b=
      (1-z*a)*(1-w*a)*(1-z*b)*(1-w*b)*(c/(z*w)^2):=by
    intro a b
    rw [E.1,R,evalEval_mul,evalEval_CC,normalized_pref hz hw]
    field_simp [hz,hw] <;>ring
   simpa using (A.symm.trans (B 0 0))

#print axioms triangular_degree
#print axioms triangular_ward
#print axioms mixed22pp_ward
end AdS5CFT4.SUSY.MixedWard
