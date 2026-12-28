import AdS5CFT4.Protected.PlanarMultiSPOGram

/-! Independent bosonic oscillator realization of the planar protected Gram.
The coordinates here label KK charges, not matrix entries. Each single
mode has amplitude √k times one normalized oscillator creation operator.
Repeated identical quanta give genuine Bargmann factorials. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle.PlanarMonic
open MvPolynomial Finset Filter
open scoped Classical Topology ComplexConjugate

abbrev KKSlots (ks ls:List ℕ):=↥(ks.toFinset∪ls.toFinset)

def occupation(ks ls ws:List ℕ):KKSlots ks ls→₀ℕ:=
 Finsupp.equivFunOnFinite.symm (fun i=>ws.count i.val)

def fockState(ks ls ws:List ℕ):MvPolynomial (KKSlots ks ls) ℂ:=
 monomial (occupation ks ls ws) (Real.sqrt (ws.prod:ℝ):ℂ)

lemma occupancy_eq(ks ls:List ℕ):occupation ks ls ks=occupation ks ls ls↔(ks:Multiset ℕ)=(ls:Multiset ℕ):=by
 constructor
 · intro h;apply Multiset.ext.mpr;intro j
   rw [Multiset.coe_count,Multiset.coe_count]
   by_cases H:j∈ks.toFinset∪ls.toFinset
   · exact congrArg (fun q:KKSlots ks ls→₀ℕ=>q ⟨j,H⟩) h
   · have A:j∉ks:=fun m=>H (mem_union_left _ (List.mem_toFinset.mpr m))
     have B:j∉ls:=fun m=>H (mem_union_right _ (List.mem_toFinset.mpr m))
     simp [List.count_eq_zero_of_not_mem A,List.count_eq_zero_of_not_mem B]
 · intro h;ext i
   change ks.count i.val=ls.count i.val
   simpa only [Multiset.coe_count] using congrArg (Multiset.count i.val) h

lemma measured_multiplicity(ks ls:List ℕ):
 Gaussian.multiplicity (occupation ks ls ks)=∏j∈ks.toFinset,(ks.count j).factorial:=by
 change (∏i:KKSlots ks ls,(ks.count i.val).factorial)=_
 rw [show (∏i:KKSlots ks ls,(ks.count i.val).factorial)=∏j∈ks.toFinset∪ls.toFinset,(ks.count j).factorial from
   prod_finset_coe (fun j:ℕ=>(ks.count j).factorial) (ks.toFinset∪ls.toFinset)]
 symm;apply prod_subset (subset_union_left)
 intro j _ hj
 have H:j∉ks:=by simpa using hj
 simp [List.count_eq_zero_of_not_mem H]

lemma positive_charge_product(ks:List ℕ)(K:∀k∈ks,2≤k):0<ks.prod:=by
 induction ks with
 | nil=>simp
 | cons a ks IH=>
  simp only [List.prod_cons]
  exact Nat.mul_pos (by have:=K a (by simp);omega) (IH (fun k h=>K k (by simp [h])))

lemma oscillator_inner_monomial {ι:Type*}[Fintype ι](d e:ι→₀ℕ)(a b:ℂ)(ha:a≠0):
 Gaussian.inner (monomial d a: MvPolynomial ι ℂ) (monomial e b)=
 if d=e then conj a*b*(Gaussian.multiplicity d:ℂ) else 0:=by
 rw [Gaussian.inner_coeff,MvPolynomial.support_monomial,if_neg ha,Finset.sum_singleton]
 by_cases h:d=e
 · subst e;simp
 · simp [h,Ne.symm h,MvPolynomial.coeff_monomial]

/-- The original independent Gaussian oscillators give exact factorial
metric; both spectator slots and the order in the incoming list are irrelevant. -/
theorem actual_fock_gram(ks ls:List ℕ)(K:∀k∈ks,2≤k):
 Gaussian.inner (fockState ks ls ks) (fockState ks ls ls)=
 if (ks:Multiset ℕ)=(ls:Multiset ℕ) then (fockNorm ks:ℂ) else 0:=by
 have P:0<(ks.prod:ℝ):=by exact_mod_cast positive_charge_product ks K
 have H:(Real.sqrt (ks.prod:ℝ):ℂ)≠0:=by exact_mod_cast Real.sqrt_ne_zero'.mpr P
 rw [fockState,fockState,oscillator_inner_monomial _ _ _ _ H]
 by_cases h:(ks:Multiset ℕ)=(ls:Multiset ℕ)
 · have E:ks.prod=ls.prod:=congrArg Multiset.prod h
   rw [if_pos ((occupancy_eq ks ls).mpr h),if_pos h,←E,measured_multiplicity]
   have R:conj (Real.sqrt (ks.prod:ℝ):ℂ)*(Real.sqrt (ks.prod:ℝ):ℂ)=(ks.prod:ℂ):=by
    rw [Complex.conj_ofReal,←Complex.ofReal_mul,←pow_two,Real.sq_sqrt P.le,Complex.ofReal_natCast]
   rw [R];simp [fockNorm]
 · rw [if_neg (fun q=>h ((occupancy_eq ks ls).mp q)),if_neg h]

theorem actual_planar_Fock_isometry(p:ℕ)(ks ls:List ℕ)(hk:ks.sum=p)(hl:ls.sum=p)
 (K:∀k∈ks,2≤k)(L:∀k∈ls,2≤k):
 Tendsto (fun N:ℕ=>Gaussian.inner (multiWord N ks) (multiWord N ls)/(N:ℂ)^p) atTop
 (𝓝 (Gaussian.inner (fockState ks ls ks) (fockState ks ls ls))) :=by
 rw [actual_fock_gram ks ls K]
 exact actual_fixed_multiSPO_planar p ks ls hk hl K L

#print axioms measured_multiplicity
#print axioms actual_fock_gram
#print axioms actual_planar_Fock_isometry
end AdS5CFT4.Protected.SingleParticle.PlanarMonic
