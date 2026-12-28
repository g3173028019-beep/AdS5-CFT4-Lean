import AdS5CFT4.Localization.SelectedHermiteJoint
/-! True normalized joint density in a selected finite Slater sea.
The direct-exchange law for all admitted joint functions is reduced
to the actual projected Hermite kernel. The kernel's positivity
holds independently for every selected occupation list. -/
open MeasureTheory ProbabilityTheory Finset Real
noncomputable section
namespace AdS5CFT4.Localization.SelectedJoint
open SelectedHermiteIntegral
def term{N:ℕ}(ν:Fin N→ℕ)(i:Fin N)(x y:ℝ):ℝ:=
  (hermiteR (ν i)).eval x*(hermiteR (ν i)).eval y/(ν i).factorial
def kernel{N:ℕ}(ν:Fin N→ℕ)(x y:ℝ):ℝ:=∑i,term ν i x y
def pair{N:ℕ}(ν:Fin N→ℕ)(x y:ℝ):ℝ:=kernel ν x x*kernel ν y y-(kernel ν x y)^2
lemma term_diag{N:ℕ}(ν:Fin N→ℕ)(i:Fin N)(x:ℝ):term ν i x x=orb ν i i x:=rfl
lemma term_symm{N:ℕ}(ν:Fin N→ℕ)(i:Fin N)(x y:ℝ):term ν i x y=term ν i y x:=by unfold term;ring
lemma kernel_symm{N:ℕ}(ν:Fin N→ℕ)(x y:ℝ):kernel ν x y=kernel ν y x:=by
  unfold kernel
  exact sum_congr rfl (fun i _↦term_symm ν i x y)
lemma pair_symm{N:ℕ}(ν:Fin N→ℕ)(x y:ℝ):pair ν x y=pair ν y x:=by
  unfold pair
  rw [kernel_symm ν y x]
  ring
lemma pair_nonneg{N:ℕ}(ν:Fin N→ℕ)(x y:ℝ):0≤pair ν x y:=by
  have E(x y:ℝ):kernel ν x y=∑i:Fin N,JointHermite.orbital (ν i) x*JointHermite.orbital (ν i) y:=by
    unfold kernel
    apply sum_congr rfl
    intro i _
    unfold term JointHermite.orbital WilsonMultiplicative.hfun
    rw [div_mul_div_comm,←sq,sq_sqrt (by positivity)]
  unfold pair
  rw [E,E,E]
  apply sub_nonneg.mpr
  simpa [pow_two] using sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin N))
    (fun i↦JointHermite.orbital (ν i) x) (fun i↦JointHermite.orbital (ν i) y)
lemma direct_self{N:ℕ}(ν:Fin N→ℕ)(f:ℝ×ℝ→ℝ)(a:Fin N):directExchange ν f a a=0:=by
  unfold directExchange
  ring
lemma reindex_marked(n:ℕ)(ν:Fin (n+2)→ℕ)(f:ℝ×ℝ→ℝ)(p:Equiv.Perm (Fin (n+2))):
    (∑j:Fin (n+2),∑l:Fin (n+1),directExchange ν f (p j) (p (j.succAbove l)))=
      ∑a:Fin (n+2),∑b:Fin (n+2),directExchange ν f a b:=by
  have E(j:Fin (n+2)):(∑l:Fin (n+1),directExchange ν f (p j) (p (j.succAbove l)))=
      ∑k:Fin (n+2),directExchange ν f (p j) (p k):=by
    rw [Fin.sum_univ_succAbove _ j,direct_self,zero_add]
  have R(a:Fin (n+2)):(∑k:Fin (n+2),directExchange ν f a (p k))=
      ∑b:Fin (n+2),directExchange ν f a b:=Equiv.sum_comp p (directExchange ν f a)
  simp_rw [E,R]
  exact Equiv.sum_comp p (fun a↦∑b:Fin (n+2),directExchange ν f a b)
def observed(n:ℕ)(ν:Fin (n+2)→ℕ)(f:ℝ×ℝ→ℝ):ℝ:=
  (∫x:cartan (n+2),weight ν x*(∑j:Fin (n+2),∑l:Fin (n+1),f (x j,x (j.succAbove l))) ∂gaussianCartan (n+2))/part ν
lemma observed_exchange(n:ℕ)(ν:Fin (n+2)→ℕ)(V:Function.Injective ν)(f:ℝ×ℝ→ℝ)(F:admissible ν f):
    observed n ν f=∑a:Fin (n+2),∑b:Fin (n+2),directExchange ν f a b:=by
  unfold observed
  simp_rw [mul_sum]
  rw [integral_finsetSum _ (fun j _↦integrable_finsetSum _ (fun l _↦marked_int n ν f F j l))]
  simp_rw [integral_finsetSum _ (fun l _↦marked_int n ν f F _ l),sum_div,marked_value n ν V f F]
  simp_rw [←sum_div]
  have E:(∑j:Fin (n+2),∑l:Fin (n+1),∑p:Equiv.Perm (Fin (n+2)),
      directExchange ν f (p j) (p (j.succAbove l)))=
      ∑p:Equiv.Perm (Fin (n+2)),∑j:Fin (n+2),∑l:Fin (n+1),
      directExchange ν f (p j) (p (j.succAbove l)):=by
    have R(j:Fin (n+2)):(∑l:Fin (n+1),∑p:Equiv.Perm (Fin (n+2)),
        directExchange ν f (p j) (p (j.succAbove l)))=
        ∑p:Equiv.Perm (Fin (n+2)),∑l:Fin (n+1),directExchange ν f (p j) (p (j.succAbove l)):=sum_comm
    simp_rw [R];exact sum_comm
  rw [E]
  simp_rw [reindex_marked]
  simp [Fintype.card_perm,nsmul_eq_mul,Nat.factorial_ne_zero]
lemma pair_sum{N:ℕ}(ν:Fin N→ℕ)(f:ℝ×ℝ→ℝ)(x y:ℝ):
    (∑a:Fin N,∑b:Fin N,(f (x,y)*orb ν a a x*orb ν b b y-
        f (x,y)*orb ν a b x*orb ν b a y))=f (x,y)*pair ν x y:=by
  have D:(∑a:Fin N,∑b:Fin N,f (x,y)*orb ν a a x*orb ν b b y)=
      f (x,y)*(kernel ν x x*kernel ν y y):=by
    calc
      _=∑a:Fin N,(f (x,y)*orb ν a a x)*(∑b:Fin N,orb ν b b y):=by
        apply sum_congr rfl;intro a _;rw [mul_sum]
      _=f (x,y)*((∑a:Fin N,orb ν a a x)*(∑b:Fin N,orb ν b b y)):=by rw [←sum_mul,←mul_sum,mul_assoc]
      _=_:=by simp only [kernel,term_diag]
  have E:(∑a:Fin N,∑b:Fin N,f (x,y)*orb ν a b x*orb ν b a y)=
        f (x,y)*(kernel ν x y)^2:=by
    calc
      _=∑a:Fin N,∑b:Fin N,f (x,y)*(term ν a x y*term ν b x y):=by
        apply sum_congr rfl;intro a _
        apply sum_congr rfl;intro b _
        simp only [term,orb_read]
        ring
      _=_:=by rw [kernel,pow_two,sum_mul,mul_sum];simp_rw [mul_sum]
  simp_rw [sum_sub_distrib]
  rw [D,E,pair,mul_sub]
lemma pair_product_integrable{N:ℕ}(ν:Fin N→ℕ)(f:ℝ×ℝ→ℝ)(F:admissible ν f):
    Integrable (fun p:ℝ×ℝ↦f p*pair ν p.1 p.2) (stdGaussian.prod stdGaussian):=by
  have J:Integrable (fun p:ℝ×ℝ↦∑a:Fin N,∑b:Fin N,
    ((fun p:ℝ×ℝ↦f p*orb ν a a p.1*orb ν b b p.2)-
      (fun p:ℝ×ℝ↦f p*orb ν a b p.1*orb ν b a p.2)) p) (stdGaussian.prod stdGaussian):=
    integrable_finsetSum _ (fun a _↦integrable_finsetSum _ (fun b _↦(F a a b b).sub (F a b b a)))
  exact J.congr (Filter.Eventually.of_forall (fun p↦pair_sum ν f p.1 p.2))
theorem observed_kernel(n:ℕ)(ν:Fin (n+2)→ℕ)(V:Function.Injective ν)(f:ℝ×ℝ→ℝ)(F:admissible ν f):
    observed n ν f=∫p:ℝ×ℝ,f p*pair ν p.1 p.2 ∂stdGaussian.prod stdGaussian:=by
  rw [observed_exchange n ν V f F]
  simp only [directExchange,gram]
  simp_rw [←integral_sub (F _ _ _ _) (F _ _ _ _)]
  have R(a:Fin (n+2)):(∑b:Fin (n+2),∫p:ℝ×ℝ,(f p*orb ν a a p.1*orb ν b b p.2-
      f p*orb ν a b p.1*orb ν b a p.2) ∂stdGaussian.prod stdGaussian)=
      ∫p:ℝ×ℝ,∑b:Fin (n+2),(f p*orb ν a a p.1*orb ν b b p.2-
      f p*orb ν a b p.1*orb ν b a p.2) ∂stdGaussian.prod stdGaussian:=
    (integral_finsetSum _ (fun b _↦(F a a b b).sub (F a b b a))).symm
  simp_rw [R]
  have I(a:Fin (n+2)):Integrable (fun p:ℝ×ℝ↦∑b:Fin (n+2),
      (f p*orb ν a a p.1*orb ν b b p.2-f p*orb ν a b p.1*orb ν b a p.2))
      (stdGaussian.prod stdGaussian):=
    integrable_finsetSum _ (fun b _↦(F a a b b).sub (F a b b a))
  rw [←integral_finsetSum _ (fun a _↦I a)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p↦pair_sum ν f p.1 p.2)
#print axioms observed_kernel
#print axioms pair_nonneg
end AdS5CFT4.Localization.SelectedJoint
