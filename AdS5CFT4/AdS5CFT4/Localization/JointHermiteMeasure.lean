import AdS5CFT4.Localization.JointHermiteRows
import AdS5CFT4.Localization.MassLinear
/-! # Arbitrary finite-rank true two-eigenvalue joint expectation
The ordered pair sum is evaluated in the original normalized Weyl
measure, with arbitrary joint admissible tests. Summing over physical
marked pairs allows exact permutation reindexing of occupied orbitals
without a fitted combinatorial multiplicity. The one-particle kernel
is the already independently verified Hermite projection kernel.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset Matrix Polynomial
open scoped ENNReal Matrix
namespace AdS5CFT4.Localization.JointHermite
open WilsonMultiplicative HermiteKernel

theorem actual_marked_expand(n:ℕ)(f:ℝ×ℝ→ℝ)(j:Fin (n+2))(l:Fin (n+1))(x:cartan (n+2)):
    weylWeight x*f (x j,x (j.succAbove l))=normProduct (n+2)*
      ∑p:Equiv.Perm (Fin (n+2)),∑q:Equiv.Perm (Fin (n+2)),sector f j (j.succAbove l) p q x:=by
  rw [weight_expand,mul_assoc]
  apply congrArg (fun r:ℝ↦normProduct (n+2)*r)
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  rw [sum_mul]
  apply sum_congr rfl
  intro q _
  unfold sector
  ring
theorem marked_integrable(n:ℕ)(f:ℝ×ℝ→ℝ)(F:jointAdmissible (n+2) f)(j:Fin (n+2))(l:Fin (n+1)):
    Integrable (fun x:cartan (n+2)↦f (x j,x (j.succAbove l))) (weylMeasure (n+2)):=by
  have W:Measurable (weylWeight (N:=n+2)):=by
    simp_rw [show (weylWeight : cartan (n+2)→ℝ)=(fun x↦(∏i:Fin (n+2),∏k∈Finset.Ioi i,(x k-x i))^2) from funext weylWeight_differences]
    fun_prop
  rw [weylMeasure,integrable_withDensity_iff_integrable_smul₀' (f:=fun x:cartan (n+2)↦ENNReal.ofReal (weylWeight x))
    (ENNReal.measurable_ofReal.comp W).aemeasurable (by simp)]
  have H:Integrable (fun x:cartan (n+2)↦normProduct (n+2)*
      ∑p:Equiv.Perm (Fin (n+2)),∑q:Equiv.Perm (Fin (n+2)),sector f j (j.succAbove l) p q x)
      (gaussianCartan (n+2)):=
    (integrable_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦sector_integrable n f F j l p q))).const_mul _
  apply H.congr
  exact Filter.Eventually.of_forall (fun x↦by
    simp only [ENNReal.toReal_ofReal (show 0≤weylWeight x from sq_nonneg _),smul_eq_mul]
    exact (actual_marked_expand n f j l x).symm)

theorem measured_marked(n:ℕ)(f:ℝ×ℝ→ℝ)(F:jointAdmissible (n+2) f)(j:Fin (n+2))(l:Fin (n+1)):
    (∫x:cartan (n+2),f (x j,x (j.succAbove l)) ∂weylMeasure (n+2))/partition (n+2)=
      (∑p:Equiv.Perm (Fin (n+2)),directExchange f (p j) (p (j.succAbove l)))/(Nat.factorial (n+2):ℝ):=by
  rw [integral_weylMeasure]
  simp_rw [actual_marked_expand]
  rw [integral_const_mul,integral_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦sector_integrable n f F j l p q))]
  simp_rw [integral_finsetSum _ (fun q _↦sector_integrable n f F j l _ q),sector_integral,row_sum]
  rw [partition_exact]
  field_simp [(normProduct_pos (n+2)).ne',Nat.factorial_ne_zero]
  <;>ring

theorem direct_self{N:ℕ}(f:ℝ×ℝ→ℝ)(a:Fin N):directExchange f a a=0:=by unfold directExchange;ring
theorem marked_reindex(n:ℕ)(f:ℝ×ℝ→ℝ)(p:Equiv.Perm (Fin (n+2))):
    (∑j:Fin (n+2),∑l:Fin (n+1),directExchange f (p j) (p (j.succAbove l)))=
      ∑a:Fin (n+2),∑b:Fin (n+2),directExchange f a b:=by
  have H(j:Fin (n+2)):(∑l:Fin (n+1),directExchange f (p j) (p (j.succAbove l)))=
      ∑k:Fin (n+2),directExchange f (p j) (p k):=by
    rw [Fin.sum_univ_succAbove _ j,direct_self,zero_add]
  simp_rw [H]
  have R (a:Fin (n+2)):(∑k:Fin (n+2),directExchange f a (p k))=∑b:Fin (n+2),directExchange f a b:=
    Equiv.sum_comp p (directExchange f a)
  simp_rw [R]
  exact Equiv.sum_comp p (fun a↦∑b:Fin (n+2),directExchange f a b)

def observed(n:ℕ)(f:ℝ×ℝ→ℝ):ℝ:=
    (∫x:cartan (n+2),∑j:Fin (n+2),∑l:Fin (n+1),f (x j,x (j.succAbove l)) ∂weylMeasure (n+2))/partition (n+2)
/-- Every original ordered distinct pair is counted, via actual succAbove
enumeration of the complement of the first mark. -/
theorem ordered_observation(n:ℕ)(f:ℝ×ℝ→ℝ)(x:cartan (n+2)):
    (∑j:Fin (n+2),∑l:Fin (n+1),f (x j,x (j.succAbove l)))=
      ∑i:Fin (n+2),∑j:Fin (n+2),if i=j then 0 else f (x i,x j):=by
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succAbove _ i]
  simp [Fin.ne_succAbove]
theorem observed_exchange(n:ℕ)(f:ℝ×ℝ→ℝ)(F:jointAdmissible (n+2) f):
    observed n f=∑a:Fin (n+2),∑b:Fin (n+2),directExchange f a b:=by
  unfold observed
  rw [integral_finsetSum _ (fun j _↦integrable_finsetSum _ (fun l _↦marked_integrable n f F j l))]
  simp_rw [integral_finsetSum _ (fun l _↦marked_integrable n f F _ l),sum_div,measured_marked n f F]
  simp_rw [←sum_div]
  have E:(∑j:Fin (n+2),∑l:Fin (n+1),∑p:Equiv.Perm (Fin (n+2)),
      directExchange f (p j) (p (j.succAbove l)))=
      ∑p:Equiv.Perm (Fin (n+2)),∑j:Fin (n+2),∑l:Fin (n+1),directExchange f (p j) (p (j.succAbove l)):=by
    have R(j:Fin (n+2)):(∑l:Fin (n+1),∑p:Equiv.Perm (Fin (n+2)),
      directExchange f (p j) (p (j.succAbove l)))=
      ∑p:Equiv.Perm (Fin (n+2)),∑l:Fin (n+1),directExchange f (p j) (p (j.succAbove l)):=sum_comm
    simp_rw [R]
    exact sum_comm
  rw [E]
  simp_rw [marked_reindex]
  simp [Fintype.card_perm,nsmul_eq_mul,Nat.factorial_ne_zero]
def pairKernel(N:ℕ)(x y:ℝ):ℝ:=kernel N x x*kernel N y y-(kernel N x y)^2
theorem pair_kernel_sum(N:ℕ)(f:ℝ×ℝ→ℝ)(x y:ℝ):
    (∑a:Fin N,∑b:Fin N,
      (f (x,y)*orbitalPair a a x*orbitalPair b b y-f (x,y)*orbitalPair a b x*orbitalPair b a y))=
      f (x,y)*pairKernel N x y:=by
  have H:∀a:Fin N,orbitalPair a a x=hfun a x*hfun a x/(a.val.factorial:ℝ):=fun _↦rfl
  have D:(∑a:Fin N,∑b:Fin N,f (x,y)*orbitalPair a a x*orbitalPair b b y)=
      f (x,y)*(kernel N x x*kernel N y y):=by
    calc
      _=∑a:Fin N,(f (x,y)*orbitalPair a a x)*(∑b:Fin N,orbitalPair b b y):=by
        apply sum_congr rfl;intro a _;rw [mul_sum]
      _=f (x,y)*((∑a:Fin N,orbitalPair a a x)*(∑b:Fin N,orbitalPair b b y)):=by
        rw [←sum_mul,←mul_sum,mul_assoc]
      _=_:=by simp only [kernel_fin,orbitalPair]
  have E:(∑a:Fin N,∑b:Fin N,f (x,y)*orbitalPair a b x*orbitalPair b a y)=
      f (x,y)*(kernel N x y)^2:=by
    calc
      _=∑a:Fin N,∑b:Fin N,f (x,y)*
          ((hfun a x*hfun a y/(a.val.factorial:ℝ))*(hfun b x*hfun b y/(b.val.factorial:ℝ))):=by
        apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;unfold orbitalPair;ring
      _=_:=by rw [kernel_fin,pow_two,sum_mul,mul_sum];simp_rw [mul_sum]
  simp_rw [sum_sub_distrib]
  rw [D,E,pairKernel,mul_sub]
theorem actual_joint_observed(n:ℕ)(f:ℝ×ℝ→ℝ)(F:jointAdmissible (n+2) f):
    observed n f=∫p:ℝ×ℝ,f p*pairKernel (n+2) p.1 p.2 ∂stdGaussian.prod stdGaussian:=by
  rw [observed_exchange n f F]
  have E:(fun p:ℝ×ℝ↦f p*pairKernel (n+2) p.1 p.2)=
      (fun p:ℝ×ℝ↦∑a:Fin (n+2),∑b:Fin (n+2),
        ((fun p:ℝ×ℝ↦f p*orbitalPair a a p.1*orbitalPair b b p.2)-
          (fun p:ℝ×ℝ↦f p*orbitalPair a b p.1*orbitalPair b a p.2)) p):=by
    funext p
    exact (pair_kernel_sum _ f p.1 p.2).symm
  rw [E,integral_finsetSum _ (fun a _↦integrable_finsetSum _ (fun b _↦(F a a b b).sub (F a b b a)))]
  simp_rw [integral_finsetSum _ (fun b _↦(F _ _ b b).sub (F _ b b _))]
  unfold directExchange jointGram
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [integral_sub' (F a a b b) (F a b b a)]
theorem normOrbital_integrable{N:ℕ}(a b:Fin N):Integrable (orbitalPair a b) stdGaussian:=orbital_integrable a b
theorem unit_admissible(N:ℕ):jointAdmissible N (fun _↦1):=by
  intro a b c d
  simpa using (orbital_integrable a b).mul_prod (orbital_integrable c d)
theorem pairKernel_integrable(N:ℕ):Integrable (fun p:ℝ×ℝ↦pairKernel N p.1 p.2) (stdGaussian.prod stdGaussian):=by
  apply (integrable_finsetSum (univ:Finset (Fin N)) (fun a _↦integrable_finsetSum (univ:Finset (Fin N))
    (fun b _↦((orbital_integrable a a).mul_prod (orbital_integrable b b)).sub
      ((orbital_integrable a b).mul_prod (orbital_integrable b a))))).congr
  exact Filter.Eventually.of_forall (fun p↦by simpa using pair_kernel_sum N (fun _↦1) p.1 p.2)
theorem pairKernel_mass(n:ℕ):(∫p:ℝ×ℝ,pairKernel (n+2) p.1 p.2 ∂stdGaussian.prod stdGaussian)=
    (n+2:ℝ)*(n+1):=by
  have H:=actual_joint_observed n (fun _↦1) (unit_admissible _)
  have E:(fun x:cartan (n+2)↦∑j:Fin (n+2),∑l:Fin (n+1),(1:ℝ))=
      (fun _↦(n+2:ℝ)*(n+1)):=by funext x;simp;ring
  unfold observed at H
  have J:(∫_:cartan (n+2),(n+2:ℝ)*(n+1) ∂weylMeasure (n+2))=
      ((n+2:ℝ)*(n+1))*partition (n+2):=by
    calc
      _=∫_:cartan (n+2),((n+2:ℝ)*(n+1))*1 ∂weylMeasure (n+2):=by simp
      _=_:=by rw [integral_const_mul,MassLinear.measure_one]
  rw [E,J] at H
  have P:=partition_pos (n+2)
  simpa [P.ne'] using H.symm
#print axioms measured_marked
#print axioms actual_joint_observed
#print axioms pairKernel_mass
end AdS5CFT4.Localization.JointHermite
