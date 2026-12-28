import AdS5CFT4.SUSY.RadialMatrixTrialSource

/-! Quantitative convergence of a finite physical trial
space with full independent overlap on its first k+1
spectral states. Pull back by the actual low-overlap right
inverse. The resulting first k+1 rows are orthonormal
coordinates; all omitted positive energies are controlled
by the proved total reference norm. No upper spectral
cutoff. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialMatrix
open Real Finset Filter Set
open scoped Topology BigOperators

def lowAligned {q:ℕ}(d:Spectrum q):Prop:=
  ∀i j:Fin q,d.row i.val j=if i=j then 1 else 0

lemma low_aligned_overlap {q:ℕ}(d:Spectrum q)(D:lowAligned d)(i:Fin q)(x:Fin q→ℝ):
    overlap d i.val x=x i:=by
  unfold overlap
  unfold lowAligned at D
  simp only [D i,ite_mul,one_mul,zero_mul]
  simp

lemma aligned_separates {q:ℕ}(d:Spectrum q)(D:lowAligned d):separates d:=by
  intro x X
  classical
  by_contra! H
  apply X
  funext i
  rw [←low_aligned_overlap d D i x,H]
  rfl

lemma vectorNorm_pos {q:ℕ}(x:Fin q→ℝ)(X:x≠0):0<vectorNorm x:=by
  obtain ⟨i,I⟩:∃i,x i≠0:=by
    by_contra! Z;apply X;funext i;exact Z i
  unfold vectorNorm
  exact (sq_pos_of_ne_zero I).trans_le (single_le_sum (f:=fun j=>x j^2)
    (fun j _=>sq_nonneg _) (mem_univ i))

def firstRead {q:ℕ}(d:Spectrum q)(t:ℝ)(x:Fin q→ℝ):ℝ:=
  ∑i:Fin q,positiveCell d t x i.val
def tailRead {q:ℕ}(d:Spectrum q)(t:ℝ)(x:Fin q→ℝ):ℝ:=
  ∑'n:ℕ,positiveCell d t x (n+q)

lemma positive_decompose {q:ℕ}(d:Spectrum q)(x:Fin q→ℝ){t:ℝ}(T:0≤t):
    positiveRead d t x=firstRead d t x+tailRead d t x:=by
  unfold positiveRead firstRead tailRead
  rw [Fin.sum_univ_eq_sum_range]
  exact ((actual_positive_summable d x T).sum_add_tsum_nat_add q).symm

lemma tailRead_nonneg {q:ℕ}(d:Spectrum q)(t:ℝ)(x:Fin q→ℝ):0≤tailRead d t x:=by
  unfold tailRead
  exact tsum_nonneg fun n=>by unfold positiveCell;positivity

lemma actual_tail_bound {q:ℕ}(d:Spectrum q)(x:Fin q→ℝ){t:ℝ}(T:0≤t):
    tailRead d t x≤(∑'n,rowNorm d n)*vectorNorm x*exp (-t*d.energy q):=by
  have F:Summable (rowNorm d):=d.finiteReference
  have FT:Summable (fun n=>rowNorm d (n+q)):=(summable_nat_add_iff q).mpr F
  have S:Summable (fun n=>positiveCell d t x (n+q)):=
    (summable_nat_add_iff q).mpr (actual_positive_summable d x T)
  have M:0≤vectorNorm x*exp (-t*d.energy q):=
    mul_nonneg (vectorNorm_nonneg _) (exp_pos _).le
  have H:(∑'n:ℕ,rowNorm d (n+q))≤∑'n:ℕ,rowNorm d n:=by
    have E:=F.sum_add_tsum_nat_add q
    have J:0≤∑n∈range q,rowNorm d n:=sum_nonneg fun n _=>rowNorm_nonneg _ _
    linarith
  calc
    tailRead d t x≤∑'n:ℕ,rowNorm d (n+q)*(vectorNorm x*exp (-t*d.energy q)):=by
      apply S.tsum_le_tsum _ (FT.mul_right _)
      intro n
      have E:exp (-t*d.energy (n+q))≤exp (-t*d.energy q):=
        exp_le_exp.mpr (mul_le_mul_of_nonpos_left (d.ordered (by omega)) (by linarith))
      unfold positiveCell
      have Q:=mul_le_mul (overlap_sq_bound d (n+q) x) E (exp_pos _).le
        (mul_nonneg (rowNorm_nonneg d _) (vectorNorm_nonneg x))
      simpa [mul_assoc] using Q
    _=(∑'n:ℕ,rowNorm d (n+q))*(vectorNorm x*exp (-t*d.energy q)):=tsum_mul_right
    _≤_:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_right H M

lemma lowRead_lower {k:ℕ}(d:Spectrum (k+1))(D:lowAligned d)(x:Fin (k+1)→ℝ)
    {t:ℝ}(T:0≤t):
    vectorNorm x*exp (-t*d.energy k)≤firstRead d t x:=by
  unfold vectorNorm firstRead
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i _
  unfold positiveCell
  rw [low_aligned_overlap d D i x]
  have I:i.val≤k:=by have J:=i.isLt;omega
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (d.ordered I) (by linarith))) (sq_nonneg _)

lemma lowRead_later {k:ℕ}(d:Spectrum (k+1))(x:Fin (k+1)→ℝ)(t:ℝ){h:ℝ}(H:0<h):
    exp (-h*d.energy k)*firstRead d t x≤firstRead d (t+h) x:=by
  unfold firstRead
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have I:i.val≤k:=by have J:=i.isLt;omega
  have E:exp (-h*d.energy k)≤exp (-h*d.energy i.val):=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (d.ordered I) (by linarith))
  unfold positiveCell
  have W:exp (-(t+h)*d.energy i.val)=exp (-t*d.energy i.val)*exp (-h*d.energy i.val):=by
    rw [←exp_add];congr 1;ring
  rw [W]
  have M:=mul_le_mul_of_nonneg_right E
    (mul_nonneg (sq_nonneg (overlap d i.val x)) (exp_pos (-t*d.energy i.val)).le)
  convert M using 1 <;>ring

def tailFactor {k:ℕ}(d:Spectrum (k+1))(t:ℝ):ℝ:=
  (∑'n,rowNorm d n)*exp (-t*(d.energy (k+1)-d.energy k))

theorem actual_aligned_trial_lower {k:ℕ}(d:Spectrum (k+1))(D:lowAligned d)
    (x:Fin (k+1)→ℝ)(X:x≠0){t h:ℝ}(T:0≤t)(H:0<h):
    exp (-h*d.energy k)/(1+tailFactor d t)≤rayleigh d t h x:=by
  have S:=aligned_separates d D
  have F:0<firstRead d t x:=
    (mul_pos (vectorNorm_pos x X) (exp_pos _)).trans_le (lowRead_lower d D x T)
  have C:0≤∑'n,rowNorm d n:=tsum_nonneg (rowNorm_nonneg d)
  have G:0≤tailFactor d t:=mul_nonneg C (exp_pos _).le
  have N:tailRead d t x≤tailFactor d t*firstRead d t x:=by
    calc
      _≤(∑'n,rowNorm d n)*vectorNorm x*exp (-t*d.energy (k+1)):=actual_tail_bound d x T
      _=tailFactor d t*(vectorNorm x*exp (-t*d.energy k)):=by
        unfold tailFactor
        have E:exp (-t*(d.energy (k+1)-d.energy k))*exp (-t*d.energy k)=
          exp (-t*d.energy (k+1)):=by rw [←exp_add];congr 1;ring
        rw [show (∑'n,rowNorm d n)*exp (-t*(d.energy (k+1)-d.energy k))*
          (vectorNorm x*exp (-t*d.energy k))=(∑'n,rowNorm d n)*vectorNorm x*
          (exp (-t*(d.energy (k+1)-d.energy k))*exp (-t*d.energy k)) by ring,E]
      _≤_:=mul_le_mul_of_nonneg_left (lowRead_lower d D x T) G
  have W:positiveRead d t x≤(1+tailFactor d t)*firstRead d t x:=by
    rw [positive_decompose d x T,add_mul,one_mul]
    linarith
  have P:0<positiveRead d t x:=by
    rw [←actual_quadratic_matrix_read d x T]
    exact actual_positive_matrix d S x X T
  have M:exp (-h*d.energy k)*firstRead d t x≤positiveRead d (t+h) x:=by
    rw [positive_decompose d x (by linarith)]
    exact (lowRead_later d x t H).trans (le_add_of_nonneg_right (tailRead_nonneg _ _ _))
  rw [rayleigh_read d x T H]
  calc
    _=exp (-h*d.energy k)*firstRead d t x/((1+tailFactor d t)*firstRead d t x):=
      (mul_div_mul_right _ _ F.ne').symm
    _≤exp (-h*d.energy k)*firstRead d t x/positiveRead d t x:=
      div_le_div_of_nonneg_left (mul_nonneg (exp_pos _).le F.le) P W
    _≤_:=div_le_div_of_nonneg_right M P.le

#print axioms actual_tail_bound
#print axioms actual_aligned_trial_lower
end AdS5CFT4.SUSY.RadialMatrix
