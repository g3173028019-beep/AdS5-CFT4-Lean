import AdS5CFT4.Localization.ClassicalRootMassMeasure
/-! # Literal positive root evaluations and their second-moment sum
k=0 gives D (only e_j±e_i), k=1 adds B axes e_i, k=2 adds C axes
2e_i. All root labels are retained separately with their actual
multiplicities. The unit Gaussian Cartan convention for C differs
from its physical coupling rescaling, treated separately. -/
open Real Finset MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.ClassicalRootMass
open MassRadius MassLinear

abbrev Root(N:ℕ):Type:=(((Fin N×Fin N)×Bool)⊕Fin N)
def active{N:ℕ}(k:ℕ):Root N→Prop
  | Sum.inl ((i,j),_)=>i<j
  | Sum.inr _=>k≠0

def roots(N k:ℕ):Finset (Root N):=by classical exact univ.filter (active k)
def rootVal{N:ℕ}(k:ℕ)(x:cartan N):Root N→ℝ
  | Sum.inl ((i,j),b)=>if b then x j+x i else x j-x i
  | Sum.inr i=>(k:ℝ)*x i

def parity(k:ℕ):ℕ:=if k=0 then 0 else 1

theorem parity_le(k:ℕ):parity k≤1:=by unfold parity;split_ifs <;>omega

theorem root_sum{N:ℕ}(k:ℕ)(x:cartan N)(f:ℝ→ℝ):
    (∑r∈roots N k,f (rootVal k x r))=
      (∑i:Fin N,∑j∈Ioi i,(f (x j-x i)+f (x j+x i)))+
      (if k=0 then 0 else ∑p:Fin N,f ((k:ℝ)*x p)):=by
  classical
  unfold roots
  rw [sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [active,rootVal]
  have Q(i:Fin N)(j:Fin N):(∑b:Bool,if i<j then f (if b then x j+x i else x j-x i) else 0)=
      if i<j then (f (x j-x i)+f (x j+x i)) else 0:=by
    rw [Fintype.sum_bool]
    by_cases H:i<j <;> simp [H,add_comm]
  simp_rw [Fintype.sum_prod_type,Q,←sum_filter]
  have E(i:Fin N):univ.filter (fun j:Fin N↦i<j)=Ioi i:=by ext j;simp
  simp_rw [E]
  by_cases K:k=0 <;>simp [K]

theorem pair_of_squares{N:ℕ}(x:cartan N):
    (∑i:Fin N,∑j∈Ioi i,((x i)^2+(x j)^2))=((N:ℝ)-1)*R x:=by
  let f(i j:Fin N):ℝ:=if i<j then (x i)^2+(x j)^2 else 0
  have A(i j:Fin N):(x i)^2+(x j)^2=f i j+f j i+(if j=i then 2*(x i)^2 else 0):=by
    rcases lt_trichotomy i j with H|H|H
    · simp [f,H,not_lt_of_ge H.le,H.ne']
    · subst j;simp [f];ring
    · simp [f,H,not_lt_of_ge H.le,H.ne];ring
  have B(i:Fin N):∑j,f i j=∑j∈Ioi i,((x i)^2+(x j)^2):=by
    unfold f;rw [←sum_filter];congr 1;ext j;simp
  have T:(∑i:Fin N,∑j:Fin N,((x i)^2+(x j)^2))=
      (∑i:Fin N,∑j:Fin N,(f i j+f j i+(if j=i then 2*(x i)^2 else 0))):=
    sum_congr rfl (fun i _↦sum_congr rfl (fun j _↦A i j))
  have U:(∑i:Fin N,∑j:Fin N,((x i)^2+(x j)^2))=2*(N:ℝ)*R x:=by
    unfold R
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
    ring
  rw [U] at T
  simp only [sum_add_distrib,sum_comm (f:=fun i j↦f j i),sum_ite_eq',mem_univ,ite_true,B] at T
  unfold R at T ⊢
  simp only [sum_add_distrib]
  simp only [←mul_sum] at T
  linarith only [T]

def hEff(N k:ℕ):ℝ:=2*((N:ℝ)-1)+(k:ℝ)^2
theorem quadratic_roots{N:ℕ}(k:ℕ)(x:cartan N):
    (∑r∈roots N k,(rootVal k x r)^2)=hEff N k*R x:=by
  rw [root_sum k x (fun z↦z^2)]
  have E(i j:Fin N):(x j-x i)^2+(x j+x i)^2=2*((x i)^2+(x j)^2):=by ring
  simp_rw [E,←mul_sum]
  rw [pair_of_squares]
  unfold hEff
  by_cases K:k=0
  · simp [K];ring
  · simp only [if_neg K,mul_pow,←mul_sum,R];ring

theorem root_continuous{N:ℕ}(k:ℕ)(r:Root N):Continuous (fun x:cartan N↦rootVal k x r):=by
  cases r with
  | inl p=>rcases p with ⟨⟨i,j⟩,b⟩;cases b <;> simp [rootVal] <;> fun_prop
  | inr i=>simp [rootVal];fun_prop

theorem root_size{N:ℕ}(k:ℕ)(K:k≤2)(r:Root N)(x:cartan N):
    |rootVal k x r|≤2*size x:=by
  cases r with
  | inl p=>
    rcases p with ⟨⟨i,j⟩,b⟩
    cases b
    · simp only [rootVal,Bool.false_eq_true,if_false]
      exact (abs_sub _ _).trans (by linarith only [coord_le x i,coord_le x j])
    · simp only [rootVal,if_pos rfl]
      exact (abs_add_le _ _).trans (by linarith only [coord_le x i,coord_le x j])
  | inr i=>
    simp only [rootVal,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)]
    exact mul_le_mul (show (k:ℝ)≤2 by exact_mod_cast K) (coord_le x i) (abs_nonneg _) (by norm_num)

theorem root_quadratic_bound{N:ℕ}(k:ℕ)(K:k≤2)(r:Root N)(x:cartan N):
    (rootVal k x r)^2≤4*R x:=by
  have Q(i:Fin N):(x i)^2≤R x:=single_le_sum (fun _ _↦sq_nonneg _) (mem_univ i)
  cases r with
  | inl p=>
    rcases p with ⟨⟨i,j⟩,b⟩
    cases b <;> simp [rootVal] <;> nlinarith only [Q i,Q j,sq_nonneg (x i+x j),sq_nonneg (x i-x j)]
  | inr i=>
    simp only [rootVal,mul_pow]
    have U:0≤(k:ℝ):=Nat.cast_nonneg _
    have V:(k:ℝ)≤2:=by exact_mod_cast K
    have W:(k:ℝ)^2≤4:=by nlinarith
    exact (mul_le_mul_of_nonneg_right W (sq_nonneg _)).trans (by gcongr;exact Q i)

theorem root_even_integrable{N:ℕ}(k:ℕ)(K:k≤2)(r:Root N)(p:ℕ):
    Integrable (fun x:cartan N↦(rootVal k x r)^(2*p)) (rootMeasure N (parity k)):=by
  apply ((radial_int N (parity k) p).const_mul (4^p)).mono'
    (((root_continuous k r).pow (2*p)).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs,pow_mul,abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
  exact (pow_le_pow_left₀ (sq_nonneg _) (root_quadratic_bound k K r x) _).trans_eq (by rw [mul_pow])

#print axioms quadratic_roots
#print axioms root_even_integrable
end AdS5CFT4.Localization.ClassicalRootMass
