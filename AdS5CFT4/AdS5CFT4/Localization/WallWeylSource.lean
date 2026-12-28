import AdS5CFT4.Localization.WallRootLimit
/-! # A finite, not infinitesimal or formal, Weyl-vector source
The source lies in the same trace-zero real Cartan as the external
frequency. Subtracting the center of 0,…,N−1 gives a genuine
SU(N) vector. Both its permutation expansion and its Vandermonde
product hold before integration. -/
open Real Matrix Finset
open scoped RealInnerProductSpace
noncomputable section
namespace AdS5CFT4.Localization.WallWeylSource
open WallCartan WallRootLimit
def ctr (n:ℕ):ℝ:=((n:ℝ)-1)/2
theorem flat (n:ℕ):∑i:Fin n,(i:ℝ)=(n:ℝ)*ctr n:=by
  rw [Fin.sum_univ_eq_sum_range];induction n with
  |zero=>simp [ctr]
  |succ n ih=>rw [sum_range_succ,ih];unfold ctr;push_cast;ring
def ρ (n:ℕ):C n:=⟨WithLp.toLp 2 (fun i:Fin n ↦(i:ℝ)-ctr n),by
    change (∑i:Fin n,((i:ℝ)-ctr n))=0;simp [sum_sub_distrib,flat]⟩
theorem rho_at {n:ℕ}(i:Fin n):coord (ρ n) i=(i:ℝ)-ctr n:=rfl
theorem trace_dim {n:ℕ}(N:0<n):Module.finrank ℝ (C n)=n-1:=by
  let i:Fin n:=⟨0,N⟩
  have S:Function.Surjective (tr n):=by
    intro z;refine ⟨WithLp.toLp 2 (fun j:Fin n ↦if j=i then z else 0),?_⟩
    change (∑j:Fin n,if j=i then z else 0)=z;simp
  have T:=(tr n).finrank_range_add_finrank_ker
  have A:Module.finrank ℝ (V n)=n:=by simp [V]
  have B:Module.finrank ℝ (LinearMap.range (tr n))=1:=by rw [LinearMap.range_eq_top.mpr S];simp
  rw [A,B] at T;change Module.finrank ℝ (LinearMap.ker (tr n))=_;omega
def raw {n:ℕ}(k:ℂ)(t:ℝ)(x:C n):=(Matrix.of (fun i j:Fin n ↦Complex.exp (k*(t:ℂ)*(coord x i:ℂ)*(coord (ρ n) j:ℂ)))).det
theorem confluent {n:ℕ}(k:ℂ)(t:ℝ)(x:C n):
    raw k t x=(t:ℂ)^(n.choose 2)*scaled k t x:=by
  let d:=fun i:Fin n ↦Complex.exp (-(k*(t:ℂ)*(coord x i:ℂ)*(ctr n:ℂ)))
  have O:(∏i,d i)=1:=by
    unfold d;rw [←Complex.exp_sum]
    have X:∀i:Fin n,-(k*(t:ℂ)*(coord x i:ℂ)*(ctr n:ℂ))= -(k*t*(ctr n:ℂ))*(coord x i:ℂ):=by intro;ring
    simp_rw [X,←Finset.mul_sum,←Complex.ofReal_sum,tracefree];simp
  have M(i j:Fin n):Complex.exp (k*(t:ℂ)*(coord x i:ℂ)*(coord (ρ n) j:ℂ))=
    d i*(vandermonde (fun a ↦osc k (coord x a) t) i j):=by
    rw [rho_at,Matrix.vandermonde_apply,osc,←Complex.exp_nat_mul];unfold d;rw [←Complex.exp_add];congr 1;push_cast;ring
  unfold raw;simp_rw [M];rw [Matrix.det_mul_column,O,one_mul,vand]
theorem expand {n:ℕ}(k:ℂ)(t:ℝ)(x:C n):
    raw k t x=∑p:Equiv.Perm (Fin n),eps p*Complex.exp (k*(t:ℂ)*((inner ℝ (weyl p (ρ n)) x):ℂ)):=by
  unfold raw;rw [←Matrix.det_transpose,Matrix.det_apply'];apply Finset.sum_congr rfl;intro p _
  change eps p*(∏i,Complex.exp (k*t*(coord x i:ℂ)*(coord (ρ n) (p i):ℂ)))=_
  rw [←Complex.exp_sum];congr 2
  have I:(inner ℝ (weyl p (ρ n)) x)=∑i,coord x i*coord (ρ n) (p i):=by
    change (inner ℝ (weyl p (ρ n)).val x.val)=_
    rw [PiLp.inner_apply];apply Finset.sum_congr rfl;intro i _;rfl
  rw [I];push_cast;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
#print axioms confluent
#print axioms expand
end AdS5CFT4.Localization.WallWeylSource
