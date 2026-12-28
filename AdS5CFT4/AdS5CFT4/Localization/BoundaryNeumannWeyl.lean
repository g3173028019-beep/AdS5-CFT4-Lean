import AdS5CFT4.Localization.BoundaryNeumannUnit
import AdS5CFT4.Localization.WallRootLimit
/-! The real exponent with centered Weyl vector is exactly the
original hyperbolic Weyl product without assuming trace zero.
Both factors vanish at collision; no division by the Weyl factor. -/
open Matrix Finset Real
noncomputable section
namespace AdS5CFT4.Localization.BoundaryNeumann
open WallRootLimit (rootProd)
def rho(n:ℕ):cartan n:=fun i↦(i:ℝ)-((n:ℝ)-1)/2
def hyper {n:ℕ}(t:ℝ)(x:cartan n):ℝ:=
  rootProd (fun i j↦2*sinh (t*(x j-x i)/2))
theorem pair_sums {n:ℕ}(x:cartan n):
    ∑i:Fin n,∑j∈univ.filter (i<·), (x i+x j)=((n:ℝ)-1)*∑ i,x i:=by
  induction n with
  |zero=>simp
  |succ n IH=>
    rw [Fin.sum_univ_succ]
    simp only [sum_filter,Fin.sum_univ_succ,lt_irrefl,Fin.not_lt_zero,↓reduceIte,Fin.succ_pos,Fin.succ_lt_succ_iff,zero_add]
    have H:=IH (fun i:Fin n↦x i.succ)
    simp only [sum_filter] at H
    rw [H,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast;ring
theorem root_exp {n:ℕ}(t:ℝ)(x:cartan n):
    rootProd (fun i j↦exp (t*(x i+x j)/2))=
      exp (t*((n:ℝ)-1)/2*∑i,x i):=by
  unfold rootProd
  simp_rw [←exp_sum]
  congr 1
  have A(i:Fin n):∑j∈univ.filter (i<·), t*(x i+x j)/2=t/2*∑j∈univ.filter (i<·), (x i+x j):=by
    rw [mul_sum];apply sum_congr rfl;intro j _;ring
  simp_rw [A,←mul_sum,pair_sums];ring
theorem exp_gap (t a b:ℝ):exp (t*b)-exp (t*a)=exp (t*(a+b)/2)*(2*sinh (t*(b-a)/2)):=by
  rw [Real.sinh_eq];ring_nf
  rw [←exp_add,←exp_add]
  congr 1 <;> congr 1 <;> ring
theorem hyper_alt {n:ℕ}(t:ℝ)(x:cartan n):
    alternant (fun j↦t*rho n j) x=hyper t x:=by
  let f:cartan n:=fun i↦exp (-(t*((n:ℝ)-1)/2*x i))
  have H:(Matrix.of (fun i j:Fin n↦exp ((t*rho n j)*x i)))=
      Matrix.of (fun i j:Fin n↦f i*Matrix.vandermonde (fun k↦exp (t*x k)) i j):=by
    ext i j;simp only [Matrix.of_apply,Matrix.vandermonde_apply,f,←Real.exp_natCast_mul,←exp_add,rho]
    congr 1;ring
  unfold alternant;rw [H,Matrix.det_mul_column,Matrix.det_vandermonde]
  simp_rw [←Finset.filter_lt_eq_Ioi,exp_gap]
  change (∏i,f i)*rootProd (fun i j↦exp (t*(x i+x j)/2)*(2*sinh (t*(x j-x i)/2)))=_
  rw [WallRootLimit.product,root_exp]
  unfold f hyper
  rw [←exp_sum]
  have S : ∑i:Fin n,-(t*((n:ℝ)-1)/2*x i)= -(t*((n:ℝ)-1)/2)*∑i,x i:=by
    rw [mul_sum];apply sum_congr rfl;intro i _;ring
  rw [S,←mul_assoc,←exp_add,neg_mul,neg_add_cancel,exp_zero,one_mul]
theorem rhoDet (n:ℕ)(t:ℝ):
    (vandermonde (fun i:Fin n↦t*rho n i)).det=t^(n.choose 2)*normProduct n:=by
  rw [Matrix.det_vandermonde]
  simp_rw [←Finset.filter_lt_eq_Ioi]
  have E(i j:Fin n):t*rho n j-t*rho n i=t*((j:ℝ)-(i:ℝ)):=by unfold rho;ring
  simp_rw [E]
  change rootProd (fun i j:Fin n↦t*((j:ℝ)-(i:ℝ)))=_
  rw [WallRootLimit.product,WallRootLimit.const]
  congr 1
  have M:rootProd (fun i j:Fin n↦(j:ℝ)-(i:ℝ))=(vandermonde (fun i:Fin n↦(i:ℝ))).det:=by
    rw [Matrix.det_vandermonde];simp_rw [←Finset.filter_lt_eq_Ioi];rfl
  rw [M]
  cases n with
  |zero=>simp [normProduct]
  |succ n=>
    rw [Matrix.det_vandermonde_id_eq_superFactorial]
    unfold normProduct
    rw [Fin.prod_univ_eq_prod_range (fun i:ℕ↦(i.factorial:ℝ))]
    clear E M t
    induction n with
    |zero=>simp [Nat.superFactorial]
    |succ n IH=>
      rw [Nat.superFactorial_succ,prod_range_succ,Nat.cast_mul,IH]
      exact mul_comm _ _
theorem square_sum (n:ℕ):∑i:Fin n,(i:ℝ)^2=(n:ℝ)*((n:ℝ)-1)*(2*(n:ℝ)-1)/6:=by
  rw [Fin.sum_univ_eq_sum_range (fun k:ℕ↦(k:ℝ)^2)]
  induction n with
  |zero=>simp
  |succ n IH=>rw [sum_range_succ,IH];push_cast;ring
theorem linear_sum (n:ℕ):∑i:Fin n,(i:ℝ)=(n:ℝ)*((n:ℝ)-1)/2:=by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  |zero=>simp
  |succ n IH=>rw [sum_range_succ,IH];push_cast;ring
theorem rhoNorm (n:ℕ)(t:ℝ):halfsq (fun i:Fin n↦t*rho n i)=t^2*(n:ℝ)*((n:ℝ)^2-1)/24:=by
  unfold halfsq rho
  have E(i:Fin n):(t*((i:ℝ)-((n:ℝ)-1)/2))^2/2=
      t^2/2*(i:ℝ)^2-(t^2*((n:ℝ)-1)/2)*(i:ℝ)+t^2*((n:ℝ)-1)^2/8:=by ring
  simp_rw [E,sum_add_distrib,sum_sub_distrib,←mul_sum,square_sum,linear_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
#print axioms hyper_alt
#print axioms rhoDet
#print axioms rhoNorm
end AdS5CFT4.Localization.BoundaryNeumann
