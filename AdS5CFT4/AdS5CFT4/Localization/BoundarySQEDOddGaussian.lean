import AdS5CFT4.Localization.BoundarySQEDOddAlternant
/-! The original (1,N−1) two-NS5 half-space localization at odd
N=2m+1 (m≥1) has an exact odd-source Weyl alternant. The external
source set has the even-length Weyl block ±π,±3π,...,±(2m−1)π
and the singleton 0, but a definite unsorted order is retained. -/
noncomputable section
open Real Finset Matrix MeasureTheory
namespace AdS5CFT4.Localization.BoundarySQED
open BoundaryNeumann WallRootLimit
def oddSource(m:ℕ):cartan (2*m+1):=fun j↦if j=Fin.last (2*m) then 0 else π*(2*(j:ℝ)-(2*m-1:ℕ))
def oddSign(m:ℕ)(j:Fin (2*m+1)):ℝ:=(-1)^(if j=Fin.last (2*m) then m else j.val)
def signFactor(m:ℕ):ℝ:=((-1:ℝ)^((2*m+1).choose 2))*∏j,oddSign m j
theorem detBMass(m:ℕ)(x:cartan (2*m+1)):
    (vandermonde (v (bmass x))).det=(-1)^( (2*m+1).choose 2)*
      (∏i,bmass x i)^(2*m)*hyper (2*π) x:=by
  have E:v (bmass x)=(-1:ℝ)•(fun i:Fin (2*m+1)↦exp (2*π*x i)):=by
    ext i
    unfold v bmass changeVar
    rw [←exp_natCast_mul];simp only [Pi.smul_apply,smul_eq_mul,neg_one_mul,Nat.cast_ofNat]
    rw [show 2*(π*x i)=2*π*x i by ring]
  rw [E,det_scale,Matrix.det_vandermonde]
  simp_rw [←Finset.filter_lt_eq_Ioi,exp_gap]
  change (-1:ℝ)^((2*m+1).choose 2)*
    rootProd (fun i j↦exp (2*π*(x i+x j)/2)*(2*sinh ((2*π)*(x j-x i)/2)))=_
  rw [WallRootLimit.product,root_exp]
  unfold hyper bmass changeVar
  simp_rw [←exp_sum,←exp_natCast_mul]
  simp_rw [←mul_sum]
  push_cast
  ring
theorem replacedExp(m:ℕ)(M : 0 < m)(x:cartan (2*m+1)):
    (replaced m (bmass x)).det=(∏i,bmass x i)^(2*m-1)*(∏i,oddSign m i)*alternant (oddSource m) x:=by
  let A:Matrix (Fin (2*m+1)) (Fin (2*m+1)) ℝ:=Matrix.of (fun i j↦exp (oddSource m j*x i))
  have E:replaced m (bmass x)=Matrix.of (fun i j↦bmass x i^(2*m-1)*(oddSign m j*A i j)):=by
    ext i j
    unfold replaced oddSign A oddSource
    simp only [Matrix.of_apply,Matrix.updateCol_apply]
    by_cases J:j=Fin.last (2*m)
    · subst j
      simp only [↓reduceIte,readVal,v]
      unfold bmass changeVar
      simp only [zero_mul,exp_zero,mul_one]
      rw [neg_pow,←pow_mul,←exp_natCast_mul,←exp_natCast_mul,div_eq_mul_inv,←exp_neg,←mul_assoc,
        mul_assoc _ (exp _) (exp _),←exp_add]
      push_cast [Nat.cast_sub (by omega:1≤2*m)]
      rw [mul_comm (exp _) ((-1:ℝ)^m)]
      congr 2 <;> ring
    · simp only [J,if_false,Matrix.vandermonde_apply,v]
      unfold bmass changeVar
      rw [neg_pow,←pow_mul,←exp_natCast_mul,←exp_natCast_mul]
      rw [mul_left_comm (exp _) ((-1:ℝ)^j.val),←exp_add]
      push_cast [Nat.cast_sub (by omega:1≤2*m)]
      congr 2 <;> ring
  rw [E]
  change (Matrix.of (fun i j↦bmass x i^(2*m-1)*
    (Matrix.of (fun i j↦oddSign m j*A i j)) i j)).det=_
  rw [det_mul_column,det_mul_row,prod_pow]
  unfold alternant A
  ring
def oddRaw (m:ℕ)(σ:ℝ)(x:cartan (2*m+1)):ℝ:=rawDensity σ (2*π) x*nodeOdd m x
theorem rawOddReduce(m:ℕ)(M : 0 < m)(σ:ℝ)(x:cartan (2*m+1)):
    oddRaw m σ x=signFactor m/2*(exp (-(halfsq x)/σ^2)*unitPair (oddSource m) x):=by
  by_cases X:Function.Injective x
  · rw [oddRaw,exactOddNode m x X]
    have H:=replace_exact m (bmass_pos x) (bmass_inj X)
    rw [detBMass,replacedExp m M] at H
    have P : 0 < (∏i,bmass x i) :=prod_pos (fun i _↦bmass_pos _ _)
    have G:2*m=(2*m-1)+1:=by omega
    have F:=congrArg (fun n:ℕ↦(∏i,bmass x i)^n) G
    rw [pow_succ] at F
    rw [F] at H
    have T:(∏i,oddSign m i)*alternant (oddSource m) x=
      (∑i,coeff m (bmass x) i/bmass x i)*((-1:ℝ)^((2*m+1).choose 2)*(∏i,bmass x i)*hyper (2*π) x):=by
      apply mul_left_cancel₀ (pow_ne_zero (2*m-1) P.ne')
      linear_combination H
    unfold rawDensity unitPair signFactor
    have Q:((-1:ℝ)^((2*m+1).choose 2))^2=1:=by rw [←pow_mul,mul_comm,pow_mul];norm_num
    have U:((-1:ℝ)^((2*m+1).choose 2))*(∏i,oddSign m i)*alternant (oddSource m) x=
      (∑i,coeff m (bmass x) i/bmass x i)*(∏i,bmass x i)*hyper (2*π) x:=by
      rw [mul_assoc,T]
      calc
        _=((-1:ℝ)^((2*m+1).choose 2))^2*((∑i,coeff m (bmass x) i/bmass x i)*(∏i,bmass x i)*hyper (2*π) x):=by ring
        _=_:=by rw [Q,one_mul]
    rw [show ((-1:ℝ)^((2*m+1).choose 2)*(∏j,oddSign m j))/2*(exp (-(halfsq x)/σ^2)*((vandermonde x).det*alternant (oddSource m) x))=
       (exp (-(halfsq x)/σ^2)*(vandermonde x).det/2)*(((-1:ℝ)^((2*m+1).choose 2))*(∏i,oddSign m i)*alternant (oddSource m) x) by ring,U]
    ring
  · obtain ⟨i,j,H,D⟩:=Function.not_injective_iff.mp X
    have E:(vandermonde x).det=0:=by
      apply Matrix.det_zero_of_row_eq D
      funext k;simp [Matrix.vandermonde_apply,H]
    simp [oddRaw,rawDensity,unitPair,E]
#print axioms rawOddReduce
end AdS5CFT4.Localization.BoundarySQED
