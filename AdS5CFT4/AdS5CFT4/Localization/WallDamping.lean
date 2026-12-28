import AdS5CFT4.Localization.WallEnvelope
/-! # A single summable majorant for an entire closing quiver node
The residual Weyl factor contributes at most exp(nπ∑|x|); n+1
flavours beat it. The polynomial from coincident FI eigenvalues fits
inside the remaining exponential with an integrable one-particle
sech kernel left over. -/
open Real MeasureTheory Matrix Finset Filter
noncomputable section
namespace AdS5CFT4.Localization.WallDamping
open WallHyper WallQuiver WallEnvelope AdS4CFT3.QuantumGas
def major (x:ℝ):=exp (π*|x|)*(1+|x|)
theorem one_major (x:ℝ):1≤ major x:=by unfold major;nlinarith only [one_le_exp (by positivity:0≤π*|x|),abs_nonneg x,mul_nonneg (exp_pos (π*|x|)).le (abs_nonneg x)]
theorem pair_major (u v:ℝ):|s (v-u)| * |v-u|≤ major u*major v:=by
  have S (y:ℝ):2*|sinh y|≤exp |y|:=by
    by_cases Y:0≤y
    · rw [abs_of_nonneg (sinh_nonneg_iff.mpr Y),abs_of_nonneg Y,sinh_eq];linarith [exp_pos (-y)]
    · have Y':y≤0:=le_of_not_ge Y
      rw [abs_of_nonpos (sinh_nonpos_iff.mpr Y'),abs_of_nonpos Y',sinh_eq];linarith [exp_pos y]
  have L:π*|v-u|≤π*|v|+π*|u|:=by nlinarith only [mul_le_mul_of_nonneg_left (abs_sub v u) pi_pos.le]
  have A:|s (v-u)|≤exp (π*|u|)*exp (π*|v|):=by
    unfold s;rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),←exp_add]
    apply (S _).trans;apply exp_le_exp.mpr;rw [abs_mul,abs_of_pos pi_pos];linarith only [L]
  have B:|v-u|≤(1+|u|)*(1+|v|):=by nlinarith only [abs_sub v u,mul_nonneg (abs_nonneg u) (abs_nonneg v)]
  have K:=mul_le_mul A B (abs_nonneg _) (by positivity)
  unfold major;convert K using 1 <;>ring
theorem pair_count {n:ℕ}(a:Fin n→ℝ):
   pairProd (fun i j ↦a i*a j)*(∏i,a i)=(∏i,a i)^n:=by
  induction n with
  |zero=>simp [pairProd]
  |succ n ih=>
    have step (f:Fin (n+1)→Fin (n+1)→ℝ):pairProd f=(∏j:Fin n,f 0 j.succ)*pairProd (fun i j:Fin n ↦f i.succ j.succ):=by
      unfold pairProd;rw [Fin.prod_univ_succ];simp only [Finset.prod_filter,Fin.prod_univ_succ,lt_irrefl,Fin.not_lt_zero,↓reduceIte,Fin.succ_pos,Fin.succ_lt_succ_iff,one_mul]
    rw [step,Fin.prod_univ_succ,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,pow_succ,pow_succ]
    linear_combination (a 0^n*a 0*(∏i:Fin n,a i.succ))*ih (fun i:Fin n ↦a i.succ)
theorem weyl {n:ℕ}(x:E n):|Δ x| * vand x≤∏i,major (x i)^n:=by
  have H:|Δ x| * vand x≤pairProd (fun i j ↦major (x i)*major (x j)):=by
    simp only [Δ,vand,pairProd,abs_prod,←Finset.prod_mul_distrib]
    apply prod_le_prod₀ (fun _ _ ↦by positivity);intro i _
    apply prod_le_prod₀ (fun _ _ ↦by positivity);intro j _;exact pair_major _ _
  apply H.trans
  have O:1≤∏i,major (x i):=Finset.one_le_prod₀ fun i _ ↦one_major _
  have P:0≤pairProd (fun i j ↦major (x i)*major (x j)):=by unfold pairProd;apply prod_nonneg;intros;apply prod_nonneg;intros;exact mul_nonneg (zero_le_one.trans (one_major _)) (zero_le_one.trans (one_major _))
  rw [Finset.prod_pow,←pair_count];nlinarith only [mul_le_mul_of_nonneg_left O P]
theorem hyper {x m B:ℝ}(H:|m|≤B):c (x-m)≤exp (π*B)*exp (-π*|x|):=by
  have K(y:ℝ):exp |y|≤2*cosh y:=by by_cases P:0≤y <;>rw [cosh_eq] <;> first | rw [abs_of_nonneg P];nlinarith only [exp_pos (-y)] | rw [abs_of_neg (lt_of_not_ge P)];nlinarith only [exp_pos y]
  unfold c boltz;rw [show q*(x-m)/2=π*(x-m) by unfold q;ring,←exp_add]
  apply (inv_le_comm₀ (by positivity) (by positivity)).mpr
  rw [←exp_neg];apply le_trans _ (K _);apply exp_le_exp.mpr
  rw [abs_mul,abs_of_pos pi_pos];nlinarith only [mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub x m) pi_pos.le,mul_le_mul_of_nonneg_left H pi_pos.le]
theorem final_orbital (n:ℕ)(x:ℝ):
   (1+|x|)^n*exp (-π*|x|)≤(2*exp 1*n.factorial)*boltz x:=by
  have Y:0≤1+|x|:=by positivity
  have G:= (div_le_iff₀ (show 0<(n.factorial:ℝ) by exact_mod_cast n.factorial_pos)).mp (pow_div_factorial_le_exp (1+|x|) Y n)
  have C:cosh (x/2)≤exp (|x|/2):=by
    rw [cosh_eq];have M:exp (x/2)≤exp (|x|/2):=exp_le_exp.mpr (by linarith [le_abs_self x])
    have P:exp (-(x/2))≤exp (|x|/2):=exp_le_exp.mpr (by linarith [neg_le_abs x]);linarith
  unfold boltz;apply (le_mul_inv_iff₀ (by positivity)).mpr
  have T:(1+|x|)^n*exp (-π*|x|)*(2*cosh (x/2))≤(exp (1+|x|)*n.factorial)*exp (-π*|x|)*(2*exp (|x|/2)):=by gcongr
  apply T.trans
  have R:exp (1+|x|-π*|x|+|x|/2)≤exp 1:=by apply exp_le_exp.mpr;nlinarith only [mul_nonneg (show 0≤π-1.5 by linarith [pi_gt_three]) (abs_nonneg x)]
  have E:exp (1+|x|)*↑n.factorial*exp (-π*|x|)*(2*exp (|x|/2))=
      2*↑n.factorial*(exp (1+|x|)*exp (-π*|x|)*exp (|x|/2)):=by ring
  rw [E,←exp_add,←exp_add]
  rw [show 1+|x| + -π*|x|+|x|/2=1+|x|-π*|x|+|x|/2 by ring]
  nlinarith only [mul_le_mul_of_nonneg_right R (show 0≤(n.factorial:ℝ) by positivity)]
end AdS5CFT4.Localization.WallDamping
