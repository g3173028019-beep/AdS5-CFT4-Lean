import AdS5CFT4.Perturbative.HelicalFixedChargeCurve
import Mathlib.Data.Nat.Choose.Bounds
import AdS5CFT4.Perturbative.TransferSpectralJet
/-! # A summable bound for charge-polarized transfer coefficients
The norm is the **matrix induced infinity norm**, so powers are bounded
submultiplicatively without an extraneous dimension factor at each site. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HelicalTransfer.Projection
open Complex Matrix Polynomial XXX CircularCurve MagnonRep Finset
open scoped BigOperators Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
abbrev PM:=Matrix (Fin 2) (Fin 2) (Polynomial ℂ)
def P (a d:ℝ):HMat:=half a*rot (-d)
def Q (a d:ℝ):HMat:=((I*(Real.sin a:ℂ)) • (!![(1:ℂ),1;-1,-1]:HMat))*rot (-d)
def mark (A B:HMat):PM:=A.map C+(Polynomial.X:Polynomial ℂ) • B.map C
def block (A B:HMat) (n k:ℕ):HMat:=XXX.coefficient ((mark A B)^n) k
def curve (A B:HMat) (n:ℕ):Polynomial ℂ:=((mark A B)^n).trace
theorem tr_coeff (A B:HMat) (n k:ℕ):(curve A B n).coeff k=(block A B n k).trace:=by
  simp [curve,block,XXX.coefficient,Matrix.trace,Polynomial.finsetSum_coeff]
theorem block0 (A B:HMat) (k:ℕ):block A B 0 k=if k=0 then 1 else 0:=by
  ext i j;by_cases h:k=0 <;>by_cases v:i=j <;>simp [block,XXX.coefficient,h,v,Matrix.one_apply,Polynomial.coeff_one,Ne.symm]
theorem split_power (A B:HMat) (n:ℕ):(mark A B)^(n+1)=A.map C*(mark A B)^n+(Polynomial.X:Polynomial ℂ) • (B.map C*(mark A B)^n):=by
  rw [pow_succ'];change (A.map C+(Polynomial.X:Polynomial ℂ) • B.map C)*(mark A B)^n=_;rw [Matrix.add_mul,smul_mul_assoc]
theorem zero_mark (A B:HMat) (n:ℕ):block A B (n+1) 0=A*block A B n 0:=by
  ext i j;simp only [block,XXX.coefficient,Matrix.of_apply,split_power,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,coeff_add,coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_X,zero_mul,Polynomial.eval_finsetSum,Polynomial.eval_C,add_zero,Matrix.mul_apply,Polynomial.finsetSum_coeff,Matrix.map_apply,coeff_C_mul]
theorem succ_mark (A B:HMat) (n k:ℕ):block A B (n+1) (k+1)=A*block A B n (k+1)+B*block A B n k:=by
  ext i j;simp only [block,XXX.coefficient,Matrix.of_apply,split_power,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,coeff_add,coeff_X_mul,Matrix.mul_apply,Polynomial.finsetSum_coeff,Matrix.map_apply,coeff_C_mul]
theorem row_le (A:HMat) {M:ℝ} (N:0≤M) (H:∀i,∑j,‖A i j‖≤M):‖A‖≤M:=by
  let b:NNReal:=⟨M,N⟩
  rw [Matrix.linfty_opNorm_def];change (Finset.univ.sup (fun i:Fin 2=>∑j:Fin 2,‖A i j‖₊))≤b
  apply Finset.sup_le;intro i _;exact_mod_cast H i
theorem phase_length (t:ℝ):‖phase t‖=1:=by simp [phase,Complex.norm_exp,Complex.mul_re]
theorem rot_bound (d:ℝ):‖rot d‖≤1:=by
  apply row_le _ zero_le_one;intro i;fin_cases i <;>simp [rot,Fin.sum_univ_two,phase_length]
theorem step_bound {a:ℝ} (D:0≤a) (d:ℝ):‖P a d‖≤1+a ∧ ‖Q a d‖≤2*a:=by
  have SA:|Real.sin a|≤a:=by simpa [abs_of_nonneg D] using (Real.abs_sin_le_abs (x:=a))
  have SC:|Real.cos a|≤1:=abs_le.mpr ⟨Real.neg_one_le_cos a,Real.cos_le_one a⟩
  have H:‖half a‖≤1+a:=by
    apply row_le _ (by positivity);intro i;fin_cases i <;>simp [half,Fin.sum_univ_two,Complex.norm_real,Complex.norm_mul,Real.norm_eq_abs] <;>simp only [←Complex.ofReal_sin,←Complex.ofReal_cos,Complex.norm_real,Real.norm_eq_abs] <;>linarith
  have T:‖(!![(1:ℂ),1;-1,-1]:HMat)‖≤2:=by apply row_le _ (by norm_num);intro i;fin_cases i <;>norm_num [Fin.sum_univ_two]
  refine ⟨(norm_mul_le _ _).trans ?_,(norm_mul_le _ _).trans ?_⟩
  · exact (mul_le_mul H (rot_bound _) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  · rw [norm_smul,Complex.norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    nlinarith [mul_le_mul SA T (norm_nonneg _) D,rot_bound (-d),mul_le_mul (mul_le_mul SA T (norm_nonneg _) D) (rot_bound (-d)) (norm_nonneg _) (by positivity)]
theorem mark_bound {A B:HMat} {r s:ℝ} (R:1≤r) (S:0≤s) (HA:‖A‖≤r) (HB:‖B‖≤s) (n k:ℕ):
    ‖block A B n k‖≤(n.choose k:ℝ)*r^n*s^k:=by
  induction n generalizing k with
  | zero=>cases k with
    | zero=>simpa [block0] using row_le (1:HMat) zero_le_one (fun i=>by simp [Matrix.one_apply])
    | succ k=>simp [block0]
  | succ n J=>cases k with
    | zero=>
      rw [zero_mark];calc _≤‖A‖*‖block A B n 0‖:=norm_mul_le _ _
                          _≤r*((n.choose 0:ℝ)*r^n*s^0):=mul_le_mul HA (J 0) (norm_nonneg _) (by linarith)
                          _=_:=by simp [pow_succ'] <;>ring
    | succ k=>
      rw [succ_mark];have A0:0≤r:=by linarith
      calc _≤‖A‖*‖block A B n (k+1)‖+‖B‖*‖block A B n k‖:=(norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
           _≤r*((n.choose (k+1):ℝ)*r^n*s^(k+1))+s*((n.choose k:ℝ)*r^n*s^k):=add_le_add (mul_le_mul HA (J _) (norm_nonneg _) A0) (mul_le_mul HB (J _) (norm_nonneg _) S)
           _≤_:=by rw [Nat.choose_succ_succ,Nat.cast_add,pow_succ r,pow_succ s];nlinarith [mul_nonneg (show 0≤(n.choose k:ℝ)*r^n*s^k*s by positivity) (sub_nonneg.mpr R)]
theorem trace_bound (A:HMat):‖A.trace‖≤2*‖A‖:=by
  simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply]
  linarith [norm_add_le (A 0 0) (A 1 1),Matrix.norm_apply_le_linfty_opNorm A 0 0,Matrix.norm_apply_le_linfty_opNorm A 1 1]
theorem summable_majorant {β:ℝ} (A:0<β) (d:ℝ) {n:ℕ} (N:n≠0) (k:ℕ):
    ‖(curve (P (β/n) d) (Q (β/n) d) n).coeff k‖≤2*Real.exp β*((2*β)^k/k.factorial):=by
  have n0:(n:ℝ)≠0:=by exact_mod_cast N
  have F:=step_bound (show 0≤β/(n:ℝ) by positivity) d
  rw [tr_coeff];apply (trace_bound _).trans;apply (mul_le_mul_of_nonneg_left (mark_bound (by linarith [show 0≤β/(n:ℝ) by positivity]) (by positivity) F.1 F.2 _ _) (by norm_num:0≤(2:ℝ))).trans
  have Z:(n.choose k:ℝ)≤(n:ℝ)^k/k.factorial:=Nat.choose_le_pow_div _ _
  have E:(1+β/n)^n≤Real.exp β:=Real.one_add_div_pow_le_exp (by linarith [show 0≤(n:ℝ) by positivity])
  calc _≤2*((n:ℝ)^k/k.factorial*Real.exp β*(2*(β/n))^k):=by gcongr
       _=_:=by rw [show 2*(β/n)=2*β/(n:ℝ) by ring,div_pow];field_simp [n0] <;>ring
end AdS5CFT4.Perturbative.HelicalTransfer.Projection
#print axioms AdS5CFT4.Perturbative.HelicalTransfer.Projection.summable_majorant
