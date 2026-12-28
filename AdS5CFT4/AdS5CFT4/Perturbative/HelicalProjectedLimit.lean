import AdS5CFT4.Perturbative.HelicalSourceHomogenization
import Mathlib.Analysis.Normed.Group.Tannery
/-! # Definite equal-spin quantum transfer limit versus the wound D3 string

No equivalence of ensembles is assumed. The actual normalized two-word
XXX matrix element is projected onto exactly L/2 down spins, expanded in
signed sampling moments, and compared with the classical string class
function. The intermediate noncommuting transfer blocks are controlled
by a summable bound independent of the number of sites. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HelicalTransfer.Projection
open Complex Polynomial Finset Filter XXX CircularCurve MagnonRep
open scoped BigOperators Topology Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
theorem bin_complex (j l k:ℕ):(((1-X:Polynomial ℂ)^j*(1+X)^l).coeff k)=((bin j l).coeff k:ℂ):=by
  change _=Complex.ofRealHom ((bin j l).coeff k)
  rw [←Polynomial.coeff_map];simp [bin]
def obs (a d:ℝ) (n k:ℕ):ℂ:=(scale a)^n*(projected (seq d) (rapidity a) 0 n k/
    ((n.choose k:ℂ)*(1/2:ℂ)^n))
def F (b:ℝ) (m:ℤ) (h k:ℕ):ℂ:=
  let a:=b/(length h);let d:=2*Real.pi*m/(length h);(curve (P a d) (Q a d) (length h)).coeff k
def micro (b:ℝ) (m:ℤ) (h:ℕ):ℂ:=
  obs (b/(length h)) (2*Real.pi*m/(length h)) (length h) (h+1)
theorem Lpos (h:ℕ):0<length h:=by unfold length;omega
theorem read_micro (b:ℝ) (m:ℤ) (h:ℕ) (S:scale (b/length h)≠0):
    micro b m h=∑k∈range (length h+1),F b m h k*(mom h k:ℂ):=by
  let n:=length h;let a:=b/(n:ℝ);let d:=2*Real.pi*m/(n:ℝ)
  have H:=congrArg (fun p:Polynomial ℂ=>p.coeff (h+1)) (source_identity (a:=a) S m (n:=n) (Lpos h).ne')
  change (C ((2*scale a)^n)*src (seq d) (rapidity a) 0 n).coeff (h+1)=(lifted (P a d) (Q a d) n).coeff (h+1) at H
  simp only [lifted,Polynomial.finsetSum_coeff,mul_assoc,coeff_C_mul,bin_complex,HelicalTransfer.coefficient] at H
  have M:(mass h:ℂ)≠0:=by exact_mod_cast (mass_pos h).ne'
  change (scale a)^n*(projected (seq d) (rapidity a) 0 n (h+1)/((mass h:ℂ)*(1/2:ℂ)^n))=_
  calc _=((2*scale a)^n*projected (seq d) (rapidity a) 0 n (h+1))/(mass h:ℂ):=by rw [mul_pow,div_pow];field_simp[M] <;>ring
       _=_:=by rw [H,Finset.sum_div];apply Finset.sum_congr rfl;intro k _;simp [F,mom,a,d,n,mul_div_assoc]
theorem Fzero (b:ℝ) (m:ℤ) (h:ℕ) (S:scale (b/length h)≠0):
    F b m h 0=expectation (b/length h) (2*Real.pi*m/length h) (length h):=by
  let n:=length h;let a:=b/(n:ℝ);let d:=2*Real.pi*m/(n:ℝ)
  change (curve (P a d) (Q a d) n).coeff 0=expectation a d n
  rw [coeff_zero_eq_eval_zero,eval_curve,zero_smul,add_zero,actual_weak a n (Lpos h).ne' m S]
  exact powers (mon a d) (roots a d).1 (roots a d).2 n
def major (b:ℝ) (k:ℕ):ℝ:=2*Real.exp b*((2*b)^k/k.factorial)
def err (b:ℝ) (m:ℤ) (h k:ℕ):ℂ:=if k=0 ∨ length h<k then 0 else F b m h k*(mom h k:ℂ)
theorem Ltop:Tendsto length atTop atTop:=tendsto_atTop.mpr fun b=>by
  filter_upwards [eventually_ge_atTop b] with h H;unfold length;omega
theorem eBound {b:ℝ} (B:0<b) (m:ℤ) (h k:ℕ):
    ‖err b m h k‖≤major b k*|mom h k|:=by
  unfold err;split
  · simp only [norm_zero];unfold major;positivity
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (summable_majorant B _ (Lpos h).ne' k) (abs_nonneg _)
theorem vanish_sum {b:ℝ} (B:0<b) (m:ℤ):Tendsto (fun h=>∑'k,err b m h k) atTop (𝓝 0):=by
  have J:Tendsto (fun h=>∑'k,err b m h k) atTop (𝓝 (∑'_:ℕ,(0:ℂ))):=by
    apply tendsto_tsum_of_dominated_convergence ((Real.summable_pow_div_factorial (2*b)).mul_left (2*Real.exp b))
    · intro k;cases k with
      | zero=>simp [err]
      | succ k=>
        apply squeeze_zero_norm (fun h=>eBound B m h (k+1))
        simpa using ((vanishes k).abs.const_mul (major b (k+1)))
    · apply Eventually.of_forall;intro h k;by_cases K:k≤length h
      · exact (eBound B m h k).trans ((mul_le_mul_of_nonneg_left (abs_bound h k K) (show 0≤major b k by unfold major;positivity)).trans_eq (mul_one _))
      · simp [err,show length h<k by omega];positivity
  simpa using J
theorem actual_half_filled {b:ℝ} (B:0<b) (m:ℤ):
    Tendsto (micro b m) atTop (𝓝 ((2:ℂ)*Real.cos (energy b (2*Real.pi*m)))):=by
  have A:Tendsto (fun h=>b/(length h:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop ((show Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop).comp Ltop)
  have J:=((continuum B m).comp Ltop).add (vanish_sum B m);rw [add_zero] at J
  apply J.congr';filter_upwards [A.eventually_lt_const Real.pi_pos] with h H
  have S:scale (b/(length h:ℝ))≠0:=by
    have L:0<(length h:ℝ):=by exact_mod_cast Lpos h
    unfold scale;apply mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi (by positivity) H).ne'
  have outside (k:ℕ) (K:k∉range (length h+1)):err b m h k=0:=by
    have T:k≥length h+1:=by simpa only [mem_range,not_lt] using K
    have M:length h<k:=by omega
    simp [err,M]
  rw [read_micro b m h S,tsum_eq_sum (s:=range (length h+1)) outside]
  change expectation _ _ _+_=_
  rw [←Fzero b m h S,Finset.sum_range_succ',Finset.sum_range_succ'];simp only [zero,Complex.ofReal_one,mul_one,err,true_or,ite_true,add_zero]
  suffices (∑k∈range (length h),err b m h (k+1))=∑k∈range (length h),F b m h (k+1)*(mom h (k+1):ℂ) by
    simp only [err] at this;linear_combination this
  apply Finset.sum_congr rfl;intro k K;have T:k+1≤length h:=mem_range.mp K;simp [err,not_lt.mpr T]
theorem physical_class_function {b:ℝ} (B:0<b) (m:ℤ):
    let c:ℂ:=2*Real.cos (energy b (2*Real.pi*m))
    Tendsto (micro b m) atTop (𝓝 c) ∧
    Tendsto (fun w:ℝ=>phase (quasi w m ((2*Real.pi/b)*w))+phase (-quasi w m ((2*Real.pi/b)*w))) atTop (𝓝 c):=
  ⟨actual_half_filled B m,(same_class_function B m).2⟩
end AdS5CFT4.Perturbative.HelicalTransfer.Projection
#print axioms AdS5CFT4.Perturbative.HelicalTransfer.Projection.physical_class_function
