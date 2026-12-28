import AdS5CFT4.Perturbative.CoherentXXXRow
import AdS5CFT4.Perturbative.CircularQuasimomentum
/-! # Exact finite-chain Floquet polynomial and both transfer eigenphases

All normalizations multiply the actual XXX transfer, not its classical
limit. The same two-root formula is valid at repeated auxiliary eigenvalues
and was obtained from the two-dimensional matrix identity rather than from
an assumed diagonal basis. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HelicalTransfer
open Complex Matrix XXX CircularCurve Real
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
def mid (a d:ℝ):ℝ:=Real.cos a*Real.cos d
def gap (a d:ℝ):ℝ:=Real.sqrt (1-mid a d^2)
def e (a d s:ℝ):ℂ:=(mid a d:ℂ)+I*s*gap a d
def mon (a d:ℝ):HMat:=half a*rot (-d)
theorem gap_identity (a d:ℝ):1-mid a d^2=Real.sin a^2+Real.cos a^2*Real.sin d^2:=by
  unfold mid;linear_combination -(Real.sin_sq_add_cos_sq a)-Real.cos a^2*Real.sin_sq_add_cos_sq d
theorem gap_sq (a d:ℝ):gap a d^2=1-mid a d^2:=Real.sq_sqrt (by rw [gap_identity];positivity)
theorem det_mon (a d:ℝ):(mon a d).det=1:=by
  have SC:(Real.sin a:ℂ)^2+(Real.cos a:ℂ)^2=1:=by exact_mod_cast Real.sin_sq_add_cos_sq a
  rw [mon,Matrix.det_mul];have A:(half a).det=1:=by
    simp [half,Matrix.det_fin_two];simp only [←Complex.ofReal_cos,←Complex.ofReal_sin];linear_combination SC-(Real.sin a:ℂ)^2*Complex.I_sq
  rw [A,one_mul];simpa [rot,Matrix.det_fin_two] using phase_inv d
theorem trace_mon (a d:ℝ):(mon a d).trace=2*mid a d:=by
  have E (u:ℝ):MagnonRep.phase u=(Real.cos u:ℂ)+(Real.sin u:ℂ)*I:=by
    simp only [MagnonRep.phase,Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos]
  simp [mon,Matrix.trace,Fin.sum_univ_two,rot,half,mid,E] <;>ring
theorem roots (a d:ℝ):e a d 1+e a d (-1)=(mon a d).trace ∧ e a d 1*e a d (-1)=(mon a d).det:=by
  have G:(gap a d:ℂ)^2=1-(mid a d:ℂ)^2:=by exact_mod_cast gap_sq a d
  rw [trace_mon,det_mon];constructor
  · simp [e];ring
  · simp [e];linear_combination G-(gap a d:ℂ)^2*Complex.I_sq
theorem cayley (A:HMat):A^2=A.trace • A-A.det • (1:HMat):=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.trace,Matrix.det_fin_two,Matrix.one_apply] <;>ring
theorem powers (A:HMat) {u v:ℂ} (p:u+v=A.trace) (q:u*v=A.det) (n:ℕ):
    (A^n).trace=u^n+v^n:=by
  induction n using Nat.twoStepInduction with
  | zero=>norm_num [Matrix.trace,Fin.sum_univ_two]
  | one=>simpa using p.symm
  | more n U V=>
    rw [pow_add A n 2,cayley,Matrix.mul_sub,mul_smul_comm,mul_smul_comm,Matrix.mul_one,
      ←pow_succ,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,←p,←q,U,V]
    ring
def expectation (a d:ℝ) (n:ℕ):ℂ:=(scale a)^n*∑x:Row n,∑y:Row n,conj (amplitude (seq d) 0 n x)*
    amplitude (seq d) 0 n y*transfer (rapidity a) n x y
theorem winding (n:ℕ) (N:n≠0) (m:ℤ):rot ((n:ℝ)*(2*π*m/n))=1:=by
  convert closedRot m using 2;field_simp
theorem actual_weak (a:ℝ) (n:ℕ) (N:n≠0) (m:ℤ) (A:scale a≠0):
    let d:=2*π*m/n
    expectation a d n=e a d 1^n+e a d (-1)^n:=by
  dsimp only;let d:ℝ:=2*π*m/n
  have T (Q:Aux ℂ):(idx Q).trace=Q.trace:=by
    change (∑i:Fin 2,Q (finTwoEquiv i) (finTwoEquiv i))=∑i:Bool,Q i i;exact finTwoEquiv.sum_comp (fun b:Bool=>Q b b)
  have H:expectation a d n=(measured a d 0 n).trace:=by
    rw [measured,Matrix.trace_smul,T,trace_symbol];rfl
  rw [H,telescope a d A 0 n];simp only [Nat.cast_zero,zero_mul,neg_zero,rot_zero,Nat.zero_add,one_mul,winding n N m,mul_one]
  have C:rot ((n:ℝ)*d)=1:=winding n N m
  rw [C,Matrix.mul_one];exact powers (mon a d) (roots a d).1 (roots a d).2 n
end AdS5CFT4.Perturbative.HelicalTransfer
#print axioms AdS5CFT4.Perturbative.HelicalTransfer.actual_weak
