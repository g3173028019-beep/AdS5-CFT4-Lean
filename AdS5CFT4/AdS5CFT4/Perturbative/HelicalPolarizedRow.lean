import AdS5CFT4.Perturbative.HelicalChargeProjection
import AdS5CFT4.Perturbative.CoherentHelixPolynomial
/-! # Reconstructed source insertion from the literal charge-conserving transfer
For real r, weight each occupied site in bra and ket by r. Nonzero transfer
matrix elements have equal occupation; consequently the source variable is
y=r², and the auxiliary row still telescopes at any winding. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HelicalTransfer
open Complex Matrix XXX CircularString CircularCurve MagnonRep Polynomial
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
def weighted (r:ℝ) (f:ℕ→Spin) (j:ℕ):Spin:=fun p=>(r:ℂ)^(bit p)*f j p
theorem amp_weight (r:ℝ) (f:ℕ→Spin) (j n:ℕ) (s:Row n):
    amplitude (weighted r f) j n s=(r:ℂ)^(number n s)*amplitude f j n s:=by
  induction n generalizing j with
  | zero=>simp [amplitude,number]
  | succ n H=>simp only [amplitude,weighted,number,H,pow_add];ring
theorem eval_source (r:ℝ) (f:ℕ→Spin) (u:ℂ) (j n:ℕ):
    (src f u j n).eval ((r:ℂ)^2)=(symbol (weighted r f) u j n).trace:=by
  rw [trace_symbol];simp only [src,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,amp_weight,map_mul,map_pow,Complex.conj_ofReal]
  apply Finset.sum_congr rfl;intro x _;apply Finset.sum_congr rfl;intro y _
  by_cases H:number n x=number n y
  · rw [H,←pow_mul];ring
  · simp [transfer_number n x y H]
def K (u r:ℂ):HMat:= (1/2:ℂ) • !![u*(1+r^2)+1,r;r,u*(1+r^2)+r^2]
theorem polar_site (u:ℂ) (r θ:ℝ):
    idx (site (weighted r (fun _=>helix θ) 0) u)=rot (-θ)*K u r*rot θ:=by
  have c (i j:Fin 2):idx (site (weighted r (fun _=>helix θ) 0) u) i j=
    site (weighted r (fun _=>helix θ) 0) u (finTwoEquiv i) (finTwoEquiv j):=rfl
  have P:=phase_inv θ
  ext i j;simp only [c,raw];fin_cases i <;>fin_cases j <;>
    simp [weighted,bit,helix,rot,K,finTwoEquiv,Matrix.mul_fin_two,phase_conj,neg_neg] <;>
    ring_nf <;>simp only [rr] <;>ring_nf <;>
    first | ring | linear_combination ((r:ℂ)^2*u/2+u/2+1/2)*P | linear_combination ((r:ℂ)^2*u/2+u/2+(r:ℂ)^2/2)*P 
theorem polar_product (u:ℂ) (r d:ℝ) (j n:ℕ):
    idx (symbol (weighted r (seq d)) u j n)=rot (-((j:ℝ)*d))*(K u r*rot (-d))^n*rot (((j+n:ℕ):ℝ)*d):=by
  induction n generalizing j with
  | zero=>simp [HelicalTransfer.zero,rot_mul,rot_zero]
  | succ n H=>
    have E:weighted r (seq d) j=weighted r (fun _=>helix ((j:ℝ)*d)) 0:=by funext p; simp only [weighted,seq]
    rw [next,map_mul,E,polar_site,H,pow_succ']
    have p:rot ((j:ℝ)*d)*rot (-(((j+1:ℕ):ℝ)*d))=rot (-d):=by rw [rot_mul];congr 1;push_cast;ring
    rw [show j+(n+1)=j+1+n by omega]
    simpa only [Matrix.mul_assoc] using congrArg (fun Q:HMat=>rot (-((j:ℝ)*d))*K u r*Q*(K u r*rot (-d))^n*rot (((j+1+n:ℕ):ℝ)*d)) p
theorem physical_source (u:ℂ) (r:ℝ) (n:ℕ) (N:n≠0) (m:ℤ):
    let d:=2*Real.pi*m/n
    (src (seq d) u 0 n).eval ((r:ℂ)^2)=((K u (r:ℂ)*rot (-d))^n).trace:=by
  dsimp only;let d:ℝ:=2*Real.pi*m/n
  have T (M:Aux ℂ):(idx M).trace=M.trace:=by
    change (∑i:Fin 2,M (finTwoEquiv i) (finTwoEquiv i))=∑i:Bool,M i i;exact finTwoEquiv.sum_comp (fun b:Bool=>M b b)
  rw [eval_source,←T,polar_product];simp only [Nat.cast_zero,zero_mul,neg_zero,rot_zero,Nat.zero_add,one_mul]
  rw [show rot ((n:ℝ)*d)=1 from winding n N m,Matrix.mul_one]
end AdS5CFT4.Perturbative.HelicalTransfer
#print axioms AdS5CFT4.Perturbative.HelicalTransfer.physical_source
