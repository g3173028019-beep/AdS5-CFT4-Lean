import AdS5CFT4.Perturbative.TransferRTT
import AdS5CFT4.Perturbative.CircularSUFrame
import Mathlib.LinearAlgebra.Matrix.Reindex
/-! # Direct coherent matrix elements of the actual finite quantum transfer

Do not replace the two-channel R matrix by classical spins before contracting.
We sum both incoming and outgoing physical words of the same periodic SU(2)
chain. Only then does the effective auxiliary projector emerge. This is a
matrix element in a tensor-product texture, not an eigenvalue. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HelicalTransfer
open Complex Matrix XXX CircularCurve MagnonRep CircularString
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
abbrev Spin:=Bool→ℂ
abbrev HMat:=CircularCurve.Mat
def amplitude (f:ℕ→Spin) (j:ℕ): (n:ℕ)→Row n→ℂ
  | 0,_=>1
  | n+1,x=>f j x.1*amplitude f (j+1) n x.2
def symbol (f:ℕ→Spin) (u:ℂ) (j n:ℕ):Aux ℂ:=
  ∑x:Row n,∑y:Row n,(conj (amplitude f j n x)*amplitude f j n y) • monoAt u n x y
def site (ψ:Spin) (u:ℂ):Aux ℂ:=∑p:Bool,∑q:Bool,(conj (ψ p)*ψ q) • vertex u p q
theorem zero (f:ℕ→Spin) (u:ℂ) (j:ℕ):symbol f u j 0=1:=by
  change (∑x:Unit,∑y:Unit,(conj (1:ℂ)*1) • (1:Aux ℂ))=1;simp
theorem next (f:ℕ→Spin) (u:ℂ) (j n:ℕ):
    symbol f u j (n+1)=site (f j) u*symbol f u (j+1) n:=by
  change (∑x:Bool×Row n,∑y:Bool×Row n, (conj (f j x.1*amplitude f (j+1) n x.2)*
    (f j y.1*amplitude f (j+1) n y.2)) • (vertex u x.1 y.1*monoAt u n x.2 y.2))=_
  simp only [Fintype.sum_prod_type,site,symbol]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [map_mul,smul_mul_assoc,mul_smul_comm,smul_smul]
  apply Finset.sum_congr rfl;intro p _;rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro q _;apply Finset.sum_congr rfl;intro x _
  apply Finset.sum_congr rfl;intro y _;congr 1;ring
theorem trace_symbol (f:ℕ→Spin) (u:ℂ) (j n:ℕ):
    (symbol f u j n).trace=∑x:Row n,∑y:Row n,conj (amplitude f j n x)*amplitude f j n y * transfer u n x y:=by
  simp [symbol,transfer,smul_eq_mul]
def idx:Aux ℂ≃ₐ[ℂ]HMat:=Matrix.reindexAlgEquiv ℂ ℂ finTwoEquiv.symm
def helix (θ:ℝ):Spin:=fun p=>if p then (rad:ℂ)*phase θ else (rad:ℂ)*phase (-θ)
def seq (δ:ℝ) (j:ℕ):Spin:=helix ((j:ℝ)*δ)
def half (a:ℝ):HMat:=!![(Real.cos a:ℂ),I*Real.sin a;I*Real.sin a,(Real.cos a:ℂ)]
def scale (a:ℝ):ℂ:=2*I*Real.sin a
def rapidity (a:ℝ):ℂ:=((Real.cos a:ℂ)-I*Real.sin a)/scale a
theorem raw (ψ:Spin) (u:ℂ) (p q:Bool):
    site ψ u p q=(if p=q then u*(conj (ψ false)*ψ false+conj (ψ true)*ψ true) else 0)+ψ p*conj (ψ q):=by
  cases p <;>cases q <;>simp [site,vertex,Matrix.sum_apply,Fintype.sum_bool] <;>ring
theorem mass (θ:ℝ):conj (helix θ false)*helix θ false+conj (helix θ true)*helix θ true=1:=by
  have E:=phase_inv θ
  simp [helix,map_mul,Complex.conj_ofReal,phase_conj,neg_neg]
  calc _=(phase (-θ)*phase θ)*(2*(rad:ℂ)^2):=by ring
       _=1:=by rw [E,rr];norm_num
theorem contracted (a θ:ℝ) (A:scale a≠0):
    scale a • idx (site (helix θ) (rapidity a))=rot (-θ)*half a*rot θ:=by
  have c (i j:Fin 2):idx (site (helix θ) (rapidity a)) i j=site (helix θ) (rapidity a) (finTwoEquiv i) (finTwoEquiv j):=rfl
  have P:=phase_inv θ
  ext i j;simp only [Matrix.smul_apply,c,raw,mass,mul_one];fin_cases i <;>fin_cases j <;>
    simp [finTwoEquiv,helix,half,rot,Matrix.mul_fin_two,phase_conj,rapidity,neg_neg] <;>
    field_simp [A] <;>unfold scale <;>ring_nf <;>
    simp only [rr,←Complex.ofReal_sin,←Complex.ofReal_cos] <;>first | (solve | ring) | linear_combination (I*(Real.sin a:ℂ)-(Real.cos a:ℂ))*P
def measured (a δ:ℝ) (j n:ℕ):HMat:=(scale a)^n • idx (symbol (seq δ) (rapidity a) j n)
theorem telescope (a δ:ℝ) (A:scale a≠0) (j n:ℕ):
    measured a δ j n=rot (-((j:ℝ)*δ))*(half a*rot (-δ))^n*rot (((j+n:ℕ):ℝ)*δ):=by
  induction n generalizing j with
  | zero=>simp [measured,zero,rot_mul,rot_zero]
  | succ n I=>
    have H:measured a δ j (n+1)=(scale a • idx (site (seq δ j) (rapidity a)))*measured a δ (j+1) n:=by
      simp [measured,next,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ',mul_comm (scale a)]
    rw [H,seq,contracted a _ A,I,pow_succ']
    have p:rot ((j:ℝ)*δ)*rot (-(((j+1:ℕ):ℝ)*δ))=rot (-δ):=by rw [rot_mul];congr 1;push_cast;ring
    rw [show j+(n+1)=j+1+n by omega]
    simpa only [Matrix.mul_assoc] using congrArg (fun Q:HMat=>rot (-((j:ℝ)*δ))*half a*Q*(half a*rot (-δ))^n*rot (((j+1+n:ℕ):ℝ)*δ)) p
end AdS5CFT4.Perturbative.HelicalTransfer
#print axioms AdS5CFT4.Perturbative.HelicalTransfer.telescope
