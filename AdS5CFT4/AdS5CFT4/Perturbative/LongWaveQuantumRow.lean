import AdS5CFT4.Perturbative.LongWaveEuler
import AdS5CFT4.Perturbative.CoherentXXXRow
import AdS5CFT4.Perturbative.SpinBlochBond
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Matrix.Normed
/-! # The full ordered weak monodromy for an arbitrary CP¹ texture
The spectral scaling is b=2iβ/L, u=b⁻¹−1/2. Each local expectation in the
original quantum R(u)=u+P is exactly 1+iβ(2ψψ†−1)/L. Over a nonuniform
texture these projectors need not commute. The entire row, not its first
derivative or energy alone, converges to ordered Landau–Lifshitz transport.
This is a coherent matrix element and not an assumed fixed-charge eigenstate. -/
noncomputable section
namespace AdS5CFT4.Perturbative.LongWave.Spectral
open Complex Matrix XXX HelicalTransfer Euler Filter StringLax.Ordered
open scoped ComplexConjugate Topology BigOperators Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
abbrev A:=Aux ℂ
def projector (u:Spinor):A:=fun i j=>u i*conj (u j)
def spin (u:Spinor):A:=(2:ℂ) • projector u-1
def localK (β:ℝ) (u:Spinor):A:=(I*(β:ℂ)) • spin u
def b (β:ℝ) (n:ℕ):ℂ:=2*(I*(β:ℂ))*(h n:ℂ)
def uR (β:ℝ) (n:ℕ):ℂ:=(b β n)⁻¹-1/2
theorem normalized_site (β:ℝ) (n:ℕ) (u:Spinor) (U:mag u=1) (B:b β n≠0):
    b β n • HelicalTransfer.site u (uR β n)=1+h n • localK β u:=by
  have H:conj (u false)*u false+conj (u true)*u true=1:=by simpa [sip,Fintype.sum_bool,U,add_comm] using sip_self u
  ext p q
  by_cases P:p=q <;>simp [Matrix.smul_apply,raw,H,uR,P,localK,spin,projector,Matrix.one_apply,Complex.real_smul] <;>
    field_simp [B] <;>unfold b <;>ring
theorem idempotent (u:Spinor) (U:mag u=1):(projector u)^2=projector u:=by
  have H:conj (u false)*u false+conj (u true)*u true=1:=by simpa [sip,Fintype.sum_bool,U,add_comm] using sip_self u
  ext p q;simp [projector,pow_two,Matrix.mul_apply,Fintype.sum_bool];linear_combination (u p*conj (u q))*H
theorem hermitian (u:Spinor):(projector u).conjTranspose=projector u:=by ext i j;simp [projector,mul_comm]
theorem phase_invariant {c:ℂ} (C:c*conj c=1) (u:Spinor):spin (fun j=>c*u j)=spin u:=by
  have E:projector (fun j=>c*u j)=projector u:=by
    ext i j;simp [projector];linear_combination (u i*conj (u j))*C
  rw [spin,spin,E]
def rmult:A→L[ℝ]A→L[ℝ]A:=(ContinuousLinearMap.mul ℝ A).flip
def field (β:ℝ) (ψ:ℝ→Spinor) (x:ℝ):Op A:=rmult (localK β (ψ x))
theorem field_cont (β:ℝ) (ψ:ℝ→Spinor) (C:∀p,Continuous (fun x=>ψ x p)):Continuous (field β ψ):=by
  apply rmult.continuous.comp;apply continuous_matrix;intro i j
  change Continuous (fun x=>(I*(β:ℂ))*(2*(ψ x i*conj (ψ x j))-(1:A) i j));fun_prop
def rowprod (K:ℕ→A) (j:ℕ):ℕ→A
  | 0=>1
  | n+1=>K j*rowprod K (j+1) n
theorem last_site (K:ℕ→A) (j n:ℕ):rowprod K j (n+1)=rowprod K j n*K (j+n):=by
  induction n generalizing j with
  | zero=>simp [rowprod]
  | succ n J=>
    change K j*rowprod K (j+1) (n+1)=K j*rowprod K (j+1) n*K (j+(n+1))
    rw [J,Matrix.mul_assoc,show j+1+n=j+(n+1) by omega]
def step (β:ℝ) (ψ:ℝ→Spinor) (n i:ℕ):A:=1+h n • localK β (ψ (grid n i))
theorem quantum (β:ℝ) (ψ:ℝ→Spinor) (U:∀x,mag (ψ x)=1) (n:ℕ) (B:b β n≠0) (j k:ℕ):
    (b β n)^k • symbol (fun i=>ψ (grid n i)) (uR β n) j k=rowprod (step β ψ n) j k:=by
  induction k generalizing j with
  | zero=>simp [HelicalTransfer.zero,rowprod]
  | succ k J=>
    rw [next,pow_succ',←smul_smul,←mul_smul_comm,←smul_mul_assoc,J,normalized_site _ _ _ (U _) B];rfl
theorem ordered (β:ℝ) (ψ:ℝ→Spinor) (n j:ℕ):rowprod (step β ψ n) 0 j=march (field β ψ) 1 n j:=by
  induction j with
  | zero=>rfl
  | succ j J=>
    rw [last_site,J];simp only [step,zero_add,Matrix.mul_add,Matrix.mul_one,mul_smul_comm,march]
    rfl
def fullRow (β:ℝ) (ψ:ℝ→Spinor) (n:ℕ):A:=(b β n)^n • symbol (fun i=>ψ (grid n i)) (uR β n) 0 n
def llRow (β:ℝ) (ψ:ℝ→Spinor):A:=T (field β ψ) 1 1
theorem entire_row {β:ℝ} (Nh:β≠0) (ψ:ℝ→Spinor) (C:∀p,Continuous (fun x=>ψ x p)) (U:∀x,mag (ψ x)=1):
    Tendsto (fullRow β ψ) atTop (𝓝 (llRow β ψ)):=by
  apply (endpoint (field_cont β ψ C) (1:A)).congr'
  filter_upwards [eventually_gt_atTop 0] with n N
  have B:b β n≠0:=by unfold b h;push_cast;exact mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr Nh))) (inv_ne_zero (by exact_mod_cast N.ne'))
  rw [fullRow,quantum _ _ U n B,ordered]
def measuredRow (β:ℝ) (ψ:ℝ→Spinor) (n:ℕ):ℂ:=(b β n)^n * ∑x:Row n,∑y:Row n,
    conj (amplitude (fun i=>ψ (grid n i)) 0 n x)*amplitude (fun i=>ψ (grid n i)) 0 n y*transfer (uR β n) n x y
theorem measured_long_chain {β:ℝ} (Nh:β≠0) (ψ:ℝ→Spinor) (C:∀p,Continuous (fun x=>ψ x p)) (U:∀x,mag (ψ x)=1):
    Tendsto (measuredRow β ψ) atTop (𝓝 (llRow β ψ).trace):=by
  have Q:Continuous (fun x:A=>x.trace):=continuous_id.matrix_trace
  apply (Q.continuousAt.tendsto.comp (entire_row Nh ψ C U)).congr
  intro n;simp [fullRow,Matrix.trace_smul,trace_symbol,measuredRow]
end AdS5CFT4.Perturbative.LongWave.Spectral
#print axioms AdS5CFT4.Perturbative.LongWave.Spectral.measured_long_chain
