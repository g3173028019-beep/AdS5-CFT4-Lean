import AdS5CFT4.Perturbative.SO6TransferColor
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
/-! # Actual polynomial first jet of the full six-colour transfer row.
The regular R(0)=2P normalization is retained; every single mark is
the true derivative 2I+P−K. The generic product-coefficient rule is
the same one used by the XXX construction, now applied to literal
six-mode ribbon matrices. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SO6R
open Matrix Polynomial
open scoped BigOperators
set_option linter.unusedSimpArgs false
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def Cw (M:F→Color ι ℂ):Word→Strip ι ℂ:=chain (crossing M)
def scaledCw (M:F→Color ι ℂ):Word→Strip ι ℂ:=chain (fun p=>(2:ℂ) • crossing M p)
def jet (M:F→Color ι ℂ):Word→Strip ι ℂ
  | []=>0
  | p::v=>derivativeMark M p*scaledCw M v+((2:ℂ) • crossing M p)*jet M v
def normJet (M:F→Color ι ℂ):Word→Strip ι ℂ
  | []=>0
  | p::v=>derivativeMark M p*Cw M v+crossing M p*normJet M v
theorem scaledCw_factor (M:F→Color ι ℂ) (v:Word):
    scaledCw M v=((2:ℂ)^v.length) • Cw M v:=by
  induction v with
  | nil=>simp [scaledCw,Cw,chain]
  | cons p v H=>
    change (2:ℂ) • crossing M p*scaledCw M v=((2:ℂ)^(v.length+1)) • (crossing M p*Cw M v)
    rw [H,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_succ,mul_comm 2]
theorem jet_factor (M:F→Color ι ℂ) (p:F) (v:Word):
    jet M (p::v)=((2:ℂ)^v.length) • normJet M (p::v):=by
  induction v generalizing p with
  | nil=>simp [jet,normJet,Cw,scaledCw,chain]
  | cons q v H=>
    change derivativeMark M p*scaledCw M (q::v)+((2:ℂ) • crossing M p)*jet M (q::v)=
      ((2:ℂ)^(v.length+1)) • (derivativeMark M p*Cw M (q::v)+crossing M p*normJet M (q::v))
    rw [scaledCw_factor,H,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      smul_add,pow_succ,mul_comm 2]
    simp only [List.length_cons,pow_succ]
def coefficient {s t:Type*} (A:Matrix s t (Polynomial ℂ)) (d:ℕ):Matrix s t ℂ:=fun i j=>(A i j).coeff d
theorem coeff_first_mul {k l m:Type*} [Fintype l] (A:Matrix k l (Polynomial ℂ)) (B:Matrix l m (Polynomial ℂ)):
    coefficient (A*B) 1=coefficient A 1*coefficient B 0+coefficient A 0*coefficient B 1:=by
  ext i j
  simp [coefficient,Matrix.mul_apply,Polynomial.finsetSum_coeff,Polynomial.mul_coeff_one,
    Finset.sum_add_distrib,Matrix.add_apply,add_comm]
theorem coeff_zero_mul {k l m:Type*} [Fintype l] (A:Matrix k l (Polynomial ℂ)) (B:Matrix l m (Polynomial ℂ)):
    coefficient (A*B) 0=coefficient A 0*coefficient B 0:=by
  ext i j
  simp [coefficient,Matrix.mul_apply,Polynomial.finsetSum_coeff]
def CL (M:F→Color ι ℂ) (p:F):Color ι (Polynomial ℂ):=(M p).map Polynomial.C
theorem crossing_CL (M:F→Color ι ℂ) (p:F):crossing (CL M) p=(crossing M p).map Polynomial.C:=by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases H:b=p <;>simp [crossing,CL,H]
theorem id_CL (M:F→Color ι ℂ) (p:F):idMark (CL M) p=(idMark M p).map Polynomial.C:=by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases H:a=b <;>simp [idMark,CL,H,Matrix.kronecker_apply,Matrix.one_apply]
theorem trace_CL (M:F→Color ι ℂ) (p:F):traceMark (CL M) p=(traceMark M p).map Polynomial.C:=by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases H:a=p <;>simp [traceMark,CL,H]
theorem normal_jet (M:F→Color ι ℂ) (p:F):
    coefficient (colorV (CL M) Polynomial.X p) 0=(2:ℂ) • crossing M p:=by
  rw [colorV_deform,crossing_CL,id_CL,trace_CL]
  ext a b
  simp [coefficient,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul,Polynomial.mul_coeff_zero]
theorem marked_jet (M:F→Color ι ℂ) (p:F):
    coefficient (colorV (CL M) Polynomial.X p) 1=derivativeMark M p:=by
  rw [colorV_deform,crossing_CL,id_CL,trace_CL]
  ext a b
  simp [coefficient,derivativeMark,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul,
    Polynomial.mul_coeff_one,Polynomial.mul_coeff_zero]
theorem chain_jet (M:F→Color ι ℂ) (v:Word):
    coefficient (chain (colorV (CL M) Polynomial.X) v) 0=scaledCw M v ∧
    coefficient (chain (colorV (CL M) Polynomial.X) v) 1=jet M v:=by
  induction v with
  | nil=>constructor <;>ext i j <;>by_cases H:i=j <;>simp [coefficient,chain,jet,scaledCw,Matrix.one_apply,H,Polynomial.coeff_one]
  | cons p v H=>simp only [chain,jet,scaledCw,coeff_zero_mul,coeff_first_mul,H.1,H.2,normal_jet,marked_jet,and_self]
theorem constant_color_word (M:F→Color ι ℂ) (v:Word):chain (CL M) v=(chain M v).map Polynomial.C:=by
  induction v with
  | nil=>simp [chain]
  | cons p v H=>rw [chain,chain,H,Matrix.map_mul];rfl
def transferDerivative (n:ℕ):Matrix (Row n) (Row n) ℂ:=fun x y=>((transfer (Polynomial.X:Polynomial ℂ) n x y).derivative).eval 0
theorem derivative_readout (M:F→Color ι ℂ) (n:ℕ) (x:Row n):
    (∑y:Row n,transferDerivative n x y*(chain M (rowWord n y)).trace)=(jet M (rowWord n x)).trace:=by
  have H:=congrArg (fun p:Polynomial ℂ=>p.coeff 1) (row_observable (CL M) Polynomial.X n x)
  have E (A:Strip ι (Polynomial ℂ)):A.trace.coeff 1=(coefficient A 1).trace:=by
    simp [Matrix.trace,Matrix.diag_apply,coefficient,Polynomial.finsetSum_coeff]
  rw [E,(chain_jet M _).2] at H
  simp only [Polynomial.finsetSum_coeff,constant_color_word,←AddMonoidHom.map_trace,Polynomial.coeff_mul_C] at H
  simpa [transferDerivative,←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative] using H.symm
theorem transfer_zero_on_traces (M:F→Color ι ℂ) (n:ℕ) (x:Row (n+1)):
    (∑y:Row (n+1),transfer (0:ℂ) (n+1) x y*(chain M (rowWord (n+1) y)).trace)=
      2^(n+1)*(chain M (rowWord (n+1) x)).trace:=by
  rw [←row_observable]
  have H:colorV M 0=fun p=>(2:ℂ) • crossing M p:=by funext p;simp [colorV_deform]
  rw [H]
  change (scaledCw M (rowWord (n+1) x)).trace=_
  rw [scaledCw_factor,Matrix.trace_smul]
  simp only [smul_eq_mul,length_rowWord]
  congr 1
  exact zero_trace M _ (by simp [rowWord])
end AdS5CFT4.Perturbative.SO6R
#print axioms AdS5CFT4.Perturbative.SO6R.derivative_readout
