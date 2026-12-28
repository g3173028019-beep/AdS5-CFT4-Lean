import AdS5CFT4.Perturbative.SO6TransferJet
import Mathlib.Analysis.Complex.Basic
/-! # Full periodic six-scalar one-loop Hamiltonian on actual cyclic color traces.
The local density 2I−2P+K obtained upstream from the independent gauge
calculation is the readout of the actual logarithmic R derivative.
Prove every marked position and the wrap-around seam, including the
metric-contraction source ∑_r Tr(...Φ_r Φ_r...). This statement is
planar and does not assert nonplanar finite-rank trace-quotient
integrability. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SO6R
open Matrix Finset
open scoped BigOperators
set_option linter.unusedSimpArgs false
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def obs (M:F→Color ι ℂ) (w:Word):ℂ:=(chain M w).trace
def bondRead (M:F→Color ι ℂ) (u:Word) (p q:F) (v:Word):ℂ:=
  2*obs M (u++p::q::v)-2*obs M (u++q::p::v)+
      if p=q then ∑r:F,obs M (u++r::r::v) else 0
def markRead (M:F→Color ι ℂ) (u:Word) (p q:F) (v:Word):ℂ:=
  ((Cw M u*(crossing M p*derivativeMark M q))*Cw M v).trace
theorem word_read (M:F→Color ι ℂ) (u v:Word) (p q:F):
    ((Cw M u*(crossing M p*crossing M q))*Cw M v).trace=obs M (u++p::q::v):=by
  have D:Cw M (u++p::q::v)=(Cw M u*(crossing M p*crossing M q))*Cw M v:=by
    simp [Cw,chain,Matrix.mul_assoc]
  rw [←D]
  exact zero_trace M _ (by simp)
theorem read_open (M:F→Color ι ℂ) (u v:Word) (p q:F):
    3*obs M (u++p::q::v)-markRead M u p q v=bondRead M u p q v:=by
  have E:=congrArg (fun A:Strip ι ℂ=>((Cw M u*A)*Cw M v).trace) (marked_density M p q)
  by_cases H:p=q
  · simp only [H,if_true,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Matrix.mul_add,Matrix.add_mul,
      Finset.mul_sum,Finset.sum_mul,Matrix.trace_sum,word_read] at E
    simpa [H,markRead,bondRead,word_read] using E
  · simp only [H,if_false,Matrix.mul_zero,Matrix.zero_mul,Matrix.trace_zero,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,
      Matrix.mul_add,Matrix.add_mul,word_read] at E
    simpa [H,markRead,bondRead,word_read] using E
theorem rotate_obs (M:F→Color ι ℂ) (u v:Word):obs M (u++v)=obs M (v++u):=by
  unfold obs;rw [chain_append,chain_append,Matrix.trace_mul_comm]
theorem read_seam (M:F→Color ι ℂ) (u:Word) (f p:F):
    3*obs M (f::u++[p])-(derivativeMark M f*Cw M (u++[p])).trace=bondRead M [] p f u:=by
  have A:=read_open M [] u p f
  simp only [List.nil_append] at A
  have B:obs M (f::u++[p])=obs M (p::f::u):=rotate_obs M (f::u) [p]
  have C:(derivativeMark M f*Cw M (u++[p])).trace=markRead M [] p f u:=by
    unfold markRead Cw
    simp only [chain_append,chain,Matrix.one_mul,Matrix.mul_one,←Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (derivativeMark M f*chain (crossing M) u),Matrix.mul_assoc]
  rw [B,C,A]
def scanCircle (M:F→Color ι ℂ) (f:F) (u:Word) (p:F):Word→ℂ
  | []=>bondRead M [] p f u
  | q::v=>bondRead M (f::u) p q v+scanCircle M f (u++[p]) q v
def circleH (M:F→Color ι ℂ) (f p:F) (v:Word):ℂ:=bondRead M [] f p v+scanCircle M f [] p v
theorem walk (M:F→Color ι ℂ) (f:F) (u:Word) (p:F) (v:Word):
    (derivativeMark M f*Cw M (u++p::v)).trace+
       ((Cw M (f::u)*crossing M p)*normJet M v).trace+
       scanCircle M f u p v=
      3*((v.length:ℂ)+1)*obs M ((f::u)++p::v):=by
  induction v generalizing u p with
  | nil=>
    have H:=read_seam M u f p
    simp only [List.nil_append,List.length_nil,Nat.cast_zero,zero_add,one_mul,normJet,
      Matrix.mul_zero,Matrix.trace_zero,add_zero,scanCircle,List.cons_append] at *
    linear_combination -H
  | cons q v IH=>
    change _+((Cw M (f::u)*crossing M p)*(derivativeMark M q*Cw M v+crossing M q*normJet M v)).trace+
      (bondRead M (f::u) p q v+scanCircle M f (u++[p]) q v)=_
    rw [Matrix.mul_add,Matrix.trace_add]
    have A:=read_open M (f::u) v p q
    unfold markRead at A
    simp only [Matrix.mul_assoc] at A ⊢
    have B:=IH (u++[p]) q
    have C:Cw M (f::(u++[p]))=Cw M (f::u)*crossing M p:=by
      change Cw M ((f::u)++[p])=_
      simp [Cw,chain,Matrix.mul_assoc]
    rw [C] at B
    simp only [Matrix.mul_assoc,List.append_assoc,List.cons_append,List.nil_append] at B A ⊢
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linear_combination B-A
theorem cyclic_jet (M:F→Color ι ℂ) (f p:F) (v:Word):
    (normJet M (f::p::v)).trace+circleH M f p v=3*((v.length:ℂ)+2)*obs M (f::p::v):=by
  unfold circleH
  change (derivativeMark M f*Cw M (p::v)+crossing M f*(derivativeMark M p*Cw M v+crossing M p*normJet M v)).trace+
      (bondRead M [] f p v+scanCircle M f [] p v)=_
  rw [Matrix.mul_add,Matrix.trace_add,Matrix.trace_add]
  have A:=read_open M [] v f p
  have B:=walk M f [] p v
  simp only [markRead,Cw,chain,List.nil_append,Matrix.one_mul,List.cons_append,Matrix.mul_assoc] at A B ⊢
  linear_combination B-A
theorem actual_transfer_planar (M:F→Color ι ℂ) (n:ℕ) (x:Row (n+2)):
    circleH M x.1 x.2.1 (rowWord n x.2.2)=3*((n:ℂ)+2)*obs M (rowWord (n+2) x)-
      (∑y:Row (n+2),transferDerivative (n+2) x y*obs M (rowWord (n+2) y))/(2:ℂ)^(n+1):=by
  have H:=derivative_readout M (n+2) x
  change (∑y:Row (n+2),transferDerivative (n+2) x y*obs M (rowWord (n+2) y))=
    (jet M (x.1::x.2.1::rowWord n x.2.2)).trace at H
  rw [jet_factor,Matrix.trace_smul,smul_eq_mul] at H
  simp only [List.length_cons,length_rowWord] at H
  rw [H,mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]
  have A:=cyclic_jet M x.1 x.2.1 (rowWord n x.2.2)
  simp only [length_rowWord] at A
  simp only [rowWord]
  linear_combination A
end AdS5CFT4.Perturbative.SO6R
#print axioms AdS5CFT4.Perturbative.SO6R.actual_transfer_planar
