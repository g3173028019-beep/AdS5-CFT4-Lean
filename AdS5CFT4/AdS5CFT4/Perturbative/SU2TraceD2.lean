import AdS5CFT4.Perturbative.QuarticMixing
import AdS5CFT4.Perturbative.BMNTopology

/-! # True finite-rank differential action on the three quadratic traces

The stripped holomorphic D₂ vertex's cross term is a symmetric biderivation
on literal matrix-coordinate polynomials. Evaluating all six pairs of
quadratic traces fixes its action on arbitrary products and charges.
This is exact even before enforcing rank-two trace relations.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.SU2Trace
open Matrix BMN
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
abbrev Col := Pol ι ℂ

def QA : Col (ι:=ι) := obs [false,false]
def QB : Col (ι:=ι) := obs [false,true]
def QC : Col (ι:=ι) := obs [true,true]
def K : Col (ι:=ι) := blockFour-alternatingFour

def cross (p q:Col (ι:=ι)) : Col (ι:=ι) :=
  -(comm (letter false) (letter true)*
    (comm (grad false p) (grad true q)+comm (grad false q) (grad true p))).trace

theorem loop_prod (p q:Col (ι:=ι)) :
    oneLoop (p*q)=q*oneLoop p+p*oneLoop q+cross p q := by
  rw [oneLoop_product,cross];ring

theorem cross_swap (p q:Col (ι:=ι)) : cross p q=cross q p := by simp [cross,add_comm]
theorem gradient_prod (f:Bool) (p q:Col (ι:=ι)) :
    grad f (p*q)=p • grad f q+q • grad f p := by
  ext i j
  simp [grad,part_mul,Matrix.smul_apply,smul_eq_mul];ring

theorem cross_prod_left (p q r:Col (ι:=ι)) :
    cross (p*q) r=p*cross q r+q*cross p r := by
  simp only [cross,gradient_prod,comm,add_mul,mul_add,sub_mul,mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  ring

theorem cross_prod_right (p q r:Col (ι:=ι)) :
    cross p (q*r)=q*cross p r+r*cross p q := by
  rw [cross_swap,cross_prod_left,cross_swap r p,cross_swap q p]

theorem grad_one (f:Bool) : grad f (1:Col (ι:=ι))=0 := by ext i j;simp [grad,part]
theorem cross_one (p:Col (ι:=ι)) : cross 1 p=0 := by simp [cross,grad_one,comm]
theorem loop_one : oneLoop (1:Col (ι:=ι))=0 := by
  have H : derivativeComm (1:Col (ι:=ι))=0:=by ext i j;simp [derivativeComm,part]
  simp [oneLoop,H]

theorem cross_pow (p q:Col (ι:=ι)) (n:ℕ) :
    cross (p^n) q=(n:Col (ι:=ι))*p^(n-1)*cross p q := by
  induction n with
  | zero=>simp [cross_one]
  | succ n ih=>
    rw [pow_succ,cross_prod_left,ih]
    cases n with
    | zero=>simp [cross_one]
    | succ n=>simp [pow_succ,Nat.cast_add,Nat.succ_eq_add_one];ring

theorem cross_pows (p q:Col (ι:=ι)) (m n:ℕ) :
    cross (p^m) (q^n)=(m:Col (ι:=ι))*(n:Col (ι:=ι))*p^(m-1)*q^(n-1)*cross p q := by
  rw [cross_pow,cross_swap,cross_pow,cross_swap q p]
  ring

theorem choose_loop (p:Col (ι:=ι)) (h:oneLoop p=0) (n:ℕ) :
    oneLoop (p^n)=(n.choose 2:Col (ι:=ι))*p^(n-2)*cross p p := by
  induction n with
  | zero=>simp [loop_one]
  | succ n ih=>
    rw [pow_succ,loop_prod,ih,h,cross_pow]
    cases n with
    | zero=>simp [Nat.choose_eq_zero_of_lt (by decide : 1<2)]
    | succ n=>
      cases n with
      | zero=>norm_num
      | succ n=>
        rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add]
        simp [Nat.succ_eq_add_one,pow_succ,Nat.cast_add]
        have a:(3+n).choose 2=(2+n).choose 2+(2+n):=by
          rw [show 3+n=2+n+1 by omega,Nat.choose_succ_succ,Nat.choose_one_right]
          rw [show Nat.succ 1=2 by rfl]; omega
        have b:(2+n).choose 2=(1+n).choose 2+(1+n):=by
          rw [show 2+n=1+n+1 by omega,Nat.choose_succ_succ,Nat.choose_one_right]
          rw [show Nat.succ 1=2 by rfl]; omega
        have z:(3+n).choose 2=(1+n).choose 2+2*n+3:=by omega
        have z':(n+1+1+1).choose 2=(n+1).choose 2+2*n+3:=by
          rw [show n+1+1+1=3+n by omega,z,show 1+n=n+1 by omega]
        rw [z',Nat.cast_add,Nat.cast_add,Nat.cast_mul]
        norm_num
        ring

theorem quadratic_zeros :
    oneLoop (QA:Col (ι:=ι))=0 ∧ oneLoop (QB:Col (ι:=ι))=0 ∧ oneLoop (QC:Col (ι:=ι))=0 := by
  simp [QA,QB,QC,oneLoop_channels,channel,cuts]

theorem gradients_A :
    grad false (QA:Col (ι:=ι))=letter false+letter false ∧ grad true (QA:Col (ι:=ι))=0 := by
  simp [QA,grad_obs,cuts,←word_append,word]
theorem gradients_B :
    grad false (QB:Col (ι:=ι))=letter true ∧ grad true (QB:Col (ι:=ι))=letter false := by
  simp [QB,grad_obs,cuts,←word_append,word]
theorem gradients_C :
    grad false (QC:Col (ι:=ι))=0 ∧ grad true (QC:Col (ι:=ι))=letter true+letter true := by
  simp [QC,grad_obs,cuts,←word_append,word]

theorem cross_AA : cross (QA:Col (ι:=ι)) QA=0 := by simp [cross,gradients_A,comm]
theorem cross_CC : cross (QC:Col (ι:=ι)) QC=0 := by simp [cross,gradients_C,comm]
theorem cross_AB : cross (QA:Col (ι:=ι)) QB=0 := by
  simp only [cross,gradients_A,gradients_B,comm,add_mul,mul_add,zero_mul,mul_zero,sub_self,add_zero,Matrix.mul_zero,trace_zero,neg_zero]
theorem cross_BC : cross (QB:Col (ι:=ι)) QC=0 := by
  simp only [cross,gradients_B,gradients_C,comm,add_mul,mul_add,zero_mul,mul_zero,sub_self,add_zero,Matrix.mul_zero,trace_zero,neg_zero]

theorem cross_AC : cross (QA:Col (ι:=ι)) QC=8*K := by
  have H:=loop_prod (QA:Col (ι:=ι)) QC
  rw [quadratic_zeros.1,quadratic_zeros.2.2] at H
  simp only [mul_zero,zero_add,add_zero] at H
  rw [←H,QA,QC,double_trace_XX_ZZ,K]
theorem cross_BB : cross (QB:Col (ι:=ι)) QB= -4*K := by
  have H:=loop_prod (QB:Col (ι:=ι)) QB
  rw [quadratic_zeros.2.1] at H
  simp only [mul_zero,zero_add,add_zero] at H
  rw [←H,QB,double_trace_XZ_XZ,K]

def mono (i j k:ℕ) : Col (ι:=ι) := QA^i*QB^j*QC^k

theorem full_monomial (i j k:ℕ) :
    oneLoop (mono (ι:=ι) i j k) =
      K*(8*(i:Col (ι:=ι))*(k:Col (ι:=ι))*mono (i-1) j (k-1)-
        4*(j.choose 2:Col (ι:=ι))*mono i (j-2) k) := by
  unfold mono
  rw [loop_prod,loop_prod,cross_prod_left]
  rw [choose_loop _ quadratic_zeros.1,choose_loop _ quadratic_zeros.2.1,choose_loop _ quadratic_zeros.2.2]
  simp only [cross_pows,cross_AA,cross_BB,cross_CC,cross_AB,cross_AC,cross_BC]
  ring

end AdS5CFT4.Perturbative.SU2Trace
#print axioms AdS5CFT4.Perturbative.SU2Trace.cross_prod_left
#print axioms AdS5CFT4.Perturbative.SU2Trace.full_monomial
