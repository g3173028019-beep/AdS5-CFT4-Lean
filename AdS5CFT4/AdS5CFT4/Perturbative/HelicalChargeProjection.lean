import AdS5CFT4.Perturbative.CoherentXXXRow
import Mathlib.Algebra.Polynomial.Coeff
/-! # Reconstructed local charge conservation preceding the recovered original tail -/
noncomputable section
namespace AdS5CFT4.Perturbative.HelicalTransfer
open Complex Matrix XXX CircularString CircularCurve MagnonRep Polynomial
open scoped BigOperators ComplexConjugate
set_option backward.isDefEq.respectTransparency false
def bit (p:Bool):ℕ:=if p then 1 else 0
def number:(n:ℕ)→Row n→ℕ
  | 0,_=>0
  | n+1,x=>bit x.1+number n x.2
theorem local_number {u:ℂ} {p q a b:Bool} (H:vertex u p q a b≠0):
    bit a+bit p=bit b+bit q:=by
  cases p <;>cases q <;>cases a <;>cases b <;>simp_all [vertex,bit]
theorem open_number {u:ℂ} (n:ℕ) (x y:Row n) (a b:Bool) (H:monoAt u n x y a b≠0):
    bit a+number n x=bit b+number n y:=by
  induction n generalizing a b with
  | zero=>by_cases A:a=b <;>simp_all [monoAt,number,Matrix.one_apply]
  | succ n I=>
    by_contra N
    apply H
    change (vertex u x.1 y.1*monoAt u n x.2 y.2) a b=0
    rw [Matrix.mul_apply];apply Finset.sum_eq_zero;intro k _
    by_cases A:vertex u x.1 y.1 a k=0
    · simp [A]
    · have B:monoAt u n x.2 y.2 k b=0:=by
        by_contra K;have e:=local_number A;have d:=I x.2 y.2 k b K
        apply N;change bit a+(bit x.1+number n x.2)=bit b+(bit y.1+number n y.2);omega
      simp [B]
theorem transfer_number {u:ℂ} (n:ℕ) (x y:Row n) (H:number n x≠number n y):transfer u n x y=0:=by
  change (∑a:Bool,monoAt u n x y a a)=0;apply Finset.sum_eq_zero;intro a _;by_contra c;exact H (Nat.add_left_cancel (open_number n x y a a c))
def count (n k:ℕ):ℕ:=∑x:Row n,if number n x=k then 1 else 0
theorem counted (n k:ℕ):count n k=n.choose k:=by
  induction n generalizing k with
  | zero=>cases k <;>simp [count,number,Row]
  | succ n I=>
    change (∑x:Bool×Row n,if bit x.1+number n x.2=k then 1 else 0)=_
    rw [Fintype.sum_prod_type,Fintype.sum_bool];cases k with
    | zero=>simpa [bit,count] using I 0
    | succ k=>
      change (∑x:Row n,if 1+number n x=k+1 then 1 else 0)+(∑x:Row n,if 0+number n x=k+1 then 1 else 0)=_
      have B (x:Row n):(1+number n x=k+1) ↔ number n x=k:=by omega
      simp only [B,zero_add]
      change count n k+count n (k+1)=_
      rw [I,I,Nat.choose_succ_succ]
def projected (f:ℕ→Spin) (u:ℂ) (j n k:ℕ):ℂ:=∑x:Row n,∑y:Row n,
  if number n x=k ∧ number n y=k then conj (amplitude f j n x)*amplitude f j n y*transfer u n x y else 0
def src (f:ℕ→Spin) (u:ℂ) (j n:ℕ):Polynomial ℂ:=∑x:Row n,∑y:Row n,
  C (conj (amplitude f j n x)*amplitude f j n y*transfer u n x y)*Polynomial.X^(number n y)
theorem coefficient (f:ℕ→Spin) (u:ℂ) (j n k:ℕ):((src f u j n).coeff k)=projected f u j n k:=by
  simp only [src,projected,Polynomial.finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  apply Finset.sum_congr rfl;intro x _;apply Finset.sum_congr rfl;intro y _
  by_cases B:number n y=k
  · by_cases A:number n x=k
    · simp [A,B]
    · have N:number n x≠number n y:=fun E=>A (E.trans B)
      simp [A,B,transfer_number n x y N]
  · simp [B,Ne.symm B]
theorem norm_one_site (t:ℝ) (b:Bool):conj (helix t b)*helix t b=(1/2:ℂ):=by
  cases b <;>simp [helix,phase_conj,←mul_assoc] <;>
    calc _=(rad:ℂ)^2*(MagnonRep.phase (-t)*MagnonRep.phase t):=by ring
         _=_:=by rw [rr,phase_inv,mul_one];norm_num
theorem norm_amp (δ:ℝ) (j n:ℕ) (x:Row n):conj (amplitude (seq δ) j n x)*amplitude (seq δ) j n x=(1/2:ℂ)^n:=by
  induction n generalizing j with
  | zero=>simp [amplitude]
  | succ n I=>
    simp only [amplitude,map_mul]
    calc _= (conj (seq δ j x.1)*seq δ j x.1)*(conj (amplitude (seq δ) (j+1) n x.2)*amplitude (seq δ) (j+1) n x.2):=by ring
         _=_:=by rw [seq,norm_one_site,I,pow_succ']
theorem norm_projection (δ:ℝ) (j n k:ℕ):
    (∑x:Row n,if number n x=k then conj (amplitude (seq δ) j n x)*amplitude (seq δ) j n x else 0)=
    (n.choose k:ℂ)*(1/2:ℂ)^n:=by
  rw [←counted];simp only [count,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_mul,norm_amp]
  apply Finset.sum_congr rfl;intro x _;split <;>simp
end AdS5CFT4.Perturbative.HelicalTransfer
#print axioms AdS5CFT4.Perturbative.HelicalTransfer.coefficient
