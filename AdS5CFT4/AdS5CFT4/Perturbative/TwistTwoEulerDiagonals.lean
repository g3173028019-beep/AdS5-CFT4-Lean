import AdS5CFT4.Perturbative.TwistTwoEulerRows
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
/-! # A weight-three Euler sum from genuine antidiagonal regrouping
Both readings of the same absolutely convergent double family are used.
The finite antidiagonal identity follows from 1/(ab(a+b)) =
(1/a+1/b)/(a+b)^2. No Euler-sum value is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwo
open Real Filter Finset
open scoped Topology BigOperators

def T (a b:ℕ→ℝ):ℝ:=∑'p:ℕ×ℕ,a p.1*b p.2*term p.1 p.2
def R (n:ℕ):ℝ:=H (n+1)/(pos n)^2
def cube (n:ℕ):ℝ:=1/(pos n)^3
def A:ℝ:=∑'n,-chi n*R n
def one(n:ℕ):ℝ:=1
theorem one_abs(n:ℕ):|one n|≤1:=by simp [one]
theorem chi_bound(n:ℕ):|chi n|≤1:=(chi_abs n).le

theorem row_readout {a:ℕ→ℝ}(B:∀n,|a n|≤1):
    HasSum (fun n=>a n*R n) (T a one):=by
  unfold T
  apply (signed_summable a one B one_abs).hasSum.prod_fiberwise
  intro m
  simpa only [one,mul_one,R] using (row_sum m).mul_left (a m)

theorem R_summable:Summable R:=by
  simpa [one] using (row_readout one_abs).summable

theorem cube_summable:Summable cube:=by
  change Summable (fun n:ℕ=>1/(pos n)^3)
  have P:Summable (fun n:ℕ=>1/(n:ℝ)^3):=Real.summable_one_div_nat_pow.mpr (by decide)
  simpa only [cube,pos,Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2 P

theorem chi_R_summable:Summable (fun n=>chi n*R n):=(row_readout chi_bound).summable
theorem chi_cube_summable:Summable (fun n=>chi n*cube n):=by
  apply (cube_summable.congr (g:=fun n=>|chi n*cube n|) ?_).of_abs
  intro n
  rw [abs_mul,chi_abs,abs_of_nonneg (by unfold cube pos;positivity),one_mul]

theorem diagonal_readoff(k:ℕ):
    (∑p∈Finset.antidiagonal k,term p.1 p.2)=2*H (k+1)/(pos (k+1))^2:=by
  have E(p:ℕ×ℕ)(P:p∈Finset.antidiagonal k):
      term p.1 p.2=(1/pos p.1+1/pos p.2)/(pos (k+1))^2:=by
    have M:=pos_pos p.1;have N:=pos_pos p.2
    have S:pos p.1+pos p.2=pos (k+1):=by
      unfold pos
      have K:=congrArg (fun n:ℕ=>(n:ℝ)) (Finset.mem_antidiagonal.mp P)
      push_cast at K ⊢
      linarith
    unfold term
    rw [←S]
    field_simp (disch:=positivity) <;>ring
  rw [sum_congr rfl E,←sum_div,sum_add_distrib]
  have F:(∑p∈Finset.antidiagonal k,1/pos p.1)=H (k+1):=by
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun m _=>1/pos m)]
    rfl
  have G:(∑p∈Finset.antidiagonal k,1/pos p.2)=H (k+1):=by
    rw [←Nat.sum_antidiagonal_swap (f:=fun p:ℕ×ℕ=>1/pos p.2)]
    exact F
  rw [F,G]
  ring

theorem diag_identity(k:ℕ):
    (∑p∈Finset.antidiagonal k,term p.1 p.2)=2*(R (k+1)-cube (k+1)):=by
  rw [diagonal_readoff]
  unfold R cube
  rw [H_succ (k+1)]
  field_simp [(pos_pos (k+1)).ne'] <;>ring

theorem antidiag_tsum {f:ℕ×ℕ→ℝ}(S:Summable f):
    (∑'p:ℕ×ℕ,f p)=∑'k:ℕ,∑p∈Finset.antidiagonal k,f p:=by
  let e: (Σ k:ℕ,Finset.antidiagonal k)≃ℕ×ℕ:=Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have S':Summable (fun q=>f (e q)):=e.summable_iff.mpr S
  rw [←e.tsum_eq f,S'.tsum_sigma' (fun k=>(hasSum_fintype _).summable)]
  apply tsum_congr
  intro k
  rw [tsum_fintype]
  change (∑b:↥(Finset.antidiagonal k),f (b:ℕ×ℕ))=_
  exact Finset.sum_finset_coe f (Finset.antidiagonal k)

theorem T00_total:T one one=2*Z 3:=by
  have S:=row_readout one_abs
  have K:(∑'n,R n)=T one one:=by simpa [one] using S.tsum_eq
  have E:T one one=2*((∑'n,R n)-Z 3):=by
    unfold T
    simp only [one,one_mul]
    rw [antidiag_tsum joint_summable]
    simp_rw [diag_identity]
    rw [tsum_mul_left]
    have U:Summable (fun n=>R n-cube n):=R_summable.sub cube_summable
    have Z0:R 0-cube 0=0:=by norm_num [R,cube,H,pos]
    have X:=U.tsum_eq_zero_add
    change (∑'n,(R n-cube n))= (R 0-cube 0)+(∑'n,(R (n+1)-cube (n+1))) at X
    rw [Z0,zero_add] at X
    rw [←X,R_summable.tsum_sub cube_summable]
    rfl
  rw [K] at E
  linarith

theorem T11_diagonal:T chi chi=2*(T chi one-(∑'n,chi n*cube n)):=by
  have S:=row_readout chi_bound
  let f(p:ℕ×ℕ):ℝ:=chi p.1*chi p.2*term p.1 p.2
  change (∑'p,f p)=_
  have D:Summable f:=signed_summable chi chi chi_bound chi_bound
  rw [antidiag_tsum D]
  have E(k:ℕ):
      (∑p∈Finset.antidiagonal k,f p)=2*(chi (k+1)*R (k+1)-chi (k+1)*cube (k+1)):=by
    have E':∀p∈Finset.antidiagonal k,f p=chi (k+1)*term p.1 p.2:=by
      intro p P;unfold f chi
      rw [←pow_add,show p.1+1+(p.2+1)=k+1+1 by have K:=Finset.mem_antidiagonal.mp P;omega]
    rw [sum_congr rfl E',←mul_sum,diag_identity]
    ring
  simp_rw [E]
  rw [tsum_mul_left]
  have U:Summable (fun n=>chi n*R n-chi n*cube n):=chi_R_summable.sub chi_cube_summable
  have Z0:chi 0*R 0-chi 0*cube 0=0:=by norm_num [chi,R,cube,H,pos]
  have X:=U.tsum_eq_zero_add
  change (∑'n,(chi n*R n-chi n*cube n))= (chi 0*R 0-chi 0*cube 0)+
    (∑'n,(chi (n+1)*R (n+1)-chi (n+1)*cube (n+1))) at X
  rw [Z0,zero_add] at X
  rw [←X,chi_R_summable.tsum_sub chi_cube_summable,S.tsum_eq]

end AdS5CFT4.Perturbative.TwistTwo
#print axioms AdS5CFT4.Perturbative.TwistTwo.T00_total
#print axioms AdS5CFT4.Perturbative.TwistTwo.T11_diagonal
