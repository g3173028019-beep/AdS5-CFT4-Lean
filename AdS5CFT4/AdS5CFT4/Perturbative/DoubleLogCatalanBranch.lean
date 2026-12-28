import AdS5CFT4.Perturbative.DoubleLogLadderMellin
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Order.IntermediateValue

/-! The positive leading double-log physical Mellin branch follows
from the actual ladder moments, via the genuine absolutely convergent
Catalan Cauchy product. Continuity and the nonzero discriminant fix
the square-root branch independently of a preferred graph answer. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleLog
open Real Filter Set Finset
open scoped Topology

def catTerm (x:ℝ) (n:ℕ) := (catalan n:ℝ)*x^n
def gen (x:ℝ) := ∑'n:ℕ,catTerm x n

theorem cat_summable {x:ℝ} (hx:0≤x) (H:x<1/4) : Summable (catTerm x) := by
  apply Summable.of_nonneg_of_le (fun n=>by unfold catTerm;positivity) _
    (summable_geometric_of_lt_one (show 0≤4*x by positivity) (by linarith))
  intro n
  unfold catTerm
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (catalan_bound n) (by positivity)

theorem cat_product (x:ℝ) (n:ℕ) :
    catTerm x (n+1)=x*(∑ p∈antidiagonal n,catTerm x p.1*catTerm x p.2) := by
  unfold catTerm
  rw [catalan_succ']
  push_cast
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro p hp
  have P:=Finset.mem_antidiagonal.mp hp
  rw [←P,pow_succ,pow_add]
  ring

theorem gen_equation {x:ℝ} (hx:0≤x) (H:x<1/4) :
    gen x=1+x*(gen x)^2 := by
  have S:=cat_summable hx H
  have N:Summable (fun n=>‖catTerm x n‖):=by
    have P (n:ℕ):0≤catTerm x n:=by unfold catTerm;positivity
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (P _)]
    exact S
  have C:=tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm N N
  change gen x*gen x= _ at C
  have E:=S.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at E
  rw [show catTerm x 0=1 by simp [catTerm]] at E
  calc
    gen x = 1+(∑'n:ℕ,catTerm x (n+1)) := E.symm
    _ = 1+x*(gen x)^2 := by
      simp_rw [cat_product x]
      rw [tsum_mul_left,←C,pow_two]

theorem gen_contOn {r:ℝ} (hr:0≤r) (H:r<1/4) : ContinuousOn gen (Icc 0 r) := by
  unfold gen
  apply continuousOn_tsum (fun n=>(show Continuous (fun x=>catTerm x n) by unfold catTerm;fun_prop).continuousOn)
    (summable_geometric_of_lt_one (show 0≤4*r by positivity) (by linarith))
  intro n x hx
  have P:0≤catTerm x n:=by unfold catTerm;positivity [hx.1]
  rw [Real.norm_eq_abs,abs_of_nonneg P,mul_pow]
  unfold catTerm
  exact mul_le_mul (catalan_bound n) (pow_le_pow_left₀ hx.1 hx.2 n) (by positivity [hx.1]) (by positivity)

def discr (x:ℝ) := 1-2*x*gen x

theorem discr_sq {x:ℝ} (hx:0≤x) (H:x<1/4) : discr x^2=1-4*x := by
  have E:=gen_equation hx H
  unfold discr
  linear_combination -4*x*E

theorem discr_pos {x:ℝ} (hx:0≤x) (H:x<1/4) : 0<discr x := by
  have C:ContinuousOn discr (Icc 0 x):=by
    unfold discr
    exact continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).mul (gen_contOn hx H))
  have Z:discr 0=1:=by simp [discr]
  by_contra! N
  obtain ⟨y,hy,Y⟩:=intermediate_value_Icc' hx C (show (0:ℝ)∈Icc (discr x) (discr 0) from ⟨N,by rw [Z];norm_num⟩)
  have E:=discr_sq hy.1 (hy.2.trans_lt H)
  rw [Y,zero_pow (by decide : 2≠0)] at E
  linarith [hy.2]

theorem physical_sqrt {x:ℝ} (hx:0≤x) (H:x<1/4) :
    1-2*x*gen x=sqrt (1-4*x):=by
  change discr x=_
  rw [←sq_eq_sq₀ (discr_pos hx H).le (sqrt_nonneg _),discr_sq hx H,sq_sqrt (by linarith)]

/-- Actual real Mellin transform derived from the ladder. The
identification with the leading N=4 even negative spin DLA is
the physical source relation of Eq.(4.1), with a=4g². -/
theorem actual_branch {a ω:ℝ} (ha:0<a) (hw:0<ω) (H:4*a<ω^2) :
    (∫L:ℝ,amplitude a L*exp (-ω*L) ∂μ)=(ω-sqrt (ω^2-4*a))/(2*a) := by
  rw [actual_Mellin ha.le hw H]
  have X:0≤a/ω^2:=by positivity
  have Y:a/ω^2<1/4:=(div_lt_iff₀ (by positivity)).mpr (by linarith)
  have C:=physical_sqrt X Y
  have E:sqrt (1-4*(a/ω^2))=sqrt (ω^2-4*a)/ω:=by
    rw [←sq_eq_sq₀ (sqrt_nonneg _) (by positivity),sq_sqrt (by linarith),
      div_pow,sq_sqrt (by linarith)]
    field_simp [hw.ne'] <;>ring
  rw [E] at C
  unfold weight
  rw [tsum_div_const]
  change gen (a/ω^2)/ω=_
  field_simp [hw.ne',ha.ne'] at C ⊢
  linear_combination -C

def gammaDL (g ω:ℝ) := -8*g^2*(∫L:ℝ,amplitude (4*g^2) L*exp (-ω*L) ∂μ)

theorem actual_gammaDL {g ω:ℝ} (G:g≠0) (W:0<ω) (H:16*g^2<ω^2) :
    gammaDL g ω= -ω+sqrt (ω^2-16*g^2) := by
  unfold gammaDL
  rw [actual_branch (by positivity : 0<4*g^2) W (by linarith),
    show 4*(4*g^2)=16*g^2 by ring]
  field_simp [G] <;>ring

theorem gammaDL_equation {g ω:ℝ} (G:g≠0) (W:0<ω) (H:16*g^2<ω^2) :
    gammaDL g ω*(2*ω+gammaDL g ω)= -16*g^2 := by
  rw [actual_gammaDL G W H]
  nlinarith [sq_sqrt (show 0≤ω^2-16*g^2 by linarith)]

#print axioms gen_equation
#print axioms physical_sqrt
#print axioms actual_branch
#print axioms gammaDL_equation
end AdS5CFT4.Perturbative.DoubleLog
