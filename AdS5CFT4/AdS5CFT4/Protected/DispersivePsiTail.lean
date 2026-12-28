import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! Absolute tail in Caron-Huot et al arXiv:2207.01615 B.33,
with m=ell+2=2r. Finite summation by parts and finite shifted
reciprocal sums give its recurrence before taking any limit.
The continuation at r=0 is used only as the exact zero base. -/
noncomputable section
namespace AdS5CFT4.Protected.DispersivePsi
open Finset Filter
open scoped Topology

def H (n:ℕ):ℝ:=∑ i∈range n,1/((i:ℝ)+1)
lemma Hsucc (n:ℕ):H (n+1)=H n+1/((n:ℝ)+1):=by unfold H;rw [sum_range_succ]
lemma Hnonneg (n:ℕ):0≤H n:=by unfold H;positivity
lemma Hle (n:ℕ):H n≤(n:ℝ):=by
  unfold H
  calc
    _≤∑ i∈range n,(1:ℝ):=sum_le_sum (fun i _=>(div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg i : 0≤(i:ℝ))]))
    _=(n:ℝ):=by simp

def x (n:ℕ):ℝ:=2*((n:ℝ)+1)
lemma xpos (n:ℕ):0<x n:=by unfold x;positivity
def f (r n:ℕ):ℝ:=H (2*r+2*(n+1))
def row (r n:ℕ):ℝ:=1/x n+1/(4*(r:ℝ)+x n+1)-1/(2*r+x n)-1/(2*r+x n+1)
def gap (c:ℝ)(n:ℕ):ℝ:=1/x n-1/(x n+c)
def W (r n:ℕ):ℝ:=gap (4*(r:ℝ)+3) n
def delta (r n:ℕ):ℝ:=1/(2*(r:ℝ)+x n+1)+1/(2*r+x n+2)
def u (r:ℕ):ℝ:=1/(2*(r:ℝ)+1)+1/(2*r+2)
def w (r:ℕ):ℝ:=1/(2*(r:ℝ)+2)+1/(2*r+3)-1/(4*r+3)-1/(4*r+5)
def K (r:ℕ):ℝ:=3*H (2*r+1)/2+1/(2*(r:ℝ)+2)-H (4*r+3)
def partSum (r N:ℕ):ℝ:=∑ n∈range N,f r n*row r n
lemma partial_succ (r N:ℕ):partSum r (N+1)=partSum r N+f r N*row r N:=by unfold partSum;rw [sum_range_succ]
lemma f_shift (r n:ℕ):f (r+1) n=f r (n+1):=by unfold f;congr 1;omega
lemma f_delta (r n:ℕ):f r (n+1)-f r n=delta r n:=by
 unfold f delta x
 rw [show 2*r+2*(n+1+1)=(2*r+2*(n+1)+1)+1 by omega,Hsucc,Hsucc]
 push_cast;ring_nf
lemma row_nonneg (r n:ℕ):0≤row r n:=by
 have P:x n>0:=xpos n
 have R:0≤(r:ℝ):=Nat.cast_nonneg r
 have E:row r n=(2*r)*(2*r+1)*(2*(2*r+x n)+1)/(x n*(2*r+x n)*(2*r+x n+1)*(4*r+x n+1)):=by
   unfold row;field_simp (disch:=positivity) <;>ring
 rw [E];positivity
lemma row_shift (r n:ℕ):row (r+1) n-row r (n+1)=W r n-W r (n+1):=by
 unfold row W gap x
 push_cast;ring_nf
lemma base_row (r:ℕ):W r 0-row r 0=w r:=by unfold W gap row w x;norm_num;ring_nf
lemma cell_step (r n:ℕ):f (r+1) n*row (r+1) n-f r (n+1)*row r (n+1)=
  f r n*W r n-f r (n+1)*W r (n+1)+delta r n*W r n:=by
 rw [f_shift,←f_delta]
 have E:=row_shift r n
 calc
   _=f r (n+1)*(row (r+1) n-row r (n+1)):=by ring
   _=_:=by rw [E];ring
lemma partial_step (r N:ℕ):partSum (r+1) N-partSum r (N+1)=
 f r 0*w r+(∑ n∈range N,delta r n*W r n)-f r N*W r N:=by
 induction N with
 | zero=>simp [partSum];rw [←base_row];ring
 | succ N IH=>
   rw [partial_succ (r+1) N,partial_succ r (N+1),sum_range_succ]
   linarith only [IH,cell_step r N]

lemma inv_x_limit:Tendsto (fun n:ℕ=>1/x n) atTop (𝓝 0):=by
 convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (1/2:ℝ) using 1
 · funext n;unfold x;field_simp (disch:=positivity)<;>ring
 · ring
lemma gap_read (c:ℝ)(hc:0≤c)(n:ℕ):gap c n=c/(x n*(x n+c)):=by
 unfold gap
 field_simp [(xpos n).ne',show x n+c≠0 by linarith [xpos n]] <;>ring
lemma f_bound (r n:ℕ):f r n≤((r:ℝ)+1)*x n:=by
 have A:=Hle (2*r+2*(n+1))
 unfold f x
 push_cast at A
 nlinarith [mul_nonneg (Nat.cast_nonneg r:0≤(r:ℝ)) (Nat.cast_nonneg n:0≤(n:ℝ))]
lemma gap_decay (r:ℕ)(c:ℝ)(hc:0≤c):Tendsto (fun n=>f r n*gap c n) atTop (𝓝 0):=by
 have L:Tendsto (fun n:ℕ=>((r:ℝ)+1)*c*(1/x n)) atTop (𝓝 0):=by simpa using inv_x_limit.const_mul (((r:ℝ)+1)*c)
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds L
 · intro n; change 0≤f r n*gap c n;rw [gap_read c hc n];exact mul_nonneg (Hnonneg _) (div_nonneg hc (mul_nonneg (xpos n).le (by linarith [xpos n])))
 · intro n; change f r n*gap c n≤((r:ℝ)+1)*c*(1/x n);rw [gap_read c hc n]
   calc
     _=(f r n/x n)*(c/(x n+c)):=by field_simp [(xpos n).ne',show x n+c≠0 by linarith [xpos n]] <;>ring
     _≤((r:ℝ)+1)*(c/(x n+c)):=mul_le_mul_of_nonneg_right ((div_le_iff₀ (xpos n)).2 (f_bound r n)) (div_nonneg hc (by linarith [xpos n]))
     _≤((r:ℝ)+1)*(c/x n):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hc (xpos n) (by linarith)) (by positivity)
     _=_:=by ring

def e (n:ℕ):ℝ:=1/x n
def o (n:ℕ):ℝ:=1/(x n+1)
lemma o_limit:Tendsto o atTop (𝓝 0):=by
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds inv_x_limit
 · intro n;unfold o;exact div_nonneg (by norm_num) (by linarith [xpos n])
 · intro n;unfold o;exact div_le_div_of_nonneg_left (by norm_num) (xpos n) (by linarith)
lemma shift_sum (g:ℕ→ℝ)(d N:ℕ):∑ i∈range N,(g i-g (d+i))=(∑ i∈range d,g i)-(∑ i∈range d,g (N+i)):=by
 rw [sum_sub_distrib]
 have A:=sum_range_add g d N
 have B:=sum_range_add g N d
 rw [Nat.add_comm N d] at B
 linarith only [A,B]
lemma shift_limit (g:ℕ→ℝ)(hg:Tendsto g atTop (𝓝 0))(d:ℕ):
 Tendsto (fun N:ℕ=>∑ i∈range N,(g i-g (d+i))) atTop (𝓝 (∑ i∈range d,g i)):=by
 simp_rw [shift_sum]
 have A:=tendsto_finsetSum (range d) (fun i _=>hg.comp (tendsto_add_atTop_nat i))
 simp only [sum_const_zero] at A
 simpa using (tendsto_const_nhds (x:=∑ i∈range d,g i)).sub A
lemma esum (d:ℕ):∑ i∈range d,e i=H d/2:=by
 unfold e x H;rw [sum_div];apply sum_congr rfl;intro i _;field_simp (disch:=positivity)<;>ring
lemma osum (d:ℕ):∑ i∈range d,o i=H (2*d+1)-1-H d/2:=by
 induction d with
 | zero=>norm_num [H]
 | succ d IH=>
   rw [sum_range_succ,IH,show 2*(d+1)+1=(2*d+1+1)+1 by omega,Hsucc (2*d+1+1),Hsucc (2*d+1),Hsucc d]
   unfold o x;push_cast;ring_nf
   field_simp (disch:=positivity)<;>ring

def q (r n:ℕ):ℝ:=e n-e (r+1+n)-(o (r+n)-o (r+(r+1+n)))
lemma q_const (r:ℕ):(∑ i∈range (r+1),e i)-(∑ i∈range (r+1),o (r+i))=K r:=by
 have A:=sum_range_add o r (r+1)
 rw [show r+(r+1)=2*r+1 by omega,osum (2*r+1),osum r] at A
 rw [esum,Hsucc]
 unfold K
 rw [show 2*(2*r+1)+1=4*r+3 by omega] at A
 push_cast at A ⊢
 have E:1/((r:ℝ)+1)/2=1/(2*(r:ℝ)+2):=by field_simp (disch:=positivity)<;>ring
 linarith only [A,E]
lemma q_limit (r:ℕ):Tendsto (fun N:ℕ=>∑ i∈range N,q r i) atTop (𝓝 (K r)):=by
 have A:=shift_limit e inv_x_limit (r+1)
 have B:=shift_limit (fun i=>o (r+i)) (by simpa [Nat.add_comm r,Function.comp_def] using o_limit.comp (tendsto_add_atTop_nat r)) (r+1)
 rw [←q_const]
 convert A.sub B using 1
 funext N;unfold q;rw [sum_sub_distrib]
lemma delta_W (r n:ℕ):delta r n*W r n=u r*q r n:=by
 unfold delta W gap u q e o x
 push_cast
 field_simp (disch:=positivity) <;>ring

def val:ℕ→ℝ
 | 0=>0
 | r+1=>val r+f r 0*w r+u r*K r
lemma partial_limit (r:ℕ):Tendsto (partSum r) atTop (𝓝 (val r)):=by
 induction r with
 | zero=>have E:partSum 0=(fun _=>0):=by
           funext N
           have R (n):row 0 n=0:=by unfold row;norm_num <;> ring
           simp [partSum,R]
         rw [E];exact tendsto_const_nhds
 | succ r IH=>
   have A:=IH.comp (tendsto_add_atTop_nat 1)
   have B: Tendsto (fun N:ℕ=>∑ n∈range N,delta r n*W r n) atTop (𝓝 (u r*K r)):=by
     simp_rw [delta_W,←mul_sum];exact (q_limit r).const_mul (u r)
   have D:=gap_decay r (4*(r:ℝ)+3) (by positivity)
   have E:partSum (r+1)=fun N=>partSum r (N+1)+f r 0*w r+∑ n∈range N,delta r n*W r n-f r N*W r N:=by
     funext N;linarith only [partial_step r N]
   rw [E,val]
   simpa [W] using ((A.add_const (f r 0*w r)).add B).sub D

theorem actual_tail (r:ℕ):HasSum (fun n:ℕ=>f r n*row r n) (val r):=
 (hasSum_iff_tendsto_nat_of_nonneg (fun n=>mul_nonneg (Hnonneg _) (row_nonneg r n)) _).2 (partial_limit r)
#print axioms partial_step
#print axioms q_limit
#print axioms actual_tail
end AdS5CFT4.Protected.DispersivePsi
