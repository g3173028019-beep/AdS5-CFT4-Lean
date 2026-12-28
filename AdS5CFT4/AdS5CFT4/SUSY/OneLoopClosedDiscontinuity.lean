import AdS5CFT4.SUSY.OneLoopLogSeries
import AdS5CFT4.SUSY.OneLoopMonodromy

/-! # Closed one-loop twist-four discontinuity without a fixed-spin fit
The fifth-order cancellations at V=1 occur before division by (1−V)⁶.
On 0<V<1 the full, infinite-spin coefficient is an elementary rational
combination of log V and log² V. At V=1 the independently summed
value is 1/5. -/
open Real Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.OneLoopLC

def numer (n:ℕ):ℝ:=6*shifted c2 2 n-36*shifted c2 1 n+36*c2 n+18*shifted c1 2 n-36*shifted c1 1 n
def obs (V:ℝ):=(6*(V^2+4*V+1)*(log V)^2+18*(1-V^2)*log V)/(1-V)^6

theorem cancel_low (n:ℕ)(h:n<6):numer n=0:=by
  interval_cases n <;> norm_num [numer,shifted,c1,c2,H]

theorem numer_tail (n:ℕ):numer (n+6)=closed n:=by
  unfold numer shifted
  simp only [if_pos (show 2≤n+6 by omega),if_pos (show 1≤n+6 by omega),
    show n+6-2=n+4 by omega,show n+6-1=n+5 by omega,c2,c1,
    show n+4-1=n+3 by omega,show n+5-1=n+4 by omega]
  have A:H (n+4)=H (n+3)+1/(n+4:ℝ):=by rw [show n+4=n+3+1 by omega,H];push_cast;ring
  have B:H (n+5)=H (n+4)+1/(n+5:ℝ):=by rw [show n+5=n+4+1 by omega,H];push_cast;ring
  rw [B,A,original_H];unfold closed;push_cast;field_simp;ring

theorem num_sum {z:ℝ}(p:0≤z)(h:z<1):HasSum (seq numer z)
     ((6*z^2-36*z+36)*(L z)^2+(18*z^2-36*z)*L z):=by
  have A:=lin p h;have B:=square p h
  have T:=((((((translate B 2).mul_left 6).sub ((translate B 1).mul_left 36)).add (B.mul_left 36)).add
    ((translate A 2).mul_left 18)).sub ((translate A 1).mul_left 36))
  convert T using 1
  · funext n;unfold seq numer;ring
  · ring

theorem summed {V:ℝ}(v:0<V)(h:V<1):cut V=obs V:=by
  let z:=1-V
  have P:0≤z:=by unfold z;linarith
  have D:z<1:=by unfold z;linarith
  have T:=num_sum P D
  rw [←hasSum_nat_add_iff' 6,show ∑i∈range 6,seq numer z i=0 by
    apply sum_eq_zero;intro i hi;rw [seq,cancel_low i (mem_range.mp hi),mul_zero],sub_zero] at T
  have K:=(all_spins v h.le).2.mul_left (z^6)
  have T':HasSum (fun n:ℕ↦z^6*((1-V)^n*closed n)) ((6*z^2-36*z+36)*(L z)^2+(18*z^2-36*z)*L z):=by
    apply T.congr_fun;intro n;rw [seq,numer_tail,pow_add];unfold z;ring
  have e:=K.unique T';unfold L z at e;simp only [sub_sub_cancel] at e
  unfold obs;apply (eq_div_iff (pow_ne_zero _ (sub_pos.mpr h).ne')).mpr;linear_combination e

theorem quantum_cut (U:ℝ){V:ℝ}(v:0<V)(h:V<1):
    Tendsto (fun e↦observed U V e/e^2) (𝓝[≠] 0) (𝓝 (4*π^2*obs V)):=summed v h ▸ actual_dDisc U v h.le

#print axioms quantum_cut
end AdS5CFT4.SUSY.OneLoopLC
