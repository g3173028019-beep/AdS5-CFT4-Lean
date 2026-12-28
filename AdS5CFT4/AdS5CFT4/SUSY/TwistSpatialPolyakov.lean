import AdS5CFT4.SUSY.TwistSpatialUniformHiggs
import Mathlib.Algebra.Ring.GeomSum
/-! Actual finite-color Polyakov holonomy matrices and multiply wound
traces for the two classical Higgs branches. Uniform H2 eigenphases
are the clock roots up to a common phase and orientation reversal,
both irrelevant to the vanishing traces. Repeated H1 blocks retain
a nonzero third winding. No spontaneous center breaking theorem
for the full quantum path integral is inferred. -/
noncomputable section
open Matrix BigOperators Complex Real
namespace AdS5CFT4.SUSY.SpatialTwist
def ζ(N:ℕ):ℂ:=Complex.exp (2*π*Complex.I/(N:ℂ))
lemma ζ_pow(N m:ℕ):ζ N^m=Complex.exp (2*π*Complex.I*(m:ℂ)/(N:ℂ)):=by
 rw [ζ,←Complex.exp_nat_mul];congr 1;ring
lemma ζ_dvd{N:ℕ}(hN:0<N)(m:ℕ):ζ N^m=1 ↔ N∣m:=by
 rw [ζ_pow]
 exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k:=m) (N:=N) hN.ne'
lemma ζ_N{N:ℕ}(hN:0<N):ζ N^N=1:=(ζ_dvd hN N).mpr (dvd_refl N)
lemma root_sum{N:ℕ}(hN:0<N)(m:ℕ)(hm:¬N∣m):
 ∑i:Fin N,(ζ N^m)^i.val=0:=by
 have Q:ζ N^m≠1:=fun E=>hm ((ζ_dvd hN m).mp E)
 have E:((ζ N^m)^N)-1=0:=by
  rw [←pow_mul,Nat.mul_comm m N,pow_mul,ζ_N hN,one_pow,sub_self]
 have H:=geom_sum_mul (ζ N^m) N
 rw [E] at H
 have Z:(∑i:Fin N,(ζ N^m)^i.val)*(ζ N^m-1)=0:=by
  rw [Fin.sum_univ_eq_sum_range];exact H
 exact (mul_eq_zero.mp Z).resolve_right (by intro U; exact Q (sub_eq_zero.mp U))
def clock(N:ℕ)(phase0:ℂ):Matrix (Fin N) (Fin N) ℂ:=
 diagonal (fun i=>phase0*ζ N^i.val)
theorem actual_trace(N m:ℕ)(phase0:ℂ):
 trace (clock N phase0^m)=phase0^m*∑i:Fin N,(ζ N^m)^i.val:=by
 rw [clock,Matrix.diagonal_pow,Matrix.trace_diagonal,Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i hi
 simp only [Pi.pow_apply]
 rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm i.val m]
theorem H2_center{N m:ℕ}(hN:0<N)(hm:0<m)(hmN:m<N)(phase0:ℂ):
 trace (clock N phase0^m)=0:=by
 rw [actual_trace,root_sum hN m (by intro H;exact (Nat.not_le_of_lt hmN) (Nat.le_of_dvd hm H)),mul_zero]
theorem H2_uniform_phase{k:ℕ}{R:ℝ}(hk:0<k)(hR:0<R)(i:CIdx k):
 Complex.exp (Complex.I*(2*π*(R:ℂ)*(uniformΘ k R i:ℂ)))=
 Complex.exp (((π:ℝ):ℂ)*Complex.I*(3*(k:ℂ)-1)/(3*(k:ℂ)))*(ζ (3*k))⁻¹^i.val:=by
 have H:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
 have HR:(R:ℂ)≠0:=by exact_mod_cast hR.ne'
 unfold uniformΘ ζ
 push_cast
 rw [←Complex.exp_neg,←Complex.exp_nat_mul,←Complex.exp_add]
 congr 1
 field_simp [H,HR] <;>ring
def blockClock(k:ℕ):Matrix (Fin 3×Fin k) (Fin 3×Fin k) ℂ:=
 diagonal (fun i=>ζ 3^i.1.val)
theorem H1_trace(k m:ℕ):
 trace (blockClock k^m)=(k:ℂ)*(∑i:Fin 3,(ζ 3^m)^i.val):=by
 rw [blockClock,Matrix.diagonal_pow,Matrix.trace_diagonal,Fintype.sum_prod_type,Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i hi
 simp only [Pi.pow_apply]
 rw [←pow_mul,Nat.mul_comm i.val m,pow_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
theorem H1_third(k:ℕ):trace (blockClock k^3)=3*(k:ℂ):=by
 rw [H1_trace,ζ_N (by decide:0<3)]
 simp;ring
theorem H1_nontriple(k m:ℕ)(h:¬3∣m):trace (blockClock k^m)=0:=by
 rw [H1_trace,root_sum (by decide:0<3) m h,mul_zero]
#print axioms actual_trace
#print axioms H2_center
#print axioms H2_uniform_phase
#print axioms H1_third
#print axioms H1_nontriple
end AdS5CFT4.SUSY.SpatialTwist
