import AdS5CFT4.Protected.Traceless334Coefficient

/-! The absolute finite-N SU(334) normalization by the original
projected trace norms, for N≥3 where the spin-three trace is nonzero.
At N=2 its entire trace is absent, so one must not use the U(N)
normalized correlator instead. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Real Filter
open scoped Topology

def suNorm(N k:ℕ):ℝ:=(Gaussian.inner (tTrace N k) (tTrace N k)).re
def suUnit334(N:ℕ):ℝ:=(measuredSU N 2 2).re/(suNorm N 3*sqrt (suNorm N 4))

lemma norm3_re{N:ℕ}(hN:0<N):suNorm N 3=3*((N:ℝ)^2-1)*((N:ℝ)^2-4)/N:=by
 rw [suNorm,su_norm3 hN]
 rw [show 3*((N:ℂ)^2-1)*((N:ℂ)^2-4)/N=((3*((N:ℝ)^2-1)*((N:ℝ)^2-4)/N:ℝ):ℂ) by push_cast;rfl,Complex.ofReal_re]
lemma norm4_re{N:ℕ}(hN:0<N):suNorm N 4=4*((N:ℝ)^2-1)*((N:ℝ)^4-6*(N:ℝ)^2+18)/(N:ℝ)^2:=by
 rw [suNorm,su_norm4 hN]
 rw [show 4*((N:ℂ)^2-1)*((N:ℂ)^4-6*(N:ℂ)^2+18)/(N:ℂ)^2=((4*((N:ℝ)^2-1)*((N:ℝ)^4-6*(N:ℝ)^2+18)/(N:ℝ)^2:ℝ):ℂ) by push_cast;rfl,Complex.ofReal_re]
lemma su334_re{N:ℕ}(hN:0<N):(measuredSU N 2 2).re=36*((N:ℝ)^2-1)*((N:ℝ)^2-4)*((N:ℝ)^2-6)/(N:ℝ)^2:=by
 rw [su334 hN]
 rw [show 36*((N:ℂ)^2-1)*((N:ℂ)^2-4)*((N:ℂ)^2-6)/(N:ℂ)^2=((36*((N:ℝ)^2-1)*((N:ℝ)^2-4)*((N:ℝ)^2-6)/(N:ℝ)^2:ℝ):ℂ) by push_cast;rfl,Complex.ofReal_re]

theorem actual_su_unit334{N:ℕ}(hN:3≤N):
 suUnit334 N=6*((N:ℝ)^2-6)/sqrt (((N:ℝ)^2-1)*((N:ℝ)^4-6*(N:ℝ)^2+18)):=by
 have hn:(3:ℝ)≤N:=by exact_mod_cast hN
 have hN0:0<N:=by omega
 have H:(0:ℝ)<N:=by linarith
 have A:0<(N:ℝ)^2-1:=by nlinarith
 have B:0<(N:ℝ)^2-4:=by nlinarith
 have C:0<(N:ℝ)^4-6*(N:ℝ)^2+18:=by nlinarith [sq_nonneg ((N:ℝ)^2-3)]
 have P:0<((N:ℝ)^2-1)*((N:ℝ)^4-6*(N:ℝ)^2+18):=mul_pos A C
 have E:sqrt (4*((N:ℝ)^2-1)*((N:ℝ)^4-6*(N:ℝ)^2+18)/(N:ℝ)^2)=
  2*sqrt (((N:ℝ)^2-1)*((N:ℝ)^4-6*(N:ℝ)^2+18))/N:=by
  rw [show (4*((N:ℝ)^2-1)*((N:ℝ)^4-6*(N:ℝ)^2+18))=4*(((N:ℝ)^2-1)*((N:ℝ)^4-6*(N:ℝ)^2+18)) by ring,
    sqrt_div' _ (sq_nonneg _),sqrt_sq H.le,sqrt_mul (by norm_num : (0:ℝ)≤4),show sqrt 4=2 by norm_num]
 rw [suUnit334,su334_re hN0,norm3_re hN0,norm4_re hN0,E]
 field_simp [H.ne',A.ne',B.ne',(sqrt_pos.2 P).ne'] <;>ring

theorem absent_charge3_rank2:suNorm 2 3=0:=by rw [norm3_re (by norm_num)];norm_num

#print axioms actual_su_unit334
#print axioms absent_charge3_rank2
end AdS5CFT4.Protected.OneBridge
