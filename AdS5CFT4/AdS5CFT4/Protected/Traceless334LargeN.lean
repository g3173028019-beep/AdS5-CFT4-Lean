import AdS5CFT4.Protected.Traceless334Unit
import AdS5CFT4.Protected.Nonextremal334Dictionary

/-! The centered finite-rank SU(334) coefficient tends to the same
independent normalized classical AdS5 × S5 endpoint as the U(N)
coefficient at large N. Their exact finite-rank differences are retained. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Real Filter
open scoped Topology
lemma scaled_su334{N:ℕ}(hN:3≤N):
 (N:ℝ)*suUnit334 N=6*(1-6/(N:ℝ)^2)/sqrt ((1-1/(N:ℝ)^2)*(1-6/(N:ℝ)^2+18/(N:ℝ)^4)):=by
 have hn:(3:ℝ)≤N:=by exact_mod_cast hN
 have H:(0:ℝ)<N:=by linarith
 have E:((N:ℝ)^2-1)*((N:ℝ)^4-6*(N:ℝ)^2+18)=((N:ℝ)^3)^2*((1-1/(N:ℝ)^2)*(1-6/(N:ℝ)^2+18/(N:ℝ)^4)):=by field_simp [H.ne'] <;>ring
 have P:0<((N:ℝ)^2-1)*((N:ℝ)^4-6*(N:ℝ)^2+18):=mul_pos (by nlinarith) (by nlinarith [sq_nonneg ((N:ℝ)^2-3)])
 have T:0<((1-1/(N:ℝ)^2)*(1-6/(N:ℝ)^2+18/(N:ℝ)^4)):=pos_of_mul_pos_right (by rwa [←E]) (by positivity)
 rw [actual_su_unit334 hN,E,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
 field_simp [H.ne',(sqrt_pos.2 T).ne'] <;>ring

theorem su_planar334:Tendsto (fun N:ℕ=>(N:ℝ)*suUnit334 N) atTop (𝓝 6):=by
 have hN:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
 have I:Tendsto (fun N:ℕ=>(N:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hN
 have P:=I.pow 2
 have Q:=I.pow 4
 have K:Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 1):=tendsto_const_nhds
 have F:Tendsto (fun N:ℕ=>1-1/(N:ℝ)^2) atTop (𝓝 1):=by
  simpa [inv_pow,div_eq_mul_inv] using K.sub P
 have G:Tendsto (fun N:ℕ=>1-6/(N:ℝ)^2) atTop (𝓝 1):=by
  simpa [inv_pow,div_eq_mul_inv] using K.sub (P.const_mul (6:ℝ))
 have B:Tendsto (fun N:ℕ=>1-6/(N:ℝ)^2+18/(N:ℝ)^4) atTop (𝓝 1):=by
  simpa [inv_pow,div_eq_mul_inv] using G.add (Q.const_mul (18:ℝ))
 have C:=((continuous_sqrt.continuousAt.tendsto).comp (F.mul B))
 have T:Tendsto (fun N:ℕ=>6*(1-6/(N:ℝ)^2)/sqrt ((1-1/(N:ℝ)^2)*(1-6/(N:ℝ)^2+18/(N:ℝ)^4))) atTop (𝓝 6):=by
  simpa [Function.comp_def,Pi.div_def] using (G.const_mul (6:ℝ)).div C (by norm_num)
 apply T.congr'
 filter_upwards [eventually_ge_atTop (3:ℕ)] with N h
 exact (scaled_su334 h).symm

#print axioms su_planar334
end AdS5CFT4.Protected.OneBridge
