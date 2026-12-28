import AdS5CFT4.Protected.Nonextremal334Polarization
import AdS5CFT4.Protected.GiantHHLLightNorms
import AdS5CFT4.Protected.ChiralThreeDictionary

/-! Absolute normalized nonextremal 334 raw single-trace color
coefficient at finite U(N), with genuinely measured two-point
norms. The independent S5×AdS5 normalized tree result is 6/N;
the agreement is in the controlled large-N limit. The finite-N
tree supergravity result is not identified with the exact
Gaussian coefficient (nor with the finite-rank SPO basis). -/
noncomputable section
namespace AdS5CFT4.Protected.Nonextremal334
open Real Filter
open AdS5CFT4.Protected.GiantHHL.Color (lightNorm exact3 exact4)
open AdS5CFT4.Protected.ChiralKK
open AdS5CFT4.Protected.RoundFive
open AdS5CFT4.Protected.Witten.Contact
open scoped Topology

def normalized334(N:ℕ):ℝ:=(measuredPolarization N).re/(lightNorm N 3*sqrt (lightNorm N 4))

theorem actual_normalized{N:ℕ}(hN:0<N):
 normalized334 N=6*sqrt ((N:ℝ)^2+5)/((N:ℝ)^2+1):=by
 have hn:0<(N:ℝ):=by exact_mod_cast hN
 have H:4*(N:ℝ)^4+20*(N:ℝ)^2=(2*(N:ℝ))^2*((N:ℝ)^2+5):=by ring
 have S:sqrt (4*(N:ℝ)^4+20*(N:ℝ)^2)=2*(N:ℝ)*sqrt ((N:ℝ)^2+5):=by
  rw [H,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
 unfold normalized334
 rw [actual_polarization_read,exact3,exact4,S]
 have E:(36*(N:ℂ)^4+180*(N:ℂ)^2).re=36*(N:ℝ)^4+180*(N:ℝ)^2:=by
  rw [show (36*(N:ℂ)^4+180*(N:ℂ)^2)=((36*(N:ℝ)^4+180*(N:ℝ)^2:ℝ):ℂ) by push_cast;rfl,Complex.ofReal_re]
 rw [E]
 rw [show 36*(N:ℝ)^4+180*(N:ℝ)^2=36*(N:ℝ)^2*(sqrt ((N:ℝ)^2+5))^2 by rw [sq_sqrt (by positivity)];ring,
  show 3*(N:ℝ)^3+3*N=3*(N:ℝ)*((N:ℝ)^2+1) by ring]
 field_simp [hn.ne',show (N:ℝ)^2+1≠0 by positivity,(sqrt_pos.2 (show 0<(N:ℝ)^2+5 by positivity)).ne'] <;>ring

lemma scaled_exact{N:ℕ}(hN:0<N):
 (N:ℝ)*normalized334 N=6*sqrt (1+5/(N:ℝ)^2)/(1+1/(N:ℝ)^2):=by
 have hn:0<(N:ℝ):=by exact_mod_cast hN
 have A:(N:ℝ)^2*(1+5/(N:ℝ)^2)=(N:ℝ)^2+5:=by field_simp [hn.ne'] <;>ring
 have B:(N:ℝ)^2*(1+1/(N:ℝ)^2)=(N:ℝ)^2+1:=by field_simp [hn.ne'] <;>ring
 rw [actual_normalized hN,←A,sqrt_mul (sq_nonneg _),sqrt_sq hn.le,←B]
 field_simp [hn.ne',show 1+1/(N:ℝ)^2≠0 by positivity] <;>ring

theorem planar_limit:Tendsto (fun N:ℕ=>(N:ℝ)*normalized334 N) atTop (𝓝 6):=by
 have hN:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
 have I:Tendsto (fun N:ℕ=>(N:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hN
 have P:=I.pow 2
 have K:Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 1):=tendsto_const_nhds
 have F:Tendsto (fun N:ℕ=>1+5/(N:ℝ)^2) atTop (𝓝 1):=by
  have H:=K.add (P.const_mul (5:ℝ))
  simpa [inv_pow,div_eq_mul_inv] using H
 have G:Tendsto (fun N:ℕ=>1+1/(N:ℝ)^2) atTop (𝓝 1):=by
  have H:=K.add P
  simpa [inv_pow,div_eq_mul_inv] using H
 have H: Tendsto (fun N:ℕ=>6*sqrt (1+5/(N:ℝ)^2)/(1+1/(N:ℝ)^2)) atTop (𝓝 6):=by
  simpa [Pi.div_def,Function.comp_def] using ((continuous_sqrt.continuousAt.tendsto.comp F).const_mul (6:ℝ)).div G (by norm_num)
 apply H.congr'
 filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
 exact (scaled_exact hN).symm

def charges334:Charges:=⟨1,2,2,by norm_num,by norm_num,by norm_num⟩
def t334:Six:=![1,Complex.I,1,Complex.I,0,0]
def u334:Six:=![1/2,-Complex.I/2,0,0,1,Complex.I]
def v334:Six:=![0,0,1/2,-Complex.I/2,1/2,-Complex.I/2]

lemma actual_polar_nulls:scalar t334 t334=0 ∧ scalar u334 u334=0 ∧ scalar v334 v334=0:=by
 refine ⟨?_,?_,?_⟩ <;>norm_num [scalar,t334,u334,v334,Fin.sum_univ_succ] <;>ring_nf <;>simp [Complex.I_sq] <;>norm_num
lemma actual_polar_pairs:scalar t334 u334=1 ∧ scalar u334 v334=1 ∧ scalar t334 v334=1:=by
 refine ⟨?_,?_,?_⟩ <;>norm_num [scalar,t334,u334,v334,Fin.sum_univ_succ] <;>ring_nf <;>simp [Complex.I_sq] <;>norm_num

theorem actual_bulk_334{N:ℕ}(hN:0<N){x y w:AdS5CFT4.Protected.Witten.E4}(hxy:x≠y)(hyw:y≠w)(hxw:x≠w):
 unitWitten N charges334 t334 u334 v334 x y w=
 ((6/(N:ℝ)*angularShape charges334.data x y w:ℝ):ℂ):=by
 obtain ⟨ht,hu,hv⟩:=actual_polar_nulls
 obtain ⟨H1,H2,H3⟩:=actual_polar_pairs
 rw [normalized_all hN charges334 t334 u334 v334 ht hu hv hxy hyw hxw]
 unfold tensorInvariant
 rw [H1,H2,H3]
 norm_num [sites,charges334,Charges.k₁,Charges.k₂,Charges.k₃]

#print axioms actual_normalized
#print axioms planar_limit
#print axioms actual_bulk_334
end AdS5CFT4.Protected.Nonextremal334
