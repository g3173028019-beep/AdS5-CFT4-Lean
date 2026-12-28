import AdS5CFT4.Protected.ScalarKLRetardedCauchy
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Original n-subtracted spectral Stieltjes transform continued
to P=−s−iε. Euclidean subtraction and retarded sign conventions
are explicit. The polynomial prefactor's imaginary part cannot
make a contribution from an unbounded principal-value real part,
by the independently proved ε·coreTransform→0. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Set Real Complex Filter
open scoped Topology

def subtractedC(n:ℕ)(d:ℝ)(P:ℂ)(M μ:ℝ):ℂ:=
  (density d μ:ℂ)*(-(P-(M:ℂ)))^n/
    (((μ:ℂ)+P)*((μ:ℂ)+(M:ℂ))^n)
def retPole(s e:ℝ):ℂ:=-(s:ℂ)-Complex.I*(e:ℂ)
def prefactor(n:ℕ)(M s e:ℝ):ℂ:=((M+s:ℝ)+Complex.I*(e:ℂ))^n
def prefR(b:ℝ)(e:ℝ):ℕ→ℂ
  | 0 => 0
  | n+1 => ((b:ℂ)+Complex.I*(e:ℂ))*prefR b e n+Complex.I*(b:ℂ)^n
lemma prefactor_expansion(n:ℕ)(b e:ℝ):
    ((b:ℂ)+Complex.I*(e:ℂ))^n=(b:ℂ)^n+(e:ℂ)*prefR b e n:=by
  induction n with
  |zero=>simp [prefR]
  |succ n ih=>
    rw [pow_succ,pow_succ,ih,prefR]
    ring
lemma prefR_cont(b:ℝ)(n:ℕ):Continuous (fun e:ℝ=>prefR b e n):=by
  induction n with
  |zero=>exact continuous_const
  |succ n ih=>
    simp only [prefR]
    exact ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).mul ih).add continuous_const
lemma euclidean_literal(n:ℕ)(d P M μ:ℝ):
    subtractedC n d P M μ=(subtracted n d P M μ:ℝ):=by
  unfold subtractedC subtracted remainder
  push_cast;ring
lemma retarded_literal(n:ℕ)(d M s e μ:ℝ):
    subtractedC n d (retPole s e) M μ=prefactor n M s e*coreCauchy n d M s e μ:=by
  unfold subtractedC retPole prefactor coreCauchy spectralWeight retDen
  push_cast
  have E:-( -(s:ℂ)-Complex.I*(e:ℂ)-(M:ℂ))=(M:ℂ)+(s:ℂ)+Complex.I*(e:ℂ):=by ring
  have F:(μ:ℂ)+(-(s:ℂ)-Complex.I*(e:ℂ))=(μ:ℂ)-(s:ℂ)-Complex.I*(e:ℂ):=by ring
  rw [E,F]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
def retardedTransform(n:ℕ)(d M s e:ℝ):ℂ:=
  ∫μ,subtractedC n d (retPole s e) M μ ∂posMeasure
theorem retarded_L1(n:ℕ)(d M s e:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s)(he:0<e):
    Integrable (subtractedC n d (retPole s e) M) posMeasure:=by
  change Integrable (fun μ:ℝ=>subtractedC n d (retPole s e) M μ) posMeasure
  simp_rw [retarded_literal]
  exact (core_L1 n d M s e hd hn hM hs he).const_mul _
lemma retarded_factor(n:ℕ)(d M s e:ℝ):
    retardedTransform n d M s e=prefactor n M s e*coreTransform n d M s e:=by
  unfold retardedTransform coreTransform
  simp_rw [retarded_literal]
  rw [integral_const_mul]
lemma prefactor_error_limit(n:ℕ)(d M s:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s):
    Tendsto (fun e:ℝ=>prefR (M+s) e n*((e:ℂ)*coreTransform n d M s e))
      (𝓝[>] 0) (𝓝 0):=by
  have C:ContinuousAt (fun e:ℝ=>prefR (M+s) e n) 0:=(prefR_cont (M+s) n).continuousAt
  have H:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simpa using H.mul (scaled_core_limit n d M s hd hn hM hs)
theorem actual_retarded_cut(n:ℕ)(d M s:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s):
    Tendsto (fun e:ℝ=>(retardedTransform n d M s e).im) (𝓝[>] 0) (𝓝 (π*density d s)):=by
  have A: Tendsto (fun e:ℝ=>(M+s)^n*(coreTransform n d M s e).im) (𝓝[>] 0)
      (𝓝 ((M+s)^n*(π*spectralWeight n d M s))):=
    (core_im_limit n d M s hd hn hM hs).const_mul _
  have B:=Complex.continuous_im.continuousAt.tendsto.comp (prefactor_error_limit n d M s hd hn hM hs)
  have H:=A.add B
  have E:(M+s)^n*(π*spectralWeight n d M s)=π*density d s:=by
    unfold spectralWeight
    rw [add_comm s M]
    field_simp [show 0<M+s by positivity]
  simp only [Complex.zero_im,add_zero,E] at H
  apply H.congr'
  filter_upwards with e
  rw [retarded_factor,prefactor,prefactor_expansion]
  rw [add_mul]
  have X:(e:ℂ)*prefR (M+s) e n*coreTransform n d M s e=
      prefR (M+s) e n*((e:ℂ)*coreTransform n d M s e):=by ring
  rw [X,Complex.add_im,←Complex.ofReal_pow,Complex.mul_im]
  simp only [←Complex.ofReal_add,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Function.comp_apply]
/-- In the conventional retarded commutator sign where G_R is
minus the Euclidean-continued Cauchy transform, spectral
absorption −2 Im G_R is positive at positive frequency. -/
def retardedPhysical(n:ℕ)(d M s e:ℝ):ℂ:= -retardedTransform n d M s e
theorem actual_retarded_absorption(n:ℕ)(d M s:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hM:0<M)(hs:0<s):
    Tendsto (fun e:ℝ=>-2*(retardedPhysical n d M s e).im) (𝓝[>] 0) (𝓝 (2*π*density d s)) ∧
      0<2*π*density d s:=by
  constructor
  · have H:=(actual_retarded_cut n d M s hd hn hM hs).const_mul (2:ℝ)
    simpa [retardedPhysical,mul_assoc] using H
  · exact mul_pos (by positivity) (density_pos d s hd hs)
#print axioms retarded_L1
#print axioms actual_retarded_cut
#print axioms actual_retarded_absorption
end AdS5CFT4.Protected.ScalarKL
