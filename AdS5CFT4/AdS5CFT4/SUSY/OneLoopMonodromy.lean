import AdS5CFT4.SUSY.OneLoopTwistCut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # Actual second-order monodromy of the tree-shifted twist-four spectrum
The two continuations log U ↦ log U ± 2πi are performed on each power
with its real tree anomalous shift. A sinc² bound interchanges the
infinite-spin sum with the inverse-central-charge limit. The exact
coefficient is four π² times the squared-log cut. This fixes the
nonlocal one-loop term in this channel, not a complete one-loop CFT. -/
open Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.OneLoopLC
open TwistFour Hahn

def branch (b:ℤ)(L g e:ℝ):ℂ:=Complex.exp (((e*g/2:ℝ):ℂ)*((L:ℂ)+(b:ℂ)*(2*π)*Complex.I))
def disco (L g e:ℝ):ℝ:=(branch 0 L g e-(branch 1 L g e+branch (-1) L g e)/2).re

theorem branches (L g e:ℝ):disco L g e=exp (e*g*L/2)*(1-cos (π*e*g)):=by
  have A(b:ℤ):(branch b L g e).re=exp (e*g*L/2)*cos (b*(π*e*g)):=by
    have E:((e*g/2:ℝ):ℂ)*((L:ℂ)+(b:ℂ)*(2*π)*Complex.I)=((e*g*L/2:ℝ):ℂ)+((b*(π*e*g):ℝ):ℂ)*Complex.I:=by push_cast;ring
    unfold branch;rw [E,Complex.exp_re];simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  unfold disco;rw [Complex.sub_re,Complex.div_ofNat_re,Complex.add_re,A,A,A];push_cast;simp [cos_neg];ring

def angular (L g e:ℝ):=exp (e*g*L/2)*(sinc (π*e*g/2))^2
def rawMode (U V e:ℝ)(i:ℕ):=disconnected (2*i)*spin (2*i) (1-V)*disco (log U) (gammaSG (2*i)) e
def observed (U V e:ℝ):=∑'i,rawMode U V e i

theorem chord (x:ℝ):1-cos x=(x^2/2)*(sinc (x/2))^2:=by
  by_cases X:x=0
  · simp [X]
  · have H: x/2≠0:=div_ne_zero X two_ne_zero
    rw [show cos x=cos (2*(x/2)) by ring_nf,cos_two_mul_eq_one_sub,sinc_of_ne_zero H];field_simp [X];ring

theorem factor (U V e:ℝ)(i:ℕ):rawMode U V e i=e^2*(4*π^2*mode V i*angular (log U) (gammaSG (2*i)) e):=by
  unfold rawMode mode angular;rw [branches,chord];ring

theorem gamma_bound (l:ℕ):|gammaSG l|≤4:=by
  unfold gammaSG;rw [abs_div,abs_of_pos (by positivity:(0:ℝ)<((l:ℝ)+1)*(l+6))]
  norm_num;apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [Nat.cast_nonneg (α:=ℝ) l,sq_nonneg (l:ℝ)]

theorem ang_norm (L:ℝ)(l:ℕ){e:ℝ}(h:|e|≤1):|angular L (gammaSG l) e|≤exp (2*|L|):=by
  unfold angular;rw [abs_mul,abs_of_pos (exp_pos _),abs_of_nonneg (sq_nonneg _)]
  have H: |e*gammaSG l*L/2|≤(1*4)*|L|/2:=by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))];gcongr;exact gamma_bound l
  have Z: e*gammaSG l*L/2≤2*|L|:=by linarith only [le_abs_self (e*gammaSG l*L/2),H]
  exact (mul_le_of_le_one_right (exp_pos _).le (by
    have J:=abs_sinc_le_one (π*e*gammaSG l/2);rw [←sq_abs];nlinarith only [J,abs_nonneg (sinc (π*e*gammaSG l/2))])).trans (exp_le_exp.mpr Z)

theorem actual_dDisc (U:ℝ){V:ℝ}(v:0<V)(h:V≤1):
    Tendsto (fun e↦observed U V e/e^2) (𝓝[≠] 0) (𝓝 (4*π^2*cut V)):=by
  let f:=fun e:ℝ↦fun i:ℕ↦4*π^2*mode V i*angular (log U) (gammaSG (2*i)) e
  let g:=fun i:ℕ↦4*π^2*mode V i
  have S:Summable g:=(all_spins v h).1.mul_left _
  have T:Tendsto (fun e↦∑'i,f e i) (𝓝[≠] 0) (𝓝 (∑'i,g i)):=by
    apply tendsto_tsum_of_dominated_convergence (bound:=fun i↦g i*exp (2*|log U|)) (S.mul_right _)
    · intro i;have C:Continuous (fun e↦f e i):=by unfold f angular;fun_prop (disch:=positivity)
      have J:f 0 i=g i:=by simp [f,g,angular]
      rw [←J];exact C.continuousAt.continuousWithinAt
    · have E:∀ᶠ e:ℝ in 𝓝[≠] 0,|e|≤1:=by
        apply eventually_nhdsWithin_of_eventually_nhds
        exact (continuous_abs.continuousAt.tendsto.eventually (gt_mem_nhds (by norm_num:|(0:ℝ)|<1))).mono (fun _ p↦p.le)
      filter_upwards [E] with e E i;unfold f g;rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity [mpos v h i]:0≤4*π^2*mode V i)]
      exact mul_le_mul_of_nonneg_left (ang_norm _ _ E) (by positivity [mpos v h i])
  have Y (e:ℝ)(p:e≠0):observed U V e/e^2=∑'i,f e i:=by
    unfold observed;simp_rw [factor];rw [tsum_mul_left];change e^2*(∑'i,f e i)/e^2=_;field_simp [p]
  rw [show 4*π^2*cut V=(∑'i,g i) by unfold cut g;rw [tsum_mul_left]]
  exact T.congr' (by filter_upwards [self_mem_nhdsWithin] with e p;exact (Y e p).symm)

#print axioms actual_dDisc
end AdS5CFT4.SUSY.OneLoopLC
