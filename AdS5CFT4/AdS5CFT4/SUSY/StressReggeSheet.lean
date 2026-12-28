import AdS5CFT4.SUSY.TwistSixRegularPieces
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # The stress conformal block on its actual second sheet
The chiral spin-two seed is identified with the convergent ₂F₁(3,3;6)
on the Euclidean interval. A logarithm lifted along a closed winding of
one cross-ratio (the other fixed) gives its *signed* monodromy.
Normalization: Afkhami-Jeddi–Hartman–Kundu–Tajdini, 1709.03597, (B.7–8).
No assertion of stress dominance of a whole CFT four-point function. -/
open Real Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace AdS5CFT4.SUSY.StressRegge
open Blocks MixedCut OneLoopLC PositiveBlock

def F (z:ℂ):=(gauss 3 3 6).sum z
def closed (z L:ℂ):=(90*z*(z-2)-30*(z^2-6*z+6)*L)/z^5
def seed (z L:ℂ):=z^3*closed z L
def eu (z:ℂ):=closed z (Complex.log (1-z))

theorem eu_real {x:ℝ}(p:0<x)(q:x<1):F x=eu x:=by
  have H:=low_form (V:=1-x) (by linarith) (by linarith)
  rw [sub_sub_cancel] at H
  have S:lowsub x=90*x*(x-2):=by norm_num [lowsub,pfx,c1,OneLoopLC.seq,sum_range_succ];ring
  rw [S] at H
  have T:=complex_series (h:=3) (by norm_num) p.le q
  norm_num at T
  rw [←MixedDesc.f_agree p.le q] at T
  change (gauss 3 3 6).sum (x:ℂ)=_
  rw [←T,H];unfold eu closed lowlog
  rw [←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_log (by linarith)]
  push_cast;ring

theorem gauss_an {z:ℂ}(h:‖z‖ₑ<1):AnalyticAt ℂ F z:=by
  have R:=gauss_radius 3 3 6 (by intro n t;have a:=congrArg Complex.re t;simp at a;linarith [Nat.cast_nonneg (α:=ℝ) n])
  exact ((gauss 3 3 6).hasFPowerSeriesOnBall (zero_lt_one.trans_le R)).analyticAt_of_mem (by simpa using h.trans_le R)

theorem germ {x:ℝ}(p:0<x)(q:x<1):F=ᶠ[𝓝 (x:ℂ)] eu:=by
  have h:‖(x:ℂ)‖ₑ<1:=by apply ENNReal.coe_lt_coe.mpr;change ‖(x:ℂ)‖<1;simpa [Complex.norm_real,abs_of_pos p] using q
  have L:1-(x:ℂ)∈Complex.slitPlane:=by apply Or.inl;simp;linarith
  have A:AnalyticAt ℂ eu (x:ℂ):=by
    have hL:AnalyticAt ℂ (fun z:ℂ↦Complex.log (1-z)) (x:ℂ):=(analyticAt_const.sub analyticAt_id).clog L
    have nz:(x:ℂ)^5≠0:=pow_ne_zero _ (Complex.ofReal_ne_zero.mpr p.ne')
    unfold eu closed;fun_prop (disch := first | assumption | positivity)
  apply ((gauss_an h).frequently_eq_iff_eventually_eq A).mp
  have T:Tendsto (fun r:ℝ↦(r:ℂ)) (𝓝[>] x) (𝓝[≠] (x:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (z:x<r)
    change (r:ℂ)≠(x:ℂ);exact_mod_cast z.ne'
  have E:∀ᶠ (r:ℝ) in 𝓝[>] x,F (r:ℂ)=eu r:=by
    filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds q).filter_mono nhdsWithin_le_nhds] with r (k:x<r) hr
    exact eu_real (p.trans k) hr
  exact T.frequently E.frequently

def path (r t:ℝ):ℂ:=1-r*Complex.exp ((t:ℂ)*Complex.I)
def lift (r t:ℝ):ℂ:=(Real.log r:ℝ)+(t:ℂ)*Complex.I
theorem lifted {r:ℝ}(p:0<r)(t:ℝ):Complex.exp (lift r t)=1-path r t:=by
  simp [lift,path,Complex.exp_add,←Complex.ofReal_exp,Real.exp_log p]

theorem avoids {r:ℝ}(p:0<r)(q:r<1)(t:ℝ):path r t≠0 ∧ path r t≠1:=by
  have H:‖(r:ℂ)*Complex.exp ((t:ℂ)*Complex.I)‖=r:=by
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  constructor
  · intro E;unfold path at E
    rw [←sub_eq_zero.mp E,norm_one] at H;linarith
  · intro E;unfold path at E
    have Z:(r:ℂ)*Complex.exp ((t:ℂ)*Complex.I)=0:=by linear_combination -E
    rw [Z,norm_zero] at H;linarith

theorem turns (r:ℝ):path r 0=1-r ∧ path r (2*π)=1-r ∧
    lift r 0=(Real.log r:ℂ) ∧ lift r (2*π)=(Real.log r:ℂ)+2*(π:ℂ)*Complex.I:=by
  simp [path,lift,Complex.exp_two_pi_mul_I]

/-- Full 4d antisymmetrized (Δ=4,J=2) block times both scalar Ward coefficients.
For the conserved stress wave k₀=1 and k₆=z³₂F₁(3,3;6;z). -/
def block (dψ dO C:ℝ)(z b L M:ℂ):=
  -(dψ*dO:ℂ)/(9*C*(π:ℂ)^4)*(z*b/(z-b))*(seed z L-seed b M)
def blockEU (dψ dO C:ℝ)(z b:ℂ):=
  -(dψ*dO:ℂ)/(9*C*(π:ℂ)^4)*(z*b/(z-b))*(z^3*F z-b^3*F b)
def blockPath (dψ dO C r b t:ℝ):=block dψ dO C (path r t) b (lift r t) (Real.log (1-b))
def jump (dψ dO C:ℝ)(z b:ℂ):=
  (20*Complex.I*dψ*dO)/(3*C*(π:ℂ)^3)*b/(z*(z-b))*(z^2-6*z+6)

theorem starts (dψ dO C:ℝ){r b:ℝ}(p:0<r)(q:r<1)(u:0<b)(v:b<1):
    blockPath dψ dO C r b 0=blockEU dψ dO C (1-r) b:=by
  have A:=eu_real (x:=1-r) (by linarith) (by linarith)
  push_cast at A
  simp only [blockPath,(turns r).1,(turns r).2.2.1,blockEU,block,seed,A,eu_real u v,eu]
  rw [sub_sub_cancel,←Complex.ofReal_log p.le]
  have K:Complex.log (1-(b:ℂ))=(Real.log (1-b):ℂ):=by exact_mod_cast (Complex.ofReal_log (show 0≤1-b by linarith)).symm
  rw [K]

theorem monodromy (dψ dO C:ℝ)(z b L M:ℂ)(p:z≠0):
    block dψ dO C z b (L+2*(π:ℂ)*Complex.I) M-block dψ dO C z b L M=jump dψ dO C z b:=by
  unfold block seed closed jump
  have pp:(π:ℂ)≠0:=Complex.ofReal_ne_zero.mpr pi_ne_zero
  by_cases h:(C:ℂ)=0
  · rw [h];simp
  by_cases k:z=b
  · subst b;simp
  field_simp [h,sub_ne_zero.mpr k,p,pp];ring

theorem wound (dψ dO C:ℝ){r b:ℝ}(p:0<r)(q:r<1)(u:0<b)(v:b<1):
    blockPath dψ dO C r b (2*π)-blockEU dψ dO C (1-r) b=jump dψ dO C (1-r) b:=by
  rw [←starts dψ dO C p q u v];unfold blockPath
  rw [(turns r).1,(turns r).2.1,(turns r).2.2.1,(turns r).2.2.2]
  apply monodromy;exact sub_ne_zero.mpr (by exact_mod_cast q.ne')

#print axioms germ
#print axioms eu_real
#print axioms wound
end AdS5CFT4.SUSY.StressRegge
