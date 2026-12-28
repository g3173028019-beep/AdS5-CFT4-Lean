import AdS5CFT4.Moduli.D3DilatonMatching
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact subtracted Volterra equation in the crossover interval
a≤x≤1. For g=x⁴φ, g″−3g′/x+(1+a⁴/x⁴)g=0. A single integration
of g−K(x,t)g′ removes its first derivative; no uncontrolled matching
of an asymptotic pair at x=a enters the argument. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Near
open Complex Real Set MeasureTheory
open scoped Topology
def V(a t:ℝ):ℝ:=1+a^4/t^4
def K(x t:ℝ):ℝ:=(t-x^4/t^3)/4
structure Data (a:ℝ) where
  g : ℝ→ℂ
  v : ℝ→ℂ
  d : ∀t:ℝ,0<t→HasDerivAt g (v t) t
  dd : ∀t:ℝ,0<t→HasDerivAt v (3/(t:ℂ)*v t-(V a t:ℂ)*g t) t

theorem kernel_pos {x t:ℝ}(hx:0<x)(h:x≤t):0≤K x t ∧ K x t≤t/4 :=by
  unfold K
  have ht:0<t:=hx.trans_le h
  have l:x^4≤t^4:=by gcongr
  have e:x^4/t^3≤t:= (div_le_iff₀ (by positivity)).mpr (by nlinarith only [l])
  constructor <;> nlinarith [show 0≤x^4/t^3 by positivity]

theorem kernelJet(x:ℝ){t:ℝ}(ht:0<t):
    HasDerivAt (K x) ((1+3*x^4/t^4)/4) t :=by
  have f:=((hasDerivAt_id t).fun_sub ((hasDerivAt_const t (x^4)).div ((hasDerivAt_id t).pow 3) (by simpa using pow_ne_zero 3 ht.ne'))).div_const 4
  convert f using 1 <;> first | rfl | (simp [K,Pi.div_apply,Pi.pow_apply];field_simp <;>ring)

theorem near_integral {a x:ℝ} (D:Data a) (hx:0<x)(le:x≤1):
    D.g x=D.g 1-(K x 1:ℂ)*D.v 1-
      ∫t in x..1,(K x t:ℂ)*(V a t:ℂ)*D.g t :=by
  let F(t:ℝ):ℂ:=D.g t-(K x t:ℂ)*D.v t
  have der (t:ℝ)(ht:0<t):
      HasDerivAt F ((K x t:ℂ)*(V a t:ℂ)*D.g t) t :=by
    have dv:=(D.d t ht).fun_sub ((kernelJet x ht).ofReal_comp.fun_mul (D.dd t ht))
    have nz:(t:ℂ)≠0:=by exact_mod_cast ht.ne'
    convert dv using 1
    simp [K];field_simp <;>ring
  have cg:ContinuousOn D.g (uIcc x 1):=fun t ht↦(D.d t (hx.trans_le ((uIcc_of_le le) ▸ ht).1)).continuousAt.continuousWithinAt
  have ck:ContinuousOn (fun t↦(K x t:ℂ)) (uIcc x 1):=fun t ht↦
    ((kernelJet x (hx.trans_le ((uIcc_of_le le) ▸ ht).1)).ofReal_comp).continuousAt.continuousWithinAt
  have cv:ContinuousOn (fun t↦(V a t:ℂ)) (uIcc x 1):=by
    intro t h;have ht:0<t:=hx.trans_le ((uIcc_of_le le) ▸ h).1
    apply ContinuousAt.continuousWithinAt
    unfold V;fun_prop (disch:=positivity)
  have cf:ContinuousOn F (Icc x 1):=fun t ht↦(der t (hx.trans_le ht.1)).continuousAt.continuousWithinAt
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le le cf
    (fun t ht↦der t (hx.trans ht.1)) ((ck.mul cv|>.mul cg).intervalIntegrable)
  have zero:K x x=0:=by unfold K;field_simp <;>ring
  rw [e];dsimp [F]; rw [zero,Complex.ofReal_zero];ring

#print axioms near_integral
end AdS5CFT4.Moduli.Absorb.Near
