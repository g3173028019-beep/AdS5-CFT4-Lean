import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! A generic genuine first-order square-root limit, used for the
finite-N protected norm genus expansion. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Real Filter
open scoped Topology

lemma sqrt_difference_scaled (n x:ℝ)(hx:0≤x):
 n^2*(x-1)/(sqrt x+1)=n^2*(sqrt x-1):=by
 have H: (sqrt x+1)*(sqrt x-1)=x-1:=by
  calc _=(sqrt x)^2-1:=by ring
       _=_:=by rw [sq_sqrt hx]
 have K: sqrt x+1≠0:=ne_of_gt (by positivity)
 apply (div_eq_iff K).2
 calc _=n^2*((sqrt x+1)*(sqrt x-1)):=by rw [H]
      _=_:=by ring

lemma sqrt_first_general(u:ℕ→ℝ)(g:ℝ)
 (hU:Tendsto u atTop (𝓝 1))(hfirst:Tendsto (fun N:ℕ=>(N:ℝ)^2*(u N-1)) atTop (𝓝 g))
 (hnonneg:∀ᶠ N:ℕ in atTop,0≤u N):Tendsto (fun N:ℕ=>(N:ℝ)^2*(sqrt (u N)-1)) atTop (𝓝 (g/2)):=by
 have S:Tendsto (fun N:ℕ=>sqrt (u N)) atTop (𝓝 (sqrt 1)) := (continuous_sqrt.tendsto 1).comp hU
 rw [sqrt_one] at S
 have SD:Tendsto (fun N:ℕ=>sqrt (u N)+1) atTop (𝓝 (1+1)):=S.add tendsto_const_nhds
 have SD':Tendsto (fun N:ℕ=>sqrt (u N)+1) atTop (𝓝 2):=by convert SD using 1 <;>norm_num
 have H:Tendsto (fun N:ℕ=>(N:ℝ)^2*(u N-1)/(sqrt (u N)+1)) atTop (𝓝 (g/2)):=hfirst.div SD' (by norm_num)
 exact H.congr' (hnonneg.mono fun N hN=>sqrt_difference_scaled (N:ℝ) (u N) hN)

#print axioms sqrt_difference_scaled
#print axioms sqrt_first_general
end AdS5CFT4.Protected.OneBridge
