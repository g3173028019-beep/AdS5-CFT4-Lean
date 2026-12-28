import AdS5CFT4.Gauge.ROpticalUV

/-! # Exact convergent image expansion of the thermal excess
With t=ω/(2T)>0, the real conductivity in units of σDC is t·ratio(t).
Subtract the vacuum term t. The remainder is the sum of
2 Re[t e^{(-1+i)(n+1)t}], a representation suitable for an actual integral
sum rule rather than a pointwise numerical cancellation. -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics.Source
open Complex Filter Set
open scoped Topology

def ray (t:ℝ):=Complex.exp ((-1+I)*(t:ℂ))
def image (n:ℕ) (t:ℝ):=(t:ℂ)*ray t^(n+1)
def excess (t:ℝ):=t*ratio t-t
theorem ray_data (t:ℝ):
    ‖ray t‖=Real.exp (-t) ∧ (ray t).re=Real.exp (-t)*Real.cos t:=by
  simp [ray,norm_exp,exp_re,mul_re,mul_im]
private theorem frac {q:ℂ} (h:q≠1):1+2*(q/(1-q)).re=(1-Complex.normSq q)/(1-2*q.re+Complex.normSq q):=by
  have z:1-q≠0:=sub_ne_zero.mpr h.symm
  have d:1-2*q.re+Complex.normSq q=Complex.normSq (1-q):=by simp [normSq_apply];ring
  rw [d,Complex.div_re]
  have N:normSq (1-q)≠0:=mt normSq_eq_zero.mp z
  field_simp [N];simp [normSq_apply];ring

theorem expansion {t:ℝ} (pt:0<t):HasSum (fun n:ℕ=>2*(image n t).re) (excess t):=by
  let q:=ray t;let r:=Real.exp (-t)
  have n:‖q‖<1:=by rw [(ray_data t).1];exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr pt)
  have den:q≠1:=by intro e;rw [e,norm_one] at n;exact n.false
  have geom:=((hasSum_geometric_of_norm_lt_one n).mul_left ((t:ℂ)*q))
  have sum:HasSum (fun n:ℕ=>image n t) ((t:ℂ)*(q/(1-q))):=by
    convert geom using 1
    · funext k;change (t:ℂ)*q^(k+1)=(t:ℂ)*q*q^k;ring
    · ring
  have val:excess t=2*((t:ℂ)*(q/(1-q))).re:=by
    have e:=frac den
    have ns:normSq q=r^2:=by rw [←Complex.sq_norm,(ray_data t).1]
    rw [(ray_data t).2,ns] at e
    change 1+2*(q/(1-q)).re=(1-r^2)/(1-2*(r*Real.cos t)+r^2) at e
    unfold excess;rw [ratio_image pt]
    change t*((1-r^2)/(1-2*r*Real.cos t+r^2))-t=_
    rw [mul_assoc 2 r (Real.cos t),←e];simp [mul_re];ring
  rw [val];exact (Complex.reCLM.hasSum sum).mul_left 2

#print axioms expansion
end AdS5CFT4.Gauge.ROptics.Source
