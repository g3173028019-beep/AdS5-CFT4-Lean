import AdS5CFT4.Perturbative.NullWilsonExchange

/-! # Generalized Maldacena–Wilson cusp from the actual ray exchange

For unit timelike tangents with Lorentz rapidity β and internal straight-ray
polarizations separated by θ, the gauge and scalar Wick weights give
cosh β−cos θ. Use the one-loop 4d free gauge/scalar propagators with the
same normalization. Positive a,b label the incoming and outgoing half-rays;
b=a x exposes the logarithmic scale integral and an independent angular-ratio
integral. We integrate the latter before taking its upper cutoff to infinity.
Orientations use the positive timelike suppression convention. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp.Timelike
open Real Penrose AdS5CFT4.Moduli Filter Set
open scoped Topology Interval
set_option linter.unusedSimpArgs false

def u :=vec 1 0
def v (β : ℝ) :=vec (cosh β) (sinh β)
def delta (a b β : ℝ) :=vec (a+b*cosh β) (b*sinh β)
def internal (θ : ℝ) : ℝ×ℝ :=(cos θ,sin θ)
def ip (a b : ℝ×ℝ) :=a.1*b.1+a.2*b.2

theorem geometry (β θ a b : ℝ) :
    minkowski4 u u= -1 ∧ minkowski4 (v β) (v β)= -1 ∧ minkowski4 u (v β)= -cosh β ∧
    ip (internal θ) (internal θ)=1 ∧ ip (internal 0) (internal θ)=cos θ ∧
    -minkowski4 (delta a b β) (delta a b β)=a^2+b^2+2*a*b*cosh β :=by
  simp only [u,v,delta,mink,internal,ip,Real.cos_zero,Real.sin_zero]
  refine ⟨by norm_num,?_,by ring,?_,by ring,?_⟩
  · linear_combination -(Real.cosh_sq_sub_sinh_sq β)
  · linear_combination Real.sin_sq_add_cos_sq θ
  · linear_combination b^2*(Real.cosh_sq_sub_sinh_sq β)

def numerator (β θ : ℝ) := -minkowski4 u (v β)-ip (internal 0) (internal θ)
def denominator (β x : ℝ) :=1+x^2+2*x*cosh β
def angular (β θ x : ℝ) :=(cosh β-cos θ)/denominator β x
def exchange (g2 cr β θ a b : ℝ) :=
  g2*cr/(4*π^2)*numerator β θ / (-minkowski4 (delta a b β) (delta a b β))

theorem ray_jacobian {a : ℝ} (ha : a≠0) (g2 cr β θ x : ℝ) :
    exchange g2 cr β θ a (a*x)*a=g2*cr/(4*π^2)*a⁻¹*angular β θ x :=by
  obtain ⟨_,_,uv,_,nn,de⟩:=geometry β θ a (a*x)
  rw [exchange,numerator,uv,nn,de]
  have h : a^2+(a*x)^2+2*a*(a*x)*cosh β = a^2*denominator β x :=by unfold denominator;ring
  rw [h];simp only [angular,neg_neg,div_eq_mul_inv,mul_inv_rev,inv_pow]
  calc _ = g2*cr*(4*π^2)⁻¹*((cosh β-cos θ)*(denominator β x)⁻¹)*(a⁻¹*(a⁻¹*a)) :=by ring
       _ = _ :=by rw [inv_mul_cancel₀ ha];ring

theorem factor_den (β x : ℝ) :
    denominator β x=(x+exp (-β))*(x+exp β) :=by
  have e:=Real.exp_add (-β) β
  simp only [neg_add_cancel,Real.exp_zero] at e
  unfold denominator;rw [Real.cosh_eq];linear_combination e

def prim (β x : ℝ) := (log (x+exp (-β))-log (x+exp β))/(2*sinh β)
theorem primitive {β x : ℝ} (B : 0<β) (X : 0≤x) :
    HasDerivAt (prim β) (1/denominator β x) x :=by
  have n : 0<x+exp (-β):=by positivity
  have p : 0<x+exp β:=by positivity
  have H:=((((hasDerivAt_id' x).add_const (exp (-β))).log n.ne').sub
    (((hasDerivAt_id' x).add_const (exp β)).log p.ne')).div_const (2*sinh β)
  convert H using 1
  · rfl
  rw [factor_den];field_simp [n.ne',p.ne',(Real.sinh_pos_iff.2 B).ne']
  rw [Real.sinh_eq];ring

def angleCut (β θ R : ℝ) := ∫ x in 0..R,angular β θ x

theorem angle_finite {β R : ℝ} (B : 0<β) (hR : 0≤R) (θ : ℝ) :
    angleCut β θ R=(cosh β-cos θ)*(prim β R + β/sinh β) :=by
  have h (x : ℝ) (X : x∈uIcc 0 R) : 0≤x :=by rw [uIcc_of_le hR] at X;exact X.1
  have cont : ContinuousOn (fun x=>1/denominator β x) (uIcc 0 R) := by
    have d : Continuous (denominator β) :=by unfold denominator;fun_prop
    exact continuousOn_const.div d.continuousOn (fun x X=>by change denominator β x≠0;rw [factor_den];have :=h x X;positivity)
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x X=>primitive B (h x X)) cont.intervalIntegrable
  have p0 : prim β 0= -β/sinh β:=by unfold prim;simp;ring
  rw [angleCut,show (angular β θ)=(fun x=>(cosh β-cos θ)*(1/denominator β x)) by funext x;unfold angular;ring,
    intervalIntegral.integral_const_mul,I,p0];ring

theorem prim_limit (β : ℝ) : Tendsto (prim β) atTop (𝓝 0) :=by
  have inv:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have a:= (tendsto_const_nhds (x:=(1:ℝ))).add (inv.const_mul (exp (-β)))
  have b:= (tendsto_const_nhds (x:=(1:ℝ))).add (inv.const_mul (exp β))
  simp only [mul_zero,add_zero] at a b
  have h:=((Real.continuousAt_log (one_ne_zero : (1:ℝ)≠0)).tendsto.comp
    (show Tendsto (fun x=>(1+exp (-β)*x⁻¹)/(1+exp β*x⁻¹)) atTop (𝓝 1) by simpa only [div_one,Pi.div_def] using a.div b one_ne_zero)).div_const (2*sinh β)
  simp only [Real.log_one,zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  unfold prim;rw [←Real.log_div (by positivity) (by positivity)]
  dsimp only [Function.comp_apply];congr 2 <;>field_simp [X.ne'] <;>ring 

def gamma1 (g2 cr β θ : ℝ) := g2*cr/(4*π^2)*((cosh β-cos θ)*β/sinh β)
theorem angle_infinite {β : ℝ} (B : 0<β) (g2 cr θ : ℝ) :
    Tendsto (fun R=>g2*cr/(4*π^2)*angleCut β θ R) atTop (𝓝 (gamma1 g2 cr β θ)) :=by
  have h:=(((prim_limit β).add_const (β/sinh β)).const_mul (cosh β-cos θ)).const_mul (g2*cr/(4*π^2))
  simp only [zero_add] at h
  rw [show gamma1 g2 cr β θ=g2*cr/(4*π^2)*((cosh β-cos θ)*(β/sinh β)) by unfold gamma1;ring]
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR;rw [angle_finite B hR θ]

end AdS5CFT4.Perturbative.NullCusp.Timelike
#print axioms AdS5CFT4.Perturbative.NullCusp.Timelike.geometry
#print axioms AdS5CFT4.Perturbative.NullCusp.Timelike.angle_infinite
