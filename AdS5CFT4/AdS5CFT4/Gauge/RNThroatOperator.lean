import AdS5CFT4.Gauge.RNThroatScaling

/-! # True inner mass and finite-temperature AdS₂ response
The limiting equation is for the invariant RN electric vector after
Einstein mixing, not for a massless probe photon. The two static powers
are y and y⁻² (m²L₂²=2, Δ=2 in the standard quantization). -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVector.IR
open Complex Filter Set AdS5CFT4.Moduli Charge
open scoped Topology
def outerOp (L H a b ε y:ℝ) (s A D E:ℂ):=
  (coord H ε y*F L H a b ε y/ε^2:ℝ)*E+
    ((F L H a b ε y+coord H ε y*F1 L H a b ε y)/ε:ℝ)*D+
    2*s*(coord H ε y:ℂ)*D+(ε:ℂ)*s*A-(4*a^2/(coord H ε y)^5:ℝ)*A
def innerOp (L b y:ℝ) (s A D E:ℂ):=
  (y^2-b^2:ℝ)*E+2*((y:ℂ)+(radius2 L:ℂ)*s)*D-2*A
def temperature (L b:ℝ):=b/(2*Real.pi*radius2 L)

theorem operator_limit {L H a:ℝ} (hL:0<L) (hH:0<H) (ha:a^2*L^2=6*H^6)
    (b y:ℝ) (s A D E:ℂ):
    Tendsto (fun ε=>outerOp L H a b ε y s A D E) (𝓝[>] 0)
      (𝓝 ((H/radius2 L:ℝ)*innerOp L b y s A D E)):=by
  have eps:Tendsto (fun ε:ℝ=>ε) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have cf:=coeff_limit hL hH ha b y
  have r:=chart_limit H y
  let toC {f:ℝ→ℝ} {z:ℝ} (d:Tendsto f (𝓝[>] 0) (𝓝 z)):=continuous_ofReal.continuousAt.tendsto.comp d
  have u:=((toC (r.mul cf.1)).mul_const E).add ((toC ((eps.mul cf.1).add (r.mul cf.2))).mul_const D)
  have m:= (tendsto_const_nhds (x:=4*a^2)).div (r.pow 5) (pow_ne_zero _ hH.ne')
  have o:=((u.add (((toC r).const_mul (2*s)).mul_const D)).add (((toC eps).mul_const s).mul_const A)).sub ((toC m).mul_const A)
  have mass:4*a^2/H^5=2*H/radius2 L:=by unfold radius2;field_simp [hL.ne',hH.ne'];linear_combination 4*ha
  simp only [zero_mul,zero_add,ofReal_zero] at o;rw [mass] at o
  let R:=radius2 L
  have rr:(R:ℂ)≠0:=ofReal_ne_zero.mpr (show radius2 L≠0 by unfold radius2;positivity)
  convert o using 1
  · funext ε;dsimp only [outerOp,Function.comp_apply,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.div_apply]
    by_cases e:ε=0
    · simp [e]
    · push_cast;field_simp [ofReal_ne_zero.mpr e] <;>ring
  · congr 1;unfold innerOp;push_cast;field_simp [show (radius2 L:ℂ)≠0 from rr] <;>ring

theorem temperature_limit {L H a:ℝ} (hL:0<L) (hH:0<H) (ha:a^2*L^2=6*H^6) (b:ℝ):
    Tendsto (fun ε:ℝ=>Tcharged L (coord H ε b) a/ε) (𝓝[>] 0) (𝓝 (temperature L b)):=by
  have v:=((coeff_limit hL hH ha b b).2).div_const (4*Real.pi)
  rw [show temperature L b=(2*b/radius2 L)/(4*Real.pi) by unfold temperature;ring]
  apply v.congr';filter_upwards [(chart_limit H b).eventually (Ioi_mem_nhds hH)] with ε h
  unfold Tcharged F1 jetF horizonM;field_simp [show coord H ε b≠0 from (show 0<coord H ε b from h).ne'] <;>ring

def indicial (n:ℝ):=n*(n-1)+2*n-2
theorem static_exponents (n:ℝ):indicial n=0 ↔ n=1 ∨ n= -2:=by
  rw [show indicial n=(n-1)*(n+2) by unfold indicial;ring,mul_eq_zero];constructor <;> rintro (h|h)
  · left;linarith
  · right;linarith
  · left;linarith
  · right;linarith

/-- In a horizon-regular EF chart, this unit-source solution is polynomial
even with a nonzero inner black-hole temperature. -/
def ingoing (L:ℝ) (s:ℂ) (y:ℝ):=(y:ℂ)+(radius2 L:ℂ)*s
theorem ingoing_solution (L b:ℝ) (s:ℂ) (y:ℝ):
    HasDerivAt (ingoing L s) 1 y ∧
    innerOp L b y s (ingoing L s y) (deriv (ingoing L s) y) (deriv (deriv (ingoing L s)) y)=0:=by
  have d (z:ℝ):HasDerivAt (ingoing L s) 1 z:=((hasDerivAt_id' z).ofReal_comp).add_const _
  have q:deriv (ingoing L s)=fun _=>1:=funext (fun z=>(d z).deriv)
  exact ⟨d y,by rw [q,deriv_const];unfold innerOp ingoing;ring⟩
theorem inner_source (L:ℝ) (s:ℂ):Tendsto (fun y:ℝ=>ingoing L s y/(y:ℂ)) atTop (𝓝 1):=by
  have z:Tendsto (fun y:ℝ=>1/y) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have c:= (continuous_ofReal.continuousAt.tendsto.comp z).const_mul ((radius2 L:ℂ)*s)
  have q:=(tendsto_const_nhds (x:=(1:ℂ))).add c
  simp only [ofReal_zero,mul_zero,add_zero] at q
  apply q.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with y py
  unfold ingoing;dsimp;push_cast;field_simp [ofReal_ne_zero.mpr py.ne'] <;>ring
#print axioms operator_limit
#print axioms temperature_limit
#print axioms ingoing_solution
end AdS5CFT4.Gauge.RNVector.IR
