import AdS5CFT4.Gauge.LightconeMaxwellMode
import AdS5CFT4.Gauge.ChaosKruskal
/-! Confirm the actual ingoing branch, not just its Wronskian.
The static horizon logarithm of the Gauss prefactor cancels exactly
against the independently derived physical D3 tortoise clock.
The remaining EF scalar potential is genuinely differentiable
through the future horizon and nonzero there. -/
noncomputable section
namespace AdS5CFT4.Gauge.Lightcone
open Complex Filter Set AdS5CFT4.Gauge.Chaos
open scoped Topology

def efFactor(w x:ℝ):ℂ:=
  Complex.exp (I*(w:ℂ)*(Real.log (x/(x+1)):ℂ)+I*(w:ℂ)*(Real.arctan x:ℂ)-
    (w:ℂ)/2*(Real.log (1+x⁻¹^2):ℂ))
def efMode(w x:ℝ):ℂ:=efFactor w x*gauss w (zc ((x⁻¹^2:ℝ):ℂ))

theorem cancellation_log {x:ℝ}(h:1<x):
    Real.log ((x-1)/(x+1))-Real.log (1-x⁻¹^2)=2*Real.log (x/(x+1)):=by
  have xp:0<x:=by linarith
  have A:0<(x-1)/(x+1):=div_pos (by linarith) (by linarith)
  have B:0<1-x⁻¹^2:=by
    have P:x⁻¹<1:=(inv_lt_one₀ xp).mpr h
    have Q:0<x⁻¹:=inv_pos.mpr xp
    nlinarith
  have C:0<x/(x+1):=div_pos xp (by linarith)
  have E:Real.log ((x/(x+1))^2)=2*Real.log (x/(x+1)):=by simpa using Real.log_pow (x/(x+1)) 2
  rw [←Real.log_div A.ne' B.ne',←E]
  congr 1
  have D:x^2-1≠0:=by nlinarith
  field_simp [xp.ne',show x+1≠0 by linarith,B.ne',D]
  ring

theorem true_EF_clock {w x:ℝ}(h:1<x):
    Complex.exp (I*(w:ℂ)*(2*(tortoise x:ℂ)))*mode w (x⁻¹^2)=efMode w x:=by
  unfold mode efMode prefactor efFactor
  rw [←mul_assoc,←Complex.exp_add]
  congr 1
  congr 1
  unfold tortoise leftExp rightExp
  have E:=cancellation_log h
  have Z:((Real.log ((x-1)/(x+1)):ℂ)-(Real.log (1-x⁻¹^2):ℂ))=
    2*(Real.log (x/(x+1)):ℂ):=by exact_mod_cast E
  push_cast
  linear_combination (I*(w:ℂ)/2)*Z

theorem true_areal_EF_clock {L H w r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r):
    Complex.exp (I*(frequency L H w:ℂ)*((SKShear.rstar L H r:ℝ):ℂ))*
      arealMode H w r=efMode w (r/H):=by
  have P:1<r/H:=(lt_div_iff₀ hp).mpr (by simpa using hr)
  have R:compact H r=(r/H)⁻¹^2:=by unfold compact;rw [inv_div]
  unfold arealMode
  rw [R,frequency,SKShear.rstar]
  push_cast
  rw [show I*(2*H*w/L^2)*((L:ℂ)^2/H*tortoise (r/H))=
      I*(w:ℂ)*(2*(tortoise (r/H):ℂ)) by
      field_simp [Complex.ofReal_ne_zero.mpr hp.ne',Complex.ofReal_ne_zero.mpr lp.ne'] <;> ring]
  exact true_EF_clock P

theorem ef_regularity {w:ℝ}(wp:0<w):
    DifferentiableAt ℝ (efMode w) 1 ∧ efMode w 1≠0:=by
  have X:=hasDerivAt_id' (1:ℝ)
  have Xinv:HasDerivAt (fun x:ℝ=>x⁻¹) (-1) 1:=by
    convert X.inv one_ne_zero using 1 <;>first | (funext x;rfl) | norm_num
  have Xpow:HasDerivAt (fun x:ℝ=>x⁻¹^2) (-2) 1:=by
    convert Xinv.fun_mul Xinv using 1 <;>first | (funext x;ring) | norm_num
  have D1:HasDerivAt (fun x:ℝ=>x/(x+1)) (1/4) 1:=by
    convert X.fun_div (X.add_const 1) (by norm_num) using 1 <;>norm_num
  have L1:= (D1.log (by norm_num)).ofReal_comp
  have LA:HasDerivAt (fun x:ℝ=>(Real.arctan x:ℂ)) ((1/(1+(1:ℝ)^2):ℝ):ℂ) 1:=
    (Real.hasDerivAt_arctan 1).ofReal_comp
  have L2:=((Xpow.const_add 1).log (by norm_num)).ofReal_comp
  have A:DifferentiableAt ℝ (efFactor w) 1:=by
    unfold efFactor
    exact (((L1.const_mul (I*(w:ℂ))).fun_add (LA.const_mul (I*(w:ℂ)))).fun_sub
      (L2.const_mul ((w:ℂ)/2))).cexp.differentiableAt
  have B:HasDerivAt (fun x:ℝ=>zc ((x⁻¹^2:ℝ):ℂ)) 1 1:=by
    unfold zc
    convert (Xpow.ofReal_comp.const_sub (1:ℂ)).div_const 2 using 1 <;>norm_num
  have Z:zc ((1:ℝ)⁻¹^2:ℝ)=0:=by norm_num [zc]
  have G:HasDerivAt (gauss w) (gaussD w (zc ((1:ℝ)⁻¹^2:ℝ))) (zc ((1:ℝ)⁻¹^2:ℝ)):=
    (actual_gauss wp (by rw [Z];norm_num)).1
  have G0:HasDerivAt (fun x:ℝ=>gauss w (zc ((x⁻¹^2:ℝ):ℂ)))
      (gaussD w (zc ((1:ℝ)⁻¹^2:ℝ))*1) 1:=G.comp (h:=fun x:ℝ=>zc ((x⁻¹^2:ℝ):ℂ)) 1 B
  refine ⟨A.mul G0.differentiableAt,?_⟩
  unfold efMode
  rw [Z,gauss_at_horizon,mul_one]
  exact Complex.exp_ne_zero _

#print axioms true_areal_EF_clock
#print axioms ef_regularity
end AdS5CFT4.Gauge.Lightcone
