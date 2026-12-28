import AdS5CFT4.Perturbative.StaticMagnonEllipticRemainder
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # The exact logarithmic constant in the singular K integral
The independently evaluated regular remainder and the exact base
integral each contribute log 2. Hence K(e)+½ log e→log 4 on e→0+.
No elliptic asymptotic is imported. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StaticMagnon.Elliptic
open Real Filter Set MeasureTheory
open scoped Topology

theorem a_cont:Continuous a:=by unfold a;fun_prop
theorem lim_cont:Continuous lim:=by
  have PP(t:ℝ):1+a t≠0:=by linarith [a_pos t]
  unfold lim
  exact (continuous_const.div a_cont (fun t=>(a_pos t).ne')).sub
    (continuous_id.div (a_cont.mul (continuous_const.add a_cont))
      (fun t=>mul_ne_zero (a_pos t).ne' (PP t)))

theorem a_jet(t:ℝ):HasDerivAt a (t/a t) t:=by
  have A:=((hasDerivAt_id t).pow 2).const_add 1
  have B:=A.sqrt (show 1+t^2≠0 by positivity)
  convert B using 1 <;>first | (funext x;simp [a]) | (simp [a];field_simp [(a_pos t).ne'] <;>ring)

def primitive(t:ℝ):ℝ:=Real.arsinh t-Real.log (1+a t)
theorem primitive_jet(t:ℝ):HasDerivAt primitive (lim t) t:=by
  have A:HasDerivAt Real.arsinh (1/a t) t:=by simpa [a,one_div] using Real.hasDerivAt_arsinh t
  have B:=((a_jet t).const_add 1).log (show 1+a t≠0 by linarith [a_pos t])
  have C:=A.sub B
  have G:1/a t-(t/a t)/(1+a t)=lim t:=by
    unfold lim
    field_simp [(a_pos t).ne',show 1+a t≠0 by linarith [a_pos t]] <;>ring
  rw [G] at C
  exact C
theorem lim_integral:(∫t in 0..1,lim t)=Real.log 2:=by
  have A:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun t _=>primitive_jet t) (lim_cont.intervalIntegrable _ _)
  rw [A]
  norm_num [primitive,Real.arsinh,a] <;>ring

theorem sqrt_scaled {e:ℝ}(P:0<e)(t:ℝ):
    Real.sqrt (1+(t/Real.sqrt e)^2)*Real.sqrt e=b e t:=by
  rw [←Real.sqrt_mul (by positivity : 0≤1+(t/Real.sqrt e)^2)]
  unfold b
  congr 1
  field_simp [(Real.sqrt_pos.mpr P).ne']
  rw [Real.sq_sqrt P.le]
  ring

def basePrimitive(e t:ℝ):ℝ:=Real.arsinh (t/Real.sqrt e)
theorem base_jet {e:ℝ}(P:0<e)(t:ℝ):HasDerivAt (basePrimitive e) (1/b e t) t:=by
  have A:HasDerivAt (fun x:ℝ=>x/Real.sqrt e) (1/Real.sqrt e) t:=by simpa using (hasDerivAt_id t).div_const (Real.sqrt e)
  have J:=(Real.hasDerivAt_arsinh (t/Real.sqrt e)).comp t A
  have H:(Real.sqrt (1+(t/Real.sqrt e)^2))⁻¹*(1/Real.sqrt e)=1/b e t:=by
    rw [←sqrt_scaled P t]
    simp [one_div,mul_inv_rev,mul_comm,mul_left_comm]
  rw [H] at J
  exact J
theorem base_eval {e:ℝ}(P:0<e):base e=Real.arsinh (1/Real.sqrt e):=by
  unfold base
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>base_jet P t) ((base_cont P).intervalIntegrable _ _)]
  simp [basePrimitive]

theorem base_log_identity {e:ℝ}(P:0<e):
    base e+Real.log e/2=Real.log (1+Real.sqrt (1+e)):=by
  rw [base_eval P,←Real.log_sqrt P.le,Real.arsinh,←Real.log_mul (by positivity) (Real.sqrt_pos.mpr P).ne']
  congr 1
  have S:=sqrt_scaled P 1
  rw [add_mul,S,b]
  rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr P).ne']
  norm_num [add_comm]

theorem base_log_limit:Tendsto (fun e=>base e+Real.log e/2) (𝓝[>] (0:ℝ)) (𝓝 (Real.log 2)):=by
  have H:Tendsto (fun e:ℝ=>e) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
  have A:Tendsto (fun e:ℝ=>Real.log (1+Real.sqrt (1+e))) (𝓝[>] (0:ℝ)) (𝓝 (Real.log 2)):=by
    have J:=(((H.const_add 1).sqrt).const_add 1).log (by norm_num : (1:ℝ)+Real.sqrt (1+0)≠0)
    norm_num at J
    exact J
  apply A.congr'
  exact (show ∀ᶠ e:ℝ in 𝓝[>] (0:ℝ),0<e from self_mem_nhdsWithin).mono (fun e he=>(base_log_identity he).symm)

theorem K_log_limit:Tendsto (fun e=>K e+Real.log e/2) (𝓝[>] (0:ℝ)) (𝓝 (Real.log 4)):=by
  have H:=base_log_limit.add rem_integral_limit
  rw [lim_integral,←Real.log_mul (by norm_num:(2:ℝ)≠0) (by norm_num:(2:ℝ)≠0)] at H
  norm_num at H
  apply H.congr'
  exact (show ∀ᶠ e:ℝ in 𝓝[>] (0:ℝ),0<e from self_mem_nhdsWithin).mono (fun e he=>by
    change base e+Real.log e/2+(∫t in 0..1,rem e t)=K e+Real.log e/2
    rw [K_decomp he];ring)

end AdS5CFT4.Perturbative.StaticMagnon.Elliptic
#print axioms AdS5CFT4.Perturbative.StaticMagnon.Elliptic.K_log_limit
