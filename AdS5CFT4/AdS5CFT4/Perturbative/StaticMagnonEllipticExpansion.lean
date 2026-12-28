import AdS5CFT4.Perturbative.StaticMagnonEllipticLog
import AdS5CFT4.Perturbative.StaticMagnonEllipticE
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
/-! The first E coefficient follows from the actual differentiated
integral, the independently measured K constant, and a true right
derivative of the subtracted function at zero. No formal asymptotic
differentiation or interchange at the singular endpoint. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StaticMagnon.Elliptic
open Real Filter Set
open scoped Topology

def L(e:ℝ):ℝ:=Real.log 4-Real.log e/2
def R(e:ℝ):ℝ:=E e-1-e/2*L e+e/4

theorem K_L:Tendsto (fun e=>K e-L e) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have H:=K_log_limit.sub_const (Real.log 4)
  convert H using 1 <;>first | (funext e;unfold L;ring) | ring
theorem e_lim:Tendsto (fun e:ℝ=>e) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds

theorem eL_lim:Tendsto (fun e=>e*L e) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have A:Tendsto (fun e:ℝ=>e*Real.log e) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have C:ContinuousWithinAt (fun x:ℝ=>x*Real.log x) (Ioi 0) 0:=Real.continuous_mul_log.continuousAt.continuousWithinAt
    change Tendsto (fun e:ℝ=>e*Real.log e) (𝓝[>] (0:ℝ)) (𝓝 ((0:ℝ)*Real.log 0)) at C
    simpa only [zero_mul] using C
  have H:=(e_lim.mul_const (Real.log 4)).sub (A.div_const 2)
  convert H using 1 <;>first | (funext e;unfold L;ring) | ring
theorem R_zero:R 0=0:=by simp [R,E_zero]
theorem R_lim:Tendsto R (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have H:=((E_limit.sub_const 1).sub (eL_lim.div_const 2)).add (e_lim.div_const 4)
  convert H using 1 <;>first | (funext e;unfold R;ring) | norm_num

theorem L_jet {e:ℝ}(P:0<e):HasDerivAt L (-1/(2*e)) e:=by
  have J:=((Real.hasDerivAt_log P.ne').div_const 2).const_sub (Real.log 4)
  convert J using 1 <;>first | rfl | (field_simp [P.ne'] <;>ring)

theorem R_jet {e:ℝ}(P:0<e)(Q:e<1):
    HasDerivAt R ((K e-E e)/(2*(1-e))-L e/2+1/2) e:=by
  have A:=((E_deriv P Q).sub_const 1)
  have B:=((hasDerivAt_id e).div_const 2).mul (L_jet P)
  have C:=((A.sub B).add ((hasDerivAt_id e).div_const 4))
  convert C using 1 <;> first | rfl | (simp only [id_eq];field_simp [P.ne',sub_ne_zero.mpr (ne_of_gt Q)] <;>ring)
theorem R_deriv_rewrite {e:ℝ}(Q:e<1):
    (K e-E e)/(2*(1-e))-L e/2+1/2=
      ((K e-L e)-(E e-1)+e*(L e-1))/(2*(1-e)):=by
  field_simp [sub_ne_zero.mpr (ne_of_gt Q)] <;>ring

theorem small_event:∀ᶠ e:ℝ in 𝓝[>] (0:ℝ),0<e∧e<1:=by
  have H:∀ᶠ e:ℝ in 𝓝[>] (0:ℝ),e<1:=nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))
  exact (show ∀ᶠ e:ℝ in 𝓝[>] (0:ℝ),0<e from self_mem_nhdsWithin).and H

theorem R_deriv_lim:Tendsto (fun e=>deriv R e) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have A:=(K_L.sub (E_limit.sub_const 1)).add (eL_lim.sub e_lim)
  have B:=(e_lim.const_sub 1).const_mul (2:ℝ)
  have H:=A.div B (by norm_num)
  have J:Tendsto (fun e=>((K e-L e)-(E e-1)+e*(L e-1))/(2*(1-e))) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    convert H using 1
    · funext e
      change ((K e-L e)-(E e-1)+e*(L e-1))/(2*(1-e))=
        (K e-L e-(E e-1)+(e*L e-e))/(2*(1-e))
      ring
    · norm_num
  apply J.congr'
  exact small_event.mono (fun e he=>by
    change ((K e-L e)-(E e-1)+e*(L e-1))/(2*(1-e))=deriv R e
    rw [(R_jet he.1 he.2).deriv,R_deriv_rewrite he.2])

theorem R_right_derivative:HasDerivWithinAt R 0 (Ici 0) 0:=by
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioo 0 1)
      (fun x hx=>(R_jet hx.1 hx.2).differentiableAt.differentiableWithinAt) _ _ R_deriv_lim
  · rw [ContinuousWithinAt,R_zero]
    exact R_lim.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
  · exact small_event
theorem R_div_lim:Tendsto (fun e=>R e/e) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have H:=hasDerivWithinAt_iff_tendsto_slope.mp R_right_derivative
  have S:Ici (0:ℝ)\{0}=Ioi 0:=by ext x;simp [lt_iff_le_and_ne,ne_comm]
  rw [S] at H
  apply H.congr
  intro e
  rw [slope_def_field,R_zero,sub_zero,sub_zero]

end AdS5CFT4.Perturbative.StaticMagnon.Elliptic
#print axioms AdS5CFT4.Perturbative.StaticMagnon.Elliptic.R_div_lim
