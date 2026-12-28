import AdS5CFT4.Protected.TenGreenLocalFlatAngularMeasure
/-! Joint physical local profile of a single high-level scalar
KK shell. The original measured S5 projector is (k+2)/(2π³)
times the literal Gegenbauer, as independently established in
TenGreenZonalProjector. Its multiplicity matches the ordinary R5
momentum-shell measure. No all-level interchange is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Local
open AdS5CFT4.Moduli.Multipoles Real Filter Set Complex MeasureTheory
open scoped Topology

def projector(k:ℕ)(θ:ℝ):ℂ:=((k:ℂ)+2)/(2*(π:ℂ)^3)*gegen k (Real.cos θ:ℂ) 1
def charge(k:ℕ):ℝ:=(k:ℝ)+2

lemma projector_read(k:ℕ)(θ:ℝ):
 projector k θ/((charge k:ℂ)^4)=
  ((1-(invCharge k:ℂ)^2)/(12*(π:ℂ)^3))*normalizedZ k θ:=by
 unfold projector normalizedZ charge invCharge
 rw [gegen_diag]
 push_cast
 have K1:(k:ℂ)+1≠0:=by exact_mod_cast (show (k:ℝ)+1≠0 by positivity)
 have K2:(k:ℂ)+2≠0:=by exact_mod_cast (show (k:ℝ)+2≠0 by positivity)
 have K3:(k:ℂ)+3≠0:=by exact_mod_cast (show (k:ℝ)+3≠0 by positivity)
 have P:(π:ℂ)≠0:=Complex.ofReal_ne_zero.mpr pi_ne_zero
 field_simp [K1,K2,K3,P] <;>ring

theorem true_shell_density:sphere4Area/(2*π)^5=1/(12*π^3):=by
 rw [true_area]
 field_simp [pi_ne_zero] <;>ring

theorem actual_projector_scaling{η:ℝ}(hη:0<η):
 Tendsto (fun k:ℕ=>projector k (η*invCharge k)/(charge k:ℂ)^4) atTop
 (𝓝 ((flatAngle η/(12*π^3):ℝ):ℂ)):=by
 have A:=actual_KK_angular hη
 have H:=Complex.continuous_ofReal.continuousAt.tendsto.comp (inv_charge_limit.mono_right nhdsWithin_le_nhds)
 have E:Tendsto (fun k:ℕ=>(1-(invCharge k:ℂ)^2)/(12*(π:ℂ)^3)) atTop
    (𝓝 (1/(12*(π:ℂ)^3))) :=by
   have Z:=((tendsto_const_nhds (x:=(1:ℂ))).sub (H.pow 2)).div_const (12*(π:ℂ)^3)
   simpa [Function.comp_def] using Z
 simp_rw [projector_read]
 have T:=E.mul A
 have Hlim:(1/(12*(π:ℂ)^3))*(flatAngle η:ℂ)=(flatAngle η/(12*π^3):ℝ):=by
   push_cast;ring
 rw [Hlim] at T
 exact T

theorem actual_product_profile{σ η:ℝ}(hσ:0<σ)(hη:0<η):
 Tendsto (fun k:ℕ=>(canonical k (σ*invCharge k):ℂ)*projector k (η*invCharge k)/
   (charge k:ℂ)^7) atTop
 (𝓝 (((sphere4Area/(2*π)^5)*flat σ*
   ((∫u:Axis.Sphere4,Axis.axisCos η u ∂Axis.angularMeasure)/sphere4Area):ℝ):ℂ)):=by
 rw [true_shell_density,Axis.true_flat_angular_average hη.ne']
 have A:=(Complex.continuous_ofReal.tendsto (flat σ)).comp (actual_KK_flat hσ)
 have B:=actual_projector_scaling hη
 have T:=A.mul B
 convert T using 2
 · rename_i k
   simp only [Function.comp_apply,Complex.ofReal_div,Complex.ofReal_pow]
   change _= (canonical k (σ*invCharge k):ℂ)/(charge k:ℂ)^3*
      (projector k (η*invCharge k)/(charge k:ℂ)^4)
   rw [div_mul_div_comm,←pow_add]
 · push_cast;ring

#print axioms true_shell_density
#print axioms actual_projector_scaling
#print axioms actual_product_profile
end AdS5CFT4.Protected.TenGreen.Local
