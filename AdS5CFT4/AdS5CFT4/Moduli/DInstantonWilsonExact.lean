import AdS5CFT4.Moduli.DInstantonWilsonRenormalized
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Moduli.DInstantonWilsonExact
open AdS5CFT4.Localization.VacuumStripMath
noncomputable section
theorem actual_force{Q Z:ℝ}(Q0:0≤Q)(Zp:0<Z):
 0<deriv (width Q) Z ∧ deriv (Eren Q) Z/deriv (width Q) Z=f (Q*Z^4) 1/Z^2:=by
 let R:=sqrt (1+Q*Z^4)
 have Rp:0<R:=by unfold R;positivity
 have R2:R^2=1+Q*Z^4:=by exact sq_sqrt (by positivity)
 have D:HasDerivAt (width Q) (2*widthConstant*(1+3*Q*Z^4)/R) Z:=by
   have A:=(((hasDerivAt_pow 4 Z).const_mul Q).const_add 1).sqrt (by positivity)
   unfold width f
   simp only [one_pow,mul_one]
   convert (((hasDerivAt_id Z).mul A).const_mul (2*widthConstant)) using 1
   · funext z; simp only [Pi.mul_apply,id_eq];ring
   · change 2*widthConstant*(1+3*Q*Z^4)/R=2*widthConstant*(1*R+Z*(Q*((4:ℝ)*Z^(4-1))/(2*R)))
     rw [show (4-1:ℕ)=3 by norm_num]
     field_simp [Rp.ne'] <;> nlinarith [congrArg (fun x:ℝ=>widthConstant*x) R2]
 have J:HasDerivAt (Eren Q) (2*widthConstant*(3*Q*Z^2+1/Z^2)) Z:=by
   unfold Eren
   convert ((((hasDerivAt_pow 3 Z).const_mul Q).sub ((hasDerivAt_id Z).inv Zp.ne')).const_mul (2*widthConstant)) using 1
   · funext z; simp only [Pi.sub_apply,Pi.inv_apply,id_eq,one_div]
   · norm_num [id_eq];left;ring
 rw [D.deriv,J.deriv]
 refine ⟨by positivity [widthConstant_pos],?_⟩
 have rr:f (Q*Z^4) 1=R:=by simp [f,R]
 rw [rr];field_simp [Rp.ne',Zp.ne',widthConstant_pos.ne',show 1+3*Q*Z^4≠0 by positivity] <;>ring
theorem force_read{Q Z:ℝ}(Q0:0≤Q)(Zp:0<Z):f (Q*Z^4) 1/Z^2=sqrt (Q+1/Z^4):=by
 apply (sq_eq_sq₀ (div_nonneg (fp (a:=Q*Z^4) (by positivity) 1).le (sq_nonneg _)) (sqrt_nonneg _)).mp
 rw [div_pow,f2 (by positivity:0≤Q*Z^4),sq_sqrt (by positivity)]
 simp only [one_pow,mul_one]
 field_simp [Zp.ne'] <;>ring
theorem slope_limit{Q:ℝ}(Qp:0<Q):Tendsto (fun Z=>f (Q*Z^4) 1/Z^2) atTop (𝓝 (sqrt Q)):=by
 have I:Tendsto (fun Z:ℝ=>1/Z^4) atTop (𝓝 0):=by simpa [one_div,inv_pow] using (tendsto_inv_atTop_zero:Tendsto (fun z:ℝ=>z⁻¹) atTop (𝓝 0)).pow 4
 have D:Tendsto (fun Z:ℝ=>Q+1/Z^4) atTop (𝓝 Q):=by simpa using I.const_add Q
 apply ((continuous_sqrt.continuousAt (x:=Q)).tendsto.comp D).congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with Z hp
 exact (force_read Qp.le hp).symm
theorem ratio_read{Q Z:ℝ}(Q0:0≤Q)(Zp:0<Z):Eren Q Z/width Q Z=(Q-1/Z^4)/sqrt (Q+1/Z^4):=by
 rw [←force_read Q0 Zp]
 unfold Eren width
 field_simp [Zp.ne',widthConstant_pos.ne',(fp (a:=Q*Z^4) (by positivity) 1).ne'] <;>ring
/-- Source normalization Q=q/lam and leading T_F L²=√lam/(2π). -/
theorem physical_tension{q lam:ℝ}(q0:0≤q)(lp:0<lam):
 (sqrt lam/(2*π))*sqrt (q/lam)=sqrt q/(2*π):=by
 rw [sqrt_div q0];field_simp [(sqrt_pos.mpr lp).ne',pi_ne_zero] <;>ring
#print axioms actual_force
#print axioms force_read
#print axioms slope_limit
#print axioms ratio_read
#print axioms physical_tension
end
end AdS5CFT4.Moduli.DInstantonWilsonExact
