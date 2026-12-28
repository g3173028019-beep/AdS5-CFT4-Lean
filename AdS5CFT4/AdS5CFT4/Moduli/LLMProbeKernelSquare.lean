import AdS5CFT4.Moduli.LLMPoissonMass
/-! True L² planar norm of the existing positive-height LLM Poisson
kernel. This will sharpen the finite-rank fluctuation bound using
the Pauli-limited coherent density, not only a pointwise envelope. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Real MeasureTheory Filter Set
open scoped Topology
def squarePrim(y r:ℝ):ℝ:= -y^4/(6*π^2*(r^2+y^2)^3)
theorem square_prim_jet{y:ℝ}(hy:0<y)(r:ℝ):
 HasDerivAt (squarePrim y) (r*(rad y r)^2) r:=by
 have dd:=((((hasDerivAt_id r).fun_pow 2).add_const (y^2)).fun_pow 3).const_mul (6*π^2)
 apply ((hasDerivAt_const r (-y^4)).div dd (by positivity)).congr_deriv
 unfold rad
 norm_num
 field_simp [Real.pi_ne_zero,show r^2+y^2≠0 by positivity]
 <;>ring
theorem square_prim_top(y:ℝ):Tendsto (squarePrim y) atTop (𝓝 0):=by
 have power:Tendsto (fun r:ℝ=>r^2+y^2) atTop atTop:=
  tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop (n:=2) (by decide))
 have J:Tendsto (fun r:ℝ=>(r^2+y^2)^3) atTop atTop:=(tendsto_pow_atTop (n:=3) (by decide)).comp power
 have inv:=tendsto_inv_atTop_zero.comp J
 have H:=inv.const_mul (-y^4/(6*π^2))
 simp only [mul_zero] at H
 apply H.congr
 intro r
 unfold squarePrim
 simp only [Function.comp_apply,div_eq_mul_inv,mul_inv_rev]
 ring
theorem square_radial_read{y:ℝ}(hy:0<y):
 IntegrableOn (fun r=>r*(rad y r)^2) (Ioi 0) ∧
 (∫r in Ioi 0,r*(rad y r)^2)=1/(6*π^2*y^2):=by
 have A:=square_prim_jet hy
 have P(r:ℝ)(hr:r∈Ioi (0:ℝ)):0≤r*(rad y r)^2:=mul_nonneg hr.le (sq_nonneg _)
 have I:=integrableOn_Ioi_deriv_of_nonneg (A 0).continuousAt.continuousWithinAt (fun r _=>A r) P (square_prim_top y)
 have E:=integral_Ioi_of_hasDerivAt_of_tendsto (A 0).continuousAt.continuousWithinAt (fun r _=>A r) I (square_prim_top y)
 refine ⟨I,E.trans ?_⟩
 unfold squarePrim
 norm_num
 field_simp [hy.ne',pi_ne_zero]
 <;>ring
theorem square_kernel_int{y:ℝ}(hy:0<y):Integrable (fun z:ℂ=>(K y z)^2):=by
 have C:Continuous (K y):=by
  unfold K rad
  have D:Continuous (fun z:ℂ=>π*(‖z‖^2+y^2)^2):=by fun_prop
  have Z(z:ℂ):π*(‖z‖^2+y^2)^2≠0:=by positivity
  exact continuous_const.div D Z
 have B(z:ℂ):‖K y z‖≤1/(π*y^2):=by
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold K rad;positivity)]
  unfold K rad
  calc
   _≤y^2/(π*(y^2)^2):=div_le_div_of_nonneg_left (sq_nonneg y) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg y) (by linarith [sq_nonneg ‖z‖]) 2) pi_pos.le)
   _=_:=by field_simp [pi_ne_zero,hy.ne']
 simpa [pow_two] using (K_int hy).mul_bdd C.aestronglyMeasurable (Filter.Eventually.of_forall B)
theorem square_kernel_exact{y:ℝ}(hy:0<y):(∫z:ℂ,(K y z)^2)=1/(3*π*y^2):=by
 rw [show (fun z:ℂ=>(K y z)^2)=fun z:ℂ=>(rad y ‖z‖)^2 from rfl,
    planar_radial (fun r=>rad y r^2),(square_radial_read hy).2]
 field_simp [hy.ne',pi_ne_zero]
 <;>ring
#print axioms square_kernel_int
#print axioms square_kernel_exact
end AdS5CFT4.Moduli.LLM.Probe
