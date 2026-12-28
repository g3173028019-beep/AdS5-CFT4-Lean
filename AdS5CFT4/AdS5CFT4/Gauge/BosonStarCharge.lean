import AdS5CFT4.Gauge.BosonStarLeading
import AdS5CFT4.Moduli.D3GlobalCasimirUV
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Leading charge of the exact disk phase isometry, using the actual
positive normalizable mode with the center amplitude convention.
Global energy is the asymptotic relative Brown–York mass above Casimir;
the independent old Schwarzschild normalization is applied to the mass
coefficient once its falloff and faster lapse correction are established. -/
noncomputable section
namespace AdS5CFT4.Gauge.BosonStar
open Real Filter Set MeasureTheory AdS5CFT4.Moduli
open scoped Topology

def z(r:ℝ):ℝ:=1/F0 r
theorem z_top:Tendsto z atTop (𝓝 0):=by
  have Q:Tendsto F0 atTop atTop:=by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (|b|+1)] with r hr
    unfold F0
    have E: b≤|b|:=le_abs_self b
    have R: 0≤r:=by linarith [abs_nonneg b]
    nlinarith [sq_nonneg (r-1)]
  change Tendsto (fun r:ℝ=>1/F0 r) atTop (𝓝 0)
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp Q

theorem mass_asymptotic(r:ℝ):m2 r=2/9-2/3*(z r)^2+4/9*(z r)^3:=by
  unfold m2 z
  field_simp [(F0_pos r).ne'];unfold F0;ring

theorem fixed_boundary: Tendsto m2 atTop (𝓝 (2/9)) ∧ Tendsto d2 atTop (𝓝 0) ∧
    Tendsto (fun r=>r^4*ground r) atTop (𝓝 1) ∧ Tendsto (fun r=>r^4*d2 r) atTop (𝓝 0):=by
  have Z:=z_top
  have M:=(((Z.pow 2).const_mul (-2/3)).const_add (2/9)).add ((Z.pow 3).const_mul (4/9))
  have D: d2=(fun r=> (z r)^4/3):=by
    funext r;unfold d2 z;ring
  have P:(fun r=>r^4*ground r)=(fun r=>(1-z r)^2):=by
    funext r;unfold ground z
    field_simp [(F0_pos r).ne'];unfold F0;ring
  have E:(fun r=>r^4*d2 r)=(fun r=>(1-z r)^2*(z r)^2/3):=by
    funext r;unfold d2 z
    field_simp [(F0_pos r).ne'];unfold F0;ring
  refine ⟨?_,?_,?_,?_⟩
  · have H: (fun r=>2/9+(-2/3)*(z r)^2+4/9*(z r)^3)=m2:=by
      funext r;rw [mass_asymptotic];ring
    rw [H] at M
    norm_num at M ⊢;exact M
  · rw [D];simpa using (Z.pow 4).div_const 3
  · rw [P];simpa using ((tendsto_const_nhds (x:= (1:ℝ))).sub Z).pow 2
  · rw [E];simpa using ((((tendsto_const_nhds (x:=(1:ℝ))).sub Z).pow 2).mul (Z.pow 2)).div_const 3

def weight(r:ℝ):ℝ:=r^3*(ground r)^2/F0 r
def primitive(r:ℝ):ℝ:= -1/(6*F0 r^3)+1/(8*F0 r^4)
theorem primitive_jet(r:ℝ):HasDerivAt primitive (weight r) r:=by
  have P:HasDerivAt (fun s=> -1/(6*F0 s^3)) _ r:=
    (hasDerivAt_const r (-1:ℝ)).div (((F0_jet r).pow 3).const_mul 6)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (F0_pos r).ne'))
  have Q:HasDerivAt (fun s=>1/(8*F0 s^4)) _ r:=
    (hasDerivAt_const r (1:ℝ)).div (((F0_jet r).pow 4).const_mul 8)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (F0_pos r).ne'))
  convert P.add Q using 1
  · rfl
  · unfold weight ground;field_simp [(F0_pos r).ne'];unfold F0;ring
theorem primitive_top:Tendsto primitive atTop (𝓝 0):=by
  have E:primitive=(fun r=> -(z r)^3/6+(z r)^4/8):=by
    funext r;unfold primitive z;ring
  rw [E]
  simpa using ((z_top.pow 3).neg.div_const 6).add ((z_top.pow 4).div_const 8)
theorem genuine_phase_weight:(∫r:ℝ in Ioi 0,weight r)=1/24:=by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _=>primitive_jet r)
    (fun r hr=>by unfold weight;have P:=F0_pos r;have R:0≤r:=le_of_lt hr;positivity) primitive_top]
  norm_num [primitive,F0]

/-- Phase Noether density: metric on the canonical disk pulls back to
K(ρ)(dρ²+ρ² dϑ²); the actual canonical momentum on fixed radial t-slice
is κ r³ exp(d) ω Kρ²/F. At O(ε²) this is κ·4×weight. -/
def phaseMomentum(G r:ℝ):ℝ:=1/(16*π*G)*4*weight r
def charge2(G:ℝ):ℝ:=2*π^2*(∫r:ℝ in Ioi 0,phaseMomentum G r)
def energy2(G:ℝ):ℝ:=Global.Casimir.absoluteEnergy 1 (2/9) G-
  Global.Casimir.absoluteEnergy 1 0 G

theorem actual_relative_mass_charge {G:ℝ}(gp:0<G):
    energy2 G=π/(12*G) ∧ charge2 G=π/(48*G) ∧ energy2 G=4*charge2 G:=by
  have E:energy2 G=π/(12*G):=by
    unfold energy2
    rw [Global.Casimir.absolute_energy_actual (by norm_num) gp,
      Global.Casimir.absolute_energy_actual (by norm_num) gp]
    norm_num;ring
  have Q:charge2 G=π/(48*G):=by
    unfold charge2 phaseMomentum
    simp only [←mul_assoc,integral_const_mul,genuine_phase_weight]
    field_simp [gp.ne',pi_pos.ne'] <;>ring
  exact ⟨E,Q,by rw [E,Q];ring⟩

#print axioms fixed_boundary
#print axioms genuine_phase_weight
#print axioms actual_relative_mass_charge
end AdS5CFT4.Gauge.BosonStar
