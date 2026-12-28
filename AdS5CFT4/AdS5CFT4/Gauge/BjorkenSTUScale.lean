import AdS5CFT4.Gauge.BjorkenSTUState
/-! Exact homogeneous scaling of the true nonlinear STU state, with
three independent charge densities (not equal-charge restriction).
Density scaling u³ implies energy scaling u⁴ and physical T, μ scaling u.
The underlying horizon scales u and geometric q_i scales u². -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real AdS5CFT4.Moduli.STU
def scaleJ (u:ℝ) (j:Charge):Charge:=fun i=>u^3*j i
theorem scaled_energy0 {u s:ℝ} (up:0<u) (sp:0<s) (j:Charge):
    energy0 (u^3*s) (scaleJ u j)=u^4*energy0 s j:=by
  have hs:0<u^3*s:=by positivity
  apply (pow_left_inj₀ (energy_pos _ _).le (show 0≤u^4*energy0 s j by positivity [energy_pos s j]) (by decide : (3:ℕ)≠0)).mp
  rw [energy_cube hs, show (u^4*energy0 s j)^3=(u^4)^3*(energy0 s j)^3 by rw [mul_pow], energy_cube sp]
  unfold scaleJ
  field_simp [sp.ne',up.ne'] <;>ring
theorem scaled_factor {u s:ℝ} (up:0<u) (sp:0<s) (j:Charge):
    stuFactor (u^3*s) (scaleJ u j)=stuFactor s j:=by
  have P(i:Fin 3):s^2+j i^2≠0:=(show 0<s^2+j i^2 by positivity).ne'
  have E(i:Fin 3):(u^3*s)^2/((u^3*s)^2+scaleJ u j i^2)=s^2/(s^2+j i^2):=by
    unfold scaleJ
    field_simp [P i,up.ne'] <;>ring
  unfold stuFactor;rw [E 0,E 1,E 2]
theorem scaled_stu {L u s:ℝ} (lp:0<L) (up:0<u) (sp:0<s) (j:Charge):
    stuEnergy L (u^3*s) (scaleJ u j)=u^4*stuEnergy L s j ∧
    stuTemp L (u^3*s) (scaleJ u j)=u*stuTemp L s j ∧
    stuEntropy (u^3*s)=u^3*stuEntropy s ∧
    ∀i:Fin 3,stuCharge L (scaleJ u j) i=u^3*stuCharge L j i ∧
          stuChem L (u^3*s) (scaleJ u j) i=u*stuChem L s j i:=by
  refine ⟨?_,?_,?_,?_⟩
  · unfold stuEnergy;rw [scaled_energy0 up sp];ring
  · unfold stuTemp;rw [scaled_energy0 up sp,scaled_factor up sp]
    field_simp [lp.ne',up.ne',sp.ne',Real.pi_ne_zero] <;>ring
  · unfold stuEntropy;ring
  · intro i
    constructor
    · unfold stuCharge scaleJ;ring
    · unfold stuChem;rw [scaled_energy0 up sp];unfold scaleJ
      have p:s^2+j i^2≠0:=(show 0<s^2+j i^2 by positivity).ne'
      field_simp [lp.ne',up.ne',p] <;>ring
theorem scaled_geometry {u s:ℝ} (up:0<u) (sp:0<s) (j:Charge):
    backH (u^3*s) (scaleJ u j)=u*backH s j ∧
    ∀i:Fin 3,backQ (u^3*s) (scaleJ u j) i=u^2*backQ s j i:=by
  have mp:=energy_pos s j
  have R:sqrt (u^4*energy0 s j)=u^2*sqrt (energy0 s j):=by
    rw [sqrt_mul (by positivity :0≤u^4),show u^4=(u^2)^2 by ring,sqrt_sq (sq_nonneg u)]
  refine ⟨?_,?_⟩
  · unfold backH;rw [scaled_energy0 up sp,R]
    field_simp [up.ne',(sqrt_pos.mpr mp).ne'] <;>ring
  · intro i
    unfold backQ;rw [scaled_energy0 up sp];unfold scaleJ
    field_simp [up.ne',mp.ne'] <;>ring
#print axioms scaled_energy0
#print axioms scaled_stu
#print axioms scaled_geometry
end AdS5CFT4.Gauge.Bjorken
