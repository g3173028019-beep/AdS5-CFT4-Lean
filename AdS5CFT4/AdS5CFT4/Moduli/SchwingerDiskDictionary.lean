import AdS5CFT4.Moduli.SchwingerDiskAction
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! The critical field from an independently evaluated D3 DBI electric
determinant equals the classical circular saddle threshold. The W mass
is the true radial straight F1 energy from finite probe z₀ to the throat
interior, linked to the prior finite-colour Coulomb Hessian. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerDisk
open Real Filter Set MeasureTheory Matrix
open scoped Topology
def electricDBI(L z α E:ℝ):Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ:=
  let a:=L^2/z^2
  let s:=AdS5CFT4.Moduli.stringScale α*E
  Matrix.fromBlocks !![-a,s;-s,a] 0 0 !![a,0;0,a]
theorem DBI_actual_det(L z α E:ℝ):
    -(electricDBI L z α E).det=(L^2/z^2)^2*((L^2/z^2)^2-(AdS5CFT4.Moduli.stringScale α*E)^2):=by
  unfold electricDBI
  rw [det_fromBlocks_zero₂₁,det_fin_two_of,det_fin_two_of]
  ring
theorem physical_critical_DBI {L z α E:ℝ}(lp:0<L)(zp:0<z)(ap:0<α)(ep:0≤E):
    (0≤ -(electricDBI L z α E).det) ↔ E≤critical (AdS5CFT4.Moduli.stringTension α) L z:=by
  have a:0<L^2/z^2:=by positivity
  have sp:=AdS5CFT4.Moduli.stringScale_pos ap
  rw [DBI_actual_det,mul_nonneg_iff_of_pos_left (sq_pos_of_pos a),sub_nonneg]
  rw [sq_le_sq₀ (mul_nonneg sp.le ep) a.le]
  unfold critical AdS5CFT4.Moduli.stringTension
  rw [show (AdS5CFT4.Moduli.stringScale α)⁻¹*L^2/z^2=(L^2/z^2)/AdS5CFT4.Moduli.stringScale α by ring]
  rw [mul_comm (AdS5CFT4.Moduli.stringScale α) E]
  exact (le_div_iff₀ sp).symm
def straightGram(L z:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![-L^2/z^2,0;0,L^2/z^2]
theorem straight_density (L:ℝ){z:ℝ}(zp:0<z):
    sqrt (-(straightGram L z).det)=L^2/z^2:=by
  have e:-(straightGram L z).det=(L^2/z^2)^2:=by unfold straightGram;rw [det_fin_two_of];ring
  rw [e,sqrt_sq (by positivity)]
theorem actual_radial_mass {T L z0:ℝ}(tp:0<T)(lp:0<L)(zp:0<z0):
    T*(∫z in Ioi z0,sqrt (-(straightGram L z).det))=Wmass T L z0:=by
  have d:∀z∈Ioi z0,HasDerivAt (fun r:ℝ=> -(L^2)/r) (L^2/z^2) z:=by
    intro z hz
    have zz:0<z:=zp.trans hz
    apply ((hasDerivAt_const z (-(L^2))).div (hasDerivAt_id z) zz.ne').congr_deriv
    simp only [id_eq];ring
  have c:ContinuousWithinAt (fun r:ℝ=> -(L^2)/r) (Ici z0) z0:=
    (continuousAt_const.div continuousAt_id zp.ne').continuousWithinAt
  have t:Tendsto (fun r:ℝ=> -(L^2)/r) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero : Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0)).const_mul (-(L^2))
  have h:=integral_Ioi_of_hasDerivAt_of_nonneg c d (fun z hz=>by positivity) t
  have e:(∫z in Ioi z0,sqrt (-(straightGram L z).det))=∫z in Ioi z0,L^2/z^2:=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz;exact straight_density L (zp.trans hz)
  rw [e,h];unfold Wmass;ring
theorem actual_Wmass_dict {N:ℕ}{α L z:ℝ}(ap:0<α)
    (x:AdS5CFT4.Moduli.Positions N)(a b:Fin N)
    (radial:‖AdS5CFT4.Moduli.branePosition α (x b)-AdS5CFT4.Moduli.branePosition α (x a)‖=L^2/z):
    Wmass (AdS5CFT4.Moduli.stringTension α) L z=
      sqrt (AdS5CFT4.Moduli.massSq (AdS5CFT4.Moduli.displacement x a b)):=by
  rw [←AdS5CFT4.Moduli.open_string_mass ap x a b,radial]
  unfold Wmass
  ring
theorem D3_lambda_dictionary {gs α L z r:ℝ}(gp:0<gs)(ap:0<α)(lp:0<L)(zp:0<z)(rp:0<r)
    (N:ℕ)(flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N):
    let lam:= 4*π*gs*(N:ℝ)
    2*π*AdS5CFT4.Moduli.stringTension α*L^2=sqrt lam ∧
    critical (AdS5CFT4.Moduli.stringTension α) L z=
      2*π*Wmass (AdS5CFT4.Moduli.stringTension α) L z^2/sqrt lam:=by
  dsimp only
  have rad:=(AdS5CFT4.Moduli.quantized_flux_iff_charge gp rp 1 (L^4) N).mp flux
  have lam:0<4*π*gs*(N:ℝ):=by
    rw [show 4*π*gs*(N:ℝ)=L^4/α^2 by apply (eq_div_iff (sq_pos_of_pos ap).ne').mpr;linear_combination -rad]
    positivity
  have e:sqrt (4*π*gs*(N:ℝ))=L^2/α:=by
    apply (sqrt_eq_iff_eq_sq lam.le (by positivity)).mpr
    rw [div_pow]
    field_simp [ap.ne']
    linear_combination -rad
  rw [e]
  unfold AdS5CFT4.Moduli.stringTension AdS5CFT4.Moduli.stringScale critical Wmass
  constructor <;> field_simp [ap.ne',lp.ne',zp.ne',pi_ne_zero] <;>ring
#print axioms DBI_actual_det
#print axioms physical_critical_DBI
#print axioms actual_radial_mass
#print axioms actual_Wmass_dict
#print axioms D3_lambda_dictionary
end AdS5CFT4.Moduli.SchwingerDisk
