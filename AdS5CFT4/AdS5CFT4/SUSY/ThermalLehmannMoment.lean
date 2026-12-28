import AdS5CFT4.SUSY.ThermalLehmannStrip
import AdS5CFT4.SUSY.RadialSpectralMoments

/-! Strict thermal strip: distances from BOTH KMS
boundaries supply genuine exponential damping of the
absolute transition energy. Every derivative moment is
then uniformly absolutely summable on any smaller strip.
This step is needed before complex-time analytic
continuation, and is independent of a finite spectrum. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Filter Set
open scoped Topology

def innerStrip(d:Data)(η:ℝ):Set ℂ:={z|-d.beta+η<z.im∧z.im< -η}

lemma innerStrip_closed(d:Data){η:ℝ}(H:0<η){z:ℂ}(Z:z∈innerStrip d η):
    closedStrip d z:=by
  rcases Z with ⟨L,U⟩
  exact ⟨by linarith,by linarith⟩

theorem actual_inner_cell_bound(d:Data)(p:Pair){z:ℂ}{η:ℝ}(Z:z∈innerStrip d η):
    ‖cell d p z‖≤major d p*exp (-η*|gap d p|):=by
  rw [cell_norm]
  rcases Z with ⟨L,U⟩
  by_cases H:0≤gap d p
  · rw [abs_of_nonneg H]
    have J:exp (z.im*gap d p)≤exp (-η*gap d p):=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right U.le H)
    exact (mul_le_mul_of_nonneg_left J (weight_nonneg d p)).trans
      (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (weight_nonneg d p.swap)) (exp_pos _).le)
  · rw [abs_of_neg (lt_of_not_ge H)]
    have LL:η≤z.im+d.beta:=by linarith
    have J:exp ((z.im+d.beta)*gap d p)≤exp (-η* -gap d p):=
      exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonpos_right LL (le_of_not_ge H)])
    have E:exp (z.im*gap d p)=exp (-d.beta*gap d p)*exp ((z.im+d.beta)*gap d p):=by
      rw [←exp_add]
      congr 1
      ring
    rw [E,←mul_assoc,mul_comm (weight d p) (exp (-d.beta*gap d p)),←actual_weight_balance]
    exact (mul_le_mul_of_nonneg_left J (weight_nonneg d p.swap)).trans
      (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (weight_nonneg d p)) (exp_pos _).le)

def frequency(d:Data)(p:Pair):ℂ:=-Complex.I*(gap d p:ℂ)

def momentCell(d:Data)(k:ℕ)(p:Pair)(z:ℂ):ℂ:=frequency d p^k*cell d p z

lemma frequency_norm(d:Data)(p:Pair):‖frequency d p‖=|gap d p|:=by
  simp [frequency,norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem actual_thermal_moment_bound(d:Data)(k:ℕ)(p:Pair){z:ℂ}{η:ℝ}
    (H:0<η)(Z:z∈innerStrip d η):
    ‖momentCell d k p z‖≤major d p*RadialSpectralInverse.momentBound k η:=by
  unfold momentCell
  rw [norm_mul,norm_pow,frequency_norm]
  calc
    _≤|gap d p|^k*(major d p*exp (-η*|gap d p|)):=
      mul_le_mul_of_nonneg_left (actual_inner_cell_bound d p Z) (pow_nonneg (abs_nonneg _) _)
    _=major d p*(|gap d p|^k*exp (-η*|gap d p|)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left
      (RadialSpectralInverse.energy_moment_bound k H le_rfl (abs_nonneg _)) (major_nonneg d p)

theorem actual_thermal_moment_absolute(d:Data)(k:ℕ){z:ℂ}{η:ℝ}(H:0<η)(Z:z∈innerStrip d η):
    Summable (fun p=>‖momentCell d k p z‖):=
  ((major_summable d).mul_right _).of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun p=>actual_thermal_moment_bound d k p H Z)

#print axioms actual_inner_cell_bound
#print axioms actual_thermal_moment_absolute
end AdS5CFT4.SUSY.ThermalLehmann
