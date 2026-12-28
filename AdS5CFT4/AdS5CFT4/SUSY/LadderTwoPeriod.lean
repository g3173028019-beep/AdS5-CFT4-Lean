import AdS5CFT4.SUSY.LadderKelvin
import AdS5CFT4.SUSY.FoldedGraph

/-! # Measured second ladder and its complete uncut ζ(5) period
Normalize the Usyukina–Davydychev massless scalar double ladder by its
real Feynman-parameter representation rather than by a desired value of
its integrated correlator. The present graph is U⁻¹ Φ²(1/U,V/U), one of
the three distinct orderings in the physical correlator (DGW 5.15).
-/
open Real Set MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.Ladder
open Localization.BoxAngular Localization.BoxParameter Localization.BoxRadial Localization.MassKernel BoxPeriod

def UDtwo (u v:ℝ) := ∫ t,-(log t)*(log (v/u)+log t)*(log (v/u)+2*log t)/
  (2*(v*t^2+(1-u-v)*t+u)) ∂μ

theorem crossed_chart {r θ:ℝ} (R:0<r) (t0:0<θ) (tp:θ<π) :
    (D r θ)⁻¹*UDtwo (D r θ)⁻¹ (r^2/D r θ)=box₂ r θ := by
  have hD:=dpos t0 tp r
  rw [UDtwo,←integral_const_mul,box₂]
  apply integral_congr_ae;apply ae_of_all;intro t
  have rat : (r^2/D r θ)/(D r θ)⁻¹=r^2 := by field_simp [hD.ne']
  have E : (r^2/D r θ)*t^2+(1-(D r θ)⁻¹-r^2/D r θ)*t+(D r θ)⁻¹=
      D (r*t) θ/D r θ := by
    field_simp [hD.ne'];unfold D;ring
  change (D r θ)⁻¹*(_/_)=_/_
  rw [rat,E,log_pow]
  unfold numerator
  field_simp [hD.ne',(dpos t0 tp (r*t)).ne'] <;> ring

theorem interior_integrable : Integrable slice₂ μ := by
  by_contra B;have H:=lower_fold
  rw [integral_undef B] at H
  linarith only [H,mul_pos pi_pos pos_ζ]

theorem total₂ : (∫ r in Ioi (0:ℝ),slice₂ r)=5*π*moment 5 := by
  rw [(full_of_kelvin slice₂ interior_integrable (fun _ h↦slice₂_inv h)).2,lower_fold];ring

def crossed (r θ:ℝ) := (D r θ/r^2)*(1/D r θ)*UDtwo (D r θ)⁻¹ (r^2/D r θ)

theorem crossed_ladder_period : iTwo crossed = -40*moment 5 := by
  have G (r:ℝ)(R:0<r) : (∫ θ,r^3*sin θ^2/(D r θ)^2*crossed r θ ∂angles)=slice₂ r := by
    apply setIntegral_congr_fun measurableSet_Ioo;intro θ ht
    change _*crossed r θ=weight r θ*box₂ r θ
    unfold crossed weight
    rw [mul_assoc (D r θ/r^2),one_div,crossed_chart R ht.1 ht.2]
    field_simp [R.ne',(dpos ht.1 ht.2 r).ne'] <;> ring
  have K : (∫ r in Ioi (0:ℝ),∫ θ,r^3*sin θ^2/(D r θ)^2*crossed r θ ∂angles)=∫ r in Ioi (0:ℝ),slice₂ r :=
    setIntegral_congr_fun measurableSet_Ioi (fun r hr↦G r hr)
  unfold iTwo;rw [K,total₂];field_simp <;> ring

#print axioms crossed_ladder_period
end AdS5CFT4.SUSY.Ladder
