import AdS5CFT4.Gauge.CartanChiralFermi
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Normal nonchiral paired longitudinal modes with positive transverse
gap m. Their dispersion E=√(p²+m²) has actual group derivative p/E.
At finite T and μ the particle-minus-antiparticle occupation is even
in p; the signed current is odd and its two absolutely convergent
half-line contributions cancel. This checks each paired branch
without claiming the entire interacting spectrum is paired. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanChiral
open Real Set Filter MeasureTheory
open scoped Topology
def pairedEnergy (m p:ℝ):ℝ:=sqrt (p^2+m^2)
def pairedCurrent (m T ν p:ℝ):ℝ:=
  p/pairedEnergy m p*(fermiOcc T ν (pairedEnergy m p)-fermiOcc T (-ν) (pairedEnergy m p))
theorem paired_energy_jet {m:ℝ} (hm:0<m) (p:ℝ):
    HasDerivAt (pairedEnergy m) (p/pairedEnergy m p) p:=by
  apply (((hasDerivAt_pow 2 p).add_const (m^2)).sqrt (show p^2+m^2≠0 by positivity)).congr_deriv
  unfold pairedEnergy
  ring
theorem fermi_antitone {T:ℝ} (h:0<T) (ν:ℝ):Antitone (fermiOcc T ν):=by
  intro p q pq
  unfold fermiOcc
  apply one_div_le_one_div_of_le (by positivity)
  apply add_le_add_right
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right (sub_le_sub_right pq ν) h.le)
theorem paired_odd (m T ν p:ℝ):pairedCurrent m T ν (-p)= -pairedCurrent m T ν p:=by
  unfold pairedCurrent pairedEnergy
  rw [neg_sq]
  ring
theorem paired_integrable {m T:ℝ} (hm:0<m) (h:0<T) (ν:ℝ):
    IntegrableOn (pairedCurrent m T ν) (Ioi 0):=by
  have E:Continuous (pairedEnergy m):=by unfold pairedEnergy;exact ((continuous_id.pow 2).add continuous_const).sqrt
  have F(ν:ℝ):Continuous (fermiOcc T ν):=by
    unfold fermiOcc
    have A:Continuous (fun p:ℝ=>exp ((p-ν)/T)):=Real.continuous_exp.comp ((continuous_id.sub continuous_const).div_const T)
    exact continuous_const.div (continuous_const.add A) (fun p=>show 1+exp ((p-ν)/T)≠0 by positivity)
  have C:Continuous (pairedCurrent m T ν):=
    (continuous_id.div E (fun p=>by unfold pairedEnergy;positivity)).mul (((F ν).comp E).sub ((F (-ν)).comp E))
  have B:IntegrableOn (fun p=>fermiOcc T ν p+fermiOcc T (-ν) p) (Ioi (0:ℝ)):=
    (fermi_integrable h ν).add (fermi_integrable h (-ν))
  apply B.mono' C.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with p hp
  have pp:0≤p:=hp.le
  have Ep:0<pairedEnergy m p:=by unfold pairedEnergy;positivity
  have Ege:p≤pairedEnergy m p:=by unfold pairedEnergy;exact (le_sqrt pp (by positivity)).mpr (by nlinarith)
  have V:0≤p/pairedEnergy m p:=div_nonneg pp Ep.le
  have V1:p/pairedEnergy m p≤1:=(div_le_one Ep).mpr Ege
  unfold pairedCurrent
  rw [norm_mul,Real.norm_of_nonneg V]
  have F:‖fermiOcc T ν (pairedEnergy m p)-fermiOcc T (-ν) (pairedEnergy m p)‖≤
      fermiOcc T ν (pairedEnergy m p)+fermiOcc T (-ν) (pairedEnergy m p):=
    (norm_sub_le _ _).trans_eq (by rw [Real.norm_of_nonneg (fermi_pos ..).le,Real.norm_of_nonneg (fermi_pos ..).le])
  calc _ ≤ ‖fermiOcc T ν (pairedEnergy m p)-fermiOcc T (-ν) (pairedEnergy m p)‖:=mul_le_of_le_one_left (norm_nonneg _) V1
       _ ≤ _:=F.trans (add_le_add (fermi_antitone h ν Ege) (fermi_antitone h (-ν) Ege))
theorem paired_reflected_integrable {m T:ℝ} (hm:0<m) (h:0<T) (ν:ℝ):
    IntegrableOn (fun p=>pairedCurrent m T ν (-p)) (Ioi 0):=by
  simp_rw [paired_odd]
  exact (paired_integrable hm h ν).neg
theorem paired_net_zero {m T:ℝ} (hm:0<m) (h:0<T) (ν:ℝ):
    (∫p:ℝ in Ioi 0,pairedCurrent m T ν p)+(∫p:ℝ in Ioi 0,pairedCurrent m T ν (-p))=0:=by
  simp_rw [paired_odd,integral_neg]
  ring
#print axioms paired_energy_jet
#print axioms paired_integrable
#print axioms paired_net_zero
end AdS5CFT4.Gauge.CartanChiral
