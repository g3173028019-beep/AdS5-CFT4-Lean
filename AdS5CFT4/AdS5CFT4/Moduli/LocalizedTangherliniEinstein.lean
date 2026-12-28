import AdS5CFT4.Moduli.LocalizedTangherliniThermo
import AdS5CFT4.Moduli.LocalizedWarpRicci
/-! Actual local Ricci-flatness of the independent flat ten-dimensional
Tangherlini comparator from the n=8 round metric contractions. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized
theorem tangherlini_ricci_flat {r:ℝ}(rp:0<r)(H:ℝ)(i j:Ix 8):
    roundRicci (lapse H) r i j=0:=by
  rw [actual_round_ricci rp (fun t ht=>lapse_jet ht H) (lapse_second rp H)]
  have er:lapseDD H r+8*lapseD H r/r=0:=by unfold lapseDD lapseD;field_simp [rp.ne'] <;>ring
  have ea:r*lapseD H r+7*lapse H r=7:=by unfold lapseD lapse;field_simp [rp.ne'] <;>ring
  cases i<;>cases j<;>norm_num [radialRicciComponents,angularRicciComponents,er,ea]<;>ring

#print axioms tangherlini_ricci_flat
end AdS5CFT4.Moduli.Localized
