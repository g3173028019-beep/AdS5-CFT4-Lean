import AdS5CFT4.Gauge.HYEinsteinJet
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity.EJ
set_option maxHeartbeats 900000 in
theorem inverse_contraction {r:ℝ} (hr:r≠0) (F D E z:ℝ):
    chiI (atR r F D E) z=1+1/r^4:=by
  norm_num [chiI,atR,sum5,bil,ig,ri,low,dg,rg,M,MM,MMt,MS,SS,S,δ]
  field_simp [hr] <;>ring
#print axioms inverse_contraction
end AdS5CFT4.Gauge.FluidGravity.EJ
