import AdS5CFT4.Gauge.HYEinsteinJet
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity.EJ
set_option maxHeartbeats 900000 in
theorem hessian_contraction {r:ℝ} (hr:r≠0) (F D E z:ℝ):
    chiH (atR r F D E) z= -D*r^2*(z+1)-2*F*r*(z+1)+z-1-(z^2-z+1)/r^4:=by
  norm_num [chiH,atR,sum5,bil,inv,dlow,ddg,rg,rrg,mixedg,M,MM,MMt,MS,SS,S,δ]
  field_simp [hr] <;>ring
#print axioms hessian_contraction
end AdS5CFT4.Gauge.FluidGravity.EJ
