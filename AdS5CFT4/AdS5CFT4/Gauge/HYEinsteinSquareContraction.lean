import AdS5CFT4.Gauge.HYEinsteinConnection
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity.EJ
set_option maxHeartbeats 1200000 in
theorem square_contraction {r:ℝ} (hr:r≠0) (F D E z:ℝ):
    chiQ (atR r F D E) z=
      D^2*(r^4-1)*(1+z)^2/2+D*r^2*(z^2+z)+2*F*r*(z+1)+z^2/2-2*z-1/2+(z^2-1)/(2*r^4):=by
  simp (disch:=decide) [chiQ,sum5,column2 hr F D E z,column3 hr F D E z,cols,bil]
  field_simp [hr] <;>ring
#print axioms square_contraction
end AdS5CFT4.Gauge.FluidGravity.EJ
