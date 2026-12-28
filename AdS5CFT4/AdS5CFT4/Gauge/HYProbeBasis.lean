import AdS5CFT4.Gauge.HYSecondSources
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity.EJ
open Row
def strength (z:ℝ):Row→ℝ
  | .changing=>0
  | .shear2=>(1+z)^2
  | .mixed=>(1-z^2)/2
  | .vortex2=> -(1-z)^2/4
def probe (z a b c:ℝ):=strength z shear2*a+strength z mixed*b+strength z vortex2*c
theorem independent (a b c:ℝ):probe 1 a b c=4*a ∧ probe (-1) a b c= -c ∧ probe 0 a b c=a+b/2-c/4:=by
  norm_num [probe,strength] <;>ring
#print axioms independent
end AdS5CFT4.Gauge.FluidGravity.EJ
