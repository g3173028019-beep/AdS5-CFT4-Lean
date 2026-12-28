import AdS5CFT4.Gauge.RNOffshellElectric
/-! Original imaginary Euclidean A=i p dτ in the true round
noncoordinate frame. Its exterior derivative and original
Maxwell canonical radial current are independently read out. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNOffshell
open Real Complex Set Filter
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Black.Ix
open scoped BigOperators Topology
def wickA(L h a K r:ℝ)(i:Ix):ℂ:=if i=.v then Complex.I*(p L h a K r:ℂ) else 0
def radialPartial(i:Ix)(g:ℝ→ℂ)(r:ℝ):ℂ:=if i=.r then deriv g r else 0
def frameSum(g:Ix→ℂ):ℂ:=g .v+g .r+∑i:Fin 3,g (.x i)
def exteriorF(L h a K r:ℝ)(i j:Ix):ℂ:=
  radialPartial i (fun s=>wickA L h a K s j) r-radialPartial j (fun s=>wickA L h a K s i) r-
    frameSum (fun k=>(AdS5CFT4.Moduli.Global.bracketCoeff k i j:ℂ)*wickA L h a K r k)
theorem original_wick_jet(L h a K:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (fun s=>Complex.I*(p L h a K s:ℂ)) (Complex.I*(pd L h a K r:ℂ)) r:=
  ((p_jet L h a K rp).ofReal_comp).const_mul Complex.I
theorem original_exterior(L h a K:ℝ){r:ℝ}(rp:0<r)(i j:Ix):
    exteriorF L h a K r i j=electricForm L h a K r i j:=by
  cases i <;>cases j <;>simp [exteriorF,radialPartial,wickA,frameSum,
    AdS5CFT4.Moduli.Global.bracketCoeff,AdS5CFT4.Moduli.Global.angular,electricForm,
    (original_wick_jet L h a K rp).deriv]
theorem original_radial_conservation{L h a K r:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(T:0<d0 L h a)(hr:h<r):
    HasDerivAt (flux L h a K) 0 r:=by
  exact (hasDerivAt_const r (Complex.I*(2*a:ℂ))).congr_of_eventuallyEq
    ((eventually_gt_nhds hr).mono (fun s hs=>actual_flux lp hp kp T hs))
#print axioms original_exterior
#print axioms original_radial_conservation
end AdS5CFT4.Gauge.RNOffshell
