import AdS5CFT4.Gauge.STULongWarpJet
/-! All original five-dimensional Ricci rows in the longitudinal
Einstein-frame reduction, including the internal equation that
would be lost by freezing the transverse metric factor. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULong
open Real Finset
open scoped BigOperators
def lap(H:V2):ℝ:= -H 0 0+H 1 1+H 2 2
def norm(b:V):ℝ:= -b 0^2+b 1^2+b 2^2
def derivRic(B:ℝ)(b:V)(H:V2)(j k:X):ℝ:=
  ∑i:X,(gammaD B b H i i j k-gammaD B b H k i j i)
def traceProduct(B:ℝ)(b:V)(j k:X):ℝ:=
  ∑i:X,∑l:X,gamma B b i i l*gamma B b l j k
def crossProduct(B:ℝ)(b:V)(j k:X):ℝ:=
  ∑i:X,∑l:X,gamma B b i k l*gamma B b l j i
def derivExpected(B:ℝ)(b:V)(H:V2)(j k:X):ℝ:=
  if j.val<3 then if k.val<3 then 2*δ j k*η j*lap H else 0
  else if k.val<3 then 0 else -exp (6*B)*δ j k*(lap H+6*norm b)
def traceExpected(B:ℝ)(b:V)(j k:X):ℝ:=
  if j.val<3 then if k.val<3 then 16*grad b j*grad b k-8*δ j k*η j*norm b else 0
  else if k.val<3 then 0 else 4*exp (6*B)*δ j k*norm b
def crossExpected(B:ℝ)(b:V)(j k:X):ℝ:=
  if j.val<3 then if k.val<3 then 22*grad b j*grad b k-8*δ j k*η j*norm b else 0
  else if k.val<3 then 0 else -2*exp (6*B)*δ j k*norm b

end AdS5CFT4.Gauge.STULong
