import AdS5CFT4.Perturbative.NullCuspSurface

/-! # Classical null-cusp fundamental-string area in two physical regulators

There is one string sheet (fundamental Wilson normalization). Its boundary light-cone
coordinates x⁺,x⁻ are the true Poincaré coordinates, not independent rapidity and
scale. A log-length × rapidity rectangle has twice the area density of a rectangle
in log x⁺ × log x⁻. The calculation uses the Gram determinant of the actual
tangent vectors in the original AdS₅ quadric. T is R²/α′=√λ. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp
open Real Penrose AdS5CFT4.Moduli CircularString Filter Set
open scoped Topology BigOperators Interval
set_option linter.unusedSimpArgs false

def density (p q : Amb) := sqrt (amb p p*amb q q-(amb p q)^2)
def areaElement (s y : ℝ) := density (velocity s y 1 0) (velocity s y 0 1)
theorem fundamental_element (s y : ℝ) : areaElement s y=1/2 := by
  simp only [areaElement,density,induced];norm_num

def sOf (u v : ℝ) := (u+v)/2
def yOf (u v : ℝ) := (u-v)/2
theorem actual_log_parameters (u v : ℝ) :
    log (plus (sOf u v) (yOf u v))=u ∧ log (minus (sOf u v) (yOf u v))=v :=by
  constructor <;> simp [light_coords,sOf,yOf] <;>ring

def lightVel (u v a b : ℝ) := velocity (sOf u v) (yOf u v) (sOf a b) (yOf a b)

theorem light_metric (u v a b c d : ℝ) :
    amb (lightVel u v a b) (lightVel u v c d)=(a*c+b*d)/4 :=by
  rw [lightVel,lightVel,induced];unfold sOf yOf;ring

def lightElement (u v : ℝ) := density (lightVel u v 1 0) (lightVel u v 0 1)
theorem light_element (u v : ℝ) : lightElement u v=1/4 :=by
  simp only [lightElement,density,light_metric];norm_num

def areaAction (T : ℝ) (e : ℝ→ℝ→ℝ) (a b c d : ℝ) :=
  T/(2*π)*∫ y in c..d,∫ x in a..b,e x y

theorem rapidity_area (T a b c d : ℝ) :
    areaAction T areaElement a b c d=T/(4*π)*(b-a)*(d-c) :=by
  unfold areaAction;simp [fundamental_element];ring

theorem light_area (T a b c d : ℝ) :
    areaAction T lightElement a b c d=T/(8*π)*(b-a)*(d-c) :=by
  unfold areaAction;simp [light_element];ring

theorem cutoff_area {ep em lp lm : ℝ} (ep0 : 0<ep) (em0 : 0<em) (hp : ep≤lp) (hm : em≤lm) (T : ℝ) :
    areaAction T lightElement (log ep) (log lp) (log em) (log lm) =
      T/(8*π)*log (lp/ep)*log (lm/em) :=by
  rw [light_area,Real.log_div (ep0.trans_le hp).ne' ep0.ne',Real.log_div (em0.trans_le hm).ne' em0.ne']

/-- At the physical solution, the first variation of the Nambu–Goto density
is half the first variation of the flat trace of the induced metric. The mixed
metric may vary: it drops out because gₛη=0 on this saddle, not by gauge assumption. -/
theorem first_density_variation {A B C t : ℝ} {g h k : ℝ→ℝ}
    (ga : g t=1/2) (hb : h t=1/2) (kc : k t=0)
    (dg : HasDerivAt g A t) (dh : HasDerivAt h B t) (dk : HasDerivAt k C t) :
    HasDerivAt (fun s=>sqrt (g s*h s-(k s)^2)) ((A+B)/2) t :=by
  have norm : (g*h-k^2) t=(1:ℝ)/4 := by change g t*h t-k t^2=_;rw [ga,hb,kc];norm_num
  have H:=((dg.mul dh).sub (dk.pow 2)).sqrt (by rw [norm];norm_num)
  rw [norm,ga,hb,kc] at H
  convert H using 1 <;> norm_num <;>ring

end AdS5CFT4.Perturbative.NullCusp
#print axioms AdS5CFT4.Perturbative.NullCusp.cutoff_area
#print axioms AdS5CFT4.Perturbative.NullCusp.first_density_variation
