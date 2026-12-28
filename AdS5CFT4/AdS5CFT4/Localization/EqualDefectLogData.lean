import AdS5CFT4.Localization.UnequalDefectSpinData
/-! # Genuine logarithmic strong-coupling conformal defect data for O₂ O₂
Source: Barrat--Gimenez-Grau--Liendo 2108.13432, Eq.(3.33), independently
from the unequal-charge result. The three original analytic and log(r²)
pieces below are literal, with the common √λ/N² removed. On true
angular measure only the folded D⁻¹ pole survives at spin ≥2.
Physical validity of the strong perturbative correlator and convergent
defect block expansion is an external source input. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.UnequalDefect.Equal

def e0reg(r x:ℝ):ℝ:= -r^2/(2*angularD r x)*(1+r^2)/(1-r^2)^2
def e0log(r x:ℝ):ℝ:= -r^2/(2*angularD r x)*(2*r^2)/(1-r^2)^3
def e1reg(r x:ℝ):ℝ:= (log (1+r)+r^2)/(1-r^2)^2
def e1log(r x:ℝ):ℝ:=r^2*(5*r^2-2*r^4+r^6-2*r*(2*x-1)*(2-r^2+r^4))/
    (2*angularD r x*(1-r^2)^3)
def e2reg(r x:ℝ):ℝ:= (1/8)*(-3-2*(2*r*(2*x-1))/r+
      ((2*r*(2*x-1))*(1+r^2)-4*r^2)/(1-r^2)^2+
      2*((2*r*(2*x-1))*(1+r^2)-4*r^2)*log (1+r)/r^2)
def e2log(r x:ℝ):ℝ:= (1/8)*r^2*(2*r*(2*x-1)*(3-2*r^2+r^4)-6+6*r^2-4*r^4)/(1-r^2)^3

def reg0(r x:ℝ):ℝ:=e2reg r x+e1reg r x+6/5*e0reg r x
def reg1(r x:ℝ):ℝ:=e1reg r x+2*e0reg r x
def reg2(r x:ℝ):ℝ:=e0reg r x
def log0(r x:ℝ):ℝ:=e2log r x+e1log r x+6/5*e0log r x
def log1(r x:ℝ):ℝ:=e1log r x+2*e0log r x
def log2(r x:ℝ):ℝ:=e0log r x

def chan0(r x:ℝ):ℝ:=(e2reg r x+e2log r x*log (r^2))+(e1reg r x+e1log r x*log (r^2))+
    6/5*(e0reg r x+e0log r x*log (r^2))
def chan1(r x:ℝ):ℝ:=(e1reg r x+e1log r x*log (r^2))+2*(e0reg r x+e0log r x*log (r^2))
def chan2(r x:ℝ):ℝ:=e0reg r x+e0log r x*log (r^2)

def coef2(r:ℝ):ℝ:=-r^4/(1-r^2)^3
def coef1(r:ℝ):ℝ:=-r^2/(1-r^2)
def low1(r:ℝ):ℝ:=r^2*(2-r^2+r^4)/(2*(1-r^2)^3)
def low2a(r:ℝ):ℝ:=r^2*(-2*r*(3-2*r^2+r^4)-6+6*r^2-4*r^4)/(8*(1-r^2)^3)
def low2b(r:ℝ):ℝ:= r^2*(4*r*(3-2*r^2+r^4))/(8*(1-r^2)^3)

lemma literal_log_split {r x:ℝ}(R:0≤r)(H:r<1)(X:x∈Icc (0:ℝ) 1):
    e0log r x=coef2 r/angularD r x ∧
    e1log r x=coef1 r/angularD r x+low1 r ∧
    e2log r x=low2a r+low2b r*x:=by
  have D:(angularD r x)≠0:=(angularD_pos R H X.2).ne'
  have E:1-r^2≠0:=by nlinarith only [mul_pos (sub_pos.mpr H) (show 0<1+r by linarith)]
  unfold e0log e1log e2log coef2 coef1 low1 low2a low2b
  constructor
  · field_simp [D,E] <;> ring
  · constructor
    · rw [show 2*r*(2*x-1)=1+r^2-angularD r x by rw [angularD_chart];ring]
      field_simp [D,E];ring
    · field_simp [E] <;> ring

/-- Literal physical logarithmic projection and subtraction, on the
true uniform polar interval. The pointwise split is only needed a.e.
on [0,1], so it is not asserted on singular external x. -/
lemma project_affine_congr(s:ℕ)(f g:ℝ→ℝ)(E:∀x∈Icc (0:ℝ) 1,f x=g x):
    spinProject s f=spinProject s g:=by
  unfold spinProject
  congr 1
  apply intervalIntegral.integral_congr
  intro x X
  rw [uIcc_of_le zero_le_one] at X
  change angP s x*f x=angP s x*g x
  rw [E x X]

theorem log_projection {s:ℕ}(S:1<s){r:ℝ}(R:0<r)(H:r<1):
    spinProject s (log2 r)=coef2 r*r^s*radialAngular s r/angularMass s ∧
    spinProject s (log1 r)=(coef1 r+2*coef2 r)*r^s*radialAngular s r/angularMass s ∧
    spinProject s (log0 r)=(coef1 r+6/5*coef2 r)*r^s*radialAngular s r/angularMass s:=by
  have A:spinProject s (log2 r)=spinProject s (fun x↦coef2 r/angularD r x+0+0*x):=by
    apply project_affine_congr
    intro x X
    rw [log2,(literal_log_split R.le H X).1]
    ring
  have B:spinProject s (log1 r)=spinProject s (fun x↦(coef1 r+2*coef2 r)/angularD r x+low1 r+0*x):=by
    apply project_affine_congr
    intro x X
    unfold log1
    rw [(literal_log_split R.le H X).1,(literal_log_split R.le H X).2.1]
    ring
  have C:spinProject s (log0 r)=spinProject s (fun x↦(coef1 r+6/5*coef2 r)/angularD r x+(low2a r+low1 r)+low2b r*x):=by
    apply project_affine_congr
    intro x X
    unfold log0
    rw [(literal_log_split R.le H X).1,(literal_log_split R.le H X).2.1,(literal_log_split R.le H X).2.2]
    ring
  rw [A,B,C,project_rational_affine S R H,project_rational_affine S R H,project_rational_affine S R H]
  exact ⟨rfl,rfl,rfl⟩

lemma spinProject_scale(s:ℕ)(c:ℝ)(f:ℝ→ℝ):
    spinProject s (fun x=>c*f x)=c*spinProject s f:=by
  unfold spinProject
  simp_rw [show ∀x:ℝ,angP s x*(c*f x)=c*(angP s x*f x) by intro x;ring,
    intervalIntegral.integral_const_mul]
  ring

theorem actual_log_difference {r:ℝ}(R:0<r)(H:r<1)(s:ℕ):
    spinProject s (fun x=>chan2 r x-reg2 r x)=log (r^2)*spinProject s (log2 r) ∧
    spinProject s (fun x=>chan1 r x-reg1 r x)=log (r^2)*spinProject s (log1 r) ∧
    spinProject s (fun x=>chan0 r x-reg0 r x)=log (r^2)*spinProject s (log0 r):=by
  constructor
  · have E:(fun x=>chan2 r x-reg2 r x)=(fun x=>log (r^2)*log2 r x):=by funext x;unfold chan2 reg2 log2;ring
    rw [E,spinProject_scale]
  · constructor
    · have E:(fun x=>chan1 r x-reg1 r x)=(fun x=>log (r^2)*log1 r x):=by funext x;unfold chan1 reg1 log1;ring
      rw [E,spinProject_scale]
    · have E:(fun x=>chan0 r x-reg0 r x)=(fun x=>log (r^2)*log0 r x):=by funext x;unfold chan0 reg0 log0;ring
      rw [E,spinProject_scale]

#print axioms log_projection
#print axioms actual_log_difference
end AdS5CFT4.Localization.UnequalDefect.Equal
