import AdS5CFT4.Perturbative.GKPGlobalChart
import AdS5CFT4.Perturbative.SpinVariationBoundary

/-! # Euclidean-signature null-cusp string in Lorentzian Poincaré AdS₅

For z=√2ρ, x⁰=ρ coshη, x¹=ρ sinhη, set s=logρ. The genuine D3
Poincaré/ambient embedding yields a spacelike conformal metric δ/2.
The Euclidean sigma-model equation is verified in all nonzero ambient
coordinates and its residual is precisely normal to the hyperboloid.
The surface reaches the two distinct null boundary rays, not an ordinary
Euclidean-angle contour. No global area minimum over timelike normals
is asserted.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp
open Real Penrose AdS5CFT4.Moduli CircularString Filter Set
open scoped Topology BigOperators
set_option linter.unusedSimpArgs false

def vec (a b : ℝ) : Four := ![a,b,0,0]
theorem mink (a b c d : ℝ) : minkowski4 (vec a b) (vec c d)= -a*c+b*d :=by
  simp [vec,minkowski4,Fin.sum_univ_four]
def rho (s : ℝ) := exp s
def boundary (s y : ℝ) := vec (rho s*cosh y) (rho s*sinh y)
def z (s : ℝ) := rho s/rad
def sheet (s y : ℝ) : Amb := ⟨rad*exp (-s),rad*exp s,vec (rad*cosh y) (rad*sinh y)⟩
def velocity (s y a b : ℝ) : Amb :=
  ⟨-a*rad*exp (-s),a*rad*exp s,vec (b*rad*sinh y) (b*rad*cosh y)⟩
theorem rad_pos : 0<rad:=by unfold rad;positivity

theorem poincare_sheet (s y : ℝ) : poinc (z s) (boundary s y)=sheet s y := by
  have n : minkowski4 (boundary s y) (boundary s y)= -(rho s)^2 := by
    unfold boundary;rw [mink];linear_combination -(rho s)^2*(Real.cosh_sq_sub_sinh_sq y)
  ext j
  · simp [poinc,z,rho,sheet,Real.exp_neg,div_eq_mul_inv,mul_comm]
  · simp only [poinc,z,n,sheet,rho];field_simp [rad_pos.ne',Real.exp_ne_zero]
    linear_combination -2*rad_sq
  · fin_cases j <;>simp [poinc,sheet,boundary,vec,z,rho,Penrose.mix,rad_pos.ne',Real.exp_ne_zero,div_eq_mul_inv] <;>field_simp [Real.exp_ne_zero] <;>ring

theorem induced (s y a b c d : ℝ) :
    amb (velocity s y a b) (velocity s y c d)=(a*c+b*d)/2 := by
  simp only [amb,velocity,mink]
  rw [Real.exp_neg];field_simp [Real.exp_ne_zero]
  have cs:=Real.cosh_sq_sub_sinh_sq y
  linear_combination (a*c+b*d)*2*rad_sq + 2*b*d*rad^2*cs
theorem quadric (s y : ℝ) : amb (sheet s y) (sheet s y)= -1 := by
  rw [←poincare_sheet,poinc_quadric];exact (div_pos (Real.exp_pos s) rad_pos).ne'

def linearRead (a b c d : ℝ) (u : Amb) := a*u.P+b*u.Q+c*u.X 0+d*u.X 1
def rs (s y a b c d : ℝ) := linearRead a b c d (velocity s y 1 0)
def ry (s y a b c d : ℝ) := linearRead a b c d (velocity s y 0 1)
def rss (s a b : ℝ) := a*(rad*exp (-s))+b*(rad*exp s)
def ryy (y c d : ℝ) := c*(rad*cosh y)+d*(rad*sinh y)

theorem amp_deriv (s a b : ℝ) :
    HasDerivAt (fun t=>a*exp (-t)+b*exp t) (-(a*exp (-s))+b*exp s) s := by
  convert (((hasDerivAt_id s).neg.exp).const_mul a).add ((Real.hasDerivAt_exp s).const_mul b) using 1 <;> first | rfl | simp
theorem hyp_deriv (y a b : ℝ) :
    HasDerivAt (fun t=>a*cosh t+b*sinh t) (a*sinh y+b*cosh y) y :=
  ((Real.hasDerivAt_cosh y).const_mul a).add ((Real.hasDerivAt_sinh y).const_mul b)

theorem jets (s y a b c d : ℝ) :
    HasDerivAt (fun t=>linearRead a b c d (sheet t y)) (rs s y a b c d) s ∧
    HasDerivAt (fun t=>linearRead a b c d (sheet s t)) (ry s y a b c d) y ∧
    HasDerivAt (fun t=>rs t y a b c d) (rss s a b) s ∧
    HasDerivAt (fun t=>ry s t a b c d) (ryy y c d) y := by
  have A:=(amp_deriv s (a*rad) (b*rad)).add_const (c*(rad*cosh y)+d*(rad*sinh y))
  have B:=(hyp_deriv y (c*rad) (d*rad)).const_add (rss s a b)
  have C:=amp_deriv s (-a*rad) (b*rad)
  have D:=hyp_deriv y (d*rad) (c*rad)
  refine ⟨?_,?_,?_,?_⟩
  · convert A using 1 <;> first | (funext t;simp [linearRead,sheet,vec];ring) | (simp [rs,linearRead,velocity,vec];ring)
  · convert B using 1 <;> first | (funext t;simp [rss,linearRead,sheet,vec];ring) | (simp [ry,linearRead,velocity,vec];ring)
  · convert C using 1 <;> first | (funext t;simp [rs,linearRead,velocity,vec];ring) | (simp [rss];ring)
  · convert D using 1 <;> first | (funext t;simp [ry,linearRead,velocity,vec];ring) | (simp [ryy];ring)

theorem ambient_laplace (s y a b c d : ℝ) :
    rss s a b+ryy y c d=linearRead a b c d (sheet s y) :=by simp [rss,ryy,linearRead,sheet,vec];ring

/-- The physical ambient vector of the flat parameter-space Laplacian is X;
with induced metric δ/2 this is Δ_g X=2X, orthogonal to all tangent variations. -/
theorem stationary (s y : ℝ) (variation : Amb) (tangent : amb (sheet s y) variation=0) :
    amb (⟨rss s 1 0,rss s 0 1,vec (ryy y 1 0) (ryy y 0 1)⟩ : Amb) variation=0 :=by
  simpa [rss,ryy,sheet] using tangent

def plus (s y : ℝ) := boundary s y 0+boundary s y 1
def minus (s y : ℝ) := boundary s y 0-boundary s y 1
theorem light_coords (s y : ℝ) : plus s y=exp (s+y) ∧ minus s y=exp (s-y) :=by
  constructor
  · simp [plus,boundary,vec,rho,←mul_add,Real.cosh_add_sinh,Real.exp_add]
  · simp [minus,boundary,vec,rho,←mul_sub,Real.cosh_sub_sinh,Real.exp_sub,Real.exp_neg,div_eq_mul_inv]

theorem rays {a : ℝ} (A : 0<a) :
    (∀ s,plus s (log a-s)=a ∧ minus s (s-log a)=a) ∧
    Tendsto (fun s=>minus s (log a-s)) atBot (𝓝 0) ∧
    Tendsto (fun s=>plus s (s-log a)) atBot (𝓝 0) ∧ Tendsto z atBot (𝓝 0) :=by
  have L:=((Real.tendsto_exp_atBot.mul Real.tendsto_exp_atBot).div_const a)
  have F (s : ℝ) : exp (s-(log a-s))=exp s*exp s/a :=by rw [show s-(log a-s)=s+s-log a by ring,Real.exp_sub,Real.exp_add,Real.exp_log A]
  have G (s : ℝ) : exp (s+(s-log a))=exp s*exp s/a :=by rw [show s+(s-log a)=s+s-log a by ring,Real.exp_sub,Real.exp_add,Real.exp_log A]
  refine ⟨fun s=>⟨by rw [(light_coords ..).1];simp [Real.exp_log A],by rw [(light_coords ..).2];simp [Real.exp_log A]⟩,?_,?_,?_⟩
  · simpa [funext (fun s=>(light_coords s (log a-s)).2),F] using L
  · simpa [funext (fun s=>(light_coords s (s-log a)).1),G] using L
  · change Tendsto (fun s=>exp s / rad) atBot (𝓝 0)
    simpa using (Real.tendsto_exp_atBot.div_const rad)

end AdS5CFT4.Perturbative.NullCusp
#print axioms AdS5CFT4.Perturbative.NullCusp.induced
#print axioms AdS5CFT4.Perturbative.NullCusp.stationary
#print axioms AdS5CFT4.Perturbative.NullCusp.rays
