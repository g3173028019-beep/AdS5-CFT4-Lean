import AdS5CFT4.Moduli.D3ElectromagneticPotential
/-! Extract the original local Euler coefficients from the exact
potential variation on the actual four-coordinate chart. The
local surface term is explicitly retained, not postulated zero.
Thus Maxwell evolution is a genuine bulk first-variation identity
for the nonlinear constitutive fields; no global PDE/existence or
boundary/charge assumption enters this local theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld
open Real Gauge UpperHalfPlane
open scoped UpperHalfPlane

theorem dt_dot {f g:Field}(hf:C1Field f)(hg:C1Field g)(x:Point):
    scalarD (fun p=>dot (f p) (g p)) 0 x=dot (dtField f x) (g x)+dot (f x) (dtField g x):=by
  unfold dot
  rw [scalarD_add (((hf 0).mul (hg 0)).add ((hf 1).mul (hg 1))) ((hf 2).mul (hg 2)),
    scalarD_add ((hf 0).mul (hg 0)) ((hf 1).mul (hg 1)),scalarD_mul (hf 0) (hg 0),
    scalarD_mul (hf 1) (hg 1),scalarD_mul (hf 2) (hg 2)]
  unfold dtField dCoord scalarD
  ring

def scalarTimes(f:Point→ℝ)(g:Field):Field:=fun x i=>f x*g x i

theorem div_product_rule {f:Point→ℝ}{g:Field}(hf:ContDiff ℝ 1 f)(hg:C1Field g)(x:Point):
    divField (scalarTimes f g) x=f x*divField g x+dot (g x) (gradScalar f x):=by
  change scalarD (fun p=>f p*g p 0) 1 x+scalarD (fun p=>f p*g p 1) 2 x+
    scalarD (fun p=>f p*g p 2) 3 x=_
  rw [scalarD_mul hf (hg 0),scalarD_mul hf (hg 1),scalarD_mul hf (hg 2)]
  unfold divField dCoord dot gradScalar scalarD
  norm_num [Fin.succ] <;>ring

def crossField(f g:Field):Field:=fun x=>cross (f x) (g x)

theorem divergence_cross {f g:Field}(hf:C1Field f)(hg:C1Field g)(x:Point):
    divField (crossField f g) x=dot (g x) (curlField f x)-dot (f x) (curlField g x):=by
  change scalarD (fun p=>f p 1*g p 2-f p 2*g p 1) 1 x+
    scalarD (fun p=>f p 2*g p 0-f p 0*g p 2) 2 x+
    scalarD (fun p=>f p 0*g p 1-f p 1*g p 0) 3 x=_
  rw [scalarD_sub ((hf 1).mul (hg 2)) ((hf 2).mul (hg 1)),
    scalarD_sub ((hf 2).mul (hg 0)) ((hf 0).mul (hg 2)),
    scalarD_sub ((hf 0).mul (hg 1)) ((hf 1).mul (hg 0))]
  rw [scalarD_mul (hf 1) (hg 2),scalarD_mul (hf 2) (hg 1),scalarD_mul (hf 2) (hg 0),
    scalarD_mul (hf 0) (hg 2),scalarD_mul (hf 0) (hg 1),scalarD_mul (hf 1) (hg 0)]
  simp only [dot,curlField,scalarD,dCoord]
  change _=g x 0*(_-_)+g x 1*(_-_)+g x 2*(_-_)-(f x 0*(_-_)+f x 1*(_-_)+f x 2*(_-_))
  ring

def localBoundary(d h:Field)(a:Potential)(x:Point):ℝ:=
    scalarD (fun p=>dot (d p) (spatialPotential a p)) 0 x-
    divField (scalarTimes (timePotential a) d) x-divField (crossField (spatialPotential a) h) x

def EulSpatial(d h:Field)(x:Point):Vec:=dtField d x+curlField h x
/-- Genuine local integration-by-parts identity, with the exact
boundary density still visible. No compactness hypothesis is needed
since this is a pointwise identity. -/
theorem actual_bulk_variation {d h:Field}{a:Potential}(hd:C1Field d)(hh:C1Field h)(ha:PotentialC1 a)(x:Point):
    dot (d x) (EPotential a x)-dot (h x) (BPotential a x)=
      localBoundary d h a x+(timePotential a x)*divField d x-dot (spatialPotential a x) (EulSpatial d h x):=by
  have C:C1Field (spatialPotential a):=fun i=>ha i.succ
  have T:ContDiff ℝ 1 (timePotential a):=ha 0
  unfold localBoundary
  rw [dt_dot hd C,div_product_rule T hd,divergence_cross C hh]
  unfold EPotential BPotential EulSpatial dot
  simp only [Pi.sub_apply,Pi.add_apply]
  ring

/-- The coefficient is the actual derivative of the original
DBI+WZ action's local density, expressed in potential components.
The remaining two Euler expressions are Gauss law and Ampère law. -/
theorem true_D3_potential_Euler_jet {α:ℝ}(ap:0<α)(τ:ℍ){A a:Potential}(A1:PotentialC1 A)(a1:PotentialC1 a)
    (hd:C1Field (potentialD τ A))(hh:C1Field (potentialH τ A))(x:Point)
    (rad:0<einsteinRad τ.im (EPotential A x) (BPotential A x)):
    HasDerivAt (fun t=>localD3Density α τ (potentialPath A a t) x)
      (μ3 α*(localBoundary (potentialD τ A) (potentialH τ A) a x+
        timePotential a x*divField (potentialD τ A) x-
        dot (spatialPotential a x) (EulSpatial (potentialD τ A) (potentialH τ A) x))) 0:=by
  rw [←actual_bulk_variation hd hh a1]
  exact physical_potential_variation ap τ A1 a1 x rad

theorem actual_Euler_coeff_iff(d h:Field)(x:Point):
    (∀s:ℝ,∀u:Vec,s*divField d x-dot u (EulSpatial d h x)=0)↔
      divField d x=0∧EulSpatial d h x=0:=by
  constructor
  · intro H
    have gauss:=H 1 0
    simp [dot] at gauss
    refine ⟨gauss,?_⟩
    funext i
    have hi:=H 0 (unitVec i)
    rw [dot_symmetrical,dot_unit,zero_mul,zero_sub] at hi
    exact (neg_eq_zero.mp hi)
  · rintro ⟨hD,hH⟩ s u
    rw [hD,hH];simp [dot]
#print axioms actual_bulk_variation
#print axioms true_D3_potential_Euler_jet
#print axioms actual_Euler_coeff_iff
end AdS5CFT4.Moduli.D3BornInfeld
