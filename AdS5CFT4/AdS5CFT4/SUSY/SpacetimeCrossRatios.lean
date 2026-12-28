import AdS5CFT4.SUSY.SpinBulkBoundary
import AdS5CFT4.SUSY.BlockEndpoints

/-! # Physical four-point invariants from the true SU(2,2) boundary action
The signed Minkowski interval transforms with one real scale at each endpoint;
these are the actual determinants from the twistor chart. Therefore both
dimensionless scalar cross-ratios are invariant simultaneously. No claim is
made about the value of a correlator at these invariants. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossRatios
open AdS5CFT4.SUSY.Conformal
open AdS5CFT4.SUSY.ProjectiveSix
open AdS5CFT4.SUSY.Super
open AdS5CFT4.SUSY.Super.Plucker

def interval (x y : Vec) := dot (x-y) (x-y)

theorem interval_swap (x y : Vec) : interval x y=interval y x := by
  simp [interval,dot]; ring

theorem ray_separation (x y : Vec) (r s : ℝ) :
    form (r • boundary x-s • boundary y) = r*s*interval x y := by
  simp [form,boundary,interval,dot,smul_eq_mul]; ring

def scale (G:TMat) (x:Vec) := (bulk (compactElement G) (boundary x)).1

theorem actual_scale {G:TMat} (hu:pseudoUnitary G) (hd:G.det=1) {x:Vec}
    (hx : (lower G (sigma x)).det≠0) :
    scale G x≠0 ∧ bulk (compactElement G) (boundary x)=scale G x • boundary (minkowskiMap G x) := by
  obtain ⟨_,s,ns,hs⟩:=bulk_boundary_rays hu hd x hx
  have S : scale G x=s := by
    simpa [scale,boundary,smul_eq_mul] using congrArg Prod.fst hs
  exact ⟨S ▸ ns,S ▸ hs⟩

/-- Equality for actual signed intervals, stronger than null preservation. -/
theorem interval_covariant {G:TMat} (hu:pseudoUnitary G) (hd:G.det=1) {x y:Vec}
    (hx : (lower G (sigma x)).det≠0) (hy : (lower G (sigma y)).det≠0) :
    interval x y=scale G x*scale G y*interval (minkowskiMap G x) (minkowskiMap G y) := by
  have e:=spin_bulk_isometry (compact_special hu hd) (boundary x-boundary y)
  rw [map_sub,(actual_scale hu hd hx).2,(actual_scale hu hd hy).2,ray_separation] at e
  have id:=ray_separation x y 1 1
  simp only [one_smul,one_mul] at id
  exact id.symm.trans e.symm

abbrev Quad := Fin 4→Vec
def U (q:Quad) := interval (q 0) (q 1)*interval (q 2) (q 3)/(interval (q 0) (q 2)*interval (q 1) (q 3))
def V (q:Quad) := interval (q 0) (q 3)*interval (q 1) (q 2)/(interval (q 0) (q 2)*interval (q 1) (q 3))

private theorem cancel4 (A B C D x y p q:ℝ) (nz:A*B*C*D≠0) :
    ((A*B*x)*(C*D*y))/((A*C*p)*(B*D*q))=x*y/(p*q) ∧
    ((A*D*x)*(B*C*y))/((A*C*p)*(B*D*q))=x*y/(p*q) := by
  have den : (A*C*p)*(B*D*q)=(A*B*C*D)*(p*q) := by ring
  have e : (A*B*x)*(C*D*y)=(A*B*C*D)*(x*y) := by ring
  have f : (A*D*x)*(B*C*y)=(A*B*C*D)*(x*y) := by ring
  rw [e,f,den,mul_div_mul_left _ _ nz]
  exact ⟨rfl,rfl⟩

/-- The identities include null numerators; a physical nonsingular four-point
chart still imposes nonzero denominator intervals. -/
theorem both_invariant {G:TMat} (hu:pseudoUnitary G) (hd:G.det=1) (q:Quad)
    (hq : ∀i, (lower G (sigma (q i))).det≠0) :
    U q=U (minkowskiMap G ∘ q) ∧ V q=V (minkowskiMap G ∘ q) := by
  let r:=fun i:Fin 4 ↦ scale G (q i)
  let d:=fun i j:Fin 4 ↦ interval (minkowskiMap G (q i)) (minkowskiMap G (q j))
  have E (i j:Fin 4) : interval (q i) (q j)=r i*r j*d i j := interval_covariant hu hd (hq i) (hq j)
  have nz : r 0*r 1*r 2*r 3≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (actual_scale hu hd (hq 0)).1 (actual_scale hu hd (hq 1)).1)
      (actual_scale hu hd (hq 2)).1) (actual_scale hu hd (hq 3)).1
  constructor
  · unfold U; rw [E,E,E,E]; exact (cancel4 _ _ _ _ _ _ _ _ nz).1
  · unfold V; rw [E,E,E,E]; exact (cancel4 _ _ _ _ _ _ _ _ nz).2

#print axioms interval_covariant
#print axioms both_invariant
end AdS5CFT4.SUSY.CrossRatios
