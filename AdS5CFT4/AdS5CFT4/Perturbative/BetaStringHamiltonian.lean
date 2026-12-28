import AdS5CFT4.Localization.BetaTsT
/-! # Independent TsT worldsheet Hamiltonian in the two-angle S³ slice

Use the already derived NS metric and B field at μ₃=0. The string-frame
Polyakov kinetic term and antisymmetric B coupling are physical inputs;
p_i denotes canonical angular momentum density divided by 1/(2πα′).
No Bethe dispersion or gauge-theory phase enters the Legendre calculation.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.BetaString
open AdS5CFT4.Localization.BetaTsT

def d (a b g : ℝ) := 1+g^2*a*b
def G1 (a b g : ℝ) := a/d a b g
def G2 (a b g : ℝ) := b/d a b g
def B12 (a b g : ℝ) := g*a*b/d a b g

theorem actual_slice (a b g : ℝ) :
    metric a b 0 g 0 0=G1 a b g ∧ metric a b 0 g 1 1=G2 a b g ∧
    metric a b 0 g 0 1=0 ∧ twoForm a b 0 g 0 1=B12 a b g := by
  simp [metric,twoForm,den,d,G1,G2,B12,div_eq_inv_mul,mul_assoc]

theorem d_pos (a b g : ℝ) (ha : 0<a) (hb : 0<b) : 0<d a b g := by
  unfold d
  positivity

def L (a b g v1 v2 s1 s2 : ℝ) :=
  (G1 a b g*(v1^2-s1^2)+G2 a b g*(v2^2-s2^2))/2+
  B12 a b g*(v1*s2-v2*s1)

def p1 (a b g v1 s2 : ℝ) := G1 a b g*v1+B12 a b g*s2
def p2 (a b g v2 s1 : ℝ) := G2 a b g*v2-B12 a b g*s1

theorem actual_momenta (a b g v1 v2 s1 s2 t : ℝ) :
    L a b g (v1+t) v2 s1 s2-L a b g v1 v2 s1 s2 =
      t*p1 a b g v1 s2+G1 a b g*t^2/2 ∧
    L a b g v1 (v2+t) s1 s2-L a b g v1 v2 s1 s2 =
      t*p2 a b g v2 s1+G2 a b g*t^2/2 := by
  constructor <;> simp only [L,p1,p2] <;> ring

def v1 (a b g p s2 : ℝ) := (p-B12 a b g*s2)/G1 a b g
def v2 (a b g p s1 : ℝ) := (p+B12 a b g*s1)/G2 a b g

theorem momentum_inverse (a b g p r s1 s2 : ℝ) (ha : 0<a) (hb : 0<b) :
    p1 a b g (v1 a b g p s2) s2=p ∧
    p2 a b g (v2 a b g r s1) s1=r := by
  have hd: d a b g≠0 := (d_pos a b g ha hb).ne'
  have h1: G1 a b g≠0 := div_ne_zero ha.ne' hd
  have h2: G2 a b g≠0 := div_ne_zero hb.ne' hd
  constructor <;> simp only [p1,p2,v1,v2] <;> field_simp [h1,h2] <;> ring

def H (a b g p r s1 s2 : ℝ) :=
  p*v1 a b g p s2+r*v2 a b g r s1-
    L a b g (v1 a b g p s2) (v2 a b g r s1) s1 s2

def H0 (a b p r t1 t2 : ℝ) :=
  (p^2/a+r^2/b+a*t1^2+b*t2^2)/2

theorem actual_H (a b g p r s1 s2 : ℝ) (ha : 0<a) (hb : 0<b) :
    H a b g p r s1 s2=H0 a b p r (s1+g*r) (s2-g*p) := by
  have hd: d a b g≠0 := (d_pos a b g ha hb).ne'
  unfold H H0 L v1 v2 G1 G2 B12
  field_simp [ha.ne',hb.ne',hd]
  unfold d
  ring

/-- Both angular contributions to the two worldsheet constraints agree:
Hamiltonian constraint from the true Legendre transform, momentum
constraint since the shift is antisymmetric. -/
theorem actual_constraints (a b g p r s1 s2 : ℝ) (ha : 0<a) (hb : 0<b) :
    H a b g p r s1 s2=H0 a b p r (s1+g*r) (s2-g*p) ∧
    p*s1+r*s2=p*(s1+g*r)+r*(s2-g*p) :=
  ⟨actual_H a b g p r s1 s2 ha hb,by ring⟩

#print axioms actual_slice
#print axioms actual_momenta
#print axioms momentum_inverse
#print axioms actual_constraints
end AdS5CFT4.Perturbative.BetaString
