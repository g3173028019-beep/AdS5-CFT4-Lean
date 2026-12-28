import AdS5CFT4.Protected.GravitonPalatini
/-! # Curvature variation from the actual Palatini tensor
Only the traced internal index is summed. Symmetry and antisymmetry of
the two Busemann legs reduce that trace without fixing the external indices
or treating a shear channel as a complete spin-two field. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton
open Real Filter VectorExchange
lemma triReg (f:P→ℝ) (x y z:P→P) (p:P) (q i j k:I) (F:regular f p q)
    (A:regular (fun w=>x w i) p q) (B:regular (fun w=>y w j) p q) (C:regular (fun w=>z w k) p q):
    regular (fun w=>tri f x y z w i j k) p q:=((F.mul A).mul B).mul C
lemma triD (f:P→ℝ) (x y z:P→P) (p:P) (q i j k:I) (F:regular f p q)
    (A:regular (fun w=>x w i) p q) (B:regular (fun w=>y w j) p q) (C:regular (fun w=>z w k) p q):
    d3 (tri f x y z) p q i j k=fgrad f p q*x p i*y p j*z p k+
      f p*(dcov x p q i*y p j*z p k+x p i*dcov y p q j*z p k+x p i*y p j*dcov z p q k):=by
  have e:=(((F.hasDerivAt.mul A.hasDerivAt).mul B.hasDerivAt).mul C.hasDerivAt).deriv
  change deriv (fun s=>f (seg p q s)*x (seg p q s) i*y (seg p q s) j*z (seg p q s) k) 0=_ at e
  simp only [Pi.mul_apply,seg0] at e
  unfold d3 tri fgrad dcov dir;rw [e];ring
lemma sum3D (X Y Z:T3) (p:P) (q i j k:I)
    (A:regular (fun w=>X w i j k) p q) (B:regular (fun w=>Y w i j k) p q)
    (C:regular (fun w=>Z w i j k) p q):
    d3 (sum3 X Y Z) p q i j k=d3 X p q i j k+d3 Y p q i j k-d3 Z p q i j k/2:=by
  have e:=((A.hasDerivAt.add B.hasDerivAt).sub (C.hasDerivAt.div_const 2)).deriv
  change deriv (fun s=>X (seg p q s) i j k+Y (seg p q s) i j k-Z (seg p q s) i j k/2) 0=_ at e
  unfold d3 sum3 dir;rw [e];ring

/-- Pointwise contraction form of δR_ij for the k-th term, before tracing k. -/
def ricTerm (n d:P) (i j k:I):ℝ:=
  -(3/2:ℝ)*(d i*d j)*(n k*n k)+(3/2:ℝ)*(d i*n j+d j*n i)*(n k*d k)+
  (2*del i j-3/2*(n i*n j))*(d k*d k)-2*d j*(del k i*d k)-d i*(del k j*d k)+d i*d j
lemma curvTerm {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (i j k:I):
    d3 (connection (metric a b)) p k k i j-d3 (connection (metric a b)) p j k i k=
    H a b p*ricTerm (N a b p) (D a b p) i j k:=by
  have X (q i j k:I):=triReg _ _ _ _ p q i j k (regH hz ha hb q) (regD hz ha hb q i) (regN hz ha hb q j) (regD hz ha hb q k)
  have Y (q i j k:I):=triReg _ _ _ _ p q i j k (regH hz ha hb q) (regD hz ha hb q i) (regD hz ha hb q j) (regN hz ha hb q k)
  have Z (q i j k:I):=triReg _ _ _ _ p q i j k (regH hz ha hb q) (regN hz ha hb q i) (regD hz ha hb q j) (regD hz ha hb q k)
  have XE (q i j k:I):=triD _ _ _ _ p q i j k (regH hz ha hb q) (regD hz ha hb q i) (regN hz ha hb q j) (regD hz ha hb q k)
  have YE (q i j k:I):=triD _ _ _ _ p q i j k (regH hz ha hb q) (regD hz ha hb q i) (regD hz ha hb q j) (regN hz ha hb q k)
  have ZE (q i j k:I):=triD _ _ _ _ p q i j k (regH hz ha hb q) (regN hz ha hb q i) (regD hz ha hb q j) (regD hz ha hb q k)
  have GE (q i j k:I):=sum3D _ _ _ p q i j k (X q i j k) (Y q i j k) (Z q i j k)
  simp_rw [genuine hz ha hb];unfold gamma;rw [GE,GE]
  simp_rw [XE,YE,ZE,dH hz ha hb,dN hz ha hb,dD hz ha hb,del_self]
  unfold ricTerm;rw [del_symm j k,del_symm j i]
  ring
end AdS5CFT4.Protected.Witten.Graviton
#print axioms AdS5CFT4.Protected.Witten.Graviton.curvTerm
