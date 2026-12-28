import AdS5CFT4.Protected.TwoFormActionDiagonal

/-! Exact complex *bilinear* (no conjugation) cubic G3 metric pair.
The actual Lorentzian Hodge anti-isometry for Hermitian forms acquires
the opposite sign for I⋆ under this bilinear because conjugation
changes I→−I. Thus contraction of two genuine first-order external
two-form eigenmodes reduces to m₁m₂ times the original bilinear B₂
pair. This is the geometric reason for the mixed signed-mass
selection, not a Hermitian norm extrapolation or assigned charge. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauCubic
open Complex Finset
open Action
open scoped Classical ComplexConjugate

def bilinear(a:ℝ)(p:ℕ)(B C:Coeff):ℂ:=pair a p (fun I=>conj (B I)) C

lemma actual_bilinear(a:ℝ)(p:ℕ)(B C:Coeff):
 bilinear a p B C=∑I:Slot,if I.card=p then (hScale a p:ℂ)*(timeSign I:ℂ)*B I*C I else 0:=by
 unfold bilinear pair
 simp
lemma bilinear_left(a:ℝ)(p:ℕ)(B C:Coeff)(c:ℂ):
 bilinear a p (fun I=>c*B I) C=c*bilinear a p B C:=by
 unfold bilinear
 simp_rw [map_mul]
 rw [pair_scale_left]
 simp
lemma bilinear_right(a:ℝ)(p:ℕ)(B C:Coeff)(c:ℂ):
 bilinear a p B (fun I=>c*C I)=c*bilinear a p B C:=by
 exact pair_scale_right _ _ _ _ _

lemma conjugate_Istar(a:ℝ)(B:Coeff):
 (fun I=>conj (Istar a B I))=(fun I=>(-1)*Istar a (fun J=>conj (B J)) I):=by
 funext I
 unfold Istar starA
 simp [map_mul,Complex.conj_I,Complex.conj_ofReal,map_intCast]

theorem measured_bilinear_star{a:ℝ}(ha:a≠0)(B C:Coeff):
 bilinear a 2 (Istar a B) (Istar a C)=bilinear a 3 B C:=by
 unfold bilinear
 rw [conjugate_Istar,pair_scale_left,original_kinetic_sign ha]
 simp

def derivativeVertex(L:ℝ)(x:Chart)(k:ℕ)(B C:Field):ℂ:=
 bilinear (aScale L x) 3 (d5 B x) (d5 C x)+(eigenvalue k L:ℂ)*bilinear (aScale L x) 2 (B x) (C x)

/-- With true original exterior forms, the local on-shell vertex
reduces to a single mass combination. Here the sphere integral of
the (2,1) angular derivative will independently be supplied by the
actual measured angular eigenvalue, not a fitting condition. -/
theorem actual_mode_read{L:ℝ}(hL:0<L)(x:Chart)(hx:0<x 4)(k:ℕ)(B C:Field)(m n:ℝ)
 (hB:massOp L B=cscale (m:ℂ) B)(hC:massOp L C=cscale (n:ℂ) C):
 derivativeVertex L x k B C=((m*n+eigenvalue k L:ℝ):ℂ)*bilinear (aScale L x) 2 (B x) (C x):=by
 have E:Istar (aScale L x) (d5 B x)=fun I=>(m:ℂ)*B x I:=by
  exact congrFun hB x
 have F:Istar (aScale L x) (d5 C x)=fun I=>(n:ℂ)*C x I:=by
  exact congrFun hC x
 unfold derivativeVertex
 rw [←measured_bilinear_star (positive_a hL hx).ne',E,F,bilinear_left,bilinear_right]
 push_cast
 ring

theorem mixed_branch_zero{L:ℝ}(hL:0<L)(x:Chart)(hx:0<x 4)(k:ℕ)(B C:Field)
 (hB:massOp L B=cscale (plusMass k L:ℂ) B)(hC:massOp L C=cscale (minusMass k L:ℂ) C):
 derivativeVertex L x k B C=0:=by
 rw [actual_mode_read hL x hx k B C _ _ hB hC,(roots_sum_mul hL k).2]
 simp

lemma same_branch_factor{L:ℝ}(hL:0<L)(k:ℕ):
 plusMass k L*plusMass k L+eigenvalue k L=plusMass k L*(plusMass k L-minusMass k L) ∧
 minusMass k L*minusMass k L+eigenvalue k L= -(minusMass k L)*(plusMass k L-minusMass k L):=by
 constructor <;>linear_combination (roots_sum_mul hL k).2

#print axioms measured_bilinear_star
#print axioms actual_mode_read
#print axioms mixed_branch_zero
#print axioms same_branch_factor
end AdS5CFT4.Protected.KK.ThreeForm.TauCubic
