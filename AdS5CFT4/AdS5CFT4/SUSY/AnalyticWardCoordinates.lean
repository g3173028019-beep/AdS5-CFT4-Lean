import AdS5CFT4.SUSY.AnalyticWardDegreeLaw
import AdS5CFT4.SUSY.AnalyticWardBlocks

/-! Literal Grassmann degree of every fractional-action coefficient
in the actual analytic coordinates, at the generic fraction-field
bosonic point. This is independent of sign choices for extracting
the external odd parameter. The corresponding coefficientwise
bosonic derivation is supplied additively on the coefficient field. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.AnalyticWard
variable {R:Type*}[Field R][CharZero R]{I:Type*}[Fintype I][DecidableEq I][LinearOrder I]
lemma gen_degree(i:I):homogeneous 1 (gen (R:=R) i):=by
 apply homogeneous_of_euler
 unfold gen
 simpa [euler_one] using euler_gen_mul (Pi.single i (1:R)) (1:Grass R I)
lemma scalar_degree(r:R):homogeneous 0 (algebraMap R (Grass R I) r):=by
 apply homogeneous_of_euler
 rw [euler_apply]
 have E:∀i:I,pick (R:=R) i (algebraMap R (Grass R I) r)=0:=fun i=>CliffordAlgebra.contractLeft_algebraMap _ _ _
 simp [E]

def matDegree {J L:Type*}(d:ℕ)(A:Matrix J L (Grass R I)):Prop:=∀j l,homogeneous d (A j l)
lemma mat_add {J L:Type*}{d:ℕ}{A B:Matrix J L (Grass R I)}
 (hA:matDegree d A)(hB:matDegree d B):matDegree d (A+B):=by
 intro i j
 exact homogeneous_add (hA i j) (hB i j)
lemma mat_mul {J T L:Type*}[Fintype T]{a b:ℕ}{A:Matrix J T (Grass R I)}{B:Matrix T L (Grass R I)}
 (hA:matDegree a A)(hB:matDegree b B):matDegree (a+b) (A*B):=by
 intro i j
 rw [Matrix.mul_apply]
 exact homogeneous_sum _ _ (fun k _=>homogeneous_mul (hA i k) (hB k j))
lemma mat_trace {J:Type*}[Fintype J]{d:ℕ}{A:Matrix J J (Grass R I)}
 (hA:matDegree d A):homogeneous d A.trace:=homogeneous_sum _ _ (fun i _=>hA i i)
lemma homogeneous_neg {d:ℕ}{f:Grass R I}(h:homogeneous d f):homogeneous d (-f):=by
 simpa using homogeneous_smul h (-1:R)
lemma homogeneous_sub {d:ℕ}{f g:Grass R I}(hf:homogeneous d f)(hg:homogeneous d g):
 homogeneous d (f-g):=by
 rw [sub_eq_add_neg]
 exact homogeneous_add hf (homogeneous_neg hg)

/-- The exact cubic polynomial blocks from actual_delta_blocks.
All bosonic coordinates and infinitesimal coefficient parameters
are represented by scalar algebra maps. The off-diagonal
coordinates are actual exterior degree-one generators. -/
theorem coordinate_shapes(x y l p a b c d α β γ δ:M2 (Grass R I))
 (X:matDegree 0 x)(Y:matDegree 0 y)(L:matDegree 1 l)(P:matDegree 1 p)
 (A:matDegree 0 a)(B:matDegree 0 b)(C:matDegree 0 c)(D:matDegree 0 d)
 (A':matDegree 0 α)(B':matDegree 0 β)(C':matDegree 0 γ)(D':matDegree 0 δ):
 matDegree 1 (a*p+l*δ+(l*γ*x+x*c*p)) ∧
 matDegree 1 (α*l+p*d+(y*γ*l+p*c*y)) ∧
 matDegree 0 (b+a*y+x*d+x*c*y) ∧
 matDegree 0 (β+α*x+y*δ+y*γ*x) ∧
 matDegree 2 (l*γ*l) ∧ matDegree 2 (p*c*p) ∧
 homogeneous 1 ((l*γ).trace-(p*c).trace):=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 · exact mat_add (mat_add (mat_mul A P) (mat_mul L D'))
     (mat_add (mat_mul (mat_mul L C') X) (mat_mul (mat_mul X C) P))
 · exact mat_add (mat_add (mat_mul A' L) (mat_mul P D))
     (mat_add (mat_mul (mat_mul Y C') L) (mat_mul (mat_mul P C) Y))
 · exact mat_add (mat_add (mat_add B (mat_mul A Y)) (mat_mul X D)) (mat_mul (mat_mul X C) Y)
 · exact mat_add (mat_add (mat_add B' (mat_mul A' X)) (mat_mul Y D')) (mat_mul (mat_mul Y C') X)
 · exact mat_mul (mat_mul L C') L
 · exact mat_mul (mat_mul P C) P
 · exact homogeneous_sub (mat_trace (mat_mul L C')) (mat_trace (mat_mul P C))

/-- Lift a supplied additive derivative of the coefficient field
(which may act nontrivially on bosonic rational functions) to the
true Grassmann algebra by fixing every exterior basis monomial. -/
def coefficientDiff(δ:R→+R)(f:Grass R I):Grass R I:=
 ∑s:Finset I,δ (coeff f s) • grassBasis s
lemma coefficientDiff_preserves(δ:R→+R){k:ℕ}{f:Grass R I}(hf:homogeneous k f):
 homogeneous k (coefficientDiff δ f):=by
 apply homogeneous_sum;intro s hs
 by_cases H:s.card=k
 · rw [←H]
   apply homogeneous_smul
   exact homogeneous_of_euler (euler_basis s)
 · rw [hf s H,map_zero,zero_smul]
   exact homogeneous_of_euler (by simp)

/-- Concrete coordinate generators and scalar parameters, ensuring
the preceding degrees are realized rather than merely postulated. -/
def liftMat(M:M2 R):M2 (Grass R I):=M.map (algebraMap R (Grass R I))
theorem liftMat_deg(M:M2 R):matDegree 0 (liftMat (I:=I) M):=fun i j=> scalar_degree (M i j)
def oddMat(f:Fin 2→Fin 2→I):M2 (Grass R I):=fun i j=>gen (f i j)
theorem oddMat_deg(f:Fin 2→Fin 2→I):matDegree 1 (oddMat (R:=R) f):=fun i j=>gen_degree (f i j)

#print axioms coordinate_shapes
#print axioms coefficientDiff_preserves
#print axioms liftMat_deg
#print axioms oddMat_deg
end AdS5CFT4.SUSY.AnalyticWard
