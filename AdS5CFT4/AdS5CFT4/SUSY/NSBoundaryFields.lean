import AdS5CFT4.SUSY.NSBoundaryPolynomial
/-! Physical finite-colour reflected regular half-space fields:
odd scalar Y and normal gauge vanish, even normal derivatives
vanish, and the original nonabelian mixed curvature vanishes.
This is the selected smooth reflection realization of the
ordinary NS5 boundary, not the general boundary matter theory. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.IIBSpin.NSBoundary
open ClassicalSYM AdS5CFT4.Gauge
def labelSign(i:Label):ℂ:=reflection (labelEquiv.symm i)
lemma ext_label_read(μ:Space):labelSign (.inl μ)=spaceSign μ:=physical_boundary_slots.1 μ
lemma sign_alternatives(i:Label):labelSign i=1∨labelSign i= -1:=by
 unfold labelSign reflection;split_ifs <;>simp
abbrev VecField(N:ℕ):=Bosons N P4
def reflectedFields {N:ℕ}(C0:VecField N):Prop:=
 ∀i a b,reflectPoly (C0 i a b)=MvPolynomial.C (labelSign i)*C0 i a b
def boundaryEval {N:ℕ}(x:Space→ℂ)(A:Colour N P4):Colour N ℂ:=A.map (MvPolynomial.eval x)
lemma eval_bracket {N:ℕ}(x:Space→ℂ)(A B:Colour N P4):
 boundaryEval x (bracket A B)=bracket (boundaryEval x A) (boundaryEval x B):=by
 unfold boundaryEval bracket
 ext a b
 simp [Matrix.map_apply,Matrix.mul_apply]
theorem actual_Dirichlet {N:ℕ}(x:Space→ℂ)(hx:x 3=0)(C0:VecField N)(e:reflectedFields C0)
 (i:Label)(hi:labelSign i= -1):boundaryEval x (C0 i)=0:=by
 ext a b
 change MvPolynomial.eval x (C0 i a b)=0
 apply actual_odd_value x hx
 have E:=e i a b
 simpa [hi] using E
theorem actual_derivative_parity {N:ℕ}(x:Space→ℂ)(hx:x 3=0)(C0:VecField N)(e:reflectedFields C0)
 (i j:Label)(h:labelSign i*labelSign j= -1):
 boundaryEval x (slotD pc i (C0 j))=0:=by
 rcases i with μ|I
 · ext a b
   change MvPolynomial.eval x (pderiv μ (C0 j a b))=0
   rw [ext_label_read] at h
   exact actual_parity_derivative x hx μ (labelSign j) _ (e j a b) h
 · simp [slotD,boundaryEval]
lemma mixed_product_sign(i j:Label)(h:labelSign i*labelSign j≠1):
 labelSign i*labelSign j= -1 ∧ (labelSign i= -1∨labelSign j= -1):=by
 rcases sign_alternatives i with hi|hi <;>rcases sign_alternatives j with hj|hj <;>simp_all
theorem actual_mixed_curvature {N:ℕ}(x:Space→ℂ)(hx:x 3=0)(C0:VecField N)(e:reflectedFields C0)
 (i j:Label)(h:labelSign i*labelSign j≠1):
 boundaryEval x (tensor pc C0 i j)=0:=by
 have H:=mixed_product_sign i j h
 have F:=actual_derivative_parity x hx C0 e i j H.1
 have FS:=actual_derivative_parity x hx C0 e j i (by rw [mul_comm,H.1])
 have B:boundaryEval x (bracket (C0 i) (C0 j))=0:=by
  rw [eval_bracket]
  rcases H.2 with h|h
  · rw [actual_Dirichlet x hx C0 e i h];simp [bracket]
  · rw [actual_Dirichlet x hx C0 e j h];simp [bracket]
 have K:boundaryEval x (tensor pc C0 i j)=
  boundaryEval x (slotD pc i (C0 j))-boundaryEval x (slotD pc j (C0 i))+boundaryEval x (bracket (C0 i) (C0 j)):=by
  unfold tensor boundaryEval
  ext a b
  simp [Matrix.map_apply]
 rw [K,F,FS,B];simp
theorem actual_normal_Neumann {N:ℕ}(x:Space→ℂ)(hx:x 3=0)(C0:VecField N)(e:reflectedFields C0)
 (j:Label)(hj:labelSign j=1):boundaryEval x (tensor pc C0 (.inl 3) j)=0:=by
 apply actual_mixed_curvature x hx C0 e
 rw [ext_label_read,hj]
 norm_num [spaceSign]
#print axioms actual_Dirichlet
#print axioms actual_derivative_parity
#print axioms actual_mixed_curvature
#print axioms actual_normal_Neumann
end AdS5CFT4.SUSY.IIBSpin.NSBoundary
