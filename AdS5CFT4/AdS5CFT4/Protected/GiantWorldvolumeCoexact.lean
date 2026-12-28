import AdS5CFT4.Protected.GiantWorldvolumeVectorMode

/-! Actual coexactness of nonzero curl eigenfields. The body-frame
covariant derivative of a two-form uses the independently derived
round Levi-Civita coefficients Γ_ijk=ε_ijk, including both covariant
slots. Its negative contraction is the codifferential. The Hodge
two-form is the true antisymmetric complementary-frame tensor, and
δ⋆A=−curl A in the selected old geometric curl orientation. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open AdS4CFT3.OneLoop.Frame
open Complex Matrix Finset Quaternion
open scoped Quaternion Classical

abbrev TwoBody:=Fin 3→Fin 3→H→ℂ

def hodgeBody(A:VecField):TwoBody:=fun i j q=>
 !![0,A 2 q,-A 1 q;-A 2 q,0,A 0 q;A 1 q,-A 0 q,0] i j

def bodyCovD(B:TwoBody)(a i j:Fin 3)(q:H):ℂ:=
 E a (B i j) q-
 (∑k:Fin 3,(eps a i k:ℂ)*B k j q)-
 (∑k:Fin 3,(eps a j k:ℂ)*B i k q)

def bodyCodiff(B:TwoBody):VecField:=fun i q=> -∑a:Fin 3,bodyCovD B a a i q

lemma E_zero(i:Fin 3)(q:H):E i (fun _=>0) q=0:=by unfold E;simp
lemma E_neg(i:Fin 3){f:H→ℂ}{q:H}(hf:DifferentiableAt ℝ f q):E i (fun r=>-f r) q= -E i f q:=by
 unfold E
 change fderiv ℝ (-f) q (frame i q)=_
 rw [hf.hasFDerivAt.neg.fderiv]
 rfl

theorem actual_hodge_antisymmetric(A:VecField)(i j:Fin 3)(q:H):hodgeBody A i j q= -hodgeBody A j i q:=by
 fin_cases i <;>fin_cases j <;>simp [hodgeBody]

theorem actual_codiff_hodge(A:VecField)(hA:∀i q,DifferentiableAt ℝ (A i) q):
 bodyCodiff (hodgeBody A)=scaleVec (-1) (bodyCurl A):=by
 funext i q
 have D(a j k:Fin 3):E a (hodgeBody A j k) q=!![0,E a (A 2) q,-E a (A 1) q;-E a (A 2) q,0,E a (A 0) q;E a (A 1) q,-E a (A 0) q,0] j k:=by
  fin_cases j <;>fin_cases k <;>first | exact E_zero a q | exact E_neg a (hA _ q) | rfl
 fin_cases i <;>simp [bodyCodiff,bodyCovD,hodgeBody,bodyCurl,scaleVec,cartCurl,eps,Fin.sum_univ_three,D] <;>ring

def positivePrimitive(n:ℕ)(x y:ℂ):TwoBody:=hodgeBody (scaleVec (-(((n:ℂ)+2)⁻¹)) (positiveVec n x y))

theorem actual_positive_coexact(n:ℕ)(x y:ℂ):bodyCodiff (positivePrimitive n x y)=positiveVec n x y:=by
 unfold positivePrimitive
 have H(i:Fin 3)(q:H):DifferentiableAt ℝ (scaleVec (-(((n:ℂ)+2)⁻¹)) (positiveVec n x y) i) q:=(positive_vec_diff n x y i q).const_mul _
 rw [actual_codiff_hodge _ H,actual_curl_scale _ _ (positive_vec_diff n x y),actual_positive_curl_eigen]
 funext i q
 unfold scaleVec
 have hn:((n:ℂ)+2)≠0:=by exact_mod_cast (show (n:ℝ)+2≠0 by positivity)
 field_simp [hn] <;>ring

#print axioms actual_codiff_hodge
#print axioms actual_positive_coexact
end AdS5CFT4.Protected.GiantFluct
