import AdS5CFT4.SUSY.USp8ExteriorDegree
/-! The actual paired diagonal torus on the exterior algebra,
with weights a_i on 4 and a_i^-1 on its dual. Symplectic trace
and Lefschetz insertion are genuinely equivariant, including all
nonhomogeneous states. -/
noncomputable section
namespace AdS5CFT4.SUSY.USp8
open Finset Matrix
def scale(a:I8→ℂ):U8→ₗ[ℂ] U8 where
 toFun x i:=a i*x i
 map_add' x y:=by ext i;exact mul_add _ _ _
 map_smul' c x:=by ext i;change a i*(c*x i)=c*(a i*x i);ring
def torus(a:I8→ℂ):E8→ₐ[ℂ] E8:=ExteriorAlgebra.map (scale a)
lemma scale_basis(a:I8→ℂ)(i:I8):scale a (vBasis i)=a i • vBasis i:=by
 ext j
 by_cases h:j=i
 · subst j;simp [scale,vBasis]
 · simp [scale,vBasis,Pi.single_apply,h,Ne.symm h]
lemma scale_dual(a:I8→ℂ)(i:I8):(vDual i).comp (scale a)=a i • vDual i:=by
 ext x;rfl
lemma torus_wedge(a:I8→ℂ)(v:U8)(x:E8):
 torus a (wedge v x)=wedge (scale a v) (torus a x):=by
 simp [torus,wedge]
theorem dual_natural(f:U8→ₗ[ℂ] U8)(g:Module.Dual ℂ U8)(x:E8):
 CliffordAlgebra.contractLeft g (ExteriorAlgebra.map f x)=
 ExteriorAlgebra.map f (CliffordAlgebra.contractLeft (g.comp f) x):=by
 induction x using CliffordAlgebra.left_induction with
 | algebraMap r => simp
 | add _ _ ha hb => simp [map_add,ha,hb]
 | ι_mul y v h =>
   simp only [map_mul,ExteriorAlgebra.map_apply_ι,CliffordAlgebra.contractLeft_ι_mul,map_sub,map_smul,
    LinearMap.comp_apply] at h ⊢
   rw [h]
theorem torus_annih(a:I8→ℂ)(i:I8)(x:E8):
 annih i (torus a x)=a i • torus a (annih i x):=by
 change CliffordAlgebra.contractLeft (vDual i) (ExteriorAlgebra.map (scale a) x)=_
 rw [dual_natural,scale_dual,map_smul]
 change ExteriorAlgebra.map (scale a) ((a i • CliffordAlgebra.contractLeft (vDual i)) x)=_
 simp [torus,annih]
theorem torus_create(a:I8→ℂ)(i:I8)(x:E8):
 torus a (create i x)=a i • create i (torus a x):=by
 change torus a (wedge (vBasis i) x)=_
 rw [torus_wedge,scale_basis]
 simp [create,wedge,smul_mul_assoc]
theorem torus_contract(a:I8→ℂ)(hp:∀i:Fin 4,a (p i)*a (m i)=1)(x:E8):
 contract (torus a x)=torus a (contract x):=by
 unfold contract
 simp only [LinearMap.sum_apply,pairLower,Module.End.mul_apply,map_sum]
 apply sum_congr rfl;intro i _
 rw [torus_annih,map_smul,torus_annih,smul_smul,hp,one_smul]
theorem torus_lefschetz(a:I8→ℂ)(hp:∀i:Fin 4,a (p i)*a (m i)=1)(x:E8):
 torus a (lefschetz x)=lefschetz (torus a x):=by
 unfold lefschetz
 simp only [LinearMap.sum_apply,pairRaise,Module.End.mul_apply,map_sum]
 apply sum_congr rfl;intro i _
 rw [torus_create,torus_create,map_smul,smul_smul,hp,one_smul]
theorem torus_grade(a:I8→ℂ)(n:ℕ)(x:E8)(hx:x∈Grade n):torus a x∈Grade n:=by
 have H:(Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ n (M:=U8))))=Grade n:=
  ExteriorAlgebra.ιMulti_span_fixedDegree ℂ n
 rw [←H] at hx
 induction hx using Submodule.span_induction with
 | mem x hx=>
   obtain ⟨v,rfl⟩:=hx
   change ExteriorAlgebra.map (scale a) (ExteriorAlgebra.ιMulti ℂ n v)∈Grade n
   rw [ExteriorAlgebra.map_apply_ιMulti]
   exact multi_grade _ _
 | zero=>simp
 | add x y hx hy hx' hy'=>rw [map_add];exact (Grade n).add_mem hx' hy'
 | smul c x hx hx'=>rw [map_smul];exact (Grade n).smul_mem c hx'
def torusGrade(a:I8→ℂ)(n:ℕ):Module.End ℂ (Grade n):=
 (torus a).toLinearMap.restrict (fun x hx=>torus_grade a n x hx)
#print axioms torus_annih
#print axioms torus_contract
#print axioms torus_lefschetz
#print axioms torus_grade
end AdS5CFT4.SUSY.USp8
