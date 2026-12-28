import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
noncomputable section
namespace AdS5CFT4.Protected.TauPairTop
open MeasureTheory
open scoped TensorProduct Classical Matrix
variable {V:Type*}[AddCommGroup V][Module ℂ V]
abbrev End(V:Type*)[AddCommGroup V][Module ℂ V]:=Module.End ℂ V
abbrev VV(V:Type*)[AddCommGroup V][Module ℂ V]:=V⊗[ℂ]V
/-- Odd coproduct on doubleton sectors. -/
def coprod(p Q:End V):End (VV V):=TensorProduct.map Q LinearMap.id+TensorProduct.map p Q
lemma coproduct_read(p Q:End V)(x y:V):coprod p Q (x⊗ₜ[ℂ]y)=Q x⊗ₜ[ℂ]y+p x⊗ₜ[ℂ]Q y:=by simp [coprod]
def four(Q:Fin 4→End V)(x:V):V:=Q 3 (Q 2 (Q 1 (Q 0 x)))
def eight(p:End V)(L R:Fin 4→End V)(x:VV V):VV V:=four (fun i=>coprod p (R i)) (four (fun i=>coprod p (L i)) x)
lemma left_step(p Q:End V)(x y:V)(h:Q y=0):coprod p Q (x⊗ₜ[ℂ]y)=Q x⊗ₜ[ℂ]y:=by simp [coproduct_read,h]
lemma right_step(p Q:End V)(x y:V)(h:Q x=0)(hp:p x=x):coprod p Q (x⊗ₜ[ℂ]y)=x⊗ₜ[ℂ]Q y:=by simp [coproduct_read,h,hp]
lemma left_four(p:End V)(L:Fin 4→End V)(x y:V)(h:∀i,L i y=0):four (fun i=>coprod p (L i)) (x⊗ₜ[ℂ]y)=four L x⊗ₜ[ℂ]y:=by unfold four;simp only [left_step _ _ _ _ (h 0),left_step _ _ _ _ (h 1),left_step _ _ _ _ (h 2),left_step _ _ _ _ (h 3)]
lemma right_four(p:End V)(R:Fin 4→End V)(x y:V)(h:∀i,R i x=0)(hp:p x=x):four (fun i=>coprod p (R i)) (x⊗ₜ[ℂ]y)=x⊗ₜ[ℂ]four R y:=by unfold four;simp only [right_step _ _ _ _ (h 0) hp,right_step _ _ _ _ (h 1) hp,right_step _ _ _ _ (h 2) hp,right_step _ _ _ _ (h 3) hp]
/-- Historical complementary physical chiral labels, even SU4 flavor
permutation preserving the marginal readout, explicit inputs. -/
theorem true_eight(p:End V)(L R:Fin 4→End V)(U:V≃ₗ[ℂ]V)(z m:V)
 (left:four L z=m)(inactive:∀i,R i z=0)(exL:∀i v,L i (U v)=U (R i v))(exR:∀i v,R i (U v)=U (L i v))(top:U m=m)
 (kill:∀i,R i m=0)(even:p m=m):eight p L R (z⊗ₜ[ℂ]U z)=m⊗ₜ[ℂ]m:=by
 have I:∀i,L i (U z)=0:=by intro i;rw [exL,inactive,map_zero]
 have E:four R (U z)=m:=by unfold four;simp_rw [exR];change U (four L z)=m;rw [left,top]
 rw [eight,left_four p L z (U z) I,left,right_four p R m (U z) kill even,E]
def productRead(r:V→ₗ[ℂ]ℂ):VV V→ₗ[ℂ]ℂ:=TensorProduct.lift {
 toFun:=fun x=>r x • r
 map_add':=by intro x y;simp [map_add,add_smul]
 map_smul':=by intro a x;simp [map_smul,smul_smul] }
lemma read_tmul(r:V→ₗ[ℂ]ℂ)(x y:V):productRead r (x⊗ₜ[ℂ]y)=r x*r y:=by simp [productRead,smul_eq_mul]
theorem actual_nonzero(r:V→ₗ[ℂ]ℂ)(m:V)(h:r m≠0):m⊗ₜ[ℂ]m≠0:=by
 intro H;have E:=congrArg (productRead r) H
 rw [read_tmul,map_zero] at E;exact mul_ne_zero h h E
theorem physical_top(r:V→ₗ[ℂ]ℂ)(m:V)(v:VV V)(h:v=m⊗ₜ[ℂ]m):productRead r v=(r m)^2:=by rw [h,read_tmul,pow_two]
/-- Determinant character of two Lorentz copies of conjugate SU4
fundamental is one. The actual CAR alternating map is input. -/
theorem flavorDet(U:Matrix (Fin 4) (Fin 4) ℂ)(h:U.det=1):
 (Matrix.fromBlocks Uᴴ 0 0 Uᴴ).det=1:=by rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_conjTranspose,h];norm_num
variable {I E W:Type*}[Fintype I][DecidableEq I][AddCommGroup E][Module ℂ E][AddCommGroup W][Module ℂ W]
lemma alt_basis (b:Module.Basis I ℂ E)(A:E [⋀^I]→ₗ[ℂ] W): A=b.det.smulRight (A b):=by
 refine Module.Basis.ext_alternating b ?_
 intro i hi
 let σ:Equiv.Perm I:=Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
 change A (b∘σ)=(b.det.smulRight (A b)) (b∘σ)
 simp [AlternatingMap.map_perm,Module.Basis.det_self,AlternatingMap.smulRight]
theorem actual_alt_invariant(b:Module.Basis I ℂ E)(A:E [⋀^I]→ₗ[ℂ] W)(w:I→E)(h:b.det w=1):A w=A b:=by
 have E:=congrArg (fun f:E [⋀^I]→ₗ[ℂ] W=>f w) (alt_basis b A)
 simpa [AlternatingMap.smulRight,h] using E
/-- Actual Bochner averaging on invariant probability measure,
with prior covariant Q8 map and true singlet top explicit. -/
theorem measured_singlet_top{G E W:Type*}[MeasurableSpace G][NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E][NormedAddCommGroup W][NormedSpace ℂ W][CompleteSpace W]
 (μ:MeasureTheory.Measure G)[MeasureTheory.IsProbabilityMeasure μ]
 (ρ: G→E→E)(τ:G→W→W)(A:E→L[ℂ]W)(x:E)(y:W)(hx:MeasureTheory.Integrable (fun g=>ρ g x) μ)
 (cov:∀g,A (ρ g x)=τ g (A x))(top:A x=y)(sing:∀g,τ g y=y):
 A (∫g,ρ g x ∂μ)=y:=by
 rw [←A.integral_comp_comm hx];simp_rw [cov,top,sing];simp
lemma raise_once(H Q:End V)(h:∀v,H (Q v)=Q (H v)+(1/2:ℂ) • Q v)(v:V)(d:ℂ)(hv:H v=d • v):H (Q v)=(d+1/2) • Q v:=by rw [h,hv,map_smul,add_smul]
lemma four_energy(H:End V)(Q:Fin 4→End V)(h:∀i v,H (Q i v)=Q i (H v)+(1/2:ℂ) • Q i v)(v:V)(d:ℂ)(hv:H v=d • v):H (four Q v)=(d+2) • four Q v:=by
 have a:=raise_once H (Q 0) (h 0) v d hv
 have b:=raise_once H (Q 1) (h 1) _ _ a
 have c:=raise_once H (Q 2) (h 2) _ _ b
 have e:=raise_once H (Q 3) (h 3) _ _ c
 unfold four;convert e using 1;congr 1;ring
theorem eight_energy(Rpar:End V)(Q₁ Q₂:Fin 4→End V)(v:VV V)(d:ℂ)
 (energy:End (VV V))(hL:∀i w,energy (coprod Rpar (Q₁ i) w)=coprod Rpar (Q₁ i) (energy w)+(1/2:ℂ) • coprod Rpar (Q₁ i) w)
 (hR:∀i w,energy (coprod Rpar (Q₂ i) w)=coprod Rpar (Q₂ i) (energy w)+(1/2:ℂ) • coprod Rpar (Q₂ i) w)(hv:energy v=d • v):energy (eight Rpar Q₁ Q₂ v)=(d+4) • eight Rpar Q₁ Q₂ v:=by
 unfold eight
 have E:=four_energy energy (fun i=>coprod Rpar (Q₁ i)) hL v d hv
 have J:=four_energy energy (fun i=>coprod Rpar (Q₂ i)) hR _ _ E
 convert J using 1;congr 1;ring
#print axioms true_eight
#print axioms actual_nonzero
#print axioms flavorDet
#print axioms actual_alt_invariant
#print axioms measured_singlet_top
#print axioms eight_energy
end AdS5CFT4.Protected.TauPairTop
