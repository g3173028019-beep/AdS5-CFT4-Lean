import AdS5CFT4.Moduli.TenS5ChiralGeneralTTGeometry
import AdS5CFT4.Gauge.KKNonlinearTProjection
noncomputable section
namespace AdS5CFT4.Moduli.ChiralNonroundKinetic
open Finset Matrix AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram
open AdS5CFT4.Moduli.ChiralHermitianScalarSource (rA rB radialNorm actual_radial_norm)
open AdS5CFT4.Moduli.ChiralHermitianHessian (radial_swap pair_double)
open AdS5CFT4.Moduli.ChiralGeneralTT (actual_radial_tangent)
open AdS5CFT4.Gauge.KKNonAbelian (qWarp tangentQ)
open scoped Matrix BigOperators
abbrev Mat:=Matrix Axis Axis ℝ
def zSq(z:Vec):ℝ:=z⬝ᵥz
def normP(z:Vec):Mat:=1-(zSq z)⁻¹•vecMulVec z z
/-- Actual arbitrary positive symmetric square root D of physical T.
 Tangent inverse Schur complement is the already checked qWarp/T
 projection; no simultaneous diagonal choice imposed. -/
lemma actual_delta(D:Mat)(hs:Dᵀ=D)(y:Vec):qWarp (D*D) y=zSq (D*ᵥy):=by
 unfold qWarp zSq;rw [←Matrix.mulVec_mulVec]
 have E:=Matrix.dotProduct_transpose_mulVec D y (D*ᵥy)
 rw [hs] at E;exact E
lemma actual_Qfactor(D:Mat)(hs:Dᵀ=D)(y:Vec):tangentQ (D*D) y=D*normP (D*ᵥy)*D:=by
 have E:D*vecMulVec (D*ᵥy) (D*ᵥy)*D=vecMulVec ((D*D)*ᵥy) ((D*D)*ᵥy):=by
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,←Matrix.mulVec_transpose,hs,Matrix.mulVec_mulVec]
 unfold tangentQ normP;rw [actual_delta D hs y]
 simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]
 rw [E]
lemma actual_P_preserve(z:Vec)(W:Mat)(ht:z ᵥ* W=0):normP z*W=W:=by
 have E:vecMulVec z z*W=0:=by
  rw [Matrix.vecMulVec_mul,ht]
  ext i j;simp [Matrix.vecMulVec_apply]
 unfold normP;rw [Matrix.sub_mul,one_mul,Matrix.smul_mul,E,smul_zero,sub_zero]
def formR(A:AData)(z:Vec):Mat:=fun i j=>rA A z i j
def formB(A:AData)(z:Vec):Mat:=fun i j=>rB A z i j
lemma actual_form_tangent(A:AData)(z:Vec):z ᵥ* formR A z=0 ∧ z ᵥ* formB A z=0:=by
 constructor
 · funext j;change (∑a:Axis,z a*rA A z a j)=0;exact (actual_radial_tangent A z j).1
 · funext j;change (∑a:Axis,z a*rB A z a j)=0;exact (actual_radial_tangent A z j).2
lemma actual_radial_trace(A:AData)(z:Vec):
 (formR A z*formR A z).trace+(formB A z*formB A z).trace= -2*radialNorm A z:=by
 change (∑a:Axis,∑b:Axis,rA A z a b*rA A z b a)+(∑a:Axis,∑b:Axis,rB A z a b*rB A z b a)=_
 rw [←sum_add_distrib];simp_rw [←sum_add_distrib]
 have E (a b:Axis):rA A z a b*rA A z b a+rB A z a b*rB A z b a= -((rA A z a b)^2+(rB A z a b)^2):=by
  obtain ⟨H,K⟩:=radial_swap A z a b;rw [H,K];ring
 simp_rw [E,sum_neg_distrib]
 have H:=pair_double (fun a b=>(rA A z a b)^2+(rB A z a b)^2)
  (fun a b=>by obtain ⟨R,B⟩:=radial_swap A z a b;rw [R,B];ring)
  (fun a=>by
    obtain ⟨R,B⟩:=radial_swap A z a a
    have X:rA A z a a=0:=by linarith
    have Y:rB A z a a=0:=by linarith
    simp [X,Y])
 rw [H];unfold radialNorm;ring
lemma actual_radial_trace_read(A:AData)(z:Vec):
 (formR A z*formR A z).trace+(formB A z*formB A z).trace= -2*mag2 A*zSq z:=by
 rw [actual_radial_trace,actual_radial_norm];unfold zSq dotProduct;simp_rw [pow_two];ring
#print axioms actual_delta
#print axioms actual_Qfactor
#print axioms actual_P_preserve
#print axioms actual_form_tangent
#print axioms actual_radial_trace_read
end AdS5CFT4.Moduli.ChiralNonroundKinetic
