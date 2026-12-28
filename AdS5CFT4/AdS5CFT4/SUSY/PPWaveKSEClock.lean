import AdS5CFT4.SUSY.PPWaveKSETransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! Actual closed-form null-time transport of BFHP spinor.
Two commuting Clifford involutions generate the actual
cosine/sine factors on the complexified positive Weyl
space, not a postulated matrix exponential derivative. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PlaneWave
open Matrix BigOperators Dyon Real
def JA:M32:=(-Complex.I) • Avol
def JS:M32:=(-Complex.I) • Svol
def Jsum:M32:=JA+JS
def Jprod:M32:=JA*JS
lemma JAsq:JA*JA= -(1:M32):=by
 unfold JA
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,A_sq,neg_mul,mul_neg,neg_neg,Complex.I_mul_I,neg_one_smul]
lemma JSsq:JS*JS= -(1:M32):=by
 unfold JS
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,S_sq,neg_mul,mul_neg,neg_neg,Complex.I_mul_I,neg_one_smul]
lemma JAS:JA*JS=JS*JA:=by
 unfold JA JS
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_mul_assoc,mul_smul_comm,smul_smul,AS]
lemma sumSq:Jsum*Jsum=(-2:ℂ) • (1:M32)+(2:ℂ) • Jprod:=by
 unfold Jsum Jprod
 rw [add_mul,mul_add,mul_add,JAsq,JSsq,←JAS]
 module
lemma sumProd:Jsum*Jprod= -Jsum:=by
 unfold Jsum Jprod
 calc
  _=(JA*JA)*JS+JA*(JS*JS):=by rw [add_mul,←mul_assoc JS,←JAS];noncomm_ring
  _=_:=by rw [JAsq,JSsq,neg_mul,mul_neg,one_mul,mul_one];abel
lemma sumU(lam:ℝ):lam • Jsum= -U lam:=by
 unfold Jsum JA JS U totalVol
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_add,smul_smul]
 module
def clock(lam t:ℝ)(v:V32):V32:=
 cos (lam*t)^2 • v+(cos (lam*t)*sin (lam*t)) • (Jsum*ᵥ v)+sin (lam*t)^2 • (Jprod*ᵥ v)
lemma clock_zero(lam:ℝ)(v:V32):clock lam 0 v=v:=by simp [clock]
lemma sumClock(lam t:ℝ)(v:V32):Jsum*ᵥ clock lam t v=
 (cos (lam*t)^2-sin (lam*t)^2) • (Jsum*ᵥ v)+
 (2*cos (lam*t)*sin (lam*t)) • ((Jprod*ᵥ v)-v):=by
 unfold clock
 simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,sumSq,sumProd,
  Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.neg_mulVec,smul_add,smul_sub,smul_smul]
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
 push_cast
 module
lemma clock_even(lam t:ℝ)(v:V32)(h:chirality*ᵥ v=v):chirality*ᵥ clock lam t v=clock lam t v:=by
 have a:evenOp JA:=evenSmul _ A_even
 have b:evenOp JS:=evenSmul _ S_even
 have c:evenOp Jsum:=evenAdd a b
 have d:evenOp Jprod:=evenMul a b
 unfold clock
 simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec]
 rw [show chirality*Jsum=Jsum*chirality from c,show chirality*Jprod=Jprod*chirality from d,
  ←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,h]
/-- General real-vector trigonometric product derivative exact. -/
theorem clock_scalarJet{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (lam t:ℝ)(v a b:E):
 HasDerivAt (fun x:ℝ=>cos (lam*x)^2 • v+(cos (lam*x)*sin (lam*x)) • a+sin (lam*x)^2 • b)
 (lam • ((cos (lam*t)^2-sin (lam*t)^2) • a+(2*cos (lam*t)*sin (lam*t)) • (b-v))) t:=by
 have L:HasDerivAt (fun x:ℝ=>lam*x) lam t:=by simpa using (hasDerivAt_id' t).const_mul lam
 have C:HasDerivAt (fun x:ℝ=>cos (lam*x)) (-sin (lam*t)*lam) t:=L.cos
 have S:HasDerivAt (fun x:ℝ=>sin (lam*x)) (cos (lam*t)*lam) t:=L.sin
 apply ((((C.pow 2).smul_const v).add ((C.mul S).smul_const a)).add ((S.pow 2).smul_const b)).congr_deriv
 module
theorem clock_along_jet(lam t:ℝ)(B:M32)(v:V32)(q:S32):
 HasDerivAt (fun x=>(B*ᵥ clock lam x v) q) (((B*(-U lam))*ᵥ clock lam t v) q) t:=by
 have F:(fun x=>(B*ᵥ clock lam x v) q)=(fun x:ℝ=>cos (lam*x)^2 • (B*ᵥ v) q+
    (cos (lam*x)*sin (lam*x)) • (B*ᵥ (Jsum*ᵥ v)) q+
    sin (lam*x)^2 • (B*ᵥ (Jprod*ᵥ v)) q):=by
  funext x
  unfold clock
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Pi.add_apply,Pi.smul_apply]
 rw [F]
 apply (clock_scalarJet lam t ((B*ᵥ v) q) ((B*ᵥ (Jsum*ᵥ v)) q) ((B*ᵥ (Jprod*ᵥ v)) q)).congr_deriv
 rw [←sumU,←Matrix.mulVec_mulVec,Matrix.smul_mulVec,Matrix.mulVec_smul,sumClock,
  Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_sub,Pi.smul_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Pi.sub_apply]
#print axioms clock_even
#print axioms clock_along_jet
end AdS5CFT4.SUSY.IIBSpin.PlaneWave
