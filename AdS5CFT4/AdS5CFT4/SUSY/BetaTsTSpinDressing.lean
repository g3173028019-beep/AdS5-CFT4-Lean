import AdS5CFT4.SUSY.DyonChiral
import AdS5CFT4.Localization.BetaTsT
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual normalized right IIB MW TsT spin lift of the local
real-β solution (1805.00948v2 Eq.4.38). In regular angle frames
take orthonormal Γφ1,Γφ2,Γφ3 to be distinct GS0,GS1,GS2.
The original right-spinor transport 1/Δ(1+lamΣρ_iρ_j Γφ_iφ_j)
is the stated T-duality spinor rule, not a derivation of the
transformed full IIB KSE. Prove its exact invertibility and
Majorana/chirality preservation from genuine 32×32 Clifford
matrices and the independently measured TsT denominator.
Localization's bivector convention has g=−lam. -/
noncomputable section
open Matrix Real
namespace AdS5CFT4.SUSY.IIBSpin.BetaDressing
def G(i:Fin 3):M32:=GS i.castSucc.castSucc
def W(i j:Fin 3):M32:=G i*G j
lemma Gsq(i:Fin 3):G i*G i=1:=by
 have H:=g10_sq (.inr i.castSucc.castSucc)
 simpa [G,g10,sig10] using H
lemma Ganti(i j:Fin 3)(h:i≠j):G i*G j= -(G j*G i):=by
 have h' : (Sum.inr i.castSucc.castSucc:I10)≠Sum.inr j.castSucc.castSucc:=by
  intro E
  exact h (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp (Sum.inr.inj E)))
 simpa only [G,g10,Sum.elim_inr] using g10_anti h'
lemma Wsq(i j:Fin 3)(h:i≠j):W i j*W i j= -1:=by
 unfold W
 rw [show G i*G j*(G i*G j)=G i*(G j*G i)*G j by noncomm_ring,Ganti j i h.symm,
   mul_neg,neg_mul,show G i*(G i*G j)*G j=(G i*G i)*(G j*G j) by noncomm_ring,Gsq,Gsq,mul_one]
lemma Wnext(i j k:Fin 3):W i j*W j k=G i*G k:=by
 unfold W
 rw [show G i*G j*(G j*G k)=G i*(G j*G j)*G k by noncomm_ring,Gsq,mul_one]
lemma Wanti(i j k:Fin 3)(h1:i≠j)(h2:j≠k)(h3:k≠i):
 W j k*W i j= -(W i j*W j k):=by
 rw [Wnext]
 unfold W
 calc
  _=G j*(G k*G i)*G j:=by noncomm_ring
  _= -(G j*G i*G k*G j):=by rw [Ganti k i h3];noncomm_ring
  _=G i*G j*G k*G j:=by rw [Ganti j i h1.symm];noncomm_ring
  _=G i*G j*(G k*G j):=by noncomm_ring
  _= -(G i*(G j*G j)*G k):=by rw [Ganti k j h2.symm];noncomm_ring
  _=_:=by rw [Gsq,mul_one]
def biv(a b c:ℝ):M32:=(a:ℂ) • W 0 1+(b:ℂ) • W 1 2+(c:ℂ) • W 2 0
theorem biv_sq(a b c:ℝ):biv a b c*biv a b c= -((a^2+b^2+c^2:ℝ):ℂ) • (1:M32):=by
 have E:=Wanti 0 1 2 (by decide) (by decide) (by decide)
 have F:=Wanti 1 2 0 (by decide) (by decide) (by decide)
 have H:=Wanti 2 0 1 (by decide) (by decide) (by decide)
 unfold biv
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,
   Wsq 0 1 (by decide),Wsq 1 2 (by decide),Wsq 2 0 (by decide),E,F,H,smul_neg]
 push_cast
 module
def sumB(lam r s t:ℝ):M32:=biv (lam*r*s) (lam*s*t) (lam*t*r)
def Δ(lam r s t:ℝ):ℝ:=sqrt (AdS5CFT4.Localization.BetaTsT.den (r^2) (s^2) (t^2) (-lam))
lemma delta_pos(lam r s t:ℝ):0<Δ lam r s t:=sqrt_pos_of_pos
 (AdS5CFT4.Localization.BetaTsT.den_pos (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) _)
theorem source_delta(lam r s t:ℝ):Δ lam r s t^2=1+(lam*r*s)^2+(lam*s*t)^2+(lam*t*r)^2:=by
 rw [Δ,Real.sq_sqrt (AdS5CFT4.Localization.BetaTsT.den_pos (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) _).le]
 unfold AdS5CFT4.Localization.BetaTsT.den
 ring
def spinMap(lam r s t:ℝ):M32:=(((Δ lam r s t)⁻¹:ℝ):ℂ) • (1+sumB lam r s t)
def spinInverse(lam r s t:ℝ):M32:=(((Δ lam r s t)⁻¹:ℝ):ℂ) • (1-sumB lam r s t)
theorem inverse_spinMap(lam r s t:ℝ):spinInverse lam r s t*spinMap lam r s t=1:=by
 have hu:((Δ lam r s t:ℝ):ℂ)≠0:=by exact_mod_cast (delta_pos lam r s t).ne'
 have h:=source_delta lam r s t
 have G:((Δ lam r s t:ℂ)^2)=1+((lam*r*s)^2+(lam*s*t)^2+(lam*t*r)^2:ℝ):=by
  exact_mod_cast (by linarith only [h]:Δ lam r s t^2=1+((lam*r*s)^2+(lam*s*t)^2+(lam*t*r)^2))
 have E:(1:M32)+(((lam*r*s)^2+(lam*s*t)^2+(lam*t*r)^2:ℝ):ℂ) • (1:M32)=
    ((Δ lam r s t:ℂ)^2) • (1:M32):=by rw [G,add_smul,one_smul]
 rw [spinInverse,spinMap,smul_mul_assoc,mul_smul_comm,smul_smul,
    show (1-sumB lam r s t)*(1+sumB lam r s t)=1-(sumB lam r s t)*(sumB lam r s t) by noncomm_ring,
    sumB,biv_sq,neg_smul,sub_neg_eq_add,E,smul_smul]
 have F:((↑((Δ lam r s t)⁻¹):ℂ)*↑((Δ lam r s t)⁻¹))*((Δ lam r s t:ℂ)^2)=1:=by
  push_cast
  field_simp [hu]
 rw [F,one_smul]
lemma Wreal(i j:Fin 3):realOperator (W i j):=realOp_mul (realOp_GS _) (realOp_GS _)
lemma Weven(i j:Fin 3):Dyon.evenOp (W i j):=by
 unfold Dyon.evenOp W
 change chirality*(g10 (.inr i.castSucc.castSucc)*g10 (.inr j.castSucc.castSucc))=_
 rw [←mul_assoc,chirality_anti10,neg_mul,mul_assoc,chirality_anti10,mul_neg,neg_neg,←mul_assoc]
 rfl
theorem map_real(lam r s t:ℝ):realOperator (spinMap lam r s t):=by
 apply realOp_real_smul
 apply realOp_add
 · intro v;simp
 · exact realOp_add (realOp_add (realOp_real_smul _ _ (Wreal 0 1)) (realOp_real_smul _ _ (Wreal 1 2))) (realOp_real_smul _ _ (Wreal 2 0))
theorem map_even(lam r s t:ℝ):Dyon.evenOp (spinMap lam r s t):=by
 apply Dyon.evenSmul
 apply Dyon.evenAdd
 · unfold Dyon.evenOp;simp
 · exact Dyon.evenAdd (Dyon.evenAdd (Dyon.evenSmul _ (Weven 0 1)) (Dyon.evenSmul _ (Weven 1 2))) (Dyon.evenSmul _ (Weven 2 0))
theorem map_injective(lam r s t:ℝ):Function.Injective (fun v:V32=>spinMap lam r s t *ᵥ v):=by
 intro u v E
 have H:=congrArg (fun x:V32=>spinInverse lam r s t *ᵥ x) E
 rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,inverse_spinMap,Matrix.one_mulVec,Matrix.one_mulVec] at H
#print axioms biv_sq
#print axioms source_delta
#print axioms inverse_spinMap
#print axioms map_real
#print axioms map_even
#print axioms map_injective
end AdS5CFT4.SUSY.IIBSpin.BetaDressing
