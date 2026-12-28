import AdS5CFT4.Perturbative.TwistorFiveCofactor
/-! # Projective invariance of the genuine five-bracket.
Each independent twistor rescaling acts on both even and odd
components. Derive the determinant and actual degree-four exterior
weights, and show they cancel on the physical regular patch. Common
SL(4) acts trivially on the signed cofactors. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Twistor
open Matrix Finset
open scoped Matrix
def scaleZ (s:Fin 5→ℂ) (z:Five):Five:=fun i r=>s i*z i r
def scaleAll (s:Fin 5→ℂ):ℂ:=∏i:Fin 5,s i
theorem scaleAll_nz {s:Fin 5→ℂ} (S:∀i,s i≠0):scaleAll s≠0:=prod_ne_zero_iff.mpr fun i _=>S i
theorem cofactor_scale (s:Fin 5→ℂ) (z:Five) (S:∀i,s i≠0) (i:Fin 5):
    cofactor (scaleZ s z) i=(scaleAll s/s i)*cofactor z i:=by
  have E:(∏j:Fin 4,s (i.succAbove j))=scaleAll s/s i:=by
    apply (eq_div_iff (S i)).mpr
    unfold scaleAll
    rw [Fin.prod_univ_succAbove _ i,mul_comm]
  unfold cofactor
  change (-1:ℂ)^i.val*(Matrix.of (fun r j=>s (i.succAbove j)*fiveMinor z i r j)).det=_
  rw [det_mul_row,E]
  ring
theorem fiveDenom_scale (s:Fin 5→ℂ) (z:Five) (S:∀i,s i≠0):
    fiveDenom (scaleZ s z)=scaleAll s^4*fiveDenom z:=by
  unfold fiveDenom
  simp only [cofactor_scale s z S,prod_mul_distrib,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  change (scaleAll s^5/scaleAll s)*∏i:Fin 5,cofactor z i=_
  rw [show scaleAll s^5/scaleAll s=scaleAll s^4 by field_simp [scaleAll_nz S]]
def actZ (A:Matrix (Fin 4) (Fin 4) ℂ) (z:Five):Five:=fun i=>A*ᵥz i
theorem act_cofactor (A:Matrix (Fin 4) (Fin 4) ℂ) (z:Five) (i:Fin 5):
    cofactor (actZ A z) i=A.det*cofactor z i:=by
  have E:fiveMinor (actZ A z) i=A*fiveMinor z i:=by
    ext r j
    rfl
  unfold cofactor
  rw [E,det_mul]
  ring
section Odd
variable {V:Type*}[AddCommGroup V][Module ℂ V]
def scaleChi (s:Fin 5→ℂ) (χ:Fin 5→Fin 4→V):Fin 5→Fin 4→V:=fun i a=>s i•χ i a
set_option backward.isDefEq.respectTransparency false in
theorem fiveQ_scale (s:Fin 5→ℂ) (z:Five) (χ:Fin 5→Fin 4→V) (S:∀i,s i≠0) (a:Fin 4):
    fiveQ (scaleZ s z) (scaleChi s χ) a=scaleAll s•fiveQ z χ a:=by
  unfold fiveQ
  rw [smul_sum]
  apply sum_congr rfl
  intro i _
  rw [cofactor_scale s z S i]
  simp only [scaleChi,smul_smul]
  rw [show (scaleAll s/s i*cofactor z i)*s i=scaleAll s*cofactor z i by field_simp [S i]]
theorem fiveDelta_scale (s:Fin 5→ℂ) (z:Five) (χ:Fin 5→Fin 4→V) (S:∀i,s i≠0):
    fiveDelta (scaleZ s z) (scaleChi s χ)=scaleAll s^4•fiveDelta z χ:=by
  unfold fiveDelta
  have E:fiveQ (scaleZ s z) (scaleChi s χ)=(fun a=>scaleAll s•fiveQ z χ a):=funext (fiveQ_scale s z χ S)
  rw [E]
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    (ExteriorAlgebra.ιMulti ℂ 4 (M:=V)).map_smul_univ (fun _=>scaleAll s) (fiveQ z χ)
theorem actual_projective_five (s:Fin 5→ℂ) (z:Five) (χ:Fin 5→Fin 4→V) (S:∀i,s i≠0):
    fiveBracket (scaleZ s z) (scaleChi s χ)=fiveBracket z χ:=by
  unfold fiveBracket
  rw [fiveDenom_scale s z S,fiveDelta_scale s z χ S,smul_smul]
  by_cases H:fiveDenom z=0
  · simp [H]
  · rw [show (scaleAll s^4*fiveDenom z)⁻¹*scaleAll s^4=(fiveDenom z)⁻¹ by
      field_simp [scaleAll_nz S,H]]
theorem actual_SL4_five (A:Matrix (Fin 4) (Fin 4) ℂ) (z:Five) (χ:Fin 5→Fin 4→V) (H:A.det=1):
    fiveBracket (actZ A z) χ=fiveBracket z χ:=by
  have E:∀i,cofactor (actZ A z) i=cofactor z i:=by intro i;rw [act_cofactor,H,one_mul]
  unfold fiveBracket fiveDenom fiveDelta fiveQ
  simp only [E]
end Odd
end AdS5CFT4.Perturbative.Twistor
#print axioms AdS5CFT4.Perturbative.Twistor.actual_projective_five
#print axioms AdS5CFT4.Perturbative.Twistor.actual_SL4_five
