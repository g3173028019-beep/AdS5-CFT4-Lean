import AdS5CFT4.SUSY.SL2FiniteHermitianVertex
/-! Reusable finite-color polynomial-coordinate normalization
for any finite letter cutoff and nonzero relative single-letter
scale. Abstracted from the earlier selected mixed SL(2|1)
weighted Gram: no duplicated physical density or trace labels.
The actual normal-ordered color vertex is intertwined by the
coordinate scaling (output divided by input), with an explicit
inverse, so weighted Gram is genuinely positive. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.FiniteColorWeighted
open SL2Finite (Poly Coord V mono vertex_entries V_Hermitian sum2_read bra_smul ket_smul)
open AdS5CFT4.Protected.Gaussian (inner self_pos)
open AdS5CFT4.Perturbative.BargmannTransport
set_option backward.isDefEq.respectTransparency false
variable {K N:ℕ}
def rescale (s:Fin K→ℂ):Poly K N→+*Poly K N:=eval₂Hom C (fun i=>C (s i.1)*X i)
lemma rescaleC(s:Fin K→ℂ)(c:ℂ):rescale (N:=N) s (C c)=C c:=by simp [rescale]
lemma rescaleX(s:Fin K→ℂ)(i:Coord K N):rescale s (X i)=C (s i.1)*X i:=by simp [rescale]
lemma rescale_smul(s:Fin K→ℂ)(a:ℂ)(F:Poly K N):
 rescale s (a • F)=a • rescale s F:=by simp only [MvPolynomial.smul_eq_C_mul,map_mul,rescaleC]
lemma derivative_scale(s:Fin K→ℂ)(i:Coord K N)(P:Poly K N):
 pderiv i (rescale s P)=C (s i.1)*rescale s (pderiv i P):=by
 induction P using MvPolynomial.induction_on with
 | C a => simp [rescaleC]
 | add f g hf hg => simp only [map_add,hf,hg,mul_add]
 | mul_X f j hf =>
   simp only [map_mul,rescaleX,pderiv_mul,hf,map_add,pderiv_C,zero_mul,zero_add,pderiv_X]
   by_cases H:i=j
   · subst j;simp [rescaleC]<;>ring
   · have H':j≠i:=Ne.symm H
     simp [H,H',rescaleC]<;>ring
lemma scale_mono(s:Fin K→ℂ)(hs:∀a,s a≠0)(a b c d:Coord K N)(F:Poly K N):
 rescale s (mono a b c d F)=
 (s a.1*s b.1/(s c.1*s d.1)) • mono a b c d (rescale s F):=by
 unfold mono
 simp only [map_mul,rescaleX,MvPolynomial.smul_eq_C_mul]
 have E:pderiv d (pderiv c (rescale s F))=
   C (s c.1)*C (s d.1)*rescale s (pderiv d (pderiv c F)):=by
   rw [derivative_scale,pderiv_C_mul,derivative_scale];ring
 rw [E,div_eq_mul_inv]
 simp only [map_mul]
 have HC:C (s c.1)*C (s d.1)*C ((s c.1*s d.1)⁻¹)=(1:Poly K N):=by
   rw [←map_mul,←map_mul,mul_inv_cancel₀ (mul_ne_zero (hs _) (hs _)),map_one]
 linear_combination -(C (s a.1)*C (s b.1)*X a*X b*rescale s (pderiv d (pderiv c F)))*HC
theorem rescaleV(s:Fin K→ℂ)(hs:∀a,s a≠0)(a b c d:Fin K)(F:Poly K N):
 rescale s (V a b c d F)=(s a*s b/(s c*s d)) • V a b c d (rescale s F):=by
 rw [vertex_entries,vertex_entries]
 simp only [map_sum,rescale_smul,scale_mono s hs,Finset.smul_sum,smul_smul,mul_comm]
theorem rescale_leftInverse(s:Fin K→ℂ)(hs:∀a,s a≠0)(F:Poly K N):
 rescale (fun i=>(s i)⁻¹) (rescale s F)=F:=by
 induction F using MvPolynomial.induction_on with
 | C a => simp [rescaleC]
 | add f g hf hg => simp [hf,hg]
 | mul_X f i hf =>
   rw [map_mul,map_mul,hf,rescaleX,map_mul,rescaleC,rescaleX]
   have E:C (s i.1)*C ((s i.1)⁻¹)=(1:Poly K N):=by
      rw [←map_mul,mul_inv_cancel₀ (hs _),map_one]
   linear_combination (f*X i)*E
def gGram(s:Fin K→ℂ)(P Q:Poly K N):ℂ:=inner (rescale s P) (rescale s Q)
theorem gram_pos(s:Fin K→ℂ)(hs:∀a,s a≠0)(F:Poly K N)(h:F≠0):
 0<(gGram s F F).re:=by
 apply self_pos
 intro E
 apply h;rw [←rescale_leftInverse s hs F,E,map_zero]
#print axioms rescaleV
#print axioms gram_pos
end AdS5CFT4.SUSY.FiniteColorWeighted
