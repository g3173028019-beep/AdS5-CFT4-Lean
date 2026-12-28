import AdS5CFT4.SUSY.SL21FiniteTrace
import AdS5CFT4.SUSY.SL2FiniteHermitianVertex
/-! Physical one-letter normalization is (1,1,1,2) for the
four retained scalar/fermion divided jets. Scaling the actual
Bargmann variables by positive square roots transports this
weighted inner product to the measured unit-variance Gram.
On the one-fermion subspace exterior degree one has exactly
the same measured CAR pairing as a single ordinary variable. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL21Finite
open AdS5CFT4.SUSY.SL2Finite (Poly Coord V mono vertex_entries)
set_option backward.isDefEq.respectTransparency false
def scaleFactor(a:Fin 4):ℂ:=if a=3 then ((Real.sqrt 2:ℝ):ℂ) else 1
lemma sf_ne(a:Fin 4):scaleFactor a≠0:=by
 unfold scaleFactor
 split_ifs <;>norm_num
lemma sf_sq(a:Fin 4):scaleFactor a*scaleFactor a=if a=3 then 2 else 1:=by
 have E:((Real.sqrt 2:ℝ):ℂ)*((Real.sqrt 2:ℝ):ℂ)=2:=by
  exact_mod_cast (Real.mul_self_sqrt (by norm_num:0≤(2:ℝ)))
 unfold scaleFactor;split_ifs <;>simp [E]
def rescale(N:ℕ):Poly 4 N→+*Poly 4 N:=
 eval₂Hom C (fun i=>C (scaleFactor i.1)*X i)
lemma rescaleC{N:ℕ}(c:ℂ):rescale N (C c)=C c:=by simp [rescale]
lemma rescaleX{N:ℕ}(i:Coord 4 N):rescale N (X i)=C (scaleFactor i.1)*X i:=by simp [rescale]
lemma derivative_scale{N:ℕ}(i:Coord 4 N)(P:Poly 4 N):
 pderiv i (rescale N P)=C (scaleFactor i.1)*rescale N (pderiv i P):=by
 induction P using MvPolynomial.induction_on with
 | C a => simp [rescaleC]
 | add f g hf hg => simp only [map_add,hf,hg,mul_add]
 | mul_X f j hf =>
   simp only [map_mul,rescaleX,pderiv_mul,hf,map_add,pderiv_C,zero_mul,zero_add,pderiv_X]
   by_cases H:i=j
   · subst j;simp [rescaleC] <;>ring
   · have H':j≠i:=Ne.symm H
     simp [H,H',rescaleC] <;>ring
lemma scale_mono{N:ℕ}(a b c d:Coord 4 N)(P:Poly 4 N):
 rescale N (mono a b c d P)=
 (scaleFactor a.1*scaleFactor b.1/(scaleFactor c.1*scaleFactor d.1)) •
   mono a b c d (rescale N P):=by
 unfold mono
 simp only [map_mul,rescaleX,MvPolynomial.smul_eq_C_mul]
 have E:pderiv d (pderiv c (rescale N P))=
   C (scaleFactor c.1)*C (scaleFactor d.1)*rescale N (pderiv d (pderiv c P)):=by
  rw [derivative_scale,pderiv_C_mul,derivative_scale]
  ring
 rw [E,div_eq_mul_inv]
 simp only [map_mul]
 -- keep inverse in the scalar ring; cancel via C.
 have HC:C (scaleFactor c.1) * C (scaleFactor d.1) *
      C ((scaleFactor c.1*scaleFactor d.1)⁻¹)= (1:Poly 4 N):=by
   rw [←map_mul,←map_mul,mul_inv_cancel₀ (mul_ne_zero (sf_ne _) (sf_ne _)),map_one]
 linear_combination -(C (scaleFactor a.1)*C (scaleFactor b.1)*X a*X b*rescale N (pderiv d (pderiv c P))) * HC
def normalizedSpin(a b c d:Fin 4):ℂ:=
 h a b c d * scaleFactor a * scaleFactor b /(scaleFactor c*scaleFactor d)
lemma weighted_spin(a b c d:Fin 4):
 h a b c d*scaleFactor a*scaleFactor a*scaleFactor b*scaleFactor b=
 h c d a b*scaleFactor c*scaleFactor c*scaleFactor d*scaleFactor d:=by
 have E(x y:Fin 4)(t:ℂ):t*scaleFactor x*scaleFactor x*scaleFactor y*scaleFactor y=
   t*(if x=3 then 2 else 1)*(if y=3 then 2 else 1):=by
  rw [show t*scaleFactor x*scaleFactor x*scaleFactor y*scaleFactor y =
    t*(scaleFactor x*scaleFactor x)*(scaleFactor y*scaleFactor y) by ring,sf_sq,sf_sq]
 rw [E,E]
 fin_cases a <;>fin_cases b <;>fin_cases c <;>fin_cases d <;>
  norm_num [h,pairId,actual_physical_density,PM,map_ofNat]
lemma normalized_spin_sym(a b c d:Fin 4):normalizedSpin a b c d=normalizedSpin c d a b:=by
 unfold normalizedSpin
 apply (div_eq_div_iff (mul_ne_zero (sf_ne _) (sf_ne _)) (mul_ne_zero (sf_ne _) (sf_ne _))).2
 have H:=weighted_spin a b c d
 linear_combination H
lemma normalized_spin_real(a b c d:Fin 4):
 starRingEnd ℂ (normalizedSpin a b c d)=normalizedSpin a b c d:=by
 have R(x:Fin 4):starRingEnd ℂ (scaleFactor x)=scaleFactor x:=by
  unfold scaleFactor;split_ifs<;>simp
 have S:starRingEnd ℂ (h a b c d)=h a b c d:=by
  fin_cases a <;>fin_cases b <;>fin_cases c <;>fin_cases d <;>
   norm_num [h,pairId,actual_physical_density,PM,map_ofNat]
 simp only [normalizedSpin,map_div₀,map_mul,R,S]
#print axioms derivative_scale
#print axioms scale_mono
#print axioms weighted_spin
#print axioms normalized_spin_sym
#print axioms normalized_spin_real
end AdS5CFT4.SUSY.SL21Finite
