import AdS5CFT4.Protected.IIBInternalHodge
import AdS5CFT4.Protected.IIBInternalDifferential
/-! The coefficient-level Hodge reflection is linked to actual
alternating-form evaluation on the rank-one reflected frame.
All higher powers of the rank-one update vanish by antisymmetry,
not by a numerical reflection test. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTwo
open Finset Complex
open scoped BigOperators
def rCol(w:Chart6)(i:Axis):Chart6:=basis6 i-(2*w i/q6 w) • w
lemma replace_read(I:Slot)(a b:Axis):
 replaceCoeff I a b=
 (if b=ix I 0 then holOmega a (ix I 1) (ix I 2) else 0)+
 (if b=ix I 1 then holOmega (ix I 0) a (ix I 2) else 0)+
 (if b=ix I 2 then holOmega (ix I 0) (ix I 1) a else 0):=by
 unfold replaceCoeff gReplace
 simp only [map_add,apply_ite,map_gOmega,map_zero]
 split_ifs <;>simp_all
lemma omega_line_first(w:Chart6)(j k:Axis):
 omegaCam ![w,basis6 j,basis6 k]=∑a:Axis,(w a:ℂ)*holOmega a j k:=by
 rw [omegaCam_read]
 unfold Zx Ax Bx holOmega omega
 simp only [linC_basis]
 simp only [linC_read,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
 apply sum_congr rfl;intro a _;ring
lemma omega_line_second(w:Chart6)(i k:Axis):
 omegaCam ![basis6 i,w,basis6 k]=∑a:Axis,(w a:ℂ)*holOmega i a k:=by
 rw [omegaCam_read]
 unfold Zx Ax Bx holOmega omega
 simp only [linC_basis]
 simp only [linC_read,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
 apply sum_congr rfl;intro a _;ring
lemma omega_line_third(w:Chart6)(i j:Axis):
 omegaCam ![basis6 i,basis6 j,w]=∑a:Axis,(w a:ℂ)*holOmega i j a:=by
 rw [omegaCam_read]
 unfold Zx Ax Bx holOmega omega
 simp only [linC_basis]
 simp only [linC_read,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
 apply sum_congr rfl;intro a _;ring
lemma row_reflect(v:Pol)(w:Chart6)(i:Axis):
 linC v (rCol w i)=v i-(2*w i/q6 w:ℝ) • linC v w:=by
 unfold rCol;rw [map_sub,map_smul,linC_basis]
lemma actual_replace_sum(I:Slot)(w:Chart6):
 correctionSum I w=
 (w (ix I 0):ℂ)*omegaCam ![w,basis6 (ix I 1),basis6 (ix I 2)]+
 (w (ix I 1):ℂ)*omegaCam ![basis6 (ix I 0),w,basis6 (ix I 2)]+
 (w (ix I 2):ℂ)*omegaCam ![basis6 (ix I 0),basis6 (ix I 1),w]:=by
 unfold correctionSum
 simp_rw [replace_read,mul_add,Finset.sum_add_distrib]
 have E(a i:Axis)(c:ℂ):(∑b:Axis,(w a:ℂ)*(w b:ℂ)*(if b=i then c else 0))=
   (w a:ℂ)*(w i:ℂ)*c:=by rw [sum_eq_single i];simp;intro b _ ne;simp [ne];simp
 simp_rw [E,omega_line_first,omega_line_second,omega_line_third,mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro a _;ring
theorem actual_reflection(I:Slot)(w:Chart6):
 omegaCam ![rCol w (ix I 0),rCol w (ix I 1),rCol w (ix I 2)]=reflectionOmega I w:=by
 rw [reflectionOmega,actual_replace_sum]
 rw [omegaCam_read,omegaCam_read,omegaCam_read,omegaCam_read]
 unfold Zx Ax Bx omegaAt holOmega omega
 simp only [linC_basis,row_reflect]
 push_cast
 simp only [Complex.real_smul]
 push_cast
 ring
end AdS5CFT4.Protected.KK.InternalTwo
#print axioms AdS5CFT4.Protected.KK.InternalTwo.actual_reflection
