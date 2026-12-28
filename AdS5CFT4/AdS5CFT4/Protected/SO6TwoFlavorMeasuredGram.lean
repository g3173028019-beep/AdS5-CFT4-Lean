import AdS5CFT4.Protected.SO6TwoFlavorColorTable
/-! Actual measured finite-color two-flavor quartic Gram.
Every matrix entry is obtained from the original Gaussian
packet inner product and the four true pair-preserving sewings.
No dilatation self-adjointness or planar counting is used. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Finset MvPolynomial
open AdS5CFT4.Perturbative.QuarticAdjoint
open scoped Classical ComplexConjugate
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

theorem pairAA(B:TraceBasis N ι)(HB:HermitianColor B)(hN:0<N){s t:Fin 6}(H:s≠t):
 Gaussian.inner (pktA B s t) (pktA B s t)=colDim N*(colDim N^2-2*colDim N+9)/(N:ℂ)^2:=by
 unfold pktA
 rw [actual_two_flavor_packet H]
 simp_rw [conjA B HB,symA,←mul_div_assoc,mul_add,←Finset.sum_div,Finset.sum_add_distrib,SS]
 norm_num [relative]
 rw [four_rev_value B hN,four_cross_value B hN,four_same_value B hN]
 unfold colDim
 field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring

theorem pairAB(B:TraceBasis N ι)(HB:HermitianColor B)(hN:0<N){s t:Fin 6}(H:s≠t):
 Gaussian.inner (pktA B s t) (pktB B s t)=4*colDim N*(2-colDim N)/(N:ℂ)^2:=by
 unfold pktA pktB
 rw [actual_two_flavor_packet H]
 simp_rw [conjA B HB,symB,←mul_div_assoc,mul_add,←Finset.sum_div,Finset.sum_add_distrib,SS]
 norm_num [relative]
 rw [four_cross_value B hN]
 ring

theorem pairBB(B:TraceBasis N ι)(HB:HermitianColor B)(hN:0<N){s t:Fin 6}(H:s≠t):
 Gaussian.inner (pktB B s t) (pktB B s t)=2*colDim N*(colDim N^2+5)/(N:ℂ)^2:=by
 unfold pktB
 rw [actual_two_flavor_packet H]
 simp_rw [conjB B HB,symB,←mul_div_assoc,mul_add,←Finset.sum_div,Finset.sum_add_distrib,SS]
 norm_num [relative]
 rw [four_rev_value B hN,four_same_value B hN]
 unfold colDim
 field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring

theorem pairAC(B:TraceBasis N ι)(HB:HermitianColor B)(hN:0<N){s t:Fin 6}(H:s≠t):
 Gaussian.inner (pktA B s t) (pktC B s t)=4*colDim N^2/(N:ℂ):=by
 unfold pktA pktC;rw [actual_two_flavor_packet H]
 simp_rw [conjA B HB,symC,SQ B hN]
 norm_num [relative,deltaKind]
 ring

theorem pairBC(B:TraceBasis N ι)(HB:HermitianColor B)(hN:0<N){s t:Fin 6}(H:s≠t):
 Gaussian.inner (pktB B s t) (pktC B s t)= -4*colDim N/(N:ℂ):=by
 unfold pktB pktC;rw [actual_two_flavor_packet H]
 simp_rw [conjB B HB,symC,SQ B hN]
 norm_num [relative,deltaKind]
 ring

theorem pairAE(B:TraceBasis N ι)(HB:HermitianColor B)(hN:0<N){s t:Fin 6}(H:s≠t):
 Gaussian.inner (pktA B s t) (pktE B s t)=2*colDim N*(colDim N-1)/(N:ℂ):=by
 unfold pktA pktE;rw [actual_two_flavor_packet H]
 simp_rw [conjA B HB,symE,←mul_div_assoc,mul_add,←Finset.sum_div,Finset.sum_add_distrib,SQ B hN]
 norm_num [relative,deltaKind]
 ring

theorem pairBE(B:TraceBasis N ι)(HB:HermitianColor B)(hN:0<N){s t:Fin 6}(H:s≠t):
 Gaussian.inner (pktB B s t) (pktE B s t)=4*colDim N^2/(N:ℂ):=by
 unfold pktB pktE;rw [actual_two_flavor_packet H]
 simp_rw [conjB B HB,symE,←mul_div_assoc,mul_add,←Finset.sum_div,Finset.sum_add_distrib,SQ B hN]
 norm_num [relative,deltaKind]
 ring

theorem pairCC(B:TraceBasis N ι)(hN:0<N){s t:Fin 6}(H:s≠t):
 Gaussian.inner (pktC B s t) (pktC B s t)=4*colDim N^2:=by
 unfold pktC;rw [actual_two_flavor_packet H]
 simp_rw [conjC,symC,QQ B hN]
 norm_num [deltaKind]

theorem pairCE(B:TraceBasis N ι)(hN:0<N){s t:Fin 6}(H:s≠t):
 Gaussian.inner (pktC B s t) (pktE B s t)=4*colDim N:=by
 unfold pktC pktE;rw [actual_two_flavor_packet H]
 simp_rw [conjC,symE,←mul_div_assoc,mul_add,←Finset.sum_div,Finset.sum_add_distrib,QQ B hN]
 norm_num [deltaKind]

theorem pairEE(B:TraceBasis N ι)(hN:0<N){s t:Fin 6}(H:s≠t):
 Gaussian.inner (pktE B s t) (pktE B s t)=2*colDim N*(colDim N+1):=by
 unfold pktE;rw [actual_two_flavor_packet H]
 simp_rw [conjE,symE,←mul_div_assoc,mul_add,←Finset.sum_div,Finset.sum_add_distrib,QQ B hN]
 norm_num [deltaKind]
 ring

#print axioms pairAA
#print axioms pairAB
#print axioms pairBB
#print axioms pairAC
#print axioms pairBC
#print axioms pairAE
#print axioms pairBE
#print axioms pairCC
#print axioms pairCE
#print axioms pairEE
end AdS5CFT4.Protected.RectangularGram
