import AdS5CFT4.Protected.TwoFormActionDiagonal
/-! Actual radial first-order variational primitive, with the real
parameter derivative retained. Hermitian wedge measures the boundary
pair exactly. The kinetic density is the symmetrized real M term,
whose boundary variation and required chiral finite boundary term
are derived below, rather than assigned by matching a CFT result. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.Action
open Complex BoundaryPolarization
open scoped ComplexConjugate
def line(B D:Coeff):Profile:=fun t I=>B I+(t:ℂ)*D I
def perturb(B D:Profile)(t:ℝ):Profile:=fun z I=>line (B z) (D z) t I
lemma lineD(B D:Coeff)(I:Slot)(t:ℝ):HasDerivAt (fun s=>line B D s I) (D I) t:=by
 have H:HasDerivAt (fun s:ℝ=>(s:ℂ)) (1:ℂ) t:=by
   simpa using (hasDerivAt_id t).ofReal_comp
 simpa [line] using (H.mul_const (D I)).const_add (B I)
lemma lineRegular(B D:Coeff)(t:ℝ):regular (line B D) t:=fun I=>(lineD B D I t).differentiableAt
lemma lineDot(B D:Coeff)(t:ℝ):dot (line B D) t=D:=by funext I;exact (lineD B D I t).deriv
lemma line_zero(B D:Coeff):line B D 0=B:=by funext I;simp [line]
lemma perturbDot(B D:Profile)(z t:ℝ)(hB:regular B z)(hD:regular D z):
 dot (perturb B D t) z=line (dot B z) (dot D z) t:=by
 funext I
 have H:=(hB I).hasDerivAt.add ((hD I).hasDerivAt.const_mul (t:ℂ))
 unfold dot perturb line
 exact H.deriv
lemma line_wedge_deriv(B DB C DC:Coeff):
 HasDerivAt (fun t=>hermitianWedge (line B DB t) (line C DC t))
 (hermitianWedge DB C+hermitianWedge B DC) 0:=by
 have H:=wedge_product_deriv (line B DB) (line C DC) 0 (lineRegular _ _ _) (lineRegular _ _ _)
 rwa [lineDot,lineDot,line_zero,line_zero] at H
lemma hermitian_flip(B C:Coeff):conj (hermitianWedge B C)=hermitianWedge C B:=by
 unfold hermitianWedge wedgePair
 rw [map_sum,←Equiv.sum_comp other (fun I:BSlot=>(wedgeSign I:ℂ)*conj (C I.1)*B (other I).1)]
 apply Finset.sum_congr rfl;intro I _
 rw [other_sign,twice_other]
 simp;ring
def radialKinetic(B:Profile)(z:ℝ):ℂ:=-Complex.I/2*(hermitianWedge (B z) (dot B z)-hermitianWedge (dot B z) (B z))
/-- Independent geometric origin of the symmetrized first-order
radial density from the physical M-pair. -/
theorem exact_radial_kinetic{L:ℝ}(hL:0<L)(B:Profile)(x:Chart)(hx:0<x 4)(hB:regular B (x 4)):
 symPair (aScale L x) (radial B x) (massOp L (radial B) x)=radialKinetic B (x 4):=by
 unfold symPair radialKinetic
 rw [←pair_conjugate (aScale L x) 2 (radial B x) (massOp L (radial B) x),actual_radial_pair hL B B x hx hB]
 rw [map_mul,map_neg,Complex.conj_I,hermitian_flip]
 ring
def theta(B D:Coeff):ℂ:= -Complex.I/2*(hermitianWedge B D-hermitianWedge D B)
def bulkVariation(B D:Profile)(z:ℝ):ℂ:= -Complex.I*hermitianWedge (D z) (dot B z)+Complex.I*hermitianWedge (dot B z) (D z)
lemma theta_deriv(B D:Profile)(z:ℝ)(hB:regular B z)(hD:regular D z):
 HasDerivAt (fun s=>theta (B s) (D s))
 (-Complex.I/2*(hermitianWedge (dot B z) (D z)+hermitianWedge (B z) (dot D z)-
   (hermitianWedge (dot D z) (B z)+hermitianWedge (D z) (dot B z)))) z:=by
 unfold theta
 exact ((wedge_product_deriv B D z hB hD).sub (wedge_product_deriv D B z hD hB)).const_mul _
theorem actual_kinetic_variation(B D:Profile)(z:ℝ)(hB:regular B z)(hD:regular D z):
 deriv (fun t=>radialKinetic (perturb B D t) z) 0=
 bulkVariation B D z+deriv (fun s=>theta (B s) (D s)) z:=by
 unfold radialKinetic
 simp_rw [perturbDot B D z _ hB hD]
 have A:=((line_wedge_deriv (B z) (D z) (dot B z) (dot D z)).sub
     (line_wedge_deriv (dot B z) (dot D z) (B z) (D z))).const_mul (-Complex.I/2)
 change deriv (fun t=>(-Complex.I/2)*(hermitianWedge (line (B z) (D z) t) (line (dot B z) (dot D z) t)-
  hermitianWedge (line (dot B z) (dot D z) t) (line (B z) (D z) t))) 0=_
 change HasDerivAt (fun t=>(-Complex.I/2)*(hermitianWedge (line (B z) (D z) t) (line (dot B z) (dot D z) t)-
  hermitianWedge (line (dot B z) (dot D z) t) (line (B z) (D z) t))) _ 0 at A
 rw [A.deriv,(theta_deriv B D z hB hD).deriv]
 unfold bulkVariation;ring
/-- A real canonical boundary term choosing the plus-chirality
source. The negative branch instead uses the opposite sign. -/
def chiralCounter(B:Coeff):ℂ:=Complex.I/2*(hermitianWedge (chirPlus B) (chirMinus B)-hermitianWedge (chirMinus B) (chirPlus B))
lemma plus_line(B D:Coeff)(t:ℝ):chirPlus (line B D t)=line (chirPlus B) (chirPlus D) t:=by
 funext I;unfold chirPlus line boundaryStar;ring
lemma minus_line(B D:Coeff)(t:ℝ):chirMinus (line B D t)=line (chirMinus B) (chirMinus D) t:=by
 funext I;unfold chirMinus line boundaryStar;ring
lemma chiralCounter_deriv(B D:Coeff):
 HasDerivAt (fun t=>chiralCounter (line B D t))
 (Complex.I/2*(hermitianWedge (chirPlus D) (chirMinus B)+hermitianWedge (chirPlus B) (chirMinus D)-
 (hermitianWedge (chirMinus D) (chirPlus B)+hermitianWedge (chirMinus B) (chirPlus D)))) 0:=by
 unfold chiralCounter
 simp_rw [plus_line,minus_line]
 exact ((line_wedge_deriv (chirPlus B) (chirPlus D) (chirMinus B) (chirMinus D)).sub
    (line_wedge_deriv (chirMinus B) (chirMinus D) (chirPlus B) (chirPlus D))).const_mul _
/-- Actual boundary variation with the plus source held fixed. The
remaining response coefficient is the opposite chirality, and no
same-chirality term is retained. -/
theorem plus_source_variation(B D:Coeff):theta B D+deriv (fun t=>chiralCounter (line B D t)) 0=
 Complex.I*(hermitianWedge (chirPlus D) (chirMinus B)-hermitianWedge (chirMinus B) (chirPlus D)):=by
 rw [(chiralCounter_deriv B D).deriv]
 unfold theta
 rw [boundary_variation_cross B D,boundary_variation_cross D B]
 ring
theorem plus_fixed_stationary(B D:Coeff)(H:∀I:BSlot,chirPlus D I.1=0):
 theta B D+deriv (fun t=>chiralCounter (line B D t)) 0=0:=by
 rw [plus_source_variation]
 unfold hermitianWedge wedgePair
 have Z(I:BSlot):chirPlus D (other I).1=0:=H (other I)
 simp [H,Z]
end AdS5CFT4.Protected.KK.ThreeForm.Action
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Action.actual_kinetic_variation
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Action.plus_source_variation
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Action.plus_fixed_stationary
