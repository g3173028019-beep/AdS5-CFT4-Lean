import AdS5CFT4.Protected.IIBMixedKillingJets
import AdS5CFT4.Protected.IIBExternalAngularGradient
/-! Ambient Killing covector and its independent measured exterior
two-form. The unit sphere tangent pullback norm and exact global
quadratic kinetic coefficients do not use the coexact eigenvalue
as a definition of the mass. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.MixedOne
open InternalTwo Finset Complex Real MeasureTheory
open scoped BigOperators
def Kambient(x:Chart6)(i:Axis):ℂ:=if i=2 then x 1 else if i=1 then -((x 2:ℝ):ℂ) else 0
theorem K_tangent(x:Chart6):normalComponent x (Kambient x)=0:=by unfold normalComponent Kambient;norm_num [Fin.sum_univ_succ];ring
theorem K_point_norm(x:Chart6):(∑i:Axis,normSq (Kambient x i))=x 1^2+x 2^2:=by
 unfold Kambient
 norm_num [Fin.sum_univ_succ,normSq_ofReal];ring
lemma ambient_polar(s:RoundFive.S):
 normSq (RoundFive.harmonic polar s)=(sphereCart s 1)^2+(sphereCart s 2)^2:=by
 unfold RoundFive.harmonic RoundFive.scalar polar
 simp_rw [←real6_real]
 norm_num [normSq_apply,Complex.mul_re,Complex.mul_im] <;>simp [Fin.sum_univ_succ] <;>ring
def Kunit(s:RoundFive.S):ℝ:=∑i:Axis,normSq (Kambient (sphereCart s) i)
theorem K_unit_read(s:RoundFive.S):Kunit s=normSq (RoundFive.harmonic polar s):=by
 unfold Kunit;rw [K_point_norm,ambient_polar]
def Kmeasure:ℝ:=∫s:RoundFive.S,Kunit s ∂RoundFive.angular
theorem K_measured:Kmeasure=π^3/3:=by
 unfold Kmeasure;simp_rw [K_unit_read]
 have H:=scalar_measure 1
 norm_num at H
 linarith
/-- Physical ambient one-form pullback; the angular field used in
the curved chart is exactly this, not just a matching eigenvalue. -/
theorem actual_K_read(y:Chart)(i:Idx):
 (∑j:Axis,Kambient ![(AdS5CFT4.Moduli.IIB.RR.stereo y).1,(AdS5CFT4.Moduli.IIB.RR.stereo y).2 0,(AdS5CFT4.Moduli.IIB.RR.stereo y).2 1,(AdS5CFT4.Moduli.IIB.RR.stereo y).2 2,(AdS5CFT4.Moduli.IIB.RR.stereo y).2 3,(AdS5CFT4.Moduli.IIB.RR.stereo y).2 4] j*
   ![(AdS5CFT4.Moduli.IIB.RR.sVel y (AdS5CFT4.Moduli.IIB.RR.coordE i)).1,
   (AdS5CFT4.Moduli.IIB.RR.sVel y (AdS5CFT4.Moduli.IIB.RR.coordE i)).2 0,
   (AdS5CFT4.Moduli.IIB.RR.sVel y (AdS5CFT4.Moduli.IIB.RR.coordE i)).2 1,
   (AdS5CFT4.Moduli.IIB.RR.sVel y (AdS5CFT4.Moduli.IIB.RR.coordE i)).2 2,
   (AdS5CFT4.Moduli.IIB.RR.sVel y (AdS5CFT4.Moduli.IIB.RR.coordE i)).2 3,
   (AdS5CFT4.Moduli.IIB.RR.sVel y (AdS5CFT4.Moduli.IIB.RR.coordE i)).2 4] j)=killed i y:=by
 rw [←physical_killing_pullback]
 unfold Kambient stereoCov
 norm_num [Fin.sum_univ_succ] <;>ring
end AdS5CFT4.Protected.KK.ThreeForm.MixedOne
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.K_tangent
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.K_measured
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.actual_K_read
