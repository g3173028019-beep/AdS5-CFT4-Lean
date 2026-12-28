import AdS5CFT4.Protected.CompactBFTenEOM

/-! True real NSNS and RR field equations, without assuming that a
complex field equation implies componentwise physical derivatives.
Project the literal Frechet exterior derivative and curved Hodge
through the real-linear re/im maps. Canonical G=dP, P=Bphys+i gs Cphys
at zero axion and fixed string-frame dilaton; dimensionless compact
potentials b,c have Bphys=2πα' b, Cphys=2πα' c. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.CompactBF
open Finset Complex
open scoped BigOperators
abbrev RealField:=Chart→Slot→ℝ
def reField(B:Field):RealField:=fun x I=>(B x I).re
def imField(B:Field):RealField:=fun x I=>(B x I).im
def dR(B:RealField):RealField:=fun x I=>∑i∈I,(-1:ℝ)^before I i*fderiv ℝ (fun y=>B y (I.erase i)) x (basis i)
def starR(L:ℝ)(p:ℕ)(B:RealField):RealField:=fun x I=>hScale (aScale L x) p*(signA Iᶜ:ℝ)*B x Iᶜ
lemma part_re(B:Field)(x:Chart)(K:Slot)(i:Idx)(h:smoothAt B x):
 (partDeriv (fun y=>B y K) x i).re=fderiv ℝ (fun y=>reField B y K) x (basis i):=by
 unfold partDeriv reField
 have H:=Complex.reCLM.hasFDerivAt.comp x (h K).hasFDerivAt
 exact congrArg (fun D:Chart→L[ℝ]ℝ=>D (basis i)) H.fderiv.symm
lemma part_im(B:Field)(x:Chart)(K:Slot)(i:Idx)(h:smoothAt B x):
 (partDeriv (fun y=>B y K) x i).im=fderiv ℝ (fun y=>imField B y K) x (basis i):=by
 unfold partDeriv imField
 have H:=Complex.imCLM.hasFDerivAt.comp x (h K).hasFDerivAt
 exact congrArg (fun D:Chart→L[ℝ]ℝ=>D (basis i)) H.fderiv.symm
lemma actual_d_re(B:Field)(x:Chart)(I:Slot)(h:smoothAt B x):(d5 B x I).re=dR (reField B) x I:=by
 unfold d5 dR
 change Complex.reCLM (∑i∈I,(-1:ℂ)^before I i*partDeriv (fun y=>B y (I.erase i)) x i)=_
 rw [map_sum]
 apply sum_congr rfl;intro i hi
 change ((-1:ℂ)^before I i*partDeriv (fun y=>B y (I.erase i)) x i).re=_
 rw [show (-1:ℂ)^before I i=Complex.ofReal ((-1:ℝ)^before I i) by push_cast <;>rfl]
 simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
 rw [part_re B x (I.erase i) i h]
lemma actual_d_im(B:Field)(x:Chart)(I:Slot)(h:smoothAt B x):(d5 B x I).im=dR (imField B) x I:=by
 unfold d5 dR
 change Complex.imCLM (∑i∈I,(-1:ℂ)^before I i*partDeriv (fun y=>B y (I.erase i)) x i)=_
 rw [map_sum]
 apply sum_congr rfl;intro i hi
 change ((-1:ℂ)^before I i*partDeriv (fun y=>B y (I.erase i)) x i).im=_
 rw [show (-1:ℂ)^before I i=Complex.ofReal ((-1:ℝ)^before I i) by push_cast <;>rfl]
 simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
 rw [part_im B x (I.erase i) i h]
lemma actual_star_re(L:ℝ)(p:ℕ)(B:Field):reField (starFieldA L p B)=starR L p (reField B):=by
 funext x I;unfold reField starR starFieldA starA
 rw [show (signA Iᶜ:ℂ)=((signA Iᶜ:ℝ):ℂ) by push_cast <;>rfl]
 rw [←Complex.ofReal_mul];simp
lemma actual_star_im(L:ℝ)(p:ℕ)(B:Field):imField (starFieldA L p B)=starR L p (imField B):=by
 funext x I;unfold imField starR starFieldA starA
 rw [show (signA Iᶜ:ℂ)=((signA Iᶜ:ℝ):ℂ) by push_cast <;>rfl]
 rw [←Complex.ofReal_mul];simp
lemma globally_d_re(B:Field)(h:∀x,smoothAt B x):reField (d5 B)=dR (reField B):=by funext x I;exact actual_d_re B x I (h x)
lemma globally_d_im(B:Field)(h:∀x,smoothAt B x):imField (d5 B)=dR (imField B):=by funext x I;exact actual_d_im B x I (h x)

def compactPair(β gs:ℝ)(b c:RealField):Field:=fun x I=>((β*b x I:ℝ):ℂ)+Complex.I*((β*gs*c x I:ℝ):ℂ)
def rscale(t:ℝ)(b:RealField):RealField:=fun x I=>t*b x I
lemma actual_compact_re(β gs:ℝ)(b c:RealField):reField (compactPair β gs b c)=rscale β b:=by funext x I;simp [compactPair,reField,rscale]
lemma actual_compact_im(β gs:ℝ)(b c:RealField):imField (compactPair β gs b c)=rscale (β*gs) c:=by funext x I;simp [compactPair,imField,rscale]
lemma real_d_scale(t:ℝ)(b:RealField)(h:∀x I,DifferentiableAt ℝ (fun y=>b y I) x):dR (rscale t b)=rscale t (dR b):=by
 funext x I;unfold dR rscale;rw [mul_sum]
 apply sum_congr rfl;intro i hi
 rw [fderiv_const_mul (h x (I.erase i))];simp;ring
lemma real_star_scale(L:ℝ)(p:ℕ)(t:ℝ)(b:RealField):starR L p (rscale t b)=rscale t (starR L p b):=by funext x I;unfold starR rscale;ring
lemma real_project_reg(B:Field)(h:∀x,smoothAt B x):
 (∀x I,DifferentiableAt ℝ (fun y=>reField B y I) x)∧(∀x I,DifferentiableAt ℝ (fun y=>imField B y I) x):=by
 exact ⟨fun x I=>Complex.reCLM.differentiableAt.comp x (h x I),fun x I=>Complex.imCLM.differentiableAt.comp x (h x I)⟩
/-- Actual real EOM with full exterior and Hodge derivatives. The parameters
here are canonical NSNS and RR real components (the latter already gs
rescaled). The subsequent compact-source conversion uses actual β,gs. -/
theorem actual_projected_equations(L:ℝ)(B:Field)(x:Chart)(I:Slot)
 (h:∀y,smoothAt B y)(hAB:smoothAt (starFieldA L 3 (d5 B)) x)
 (E:d5 (starFieldA L 3 (d5 B)) x I= -(Complex.I*(4/L:ℝ))*d5 B x I):
 dR (starR L 3 (dR (reField B))) x I=(4/L)*dR (imField B) x I ∧
 dR (starR L 3 (dR (imField B))) x I= -(4/L)*dR (reField B) x I:=by
 have R:=congrArg Complex.re E
 have J:=congrArg Complex.im E
 rw [actual_d_re _ _ _ hAB,actual_star_re,globally_d_re B h] at R
 rw [actual_d_im _ _ _ hAB,actual_star_im,globally_d_im B h] at J
 simp [Complex.mul_re,Complex.mul_im,actual_d_re B x I (h x),actual_d_im B x I (h x)] at R J
 exact ⟨R,by simpa [neg_mul] using J⟩
#print axioms actual_projected_equations
#print axioms real_d_scale
end AdS5CFT4.Protected.KK.ThreeForm.CompactBF
