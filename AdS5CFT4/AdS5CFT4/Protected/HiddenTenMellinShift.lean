import AdS5CFT4.Protected.HiddenTenMellinCharge
import AdS5CFT4.SUSY.MixedWardMellin

/-! Exact change of Mellin labels in the three charge-3333
terms, and in the arbitrary (2,2,p,p) charge projection of the
hidden ten-dimensional tree seed. All six Gamma factors line up
with the independently known unequal-weight receiving measure.
This is a density identity, not a deformation of complex contours
across possible poles. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen
open Complex
open scoped Classical

def mon33(s t U V:ℂ):ℂ:=U^(s/2-2)*V^(t/2-3)
def commonGamma33(s t:ℂ):ℂ:=Gamma (3-s/2)^2*Gamma (3-t/2)^2*Gamma ((s+t-2)/2)^2

lemma monA(s t U V:ℂ):baseMon s (t-2) U V=mon33 s t U V:=by
 unfold baseMon mon33
 rw [show (t-2)/2-2=t/2-3 by ring]
lemma monB(s t U V:ℂ)(Hu:U≠0)(Hv:V≠0):baseMon (s-2) t U V*(U/V)=mon33 s t U V:=by
 unfold baseMon mon33
 rw [show (s-2)/2-2=(s/2-2)-1 by ring,cpow_sub _ _ Hu,cpow_one,
   show t/2-2=(t/2-3)+1 by ring,cpow_add _ _ Hv,cpow_one]
 field_simp [Hu,Hv]
lemma monC(s t U V:ℂ)(Hu:U≠0):baseMon (s-2) (t-2) U V*U=mon33 s t U V:=by
 unfold baseMon mon33
 rw [show (s-2)/2-2=(s/2-2)-1 by ring,cpow_sub _ _ Hu,cpow_one,
   show (t-2)/2-2=t/2-3 by ring]
 field_simp [Hu]

lemma gammaA_align(s t:ℂ):gammaA s (t-2)=commonGamma33 s t:=by
 unfold gammaA commonGamma33
 rw [show 2-(t-2)/2=3-t/2 by ring,show (s+(t-2))/2=(s+t-2)/2 by ring]
lemma gammaB_align(s t:ℂ):gammaB (s-2) t=commonGamma33 s t:=by
 unfold gammaB commonGamma33
 rw [show 2-(s-2)/2=3-s/2 by ring,show (s-2+t)/2=(s+t-2)/2 by ring]
lemma gammaC_align(s t:ℂ):gammaC (s-2) (t-2)=commonGamma33 s t:=by
 unfold gammaC commonGamma33
 rw [show 2-(s-2)/2=3-s/2 by ring,show 2-(t-2)/2=3-t/2 by ring,
  show 1+(s-2+(t-2))/2=(s+t-2)/2 by ring]

def rzU33(s t:ℂ):ℂ:=8-s-t
def rz33(s t S T:ℂ):ℂ:=
 S/((s-2)*(t-4)*(rzU33 s t-4))+
 T/((s-4)*(t-2)*(rzU33 s t-4))+
 1/((s-4)*(t-4)*(rzU33 s t-2))

theorem aligned_3333(s t U V S T:ℂ)(Hu:U≠0)(Hv:V≠0)(HS:S≠0):
 termA s (t-2) U V+termB (s-2) t U V S T+termC (s-2) (t-2) U V S=
 (2/S)*mon33 s t U V*commonGamma33 s t*rz33 s t S T:=by
 unfold termA termB termC
 rw [monA,gammaA_align,gammaB_align,gammaC_align]
 have E:baseMon (s-2) t U V*(U*T/(S*V))=mon33 s t U V*(T/S):=by
  rw [←monB s t U V Hu Hv]
  field_simp [HS,Hv] <;>ring
 have F:baseMon (s-2) (t-2) U V*(U/S)=mon33 s t U V/S:=by
  rw [←monC s t U V Hu]
  ring
 rw [mul_assoc (-2:ℂ) _ (U*T/(S*V)),E,mul_assoc (-2:ℂ) _ (U/S),F]
 unfold baseDen rz33 rzU33
 rw [show t-2-2=t-4 by ring,show s+(t-2)-2= -(4-s-t) by ring,
     show s-2-2=s-4 by ring,show s-2+t-2= -(4-s-t) by ring,
     show s-2+(t-2)-2= -(6-s-t) by ring]
 simp only [mul_neg,div_neg]
 rw [show 8-s-t-4=4-s-t by ring,show 8-s-t-2=6-s-t by ring]
 ring_nf
 field_simp [HS]
 <;>ring

def mon22(q:ℕ)(s t U V:ℂ):ℂ:=U^(s/2-2)*V^((t-q-4)/2)
def commonGamma22(q:ℕ)(s t:ℂ):ℂ:=
 Gamma (2-s/2)*Gamma (2-s/2+q)*Gamma ((q+4-t)/2)^2*Gamma ((s+t-q)/2)^2

lemma gamma22_align(q:ℕ)(s t:ℂ):gamma22 q s (t-q)=commonGamma22 q s t:=by
 unfold gamma22 commonGamma22
 rw [show 2-(t-q)/2=((q:ℂ)+4-t)/2 by ring,
     show (s+(t-q))/2=(s+t-q)/2 by ring]

theorem actual_RZ_22pp(q:ℕ)(s t U V S T:ℂ):
 density22 q s (t-q) U V S T=
 mon22 q s t U V*commonGamma22 q s t*
 (AdS5CFT4.SUSY.MixedWardMellin.seed
  (AdS5CFT4.SUSY.MixedWardMellin.A s)
  (AdS5CFT4.SUSY.MixedWardMellin.C ((q:ℂ)+2) t)
  (AdS5CFT4.SUSY.MixedWardMellin.D ((q:ℂ)+2) s t)/(4*(q.factorial:ℂ))):=by
 rw [literal_22pp_density,gamma22_align]
 unfold baseMon mon22 baseDen AdS5CFT4.SUSY.MixedWardMellin.seed
   AdS5CFT4.SUSY.MixedWardMellin.A AdS5CFT4.SUSY.MixedWardMellin.C AdS5CFT4.SUSY.MixedWardMellin.D
 rw [show (t-q)/2-2=(t-q-4)/2 by ring,
     show 1-(4-s)/2=(s-2)/2 by ring,
     show 1-((q:ℂ)+2+2-t)/2=(t-q-2)/2 by ring,
     show -1-((q:ℂ)+2+2-(4+2*((q:ℂ)+2)-s-t))/2= -(s+t-q-2)/2 by ring,
     show s+(t-q)-2=s+t-q-2 by ring]
 -- The natural seed's extra factor 4 q! is a normalization,
 -- not a difference in pole content.
 simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
 ring

#print axioms aligned_3333
#print axioms actual_RZ_22pp
end AdS5CFT4.Protected.HiddenTen
