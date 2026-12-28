import AdS5CFT4.Moduli.D3VolumeBlackRicci
/-! Actual intrinsic sphere second derivatives in the presence
of an independent external time warp. The round angular jet
calculation from the checked breathing geometry is unchanged
because the actual inverse is block diagonal. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp.BlackDiag
open Localized Ix Real
def angularD (S:V)(c:ℝ)(l k i j:Ix):ℝ:=
    sum10 (fun p=>invDg S k p/2*(angSecond c l i p j+
      angSecond c l j p i-angSecond c l p i j))
def angularRicci (S:V)(c:ℝ)(i j:Ix):ℝ:=
    sum10 (fun k=>angularD S c k k i j-angularD S c j k i k)
theorem angular_actual (S:V)(c:ℝ)(hs:∀i:Fin 5,S (s i)=c)(l k i j:Ix):
    angularD S c l k i j=intrinsicD l k i j:=by
  unfold angularD;rw [collapse]
  cases l<;>cases k<;>cases i<;>cases j<;>simp [angSecond,intrinsicD,sig,hs]
  all_goals field_simp [(Epos c).ne'] <;>ring
theorem angular_Ricci_match(S:V)(c:ℝ)(hs:∀i:Fin 5,S (s i)=c)(i j:Ix):
    angularRicci S c i j=angularComponents i j:=by
  unfold angularRicci
  simp only [angular_actual S c hs]
  have e:=VolumeWarp.angular_Ricci_actual 0 0 c i j
  unfold ricciAng at e
  simp only [angular_Gamma_actual] at e
  exact e
def internalMixedRicci(S:ℝ→V)(C:ℝ→ℝ)(t:ℝ)(i:Fin 5):ℝ:=
    invDg (S t) (s i) (s i)*(radialRicci S t (s i) (s i)+angularRicci (S t) (C t) (s i) (s i))
theorem actual_inner_Ricci {R t:ℝ}(ht:R<t){S D:ℝ→V}{C Cp:ℝ→ℝ}{cpp:ℝ}
    (dS:∀z>R,∀i,HasDerivAt (fun w=>S w i) (D z i) z)
    (hs:∀z,∀i:Fin 5,S z (s i)=C z)
    (hd:∀z,∀i:Fin 5,D z (s i)=Cp z)
    (ddC:HasDerivAt Cp cpp t)(i:Fin 5):
    internalMixedRicci S C t i=
      4/E (C t)-(cpp+(sum10 (D t)-2*D t r)*Cp t)/E (S t r):=by
  have eq:(fun z=>D z (s i))=Cp:=funext (fun z=>hd z i)
  have J:HasDerivAt (fun z=>D z (s i)) cpp t:=eq ▸ ddC
  unfold internalMixedRicci
  rw [actual_radial_Ricci_diag ht (by simp) dS J,angular_Ricci_match _ _ (hs t),hs t i,hd t i]
  simp [invDg,sig,angularComponents,δ,hs]
  field_simp [(Epos (C t)).ne',(Epos (S t r)).ne'] <;>ring
#print axioms angular_actual
#print axioms actual_inner_Ricci
end AdS5CFT4.Moduli.VolumeWarp.BlackDiag
