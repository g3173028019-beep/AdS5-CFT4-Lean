import AdS5CFT4.Localization.SphereThreeColour
import AdS5CFT4.Localization.SphereMixedColorDictionary
import AdS5CFT4.Localization.SphereLocalFlux
/-! # Actual leading connected one-Wilson/two-separated-local dictionary
Use independently integrated four-dimensional mixed periods,
same-circle variance, and the true separated local/local
propagator. The positive Gaussian construction now realizes
all three measured complex coefficients simultaneously.
Its finite-rank color integral gives the leading normalized
Wilson quadratic times two unnormalized local quadratic traces,
centered against the true disconnected Wilson contribution.
Same-side vs opposite-side sign is fixed by the cap geometry.
No higher-order protection or full interacting 3-matrix contour
equivalence is claimed.
-/
open Real Set
noncomputable section
namespace AdS5CFT4.Localization.SphereThreeDictionary
open SphereMixedVariance SphereMixedColorDictionary SphereWilsonPeriod
open SphereLocalFlux

def localCovariance(g:ℝ):ℝ:= -g/(8*π^2)
def localSource(g a b s:ℝ):ℝ:= -sourceB g a b s

theorem source_eq {g a b s:ℝ}(G:0<g)(A0:a∈Ioo (0:ℝ) π):
    sourceA g a*localSource g a b s= -mixedAmp g a b s:=by
  rw [localSource,mul_neg,(source_exact G A0).2]

theorem measured_mixed(g a b s:ℝ):
    fourMixed g a b s= -Complex.I*(mixedAmp g a b s:ℂ):=by
  unfold fourMixed mixedAmp
  push_cast
  ring

theorem measured_local {b c t s:ℝ}(D:SphereWilsonGeometry.distSq b c t s≠0)(g:ℝ):
    fourLocal g b c t s=(localCovariance g:ℂ):=by
  rw [fourLocal,SphereLocalPeriod.local_constant D]
  unfold localCovariance
  push_cast
  ring

theorem actual_three_source {g a b c s t:ℝ}(G:0<g)(A0:a∈Ioo (0:ℝ) π)
    (D:SphereWilsonGeometry.distSq b c s t≠0)(r u v:ℂ):
    SphereThreeGaussian.joint (sourceA g a) (localSource g a b s) (localSource g a c t) (localCovariance g) r u v=
      Complex.exp ((variance g a:ℂ)*r^2/2+fourMixed g a b s*r*u+
        fourMixed g a c t*r*v+fourLocal g b c s t*u*v):=by
  rw [SphereThreeGaussian.true_joint]
  have A:(sourceA g a:ℂ)^2=(variance g a:ℂ):=by exact_mod_cast (source_exact G A0 (b:=b) (s:=s)).1
  have B:(sourceA g a:ℂ)*(localSource g a b s:ℂ)= -(mixedAmp g a b s:ℂ):=by exact_mod_cast source_eq G A0
  have C:(sourceA g a:ℂ)*(localSource g a c t:ℂ)= -(mixedAmp g a c t:ℂ):=by exact_mod_cast source_eq G A0
  rw [measured_mixed,measured_mixed,measured_local D]
  unfold SphereThreeGaussian.E
  congr 1
  calc
    _=(sourceA g a:ℂ)^2*r^2/2+Complex.I*((sourceA g a:ℂ)*(localSource g a b s:ℂ))*r*u+
      Complex.I*((sourceA g a:ℂ)*(localSource g a c t:ℂ))*r*v+(localCovariance g:ℂ)*u*v:=by ring
    _=_:=by rw [A,B,C];ring

def physical(N:ℕ)(g a b c s t:ℝ):ℂ:=
  SphereThreeColour.connected N (sourceA g a) (localSource g a b s) (localSource g a c t) (localCovariance g)

theorem finite_colour {N:ℕ}(N0:0<N){g a b c s t:ℝ}(G:0<g)(A0:a∈Ioo (0:ℝ) π):
    physical N g a b c s t=(((N:ℂ)^2-1)/(2*N))*(mixedAmp g a b s:ℂ)*(mixedAmp g a c t:ℂ)*(g:ℂ)/(8*(π:ℂ)^2):=by
  unfold physical
  rw [SphereThreeColour.physical_colour N0]
  have B:(sourceA g a:ℂ)*(localSource g a b s:ℂ)= -(mixedAmp g a b s:ℂ):=by exact_mod_cast source_eq G A0
  have C:(sourceA g a:ℂ)*(localSource g a c t:ℂ)= -(mixedAmp g a c t:ℂ):=by exact_mod_cast source_eq G A0
  unfold localCovariance
  push_cast
  calc
    _= -((N:ℂ)^2-1)/(2*N)*((sourceA g a:ℂ)*(localSource g a b s:ℂ))*
        ((sourceA g a:ℂ)*(localSource g a c t:ℂ))*(-(g:ℂ)/(8*(π:ℂ)^2)):=by ring
    _=_:=by rw [B,C];ring

theorem same_face_inside {N:ℕ}(N0:0<N){g a b c s t:ℝ}(G:0<g)(A0:a∈Ioo (0:ℝ) π)
    (B0:b∈Icc (0:ℝ) π)(C0:c∈Icc (0:ℝ) π)(H:cos a<cos b)(K:cos a<cos c):
    physical N g a b c s t=4*((N:ℂ)^2-1)/(N:ℂ)*(g:ℂ)^3*(south a:ℂ)^2/(4*(π:ℂ))^6:=by
  rw [finite_colour N0 G A0,mixedAmp_inside (Ioo_subset_Icc_self A0) B0 H,
    mixedAmp_inside (Ioo_subset_Icc_self A0) C0 K]
  push_cast
  ring

theorem opposite_faces {N:ℕ}(N0:0<N){g a b c s t:ℝ}(G:0<g)(A0:a∈Ioo (0:ℝ) π)
    (B0:b∈Icc (0:ℝ) π)(C0:c∈Icc (0:ℝ) π)(H:cos a<cos b)(K:cos c<cos a):
    physical N g a b c s t= -4*((N:ℂ)^2-1)/(N:ℂ)*(g:ℂ)^3*(north a:ℂ)*(south a:ℂ)/(4*(π:ℂ))^6:=by
  rw [finite_colour N0 G A0,mixedAmp_inside (Ioo_subset_Icc_self A0) B0 H,
    mixedAmp_outside (Ioo_subset_Icc_self A0) C0 K]
  push_cast
  ring

#print axioms actual_three_source
#print axioms same_face_inside
#print axioms opposite_faces
end AdS5CFT4.Localization.SphereThreeDictionary
