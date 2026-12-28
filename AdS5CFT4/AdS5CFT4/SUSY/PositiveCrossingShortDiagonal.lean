import AdS5CFT4.SUSY.PositiveCrossingShortJets
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Literal real diagonal limit of the published summed BRR
short source. The apparent pole z−zbar is handled by the
actual derivative of its antisymmetric numerator; no plugging
a diagonal into the singular displayed expression. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Filter Set
open scoped Topology

def shortReg(q z w:ℝ):ℝ:=
  mainA q z w+rcoef q z w*log (1-z)+rcoef q w z*log (1-w)+
  mainC q z w*log (1-z)*log (1-w)

def shortDiag(q t:ℝ):ℝ:=
  shortReg q t t+(Dz q t-Dw q t)*log (1-t)-ncoef q t t/(1-t)

lemma regular_cont {t:ℝ}(h:0<t)(h':t<1)(q:ℝ):
    ContinuousAt (fun z=>shortReg q z t) t:=by
  have A:t≠0:=h.ne'
  have B:1-t≠0:=sub_ne_zero.mpr h'.ne.symm
  unfold shortReg mainA rcoef mainC
  fun_prop (disch := first | assumption | positivity)

theorem actual_diagonal_limit {t:ℝ}(h:0<t)(h':t<1)(q:ℝ):
    Tendsto (fun z=>shortOff q z t) (𝓝[≠] t) (𝓝 (shortDiag q t)):=by
  have A:Tendsto (fun z=>shortReg q z t) (𝓝[≠] t) (𝓝 (shortReg q t t)):=(regular_cont h h' q).tendsto.mono_left nhdsWithin_le_nhds
  have B:Tendsto (fun z=>(singularN q z t-singularN q t z)/(z-t)) (𝓝[≠] t)
      (𝓝 ((Dz q t-Dw q t)*log (1-t)-ncoef q t t/(1-t))):=by
    apply (numerator_jet h h' q).tendsto_slope.congr'
    filter_upwards with z
    simp [slope_def_field]
  have E:=A.add B
  convert E using 1
  · funext z
    unfold shortOff shortReg
    ring
  · unfold shortDiag
    ring

/-- Exact independent diagonal values from the original derivative
formula. The logarithm and its coefficient are kept separate
to avoid ill-conditioned numerical cancellation. -/
theorem short_at_third(q:ℝ):
    shortDiag q (1/3)=246+1089*q/2+(2520*q+1380)*log (2/3)+
      (2916*q+1944)*(log (2/3))^2:=by
  norm_num [shortDiag,shortReg,mainA,mainC,rcoef,ncoef,Dz,Dw,P,den,p0,p1,p0D,p1D]
  ring

theorem short_at_twothirds(q:ℝ):
    shortDiag q (2/3)=477*q-318+(630*q-228)*log (1/3)+
      (729*q/4+243/2)*(log (1/3))^2:=by
  norm_num [shortDiag,shortReg,mainA,mainC,rcoef,ncoef,Dz,Dw,P,den,p0,p1,p0D,p1D]
  ring

theorem short_at_twofifths(q:ℝ):
    shortDiag q (2/5)=4025*q/9+4030/27+(14300*q/9+20360/27)*log (3/5)+
      (5625*q/4+1875/2)*(log (3/5))^2:=by
  norm_num [shortDiag,shortReg,mainA,mainC,rcoef,ncoef,Dz,Dw,P,den,p0,p1,p0D,p1D]
  ring

theorem short_at_threefifths(q:ℝ):
    shortDiag q (3/5)=825*q/2-370/3+(700*q-70/9)*log (2/5)+
      (2500*q/9+5000/27)*(log (2/5))^2:=by
  norm_num [shortDiag,shortReg,mainA,mainC,rcoef,ncoef,Dz,Dw,P,den,p0,p1,p0D,p1D]
  ring

def S2(c:ℝ):ℝ:=shortSource c (shortDiag c⁻¹ (1/3)) (shortDiag c⁻¹ (2/3))
def S1(c:ℝ):ℝ:=(81*shortDiag c⁻¹ (2/5)-16*shortDiag c⁻¹ (3/5))/625-
  13/125-1/(5*c)

theorem actual_S1(c:ℝ):
    S1 c= -((2/5:ℝ)^4)*shortDiag c⁻¹ (3/5)+
      ((3/5:ℝ)^4)*shortDiag c⁻¹ (2/5)-((3/5:ℝ)^4-(2/5:ℝ)^4)-
      ((3/5:ℝ)^2-(2/5:ℝ)^2)/c:=by
  unfold S1
  norm_num
  by_cases H:c=0
  · simp [H];ring
  · field_simp [H];ring

#print axioms actual_diagonal_limit
#print axioms short_at_third
#print axioms short_at_threefifths
#print axioms actual_S1
end AdS5CFT4.SUSY.PositiveCrossing
