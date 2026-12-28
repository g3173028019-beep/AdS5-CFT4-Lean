import AdS5CFT4.Gauge.CurrentHorizonAnalytic
import AdS5CFT4.Gauge.TensorHorizonAnalyticModes
/-! Construct two actual independent regular analytic local Maxwell
modes at each of the first two explicitly measured momenta. This is
the local loss of uniqueness of incoming horizon data, not a global
boundary pole/zero statement. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentHorizon
open Complex Real PowerSeries Filter Set
open scoped PowerSeries Topology
open AdS5CFT4.Gauge.TensorMomentum.Frobenius
  (seriesValue seriesValue_at_zero vanishing_coeff indicial indicial_matsubara)
theorem residual_Cmul(q κ c:ℂ)(Y:ℂ⟦X⟧):
    residual q κ (C c*Y)=C c*residual q κ Y:=by
  have D(Z:ℂ⟦X⟧):derivative (C c*Z)=C c*derivative Z:=by
    rw [Derivation.leibniz,derivative_C,smul_zero,add_zero,smul_eq_mul]
  unfold residual lowerOp
  simp_rw [D]
  ring
theorem pure_n_compatible {n:ℕ}(hn:0<n)(κ:ℂ):
    ∀r<n,coeff r (residual (horizonQ n) κ (monomial n 1))=0:=by
  intro r hr
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [actual_next (show r≤m by omega)]
  by_cases e:r=m
  · subst r;rw [if_pos rfl]
    have Z:indicial (horizonQ (m+1)) m=0:=(indicial_matsubara (m+1) m).mpr rfl
    rw [Z,zero_mul]
  · rw [if_neg e]
theorem first_init:∀r<1,coeff r (residual (horizonQ 1) (-2) (1:ℂ⟦X⟧))=0:=by
  intro r h
  have E:r=0:=by omega
  rw [E,residual_constant]
  norm_num [lowR,horizonQ,coeff_C_mul,coeff_C,coeff_X]
def secondInit(κ:ℂ):ℂ⟦X⟧:=1+C (-(4+κ)/4)*X
theorem second_init {κ:ℂ}(h:κ^2+16*κ+32=0):
    ∀r<2,coeff r (residual (horizonQ 2) κ (secondInit κ))=0:=by
  intro r hr
  unfold secondInit
  rw [residual_add,residual_Cmul,map_add,coeff_C_mul,residual_constant,residual_linear]
  interval_cases r
  · norm_num [lowR,lowQ,horizonQ,map_add,map_sub,add_mul,sub_mul,mul_assoc,
      coeff_C_mul,coeff_C,coeff_X,coeff_X_pow,pow_succ] <;>ring
  · norm_num [lowR,lowQ,horizonQ,map_add,map_sub,add_mul,sub_mul,mul_assoc,
      coeff_C_mul,coeff_C,coeff_X,coeff_X_pow,pow_succ]
    linear_combination h/4
theorem actual_pair_of_initial {n:ℕ}(hn:0<n)(κ:ℂ)(Y0:ℂ⟦X⟧)
    (lead:coeff 0 Y0=1)(ok:∀r<n,coeff r (residual (horizonQ n) κ Y0)=0):
    ∃F G:ℂ⟦X⟧,
      residual (horizonQ n) κ F=0∧residual (horizonQ n) κ G=0∧
      coeff 0 F=1∧coeff 0 G=0∧coeff n G=1∧
      (∀c d:ℂ,(fun z=>c*seriesValue F z+d*seriesValue G z)=ᶠ[𝓝 0] (fun _=>0)→c=0∧d=0):=by
  obtain ⟨F,FE,Fi⟩:=actual_lift n κ Y0 ok
  obtain ⟨G,GE,Gi⟩:=actual_lift n κ (monomial n 1) (pure_n_compatible hn κ)
  have F0:coeff 0 F=1:=by rw [Fi 0 (by omega),lead]
  have G0:coeff 0 G=0:=by rw [Gi 0 (by omega),coeff_monomial,if_neg (by omega)]
  have Gn:coeff n G=1:=by rw [Gi n le_rfl,coeff_monomial_same]
  refine ⟨F,G,FE,GE,F0,G0,Gn,?_⟩
  intro c d E
  have e:=E.eq_of_nhds
  change c*seriesValue F 0+d*seriesValue G 0=0 at e
  rw [seriesValue_at_zero,seriesValue_at_zero,F0,G0,mul_one,mul_zero,add_zero] at e
  refine ⟨e,?_⟩
  by_contra nd
  have J:seriesValue G=ᶠ[𝓝 (0:ℂ)] (fun _=>0):=by
    filter_upwards [E] with z hz
    change c*seriesValue F z+d*seriesValue G z=0 at hz
    rw [e,zero_mul,zero_add] at hz
    exact (mul_eq_zero.mp hz).resolve_left nd
  obtain ⟨D,S,p,s,B⟩:=actual_exponential κ G GE
  have W:=vanishing_coeff p s B J n
  rw [Gn] at W;norm_num at W
theorem selected_regular_modes {n:ℕ}{κ:ℂ}
    (root:(n=1∧κ= -2)∨(n=2∧(κ= -8+4*(Real.sqrt 2:ℂ)∨κ= -8-4*(Real.sqrt 2:ℂ)))):
    ∃F G:ℂ⟦X⟧,residual (horizonQ n) κ F=0∧residual (horizonQ n) κ G=0∧
      (∀c d:ℂ,(fun z=>c*seriesValue F z+d*seriesValue G z)=ᶠ[𝓝 0] (fun _=>0)→c=0∧d=0):=by
  rcases root with ⟨rfl,rfl⟩|⟨rfl,K⟩
  · obtain ⟨F,G,A,B,_,_,_,E⟩:=actual_pair_of_initial (n:=1) (by decide) (-2) 1 (by simp) first_init
    exact ⟨F,G,A,B,E⟩
  · have J:(hMatrix 2 κ).det=0:=(level_two_roots κ).mpr K
    rw [level_two_det] at J
    have lead:coeff 0 (secondInit κ)=1:=by unfold secondInit;rw [map_add,coeff_C_mul,coeff_X];simp
    obtain ⟨F,G,A,B,_,_,_,E⟩:=actual_pair_of_initial (n:=2) (by decide) κ (secondInit κ) lead (second_init J)
    exact ⟨F,G,A,B,E⟩
/-- Actual physical lower-half-plane thermal values; never interpret
these imaginary-frequency roots as growing retarded modes. -/
theorem physical_matsubara {L H:ℝ}(hL:0<L)(hH:0<H)(n:ℕ):
    physicalQ L H (horizonQ n)= -2*(π:ℂ)*
      (AdS5CFT4.Moduli.Black.hawkingT L H:ℂ)*n:=by
  unfold physicalQ horizonQ AdS5CFT4.Moduli.Black.hawkingT
  push_cast;field_simp [ofReal_ne_zero.mpr hL.ne',ofReal_ne_zero.mpr pi_ne_zero] <;>ring
#print axioms selected_regular_modes
#print axioms physical_matsubara
end AdS5CFT4.Gauge.CurrentHorizon
