import AdS5CFT4.Moduli.D3FullBlackDirectMetric
/-! Exact original ten-dimensional radial, temporal, spatial
and internal Einstein diagonal rows of the full nonextremal
D3 geometry in its literal harmonic radius. The actual Ricci
contractions use all ten coordinate directions. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real VolumeWarp VolumeWarp.BlackDiag Localized Ix Finset
open scoped BigOperators
def commonF(C B z:ℝ):ℝ:=4*(p C z)^2+2*p C z*q B z
theorem p_eq {C z:ℝ}(Cp:0<C)(zp:0<z):dp C z+5*p C z/z=4*(p C z)^2:=by
  unfold p dp
  field_simp [zp.ne',show z^4+C≠0 by positivity] <;>ring
theorem q_eq {B z:ℝ}(zp:0<z)(h:B<z^4):dq B z+5*q B z/z+2*(q B z)^2=0:=by
  unfold q dq
  field_simp [zp.ne',(sub_pos.mpr h).ne'] <;>ring
theorem traceD (C B z:ℝ):sum10 (directD C B z)=5/z-2*p C z:=by
  unfold sum10 directD
  norm_num [Fin.sum_univ_succ]
  ring
theorem traceDD (C B z:ℝ):sum10 (directDD C B z)= -5/z^2-2*dp C z:=by
  unfold sum10 directDD
  norm_num [Fin.sum_univ_succ]
  ring
theorem traceSq (C B z:ℝ):sum10 (fun i=>(directD C B z i)^2)=
    10*(p C z)^2+4*p C z*q B z+2*(q B z)^2+5/z^2-10*p C z/z:=by
  unfold sum10 directD
  norm_num [Fin.sum_univ_succ]
  ring
theorem direct_trace_term (C B z:ℝ):
    sum10 (directD C B z)-2*directD C B z r=5/z+2*q B z:=by
  rw [traceD]
  unfold directD
  ring
theorem exterior_power {h z:ℝ}(hp:0<h)(hz:h<z):h^4<z^4:=
  pow_lt_pow_left₀ hz hp.le (by norm_num)
theorem actual_direct_radial {L C h z:ℝ}(lp:0<L)(Cp:0<C)(hp:0<h)(hz:h<z):
    actualMixedDiag (directWarp L C (h^4)) (innerWarp L (U L C)) z r=
      -commonF C (h^4) z/E (directWarp L C (h^4) z r):=by
  rw [actual_mixed_radial_row hz
    (fun w hw i=>direct_warp_jet lp Cp (hp.trans hw) (exterior_power hp hw) i)
    (fun i=>direct_warp_second Cp (hp.trans hz) (exterior_power hp hz) i)
    (fun _=>rfl)]
  rw [traceD,traceDD,traceSq]
  simp only [directD,directDD]
  congr 1
  unfold commonF
  calc _= -commonF C (h^4) z + (dp C z+5*p C z/z-4*(p C z)^2) -
      (dq (h^4) z+5*q (h^4) z/z+2*(q (h^4) z)^2):=by unfold commonF;ring
    _=_:=by rw [p_eq Cp (hp.trans hz),q_eq (hp.trans hz) (exterior_power hp hz)];unfold commonF;ring
theorem actual_direct_external {L C h z:ℝ}(lp:0<L)(Cp:0<C)(hp:0<h)(hz:h<z)(i:Fin 4):
    actualMixedDiag (directWarp L C (h^4)) (innerWarp L (U L C)) z (x i)=
      -commonF C (h^4) z/E (directWarp L C (h^4) z r):=by
  rw [actual_mixed_external_row hz i
    (fun w hw j=>direct_warp_jet lp Cp (hp.trans hw) (exterior_power hp hw) j)
    (direct_warp_second Cp (hp.trans hz) (exterior_power hp hz) (x i))
    (fun _=>rfl),direct_trace_term]
  congr 1
  unfold directD directDD commonF
  by_cases e:i=0
  · simp only [if_pos e]
    linear_combination -(p_eq Cp (hp.trans hz))-(q_eq (hp.trans hz) (exterior_power hp hz))
  · simp only [if_neg e,add_zero]
    linear_combination -(p_eq Cp (hp.trans hz))
theorem sphere_radial_ratio {L C B z:ℝ}(lp:0<L)(Cp:0<C)(zp:0<z)(h:B<z^4)(i:Fin 5):
    E (directWarp L C B z r)/E (directWarp L C B z (s i))=1/(z^2*blackf B z):=by
  rw [radial_E_exact lp Cp zp h,sphere_E_exact lp Cp zp i]
  have hp:sqrt (H C z)≠0:=by unfold H;positivity
  field_simp [zp.ne',(blackf_pos zp h).ne',hp]
theorem actual_direct_internal {L C h z:ℝ}(lp:0<L)(Cp:0<C)(hp:0<h)(hz:h<z)(i:Fin 5):
    actualMixedDiag (directWarp L C (h^4)) (innerWarp L (U L C)) z (s i)=
      commonF C (h^4) z/E (directWarp L C (h^4) z r):=by
  have hpz:=hp.trans hz
  have H:=exterior_power hp hz
  change internalMixedRicci (directWarp L C (h^4)) (innerWarp L (U L C)) z i=_
  rw [actual_inner_Ricci (C:=innerWarp L (U L C)) (Cp:=fun w=>1/w-p C w) hz
    (fun w hw j=>direct_warp_jet lp Cp (hp.trans hw) (exterior_power hp hw) j)
    (fun _ _=>rfl)
    (fun _ _=>rfl) (direct_warp_second Cp hpz H (s i)) i,direct_trace_term]
  unfold directDD
  change 4/E (directWarp L C (h^4) z (s i)) -
    (-1/z^2-dp C z+(5/z+2*q (h^4) z)*(1/z-p C z))/E (directWarp L C (h^4) z r)=_
  apply (mul_left_cancel₀ (Epos (directWarp L C (h^4) z r)).ne')
  rw [mul_sub,show E (directWarp L C (h^4) z r)*(4/E (directWarp L C (h^4) z (s i)))=
      4*(E (directWarp L C (h^4) z r)/E (directWarp L C (h^4) z (s i))) by ring,
    sphere_radial_ratio lp Cp hpz H i]
  rw [mul_div_cancel₀ _ (Epos (directWarp L C (h^4) z r)).ne',
    mul_div_cancel₀ _ (Epos (directWarp L C (h^4) z r)).ne']
  unfold commonF
  have N:4/(z^2*(1-h^4/z^4))-4/z^2-2*(2*h^4/(z*(z^4-h^4)))/z=0:=by
    field_simp [hpz.ne',(sub_pos.mpr H).ne'] <;>ring
  change 4/(z^2*blackf (h^4) z)-4/z^2-2*q (h^4) z/z=0 at N
  linear_combination N+p_eq Cp hpz
theorem commonF_formula {C B z:ℝ}(Cp:0<C)(zp:0<z)(h:B<z^4):
    commonF C B z=4*C*(C+B)/(z^2*blackf B z*(z^4+C)^2):=by
  unfold commonF p q blackf
  field_simp [zp.ne',(sub_pos.mpr h).ne',show z^4+C≠0 by positivity] <;>ring
theorem RR_weight_formula {L C B z:ℝ}(lp:0<L)(Cp:0<C)(zp:0<z)(h:B<z^4):
    (4/L^2*exp (-10*U L C z))*E (directWarp L C B z r)=
      4*L^8/(z^2*blackf B z*(z^4+C)^2):=by
  rw [radial_E_exact lp Cp zp h,Hsqrt lp Cp zp]
  calc _=4*exp (-8*U L C z)/(z^2*blackf B z):=by
        rw [show exp (-8*U L C z)=exp (-10*U L C z)*exp (2*U L C z) by rw [←exp_add];congr 1;ring]
        field_simp [lp.ne',zp.ne',(blackf_pos zp h).ne']
      _=_:=by rw [U_neg_exp lp Cp zp];field_simp [zp.ne',(blackf_pos zp h).ne',show z^4+C≠0 by positivity]
theorem original_diagonal_IIB {L C h z:ℝ}(lp:0<L)(Cp:0<C)(hp:0<h)(hz:h<z):
    (∀i:Ix,actualMixedDiag (directWarp L C (h^4)) (innerWarp L (U L C)) z i=
      frameSource L (U L C z) i)↔L^8=C*(C+h^4):=by
  have H:=exterior_power hp hz
  have zp:=hp.trans hz
  have Ep:0<E (directWarp L C (h^4) z r):=Epos _
  have M:commonF C (h^4) z/E (directWarp L C (h^4) z r)=4/L^2*exp (-10*U L C z)↔L^8=C*(C+h^4):=by
    rw [div_eq_iff Ep.ne',commonF_formula Cp zp H,RR_weight_formula lp Cp zp H]
    have P:0<z^2*blackf (h^4) z*(z^4+C)^2:=by positivity [blackf_pos zp H]
    constructor
    · intro j
      have a:4*C*(C+h^4)=4*L^8:=(div_left_inj' P.ne').mp j
      linarith
    · intro j;rw [j];ring
  constructor
  · intro all
    have j:=all (s 0)
    rw [actual_direct_internal lp Cp hp hz,actual_RR_source lp] at j
    exact M.mp j
  · intro j i
    rw [actual_RR_source lp]
    have F:=M.mpr j
    cases i with
    | r => rw [actual_direct_radial lp Cp hp hz];unfold source;rw [neg_div,F];ring
    | x i => rw [actual_direct_external lp Cp hp hz];unfold source;rw [neg_div,F];ring
    | s i => rw [actual_direct_internal lp Cp hp hz];exact F
#print axioms actual_direct_radial
#print axioms actual_direct_external
#print axioms actual_direct_internal
#print axioms original_diagonal_IIB
end AdS5CFT4.Moduli.FullBlackD3
