import AdS5CFT4.Moduli.GlobalRNAretakisWave
import Mathlib.Analysis.Calculus.MeanValue

/-! Horizon Aretakis charge and next driven radial jet, from the actual
regular null-coordinate wave equation and ordinary differentiability,
not by assigning a presumed horizon charge to a solution. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN.Aretakis
open Set Filter
open scoped Topology

def horizonCharge (H:ℝ)(U:ScalarJet)(t:ℝ):ℝ:=
    2*U.dr t H+3/H*U.u t H

def secondCharge (H:ℝ)(U:ScalarJet)(t:ℝ):ℝ:=
    2*U.drr t H+3/H*U.dr t H-3/H^2*U.u t H

theorem horizon_charge_jet {L H a:ℝ}{U:ScalarJet}
    (Lp:0<L)(Hp:0<H)(ex:RN.extreme L H a)(s:solves L H a U)(t:ℝ):
    HasDerivAt (horizonCharge H U) 0 t:=by
  have W:=solution_waveJet s t Hp
  have X:=RN.actual_extreme_horizon Lp Hp ex
  unfold waveJet at W
  rw [X.1,X.2.1] at W
  simp at W
  have D:=((U.secondRV t H).const_mul 2).add ((U.firstV t H).const_mul (3/H))
  exact D.congr_deriv W

theorem horizon_charge_conserved {L H a:ℝ}{U:ScalarJet}
    (Lp:0<L)(Hp:0<H)(ex:RN.extreme L H a)(s:solves L H a U)(t:ℝ):
    horizonCharge H U t=horizonCharge H U 0:=by
  have D:=horizon_charge_jet Lp Hp ex s
  have E:EqOn (horizonCharge H U) (fun _=>horizonCharge H U 0) univ:=
    isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
      (fun y _=>(D y).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _) (fun y _=>by rw [(D y).deriv,deriv_const])
      (mem_univ (0:ℝ)) rfl
  exact E (mem_univ t)

theorem actual_wave_radial_jet (L H a:ℝ)(U:ScalarJet)(t:ℝ){s:ℝ}(sp:0<s):
    HasDerivAt (waveJet L H a U t)
      (2*U.dvrr t s+3/s*U.dvr t s-3/s^2*U.dv t s+
        RN.lapse L (RN.mass L H a) a s*U.drrr t s+
        (2*Charge.jetF L (RN.mass L H a) a s+
          3*RN.lapse L (RN.mass L H a) a s/s)*U.drr t s+
        (Charge.jetFF L (RN.mass L H a) a s+
          3*Charge.jetF L (RN.mass L H a) a s/s-
          3*RN.lapse L (RN.mass L H a) a s/s^2)*U.dr t s) s:=by
  let f:=RN.lapse L (RN.mass L H a) a
  let d:=Charge.jetF L (RN.mass L H a) a
  let dd:=Charge.jetFF L (RN.mass L H a) a
  have F:HasDerivAt f (d s) s:=RN.actual_lapse_jet L (RN.mass L H a) a sp
  have D:HasDerivAt d (dd s) s:=RN.actual_lapse_second L (RN.mass L H a) a sp
  have x:=hasDerivAt_id' s
  have R:HasDerivAt (fun y:ℝ=>3/y) (-3/s^2) s:=by
    convert (hasDerivAt_const s (3:ℝ)).div x sp.ne' using 1 <;> simp
  have G:HasDerivAt (fun y=> 3*f y/y) (3*d s/s-3*f s/s^2) s:=by
    apply ((F.const_mul 3).div x sp.ne').congr_deriv
    field_simp [sp.ne'] <;> ring
  have J:=(((U.thirdVRR t s sp).const_mul 2).add
      (R.fun_mul (U.secondVR t s sp))).add
      (F.fun_mul (U.thirdRRR t s sp))
  have K:=J.add ((D.add G).fun_mul (U.secondRR t s sp))
  apply K.congr_deriv
  change _=2*U.dvrr t s+3/s*U.dvr t s-3/s^2*U.dv t s+
    f s*U.drrr t s+(2*d s+3*f s/s)*U.drr t s+
    (dd s+3*d s/s-3*f s/s^2)*U.dr t s
  simp only [Pi.add_apply]
  ring

theorem second_charge_driven {L H a:ℝ}{U:ScalarJet}
    (Lp:0<L)(Hp:0<H)(ex:RN.extreme L H a)(s:solves L H a U)(t:ℝ):
    HasDerivAt (secondCharge H U)
      (-(8/H^2+24/L^2)*U.dr t H) t:=by
  have X:=RN.actual_extreme_horizon Lp Hp ex
  have E:waveJet L H a U t=ᶠ[𝓝 H](fun _=>0):=by
    filter_upwards [eventually_gt_nhds Hp] with y yp
    exact solution_waveJet s t yp
  have W:=(actual_wave_radial_jet L H a U t Hp).deriv
  rw [E.deriv_eq,deriv_const,X.1,X.2.1,X.2.2] at W
  simp at W
  have J:=(((U.thirdRRV t H).const_mul 2).add
      ((U.secondRV t H).const_mul (3/H))).sub ((U.firstV t H).const_mul (3/H^2))
  apply J.congr_deriv
  linarith

#print axioms horizon_charge_jet
#print axioms horizon_charge_conserved
#print axioms actual_wave_radial_jet
#print axioms second_charge_driven
end AdS5CFT4.Moduli.Global.RN.Aretakis
