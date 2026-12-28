import AdS5CFT4.Gauge.RNDiracDGR
/-! Direct interface between the original RN near-horizon tensor
and the actual frame used in the Dirac derivation. The index order
change is explicit (EF throat v,r,x_i to Poincare z,x_i,t).
This is an exact pullback of the independently checked extremal
throat, not a chosen flat-space Clifford tensor alone. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNDirac
open Real AdS5CFT4.Moduli.Charge
def spatial(i:Fin 3):Ix:=⟨i.val+1,by omega⟩
theorem original_throat_frame {L H z:ℝ}(lp:0<L)(hp:0<H)(zp:0<z)(a:ℝ)(v w:Ix→ℝ):
    throatPair L H (ellSq L/z) (poincareVel L z (v 4) (v 0) (fun i=>v (spatial i)))
      (poincareVel L z (w 4) (w 0) (fun i=>w (spatial i)))=
      ∑i:Ix,∑j:Ix,v i*induced (radiusIR L) (H/L) z i j*w j:=by
  rw [(throat_Poincare_and_gauge lp hp zp a (v 4) (v 0) (w 4) (w 0) _ _).1,
    physical_pair,(throat_scale lp).2]
  norm_num [Fin.sum_univ_three,spatial]
theorem original_gauge_dictionary {L H z:ℝ}(lp:0<L)(hp:0<H)(zp:0<z)(a dt dz:ℝ):
    (2*a/(L*H^3))*(ellSq L/z)*(dt-dz)+
      deriv (fun u=>eIR L H a*Real.log u) z*dz=gaugeOne (eIR L H a) z 4*dt ∧
    HasDerivAt (fun u=>gaugeOne (eIR L H a) u 4) (-(eIR L H a)/z^2) z ∧
    invViel (radiusIR L) (H/L) z 0 0*invViel (radiusIR L) (H/L) z 4 4*
      (-(eIR L H a)/z^2)=physicalF (eIR L H a) (radiusIR L) 0 4:=by
  have E:=actual_electric_frame (throat_scale lp).1 zp (eIR L H a)
  refine ⟨?_,?_,?_⟩
  · simpa [gaugeOne] using (throat_Poincare_and_gauge lp hp zp a dt dz 0 0 (0:Fin 3→ℝ) 0).2
  · simpa [gaugeOne] using E.1
  · simpa [invViel,scale,physicalF] using E.2
#print axioms original_throat_frame
#print axioms original_gauge_dictionary
end AdS5CFT4.Gauge.RNDirac
