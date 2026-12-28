import AdS5CFT4.Moduli.D3ElectricAnnulusGeometry
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! True fixed-domain first variation of the circular NG action.
The two endpoint radii are free. The compact derivative majorant proves
differentiation of the actual interval integral, not just a formal
Euler expression for a prescribed profile. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS5CFT4.Moduli.ElectricAnnulus
def coeffρ(p:ℝ):ℝ:=sqrt (1+p^2)
def coeffp(ρ p:ℝ):ℝ:=ρ*p/sqrt (1+p^2)
def densityJet(ρ p η v:ℝ):ℝ:=coeffρ p*η+coeffp ρ p*v
theorem actual_density_jet(ρ p η v ε:ℝ):
 HasDerivAt (fun e=>areaDensity (ρ+e*η) (p+e*v))
    (densityJet (ρ+ε*η) (p+ε*v) η v) ε:=by
 have A:HasDerivAt (fun e:ℝ=>ρ+e*η) η ε:=by
  simpa using ((hasDerivAt_id ε).mul_const η).const_add ρ
 have B:HasDerivAt (fun e:ℝ=>p+e*v) v ε:=by
  simpa using ((hasDerivAt_id ε).mul_const v).const_add p
 have C:=Real.hasDerivAt_sqrt (by positivity :1+(p+ε*v)^2≠0)
 have D:=C.scomp ε ((B.fun_pow 2).const_add 1)
 apply (A.fun_mul D).congr_deriv
 unfold densityJet coeffρ coeffp
 simp only [Function.comp_apply,Nat.reduceSub,Nat.cast_ofNat,pow_one,smul_eq_mul]
 field_simp [(sqrt_pos.mpr (by positivity:0<1+(p+ε*v)^2)).ne']
lemma compact_integral_jet(F DF:ℝ→ℝ→ℝ)
 (hF:Continuous (fun p:ℝ×ℝ=>F p.1 p.2))(hDF:Continuous (fun p:ℝ×ℝ=>DF p.1 p.2))
 (H:∀x y,HasDerivAt (fun s=>F s y) (DF x y) x){a b x:ℝ}(ab:a≤b):
 HasDerivAt (fun z=>∫y in a..b,F z y) (∫y in a..b,DF x y) x:=by
 obtain ⟨M,HM⟩:BddAbove ((fun p:ℝ×ℝ=>‖DF p.1 p.2‖) '' (Icc (x-1) (x+1)×ˢ Icc a b)):=
    (isCompact_Icc.prod isCompact_Icc).bddAbove_image hDF.norm.continuousOn
 have fcont(z:ℝ):Continuous (F z):=hF.comp (continuous_const.prodMk continuous_id)
 have dcont(z:ℝ):Continuous (DF z):=hDF.comp (continuous_const.prodMk continuous_id)
 apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=DF) (bound:=fun _=>M) (s:=Ioo (x-1) (x+1))
    (Ioo_mem_nhds (by linarith) (by linarith)) _ _ _ _ _ _).2
 · exact Eventually.of_forall fun z=>(fcont z).aestronglyMeasurable
 · exact (fcont x).intervalIntegrable _ _
 · exact (dcont x).aestronglyMeasurable
 · filter_upwards with y
   intro hy z hz
   rw [uIoc_of_le ab] at hy
   exact HM (mem_image_of_mem _ (show (z,y)∈Icc (x-1) (x+1)×ˢ Icc a b from
      ⟨⟨hz.1.le,hz.2.le⟩,⟨hy.1.le,hy.2⟩⟩))
 · exact intervalIntegrable_const
 · exact Eventually.of_forall fun y _ z _=>H z y
def action(T d E0 E1:ℝ)(ρ p:ℝ→ℝ):ℝ:=
 2*π*T*(∫y in 0..d,areaDensity (ρ y) (p y))+
 π*E0*(ρ 0)^2-π*E1*(ρ d)^2
def firstVariation(T d E0 E1:ℝ)(ρ p η v:ℝ→ℝ):ℝ:=
 2*π*T*(∫y in 0..d,densityJet (ρ y) (p y) (η y) (v y))+
 2*π*E0*ρ 0*η 0-2*π*E1*ρ d*η d
theorem actual_action_first_variation(T d E0 E1:ℝ)(hd:0≤d)(ρ p η v:ℝ→ℝ)
 (hρ:Continuous ρ)(hp:Continuous p)(hη:Continuous η)(hv:Continuous v):
 HasDerivAt
  (fun e=>action T d E0 E1 (fun y=>ρ y+e*η y) (fun y=>p y+e*v y))
  (firstVariation T d E0 E1 ρ p η v) 0:=by
 let F(e y:ℝ):ℝ:=areaDensity (ρ y+e*η y) (p y+e*v y)
 let DF(e y:ℝ):ℝ:=densityJet (ρ y+e*η y) (p y+e*v y) (η y) (v y)
 have CF:Continuous (fun z:ℝ×ℝ=>F z.1 z.2):=by unfold F areaDensity;fun_prop
 have CD:Continuous (fun z:ℝ×ℝ=>DF z.1 z.2):=by
  let P (z:ℝ×ℝ):ℝ:=p z.2+z.1*v z.2
  let R (z:ℝ×ℝ):ℝ:=ρ z.2+z.1*η z.2
  let S (z:ℝ×ℝ):ℝ:=sqrt (1+P z^2)
  have CP:Continuous P:=by unfold P;fun_prop
  have CR:Continuous R:=by unfold R;fun_prop
  have CS:Continuous S:=by unfold S;fun_prop
  have NZ:∀z,S z≠0:=by intro z;unfold S;positivity
  change Continuous (fun z=>S z*η z.2+R z*P z/S z*v z.2)
  exact (CS.mul (hη.comp continuous_snd)).add (((CR.mul CP).div CS NZ).mul (hv.comp continuous_snd))
 have J:=compact_integral_jet F DF CF CD (fun x y=>actual_density_jet _ _ _ _ _) hd (x:=0)
 have A(y:ℝ):HasDerivAt (fun e:ℝ=>ρ y+e*η y) (η y) 0:=by
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (η y)).const_add (ρ y)
 unfold action firstVariation
 apply (((J.const_mul (2*π*T)).add (((A 0).fun_pow 2).const_mul (π*E0))).sub
        (((A d).fun_pow 2).const_mul (π*E1))).congr_deriv
 simp [DF]
 ring
#print axioms actual_density_jet
#print axioms compact_integral_jet
#print axioms actual_action_first_variation
end AdS5CFT4.Moduli.ElectricAnnulus
