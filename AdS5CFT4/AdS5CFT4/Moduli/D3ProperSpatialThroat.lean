import AdS5CFT4.Moduli.D3ProperSpatialDensity
import AdS5CFT4.Moduli.D3MultiThroatScales
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
namespace AdS5CFT4.Moduli.Multi.SpatialVolume
open Real Filter Set MeasureTheory
open scoped Topology Interval

def radial6(r h:ℝ):ℝ:=r^5*density6 h
def radial9(r h:ℝ):ℝ:=r^5*density9 h
theorem actual_throat_radial6{K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)
  (sep:Function.Injective P)(y:D3Transverse)(yn:‖y‖=1):
 Tendsto (fun r:ℝ=>r*radial6 r (multiWarp h P Q (P j+r • y))) (𝓝[>]0) (𝓝 ((sqrt (Q j))^3)):=by
  have yz:y≠0:=by intro e;rw [e,norm_zero] at yn;norm_num at yn
  have L:Tendsto (fun r:ℝ=>localWarp h P Q j r y) (𝓝[>]0) (𝓝 (Q j)):=by
   simpa [yn] using localWarp_limit h P Q j sep y yz
  have C:Continuous (fun s:ℝ=>(sqrt s)^3):=by fun_prop
  apply (C.continuousAt.tendsto.comp L).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hr
  change (sqrt (localWarp h P Q j r y))^3=r*radial6 r (multiWarp h P Q (P j+r • y))
  rw [←actual_density6,localWarp,scale6 (show 0<r from hr)]
  unfold radial6
  ring
theorem actual_throat_radial9{K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)
  (sep:Function.Injective P)(qp:0<Q j)(y:D3Transverse)(yn:‖y‖=1):
 Tendsto (fun r:ℝ=>radial9 r (multiWarp h P Q (P j+r • y))/r^2) (𝓝[>]0) (𝓝 (sqrt ((sqrt (Q j))^3))) :=by
  have yz:y≠0:=by intro e;rw [e,norm_zero] at yn;norm_num at yn
  have L:Tendsto (fun r:ℝ=>localWarp h P Q j r y) (𝓝[>]0) (𝓝 (Q j)):=by
   simpa [yn] using localWarp_limit h P Q j sep y yz
  have C:Continuous (fun s:ℝ=>sqrt ((sqrt s)^3)):=by fun_prop
  apply (C.continuousAt.tendsto.comp L).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),L (Ioi_mem_nhds qp)] with r hr H
  have rp:0<r:=hr
  have a:0<localWarp h P Q j r y:=H
  have hp:0<multiWarp h P Q (P j+r • y):=pos_of_mul_pos_right a (by positivity : 0≤r^4)
  change sqrt ((sqrt (localWarp h P Q j r y))^3)=radial9 r (multiWarp h P Q (P j+r • y))/r^2
  rw [←actual_density9 a,localWarp,scale9 rp hp]
  unfold radial9
  field_simp [rp.ne'] <;>ring
theorem exact_radial6{r Q:ℝ}(rp:0<r):radial6 r (Q/r^4)=(sqrt Q)^3/r:=by
  have H:r^4*(Q/r^4)=Q:=by field_simp [rp.ne']
  have E:=scale6 (h:=Q/r^4) rp
  rw [H,actual_density6 Q] at E
  apply (eq_div_iff rp.ne').mpr
  unfold radial6
  calc _=r^6*density6 (Q/r^4):=by ring
       _=_:=E.symm
theorem exact_radial9{r Q:ℝ}(rp:0<r)(qp:0<Q):radial9 r (Q/r^4)=sqrt ((sqrt Q)^3)*r^2:=by
  have H:r^4*(Q/r^4)=Q:=by field_simp [rp.ne']
  have E:=scale9 (h:=Q/r^4) rp (div_pos qp (pow_pos rp _))
  rw [H,actual_density9 qp] at E
  unfold radial9
  calc _=(r^3*density9 (Q/r^4))*r^2:=by ring
       _=_:=by rw [←E]
theorem regulated_transverse_volume{ε R Q:ℝ}(ep:0<ε)(er:ε≤R):
  (∫r in ε..R,radial6 r (Q/r^4))=(sqrt Q)^3*log (R/ε):=by
  calc
   _=∫r in ε..R,(sqrt Q)^3*r⁻¹:=by
    apply intervalIntegral.integral_congr;intro r hr
    rw [uIcc_of_le er] at hr
    change radial6 r (Q/r^4)=(sqrt Q)^3*r⁻¹
    rw [exact_radial6 (ep.trans_le hr.1),div_eq_mul_inv]
   _=_:=by rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ep (ep.trans_le er)]
theorem regulated_full_spatial_volume{ε R Q:ℝ}(ep:0<ε)(er:ε≤R)(qp:0<Q):
  (∫r in ε..R,radial9 r (Q/r^4))=sqrt ((sqrt Q)^3)*(R^3-ε^3)/3:=by
  calc
   _=∫r in ε..R,sqrt ((sqrt Q)^3)*r^2:=by
    apply intervalIntegral.integral_congr;intro r hr
    rw [uIcc_of_le er] at hr
    exact exact_radial9 (ep.trans_le hr.1) qp
   _=_:=by rw [intervalIntegral.integral_const_mul,integral_pow];norm_num;ring
#print axioms actual_throat_radial6
#print axioms actual_throat_radial9
#print axioms regulated_transverse_volume
#print axioms regulated_full_spatial_volume
end AdS5CFT4.Moduli.Multi.SpatialVolume
