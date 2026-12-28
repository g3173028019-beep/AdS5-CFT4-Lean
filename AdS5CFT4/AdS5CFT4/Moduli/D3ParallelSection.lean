import AdS5CFT4.Moduli.D3TwoCenterTidalTensor
import AdS5CFT4.Moduli.D3MulticenterJet
/-! Actual worldvolume spatial sectional curvature in the original
Cartesian D3 warp metric. The two external parallel derivatives
of the connection vanish identically; neither a round throat
nor a stationary saddle is assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.Warp
open Real Filter Ix Finset
open scoped Topology
def orthParallelSection(A:D3Transverse→ℝ)(y:D3Transverse):ℝ:=
  (exp (A y))^4*metric (A y) (.p 1) (.p 1)*
    cartRiemann A y (.p 1) (.p 2) (.p 1) (.p 2)

theorem parallel_Riemann {A:D3Transverse→ℝ}{y:D3Transverse}{u:Der}
    (h:∀a,HasDerivAt (fun s:ℝ=>A (y+s • transverseAxis a)) (u a) 0):
    cartRiemann A y (.p 1) (.p 2) (.p 1) (.p 2)=
      -exp (-4*A y)*norm2 u:=by
  unfold cartRiemann
  simp only [coordD,connection_components h,tot,Γ,kd,ηm,η]
  norm_num
  unfold norm2
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  ring

theorem parallel_orth_section {A:D3Transverse→ℝ}{y:D3Transverse}{u:Der}
    (h:∀a,HasDerivAt (fun s:ℝ=>A (y+s • transverseAxis a)) (u a) 0):
    orthParallelSection A y= -exp (-2*A y)*norm2 u:=by
  rw [orthParallelSection,parallel_Riemann h,metric,ηm,η]
  norm_num
  have E:exp (A y)^4*exp (-(2*A y))*exp (-(4*A y))=exp (-(2*A y)):=by
    rw [←exp_nat_mul,←exp_add,←exp_add];congr 1;norm_num <;>ring
  rw [←mul_assoc,E]

end AdS5CFT4.Moduli.Warp
namespace AdS5CFT4.Moduli.Multi
open Warp Real Filter Set Finset
open scoped Topology
def parallelSection {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(y:D3Transverse):ℝ:=
  orthParallelSection (warpA h P Q) y

theorem actual_parallel_section {K:ℕ}(hk:0<K){h:ℝ}(hp:0≤h)
    (P:Fin K→D3Transverse)(Q:Fin K→ℝ)(qp:∀j,0<Q j)(y:D3Transverse)(hy:y∉range P):
    parallelSection h P Q y= -(norm2 (grad P Q y))/(16*(multiWarp h P Q y)^2*sqrt (multiWarp h P Q y)):=by
  have H:=multiWarp_positive hk hp P Q qp y hy
  rw [parallelSection,parallel_orth_section (log_jet h P Q y (fun j e=>hy ⟨j,e.symm⟩) H),
    (log_radius_powers h P Q H).2.1]
  have E:norm2 (warpD h P Q y)=norm2 (grad P Q y)/(16*(multiWarp h P Q y)^2):=by
    unfold norm2 warpD
    rw [sum_div]
    apply sum_congr rfl;intro j _
    field_simp [H.ne'];ring
  rw [E]
  field_simp [H.ne',(sqrt_pos.mpr H).ne']

#print axioms Warp.parallel_Riemann
#print axioms Warp.parallel_orth_section
#print axioms actual_parallel_section
end AdS5CFT4.Moduli.Multi
