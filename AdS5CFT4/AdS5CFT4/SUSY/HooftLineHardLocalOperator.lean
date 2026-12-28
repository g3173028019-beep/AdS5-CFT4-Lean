import AdS5CFT4.SUSY.HooftLineHardPolarized
/-! Actual local monopole angular operator in the selected
helicity component frame. The physical vector seeds coincide
with the separated polynomial modes only on the true polar
patch. Prove the differential operator is genuinely local before
transferring their explicit readout. -/
noncomputable section
open Filter Matrix
open scoped Topology
namespace AdS5CFT4.SUSY.HooftLine
theorem hardL2_local(p:ℤ)(f g:ℝ→ℝ→ℂ){u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ)
 (E:∀x,0<x→x<1→∀v,f x v=g x v):
 hardL2 p f u φ=hardL2 p g u φ:=by
 have G:f u=g u:=funext (E u hu hv)
 have N:∀x:ℝ,0<x→x<1→deriv (fun y=>f y φ) x=deriv (fun y=>g y φ) x:=by
  intro x h k
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [isOpen_Ioo.mem_nhds (show x∈Set.Ioo (0:ℝ) 1 from ⟨h,k⟩)] with y hy
  exact E y hy.1 hy.2 φ
 have D:deriv (fun x=>(w x:ℂ)*deriv (fun y=>f y φ) x) u=
  deriv (fun x=>(w x:ℂ)*deriv (fun y=>g y φ) x) u:=by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [isOpen_Ioo.mem_nhds (show u∈Set.Ioo (0:ℝ) 1 from ⟨hu,hv⟩)] with x hx
  rw [N x hx.1 hx.2]
 unfold hardL2
 rw [D,G]
def radH(u φ:ℝ):Fin 3→ℂ:=helicity (radVector u φ)
def gradH(u φ:ℝ):Fin 3→ℂ:=helicity (gradVector u φ)
def radialPoly(i:Fin 3):ℝ→ℝ→ℂ:=
 if i=0 then fullLin 1 1 2 (-2) else if i=1 then fullLin 1 (-1) 2 0 else fullLin 1 0 1 (-2)
def gradientPoly(i:Fin 3):ℝ→ℝ→ℂ:=
 if i=0 then fullLin 1 1 0 1 else if i=1 then fullLin 1 (-1) (-1) 0 else fullLin 1 0 0 1
lemma radH_read {u:ℝ}(h:0<u)(k:u<1)(φ:ℝ)(i:Fin 3):radH u φ i=radialPoly i u φ:=by
 unfold radH radialPoly
 rw [actual_radial_helicity h k]
 fin_cases i <;>simp
lemma gradH_read {u:ℝ}(h:0<u)(k:u<1)(φ:ℝ)(i:Fin 3):gradH u φ i=gradientPoly i u φ:=by
 unfold gradH gradientPoly
 rw [actual_grad_helicity h k]
 fin_cases i <;>simp
theorem actual_radial_L2 {u:ℝ}(h:0<u)(k:u<1)(φ:ℝ)(i:Fin 3):
 hardL2 1 (fun x y=>radH x y i) u φ=(11/4:ℂ)*radH u φ i-2*gradH u φ i:=by
 rw [hardL2_local 1 _ (radialPoly i) h k φ (fun x hx hk v=>radH_read hx hk v i),
  radH_read h k φ i,gradH_read h k φ i]
 fin_cases i <;>simp [radialPoly,gradientPoly]
 all_goals rw [actual_lin_L2 _ _ _ _ h k]
 all_goals norm_num [linShift,fullLin,linEnv,shell,a,b]
 all_goals push_cast
 all_goals ring
theorem actual_gradient_L2 {u:ℝ}(h:0<u)(k:u<1)(φ:ℝ)(i:Fin 3):
 hardL2 1 (fun x y=>gradH x y i) u φ=(7/4:ℂ)*gradH u φ i-radH u φ i:=by
 rw [hardL2_local 1 _ (gradientPoly i) h k φ (fun x hx hk v=>gradH_read hx hk v i),
  radH_read h k φ i,gradH_read h k φ i]
 fin_cases i <;>simp [radialPoly,gradientPoly]
 all_goals rw [actual_lin_L2 _ _ _ _ h k]
 all_goals norm_num [linShift,fullLin,linEnv,shell,a,b]
 all_goals push_cast
 all_goals ring
theorem actual_lowest_L2 {u:ℝ}(h:0<u)(k:u<1)(φ:ℝ):
 hardL2 1 (fun x _=>(lowest x:ℂ)) u φ=(3/4:ℂ)*(lowest u:ℂ):=by
 have E:(fun x (_:ℝ)=>(lowest x:ℂ))=fullLin 1 0 1 0:=by
  funext x v
  simp [fullLin,linEnv,lowest_envelope,phase_zero]
 rw [E,actual_lin_L2 _ _ _ _ h k]
 norm_num [linShift,shell,a,b,lowest_envelope,phase_zero]
 push_cast;ring
#print axioms hardL2_local
#print axioms actual_radial_L2
#print axioms actual_gradient_L2
#print axioms actual_lowest_L2
end AdS5CFT4.SUSY.HooftLine
