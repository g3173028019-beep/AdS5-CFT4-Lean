import AdS5CFT4.Moduli.D3XRayKernel
import AdS5CFT4.Moduli.F1EndpointResponse
noncomputable section
namespace AdS5CFT4.Moduli.Multi.XRay
open Real Set Filter MeasureTheory Finset
open scoped Topology BigOperators Interval InnerProductSpace

def perp(u w:D3Transverse):D3Transverse:=w-(inner ℝ w u) • u
lemma perp_orth{u:D3Transverse}(un:‖u‖=1)(w:D3Transverse):inner ℝ (perp u w) u=0:=by
 unfold perp
 rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,un]
 ring
lemma perp_axis_shift{u:D3Transverse}(un:‖u‖=1)(w:D3Transverse)(c:ℝ):perp u (w+c • u)=perp u w:=by
 unfold perp
 rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,un]
 simp only [one_pow,mul_one,add_smul]
 abel
lemma true_line_sq{u:D3Transverse}(un:‖u‖=1)(w:D3Transverse)(t:ℝ):
 ‖w+t • u‖^2=(t+inner ℝ w u)^2+‖perp u w‖^2:=by
 have E:w+t • u=perp u w+(t+inner ℝ w u) • u:=by unfold perp;rw [add_smul];abel
 rw [E,norm_add_sq_real,norm_smul,real_inner_smul_right,perp_orth un w,un,mul_one,Real.norm_eq_abs,sq_abs]
 ring

def lineExcess{N:ℕ}(h:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(x u:D3Transverse)(t:ℝ):ℝ:=
 multiWarp h P Q (x+t • u)-h
def projectedPotential{N:ℕ}(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(x u:D3Transverse):ℝ:=∑j:Fin N,Q j*(π/(2*‖perp u (x-P j)‖^3))
lemma line_kernel_sum{N:ℕ}(h:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(x u:D3Transverse)(un:‖u‖=1)(t:ℝ):
 lineExcess h P Q x u t=∑j:Fin N,Q j*lineKernel ‖perp u (x-P j)‖ (inner ℝ (x-P j) u) t:=by
 unfold lineExcess multiWarp
 rw [add_sub_cancel_left]
 apply sum_congr rfl;intro j _
 have E:x+t • u-P j=(x-P j)+t • u:=by abel
 rw [E]
 change Q j / ‖x-P j+t • u‖^(2*2:ℕ)=_
 rw [pow_mul,true_line_sq un]
 unfold lineKernel
 ring
theorem actual_xray{N:ℕ}(h:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(x u:D3Transverse)(un:‖u‖=1)
 (reg:∀j,perp u (x-P j)≠0):Integrable (lineExcess h P Q x u) ∧ (∫t:ℝ,lineExcess h P Q x u t)=projectedPotential P Q x u:=by
 have J(j:Fin N):=actual_line_integral (norm_pos_iff.mpr (reg j)) (inner ℝ (x-P j) u)
 have E:lineExcess h P Q x u=fun t=>∑j:Fin N,Q j*lineKernel ‖perp u (x-P j)‖ (inner ℝ (x-P j) u) t:=funext (line_kernel_sum h P Q x u un)
 rw [E]
 refine ⟨integrable_finsetSum univ (fun j _=>(J j).1.const_mul _),?_⟩
 rw [integral_finsetSum univ (fun j _=>(J j).1.const_mul _)]
 unfold projectedPotential
 apply sum_congr rfl;intro j _
 rw [integral_const_mul,(J j).2]
theorem projected_axis_blind{N:ℕ}(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(x u:D3Transverse)(un:‖u‖=1)(c:Fin N→ℝ):
 projectedPotential (fun j=>P j+c j • u) Q x u=projectedPotential P Q x u:=by
 unfold projectedPotential
 apply sum_congr rfl;intro j _
 rw [show x-(P j+c j • u)=(x-P j)+(-c j) • u by rw [neg_smul];abel,perp_axis_shift un]
theorem actual_segment_readout{N:ℕ}(h:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(x u:D3Transverse)(un:‖u‖=1){R:ℝ}(Rp:0<R):
 ‖(2*R) • u‖*F1Endpoint.warpIntegral (F1Endpoint.lineWarp h P Q (x-R • u) ((2*R) • u))=
   ∫t in -R..R,multiWarp h P Q (x+t • u):=by
 unfold F1Endpoint.warpIntegral F1Endpoint.lineWarp
 rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity:0<2*R),un,mul_one]
 have E(t:ℝ):x-R • u+t • ((2*R) • u)=x+(2*R*t+(-R)) • u:=by
  rw [smul_smul,add_smul,neg_smul,mul_comm t];abel
 simp_rw [E]
 have J:=intervalIntegral.smul_integral_comp_mul_add (f:=fun t:ℝ=>multiWarp h P Q (x+t • u)) (a:=0) (b:=1) (2*R) (-R)
 simpa [smul_eq_mul,show 2*R+ -R=R by ring] using J

def cutInertia{N:ℕ}(α h:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(x u:D3Transverse)(R:ℝ):ℝ:=
 (stringTension α/2)*∫t in -R..R,lineExcess h P Q x u t
theorem actual_xray_inertia_limit{N:ℕ}(α h:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(x u:D3Transverse)(un:‖u‖=1)
 (reg:∀j,perp u (x-P j)≠0):Tendsto (cutInertia α h P Q x u) atTop (𝓝 ((stringTension α/2)*projectedPotential P Q x u)):=by
 obtain ⟨I,E⟩:=actual_xray h P Q x u un reg
 have J:=intervalIntegral_tendsto_integral I tendsto_neg_atTop_atBot tendsto_id
 rw [E] at J
 exact J.const_mul _
#print axioms actual_xray
#print axioms projected_axis_blind
#print axioms actual_segment_readout
#print axioms actual_xray_inertia_limit
end AdS5CFT4.Moduli.Multi.XRay
