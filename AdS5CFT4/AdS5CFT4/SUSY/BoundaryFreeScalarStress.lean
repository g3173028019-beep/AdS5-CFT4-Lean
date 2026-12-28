import AdS5CFT4.SUSY.BoundaryFreeTangential
/-! Canonical free improved scalar displacement at the physical
planar boundary. Source 1709.07431 Eq.(25), standard flat
ξ=1/6 from original SYM scalar improvement. Pure separated
Gaussian Wick rule is input; actual derivative kernels and
all factors in these Wick contractions are derived. -/
noncomputable section
open Real BigOperators
namespace AdS5CFT4.SUSY.BoundaryFree
def tangentSquare(g:Fin 3→ℝ):ℝ:=∑i:Fin 3,(g i)^2
def normalStress(f dn:ℝ)(g:Fin 3→ℝ)(lap:ℝ):ℝ:=
 dn^2/2-tangentSquare g/2+(2*tangentSquare g+2*f*lap)/6
lemma actual_D_stress(dn lap:ℝ):normalStress 0 dn 0 lap=dn^2/2:=by simp [normalStress,tangentSquare]
lemma actual_N_stress(f lap:ℝ)(g:Fin 3→ℝ):
 normalStress f 0 g lap= -tangentSquare g/6+f*lap/3:=by unfold normalStress;ring
def axis(r:ℝ):Fin 3→ℝ:=![r,0,0]
lemma axis_norm(r:ℝ):norm3 (axis r)=r^2:=by simp [norm3,axis,Fin.sum_univ_three]
def wickBB(q:Fin 3→ℝ):ℝ:=2*∑i:Fin 3,∑j:Fin 3,(gHess q i j)^2
def wickBC(q:Fin 3→ℝ):ℝ:=2*∑i:Fin 3,gGrad q i*gLapGrad q i
def wickCC(q:Fin 3→ℝ):ℝ:=gN q*gLapLap q+gLap q^2
lemma actual_BB(r:ℝ)(h:r≠0):wickBB (axis r)=352*c4^2/r^8:=by
 simp [wickBB,gHess,norm3,axis,Fin.sum_univ_three]
 field_simp [h] <;>ring
lemma actual_BC(r:ℝ)(h:r≠0):wickBC (axis r)=128*c4^2/r^8:=by
 simp [wickBC,gGrad,gLapGrad,norm3,axis,Fin.sum_univ_three]
 field_simp [h] <;>ring
lemma actual_CC(r:ℝ)(h:r≠0):wickCC (axis r)=112*c4^2/r^8:=by
 simp [wickCC,gN,gLapLap,gLap,axis_norm]
 field_simp [h] <;>ring
def wickD_N(q:Fin 3→ℝ):ℝ:=(-1/6:ℝ)^2*wickBB q+2*(-1/6)*(1/3)*wickBC q+(1/3:ℝ)^2*wickCC q
def wickD_D(d:ℝ):ℝ:=
 (1/2:ℝ)*(deriv (fun w=>deriv (fun z=>image (-1) d z w) 0) 0)^2
theorem actual_N_displacement {r:ℝ}(h:0<r):
 wickD_N (axis r)=1/(2*π^4*r^8):=by
 unfold wickD_N
 rw [actual_BB r h.ne',actual_BC r h.ne',actual_CC r h.ne']
 unfold c4
 field_simp [h.ne',Real.pi_ne_zero] <;>ring
theorem actual_D_displacement {r:ℝ}(h:0<r):
 wickD_D (r^2)=1/(2*π^4*r^8):=by
 unfold wickD_D
 rw [actual_boundary_D (sq_pos_of_pos h)]
 field_simp [h.ne',Real.pi_ne_zero] <;>ring
#print axioms actual_D_stress
#print axioms actual_N_stress
#print axioms actual_N_displacement
#print axioms actual_D_displacement
end AdS5CFT4.SUSY.BoundaryFree
