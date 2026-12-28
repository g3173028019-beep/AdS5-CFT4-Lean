import AdS5CFT4.SUSY.CoulombMassiveSupercharges
import AdS5CFT4.SUSY.TensorTorusCliffordPolarization
/-! Physical conservation on four ordered external
Coulomb-branch roots. The auxiliary two components of
the six-momentum are signed central charges, with
u_i=v_H(color_i)−v_H(color_{i+1}) along one common
Hermitian scalar vev and v_i=0. Actual cyclic adjoint
root orientation telescopes; unlike a same-sign choice
of all four masses it is compatible with central
charge conservation. All ordinary momenta outgoing.
-/ 
noncomputable section
open Matrix Finset BigOperators
namespace AdS5CFT4.SUSY.CoulombHelicity
open AdS5CFT4.SUSY.TensorSpin

def total6(p:Fin 4→Momentum6):Momentum6:=
 ⟨⟨∑i,(p i).p.E,∑i,(p i).p.x,∑i,(p i).p.y,∑i,(p i).p.z⟩,
  ∑i,(p i).u,∑i,(p i).v⟩
def zero6:Momentum6:=⟨⟨0,0,0,0⟩,0,0⟩
def conserved4(p:Fin 4→FourMomentum):Prop:=
 (∑i,(p i).E)=0∧(∑i,(p i).x)=0∧(∑i,(p i).y)=0∧(∑i,(p i).z)=0
theorem actual_total_chiral(p:Fin 4→Momentum6):
 chiralMomentum p 0=z6 (total6 p):=by
 ext a b;fin_cases a <;>fin_cases b <;>
 simp [chiralMomentum,total6,z6,skew,eta,etaBar,pauli,Fin.sum_univ_four] <;>ring
theorem actual_total_dual(p:Fin 4→Momentum6):
 chiralMomentum p 1=dual (z6 (total6 p)):=by
 ext a b;fin_cases a <;>fin_cases b <;>
 simp [chiralMomentum,total6,z6,skew,eta,etaBar,dual,pauli,Fin.sum_univ_four] <;>ring
theorem actual_zero_brackets(p:Fin 4→Momentum6)(H:total6 p=zero6)(s:Fin 2):
 chiralMomentum p s=0:=by
 fin_cases s
 · change chiralMomentum p 0=0
   rw [actual_total_chiral,H]
   ext a b;fin_cases a <;>fin_cases b <;>norm_num [zero6,z6,skew,eta,etaBar,pauli]
 · change chiralMomentum p 1=0
   rw [actual_total_dual,H]
   ext a b;fin_cases a <;>fin_cases b <;>norm_num [zero6,dual,z6,skew,eta,etaBar,pauli]
variable {N:ℕ}
def rootCharge(v:Fin N→ℝ)(colors:Fin 4→Fin N)(i:Fin 4):ℝ:=
 v (colors i)-v (colors (i+1))
def rootMomentum(v:Fin N→ℝ)(colors:Fin 4→Fin N)(p:Fin 4→FourMomentum)(i:Fin 4):Momentum6:=
 ⟨p i,rootCharge v colors i,0⟩
theorem actual_root_charge_conservation(v:Fin N→ℝ)(colors:Fin 4→Fin N):
 ∑i:Fin 4,rootCharge v colors i=0:=by
 simp [rootCharge,Fin.sum_univ_four] <;>ring
theorem actual_root_momentum_conservation(v:Fin N→ℝ)(colors:Fin 4→Fin N)
 (p:Fin 4→FourMomentum)(H:conserved4 p):total6 (rootMomentum v colors p)=zero6:=by
 rcases H with ⟨A,B,C,D⟩
 have R:=actual_root_charge_conservation v colors
 unfold total6 rootMomentum zero6
 simp [A,B,C,D,R]
theorem actual_all_frames(v:Fin N→ℝ)(colors:Fin 4→Fin N)(p:Fin 4→FourMomentum)
 (H:∀i,rootCharge v colors i≠0)(N0:∀i,sq6 (rootMomentum v colors p i)=0):
 ∃L:Frames 4,framesPhysical L (rootMomentum v colors p):=by
 have h(i:Fin 4):eta (rootMomentum v colors p i)≠0:=by
  simp [eta,rootMomentum,H i]
 choose L T E F using fun i=>actual_two_frames (rootMomentum v colors p i) (h i) (N0 i)
 exact ⟨fun s i=>if s=0 then L i else T i,fun i=>by simp [E i,F i]⟩
#print axioms actual_total_chiral
#print axioms actual_zero_brackets
#print axioms actual_root_momentum_conservation
#print axioms actual_all_frames
end AdS5CFT4.SUSY.CoulombHelicity
