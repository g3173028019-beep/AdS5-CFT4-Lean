import AdS5CFT4.Moduli.SphereSTUEVHEnergy
/-! Brown--Henneaux and the semiclassical Cardy normalization
are physical formula inputs, in the selected pinching convention
used by de Boer et al. 1112.4664 eqs.(5.17)--(5.19).
They give the same entropy when BOTH charges and period carry their
correct scaling. This does not prove existence of a dual 2d CFT,
a decoupled sector, or validity of the microscopic Cardy regime. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUEVH
open Real
variable (P:Params)
def ell:ℝ:=sqrt (ellSq P)
def pinchedCentral(G3 e:ℝ):ℝ:=e*3*ell P/(2*G3)
def chiralExcitation(G3 e:ℝ):ℝ:=btzMass P G3 e*ell P/2
def cardy(G3 e:ℝ):ℝ:=4*Real.pi*sqrt (pinchedCentral P G3 e*chiralExcitation P G3 e/6)
theorem ellPos:0<ell P:=by unfold ell ellSq;positivity [Qpos P,cpos P]
theorem ellSquared:ell P^2=ellSq P:=sq_sqrt (by unfold ellSq;positivity [Qpos P,cpos P])
theorem cardy_entropy{G3 e:ℝ}(Gp:0<G3)(E:0<e):
    cardy P G3 e=btzEntropy P G3 e:=by
  have lp:=ellPos P
  have ls:=ellSquared P
  have R:0<Rcoord P P.h:=by unfold Rcoord;positivity [P.Lpos,P.hpos,Qpos P]
  have EL:0<ellSq P:=by unfold ellSq;positivity [Qpos P,cpos P]
  have H:pinchedCentral P G3 e*chiralExcitation P G3 e/6=(e*Rcoord P P.h/(8*G3))^2:=by
    unfold pinchedCentral chiralExcitation btzMass
    field_simp [Gp.ne',EL.ne']
    ring_nf
    rw [ls]
  unfold cardy btzEntropy pinchedPeriod
  rw [H,sqrt_sq (by positivity)]
  ring

theorem normalized_central{G10 G3 N e:ℝ}(A:0<G10)(B:0<G3)(Np:0<N)
    (red3:EHMatches P G10 G3)(flux:G10=Real.pi^4*P.L^8/(2*N^2)):
    pinchedCentral P G3 e=3*N^2*e*P.q*P.p/(P.L^4*sqrt (c P)):=by
  have Cp:=cpos P
  have Qp:=Qpos P
  have E:ell P=sqrt (Q P)/sqrt (c P):=by unfold ell ellSq; rw [sqrt_div Qp.le]
  have N3:=(newton_iff P A B).mp red3
  unfold pinchedCentral
  rw [N3,flux,E]
  field_simp [P.Lpos.ne',Qp.ne',(sqrt_pos.mpr Qp).ne',Np.ne',pi_ne_zero,(sqrt_pos.mpr Cp).ne']
  ring_nf
  rw [sq_sqrt Qp.le]
  -- Use the defining geometric mean without assuming equal charges.
  linear_combination e*(Qsq P)

#print axioms cardy_entropy
#print axioms normalized_central
end AdS5CFT4.Moduli.SphereSTUEVH
