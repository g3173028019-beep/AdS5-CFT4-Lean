import AdS5CFT4.Moduli.CoulombScalarPhotonAction
/-! Actual tree scalar Compton kinematics in Lorentz signature −+++.
The reduced original action has a canonical massive scalar and
Cartan photon, whose cubic and contact coefficients are checked
separately with actual Fourier jets. Standard tree Feynman rules
(−i times our chosen real stripped amplitude) give the two massive
propagators and seagull. No loop or all-operator quantum claim. -/
noncomputable section
namespace AdS5CFT4.Moduli.ScalarPhoton
open Real Finset
open scoped BigOperators

abbrev V4:=Fin 4→ℝ
def eta(μ:Fin 4):ℝ:=if μ=0 then -1 else 1
def mdot(p q:V4):ℝ:=∑μ:Fin 4,eta μ*p μ*q μ

theorem dot_symm(p q:V4):mdot p q=mdot q p:=by unfold mdot;apply sum_congr rfl;intro μ _;ring
theorem dot_add_left(p q v:V4):mdot (p+q) v=mdot p v+mdot q v:=by
  simp [mdot,Pi.add_apply,mul_add,add_mul,sum_add_distrib]
theorem dot_sub_left(p q v:V4):mdot (p-q) v=mdot p v-mdot q v:=by
  simp [mdot,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib]
theorem dot_add_right(p q v:V4):mdot v (p+q)=mdot v p+mdot v q:=by
  rw [dot_symm v _,dot_add_left,dot_symm p v,dot_symm q v]
theorem dot_sub_right(p q v:V4):mdot v (p-q)=mdot v p-mdot v q:=by
  rw [dot_symm v _,dot_sub_left,dot_symm p v,dot_symm q v]
theorem dot_zero_left(p:V4):mdot 0 p=0:=by simp [mdot]

def sDen(M:ℝ)(p k:V4):ℝ:=mdot (p+k) (p+k)+M^2
def uDen(M:ℝ)(p k':V4):ℝ:=mdot (p-k') (p-k')+M^2

structure PhysicalCompton(M:ℝ)(p p' k k':V4):Prop where
  incomingMass:mdot p p= -M^2
  outgoingMass:mdot p' p'= -M^2
  photonIn:mdot k k=0
  photonOut:mdot k' k'=0
  conserved:p+k=p'+k'
  sNonzero:sDen M p k≠0
  uNonzero:uDen M p k'≠0

theorem s_propagator_in {M:ℝ}{p p' k k':V4}(h:PhysicalCompton M p p' k k'):
    sDen M p k=mdot (p+p+k) k:=by
  unfold sDen
  simp only [dot_add_left,dot_add_right,h.incomingMass,h.photonIn,dot_symm k p]
  ring

theorem s_propagator_out {M:ℝ}{p p' k k':V4}(h:PhysicalCompton M p p' k k'):
    sDen M p k=mdot (p'+p'+k') k':=by
  unfold sDen
  rw [h.conserved]
  simp only [dot_add_left,dot_add_right,h.outgoingMass,h.photonOut,dot_symm k' p']
  ring

theorem u_propagator_in {M:ℝ}{p p' k k':V4}(h:PhysicalCompton M p p' k k'):
    uDen M p k'= -mdot (p+p-k') k':=by
  unfold uDen
  simp only [dot_sub_left,dot_sub_right,dot_add_left,h.incomingMass,h.photonOut,dot_symm k' p]
  ring

theorem u_propagator_out {M:ℝ}{p p' k k':V4}(h:PhysicalCompton M p p' k k'):
    uDen M p k'= -mdot (p'+p'-k) k:=by
  have eq:p-k'=p'-k:=by
    have E:=h.conserved
    calc
      p-k'=p+k-(k+k'):=by abel
      _=p'+k'-(k+k'):=by rw [E]
      _=p'-k:=by abel
  unfold uDen
  rw [eq]
  simp only [dot_sub_left,dot_sub_right,dot_add_left,h.outgoingMass,h.photonIn,dot_symm k p']
  ring

/-- Our overall real stripped sign corresponds to removing −i from
the true tree rule. The relative signs are fixed by the actual
scalar inverse kinetic operator and the cubic/contact vertices. -/
def comptonAmplitude(e M:ℝ)(p p' k k' ε ε':V4):ℝ:=e^2*(
    2*mdot ε ε'-
      mdot (p+p+k) ε*mdot (p'+p'+k') ε'/sDen M p k-
      mdot (p+p-k') ε'*mdot (p'+p'-k) ε/uDen M p k')

theorem true_incoming_Ward {M:ℝ}{p p' k k':V4}(h:PhysicalCompton M p p' k k')(e:ℝ)(ε':V4):
    comptonAmplitude e M p p' k k' k ε'=0:=by
  unfold comptonAmplitude
  rw [←s_propagator_in h,show mdot (p'+p'-k) k= -uDen M p k' by rw [u_propagator_out h,neg_neg]]
  have E:mdot p ε'+mdot k ε'=mdot p' ε'+mdot k' ε':=by
    simpa only [dot_add_left] using congrArg (fun q=>mdot q ε') h.conserved
  simp only [dot_add_left,dot_sub_left]
  field_simp [h.sNonzero,h.uNonzero]
  linear_combination (2*e^2)*E

theorem true_outgoing_Ward {M:ℝ}{p p' k k':V4}(h:PhysicalCompton M p p' k k')(e:ℝ)(ε:V4):
    comptonAmplitude e M p p' k k' ε k'=0:=by
  unfold comptonAmplitude
  rw [←s_propagator_out h,show mdot (p+p-k') k'= -uDen M p k' by rw [u_propagator_in h,neg_neg]]
  have E:mdot p ε+mdot k ε=mdot p' ε+mdot k' ε:=by
    simpa only [dot_add_left] using congrArg (fun q=>mdot q ε) h.conserved
  rw [dot_symm ε k']
  simp only [dot_add_left,dot_sub_left]
  field_simp [h.sNonzero,h.uNonzero]
  linear_combination (-2*e^2)*E
#print axioms s_propagator_in
#print axioms u_propagator_out
#print axioms true_incoming_Ward
#print axioms true_outgoing_Ward
end AdS5CFT4.Moduli.ScalarPhoton
