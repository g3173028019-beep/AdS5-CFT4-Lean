import AdS5CFT4.Protected.SingleParticleQuadraticGround
import AdS5CFT4.Protected.Mixed2244FreeTensor

/-! General 22pp free tensor coefficients for the true finite-rank
single-particle long operator, 3≤p≤N. The six Wick edge structures
are fixed by the four integer degree sums, and the three measured
non-disconnected edge families already have actual original Gaussian
derivative identities. The maximal crossed term now genuinely
vanishes for every supported SPO, not just the computed p=4 example.
Only free Wick coefficients are assembled; no second interacting Ward
condition, all-coupling coefficient, or complex bulk inversion is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open AdS5CFT4.Protected.SingleParticle (projectedSingle projected_center_ground projected_homogeneous projected_single_nonzero maximal_crossing_spo_zero)
open scoped Classical

def allowed22p(p:ℕ)(e:Edges2244):Prop:=
 e.n12+e.n13+e.n14=2 ∧ e.n12+e.n23+e.n24=2 ∧
 e.n13+e.n23+e.n34=p ∧ e.n14+e.n24+e.n34=p

theorem all_charge_edge_constraints(p:ℕ)(hp:2≤p)(e:Edges2244)(h:allowed22p p e):
 e.n23=e.n14 ∧ e.n24=e.n13 ∧ e.n34=p-2+e.n12 ∧ e.n12+e.n13+e.n14=2:=by
 obtain ⟨h1,h2,h3,h4⟩:=h
 omega

theorem all_charge_six_structures(p:ℕ)(hp:2≤p)(e:Edges2244)(h:allowed22p p e):
 (e.n12,e.n13,e.n14)∈([(2,0,0),(1,1,0),(1,0,1),(0,2,0),(0,0,2),(0,1,1)]:List (ℕ×ℕ×ℕ)):=by
 have H: e.n12+e.n13+e.n14=2:=(all_charge_edge_constraints p hp e h).2.2.2
 simp;omega

def fullTensor22p(p:ℕ)(A B C:ℂ)(g:WickWeights):ℂ:=
 g.g12^2*g.g34^p+
 A*g.g12*g.g34^(p-1)*(g.g13*g.g24+g.g14*g.g23)+
 B*g.g34^(p-2)*((g.g13*g.g24)^2+(g.g14*g.g23)^2)+
 C*g.g34^(p-2)*g.g13*g.g24*g.g14*g.g23

def measuredFree22p{N:ℕ}(p:ℕ)(F:P N)(g:WickWeights):ℂ:=
 (disconnected22p F/fullNorm22p F)*g.g12^2*g.g34^p+
 unitRing22p F*g.g12*g.g34^(p-1)*(g.g13*g.g24+g.g14*g.g23)+
 crossedUnit F*g.g34^(p-2)*((g.g13*g.g24)^2+(g.g14*g.g23)^2)+
 unitDoubleCross22p F*g.g34^(p-2)*g.g13*g.g24*g.g14*g.g23

theorem unit_max_cross_spo{N p:ℕ}(hN:p≤N)(hp:3≤p):crossedUnit (projectedSingle N p)=0:=by
 rw [crossedUnit,maximal_crossing_spo_zero hN hp,zero_div]

theorem actual_spo_full_tensor{N p:ℕ}(hN:p≤N)(hp:3≤p)(g:WickWeights):
 measuredFree22p p (projectedSingle N p) g=
 fullTensor22p p (2*(p:ℂ)/((N:ℂ)^2-1)) 0 (2*(p:ℂ)*(p-1)/((N:ℂ)^2-1)) g:=by
 have H:2≤N:=by omega
 have Fne:=projected_single_nonzero hN (by omega)
 have Fc:=projected_center_ground hN (by omega)
 have Fh:=projected_homogeneous N p
 unfold measuredFree22p fullTensor22p
 rw [unit_disconnected H _ Fne,unit_ring_general H _ Fne Fc Fh,unit_max_cross_spo hN hp,
   unit_doublecross_general H _ Fne Fc Fh (by omega),one_mul]

theorem general_exact_reduction(p:ℕ)(hp:2≤p)(A B C:ℂ)(g:WickWeights)(h12:g.g12≠0)(h34:g.g34≠0):
 fullTensor22p p A B C g/(g.g12^2*g.g34^p)=
 1+A*(sigmaU g+tauUV g)+B*((sigmaU g)^2+(tauUV g)^2)+C*sigmaU g*tauUV g:=by
 obtain ⟨k,rfl⟩ : ∃k,p=k+2:=⟨p-2,by omega⟩
 unfold fullTensor22p sigmaU tauUV
 rw [show k+2-1=k+1 by omega,show k+2-2=k by omega,pow_add,pow_add]
 field_simp [h12,h34] <;>ring

theorem actual_spo_reduced_free{N p:ℕ}(hN:p≤N)(hp:3≤p)(g:WickWeights)(h12:g.g12≠0)(h34:g.g34≠0):
 measuredFree22p p (projectedSingle N p) g/(g.g12^2*g.g34^p)=
 1+(2*(p:ℂ)/((N:ℂ)^2-1))*(sigmaU g+tauUV g)+
 (2*(p:ℂ)*(p-1)/((N:ℂ)^2-1))*sigmaU g*tauUV g:=by
 rw [actual_spo_full_tensor hN hp,general_exact_reduction p (by omega) _ _ _ g h12 h34];ring

#print axioms all_charge_six_structures
#print axioms actual_spo_full_tensor
#print axioms actual_spo_reduced_free
end AdS5CFT4.Protected.OneBridge
